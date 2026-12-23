/-
The standard morphisms of families of marked and unmarked planes.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.CentreValue
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedLifts
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedPlanes

/-!
# Standard morphisms of marked and unmarked planes

An embedding of planes that fixes the origins of the marked planes and misses them with the other
planes is a covering morphism of families of marked and unmarked planes, and forgetting the marks
gives it back.  So the attachment, the two multiplications beside the marked plane and the empty
attachment are morphisms of these families, and they lie over those of the action.

* `KeepsMarks`, `markedHom`: embeddings of planes that keep the marks.
* `oneColour`, `pairColour`, `tripleColour`: the marked plane, alone and beside planes.
* `forgetFam_attach`, `forgetFam_mulBeside`, `forgetFam_dotBeside`, `forgetFam_emptyBeside`.
-/

universe w u

open CategoryTheory Simplicial Opposite InfinityCat InfinityCat.OperadicNerve

noncomputable section

namespace FactorizationHomology.Bridge

open MarkedPointSurface Mkd2Op Disk2Op IncreasingMap

variable {m n : ℕ}

/-- The embedding of planes keeps the marks of the colours. -/
structure KeepsMarks (φ : PlanesEmbedding m n) (c : Fin m → Bool) (d : Fin n → Bool) : Prop where
  fix : ∀ i, c i = true → d (φ.index i) = true ∧ φ.map i 0 = 0
  avoid : ∀ i, c i = false → d (φ.index i) = true → ∀ p, φ.map i p ≠ 0
  cover : ∀ j, d j = true → ∃ i, c i = true ∧ φ.index i = j

variable {φ : PlanesEmbedding m n} {c : Fin m → Bool} {d : Fin n → Bool}

/-- The components of an embedding of planes that keeps the marks. -/
def markedComponent (h : KeepsMarks φ c d) (i : Fin m) :
    markedPiece.{u} (c i) ⟶ markedPiece (d (φ.index i)) :=
  ⟨Surface.planeHom (φ.map i) (φ.smooth i) (φ.injective_map i) (φ.det_pos i), fun p => by
    have hp : ModelDisk.toPlane ((Surface.forget false).map
        (Surface.planeHom.{u} (φ.map i) (φ.smooth i) (φ.injective_map i) (φ.det_pos i)) p) =
          φ.map i (ModelDisk.toPlane p) := rfl
    have origin : ∀ q : Surface.plane.{u} false,
        q = ModelDisk.ofPlane 0 ↔ ModelDisk.toPlane q = 0 := fun q =>
      ⟨fun e => e ▸ ModelDisk.toPlane_ofPlane _,
        fun e => (ModelDisk.ofPlane_toPlane q).symm.trans (congrArg _ e)⟩
    constructor
    · intro hq
      obtain ⟨hq, hd⟩ := eq_origin_of_mem_markedPiece hq
      have h₀ : φ.map i (ModelDisk.toPlane p) = 0 := hp.symm.trans ((origin _).1 hq)
      cases hc : c i
      · exact absurd h₀ (h.avoid i hc hd _)
      · obtain ⟨-, hz⟩ := h.fix i hc
        rw [(origin p).2 (φ.injective_map i (h₀.trans hz.symm))]
        exact origin_mem_markedPiece rfl
    · intro hq
      obtain ⟨hq, hc⟩ := eq_origin_of_mem_markedPiece hq
      obtain ⟨hd, hz⟩ := h.fix i hc
      refine Eq.mpr (congrArg (· ∈ (markedPiece.{u} (d (φ.index i))).marks)
        ((origin _).2 (hp.trans ((congrArg (φ.map i) ((origin p).1 hq)).trans hz)))) ?_
      exact origin_mem_markedPiece hd⟩

/-- An embedding of planes that keeps the marks, as a covering morphism of marked and unmarked
planes. -/
def markedHom (h : KeepsMarks φ c d) :
    coveringClass.{u}.pieces markedPiece.{u} c ⟶ coveringClass.{u}.pieces markedPiece d :=
  ⟨Fam.Hom.ofIndexed (X := (coveringClass.{u}.pieces markedPiece c).fam)
      (Y := (coveringClass.{u}.pieces markedPiece d).fam) φ.index (markedComponent h)
      (fun _ => injective_markedForget_map _) fun i i' hii' x x' e => by
        have hi : φ.index i = φ.index i' := congrArg Sigma.fst e
        refine Set.disjoint_left.1 (φ.disjoint_range i i' hii'.ne hi) ⟨x, rfl⟩
          ⟨x', eq_of_heq ?_⟩
        exact ((Sigma.mk.inj e).2).symm,
    fun j q hq => by
      obtain ⟨hq', hd⟩ := eq_origin_of_mem_markedPiece hq
      obtain ⟨i, hc, rfl⟩ := h.cover j hd
      refine ⟨i, markedComponent h i, rfl, (ModelDisk.ofPlane 0 : Surface.plane.{u} false), ?_⟩
      refine Eq.trans ?_ hq'.symm
      refine (ModelDisk.ofPlane_toPlane _).symm.trans (congrArg ModelDisk.ofPlane ?_)
      exact (congrArg (φ.map i) (ModelDisk.toPlane_ofPlane _)).trans (h.fix i hc).2⟩

/-- Forgetting the marks gives the embedding back. -/
theorem markedForget_map_markedHom (h : KeepsMarks φ c d) :
    markedForget.{w}.map c d (markedHom h) = φ.toHom :=
  Subtype.ext (funext fun _ => rfl)

/-- Strips that keep the marks. -/
theorem keepsMarks_strips {index : Fin m → Fin n} {a : Fin m → IncreasingMap}
    (ha : ∀ i i', i < i' → index i = index i' → ∀ x y, a i x ≠ a i' y)
    (hfix : ∀ i, c i = true → d (index i) = true ∧ a i 0 = 0)
    (havoid : ∀ i, c i = false → d (index i) = true → ∀ x, a i x ≠ 0)
    (hcover : ∀ j, d j = true → ∃ i, c i = true ∧ index i = j) :
    KeepsMarks (strips index a ha) c d where
  fix i hc := ⟨(hfix i hc).1, by
    ext l
    fin_cases l <;> simp [strips, PlaneMap.prod, (hfix i hc).2]⟩
  avoid i hc hd p e := havoid i hc hd (p 0) <| by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) e
    simpa [strips, PlaneMap.prod] using this
  cover := hcover

/-! ### The morphisms beside the marked plane -/

/-- One marked plane. -/
abbrev oneColour : Fin 1 → Bool := fun _ => true

/-- The marked plane and a plane. -/
abbrev pairColour : Fin 2 → Bool := ![true, false]

/-- The marked plane and two planes. -/
abbrev tripleColour : Fin 3 → Bool := ![true, false, false]

theorem keepsMarks_attach : KeepsMarks attachPlanes pairColour oneColour := by
  rw [← attachStrips_zero]
  refine keepsMarks_strips _ (fun i hc => ?_) (fun i hc _ x => ?_) fun j _ => ⟨0, rfl, ?_⟩
  · fin_cases i
    · exact ⟨rfl, by simp [squeeze_of_nonpos le_rfl, IncreasingMap.mix_apply]⟩
    · exact absurd hc (by decide)
  · fin_cases i
    · exact absurd hc (by decide)
    · simpa [IncreasingMap.mix_apply] using (lt_trans two_pos (two_lt_beyond x)).ne'
  · exact Subsingleton.elim (α := Fin 1) _ _

theorem keepsMarks_mulBeside : KeepsMarks mulRightMap tripleColour pairColour := by
  refine keepsMarks_strips _ (fun i hc => ?_) (fun i hc hd => ?_) fun j hd => ⟨0, rfl, ?_⟩
  · fin_cases i
    · exact ⟨rfl, rfl⟩
    all_goals exact absurd hc (by decide)
  · fin_cases i
    · exact absurd hc (by decide)
    all_goals exact absurd hd (by decide)
  · fin_cases j
    · rfl
    · exact absurd hd (by decide)

theorem keepsMarks_emptyBeside : KeepsMarks unitRightMap oneColour pairColour := by
  refine keepsMarks_strips _ (fun i _ => ⟨rfl, rfl⟩) (fun i hc => absurd hc Bool.noConfusion)
    fun j hd => ⟨0, rfl, ?_⟩
  fin_cases j <;> first | rfl | exact absurd hd (by decide)

/-- The maps of the strips that attach the first of two planes to the plane. -/
abbrev dotMaps : Fin 3 → IncreasingMap :=
  ![IncreasingMap.squeeze, beyond, IncreasingMap.id]

/-- The strips that attach the first of two planes keep the marks. -/
theorem keepsMarks_dotBeside
    (h : ∀ i i', i < i' → (![0, 0, 1] : Fin 3 → Fin 2) i = ![0, 0, 1] i' → ∀ x y,
      dotMaps i x ≠ dotMaps i' y) :
    KeepsMarks (strips ![0, 0, 1] dotMaps h) tripleColour pairColour := by
  refine keepsMarks_strips h (fun i hc => ?_) (fun i hc hd x => ?_) fun j hd => ⟨0, rfl, ?_⟩
  · fin_cases i
    · exact ⟨rfl, squeeze_of_nonpos le_rfl⟩
    all_goals exact absurd hc (by decide)
  · fin_cases i
    · exact absurd hc (by decide)
    · exact (lt_trans two_pos (two_lt_beyond x)).ne'
    · exact absurd hd (by decide)
  · fin_cases j <;> first | rfl | exact absurd hd (by decide)

/-- A morphism of surfaces with the components of an embedding of planes is that embedding. -/
theorem heq_toHom {P : Fin m → Surface.{u} false} {Q : Fin n → Surface.{u} false}
    (hP : ∀ i, P i = Surface.plane false) (hQ : ∀ j, Q j = Surface.plane false)
    {τ : Fin m → Fin n} (hτ : τ = φ.index) (e : ∀ i, P i ⟶ Q (τ i))
    (he : ∀ i, e i ≍
      Surface.planeHom.{u} (φ.map i) (φ.smooth i) (φ.injective_map i) (φ.det_pos i))
    (F : @Quiver.Hom SurfaceFamilies.{u} _ ⟨m, P⟩ ⟨n, Q⟩)
    (hF : ∀ i, F.1 i = Sum.inr ⟨τ i, e i⟩) : F ≍ φ.toHom.{u} := by
  obtain rfl : P = fun _ => Surface.plane false := funext hP
  obtain rfl : Q = fun _ => Surface.plane false := funext hQ
  subst hτ
  obtain rfl : e = fun i => Surface.planeHom (φ.map i) (φ.smooth i) (φ.injective_map i)
      (φ.det_pos i) := funext fun i => eq_of_heq (he i)
  exact heq_of_eq (Subtype.ext (funext hF))

theorem forgetFam_attach : forgetFam.map (markedHom.{w + 1} keepsMarks_attach).1 ≍
    Mfld2Op.attachHom (𝟙 (Surface.plane.{w + 1} false)) Surface.isProperAtEnd_id := by
  refine (heq_of_eq (markedForget_map_markedHom.{w} keepsMarks_attach)).trans ?_
  rw [← attachStrips_zero]
  refine (heq_toHom (fun i => by fin_cases i <;> rfl) (fun _ => rfl) rfl _ (fun i => ?_) _
    fun _ => rfl).symm
  fin_cases i
  · refine (heq_of_eq dotHom_eq.1.symm).trans ?_
    exact heq_of_eq (by rw [← mix_zero IncreasingMap.squeeze negExp]; rfl)
  · refine (heq_of_eq (Category.comp_id _)).trans ?_
    exact heq_of_eq (by rw [← mix_zero beyond exp]; rfl)

theorem forgetFam_mulBeside : forgetFam.map (markedHom.{w + 1} keepsMarks_mulBeside).1 ≍
    Mfld2Op.attachMulHom (Surface.plane.{w + 1} false) := by
  refine (heq_of_eq (markedForget_map_markedHom.{w} keepsMarks_mulBeside)).trans
    (heq_toHom (fun i => by fin_cases i <;> rfl) (fun j => by fin_cases j <;> rfl) rfl _
      (fun i => ?_) _ fun _ => rfl).symm
  fin_cases i
  · exact heq_of_eq Surface.planeProd_id.symm
  all_goals exact HEq.rfl

theorem forgetFam_dotBeside
    (h : ∀ i i', i < i' → (![0, 0, 1] : Fin 3 → Fin 2) i = ![0, 0, 1] i' → ∀ x y,
      dotMaps i x ≠ dotMaps i' y) :
    forgetFam.map (markedHom.{w + 1} (keepsMarks_dotBeside h)).1 ≍
      Mfld2Op.attachLeftHom (𝟙 (Surface.plane.{w + 1} false)) Surface.isProperAtEnd_id := by
  refine (heq_of_eq (markedForget_map_markedHom.{w} (keepsMarks_dotBeside h))).trans
    (heq_toHom (fun i => by fin_cases i <;> rfl) (fun j => by fin_cases j <;> rfl) rfl _
      (fun i => ?_) _ fun _ => rfl).symm
  fin_cases i
  exacts [heq_of_eq dotHom_eq.1.symm, heq_of_eq (Category.comp_id _),
    heq_of_eq Surface.planeProd_id.symm]

theorem forgetFam_emptyBeside : forgetFam.map (markedHom.{w + 1} keepsMarks_emptyBeside).1 ≍
    Mfld2Op.besideDiskHom (Surface.plane.{w + 1} false) := by
  refine (heq_of_eq (markedForget_map_markedHom.{w} keepsMarks_emptyBeside)).trans
    (heq_toHom (fun _ => rfl) (fun j => by fin_cases j <;> rfl) rfl _
      (fun i => ?_) _ fun _ => rfl).symm
  exact heq_of_eq Surface.planeProd_id.symm

theorem isFirstMarked_oneColour :
    IsFirstMarked (coveringClass.{u}.pieces markedPiece.{u} oneColour).fam := fun i => by
  fin_cases i; rfl

theorem isFirstMarked_pairColour :
    IsFirstMarked (coveringClass.{u}.pieces markedPiece.{u} pairColour).fam := fun i => by
  fin_cases i <;> rfl

theorem isFirstMarked_tripleColour :
    IsFirstMarked (coveringClass.{u}.pieces markedPiece.{u} tripleColour).fam := fun i => by
  fin_cases i <;> rfl

theorem forgetFam_obj_pairColour :
    forgetFam.obj (coveringClass.{u}.pieces markedPiece.{u} pairColour).fam =
      Mfld2Op.withDisk (Surface.plane false) :=
  congrArg (Sigma.mk 2) (funext fun i => by fin_cases i <;> rfl)

theorem forgetFam_obj_tripleColour :
    forgetFam.obj (coveringClass.{u}.pieces markedPiece.{u} tripleColour).fam =
      Mfld2Op.withTwoDisks (Surface.plane false) :=
  congrArg (Sigma.mk 3) (funext fun i => by fin_cases i <;> rfl)

end FactorizationHomology.Bridge

end
