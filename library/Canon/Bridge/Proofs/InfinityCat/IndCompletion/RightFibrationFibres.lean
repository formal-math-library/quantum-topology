import Canon.Bridge.Proofs.InfinityCat.Equivalence.FibrewiseTrivial
import Canon.Bridge.Proofs.InfinityCat.MappingSpaces.SlimFatFibre
import Canon.Lemmas.InfinityCat.LeftStraighten.VerticalPaths
import Canon.Lemmas.InfinityCat.RightAnodyne
import Canon.Lemmas.InfinityCat.TrivialFibrationEquivalence
import Canon.Lemmas.SSet.ContractibleCompact
import Canon.Lemmas.TangleGeneral.Fibration.Deformation

/-!
# Fibrewise weak equivalences of right fibrations

Let `f : X ⟶ Y` be a map of right fibrations over `B` that is a weak homotopy equivalence on every
fibre.  The vertical paths of `Y` into values of `f` are a right fibration over `Y` by their
sources, with contractible fibres, so a section of it gives an inverse of `f` over `B` up to
homotopies over constant paths of `B`.

See more: Lurie, *Higher topos theory*, Remark 2.2.3.3.

## Main results

* `SSet.IsRightFibration_o.exists_inverse_over`: the inverse and its homotopies over the base.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open SSet.modelCategoryQuillen InfinityCat

namespace SSet.IsRightFibration_o

open VerticalPath

variable {E T : SSet.{u}} {q : E ⟶ T}

/-- The target of vertical paths of a right fibration is a trivial fibration. -/
theorem rlp_monomorphisms_target (hq : IsRightFibration_o q) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (target q) := by
  rintro M N i (_ : Mono i)
  refine ⟨fun {top bot} sq ↦ ?_⟩
  have hu : (top ▷ Δ[1] ≫ ev q) ≫ q = fst _ _ ≫ i ≫ bot ≫ q := by
    rw [Category.assoc, ev_comp, whiskerRight_fst_assoc, ← target_comp, ← Category.assoc top,
      sq.w, Category.assoc]
  obtain ⟨L, hL, hLu, hL₁⟩ := InfinityCat.exists_homotopy_lift
    ((Export.isRightFibration_iff_o q).2 hq) i (fst _ _ ≫ bot ≫ q) (top ▷ Δ[1] ≫ ev q) bot
    (by rw [hu, whiskerRight_fst_assoc]) (by rw [ι₁_fst_assoc]) (by rw [← sq.w, comp_target])
  refine ⟨⟨⟨curry q L hL, VerticalPath.hom_ext q ?_, ?_⟩⟩⟩
  · rw [comp_whiskerRight_assoc, whiskerRight_curry_ev, hLu]
  · rw [comp_target, whiskerRight_curry_ev, hL₁]

/-- A homotopy over a constant one with given ends extends along a right horn in a right
fibration. -/
theorem exists_homotopy_extension_horn (hq : IsRightFibration_o q) {n : ℕ} {i : Fin (n + 2)}
    (hi : 0 < i) (G : (Λ[n + 1, i] : SSet.{u}) ⊗ Δ[1] ⟶ E) (g₀ g₁ : Δ[n + 1] ⟶ E)
    (π : Δ[n + 1] ⟶ T) (hG : G ≫ q = fst _ _ ≫ Λ[n + 1, i].ι ≫ π) (hg₀ : g₀ ≫ q = π)
    (hg₁ : g₁ ≫ q = π) (h₀ : ι₀ ≫ G = Λ[n + 1, i].ι ≫ g₀) (h₁ : ι₁ ≫ G = Λ[n + 1, i].ι ≫ g₁) :
    ∃ H : Δ[n + 1] ⊗ Δ[1] ⟶ E, H ≫ q = fst _ _ ≫ π ∧ Λ[n + 1, i].ι ▷ Δ[1] ≫ H = G ∧
      ι₀ ≫ H = g₀ ∧ ι₁ ≫ H = g₁ := by
  let A : (Δ[n + 1] : SSet.{u}).Subcomplex := Λ[n + 1, i]
  let K : (Δ[1] : SSet.{u}).Subcomplex := ∂Δ[1]
  obtain ⟨f, hf₀, hf₁, hfG⟩ := exists_glueEnds A G g₀ g₁ h₀ h₁
  let σ : (K.unionProd A : SSet.{u}) ⟶ (A.unionProd K : SSet.{u}) :=
    Subcomplex.lift ((K.unionProd A).ι ≫ lift (snd _ _) (fst _ _)) (by
      rintro d - ⟨z, rfl⟩
      exact ((Subcomplex.mem_unionProd_iff _ _ _).2 ((Subcomplex.mem_unionProd_iff _ _ _).1 z.2).symm))
  have hlift : HasLiftingProperty (K.unionProd A).ι q := rightAnodyne_unionProd_horn K hi q hq
  have sq : CommSq (σ ≫ f) (K.unionProd A).ι q (snd _ _ ≫ π) :=
    ⟨by
      ext d y
      change q.app d (f.app d (σ.app d y)) = π.app d y.1.2
      rcases (Subcomplex.mem_unionProd_iff _ _ (σ.app d y).1).1 (σ.app d y).2 with h | h
      · obtain ⟨j, hj⟩ := exists_eq_endSimplex_of_mem_boundary h
        fin_cases j
        · rw [hf₀ d _ hj]
          exact congrArg (fun φ : Δ[n + 1] ⟶ T => φ.app d y.1.2) hg₀
        · rw [hf₁ d _ hj]
          exact congrArg (fun φ : Δ[n + 1] ⟶ T => φ.app d y.1.2) hg₁
      · rw [hfG d _ h]
        exact congrArg (fun φ : (A : SSet.{u}) ⊗ Δ[1] ⟶ T => φ.app d (⟨y.1.2, h⟩, y.1.1)) hG⟩
  have hends : ∀ (d : SimplexCategoryᵒᵖ) (x : (Δ[n + 1] : SSet.{u}).obj d) (j : Fin 2),
      (endSimplex d j, x) ∈ (K.unionProd A).obj d :=
    fun d x j => (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr
      (K.map _ (by simp [K, boundary_obj_eq_univ])))
  refine ⟨lift (snd _ _) (fst _ _) ≫ sq.lift, ?_, ?_, ?_, ?_⟩
  · rw [Category.assoc, sq.fac_right, lift_snd_assoc]
  · ext d ⟨a, t⟩
    exact (congrArg (fun φ => φ.app d ⟨(t, a.1),
      (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl a.2)⟩) sq.fac_left).trans (hfG d _ a.2)
  · ext d x
    exact (congrArg (fun φ => φ.app d ⟨(endSimplex d 0, x), hends d x 0⟩) sq.fac_left).trans
      (hf₀ d _ rfl)
  · ext d x
    exact (congrArg (fun φ => φ.app d ⟨(endSimplex d 1, x), hends d x 1⟩) sq.fac_left).trans
      (hf₁ d _ rfl)

variable {X Y B : SSet.{u}} {p : X ⟶ B} {q : Y ⟶ B}

/-- The sources of vertical paths into values of a map of right fibrations form a right
fibration. -/
theorem isRightFibration_pathsInto (hp : IsRightFibration_o p) (hq : IsRightFibration_o q)
    (f : X ⟶ Y) (hf : f ≫ q = p) :
    IsRightFibration_o (pullback.snd f (target q) ≫ source q) := by
  intro n i hi
  refine ⟨fun {top bot} sq ↦ ?_⟩
  let σ := pullback.fst f (target q)
  let h := pullback.snd f (target q)
  have hπq : (h ≫ source q) ≫ q = σ ≫ p := by
    rw [← hf, pullback.condition_assoc]
    simp only [h, Category.assoc, target_comp, source_comp]
  have := hp n i hi
  have sqX : CommSq (top ≫ σ) Λ[n + 1, i].ι p (bot ≫ q) := ⟨by
    rw [Category.assoc, ← hπq, ← Category.assoc, sq.w, Category.assoc]⟩
  have htop : top ≫ h ≫ proj q = Λ[n + 1, i].ι ≫ bot ≫ q := by
    rw [← source_comp, ← Category.assoc h, ← Category.assoc top, sq.w, Category.assoc]
  obtain ⟨H, hH, hHA, hH₀, hH₁⟩ := exists_homotopy_extension_horn hq hi
    ((top ≫ h) ▷ Δ[1] ≫ ev q) bot (sqX.lift ≫ f) (bot ≫ q)
    (by rw [Category.assoc, ev_comp, whiskerRight_fst_assoc, Category.assoc, htop]) rfl
    (by rw [Category.assoc, hf, sqX.fac_right])
    (by rw [← comp_source, Category.assoc, sq.w])
    (by
      rw [← comp_target, Category.assoc, ← pullback.condition, sqX.fac_left_assoc,
        Category.assoc])
  have hl : (curry q H hH) ≫ target q = sqX.lift ≫ f := by
    rw [comp_target, whiskerRight_curry_ev, hH₁]
  refine ⟨⟨⟨pullback.lift sqX.lift (curry q H hH) hl.symm, ?_, ?_⟩⟩⟩
  · refine pullback.hom_ext (by rw [Category.assoc, pullback.lift_fst, sqX.fac_left]) ?_
    rw [Category.assoc, pullback.lift_snd]
    exact VerticalPath.hom_ext q (by rw [comp_whiskerRight_assoc, whiskerRight_curry_ev, hHA])
  · rw [pullback.lift_snd_assoc, comp_source, whiskerRight_curry_ev, hH₀]

/-- The fibres of the sources of vertical paths into values of a fibrewise weak equivalence are
contractible. -/
theorem rlp_monomorphisms_pathsInto (hp : IsRightFibration_o p) (hq : IsRightFibration_o q)
    (f : X ⟶ Y) (hf : f ≫ q = p)
    (hfib : ∀ b : B _⦋0⦌, HigherCat.IsWeakEquivalence
      (pullback.map p (SSet.const (X := Δ[0]) b) q (SSet.const b) f (𝟙 _) (𝟙 _)
        ((Category.comp_id _).trans hf.symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm))) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (pullback.snd f (target q) ≫ source q) := by
  let σ := pullback.fst f (target q)
  let π := pullback.snd f (target q) ≫ source q
  have hσ : (MorphismProperty.monomorphisms SSet.{u}).rlp σ :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback f (target q)).flip
      hq.rlp_monomorphisms_target
  have hπ : IsRightFibration_o π := isRightFibration_pathsInto hp hq f hf
  have hπq : π ≫ q = σ ≫ p := by
    rw [← hf, pullback.condition_assoc]
    simp only [π, Category.assoc, target_comp, source_comp]
  let r : X ⟶ pullback f (target q) :=
    pullback.lift (𝟙 X) (f ≫ refl q) (by rw [Category.id_comp, Category.assoc, refl_target,
      Category.comp_id])
  have hrσ : r ≫ σ = 𝟙 X := pullback.lift_fst _ _ _
  have hrπ : r ≫ π = f := by
    simp only [r, π, pullback.lift_snd_assoc, Category.assoc, refl_source, Category.comp_id]
  refine hπ.rlp_of_isWeakEquivalence_vertexFibre fun t ↦ ?_
  let c : (Δ[0] : SSet.{u}) ⟶ B := SSet.const (q.app _ (yonedaEquiv t))
  have hc : ∀ {Z : SSet.{u}}, toPt_o Z ≫ t ≫ q = toPt_o Z ≫ c := by
    intro Z
    congr 1
    exact yonedaEquiv.injective (by rw [yonedaEquiv_comp, yonedaEquiv_const])
  let Pb := pullback π (pullback.fst q c)
  let πb : Pb ⟶ pullback q c := pullback.snd _ _
  let σb : Pb ⟶ pullback p c :=
    pullback.lift (pullback.fst _ _ ≫ σ) (πb ≫ pullback.snd q c) (by
      rw [Category.assoc, ← hπq, pullback.condition_assoc, pullback.condition, Category.assoc])
  let fb := pullback.map p c q c f (𝟙 _) (𝟙 _) ((Category.comp_id _).trans hf.symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
  let rb : pullback p c ⟶ Pb := pullback.lift (pullback.fst p c ≫ r) fb (by
    rw [Category.assoc, hrπ, pullback.lift_fst])
  have hrb : rb ≫ σb = 𝟙 _ := pullback.hom_ext
    (by simp only [rb, σb, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, hrσ,
      Category.comp_id, Category.id_comp])
    (by simp only [rb, σb, πb, fb, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc,
      Category.id_comp, Category.comp_id])
  have hσb : (MorphismProperty.monomorphisms SSet.{u}).rlp σb := by
    intro M N i hi
    refine ⟨fun {top bot} sq ↦ ?_⟩
    have := hσ i hi
    have sqz : CommSq (top ≫ pullback.fst _ _) i σ (bot ≫ pullback.fst p c) := ⟨by
      rw [← Category.assoc, ← sq.w, Category.assoc, Category.assoc, pullback.lift_fst]⟩
    have hz : (sqz.lift ≫ π) ≫ q = (bot ≫ pullback.snd p c) ≫ c := by
      rw [Category.assoc, hπq, sqz.fac_right_assoc, Category.assoc, pullback.condition,
        Category.assoc]
    refine ⟨⟨⟨pullback.lift sqz.lift (pullback.lift (sqz.lift ≫ π) (bot ≫ pullback.snd p c) hz)
      (pullback.lift_fst _ _ _).symm, ?_, ?_⟩⟩⟩
    · refine pullback.hom_ext (by rw [Category.assoc, pullback.lift_fst, sqz.fac_left]) ?_
      rw [Category.assoc, pullback.lift_snd]
      refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
      rw [Category.assoc, pullback.lift_fst, sqz.fac_left_assoc, Category.assoc,
        pullback.condition, Category.assoc]
    · refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
      simp only [σb, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
      exact sqz.fac_right
  have : KanComplex (pullback q c) :=
    InfinityCat.kanComplex_of_isPullback hq (IsPullback.of_hasPullback q c)
  have hπb' : IsRightFibration_o πb := hπ.of_isPullback (IsPullback.of_hasPullback π _)
  have : KanComplex Pb := kanComplex_of_isRightFibration (by
    rw [show toPt_o Pb = πb ≫ pullback.snd q c from stdSimplex.isTerminalObj₀.hom_ext _ _]
    exact hπb'.comp (hq.of_isPullback (IsPullback.of_hasPullback q c)))
  have hσw : Canon.IsWeakEquivalence σb := Canon.IsWeakEquivalence.of_rlp hσb
  have hrw : Canon.IsWeakEquivalence rb := (Canon.IsWeakEquivalence.comp_iff_left hσw).1
    (by rw [hrb]; exact Canon.IsWeakEquivalence.of_isIso _)
  have hπw : Canon.IsWeakEquivalence πb := (Canon.IsWeakEquivalence.comp_iff_right hrw).1
    (by rw [pullback.lift_snd]; exact (HigherCat.Bridge.isWeakEquivalence_iff _).2 (hfib _))
  have := fibration_of_isRightFibration hπb'
  have htriv := hπw.rlp_of_fibration
  let F := vertexFibre π t
  have hF : (MorphismProperty.monomorphisms SSet.{u}).rlp (toPt_o (F : SSet.{u})) := by
    intro M N j hj
    refine ⟨fun {top bot} _ ↦ ?_⟩
    have := htriv j hj
    let τ : ∀ Z : SSet.{u}, Z ⟶ pullback q c := fun Z ↦
      pullback.lift (toPt_o Z ≫ t) (toPt_o Z) (by rw [Category.assoc, hc])
    have sq : CommSq (pullback.lift (top ≫ F.ι) (τ M)
        (by rw [Category.assoc, vertexFibre_ι_comp, pullback.lift_fst, ← Category.assoc]
            exact congrArg (· ≫ t) (stdSimplex.isTerminalObj₀.hom_ext _ _))) j πb (τ N) := ⟨by
      rw [pullback.lift_snd]
      refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
      rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, ← Category.assoc]
      exact congrArg (· ≫ t) (stdSimplex.isTerminalObj₀.hom_ext _ _)⟩
    refine ⟨⟨⟨Subcomplex.lift (sq.lift ≫ pullback.fst _ _) (range_le_vertexFibre ?_), ?_,
      stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩⟩
    · rw [Category.assoc, pullback.condition, sq.fac_right_assoc, pullback.lift_fst]
    · rw [← cancel_mono F.ι, Category.assoc, Subcomplex.lift_ι, sq.fac_left_assoc,
        pullback.lift_fst]
  have : IsIso (terminal.from (Δ[0] : SSet.{u})) :=
    isIso_of_isTerminal stdSimplex.isTerminalObj₀ terminalIsTerminal _
  rw [show terminal.from (F : SSet.{u}) = toPt_o _ ≫ terminal.from _ from terminal.hom_ext _ _]
  exact (Canon.IsWeakEquivalence.of_rlp hF).comp (.of_isIso _)

/-- A map of right fibrations over `B` that is a weak homotopy equivalence on the fibres has an
inverse over `B` up to homotopies over constant paths of `B`. -/
theorem exists_inverse_over (hp : IsRightFibration_o p) (hq : IsRightFibration_o q) (f : X ⟶ Y)
    (hf : f ≫ q = p)
    (hfib : ∀ b : B _⦋0⦌, HigherCat.IsWeakEquivalence
      (pullback.map p (SSet.const (X := Δ[0]) b) q (SSet.const b) f (𝟙 _) (𝟙 _)
        ((Category.comp_id _).trans hf.symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm))) :
    ∃ g : Y ⟶ X, g ≫ p = q ∧
      (∃ Φ : X ⊗ Δ[1] ⟶ X, ι₀ ≫ Φ = f ≫ g ∧ ι₁ ≫ Φ = 𝟙 X ∧ Φ ≫ p = fst _ _ ≫ p) ∧
      (∃ Ψ : Y ⊗ Δ[1] ⟶ Y, ι₀ ≫ Ψ = g ≫ f ∧ ι₁ ≫ Ψ = 𝟙 Y ∧ Ψ ≫ q = fst _ _ ≫ q) := by
  let σ := pullback.fst f (target q)
  let r : X ⟶ pullback f (target q) :=
    pullback.lift (𝟙 X) (f ≫ refl q) (by rw [Category.id_comp, Category.assoc, refl_target,
      Category.comp_id])
  have hπq : pullback.snd f (target q) ≫ source q ≫ q = σ ≫ p := by
    rw [← hf, pullback.condition_assoc]
    simp only [target_comp, source_comp]
  have hrσ : r ≫ σ = 𝟙 X := pullback.lift_fst _ _ _
  have hrπ : r ≫ pullback.snd f (target q) ≫ source q = f := by
    simp only [r, pullback.lift_snd_assoc, Category.assoc, refl_source, Category.comp_id]
  have hπt := rlp_monomorphisms_pathsInto hp hq f hf hfib
  obtain ⟨s, -, hs, -⟩ := InfinityCat.exists_section_homotopy_over
    (pullback.snd f (target q) ≫ source q) fun _ ↦
      hπt _ (MorphismProperty.monomorphisms.infer_property _)
  refine ⟨s ≫ σ, by rw [Category.assoc, ← hπq, reassoc_of% hs], ?_,
    ?_⟩
  · obtain ⟨G, hG₀, hG₁, hG, -⟩ := TangleGeneral.exists_homotopy_of_rlp_monomorphisms hπt
      (⊥ : X.Subcomplex).ι (f ≫ s) r
      (SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun z ↦ z.2.elim)
      (by rw [Category.assoc, hs, Category.comp_id, hrπ])
    refine ⟨G ≫ σ, by rw [reassoc_of% hG₀], by rw [reassoc_of% hG₁, hrσ], ?_⟩
    rw [Category.assoc, ← hπq, reassoc_of% hG, reassoc_of% hs, hf]
  · obtain ⟨G, hG₀, hG₁, hG, -⟩ := TangleGeneral.exists_homotopy_of_rlp_monomorphisms
      hq.rlp_monomorphisms_target (⊥ : Y.Subcomplex).ι ((s ≫ σ ≫ f) ≫ refl q)
      (s ≫ pullback.snd f (target q))
      (SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun z ↦ z.2.elim)
      (by rw [Category.assoc, refl_target, Category.comp_id, Category.assoc, pullback.condition])
    have hσf : (s ≫ σ ≫ f) ≫ q = q := by
      rw [Category.assoc, Category.assoc, hf, ← hπq, reassoc_of% hs]
    refine ⟨G ≫ source q, ?_, ?_, ?_⟩
    · rw [reassoc_of% hG₀, refl_source, Category.comp_id, Category.assoc]
    · rw [reassoc_of% hG₁]
      exact hs
    · rw [Category.assoc, source_comp, ← target_comp, reassoc_of% hG, refl_target_assoc]
      exact congrArg (fst _ _ ≫ ·) hσf

end SSet.IsRightFibration_o
