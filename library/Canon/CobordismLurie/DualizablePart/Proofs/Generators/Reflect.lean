import Canon.FusionFieldTheory.Framed.Proofs.Converse.EdgeClasses
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.Device.ArrowClasses
import Canon.Lemmas.HigherCat.AdjunctionNamed

/-!
# Adjunctions reflected by a union of components containing the unit and the counit

Let a map of bisimplicial spaces include unions of components which are closed under composition
in both directions, and let the rows of triangles be complete.  An adjunction whose 4-simplex,
unit and counit lie in the unions is an adjunction there, as all other arrows presenting it are
composites of these with invertible arrows.

## Main results

* `CobordismLurie.DualizablePart.isAdjunctionCell_of_edgeClass_mem`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DualLink (IsComponentInclusion)
open CobordismLow.DimensionTwo.DualPart (ContainsTriangles fst_map_app hoArrow_map_injective
  isComposite_of_map)
open FusionFieldTheory.Dualizable (exists_hoArrow_map_eq edgeClass_of_isIso)

namespace CobordismLurie.DualizablePart

universe u

variable {A B A' B' : SSet.{u}}

/-- A vertex lies in a union of components exactly when its component does. -/
theorem π₀_mk_mem_range_iff {i : A ⟶ B} (hi : IsComponentInclusion i) {x : B _⦋0⦌} :
    SSet.π₀.mk x ∈ Set.range (SSet.mapπ₀ i) ↔ x ∈ Set.range (i.app (op ⦋0⦌)) := by
  refine ⟨fun ⟨c, hc⟩ => ?_, fun ⟨a, ha⟩ => ⟨_, (SSet.mapπ₀_mk _ a).trans (congrArg _ ha)⟩⟩
  obtain ⟨a, rfl⟩ := c.mk_surjective
  rw [SSet.mapπ₀_mk] at hc
  exact (hi.mem_range_of_π₀_eq hc).1 ⟨a, rfl⟩

/-- Images of components in the range of a map lie in the range of a map it commutes with. -/
theorem mapπ₀_mem_range {i : A ⟶ B} {j : A' ⟶ B'} {f : A ⟶ A'} {g : B ⟶ B'}
    (h : f ≫ j = i ≫ g) {c : SSet.π₀ B} (hc : c ∈ Set.range (SSet.mapπ₀ i)) :
    SSet.mapπ₀ g c ∈ Set.range (SSet.mapπ₀ j) := by
  obtain ⟨a, rfl⟩ := hc
  exact ⟨SSet.mapπ₀ f a, by rw [← SSet.mapπ₀_comp_apply, h, SSet.mapπ₀_comp_apply]⟩

variable {X X' : SimplicialObject SSet.{u}} {φ : X' ⟶ X}

/-- The component under an identity arrow of an object of a union of components lies in it. -/
theorem edgeClass_id_mem_range (x : (X' _⦋0⦌) _⦋0⦌) :
    (HoArrow.id ((φ.app (op ⦋0⦌)).app (op ⦋0⦌) x)).edgeClass ∈
      Set.range (SSet.mapπ₀ (φ.app (op ⦋1⦌))) := by
  rw [HoArrow.id_eq_ofEdge, HoArrow.edgeClass_ofEdge]
  refine ⟨SSet.π₀.mk ((X'.σ 0).app (op ⦋0⦌) x), (SSet.mapπ₀_mk _ _).trans (congrArg _ ?_)⟩
  exact congrArg (fun f : X' _⦋0⦌ ⟶ X _⦋1⦌ => f.app (op ⦋0⦌) x)
    (φ.naturality (SimplexCategory.σ 0).op)

variable (hφ : ∀ l, IsComponentInclusion (φ.app l))
  (hseg : ∀ t : (X _⦋2⦌) _⦋0⦌,
    (X.δ 2).app (op ⦋0⦌) t ∈ Set.range ((φ.app (op ⦋1⦌)).app (op ⦋0⦌)) →
    (X.δ 0).app (op ⦋0⦌) t ∈ Set.range ((φ.app (op ⦋1⦌)).app (op ⦋0⦌)) →
      t ∈ Set.range ((φ.app (op ⦋2⦌)).app (op ⦋0⦌)))

include hφ hseg in
/-- The component under a composite lies in a union of components closed under composition when
those under the two arrows do. -/
theorem edgeClass_mem_range_of_isComposite {u v w : HoArrow X} (h : HoArrow.IsComposite u v w)
    (hu : u.edgeClass ∈ Set.range (SSet.mapπ₀ (φ.app (op ⦋1⦌))))
    (hv : v.edgeClass ∈ Set.range (SSet.mapπ₀ (φ.app (op ⦋1⦌)))) :
    w.edgeClass ∈ Set.range (SSet.mapπ₀ (φ.app (op ⦋1⦌))) := by
  obtain ⟨x, y, z, u', v', w', ⟨t, h₁, h₂, h₃⟩, rfl, rfl, rfl⟩ := h
  subst h₁ h₂ h₃
  let T := (hoPullback.fst _ _).app (op ⦋0⦌) t
  have e : ∀ {p q : (X _⦋0⦌) _⦋0⦌} (P : compSpace X x y z ⟶ mapSpace X p q) (j : Fin 3),
      (hoPullback.fst _ _).app (op ⦋0⦌) (P.app (op ⦋0⦌) t) = (X.δ j).app (op ⦋0⦌) T →
      HoArrow.edgeClass (⟨p, q, SSet.π₀.mk (P.app (op ⦋0⦌) t)⟩ : HoArrow X) =
        SSet.π₀.mk ((X.δ j).app (op ⦋0⦌) T) :=
    fun P j hP => (SSet.mapπ₀_mk _ _).trans (congrArg SSet.π₀.mk hP)
  replace hu := (π₀_mk_mem_range_iff (hφ _)).1 ((congrArg (· ∈ _)
    (e (compSpace.first X x y z) 2 (fst_map_app _ _ _ _ _ t))).mp hu)
  replace hv := (π₀_mk_mem_range_iff (hφ _)).1 ((congrArg (· ∈ _)
    (e (compSpace.second X x y z) 0 (fst_map_app _ _ _ _ _ t))).mp hv)
  refine (congrArg (· ∈ _) (e (compSpace.composite X x y z) 1
    (fst_map_app _ _ _ _ _ t))).mpr ((π₀_mk_mem_range_iff (hφ _)).2 ?_)
  obtain ⟨s, hs⟩ := hseg T hu hv
  exact ⟨(X'.δ 1).app (op ⦋0⦌) s, (congrArg (fun f : X' _⦋2⦌ ⟶ X _⦋1⦌ => f.app (op ⦋0⦌) s)
    (φ.naturality (SimplexCategory.δ (1 : Fin 3)).op)).trans (congrArg _ hs)⟩

include hseg in
/-- A union of components closed under composition contains the triangles with sides in it. -/
theorem containsTriangles_of_segal : ContainsTriangles φ := fun t h => hseg t (h 2) (h 0)

variable {Y Y' : SimplicialObject (SimplicialObject SSet.{u})} {ψ : Y' ⟶ Y}

/-- An adjunction presented by a 4-simplex in unions of components closed under composition in
both directions is one in them when the components under its unit and counit are. -/
theorem isAdjunctionCell_of_edgeClass_mem (hψ : ∀ a b, IsComponentInclusion ((ψ.app a).app b))
    (hY : ∀ a b, SSet.KanComplex ((Y.obj a).obj b))
    (hseg : ∀ a (t : ((Y.obj a) _⦋2⦌) _⦋0⦌),
      ((Y.obj a).δ 2).app (op ⦋0⦌) t ∈ Set.range (((ψ.app a).app (op ⦋1⦌)).app (op ⦋0⦌)) →
      ((Y.obj a).δ 0).app (op ⦋0⦌) t ∈ Set.range (((ψ.app a).app (op ⦋1⦌)).app (op ⦋0⦌)) →
        t ∈ Set.range (((ψ.app a).app (op ⦋2⦌)).app (op ⦋0⦌)))
    (hcol : ∀ t : ((Y _⦋2⦌) _⦋1⦌) _⦋0⦌,
      ((Y.δ 2).app (op ⦋1⦌)).app (op ⦋0⦌) t ∈
          Set.range (((ψ.app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌)) →
      ((Y.δ 0).app (op ⦋1⦌)).app (op ⦋0⦌) t ∈
          Set.range (((ψ.app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌)) →
        t ∈ Set.range (((ψ.app (op ⦋2⦌)).app (op ⦋1⦌)).app (op ⦋0⦌)))
    (hc : IsCompleteSegalSpace (Y _⦋2⦌))
    {ω : ((Y' _⦋4⦌) _⦋0⦌) _⦋0⦌} {η ε : HoArrow (Y _⦋1⦌)}
    (h : UnitCounitCellOf Y (((ψ.app (op ⦋4⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) ω) η ε)
    (hη : η.edgeClass ∈ Set.range (SSet.mapπ₀ ((ψ.app (op ⦋1⦌)).app (op ⦋1⦌))))
    (hε : ε.edgeClass ∈ Set.range (SSet.mapπ₀ ((ψ.app (op ⦋1⦌)).app (op ⦋1⦌)))) :
    AdmitsAdjoints.IsAdjunctionCell Y' ω := by
  refine (unitCounitCell_iff_adjunctionArrows ω).2 ?_
  obtain ⟨T₁, T₂, η', ε', lη, εl, ηr, rε, hTs, hTt, hT, hT', -, -, -, -, hu, hv,
    ⟨C', hCs, hCt, hC, rfl, rfl⟩, ⟨D', hDs, hDt, rfl, hD, rfl⟩, ⟨A', hAs, hAt, rfl, hA, rfl⟩,
    ⟨B', hBs, hBt, hB, rfl, rfl⟩, ⟨z₁, hz, hz'⟩, ⟨z₂, hw, hw'⟩⟩ := h
  simp only [triangleOf_map] at hAs hAt hBs hBt hCs hCt hDs hDt hTs hTt
  simp only [edgeOf_map] at hA hB hC hD hz' hw'
  let M := fun a => Set.range (SSet.mapπ₀ ((ψ.app a).app (op ⦋1⦌)))
  have push : ∀ {a b : SimplexCategoryᵒᵖ} (f : a ⟶ b) (u : HoArrow (Y.obj a)),
      u.edgeClass ∈ M a → (u.map (Y.map f)).edgeClass ∈ M b := fun {a b} f u hu => by
    rw [FusionFieldTheory.edgeClass_map]
    exact mapπ₀_mem_range (congrArg (fun t => t.app (op ⦋1⦌)) (ψ.naturality f)) hu
  have comp : ∀ (a : SimplexCategoryᵒᵖ) {u v w : HoArrow (Y.obj a)},
      HoArrow.IsComposite u v w → u.edgeClass ∈ M a → v.edgeClass ∈ M a → w.edgeClass ∈ M a :=
    fun a => edgeClass_mem_range_of_isComposite (hψ a) (hseg a)
  have halves : ∀ u : HoArrow (Y _⦋2⦌), (u.map (Y.δ 2)).edgeClass ∈ M _ →
      (u.map (Y.δ 0)).edgeClass ∈ M _ → u.edgeClass ∈ M (op ⦋2⦌) := fun u h₂ h₀ => by
    rw [FusionFieldTheory.edgeClass_map] at h₂ h₀
    obtain ⟨t, ht⟩ := u.edgeClass.mk_surjective
    rw [← ht, SSet.mapπ₀_mk, π₀_mk_mem_range_iff (hψ _ _)] at h₂ h₀
    rw [← ht]
    exact (π₀_mk_mem_range_iff (hψ _ _)).2 (hcol t h₂ h₀)
  have hiso : ∀ u : HoArrow (Y _⦋2⦌), u.IsIso →
      u.src ∈ Set.range (((ψ.app (op ⦋2⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)) →
      u.edgeClass ∈ M (op ⦋2⦌) := fun u hu hs => by
    rw [edgeClass_of_isIso hc u hu]
    exact mapπ₀_mem_range ((ψ.app (op ⦋2⦌)).naturality (SimplexCategory.σ 0).op)
      ((π₀_mk_mem_range_iff (hψ _ _)).2 hs)
  have hT₁ : T₁.edgeClass ∈ M (op ⦋2⦌) :=
    hiso T₁ ⟨⟨T₂, hT⟩, T₂, hT'⟩ ⟨_, hTs.symm⟩
  have hT₂ : T₂.edgeClass ∈ M (op ⦋2⦌) := by
    refine hiso T₂ ⟨⟨T₁, ?_⟩, T₁, ?_⟩ ⟨_, (hT.endpoints.1.symm.trans hTt).symm⟩
    · rw [← hT.endpoints.1]
      exact hT'
    · rw [show T₂.tgt = T₁.src from hT'.endpoints.1]
      exact hT
  have hη' : (A'.map (Y.δ 2)).edgeClass ∈ M _ :=
    comp _ hu (push _ _ (push _ _ (push _ _ hT₂))) hη
  have hε' : (B'.map (Y.δ 0)).edgeClass ∈ M _ := comp _ hv (push _ _ hT₂) hε
  have idmem : ∀ {u : HoArrow (Y _⦋1⦌)} {e : ((Y' _⦋1⦌) _⦋0⦌) _⦋0⦌},
      u = HoArrow.id (((ψ.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) e) → u.edgeClass ∈ M _ :=
    fun {u e} he => he ▸ edgeClass_id_mem_range e
  have hA₁ := halves A' hη' (idmem hA)
  have hB₁ := halves B' (idmem hB) hε'
  have hC₁ := halves C' (idmem hC) hη
  have hD₁ := halves D' hε (idmem hD)
  have hz₁ := comp _ hz (push _ _ hA₁) (push _ _ hB₁)
  have hz₂ := comp _ hw (push _ _ hC₁) (push _ _ hD₁)
  have k : ∀ a (n : ℕ), SSet.KanComplex ((Y.obj a) _⦋n⦌) := fun a n => hY a _
  have lift : ∀ {a : SimplexCategoryᵒᵖ} (u : HoArrow (Y.obj a)) {x y : ((Y'.obj a) _⦋0⦌) _⦋0⦌},
      u.src = ((ψ.app a).app (op ⦋0⦌)).app (op ⦋0⦌) x →
      u.tgt = ((ψ.app a).app (op ⦋0⦌)).app (op ⦋0⦌) y → u.edgeClass ∈ M a →
      ∃ b : HoArrow (Y'.obj a), b.src = x ∧ b.tgt = y ∧ b.map (ψ.app a) = u :=
    fun {a} u x y hs ht hu => exists_hoArrow_map_eq (hψ a) u hs ht fun e he =>
      (π₀_mk_mem_range_iff (hψ a _)).1 (he ▸ hu)
  obtain ⟨A, Aa, Az, rfl⟩ := lift A' hAs hAt hA₁
  obtain ⟨B, Ba, Bz, rfl⟩ := lift B' hBs hBt hB₁
  obtain ⟨C, Ca, Cz, rfl⟩ := lift C' hCs hCt hC₁
  obtain ⟨D, Da, Dz, rfl⟩ := lift D' hDs hDt hD₁
  obtain ⟨T, Ta, Tz, rfl⟩ := lift T₁ hTs hTt hT₁
  obtain ⟨T', Ua, Uz, rfl⟩ := lift T₂ (x := triangleOf Y' ω 2 3 4) (y := triangleOf Y' ω 0 1 2)
    (hT.endpoints.1.symm.trans hTt) (hT'.endpoints.1.trans hTs) hT₂
  have hδ : ∀ (u : HoArrow (Y' _⦋2⦌)) (i : Fin 3),
      (u.map (ψ.app (op ⦋2⦌))).map (Y.δ i) = (u.map (Y'.δ i)).map (ψ.app (op ⦋1⦌)) :=
    fun u i => HoArrow.map_map_op ψ (SimplexCategory.δ i) u
  have hσ : ∀ u : HoArrow (Y' _⦋1⦌),
      ((u.map (ψ.app (op ⦋1⦌))).map (Y.δ 1)).map (Y.σ 0) =
        ((u.map (Y'.δ 1)).map (Y'.σ 0)).map (ψ.app (op ⦋1⦌)) := fun u =>
    (congrArg (HoArrow.map (Y.σ 0)) (HoArrow.map_map_op ψ (SimplexCategory.δ 1) u :
      (u.map (ψ.app (op ⦋1⦌))).map (Y.δ 1) = (u.map (Y'.δ 1)).map (ψ.app (op ⦋0⦌)))).trans
      (HoArrow.map_map_op ψ (SimplexCategory.σ 0) _)
  rw [hδ] at hA hB hC hD
  simp only [hδ, hσ] at hu hv hz hw hz' hw'
  obtain ⟨z, -, -, rfl⟩ := lift z₁
    (x := (A.map (Y'.δ 1)).src) (y := (B.map (Y'.δ 1)).tgt)
    (hz.endpoints.2.1.trans (HoArrow.src_map _ _))
    (hz.endpoints.2.2.trans (HoArrow.tgt_map _ _)) hz₁
  obtain ⟨w, -, -, rfl⟩ := lift z₂
    (x := (C.map (Y'.δ 1)).src) (y := (D.map (Y'.δ 1)).tgt)
    (hw.endpoints.2.1.trans (HoArrow.src_map _ _))
    (hw.endpoints.2.2.trans (HoArrow.tgt_map _ _)) hz₂
  rw [← HoArrow.map_id_arrow] at hA hB hC hD hz' hw'
  rw [HoArrow.src_map, ← HoArrow.map_id_arrow] at hT
  rw [HoArrow.tgt_map, ← HoArrow.map_id_arrow] at hT'
  have inj := fun a => hoArrow_map_injective (hψ a) (k a)
  have refl : ∀ (a : SimplexCategoryᵒᵖ) {u v w : HoArrow (Y'.obj a)},
      HoArrow.IsComposite (u.map (ψ.app a)) (v.map (ψ.app a)) (w.map (ψ.app a)) →
      HoArrow.IsComposite u v w :=
    fun a => isComposite_of_map (hψ a) (k a) (containsTriangles_of_segal (hseg a))
  exact ⟨A, B, C, D, T, T', Aa, Az, Ba, Bz, Ca, Cz, Da, Dz, Ta, Tz, refl _ hT, refl _ hT',
    inj _ hA, inj _ hB, inj _ hC, inj _ hD, refl _ hu, refl _ hv,
    ⟨z, refl _ hz, refl _ hz'⟩, ⟨w, refl _ hw, refl _ hw'⟩⟩

end CobordismLurie.DualizablePart
