/-
The `1 ⊠ 1` isomorphism is the inverse of the only positive isometry.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.VacuumFusion.FusedStandardForm

/-!
# Positive isometries into the fusion of two vacuum sectors

Conformal nets III builds the `1 ⊠ 1` isomorphism from the side of `H₀(D ⊛ E)`. The inclusion of the
algebra of `D ⊛ E` in a larger one gives an isometry of standard spaces, canonical unitaries take it
to the fusion `H₀(D) ⊠ H₀(E)`, and at the end it turns out to be onto. All these maps are linear
over both halves of the circle and carry cones into cones. There is just one isometry with these two
properties, and it is the inverse of the positive unitary.

## Main definitions

* `FieldTheoryResults.ConformalNets.IsPositiveIsometry`: positive isometries into the fusion.

## Main results

* `FieldTheoryResults.ConformalNets.IsFusedStandardForm.isPositiveIsometry`: isometries that carry the cone
  into the cone of the fusion are positive.
* `FieldTheoryResults.ConformalNets.IsPositiveIsometry.comp_eq`: the positive unitary undoes every positive
  isometry.
* `FieldTheoryResults.ConformalNets.VacuumFusion.isPositiveIsometry_iff`: the inverse of the `1 ⊠ 1`
  isomorphism is the only positive isometry.
-/

open CategoryTheory VonNeumannAlgebra ConformalNet
open scoped InnerProductSpace ComplexOrder

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

/-- **A bilinear isometry that is positive against a total part of the cone is the identity.** -/
theorem eq_self_of_inner_nonneg {L : Type} [NormedAddCommGroup L] [InnerProductSpace ℂ L]
    [CompleteSpace L] {M : VonNeumannAlgebra L} (S : StandardForm M)
    (z : S.space →ₗᵢ[ℂ] S.space) (hz : ∀ x v, z (S.rep x v) = S.rep x (z v))
    (hz' : ∀ y v, z ((S.right y).unop v) = (S.right y).unop (z v)) {P : Set S.space}
    (hP : ∀ ξ ∈ P, ξ ∈ S.cone ∧ ∀ v ∈ S.cone, 0 ≤ ⟪ξ, z v⟫_ℂ)
    (hd : Dense (Submodule.span ℂ P : Set S.space)) (v : S.space) : z v = v := by
  let Z : S.space →L[ℂ] S.space := z.toContinuousLinearMap
  obtain ⟨y, hy⟩ := (S.mem_commutant Z).1 fun g hg => by
    obtain ⟨x, rfl⟩ := hg
    exact ContinuousLinearMap.ext fun v => (hz x v).symm
  -- the adjoint is the right action of `y*`, so it is an isometry too
  have hadj : (S.right (star y)).unop = ContinuousLinearMap.adjoint Z := by
    rw [map_star, MulOpposite.unop_star, hy, ContinuousLinearMap.star_eq_adjoint]
  have h₁ : ∀ w, ContinuousLinearMap.adjoint Z (z w) = w := fun w => ext_inner_right ℂ fun u => by
    rw [ContinuousLinearMap.adjoint_inner_left]
    exact z.inner_map_map w u
  have h₂ : ∀ w, z (ContinuousLinearMap.adjoint Z w) = w := fun w => by
    rw [← hadj, hz', hadj, h₁]
  let z' : S.space →ₗᵢ[ℂ] S.space :=
    ⟨(ContinuousLinearMap.adjoint Z).toLinearMap, fun w => by
      rw [← z.norm_map]
      exact congrArg norm (h₂ w)⟩
  have h := eq_self_of_commute_of_mem_cone S z' (fun x w => by
    show ContinuousLinearMap.adjoint Z (S.rep x w) = S.rep x (ContinuousLinearMap.adjoint Z w)
    rw [← hadj]
    exact DFunLike.congr_fun ((S.mem_commutant _).2 ⟨star y, rfl⟩ (S.rep x) ⟨x, rfl⟩).symm w)
    (P := P) (fun ξ hξ => ⟨(hP ξ hξ).1, by
      rw [S.cone_eq]
      intro w hw
      show 0 ≤ ⟪ContinuousLinearMap.adjoint Z ξ, w⟫_ℂ
      rw [ContinuousLinearMap.adjoint_inner_left]
      exact (hP ξ hξ).2 w hw⟩) hd v
  conv_lhs => rw [← h]
  exact h₂ v

/-- The morphism `f` from the vacuum sector of `D ⊛ E` to the fusion of those of `D` and `E` is an
isometry over the identity of this defect, and it is positive: the values on the cone have inner
products with the products `ξ ⊠ η` of positive vectors that are not negative. It need not be
onto. -/
def IsPositiveIsometry (O : Operations) {A B C : FiniteNet} (D : Defect A B) (E : Defect B C)
    (f : (⟨A, C, O.comp D E, O.comp D E, O.vacuum (O.comp D E)⟩ : SectorObj) ⟶
      ⟨A, C, O.comp D E, O.comp D E, O.horizontal (O.vacuum D) (O.vacuum E)⟩) : Prop :=
  (SectorObj.upperFunctor.map f = 𝟙 (⟨A, C, O.comp D E⟩ : DefectObj) ∧
      SectorObj.lowerFunctor.map f = 𝟙 (⟨A, C, O.comp D E⟩ : DefectObj)) ∧
    (∀ v, ‖f.toCLM v‖ = ‖v‖) ∧
    ∀ v ∈ (O.standard (O.comp D E)).cone, ∀ w ∈ positiveProducts O D E,
      0 ≤ ⟪w, f.toCLM (O.vacuumIso (O.comp D E) v)⟫_ℂ

variable {O : Operations} {A B C : FiniteNet} {D : Defect A B} {E : Defect B C}
  {f : (⟨A, C, O.comp D E, O.comp D E, O.horizontal (O.vacuum D) (O.vacuum E)⟩ : SectorObj) ⟶
    ⟨A, C, O.comp D E, O.comp D E, O.vacuum (O.comp D E)⟩}
  {g : (⟨A, C, O.comp D E, O.comp D E, O.vacuum (O.comp D E)⟩ : SectorObj) ⟶
    ⟨A, C, O.comp D E, O.comp D E, O.horizontal (O.vacuum D) (O.vacuum E)⟩}

/-- A morphism of sectors over the identities of the two defects is linear over both halves of the
circle. -/
theorem toCLM_linear {F : Defect A C} {X Y : DefectSector F F}
    {T : (⟨A, C, F, F, X⟩ : SectorObj) ⟶ ⟨A, C, F, F, Y⟩}
    (hu : SectorObj.upperFunctor.map T = 𝟙 (⟨A, C, F⟩ : DefectObj))
    (hl : SectorObj.lowerFunctor.map T = 𝟙 (⟨A, C, F⟩ : DefectObj)) :
    (∀ x v, T.toCLM (X.sector.toBimodule.left x v) = Y.sector.toBimodule.left x (T.toCLM v)) ∧
      ∀ y v, T.toCLM ((X.sector.toBimodule.right y).unop v) =
        (Y.sector.toBimodule.right y).unop (T.toCLM v) :=
  ⟨fun x => DFunLike.congr_fun ((T.comm_upper _ BiInterval.isUpper_standard x).trans
    (congrArg (fun y => Y.sector.upper _ BiInterval.isUpper_standard y ∘L T.toCLM)
      (congrArg (fun q : DefectHom _ _ => q.iso.hom _ x) hu :))),
    fun y => DFunLike.congr_fun ((T.comm_lower _ BiInterval.isLower_standard_reverse
      (F.net.map BiInterval.standard.flip y)).trans
      (congrArg (fun y => Y.sector.lower _ BiInterval.isLower_standard_reverse y ∘L T.toCLM)
        (congrArg (fun q : DefectHom _ _ => q.iso.hom _ (F.net.map BiInterval.standard.flip y))
          hl :)))⟩

/-- **An isometry that carries the cone into the cone of the fusion is positive.** -/
theorem IsFusedStandardForm.isPositiveIsometry
    {T : StandardForm ((O.comp D E).net.alg BiInterval.standard).alg}
    {W : T.space ≃ₗᵢ[ℂ] (O.horizontal (O.vacuum D) (O.vacuum E)).sector.space}
    (h : IsFusedStandardForm O D E T W)
    (hg : SectorObj.upperFunctor.map g = 𝟙 (⟨A, C, O.comp D E⟩ : DefectObj) ∧
      SectorObj.lowerFunctor.map g = 𝟙 (⟨A, C, O.comp D E⟩ : DefectObj))
    (hn : ∀ v, ‖g.toCLM v‖ = ‖v‖) (hc : ∀ v ∈ (O.standard (O.comp D E)).cone,
      W.symm (g.toCLM (O.vacuumIso (O.comp D E) v)) ∈ T.cone) : IsPositiveIsometry O D E g := by
  refine ⟨hg, hn, fun v hv w hw => ?_⟩
  have hw' := h.mem_cone (v := W.symm w) ((W.apply_symm_apply w).symm ▸ hw)
  rw [T.cone_eq] at hw'
  exact (hw' _ (hc v hv)).trans_eq (W.symm.inner_map_map _ _)

/-- **The positive unitary undoes every positive isometry.** So a positive isometry is onto. -/
theorem IsPositiveIsometry.comp_eq (hg : IsPositiveIsometry O D E g)
    (hf : IsPositiveUnitary O D E f) : g ≫ f = 𝟙 _ := by
  obtain ⟨⟨hu, hl⟩, hn, hpos⟩ := hg
  obtain ⟨W, hW⟩ := hf.2.1
  let u := O.vacuumIso (O.comp D E)
  obtain ⟨hs, hs'⟩ := O.isBimoduleUnitary_vacuumIso (O.comp D E)
  have hu' : SectorObj.upperFunctor.map (g ≫ f) = 𝟙 (⟨A, C, O.comp D E⟩ : DefectObj) :=
    (congrArg₂ (fun a b : (⟨A, C, O.comp D E⟩ : DefectObj) ⟶ ⟨A, C, O.comp D E⟩ => a ≫ b) hu
      hf.1.1).trans (Category.comp_id _)
  have hl' : SectorObj.lowerFunctor.map (g ≫ f) = 𝟙 (⟨A, C, O.comp D E⟩ : DefectObj) :=
    (congrArg₂ (fun a b : (⟨A, C, O.comp D E⟩ : DefectObj) ⟶ ⟨A, C, O.comp D E⟩ => a ≫ b) hl
      hf.1.2).trans (Category.comp_id _)
  obtain ⟨hx, hy⟩ := toCLM_linear hu' hl'
  let z : (O.standard (O.comp D E)).space →ₗᵢ[ℂ] (O.standard (O.comp D E)).space :=
    ⟨((u.symm.toContinuousLinearEquiv : _ →L[ℂ] _) ∘L (g ≫ f).toCLM ∘L
      (u.toContinuousLinearEquiv : _ →L[ℂ] _)).toLinearMap, fun w => by
      show ‖u.symm (f.toCLM (g.toCLM (u w)))‖ = ‖w‖
      rw [u.symm.norm_map, hW, W.norm_map, hn, u.norm_map]⟩
  have hz : ∀ w, u (z w) = (g ≫ f).toCLM (u w) := fun w => u.apply_symm_apply _
  refine Operations.sectorHom_eq hu' hl' fun v => ?_
  have key := eq_self_of_inner_nonneg (O.standard (O.comp D E)) z
    (fun x w => u.injective ((hz _).trans ((congrArg (g ≫ f).toCLM (hs x w)).trans
      ((hx x _).trans ((congrArg _ (hz w).symm).trans (hs x _).symm)))))
    (fun y w => u.injective ((hz _).trans ((congrArg (g ≫ f).toCLM (hs' y w)).trans
      ((hy y _).trans ((congrArg _ (hz w).symm).trans (hs' y _).symm)))))
    (P := (u.trans W.symm) ⁻¹' positiveProducts O D E) (fun w hw => ?_)
    (dense_span_preimage _ dense_positiveProducts) (u.symm v)
  · rw [← u.apply_symm_apply v, ← hz, key]
    rfl
  · have hw' : f.toCLM (W.symm (u w)) = u w := (hW _).trans (W.apply_symm_apply _)
    refine ⟨u.symm_apply_apply w ▸ hw' ▸ hf.mem_cone hw, fun v hv => ?_⟩
    rw [← u.inner_map_map, hz]
    have h := hpos v hv _ hw
    rw [← W.inner_map_map] at h
    exact h.trans_eq (congrArg₂ _ (W.apply_symm_apply _) (hW _).symm)

/-- **The inverse of the positive unitary is a positive isometry.** -/
theorem IsPositiveUnitary.isPositiveIsometry (hf : IsPositiveUnitary O D E f) (h : f ≫ g = 𝟙 _) :
    IsPositiveIsometry O D E g := by
  obtain ⟨W, hW⟩ := hf.2.1
  have hg : ∀ v, g.toCLM (W v) = v := fun v =>
    (congrArg g.toCLM (hW v).symm).trans (DFunLike.congr_fun (congrArg SectorHom.toCLM h) v)
  refine ⟨⟨?_, ?_⟩, fun v => ?_, fun v hv w hw => ?_⟩
  · exact (Category.id_comp _).symm.trans ((congrArg (fun a : (⟨A, C, O.comp D E⟩ : DefectObj) ⟶
      ⟨A, C, O.comp D E⟩ => a ≫ SectorObj.upperFunctor.map g) hf.1.1.symm).trans
        (congrArg SectorObj.upperFunctor.map h))
  · exact (Category.id_comp _).symm.trans ((congrArg (fun a : (⟨A, C, O.comp D E⟩ : DefectObj) ⟶
      ⟨A, C, O.comp D E⟩ => a ≫ SectorObj.lowerFunctor.map g) hf.1.2.symm).trans
        (congrArg SectorObj.lowerFunctor.map h))
  · rw [← W.apply_symm_apply v, hg, W.norm_map]
  · have hc := hf.mem_cone hw
    rw [(O.standard (O.comp D E)).cone_eq] at hc
    have h := hc v hv
    rw [← (O.vacuumIso (O.comp D E)).inner_map_map, LinearIsometryEquiv.apply_symm_apply, hW,
      ← W.apply_symm_apply (O.vacuumIso (O.comp D E) v), W.inner_map_map] at h
    rwa [← W.apply_symm_apply (O.vacuumIso (O.comp D E) v), hg]

/-- **The inverse of the `1 ⊠ 1` isomorphism is the only positive isometry.** -/
theorem VacuumFusion.isPositiveIsometry_iff (Ω : VacuumFusion O) :
    IsPositiveIsometry O D E g ↔ Ω.hom D E ≫ g = 𝟙 _ := by
  have := Ω.isIso_hom D E
  refine ⟨fun h => ?_, fun h => (Ω.isPositiveUnitary D E).isPositiveIsometry h⟩
  rw [IsIso.eq_inv_of_inv_hom_id (h.comp_eq (Ω.isPositiveUnitary D E)), IsIso.hom_inv_id]

end FieldTheoryResults.ConformalNets

end
