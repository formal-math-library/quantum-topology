/-
Lifts of a coboundary on the two parts of a disconnected 4-manifold.
-/
import Canon.Lemmas.Manifold.OrientedBoundarySumMap
import Canon.Lemmas.RelativeCohomology.ClopenCover
import Canon.FurtherNotions.ConnectingLift

/-!
# Lifts on the parts of a 4-manifold

Cochains of a space with two open and closed parts are pairs of cochains of the parts.  So complex
lifts of the coboundaries of the restrictions of a class to two parts of a 3-manifold, in two
4-manifolds with these boundaries, make a lift in the disjoint union of the 4-manifolds.

## Main results

* `ComparisonTheorems.QuadraticLinking.exists_isConnectingLift_of_parts`
-/

open scoped Manifold
open Set AlgebraicTopology FurtherNotions Topology

noncomputable section

namespace ComparisonTheorems.QuadraticLinking

section Cochains

variable {R A X₁ X₂ Y : Type} [CommRing R] [AddCommGroup A] [Module R A] [TopologicalSpace X₁]
  [TopologicalSpace X₂] [TopologicalSpace Y] {f₁ : C(X₁, Y)} {f₂ : C(X₂, Y)} {n : ℕ}

/-- One of two complementary open parts is closed. -/
theorem isClopen_range_left (h₁ : IsOpenEmbedding f₁) (h₂ : IsOpenEmbedding f₂)
    (h : IsCompl (range f₁) (range f₂)) : IsClopen (range f₁) :=
  ⟨⟨h.compl_eq ▸ h₂.isOpen_range⟩, h₁.isOpen_range⟩

/-- Cochains are equal when their restrictions to both parts are. -/
theorem cochain_ext_of_parts (h₁ : IsOpenEmbedding f₁) (h₂ : IsOpenEmbedding f₂)
    (h : IsCompl (range f₁) (range f₂)) {φ ψ : singularCochain Y A n}
    (e₁ : singularCochainMap R A n f₁ φ = singularCochainMap R A n f₁ ψ)
    (e₂ : singularCochainMap R A n f₂ φ = singularCochainMap R A n f₂ ψ) : φ = ψ := by
  have e := singularCochainExtend_add_singularCochainExtend (R := R) (A := A) n f₁ f₂
    h₁.isEmbedding (isClopen_range_left h₁ h₂ h) h₂.isEmbedding (isClopen_range_left h₂ h₁ h.symm)
    h.disjoint fun y => h.sup_eq_top.ge (mem_univ y)
  rw [← e φ, ← e ψ, e₁, e₂]

/-- The extension by zero of a cochain of one part vanishes on the other. -/
theorem singularCochainMap_extend_eq_zero (h : Disjoint (range f₁) (range f₂))
    (φ : singularCochain X₂ A n) :
    singularCochainMap R A n f₁ (singularCochainExtend R A n f₂ φ) = 0 := by
  refine funext fun σ => singularCochainExtend_apply_of_not_exists (R := R) n f₂ _ _
    fun ⟨τ, hτ⟩ => ?_
  obtain ⟨s₀⟩ : Nonempty (stdSimplex ℝ (Fin (n + 1))) := inferInstance
  have e := congrArg (fun ρ => SingularSimplex.toMap ρ s₀) hτ
  simp only [toMap_toSSet_map] at e
  exact disjoint_left.1 h (mem_range_self _) ⟨_, e⟩

/-- The sum of the extensions by zero of two cochains restricts to the first of them. -/
theorem singularCochainMap_extend_add_extend (h₁ : IsOpenEmbedding f₁)
    (h : Disjoint (range f₁) (range f₂)) (φ₁ : singularCochain X₁ A n)
    (φ₂ : singularCochain X₂ A n) :
    singularCochainMap R A n f₁
      (singularCochainExtend R A n f₁ φ₁ + singularCochainExtend R A n f₂ φ₂) = φ₁ := by
  rw [map_add, singularCochainMap_singularCochainExtend n f₁ h₁.injective,
    singularCochainMap_extend_eq_zero h, add_zero]

/-- Cochains of the parts are the restrictions of a cochain. -/
theorem exists_cochain_of_parts (h₁ : IsOpenEmbedding f₁) (h₂ : IsOpenEmbedding f₂)
    (h : Disjoint (range f₁) (range f₂)) (φ₁ : singularCochain X₁ A n)
    (φ₂ : singularCochain X₂ A n) : ∃ φ : singularCochain Y A n,
      singularCochainMap R A n f₁ φ = φ₁ ∧ singularCochainMap R A n f₂ φ = φ₂ :=
  ⟨_, singularCochainMap_extend_add_extend h₁ h φ₁ φ₂,
    (congrArg _ (add_comm _ _)).trans (singularCochainMap_extend_add_extend h₂ h.symm φ₂ φ₁)⟩

end Cochains

/-- **Lifts on the parts make a lift.** -/
theorem exists_isConnectingLift_of_parts {M₁ M₂ M W₁ W₂ : Type} [TopologicalSpace M₁]
    [TopologicalSpace M₂] [TopologicalSpace M] [TopologicalSpace W₁] [TopologicalSpace W₂]
    [ChartedSpace (EuclideanHalfSpace 4) W₁] [ChartedSpace (EuclideanHalfSpace 4) W₂]
    {i₁ : C(M₁, M)} {i₂ : C(M₂, M)} (hi₁ : IsOpenEmbedding i₁) (hi₂ : IsOpenEmbedding i₂)
    (hi : IsCompl (range i₁) (range i₂)) {j₁ : C(M₁, W₁)} {j₂ : C(M₂, W₂)} {j : C(M, W₁ ⊕ W₂)}
    (hj₁ : ∀ x, j (i₁ x) = .inl (j₁ x)) (hj₂ : ∀ x, j (i₂ x) = .inr (j₂ x)) {a : ℂ}
    {u : singularCohomologyB ℤ M (ℂ ⧸ AddSubgroup.zmultiples a) 1}
    {y₁ : relativeCocycles ℂ W₁ ℂ ((𝓡∂ 4).boundary W₁) 2}
    {y₂ : relativeCocycles ℂ W₂ ℂ ((𝓡∂ 4).boundary W₂) 2}
    (hy₁ : IsConnectingLift j₁ (singularCohomologyB.map ℤ _ 1 i₁ u) y₁)
    (hy₂ : IsConnectingLift j₂ (singularCohomologyB.map ℤ _ 1 i₂ u) y₂) :
    ∃ y, IsConnectingLift j u y := by
  let k₁ : C(W₁, W₁ ⊕ W₂) := ⟨Sum.inl, continuous_inl⟩
  let k₂ : C(W₂, W₁ ⊕ W₂) := ⟨Sum.inr, continuous_inr⟩
  have hk₁ : IsOpenEmbedding k₁ := .inl
  have hk₂ : IsOpenEmbedding k₂ := .inr
  have hk : IsCompl (range k₁) (range k₂) := isCompl_range_inl_range_inr
  replace hj₁ : j.comp i₁ = k₁.comp j₁ := ContinuousMap.ext hj₁
  replace hj₂ : j.comp i₂ = k₂.comp j₂ := ContinuousMap.ext hj₂
  obtain ⟨b₁, w₁, hb₁, hw₁, hx₁⟩ := hy₁
  obtain ⟨b₂, w₂, hb₂, hw₂, hx₂⟩ := hy₂
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ u
  obtain ⟨g₁, hg₁⟩ := (Submodule.Quotient.eq _).1 hw₁
  obtain ⟨g₂, hg₂⟩ := (Submodule.Quotient.eq _).1 hw₂
  obtain ⟨b, hkb₁, hkb₂⟩ := exists_cochain_of_parts (R := ℤ) hk₁ hk₂ hk.disjoint b₁ b₂
  obtain ⟨g, hig₁, hig₂⟩ := exists_cochain_of_parts (R := ℤ) hi₁ hi₂ hi.disjoint g₁ g₂
  have hs₁ : k₁ ⁻¹' (𝓡∂ 4).boundary (W₁ ⊕ W₂) ⊆ (𝓡∂ 4).boundary W₁ := fun p hp =>
    (Manifold.Orientation.isBoundaryPoint_inl_iff p).1 hp
  have hs₂ : k₂ ⁻¹' (𝓡∂ 4).boundary (W₁ ⊕ W₂) ⊆ (𝓡∂ 4).boundary W₂ := fun p hp =>
    (Manifold.Orientation.isBoundaryPoint_inr_iff p).1 hp
  let y := relativeCocycleExtend ℂ ℂ 2 k₁ hk₁.isEmbedding (isClopen_range_left hk₁ hk₂ hk) hs₁ y₁ +
    relativeCocycleExtend ℂ ℂ 2 k₂ hk₂.isEmbedding (isClopen_range_left hk₂ hk₁ hk.symm) hs₂ y₂
  have hy₁ : singularCochainMap ℂ ℂ 2 k₁ y.1 = y₁.1 :=
    singularCochainMap_extend_add_extend hk₁ hk.disjoint y₁.1 y₂.1
  have hy₂ : singularCochainMap ℂ ℂ 2 k₂ y.1 = y₂.1 := (congrArg _ (add_comm _ _)).trans
    (singularCochainMap_extend_add_extend hk₂ hk.disjoint.symm y₂.1 y₁.1)
  have e : singularCochainMap ℤ _ 1 j b = w.1 + singularCoboundary ℤ M _ 0 g := by
    refine cochain_ext_of_parts (R := ℤ) hi₁ hi₂ hi ?_ ?_
    · rw [← LinearMap.comp_apply, ← singularCochainMap_comp, hj₁, singularCochainMap_comp,
        LinearMap.comp_apply, hkb₁, hb₁, map_add, singularCochainMap_singularCoboundary, hig₁, hg₁]
      exact (add_sub_cancel _ _).symm
    · rw [← LinearMap.comp_apply, ← singularCochainMap_comp, hj₂, singularCochainMap_comp,
        LinearMap.comp_apply, hkb₂, hb₂, map_add, singularCochainMap_singularCoboundary, hig₂, hg₂]
      exact (add_sub_cancel _ _).symm
  refine ⟨y, b, ⟨_, add_mem w.2 (mem_singularCocycles_iff.2
      (singularCoboundary_singularCoboundary ..))⟩, e,
    (Submodule.Quotient.eq _).2 ⟨g, (add_sub_cancel_left _ _).symm⟩,
    congrFun (cochain_ext_of_parts (R := ℤ) hk₁ hk₂ hk
      (ψ := fun s => ((y.1 s : ℂ) : ℂ ⧸ AddSubgroup.zmultiples a)) ?_ ?_)⟩
  · rw [singularCochainMap_singularCoboundary, hkb₁]
    exact funext fun s => (hx₁ s).trans (congrArg _ (congrFun hy₁ s).symm)
  · rw [singularCochainMap_singularCoboundary, hkb₂]
    exact funext fun s => (hx₂ s).trans (congrArg _ (congrFun hy₂ s).symm)

end ComparisonTheorems.QuadraticLinking

end
