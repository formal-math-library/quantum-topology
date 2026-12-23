/-
The union of two cylinders is a cylinder.
-/
import Canon.CGP.Cylinder

/-!
# The union of two cylinders is a cylinder

## Main results

* `CGP.IsCylinderMap.exists_sum`: the disjoint union of two cylinders is identified with every
  cylinder over the disjoint union.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB Set

noncomputable section

namespace CGP

variable {r : ℕ}

/-- The disjoint union of two bordisms identified with the cylinders over `N` and `N'`, with
their incoming ends read through `f` and `f'`, is identified with every bordism identified with
the cylinder over `N ⊔ N'` with its incoming end read through `f ⊔ f'`: there is a
diffeomorphism which preserves the orientation and the collars near the boundary and which, read
in the cylinders, is the inclusion of `[0, 1] × N` and of `[0, 1] × N'` into
`[0, 1] × (N ⊔ N')`. -/
theorem IsCylinderMap.exists_sum {m : ℕ} {M N M' N' : ClosedOrientedManifold m}
    {W : BordismB M N} {W' : BordismB M' N'} {V : BordismB (M.sum M') (N.sum N')}
    {f : M.carrier → N.carrier} {f' : M'.carrier → N'.carrier}
    {ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), (𝓡∂ 1).prod (𝓡 m)⟯ (Icc (0 : ℝ) 1 × N.carrier)}
    {ψ' : W'.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), (𝓡∂ 1).prod (𝓡 m)⟯ (Icc (0 : ℝ) 1 × N'.carrier)}
    {χ : V.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), (𝓡∂ 1).prod (𝓡 m)⟯ (Icc (0 : ℝ) 1 × (N.sum N').carrier)}
    (h : IsCylinderMap W f ψ) (h' : IsCylinderMap W' f' ψ')
    (hV : IsCylinderMap V (Sum.map f f') χ) :
    ∃ Ψ : (W.sum W').carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ V.carrier,
      IsBordismEquiv (W.sum W') V Ψ ∧
      (∀ x : W.carrier, χ (Ψ (Sum.inl x)) = ((ψ x).1, Sum.inl (ψ x).2)) ∧
      ∀ x : W'.carrier, χ (Ψ (Sum.inr x)) = ((ψ' x).1, Sum.inr (ψ' x).2) := by
  let d := (Diffeomorph.prodSumDistrib (𝓡 m) (𝓡∂ 1) N.carrier N'.carrier (Icc (0 : ℝ) 1)
    ∞).symm
  let Ψ : (W.sum W').carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ V.carrier :=
    ((Diffeomorph.sumCongrModel ψ ψ').trans d).trans χ.symm
  have hl : ∀ x : W.carrier, Ψ (Sum.inl x) = χ.symm ((ψ x).1, Sum.inl (ψ x).2) := fun x => rfl
  have hr : ∀ x : W'.carrier, Ψ (Sum.inr x) = χ.symm ((ψ' x).1, Sum.inr (ψ' x).2) := fun x => rfl
  obtain ⟨ho, ε, hε, hin, hout⟩ := h
  obtain ⟨ho', ε', hε', hin', hout'⟩ := h'
  obtain ⟨hoV, εV, hεV, hinV, houtV⟩ := hV
  refine ⟨Ψ, ⟨?_, ⟨min ε (min ε' εV), lt_min hε (lt_min hε' hεV), ?_⟩,
    ⟨min ε (min ε' εV), lt_min hε (lt_min hε' hεV), ?_⟩⟩,
    fun x => (congrArg χ (hl x)).trans (χ.apply_symm_apply _),
    fun x => (congrArg χ (hr x)).trans (χ.apply_symm_apply _)⟩
  · have hχ := (Manifold.Orientation.preserves_prod_sum_iff (Manifold.Orientation.icc 0 1)
      N.orientation N'.orientation V.orientation χ.symm).1 hoV.diffeomorph_symm
    refine (Manifold.Orientation.preserves_sum_iff W.orientation W'.orientation V.orientation
      Ψ).2 ⟨fun x => ?_, fun x => ?_⟩
    · have hd : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1))
          (χ.symm ∘ Prod.map id Sum.inl) (ψ x) :=
        (Manifold.mdifferentiableAt_comp_prodMap_id_inl χ.symm (ψ x).1 (ψ x).2).2
          (χ.symm.mdifferentiable (by simp) _)
      have key := Manifold.Orientation.PreservesAt.comp (hχ.1 (ψ x)) (ho x) hd
        (ψ.mdifferentiable (by simp) _)
      exact key
    · have hd : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1))
          (χ.symm ∘ Prod.map id Sum.inr) (ψ' x) :=
        (Manifold.mdifferentiableAt_comp_prodMap_id_inr χ.symm (ψ' x).1 (ψ' x).2).2
          (χ.symm.mdifferentiable (by simp) _)
      have key := Manifold.Orientation.PreservesAt.comp (hχ.2 (ψ' x)) (ho' x) hd
        (ψ'.mdifferentiable (by simp) _)
      exact key
  · rintro ⟨u, y | y⟩ hp
    · have h1 := hin (u, y) (hp.trans_le (min_le_left _ _))
      have h2 := hinV (u, Sum.inl y) (hp.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
      change Ψ (Sum.inl (W.inCollar (u, y))) = V.inCollar (u, Sum.inl y)
      rw [hl]
      refine χ.injective ((χ.apply_symm_apply _).trans ?_)
      exact Prod.ext (Subtype.ext (h1.1.trans h2.1.symm)) ((congrArg Sum.inl h1.2).trans h2.2.symm)
    · have h1 := hin' (u, y) (hp.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
      have h2 := hinV (u, Sum.inr y) (hp.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
      change Ψ (Sum.inr (W'.inCollar (u, y))) = V.inCollar (u, Sum.inr y)
      rw [hr]
      refine χ.injective ((χ.apply_symm_apply _).trans ?_)
      exact Prod.ext (Subtype.ext (h1.1.trans h2.1.symm)) ((congrArg Sum.inr h1.2).trans h2.2.symm)
  · rintro ⟨u, y | y⟩ hp
    · have h1 := hout (u, y) (hp.trans_le (min_le_left _ _))
      have h2 := houtV (u, Sum.inl y) (hp.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
      change Ψ (Sum.inl (W.outCollar (u, y))) = V.outCollar (u, Sum.inl y)
      rw [hl]
      refine χ.injective ((χ.apply_symm_apply _).trans ?_)
      exact Prod.ext (Subtype.ext (h1.1.trans h2.1.symm)) ((congrArg Sum.inl h1.2).trans h2.2.symm)
    · have h1 := hout' (u, y) (hp.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
      have h2 := houtV (u, Sum.inr y) (hp.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
      change Ψ (Sum.inr (W'.outCollar (u, y))) = V.outCollar (u, Sum.inr y)
      rw [hr]
      refine χ.injective ((χ.apply_symm_apply _).trans ?_)
      exact Prod.ext (Subtype.ext (h1.1.trans h2.1.symm)) ((congrArg Sum.inr h1.2).trans h2.2.symm)

end CGP
