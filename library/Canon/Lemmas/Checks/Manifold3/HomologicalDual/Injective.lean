/-
A real class of degree one of a compact 3-manifold is determined by its Poincaré–Lefschetz dual.
-/
import Canon.Lemmas.BordismPresentation.Signature.Wall.Duality
import Canon.Lemmas.Manifold.InteriorPush
import Canon.Lemmas.SingularHomology.ChainSupport
import Canon.Manifold3.RealLefschetzDual

/-!
# The Poincaré–Lefschetz dual determines the class

Let `N` be a compact connected oriented 3-manifold, with or without boundary.  Two classes of
`H¹(N; ℝ)` whose cap products with the fundamental class agree in `H₂(N, ∂N; ℝ)` are equal: they
have the same cup products with the classes with compact support in the interior, so they are equal
by Poincaré duality of the interior, into which `N` can be pushed.

## Main result

* `Checks.HomologicalDual.isRealLefschetzDual_injective`: the dual determines the class.
-/

open AlgebraicTopology CategoryTheory Manifold3 Opposite Set Simplicial TopologicalSpace
open BordismPresentation.SignatureLayer (exists_isVanishingOn_sub_of_forall_cup_eq_zero)
open scoped Manifold

noncomputable section

namespace Checks.HomologicalDual

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
  {μ ν : singularChain N 3} {α β : singularCochain N ℝ 1} {χ : singularCochain N ℝ 2}

/-- The cup products with a relative cocycle take equal values on two chains whose cap products have
one class relative to the boundary. -/
theorem linearCombination_cup_eq_of_cycleClass_eq
    (hα : IsCycle ℝ (relativeChainComplex ℝ (univ : Set N) ((𝓡∂ 3).boundary N) (subset_univ _)) 2
      (relativeCap α μ))
    (hβ : IsCycle ℝ (relativeChainComplex ℝ (univ : Set N) ((𝓡∂ 3).boundary N) (subset_univ _)) 2
      (relativeCap β ν))
    (h : cycleClass ℝ (relativeChainComplex ℝ (univ : Set N) ((𝓡∂ 3).boundary N) (subset_univ _)) 2
        (relativeCap α μ) =
      cycleClass ℝ (relativeChainComplex ℝ (univ : Set N) ((𝓡∂ 3).boundary N) (subset_univ _)) 2
        (relativeCap β ν))
    (hχ : singularCoboundary ℝ N ℝ 2 χ = 0) (hb : IsVanishingOn χ ((𝓡∂ 3).boundary N)) :
    Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℝ ℝ) 1 2 3 α χ) μ =
      Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℝ ℝ) 1 2 3 β χ) ν := by
  let i : C((univ : Set N), N) := ⟨Subtype.val, continuous_subtype_val⟩
  let s (σ : (TopCat.toSSet.obj (TopCat.of N)) _⦋3⦌) :
      C(stdSimplex ℝ (Fin 3), (univ : Set N)) :=
    ⟨fun t => ⟨SingularSimplex.toMap ((TopCat.toSSet.obj (TopCat.of N)).map (backFace 2 3).op σ) t,
      mem_univ _⟩, (SingularSimplex.toMap
        ((TopCat.toSSet.obj (TopCat.of N)).map (backFace 2 3).op σ)).continuous.subtype_mk _⟩
  -- the cap product as an absolute chain
  let c (α : singularCochain N ℝ 1) (μ : singularChain N 3) :
      (singularChainComplexB ℝ (univ : Set N)).X 2 := μ.sum fun σ a =>
    ((a : ℝ) * α ((TopCat.toSSet.obj (TopCat.of N)).map (frontFace 1 3).op σ)) •
      singularChainComplexB.ofSimplex ℝ 2 (s σ)
  have hcap (α μ) : ((toRelativeChainComplex ℝ (univ : Set N) ((𝓡∂ 3).boundary N)
      (subset_univ _)).f 2).hom (c α μ) = relativeCap α μ := by
    rw [map_finsuppSum]
    exact Finsupp.sum_congr fun σ _ => map_smul _ _ _
  rw [← hcap] at hα hβ
  rw [← hcap α, ← hcap β] at h
  obtain ⟨e, b, heb⟩ := exists_sub_eq_d_add_inclusionChainMap ℝ 2 univ _ _ _ _ hα hβ h
  -- the linear map given by `χ`
  obtain ⟨L, hL⟩ := exists_linearMap_ofSimplex ℝ 2 (N := ℝ)
    fun t : C(stdSimplex ℝ (Fin 3), (univ : Set N)) => χ (SingularSimplex.ofMap (i.comp t))
  have hd : L (((singularChainComplexB ℝ (univ : Set N)).d 3 2).hom e) = 0 := by
    rw [← LinearMap.comp_apply, linearMap_singularChain_eq_sum]
    refine Finset.sum_eq_zero fun σ _ => smul_eq_zero_of_right _ ?_
    rw [LinearMap.comp_apply, singularChainComplexB.d_ofSimplex, map_sum]
    have h1 := congrFun hχ (SingularSimplex.ofMap
      (i.comp (TopCat.toSSetObjEquiv (TopCat.of (univ : Set N)) (op ⦋3⦌) σ)))
    rw [singularCoboundary_apply_eq_sum] at h1
    refine (Finset.sum_congr rfl fun j _ => ?_).trans h1
    rw [map_zsmul, hL]
    rfl
  have hi : L (((inclusionChainMap ℝ (univ : Set N) ((𝓡∂ 3).boundary N) (subset_univ _)).f 2).hom
      b) = 0 := by
    rw [← LinearMap.comp_apply, linearMap_singularChain_eq_sum]
    refine Finset.sum_eq_zero fun σ _ => smul_eq_zero_of_right _ ?_
    rw [LinearMap.comp_apply, inclusionChainMap, singularChainComplexB.map_ofSimplex, hL]
    refine hb _ fun t => ?_
    rw [SingularSimplex.toMap_ofMap]
    exact (TopCat.toSSetObjEquiv (TopCat.of ((𝓡∂ 3).boundary N)) (op ⦋2⦌) σ t).2
  have hLc (α μ) : L (c α μ) =
      Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℝ ℝ) 1 2 3 α χ) μ := by
    rw [map_finsuppSum, Finsupp.linearCombination_apply]
    refine Finsupp.sum_congr fun σ _ => ?_
    rw [map_smul, hL, cochainCupAux_apply, smul_eq_mul, mul_assoc, ← zsmul_eq_mul]
    rfl
  rw [← hLc, ← hLc, ← sub_eq_zero, ← map_sub, heb, map_add, hd, hi, add_zero]

variable [T2Space N] [IsManifold (𝓡∂ 3) 1 N] {o : Manifold.Orientation (𝓡∂ 3) N}

/-- The cup product with a cocycle with compact support in the interior takes one value on all
fundamental cycles. -/
theorem linearCombination_cup_eq_of_isFundamentalCycle (hμ : Manifold.IsFundamentalCycle o μ)
    (hν : Manifold.IsFundamentalCycle o ν) (hα : singularCoboundary ℝ N ℝ 1 α = 0)
    (hχ : singularCoboundary ℝ N ℝ 2 χ = 0) (h : HasCompactSupportIn χ ((𝓡∂ 3).interior N)) :
    Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℝ ℝ) 1 2 3 α χ) μ =
      Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℝ ℝ) 1 2 3 α χ) ν := by
  obtain ⟨K, hK, hKi, hχK⟩ := h
  have hKb : (𝓡∂ 3).boundary N ⊆ Kᶜ := fun x hx hxK =>
    ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint x).1 (hKi hxK) hx
  obtain ⟨w, u, hu, hw⟩ := (Manifold.isLocallyDetected_of_isInteriorPoint hμ.1 hK hKi).2 (μ - ν)
    (by
      rw [map_sub]
      exact singularChainsIn_mono hKb _ (Submodule.sub_mem _ hμ.2.1 hν.2.1))
    fun x hx => by
      obtain ⟨w, u, hu, hw⟩ := Manifold.IsLocalCycleAt.homologousRel hμ.1 (hKi hx)
        (show Manifold.IsLocalCycleAt o μ x from hμ.2.2 x (hKi hx))
        (show Manifold.IsLocalCycleAt o ν x from hν.2.2 x (hKi hx))
      exact ⟨w, u, hu, by rw [hw]; abel⟩
  have h1 := linearCombination_cochainCupAux_boundary (LinearMap.mul ℝ ℝ) (N := 4) rfl α χ w
  rw [hα, hχ, map_zero, LinearMap.zero_apply, map_zero, linearCombination_zero_cochain, smul_zero,
    add_zero, hw, map_sub, (hχK.cochainCupAux_right _ 1 3 α).linearCombination_eq_zero hu, sub_zero,
    zero_sub, neg_sub, map_sub, sub_eq_zero] at h1
  exact h1.symm

/-- **The Poincaré–Lefschetz dual determines the class.**  Real classes of degree one of a compact
connected oriented 3-manifold with one dual are equal. -/
theorem isRealLefschetzDual_injective [CompactSpace N] [ConnectedSpace N] {x₀ : N}
    {v w : RealFirstCohomology N x₀}
    {z : relativeHomology ℝ (univ : Set N) ((𝓡∂ 3).boundary N) (subset_univ _) 2}
    (h : IsRealLefschetzDual o v z) (h' : IsRealLefschetzDual o w z) : v = w := by
  obtain ⟨μ, α, hμ, hα, hv, hc, hz⟩ := h
  obtain ⟨ν, β, hν, hβ, hw, hc', hz'⟩ := h'
  replace hα := LinearMap.mem_ker.1 hα
  replace hβ := LinearMap.mem_ker.1 hβ
  obtain ⟨G, hG, hG0, -, -, -, hG1⟩ := Manifold.exists_interiorPush_fixing (I := 𝓡∂ 3) (S := N)
    isClosed_empty (empty_subset _) isCompact_univ
  let U : Opens N := ⟨(𝓡∂ 3).interior N, (𝓡∂ 3).isOpen_interior (n := 1) one_ne_zero⟩
  have hU (χ) (hχ : χ ∈ compactSupportCocycles (U : Set N) (1 + 1)) : Finsupp.linearCombination ℤ
      (cochainCupAux (LinearMap.mul ℝ ℝ) 1 (1 + 1) 3 (α - β) (realCochain χ)) μ = 0 := by
    obtain ⟨⟨K, hK, hKU, hχK⟩, hχ⟩ := hχ
    have hχK' : IsVanishingOn (realCochain χ) Kᶜ := fun σ hσ => by simp [realCochain, hχK σ hσ]
    have hχ' : singularCoboundary ℝ N ℝ 2 (realCochain χ) = 0 := funext fun σ => by
      have h1 := congrArg (Rat.cast : ℚ → ℝ) (congrFun hχ σ)
      rw [singularCoboundary_apply_eq_sum] at h1 ⊢
      simpa using h1
    rw [map_sub, LinearMap.sub_apply, linearCombination_sub_cochain, sub_eq_zero,
      linearCombination_cup_eq_of_isFundamentalCycle hμ hν hβ hχ' ⟨K, hK, hKU, hχK'⟩]
    exact linearCombination_cup_eq_of_cycleClass_eq hc hc' (hz.trans hz'.symm) hχ'
      (hχK'.mono fun x hx hxK =>
        ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint x).1 (hKU hxK) hx)
  obtain ⟨g, hg⟩ := exists_isVanishingOn_sub_of_forall_cup_eq_zero hμ (by norm_num) (m := 0)
    (q := 1) rfl U (fun _ hx => hx) (by rw [map_sub, hα, hβ, sub_zero]) hU (A := univ)
    ⟨fun p => ⟨G (p.1, p.2), mem_univ _⟩, by fun_prop⟩ (fun x => Subtype.ext (hG0 x))
    fun x => hG1 x (mem_univ _)
  refine AddMonoidHom.ext fun γ => ?_
  obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath γ.toMul)
  obtain rfl : Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)) = γ := by
    rw [hp]; rfl
  have h1 := hg (SingularSimplex.ofPath p) fun _ => mem_univ _
  rw [Pi.sub_apply, Pi.sub_apply, hv, hw, sub_eq_zero, singularCoboundary_apply_eq_sum,
    Fin.sum_univ_two, SingularSimplex.δ_zero_ofPath, SingularSimplex.δ_one_ofPath] at h1
  rw [← sub_eq_zero, h1]
  simp

end Checks.HomologicalDual
