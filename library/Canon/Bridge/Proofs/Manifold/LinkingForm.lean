/-
The linking forms of a closed oriented 3-manifold by cup products and by linked curves.
-/
import Canon.Bridge.Proofs.Manifold.ClosedOriented
import Canon.Bridge.Proofs.Manifold.LinkingForm.Values
import Canon.Lemmas.Manifold.FundamentalCycleClosed
import Canon.Lemmas.Manifold.LinkingFormValue

/-!
# The linking form by cup products and by linked curves

`Manifold.IsLinkingValue` defines the linking form of a closed oriented 3-manifold by the
Bockstein homomorphism and cup products; `Canon.IsLinkingForm` defines it by a tube round one
knot and the multiple of the meridian homologous to a multiple of the other curve.  For the core
of a tube of finite order a rational cochain with period one on the meridian has an integral
coboundary whose cap product with the fundamental class is the core, so the two forms agree.

## Main results

* `Canon.isLinkingValue_of_linked`: the value on a core and a curve linked with it.
* `Canon.isLinkingValue_iff`: the two linking forms agree.
-/

noncomputable section

open Set Module AlgebraicTopology CategoryTheory Simplicial Opposite
open scoped Manifold ContDiff Topology

namespace Canon

open AbelianizedFundamentalGroup

section Tube

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {K : Set M}
  {τ : Circle × ℂ → M} (hτ : IsOrientedTube o.toOther K τ)

include hτ in
/-- **The cap product dual to a knot.**  If a rational period homomorphism of the complement of
the core is one on the meridian and extends modulo one over the manifold, an integral cocycle
which is the coboundary of a rational cochain has cap product the core with a fundamental cycle,
and the reduction of the rational cochain has the extended periods.  The cocycle vanishes off the
core and is one on the triangle of the tube. -/
theorem IsOrientedTube.exists_capProduct_eq_core [T2Space M] [CompactSpace M]
    [PathConnectedSpace M] [PathConnectedSpace ↥Kᶜ] {μ : singularChain M (1 + (1 + 1))}
    (hμ : Manifold.IsFundamentalCycle o μ)
    (ξ : AlgebraicTopology.singularHomology ℤ 1 ↥Kᶜ →+ ℚ)
    (χ : AlgebraicTopology.singularHomology ℤ 1 M →+ AddCircle (1 : ℚ))
    (hξ : ξ (curveLoopClass hτ.meridian) = 1)
    (hχ : ∀ z, χ ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom ((ContinuousMap.id M).restrict Kᶜ))).hom z) = (ξ z : AddCircle (1 : ℚ))) :
    ∃ (α : singularCochain M ℤ (1 + 1)) (Γ : singularCochain M ℚ 1)
      (b : singularCocyclesB ℤ M (AddCircle (1 : ℚ)) 1)
      (c : (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)).cycles 1),
      (∀ σ, singularCoboundary ℤ M ℚ 1 Γ σ = (α σ : ℚ)) ∧
      (∀ σ, (b : singularCochain M (AddCircle (1 : ℚ)) 1) σ = ((Γ σ : ℚ) : AddCircle (1 : ℚ))) ∧
      (∀ φ : singularCochain M ℤ 1,
        singularChainEval ℤ 1 φ
            (((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
              (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)).iCycles 1).hom c) =
          Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) 1 (1 + 1) φ α) μ) ∧
      ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)).homologyπ 1).hom c =
          curveLoopClass hτ.core ∧
      (∀ z, singularCohomologyB.kronecker ℤ M (AddCircle (1 : ℚ)) 1
        (Submodule.Quotient.mk b) z = χ z) ∧
      (∀ σ, (∀ t, SingularSimplex.toMap σ t ∈ Kᶜ) → α σ = 0) ∧ α hτ.disc = 1 := by
  obtain ⟨g, Γ, α, b, hΓ, hb, hα, hg, hξg, hbχ⟩ := exists_rationalCochain_of_periods ξ χ hχ
  have hcoc : singularCoboundary ℤ M ℤ 2 α = 0 :=
    mem_singularCocycles_iff.1 (mem_singularCocycles_of_singularCoboundary_eq α Γ hΓ)
  have hdisc : α hτ.disc = 1 := by
    have h := hΓ hτ.disc
    have h1 := ((hτ.singularCoboundary_disc g Γ hg).trans ((hξg _).trans hξ)).symm.trans h
    exact_mod_cast h1.symm
  obtain ⟨a, ha⟩ := hτ.exists_capChain_sub_eq_boundary hμ α hcoc hα
  rw [hdisc, one_smul] at ha
  obtain ⟨c, hc⟩ := exists_cycles_eq_of_singularChainBoundary_eq_zero (n := 0)
    (capChain 1 2 3 α μ) (singularChainBoundary_capChain_eq_zero 1 2 3 rfl α hcoc μ
      hμ.boundary_eq_zero)
  obtain ⟨z, hz, hzc⟩ := hτ.exists_cycles_longitudeSimplex
  refine ⟨α, Γ, b, c, hΓ, hb, fun φ => ?_, ?_, hbχ, hα, hdisc⟩
  · rw [hc, singularChainEval_symm_apply, linearCombination_capChain_eq_cochainCupAux]
    rfl
  · rw [← hzc, ← sub_eq_zero, ← map_sub]
    refine (Torsion.homologyπ_eq_zero_iff _ 1 _).2
      ⟨(singularChainLinearEquivFinsupp ℤ M 2).symm a, ?_⟩
    apply (singularChainLinearEquivFinsupp ℤ M 1).injective
    have h1 := congrArg (fun k => k ((singularChainLinearEquivFinsupp ℤ M 2).symm a))
      (singularChainBoundary_comp_singularChainLinearEquivFinsupp (X := M) 1)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at h1
    refine (h1.symm.trans ha).trans ?_
    rw [map_sub, map_sub, hc, hz, LinearEquiv.apply_symm_apply,
        singularChainLinearEquivFinsupp_singularSimplexChain]

end Tube

variable (M : BordismB.ClosedOrientedManifold 3) [ConnectedSpace M.carrier]

/-- **The value on a core and a curve linked with it.**  If the core of an oriented tube has
finite order, the curve `γ` off it has finite order in the manifold and `k` times `γ` is
homologous off the core to `m` meridians, then `m / k` is a linking value of the two. -/
theorem isLinkingValue_of_linked {K : Set M.carrier} {τ : Circle × ℂ → M.carrier}
    (hτ : IsOrientedTube M.orientation.toOther K τ)
    (hcore : IsOfFinAddOrder (curveLoopClass hτ.core)) (γ : C(Circle, ↥Kᶜ))
    (hγ : IsOfFinAddOrder
      (curveLoopClass (((ContinuousMap.id M.carrier).restrict Kᶜ).comp γ)))
    {k m : ℤ} (hk : k ≠ 0) (hrel : k • curveLoopClass γ = m • curveLoopClass hτ.meridian) :
    Manifold.IsLinkingValue M.orientation (curveLoopClass hτ.core)
      (curveLoopClass (((ContinuousMap.id M.carrier).restrict Kᶜ).comp γ))
      ((m / k : ℚ) : AddCircle (1 : ℚ)) := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M.carrier
  have : PathConnectedSpace M.carrier := pathConnectedSpace_iff_connectedSpace.2 ‹_›
  obtain ⟨μ, hμ⟩ := Manifold.exists_isFundamentalCycle_of_compactSpace M.orientation
    (n := 1 + (1 + 1)) finrank_euclideanSpace_fin
  have := IsOrientedTube.pathConnectedSpace_compl (M := M.toOther) hτ
  obtain ⟨ξ, χ, hξ, hχ⟩ := IsOrientedTube.exists_periods (M := M.toOther) hτ hcore
  obtain ⟨α, Γ, b, c, hΓ, hb, hc, hcy, hbχ, -⟩ := hτ.exists_capProduct_eq_core hμ ξ χ hξ hχ
  -- a second tube whose core is in the class of the curve
  let δ : C(Circle, M.carrier) := ((ContinuousMap.id M.carrier).restrict Kᶜ).comp γ
  obtain ⟨K', τ', hτ', q', hq'⟩ := exists_isOrientedTube_class M.toOther.orientation (δ 1)
    (abelianizedClass (curveClass δ))
  have hclass : curveLoopClass hτ'.core = curveLoopClass δ := by
    have h := congrArg (abelianizedHomologyEquiv (δ 1)) hq'
    rw [abelianizedHomologyEquiv_abelianizedClass] at h
    exact ((abelianizedHomologyEquiv_conj_curveClass hτ'.core q').symm.trans h)
  have hcore' : IsOfFinAddOrder (curveLoopClass hτ'.core) := hclass ▸ hγ
  have := IsOrientedTube.pathConnectedSpace_compl (M := M.toOther) hτ'
  obtain ⟨ξ', χ', hξ', hχ'⟩ := IsOrientedTube.exists_periods (M := M.toOther) hτ' hcore'
  obtain ⟨α', Γ', b', c', hΓ', -, hc', hcy', -⟩ := hτ'.exists_capProduct_eq_core hμ ξ' χ' hξ' hχ'
  have h := Manifold.isLinkingValue_of_capProducts M.orientation μ hμ α α' Γ Γ' b c
    c' hΓ hΓ' hb hc hc' (hcy ▸ hcore) (hcy' ▸ hcore')
  have hξγ : ξ (curveLoopClass γ) = m / k := by
    have hkq : (k : ℚ) ≠ 0 := Int.cast_ne_zero.2 hk
    have e := congrArg ξ hrel
    rw [map_zsmul, map_zsmul, hξ, zsmul_eq_mul, zsmul_eq_mul, mul_one] at e
    rw [eq_div_iff hkq, mul_comm, e]
  have hz := hcy'.trans hclass
  have hval := (hbχ (curveLoopClass δ)).trans
    ((congrArg χ (map_curveLoopClass _ γ).symm).trans
      ((hχ _).trans (congrArg (fun x : ℚ => (x : AddCircle (1 : ℚ))) hξγ)))
  rw [hcy, hz] at h
  exact hval ▸ h

variable {M}

omit [ConnectedSpace M.carrier] in
/-- A torsion class goes to a class of finite order. -/
theorem isOfFinAddOrder_abelianizedHomologyEquiv [PathConnectedSpace M.carrier] {x : M.carrier}
    (a : Submodule.torsion ℤ (AbelianizedFundamentalGroup M.carrier x)) :
    IsOfFinAddOrder (abelianizedHomologyEquiv x
      (a : AbelianizedFundamentalGroup M.carrier x)) := by
  obtain ⟨⟨k, hk⟩, hka⟩ := a.2
  refine isOfFinAddOrder_iff_zsmul_eq_zero.2 ⟨k, nonZeroDivisors.ne_zero hk, ?_⟩
  rw [← map_zsmul, show k • (a : AbelianizedFundamentalGroup M.carrier x) = 0 from hka, map_zero]

/-- **The two linking forms agree.** -/
theorem isLinkingValue_iff [PathConnectedSpace M.carrier] {x₀ : M.carrier}
    {lk : Submodule.torsion ℤ (AbelianizedFundamentalGroup M.carrier x₀) →+
      Submodule.torsion ℤ (AbelianizedFundamentalGroup M.carrier x₀) →+ AddCircle (1 : ℚ)}
    (hlk : IsLinkingForm M.toOther.orientation x₀ lk)
    (a b : Submodule.torsion ℤ (AbelianizedFundamentalGroup M.carrier x₀))
    (q : AddCircle (1 : ℚ)) :
    Manifold.IsLinkingValue M.orientation
        (abelianizedHomologyEquiv x₀ (a : AbelianizedFundamentalGroup M.carrier x₀))
        (abelianizedHomologyEquiv x₀ (b : AbelianizedFundamentalGroup M.carrier x₀)) q ↔
      q = lk a b := by
  suffices h : Manifold.IsLinkingValue M.orientation
      (abelianizedHomologyEquiv x₀ (a : AbelianizedFundamentalGroup M.carrier x₀))
      (abelianizedHomologyEquiv x₀ (b : AbelianizedFundamentalGroup M.carrier x₀)) (lk a b) from
    ⟨fun h' => h'.unique h, fun e => e ▸ h⟩
  refine (Manifold.isLinkingValue_iff_swap _ _ _ _).2 ?_
  obtain ⟨K, τ, hτ, q₁, hq⟩ := exists_isOrientedTube_class M.toOther.orientation x₀
    (b : AbelianizedFundamentalGroup M.carrier x₀)
  obtain ⟨⟨k, hk⟩, hka⟩ := a.2
  obtain ⟨γ, p, r, m, hp, hrel⟩ := hτ.exists_linked_curve hτ.meridian (fun _ => rfl)
    (a : AbelianizedFundamentalGroup M.carrier x₀) (k := k) hka
  rw [hlk a b K τ hτ γ p q₁ r k m hp hq (nonZeroDivisors.ne_zero hk) hrel]
  have := IsOrientedTube.pathConnectedSpace_compl (M := M.toOther) hτ
  have eb : abelianizedHomologyEquiv x₀ (b : AbelianizedFundamentalGroup M.carrier x₀) =
      curveLoopClass hτ.core := by
    rw [← hq]
    exact abelianizedHomologyEquiv_conj_curveClass hτ.core q₁
  have ea : abelianizedHomologyEquiv x₀ (a : AbelianizedFundamentalGroup M.carrier x₀) =
      curveLoopClass (((ContinuousMap.id M.carrier).restrict Kᶜ).comp γ) := by
    rw [← hp]
    exact (abelianizedHomologyEquiv_conj_curveClass
      ((⟨Subtype.val, continuous_subtype_val⟩ : C(↥Kᶜ, M.carrier)).comp γ) p).trans
        (congrArg curveLoopClass (ContinuousMap.ext fun _ => rfl))
  have er := congrArg (abelianizedHomologyEquiv (hτ.meridian 1)) hrel
  rw [map_zsmul, map_zsmul, abelianizedHomologyEquiv_conj_curveClass,
    abelianizedHomologyEquiv_abelianizedClass] at er
  have hfa := ea ▸ isOfFinAddOrder_abelianizedHomologyEquiv a
  have hfb := eb ▸ isOfFinAddOrder_abelianizedHomologyEquiv b
  rw [ea, eb]
  exact isLinkingValue_of_linked M hτ hfb γ hfa (nonZeroDivisors.ne_zero hk) er

end Canon
