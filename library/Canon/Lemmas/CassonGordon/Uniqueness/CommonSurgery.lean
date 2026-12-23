/-
Two bounding pairs bounding copies of one zero surgery.
-/
import Canon.Knot.CassonGordonSignature
import Canon.Lemmas.Bordism.Lagrangian
import Canon.Lemmas.CassonGordon.Acyclicity.SurgeryCover
import Canon.Lemmas.CassonGordon.RationalSphere.Basic
import Canon.Lemmas.CassonGordon.ZeroSurgery.Uniqueness
import Canon.Lemmas.Manifold.FundamentalCycleClosed
import Canon.Lemmas.Manifold.FundamentalCycleMaps

/-!
# Two bounding pairs over one zero surgery

The boundaries of two bounding pairs are copies of one zero surgery: the diffeomorphism between two
surgeries carries the one fundamental cycle to the other up to a boundary, and the two characters
agree on the loops of the surgery, the degree being fixed by its value on the meridian because the
first homology of the cover is finite.

## Main results

* `Knot.IsSmoothCyclicBranchedCover.exists_common_surgery`.
-/

open scoped Manifold ContDiff Topology
open CategoryTheory Simplicial Opposite AlgebraicTopology SingularSimplex Metric Set Function
open SingularHomology (integralH1)
open Knot.CassonGordon
open Knot.IsZeroSurgeryOfLift (chainImage chainClass)

noncomputable section

namespace Knot

namespace IsSmoothCyclicBranchedCover

variable {n m : ℕ} {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {M : Type}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {p : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {χ : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
    (TopCat.of M) →+ ZMod m}

/-- A homomorphism on the first homology of the surgery vanishing on the meridian vanishes. -/
theorem eq_zero_of_apply_meridian (hc : IsSmoothCyclicBranchedCover n K o p) (hn : IsPrimePow n)
    {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold (𝓡 3) ∞ N] {oN : Manifold.Orientation (𝓡 3) N}
    {f : C(↥((p ⁻¹' K.carrier)ᶜ), N)} {μ : integralH1 N}
    (hN : IsLiftMeridian K o p oN f μ) (δ : integralH1 N →+ ℤ)
    (hδ : δ μ = 0)
    (y : integralH1 N) : δ y = 0 := by
  obtain ⟨Φ, hΦμ, -⟩ := hc.exists_addEquiv_zeroSurgery hN
  obtain ⟨-, -, -, -, -, hfin⟩ := hc.isRationalHomologySphere hn
  have : Finite (integralH1 M) := hfin
  obtain ⟨k, hk, hkx⟩ : ∃ k : ℤ, k ≠ 0 ∧ k • (Φ y).1 = 0 :=
    ⟨addOrderOf (Φ y).1, by exact_mod_cast (addOrderOf_pos (Φ y).1).ne', by
      rw [natCast_zsmul, addOrderOf_nsmul_eq_zero]⟩
  have hy : k • y = (k * (Φ y).2) • μ := Φ.injective (by
    rw [map_zsmul, map_zsmul, hΦμ]
    exact Prod.ext (hkx.trans (zsmul_zero _).symm) (by simp [mul_comm]))
  have h1 := congrArg δ hy
  rw [map_zsmul, map_zsmul, hδ, smul_zero, smul_eq_mul] at h1
  exact (mul_eq_zero.1 h1).resolve_left hk

/-- **Two bounding pairs bound copies of one zero surgery**, with characters agreeing on it. -/
theorem exists_common_surgery (hn : IsPrimePow n) (hc : IsSmoothCyclicBranchedCover n K o p)
    {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
    [IsManifold (𝓡∂ 4) ∞ W] {oW : Manifold.Orientation (𝓡∂ 4) W} {r : ℕ} {z : singularChain W 4}
    {a : singularCochain W (ZMod m × ℤ) 1}
    {W' : Type} [TopologicalSpace W'] [ChartedSpace (EuclideanHalfSpace 4) W']
    [IsManifold (𝓡∂ 4) ∞ W'] {oW' : Manifold.Orientation (𝓡∂ 4) W'} {r' : ℕ}
    {z' : singularChain W' 4} {a' : singularCochain W' (ZMod m × ℤ) 1}
    (h : IsCassonGordonBoundingPair K o p χ oW r z a)
    (h' : IsCassonGordonBoundingPair K o p χ oW' r' z' a') :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N)
      (_ : IsManifold (𝓡 3) ∞ N) (_ : T2Space N) (_ : CompactSpace N) (g : Fin r → C(N, W))
      (g' : Fin r' → C(N, W')) (zN : singularChain N 3) (b : singularChain W 4)
      (b' : singularChain W' 4),
      Injective (fun x : Fin r × N => g x.1 x.2) ∧
      range (fun x : Fin r × N => g x.1 x.2) = (𝓡∂ 4).boundary W ∧
      (∀ j, ContMDiff (𝓡 3) (𝓡∂ 4) ∞ (g j) ∧
        ∀ x, Injective (mfderiv (𝓡 3) (𝓡∂ 4) (g j) x)) ∧
      Injective (fun x : Fin r' × N => g' x.1 x.2) ∧
      range (fun x : Fin r' × N => g' x.1 x.2) = (𝓡∂ 4).boundary W' ∧
      (∀ i, ContMDiff (𝓡 3) (𝓡∂ 4) ∞ (g' i) ∧
        ∀ x, Injective (mfderiv (𝓡 3) (𝓡∂ 4) (g' i) x)) ∧
      b ∈ singularChainsIn W ((𝓡∂ 4).boundary W) 4 ∧
      b' ∈ singularChainsIn W' ((𝓡∂ 4).boundary W') 4 ∧
      singularChainBoundary W 4 z =
        (∑ j, singularChainPush 3 (g j) zN) + singularChainBoundary W 4 b ∧
      singularChainBoundary W' 4 z' =
        (∑ i, singularChainPush 3 (g' i) zN) + singularChainBoundary W' 4 b' ∧
      ∀ j i (x : N) (γ : Path x x), a (singularSimplexMap 1 (g j) (ofPath γ)) =
        a' (singularSimplexMap 1 (g' i) (ofPath γ)) := by
  obtain ⟨-, -, -, -, ha, N, _, _, _, oN, f, μ, d, g, zN, b, hN, hd, hgi, hgr, hgs, -, hzN, hb,
    hzb, hag⟩ := h
  obtain ⟨-, -, -, -, ha', N', _, _, _, oN', f', μ', d', g', zN', b', hN', hd', hgi', hgr', hgs',
    -, hzN', hb', hzb', hag'⟩ := h'
  obtain ⟨H, hHo, hHf, hHμ⟩ := hc.exists_diffeomorph_zeroSurgery hN hN'
  obtain ⟨hNT, hNC⟩ : T2Space N ∧ CompactSpace N := by
    obtain ⟨-, _, _, _, -, hψ, -⟩ := id hN
    exact ⟨hψ.1, hψ.2.1⟩
  obtain ⟨hNT', hNC'⟩ : T2Space N' ∧ CompactSpace N' := by
    obtain ⟨-, _, _, _, -, hψ, -⟩ := id hN'
    exact ⟨hψ.1, hψ.2.1⟩
  let HC : C(N, N') := ⟨H, H.continuous⟩
  obtain ⟨w, hw⟩ := hzN'.exists_boundary_eq_sub (hzN.push_diffeomorph H hHo)
  refine ⟨N, inferInstance, inferInstance, inferInstance, hNT, hNC, g, fun i => (g' i).comp HC,
    zN, b, b' - ∑ i, singularChainPush 4 (g' i) w, hgi, hgr, hgs, ?_, ?_, fun i => ⟨?_, ?_⟩, hb,
    ?_, hzb, ?_, ?_⟩
  · intro x y e
    have := hgi' (a₁ := (x.1, H x.2)) (a₂ := (y.1, H y.2)) e
    exact Prod.ext (Prod.ext_iff.1 this).1 (H.injective (Prod.ext_iff.1 this).2)
  · rw [← hgr']
    exact Subset.antisymm (by rintro _ ⟨x, rfl⟩; exact ⟨(x.1, H x.2), rfl⟩)
      (by
        rintro _ ⟨⟨i, v⟩, rfl⟩
        obtain ⟨u, rfl⟩ := H.surjective v
        exact ⟨(i, u), rfl⟩)
  · exact (hgs' i).1.comp H.contMDiff
  · intro x
    change Injective (mfderiv (𝓡 3) (𝓡∂ 4) (g' i ∘ H) x)
    rw [mfderiv_comp x ((hgs' i).1.mdifferentiableAt (by simp))
      (H.contMDiff.mdifferentiableAt (by simp))]
    exact ((hgs' i).2 (H x)).comp
      ((H.isLocalDiffeomorph x).mfderivToContinuousLinearEquiv (by simp)).injective
  · refine Submodule.sub_mem _ hb' (Submodule.sum_mem _ fun i _ => ?_)
    exact singularChainPush_mem_singularChainsIn_of_forall 4 (g' i)
      (fun v => hgr' ▸ mem_range_self (i, v)) w
  · rw [hzb', map_sub, map_sum]
    simp only [singularChainBoundary_singularChainPush, singularChainPush_comp]
    have e : ∀ i, singularChainPush (4 - 1) (g' i) (singularChainBoundary N' 4 w) =
        singularChainPush 3 (g' i) (singularChainPush 3 HC zN) -
          singularChainPush 3 (g' i) zN' := fun i => by rw [hw, map_sub]
    rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_sub_distrib]
    change (∑ i, singularChainPush 3 (g' i) zN') + _ = _
    abel
  -- the characters on the loops
  intro j i x γ
  let α := singularCocycleEval ℤ 1 (singularCocycleMap ℤ (ZMod m × ℤ) 1 (g j) ⟨a, ha⟩)
  let β := singularCocycleEval ℤ 1 (singularCocycleMap ℤ (ZMod m × ℤ) 1 (g' i) ⟨a', ha'⟩)
  have hdd : ∀ y, d y = d' (integralH1.map HC y) := fun y =>
    sub_eq_zero.1 (hc.eq_zero_of_apply_meridian hn hN
      (d - d'.comp (integralH1.map HC).toAddMonoidHom)
      (show d μ - d' (integralH1.map HC μ) = 0 by rw [hHμ, hd, hd', sub_self]) y)
  obtain ⟨hNc, c₀, hc₀⟩ := hN.exists_surjective_fundamentalGroup hc
  have key : ∀ y, α y = β (integralH1.map HC y) := by
    intro y
    obtain ⟨q, rfl⟩ := Hurewicz.loopClass_surjective (ψ := coeffEquiv.{0} ℤ) (f c₀) y
    induction q using Additive.rec with | ofMul q =>
    obtain ⟨q', rfl⟩ := hc₀ q
    induction q' using Quotient.inductionOn with | h l =>
    change α (Hurewicz.loopClass (coeffEquiv.{0} ℤ) (f c₀) (Additive.ofMul
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (l.map f.continuous))))) =
      β (integralH1.map HC (Hurewicz.loopClass (coeffEquiv.{0} ℤ) (f c₀) (Additive.ofMul
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (l.map f.continuous))))))
    have push : ∀ {V : Type} [TopologicalSpace V] (φ : C(↥((p ⁻¹' K.carrier)ᶜ), V)),
        chainImage φ (Finsupp.single (ofPath l) 1) =
          Finsupp.single (ofPath (l.map φ.continuous)) 1 := fun φ => by
      rw [chainImage, Finsupp.mapDomain_single]
      exact congrArg (fun σ => Finsupp.single σ (1 : ℤ)) (toSSet_map_ofPath φ l)
    have h1 := hag j _ (singularChainBoundary_ofPath l)
    have h2 := hag' i _ (singularChainBoundary_ofPath l)
    rw [push, push, push, Finsupp.linearCombination_single, one_smul, chainClass_ofPath,
      chainClass_ofPath] at h1 h2
    have hα : α (Hurewicz.loopClass (coeffEquiv.{0} ℤ) (f c₀) (Additive.ofMul
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (l.map f.continuous))))) =
        a (ofPath (l.map ((g j).comp f).continuous)) := by
      refine (singularCocycleEval_loopClass _ (l.map f.continuous)).trans ?_
      exact congrArg a (toSSet_map_ofPath (g j) _)
    have hβ : β (Hurewicz.loopClass (coeffEquiv.{0} ℤ) (f' c₀) (Additive.ofMul
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (l.map f'.continuous))))) =
        a' (ofPath (l.map ((g' i).comp f').continuous)) := by
      refine (singularCocycleEval_loopClass _ (l.map f'.continuous)).trans ?_
      exact congrArg a' (toSSet_map_ofPath (g' i) _)
    rw [hα, loopClass_path_map f l, hHf, ← loopClass_path_map f' l, hβ, h1, h2]
    refine Prod.ext rfl ?_
    rw [hdd, loopClass_path_map f l, hHf, ← loopClass_path_map f' l]
  have hγ := key (Hurewicz.loopClass (coeffEquiv.{0} ℤ) x
    (Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))))
  rw [← loopClass_path_map HC γ] at hγ
  refine ((singularCocycleEval_loopClass _ γ).symm.trans hγ).trans
    ((singularCocycleEval_loopClass _ (γ.map HC.continuous)).trans ?_)
  exact congrArg a' ((toSSet_map_ofPath (g' i) (γ.map HC.continuous)).trans
    (toSSet_map_ofPath ((g' i).comp HC) γ).symm)

end IsSmoothCyclicBranchedCover

end Knot
