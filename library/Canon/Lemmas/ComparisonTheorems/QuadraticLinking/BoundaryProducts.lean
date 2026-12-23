/-
The products of a lift of a coboundary, read on the boundary.
-/
import Canon.Lemmas.Bordism.OrientedBoundaryCollar
import Canon.Lemmas.Duality.RelativeRationalClasses
import Canon.Lemmas.FurtherTheory.Lasagna.BoundaryHomologous
import Canon.Lemmas.FurtherNotions.QuadraticCorrection.SelfLinking
import Canon.FurtherNotions.ConnectingLift

/-!
# Products on the boundary

Let the 4-manifold `W` have the boundary `j : M → W`, and let the complex classes `y` and `y'` of
`(W, M)` lift the coboundaries of classes of `H¹(M; ℂ/aℤ)`.  If the cochains `v` and `v'` of `M` are
complex lifts of cocycles of these classes, then up to multiples of `a²` the product `y · y'` is
minus the linking number `(δv ⌣ v')[M]`, and up to multiples of `a` the product of `y` with an
integral class `c` is `(v ⌣ j^* c)[M]`.

## Main results

* `ComparisonTheorems.QuadraticLinking.exists_linearCombination_cochainCup_intCast_eq`
* `ComparisonTheorems.QuadraticLinking.exists_product_eq`
* `ComparisonTheorems.QuadraticLinking.exists_products_eq`
-/

open AlgebraicTopology FurtherNotions FurtherNotions.QuadraticCorrection
open scoped Manifold ContDiff

namespace ComparisonTheorems.QuadraticLinking

/-- **Products with integral classes on the boundary.** -/
theorem exists_linearCombination_cochainCup_intCast_eq {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] {a : ℂ} {S : Set X} {j : C(Y, X)} {x : relativeCocycles ℂ X ℂ S 2}
    {b : singularCochain X (ℂ ⧸ AddSubgroup.zmultiples a) 1} {v : singularCochain Y ℂ 1}
    {z : singularChain X (2 + 2)} {μ : singularChain Y 3} (hj : Function.Injective j)
    (hb : ∀ s, singularCoboundary ℤ X _ 1 b s = ((x.1 s : ℂ) : ℂ ⧸ AddSubgroup.zmultiples a))
    {f : singularCochain Y (ℂ ⧸ AddSubgroup.zmultiples a) 0}
    (hv : ∀ s, ((v s : ℂ) : ℂ ⧸ AddSubgroup.zmultiples a) =
      singularCochainMap ℤ _ 1 j b s + singularCoboundary ℤ Y _ 0 f s)
    {c : singularCochain X ℤ 2} (hc : singularCoboundary ℤ X ℤ 2 c = 0)
    (hz : singularChainBoundary X (2 + 2) z = singularChainPush 3 j μ) :
    ∃ n : ℤ, Finsupp.linearCombination ℤ
        (cochainCup (LinearMap.mul ℂ ℂ) 2 2 x.1 fun s => ((c s : ℤ) : ℂ)) z =
      n * a + Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℂ ℂ) 1 2 v
        fun s => ((singularCochainMap ℤ ℤ 2 j c s : ℤ) : ℂ)) μ := by
  obtain ⟨b', k, hbv, hx⟩ := exists_eq_singularCoboundary_add hj hb hv
  let c' : singularCochain X ℂ 2 := fun s => ((c s : ℤ) : ℂ)
  have hc' : singularCoboundary ℂ X ℂ 2 c' = 0 := by
    have h := singularCoboundary_comp_addMonoidHom_ringChange ℤ ℂ (Int.castAddHom ℂ) c
    rw [hc] at h
    exact h.trans (funext fun s => map_zero (Int.castAddHom ℂ))
  have h1 : Finsupp.linearCombination ℤ
      (cochainCup (LinearMap.mul ℂ ℂ) 2 2 (singularCoboundary ℂ X ℂ 1 b') c') z =
        Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℂ ℂ) 1 2 v
          (singularCochainMap ℂ ℂ 2 j c')) μ := by
    have h := singularCoboundary_cochainCupAux (LinearMap.mul ℂ ℂ) 1 2 b' c'
    rw [hc', map_zero, smul_zero, add_zero] at h
    refine (congrArg (Finsupp.linearCombination ℤ · z) h.symm).trans ?_
    refine (linearCombination_singularCoboundary_eq 3 _ z).trans ((congrArg _ hz).trans
      ((linearCombination_singularChainPush 3 j _ μ).trans ?_))
    refine congrArg (Finsupp.linearCombination ℤ · μ)
      ((singularCochainMap_cochainCup j (LinearMap.mul ℂ ℂ) 1 2 b' c').trans ?_)
    rw [hbv]
  refine ⟨Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) 2 2 k c) z, ?_⟩
  have h2 : Finsupp.linearCombination ℤ
      (cochainCup (LinearMap.mul ℂ ℂ) 2 2 (fun s => (k s : ℂ) * a) c') z =
        (Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) 2 2 k c) z : ℤ) * a := by
    rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum,
      Int.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [cochainCup_apply, LinearMap.mul_apply', zsmul_eq_mul, smul_eq_mul, c']
    push_cast
    ring
  have hadd : ∀ f g : singularCochain X ℂ 4, Finsupp.linearCombination ℤ (f + g) z =
      Finsupp.linearCombination ℤ f z + Finsupp.linearCombination ℤ g z := fun f g => by
    simp [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_add_distrib]
  show Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℂ ℂ) 2 2 x.1 c') z = _
  rw [hx, map_add, LinearMap.add_apply, hadd, h1, h2, add_comm]
  rfl

/-- A complex lift of a cocycle extends to the 4-manifold, up to a coboundary. -/
theorem exists_eq_add_of_isConnectingLift {M W : Type} [TopologicalSpace M] [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace 4) W] {j : C(M, W)} {a : ℂ}
    {w : singularCocyclesB ℤ M (ℂ ⧸ AddSubgroup.zmultiples a) 1}
    {y : relativeCocycles ℂ W ℂ ((𝓡∂ 4).boundary W) 2}
    (hy : IsConnectingLift j (Submodule.Quotient.mk w) y) {v : singularCochain M ℂ 1}
    (hv : ∀ s, ((v s : ℂ) : ℂ ⧸ AddSubgroup.zmultiples a) = w.1 s) :
    ∃ (b : singularCochain W (ℂ ⧸ AddSubgroup.zmultiples a) 1)
      (f : singularCochain M (ℂ ⧸ AddSubgroup.zmultiples a) 0),
      (∀ s, singularCoboundary ℤ W _ 1 b s = ((y.1 s : ℂ) : ℂ ⧸ AddSubgroup.zmultiples a)) ∧
        ∀ s, ((v s : ℂ) : ℂ ⧸ AddSubgroup.zmultiples a) =
          singularCochainMap ℤ _ 1 j b s + singularCoboundary ℤ M _ 0 f s := by
  obtain ⟨b, w₀, hb, hw₀, hx⟩ := hy
  obtain ⟨f, hf⟩ := (Submodule.Quotient.eq _).1 hw₀.symm
  refine ⟨b, f, hx, fun s => ?_⟩
  rw [hv, hb, hf]
  exact (add_sub_cancel _ _).symm

variable {M W : Type} [TopologicalSpace M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} [TopologicalSpace W] [T2Space W] [CompactSpace W]
  [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
  {oW : Manifold.Orientation (𝓡∂ 4) W} {j : C(M, W)} {a : ℂ}

/-- The products of relative cocycles with cocycles can be computed with a cycle whose boundary is a
given fundamental cycle. -/
theorem exists_fundamentalCycle_product_eq (hj : o.IsBoundary j oW)
    (hjs : ContMDiff (𝓡 3) (𝓡∂ 4) ∞ j) {z : singularChain W (2 + 2)}
    (hz : Manifold.IsFundamentalCycle oW z) {μ : singularChain M 3}
    (hμ : Manifold.IsFundamentalCycle o μ) :
    ∃ z' : singularChain W (2 + 2), singularChainBoundary W (2 + 2) z' = singularChainPush 3 j μ ∧
      ∀ (y : relativeCocycles ℂ W ℂ ((𝓡∂ 4).boundary W) 2) (d : singularCochain W ℂ 2),
        singularCoboundary ℂ W ℂ 2 d = 0 →
          Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℂ ℂ) 2 2 y.1 d) z =
            Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℂ ℂ) 2 2 y.1 d) z' := by
  have := hj.2.1.t2Space
  obtain ⟨z', hz', hbz⟩ := (hj.exists_bordism_fundamentalCycle hjs).1 μ hμ
  exact ⟨z', hbz, fun y d hd =>
    HomologousRel.linearCombination_eq (R := ℂ) (mem_relativeCochains_iff_isVanishingOn.1
      (cochainCup_mem_relativeCochains_left (LinearMap.mul ℂ ℂ) 2 y.2.1 d))
      (mem_singularCocycles.1 (cochainCup_mem_singularCocycles (LinearMap.mul ℂ ℂ) y.2.2
        (mem_singularCocycles.2 hd))) (hz.homologousRel_boundary hz')⟩

/-- **The product of two lifts on the boundary.** -/
theorem exists_product_eq (hj : o.IsBoundary j oW) (hjs : ContMDiff (𝓡 3) (𝓡∂ 4) ∞ j)
    {z : singularChain W (2 + 2)} (hz : Manifold.IsFundamentalCycle oW z)
    {w w' : singularCocyclesB ℤ M (ℂ ⧸ AddSubgroup.zmultiples a) 1}
    {y y' : relativeCocycles ℂ W ℂ ((𝓡∂ 4).boundary W) 2}
    (hy : IsConnectingLift j (Submodule.Quotient.mk w) y)
    (hy' : IsConnectingLift j (Submodule.Quotient.mk w') y') {v v' : singularCochain M ℂ 1}
    (hv : ∀ s, ((v s : ℂ) : ℂ ⧸ AddSubgroup.zmultiples a) = w.1 s)
    (hv' : ∀ s, ((v' s : ℂ) : ℂ ⧸ AddSubgroup.zmultiples a) = w'.1 s) {μ : singularChain M 3}
    (hμ : Manifold.IsFundamentalCycle o μ) :
    ∃ m : ℤ, Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℂ ℂ) 2 2 y.1 y'.1) z =
      m * a ^ 2 - Finsupp.linearCombination ℤ
        (cochainCup (LinearMap.mul ℂ ℂ) 2 1 (singularCoboundary ℂ M ℂ 1 v) v') μ := by
  obtain ⟨b, f, hb, hvf⟩ := exists_eq_add_of_isConnectingLift hy hv
  obtain ⟨b', f', hb', hvf'⟩ := exists_eq_add_of_isConnectingLift hy' hv'
  obtain ⟨z', hbz, hr⟩ := exists_fundamentalCycle_product_eq hj hjs hz hμ
  rw [hr y y'.1 (mem_singularCocycles.1 y'.2.2)]
  exact exists_linearCombination_cochainCup_eq hj.2.1.injective
    (fun y => hj.2.2.1 ▸ Set.mem_range_self y) hb hvf hb' hvf' hbz

/-- **The products of a lift on the boundary.** -/
theorem exists_products_eq (hj : o.IsBoundary j oW) (hjs : ContMDiff (𝓡 3) (𝓡∂ 4) ∞ j)
    {z : singularChain W (2 + 2)} (hz : Manifold.IsFundamentalCycle oW z)
    {w : singularCocyclesB ℤ M (ℂ ⧸ AddSubgroup.zmultiples a) 1}
    {y : relativeCocycles ℂ W ℂ ((𝓡∂ 4).boundary W) 2}
    (hy : IsConnectingLift j (Submodule.Quotient.mk w) y) {v : singularCochain M ℂ 1}
    (hv : ∀ s, ((v s : ℂ) : ℂ ⧸ AddSubgroup.zmultiples a) = w.1 s) {μ : singularChain M 3}
    (hμ : Manifold.IsFundamentalCycle o μ) {c : singularCochain W ℤ 2}
    (hc : singularCoboundary ℤ W ℤ 2 c = 0) :
    ∃ m n : ℤ,
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℂ ℂ) 2 2 y.1 y.1) z =
        m * a ^ 2 - Finsupp.linearCombination ℤ
          (cochainCup (LinearMap.mul ℂ ℂ) 2 1 (singularCoboundary ℂ M ℂ 1 v) v) μ ∧
      Finsupp.linearCombination ℤ
          (cochainCup (LinearMap.mul ℂ ℂ) 2 2 y.1 fun s => ((c s : ℤ) : ℂ)) z =
        n * a + Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℂ ℂ) 1 2 v
          fun s => ((singularCochainMap ℤ ℤ 2 j c s : ℤ) : ℂ)) μ := by
  obtain ⟨b, f, hb, hvf⟩ := exists_eq_add_of_isConnectingLift hy hv
  obtain ⟨z', hbz, hr⟩ := exists_fundamentalCycle_product_eq hj hjs hz hμ
  obtain ⟨m, hm⟩ := exists_product_eq hj hjs hz hy hy hv hv hμ
  obtain ⟨n, hn⟩ := exists_linearCombination_cochainCup_intCast_eq hj.2.1.injective hb hvf hc hbz
  refine ⟨m, n, hm, (hr y _ ?_).trans hn⟩
  have h := singularCoboundary_comp_addMonoidHom_ringChange ℤ ℂ (Int.castAddHom ℂ) c
  rw [hc] at h
  exact h.trans (funext fun s => map_zero (Int.castAddHom ℂ))

end ComparisonTheorems.QuadraticLinking
