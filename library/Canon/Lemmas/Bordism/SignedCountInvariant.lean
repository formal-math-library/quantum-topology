/-
The signed count of the points of a closed oriented manifold of dimension zero is a bordism
invariant.
-/
import Canon.Lemmas.Bordism.FundamentalCycle
import Canon.Lemmas.Manifold.Orientation.Interval

/-!
# The signed count of points is a bordism invariant

A closed oriented manifold of dimension zero is a finite set of points with signs: a point is
positive when its orientation is the standard orientation of `ℝ⁰`, and negative otherwise.  Its
signed count is the number of positive points minus the number of negative points.  Two such
manifolds which are the ends of a bordism, a compact oriented manifold of dimension one, have the
same signed count: a compact oriented manifold of dimension one has as many boundary points at
which the orientation points inwards as boundary points at which it points outwards.

In this file the sign of a point `x` of `S` is written out, as `1` if
`S.orientation.toFun x = (Manifold.Orientation.euclidean 0).toFun 0` and `-1` otherwise.

The proof is homological.  A fundamental cycle of a closed oriented manifold of dimension zero
is the sum of its points with their signs, up to the choice of the singular points, so its
coefficients add up to the signed count.  A bordism has a fundamental cycle whose boundary is a
fundamental cycle of the outgoing end minus one of the incoming end
(`BordismB.exists_isFundamentalCycle_boundary_eq`), and the coefficients of the boundary of a
chain of dimension one add up to zero.

## Main results

* `AlgebraicTopology.linearCombination_singularChainBoundary_eq_zero_of_forall`: a function
  which is constant on every singular `1`-simplex, summed over the boundary of a `1`-chain,
  gives zero.
* `BordismB.linearCombination_ite_of_isFundamentalCycle`,
  `BordismB.linearCombination_one_of_isFundamentalCycle`: the coefficients of a fundamental cycle
  in dimension zero, at one point and in total.
* `BordismB.finsum_sign_eq_of_bordism`: the sum of the signs of the points is the same for the two
  ends of a bordism.
-/

open scoped Manifold ContDiff
open AlgebraicTopology CategoryTheory Simplicial Opposite Module

noncomputable section

namespace AlgebraicTopology

universe u

variable {X : Type u} [TopologicalSpace X]

/-- A function `g` on a space gives the `0`-cochain whose value on a singular point is the value
of `g` there.  Its value on the boundary of a `1`-chain is zero when `g` takes the same value at
any two points of every singular `1`-simplex: for instance when `g` is constant, or when the
space is totally disconnected. -/
theorem linearCombination_singularChainBoundary_eq_zero_of_forall (g : X → ℤ)
    (hg : ∀ (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌) (s t : stdSimplex ℝ (Fin 2)),
      g (SingularSimplex.toMap σ s) = g (SingularSimplex.toMap σ t))
    (w : singularChain X 1) :
    Finsupp.linearCombination ℤ
      (fun τ : (TopCat.toSSet.obj (TopCat.of X)) _⦋0⦌ =>
        g (SingularSimplex.toMap τ (stdSimplex.vertex 0)))
      (singularChainBoundary X 1 w) = 0 := by
  have h0 : singularCoboundary ℤ X ℤ 0
      (fun τ => g (SingularSimplex.toMap τ (stdSimplex.vertex 0))) = 0 := by
    funext σ
    rw [singularCoboundary_apply_eq_sum, Fin.sum_univ_two, SingularSimplex.toMap_δ,
      SingularSimplex.toMap_δ, hg σ _ (stdSimplex.map (Fin.succAbove 1) (stdSimplex.vertex 0))]
    simp
  have h1 := linearCombination_singularCoboundary_eq (R := ℤ) 0
    (fun τ : (TopCat.toSSet.obj (TopCat.of X)) _⦋0⦌ =>
      g (SingularSimplex.toMap τ (stdSimplex.vertex 0))) w
  rw [h0] at h1
  rw [← h1]
  simp

end AlgebraicTopology

namespace BordismB

open Classical in
/-- In a fundamental cycle of a closed oriented manifold of dimension zero, the coefficients of
the singular points at the point `x` add up to the sign of `x`. -/
theorem linearCombination_ite_of_isFundamentalCycle (S : ClosedOrientedManifold 0)
    {y : singularChain S.carrier 0} (hy : Manifold.IsFundamentalCycle S.orientation y)
    (x : S.carrier) :
    Finsupp.linearCombination ℤ
      (fun τ : (TopCat.toSSet.obj (TopCat.of S.carrier)) _⦋0⦌ =>
        if SingularSimplex.toMap τ (stdSimplex.vertex 0) = x then (1 : ℤ) else 0) y =
      if S.orientation.toFun x = (Manifold.Orientation.euclidean 0).toFun 0 then 1 else -1 := by
  have hdisc : DiscreteTopology S.carrier :=
    Manifold.discreteTopology_of_chartedSpace_euclidean_zero S.carrier
  have hfin : finrank ℝ (EuclideanSpace ℝ (Fin 0)) = 0 := finrank_euclideanSpace_fin
  obtain ⟨a, b, t₀, τ, w, u, c, -, hor, -, -, hτ, hu, hw⟩ :=
    hy.2.2 x BoundarylessManifold.isInteriorPoint
  -- the boundary of a chain of dimension one has no coefficients: the space is discrete
  have h1 := linearCombination_singularChainBoundary_eq_zero_of_forall
    (fun z : S.carrier => if z = x then (1 : ℤ) else 0) (fun σ s t => by
      have h := connectedComponentsMk_toMap_eq σ s t
      rw [ConnectedComponents.coe_eq_coe', connectedComponent_eq_singleton] at h
      rw [Set.mem_singleton_iff.1 h]) w
  -- the chain `u` misses the point `x`
  have h2 : Finsupp.linearCombination ℤ
      (fun τ : (TopCat.toSSet.obj (TopCat.of S.carrier)) _⦋0⦌ =>
        if SingularSimplex.toMap τ (stdSimplex.vertex 0) = x then (1 : ℤ) else 0) u = 0 := by
    rw [Finsupp.linearCombination_apply]
    refine Finset.sum_eq_zero fun σ hσ => ?_
    have h : SingularSimplex.toMap σ (stdSimplex.vertex 0) ≠ x :=
      (mem_singularChainsIn_iff u).1 hu σ hσ (stdSimplex.vertex 0)
    show u σ • (if SingularSimplex.toMap σ (stdSimplex.vertex 0) = x then (1 : ℤ) else 0) = 0
    rw [if_neg h, smul_zero]
  -- the singular point `τ` is the point `x`
  have h3 : SingularSimplex.toMap τ (stdSimplex.vertex 0) = x := by
    have h := (hτ (stdSimplex.vertex 0)).2
    rw [Subsingleton.elim (∑ k, (stdSimplex.vertex 0 : stdSimplex ℝ (Fin (0 + 1))).1 k • a k)
      (extChartAt (𝓡 0) x x)] at h
    exact h.trans ((extChartAt (𝓡 0) x).left_inv (mem_extChartAt_source (I := 𝓡 0) x))
  -- the coefficient `c` is the sign of `x`
  have hc : c =
      if S.orientation.toFun x = (Manifold.Orientation.euclidean 0).toFun 0 then 1 else -1 := by
    have hb : b.orientation = (Manifold.Orientation.euclidean 0).toFun 0 := by
      have hbb : b = (EuclideanSpace.basisFun (Fin 0) ℝ).toBasis.reindex
          (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 0)).symm) :=
        Basis.eq_of_apply_eq fun i => absurd i.2 (by omega)
      rw [hbb]
      exact Basis.orientation_reindex _ _
    rcases hor with ⟨hbo, rfl⟩ | ⟨hbo, rfl⟩
    · rw [if_pos (hbo.symm.trans hb)]
    · rw [if_neg]
      intro h
      rw [h, ← hb] at hbo
      exact Module.Ray.ne_neg_self _ hbo
  have h4 := congrArg (Finsupp.linearCombination ℤ
    (fun τ : (TopCat.toSSet.obj (TopCat.of S.carrier)) _⦋0⦌ =>
      if SingularSimplex.toMap τ (stdSimplex.vertex 0) = x then (1 : ℤ) else 0)) hw
  rw [map_sub, map_sub, h2, Finsupp.linearCombination_single, if_pos h3, hc] at h4
  have h5 : Finsupp.linearCombination ℤ
      (fun τ : (TopCat.toSSet.obj (TopCat.of S.carrier)) _⦋0⦌ =>
        if SingularSimplex.toMap τ (stdSimplex.vertex 0) = x then (1 : ℤ) else 0)
      (singularChainBoundary S.carrier (0 + 1) w) = 0 := h1
  rw [h5] at h4
  simp only [smul_eq_mul, mul_one, sub_zero] at h4
  exact (sub_eq_zero.1 h4.symm)

open Classical in
/-- The coefficients of a fundamental cycle of a closed oriented manifold of dimension zero add
up to the sum of the signs of its points. -/
theorem linearCombination_one_of_isFundamentalCycle (S : ClosedOrientedManifold 0)
    {y : singularChain S.carrier 0} (hy : Manifold.IsFundamentalCycle S.orientation y) :
    Finsupp.linearCombination ℤ
      (fun _ : (TopCat.toSSet.obj (TopCat.of S.carrier)) _⦋0⦌ => (1 : ℤ)) y =
      ∑ᶠ x : S.carrier,
        if S.orientation.toFun x = (Manifold.Orientation.euclidean 0).toFun 0 then (1 : ℤ)
        else -1 := by
  have : Finite S.carrier := Manifold.finite_of_chartedSpace_euclidean_zero S.carrier
  have : Fintype S.carrier := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype]
  simp_rw [← linearCombination_ite_of_isFundamentalCycle S hy]
  simp only [Finsupp.linearCombination_apply, Finsupp.sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [← Finset.smul_sum, Finset.sum_ite_eq]
  simp

open Classical in
/-- The two ends of a bordism between closed oriented manifolds of dimension zero have the same
sum of signs of their points, the sign of a point being `1` if its orientation is the standard
one of `ℝ⁰` and `-1` otherwise. -/
theorem finsum_sign_eq_of_bordism {M N : ClosedOrientedManifold 0} (W : BordismB M N) :
    (∑ᶠ x : M.carrier,
      if M.orientation.toFun x = (Manifold.Orientation.euclidean 0).toFun 0 then (1 : ℤ)
      else -1) =
    ∑ᶠ y : N.carrier,
      if N.orientation.toFun y = (Manifold.Orientation.euclidean 0).toFun 0 then (1 : ℤ)
      else -1 := by
  obtain ⟨y, hy⟩ := M.exists_isFundamentalCycle
  obtain ⟨y', hy'⟩ := N.exists_isFundamentalCycle
  obtain ⟨w, -, hw⟩ := W.exists_isFundamentalCycle_boundary_eq hy hy'
  have h0 : Finsupp.linearCombination ℤ
      (fun _ : (TopCat.toSSet.obj (TopCat.of W.carrier)) _⦋0⦌ => (1 : ℤ))
      (singularChainBoundary W.carrier (0 + 1) w) = 0 :=
    linearCombination_singularChainBoundary_eq_zero_of_forall (fun _ : W.carrier => (1 : ℤ))
      (fun _ _ _ => rfl) w
  rw [hw, map_sub, linearCombination_singularChainPush, linearCombination_singularChainPush]
    at h0
  have h1 := linearCombination_one_of_isFundamentalCycle M hy
  have h2 := linearCombination_one_of_isFundamentalCycle N hy'
  rw [← h1, ← h2]
  exact (sub_eq_zero.1 h0).symm

end BordismB
