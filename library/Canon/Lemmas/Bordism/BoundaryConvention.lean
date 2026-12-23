/-
The boundary of a fundamental cycle of a bordism is the outgoing cycle minus the incoming one,
and not the reverse.
-/
import Canon.Lemmas.AlgebraicTopology.ChainPush
import Canon.Lemmas.AlgebraicTopology.CochainCup
import Canon.Lemmas.Bordism.FundamentalCycle
import Canon.Lemmas.Bordism.FundamentalCycleRel
import Canon.Lemmas.Bordism.TorusIntersectionForm

/-!
# The boundary convention of a bordism cannot be reversed

The boundary of a fundamental cycle of a bordism is a fundamental cycle of the outgoing end
minus a fundamental cycle of the incoming end.  If it were also an incoming cycle `y` minus an
outgoing cycle, then `-y` would be a fundamental cycle of the incoming end.  On the torus
`ℝ² / ℤ²` this does not happen: the cup product of the two winding cocycles takes the value `1`
on every fundamental cycle, so the negative of a fundamental cycle is not one.

## Main results

* `AlgebraicTopology.singularChainPush_eq_zero_of_disjoint_range`: a chain whose push-forward
  along an injective map is a push-forward along a map with a disjoint range is zero.
* `Manifold.FlatTorus.linearCombination_cochainCup_winding_of_isFundamentalCycle`: the cup
  product of the winding cocycles is `1` on every fundamental cycle of the torus.
* `Manifold.FlatTorus.not_isFundamentalCycle_neg`: the negative of a fundamental cycle of the
  torus is not a fundamental cycle.
* `BordismB.isFundamentalCycle_neg_of_boundary_eq_in_sub_out`: the reversed boundary relation
  makes the negative of the incoming cycle a fundamental cycle.
-/

open CategoryTheory Simplicial Opposite

universe u

noncomputable section

namespace AlgebraicTopology

variable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- A chain whose push-forward along an injective map `f` equals a push-forward along a map
whose range is disjoint from the range of `f` is zero. -/
theorem singularChainPush_eq_zero_of_disjoint_range {f : C(X, Z)} {g : C(Y, Z)}
    (hf : Function.Injective f) (h : Disjoint (Set.range f) (Set.range g)) {n : ℕ}
    {a : singularChain X n} {b : singularChain Y n}
    (e : singularChainPush n f a = singularChainPush n g b) : a = 0 := by
  classical
  by_contra ha
  obtain ⟨σ, hσ⟩ := Finsupp.support_nonempty_iff.2 ha
  have hmem : singularSimplexMap n f σ ∈ (singularChainPush n f a).support := by
    rw [singularChainPush, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_support_of_injective (singularSimplexMap_injective n hf)]
    exact Finset.mem_image_of_mem _ hσ
  rw [e, singularChainPush, Finsupp.lmapDomain_apply] at hmem
  obtain ⟨σ', -, hσ'⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hmem)
  have ht := congrArg (fun s => SingularSimplex.toMap s (stdSimplex.vertex 0)) hσ'
  simp only [toMap_singularSimplexMap] at ht
  exact Set.disjoint_left.1 h ⟨_, rfl⟩ ⟨_, ht⟩

end AlgebraicTopology

namespace Manifold.FlatTorus

open AlgebraicTopology

/-- The cup product of the two winding cocycles of the torus `ℝ² / ℤ²` takes the value `1` on
every fundamental cycle. -/
theorem linearCombination_cochainCup_winding_of_isFundamentalCycle
    {y : singularChain (FlatTorus 2) 2} (hy : IsFundamentalCycle (orientation 2) y) :
    Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) 1 1 (windingCocycleOne ℤ).1
      (windingCocycleTwo ℤ).1) y = 1 := by
  obtain ⟨a, ha⟩ : ∃ a : singularChain (FlatTorus 2) 3,
      singularChainBoundary (FlatTorus 2) 3 a = y - fundamentalCycle :=
    BordismB.flatTorus.exists_boundary_eq_sub isFundamentalCycle_fundamentalCycle hy
  have hc := cochainCup_mem_singularCocycles (LinearMap.mul ℤ ℤ) (windingCocycleOne ℤ).2
    (windingCocycleTwo ℤ).2
  have h0 : Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) 1 1
      (windingCocycleOne ℤ).1 (windingCocycleTwo ℤ).1)
      (singularChainBoundary (FlatTorus 2) 3 a) = 0 := by
    rw [← linearCombination_singularCoboundary_eq (R := ℤ), mem_singularCocycles.1 hc,
      Finsupp.linearCombination_zero, LinearMap.zero_apply]
  have h1 : Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) 1 1
      (windingCocycleOne ℤ).1 (windingCocycleTwo ℤ).1) fundamentalCycle = 1 :=
    (periodForm_mk_mk ℤ _ _).symm.trans (periodForm_windingClassOne_windingClassTwo ℤ)
  have hy' : y = fundamentalCycle + singularChainBoundary (FlatTorus 2) 3 a := by
    rw [ha]
    abel
  rw [hy', map_add, h1, h0, add_zero]

/-- **The orientation is seen by the fundamental cycles of the torus**: the negative of a
fundamental cycle of the torus `ℝ² / ℤ²` is not a fundamental cycle. -/
theorem not_isFundamentalCycle_neg {y : singularChain (FlatTorus 2) 2}
    (hy : IsFundamentalCycle (orientation 2) y) : ¬ IsFundamentalCycle (orientation 2) (-y) := by
  intro hy'
  have h1 := linearCombination_cochainCup_winding_of_isFundamentalCycle hy
  have h2 := linearCombination_cochainCup_winding_of_isFundamentalCycle hy'
  rw [map_neg, h1] at h2
  omega

end Manifold.FlatTorus

namespace BordismB

open AlgebraicTopology

variable {m : ℕ} {S S' : ClosedOrientedManifold m}

/-- If the boundary of a fundamental cycle of a bordism is a chain `y` of the incoming end
minus a chain of the outgoing end, both read in the bordism, then `-y` is a fundamental cycle
of the incoming end: the boundary is outgoing minus incoming, and the ends do not meet. -/
theorem isFundamentalCycle_neg_of_boundary_eq_in_sub_out (W : BordismB S S')
    {w : singularChain W.carrier (m + 1)} {y : singularChain S.carrier m}
    {y' : singularChain S'.carrier m} (hw : Manifold.IsFundamentalCycle W.orientation w)
    (hb : singularChainBoundary W.carrier (m + 1) w =
      singularChainPush m W.inEnd y - singularChainPush m W.outEnd y') :
    Manifold.IsFundamentalCycle S.orientation (-y) := by
  obtain ⟨y₁, y₁', hy₁, -, hb₁⟩ := W.exists_isFundamentalCycle_ends hw
  have hinj : Function.Injective W.inEnd := fun a b hab =>
    (Prod.ext_iff.1 (W.injective_inCollar hab)).2
  have hin : Set.range W.inEnd ⊆ Set.range W.inCollar :=
    Set.range_subset_iff.2 fun x => Set.mem_range_self (f := W.inCollar) (Manifold.halfLineMk 0, x)
  have hout : Set.range W.outEnd ⊆ Set.range W.outCollar :=
    Set.range_subset_iff.2 fun x =>
      Set.mem_range_self (f := W.outCollar) (Manifold.halfLineMk 0, x)
  have hdisj : Disjoint (Set.range W.inEnd) (Set.range W.outEnd) :=
    Set.disjoint_of_subset hin hout W.disjoint_range
  have e : singularChainPush m W.inEnd (y + y₁) = singularChainPush m W.outEnd (y' + y₁') := by
    rw [map_add, map_add, add_comm (singularChainPush m W.outEnd y')]
    exact sub_eq_sub_iff_add_eq_add.1 (hb.symm.trans hb₁)
  have hz : y + y₁ = 0 := singularChainPush_eq_zero_of_disjoint_range hinj hdisj e
  rw [neg_eq_of_add_eq_zero_right hz]
  exact hy₁

end BordismB
