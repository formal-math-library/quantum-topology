/-
The first Chern class of a complex spin structure of a closed 4-manifold is characteristic.
-/
import Canon.Lemmas.Bordism.BoundarylessEnds
import Canon.Lemmas.ComparisonTheorems.QuadraticLinking.Characteristic.SignClass
import Canon.Lemmas.FloerAnalysis.EN.RiemannianMetric
import Canon.Lemmas.Manifold.FundamentalCyclePushDense
import Canon.Lemmas.Manifold.SpincFour.Existence.FrameCover
import Canon.Manifold.Orientation.ModelChange

/-!
# The first Chern class of a closed 4-manifold is characteristic

Let a closed oriented 4-manifold have an almost complex structure off finitely many points, with the
first Chern class `c`.  For every integral class `n` of degree two the number `n · n - n · c` is
even: off the points `c` is modulo two the sign of the changes of frames, and classes with the
parity of the sign are characteristic by the index theorem.

## Main results

* `ComparisonTheorems.QuadraticLinking.even_self_sub_chernClass`.
-/

open scoped Manifold ContDiff
open Set Function Manifold AlgebraicTopology FloerAnalysis
open SpincStructureFour

noncomputable section

namespace ComparisonTheorems.QuadraticLinking

/-- **The first Chern class is characteristic**: for every integral cocycle `n` of a closed oriented
4-manifold with a complex spin structure `n ⌣ n` and `n ⌣ c` have values of one parity, where `c` is
the first Chern class. -/
theorem even_self_sub_chernClass (X : BordismB (BordismB.ClosedOrientedManifold.empty 3)
      (BordismB.ClosedOrientedManifold.empty 3)) (S : AlmostComplexPair X.orientation)
    {c : relativeCocycles ℤ X.carrier ℤ (∅ : Set X.carrier) 2}
    (hc : S.IsChernClass (Submodule.Quotient.mk c))
    (n : relativeCocycles ℤ X.carrier ℤ (∅ : Set X.carrier) 2)
    {z : singularChain X.carrier (2 + 2)} (hz : IsFundamentalCycle X.orientation z) :
    Even (Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) 2 2 n.1 n.1) z -
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) 2 2 n.1 c.1) z) := by
  let M : BordismB.ClosedOrientedManifold (2 + 2) :=
    { carrier := OverEuclidean 4 X.carrier
      orientation := OverEuclidean.orientation 4 X.orientation }
  let φ : X.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡 4⟯ M.carrier := OverEuclidean.diffeomorph 4 X.carrier ∞
  have hφ : X.orientation.Preserves M.orientation φ := ModelChange.preserves_equiv _ _ _
  let ψ : C(M.carrier, X.carrier) := φ.symm.toHomeomorph
  let f : C(X.carrier, M.carrier) := φ.toHomeomorph
  rcases isEmpty_or_nonempty M.carrier with hM | hM
  · have h0 : z = 0 := Finsupp.support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun σ _ =>
      hM.elim (φ (SingularSimplex.toMap σ (stdSimplex.vertex 0))))
    simp [h0]
  obtain ⟨R⟩ := CechDeRham.Retract.nonempty (n := 4) (M := M.carrier)
  obtain ⟨g⟩ := exists_riemannianMetric_of_modelWithCorners (I := 𝓡 4) (M := M.carrier)
  obtain ⟨W, sgn, hW, hcoc, hlift⟩ := Existence.exists_frameLifts g M.orientation
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 4)) M.carrier
  have hz' : IsFundamentalCycle M.orientation (singularChainPush (2 + 2) f z) := by
    refine hz.push_of_dense (by simp) f ?_ (fun y _ => subset_closure (mem_univ y)) fun y _ _ =>
      ⟨φ.symm y, φ.apply_symm_apply y, BoundarylessManifold.isInteriorPoint,
        φ.mdifferentiable (by simp) _, hφ _, fun x' h => φ.injective (h.trans (by simp))⟩
    rw [singularChainBoundary_singularChainPush]
    exact singularChainPush_mem_singularChainsIn _ _
      (fun x hx => by simp [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx) hz.2.1
  have hcocycle : ∀ a : relativeCocycles ℤ X.carrier ℤ (∅ : Set X.carrier) 2,
      singularCochainMap ℤ ℤ 2 ψ a.1 ∈ singularCocyclesB ℤ M.carrier ℤ 2 := fun a => by
    rw [mem_singularCocycles_iff, ← singularCochainMap_singularCoboundary,
      mem_singularCocycles_iff.1 a.2.2, map_zero]
  have hval : ∀ a b : singularCochain X.carrier ℤ 2,
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) 2 2 (singularCochainMap ℤ ℤ 2 ψ a)
        (singularCochainMap ℤ ℤ 2 ψ b)) (singularChainPush (2 + 2) f z) =
        Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) 2 2 a b) z := fun a b => by
    rw [← singularCochainMap_cochainCup, linearCombination_singularChainPush]
    congr 2
  have h := even_self_sub_of_off_points R hW hcoc hlift (S.punctures.finite_toSet.image φ)
    (hcocycle c) (fun V hV hPV => exists_coboundary_off_punctures hφ R hW hcoc hlift hc hV
      fun p hp => hPV (mem_image_of_mem φ hp)) (hcocycle n) hz'
  rwa [hval, hval] at h

end ComparisonTheorems.QuadraticLinking

end
