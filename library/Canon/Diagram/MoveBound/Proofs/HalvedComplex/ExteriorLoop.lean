/-
Null-homotopic loops in the exterior of a grid diagram of the trivial knot.
-/
import Canon.Diagram.MoveBound.Proofs.HalvedComplex.JoinKnot
import Canon.Diagram.MoveBound.Proofs.HalvedComplex.CocycleCircle
import Canon.Diagram.MoveBound.Proofs.HalvedComplex.Retraction
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.Meridians.CutSystem
import Canon.Other.Proofs.Lemmas.Topology.CircleMapLoop

/-!
# Loops in the exterior of the trivial knot

The exterior is a retract of the join off the arcs, whose fundamental group is infinite cyclic for
the trivial knot.  So a map to the circle that turns once on some loop of the exterior finds the
loops that are null-homotopic: those on which it does not turn.

## Main results

* `LowDimensionalTopology.nullhomotopic_circleCurve_of_retract`.
* `LowDimensionalTopology.GridJoin.nullhomotopic_circleCurve_exterior`.
-/

open Canon

namespace LowDimensionalTopology

/-- In a retract of a path-connected space with infinite cyclic fundamental group, a loop on which
a map to the circle does not turn is null-homotopic, if the map turns once on some loop. -/
theorem nullhomotopic_circleCurve_of_retract {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [PathConnectedSpace Y] {i : C(X, Y)} {r : C(Y, X)}
    (hri : r.comp i = ContinuousMap.id X)
    (hgroup : ∀ y, Nonempty (FundamentalGroup Y y ≃* Multiplicative ℤ)) (f : C(X, Circle))
    {x y : X} {m : Path x x} {p : Path y y}
    (hm : circleDegreeHom f x (FundamentalGroup.fromPath (.mk m)) = Multiplicative.ofAdd 1)
    (hp : circleDegreeHom f y (FundamentalGroup.fromPath (.mk p)) = 1) :
    p.circleCurve.Nullhomotopic := by
  have hret : ∀ z, r (i z) = z := fun z => DFunLike.congr_fun hri z
  have hlift : ∀ {z : X} (a : FundamentalGroup X z),
      circleDegreeHom (f.comp r) (i z) (FundamentalGroup.map i z a) = circleDegreeHom f z a := by
    intro z a
    obtain ⟨q, rfl⟩ : ∃ q : Path z z, FundamentalGroup.fromPath (.mk q) = a := Quotient.exists_rep a
    obtain ⟨L, k, hL, hk⟩ := exists_loop_lift f q
    rw [circleDegreeHom_of_lift f L hL hk]
    exact circleDegreeHom_of_lift (p := q.map i.continuous) (f.comp r) L
      (fun s => by simp [hL, hret]) hk
  let γ : Path x y :=
    ((PathConnectedSpace.somePath (i x) (i y)).map r.continuous).cast (hret x).symm (hret y).symm
  obtain ⟨e⟩ := hgroup (i y)
  have hone := eq_one_of_circleDegreeHom e (f.comp r)
    (m := FundamentalGroup.map i y
      (FundamentalGroup.fundamentalGroupMulEquivOfPath γ (FundamentalGroup.fromPath (.mk m))))
    (by rw [hlift, circleDegreeHom_changeBase, hm])
    (p := FundamentalGroup.map i y (FundamentalGroup.fromPath (.mk p))) (by rw [hlift, hp])
  have hnull : (p.map i.continuous).Homotopic (Path.refl (i y)) :=
    Path.Homotopic.Quotient.eq.1 hone
  have h := homotopic_circleCurve (hnull.map r)
  refine ⟨y, ?_⟩
  convert h using 1 <;> refine ContinuousMap.ext fun z => ?_ <;>
    obtain ⟨t, rfl⟩ := surjective_exp_two_pi z <;> simp [Path.circleCurve_exp, hret]

namespace GridJoin

variable {n : ℕ} [NeZero n]

/-- **A loop of the exterior of the trivial knot on which a map to the circle does not turn is
null-homotopic, if the map turns once on some loop.** -/
theorem nullhomotopic_circleCurve_exterior (hn : 3 ≤ n) {G : Grid.Diagram n}
    (h : G.Presents Knot.unknot.toSphere) (f : C((exterior G).geometricComplex.space, Circle))
    {x y : (exterior G).geometricComplex.space} {m : Path x x} {p : Path y y}
    (hm : circleDegreeHom f x (FundamentalGroup.fromPath (.mk m)) = Multiplicative.ofAdd 1)
    (hp : circleDegreeHom f y (FundamentalGroup.fromPath (.mk p)) = 1) :
    p.circleCurve.Nullhomotopic := by
  have := pathConnectedSpace_join_diff_arcs hn h
  obtain ⟨i, r, hri⟩ := exists_retraction_exterior G
  exact nullhomotopic_circleCurve_of_retract hri (nonempty_fundamentalGroup_mulEquiv_int hn h) f
    hm hp

end GridJoin

end LowDimensionalTopology
