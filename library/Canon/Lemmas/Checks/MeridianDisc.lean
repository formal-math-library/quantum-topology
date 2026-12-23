/-
The loops on the boundary of a tube of a knot that bound in the tube are the powers of the
meridian.
-/
import Canon.Knot.Peripheral
import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Lemmas.FundamentalGroup.TorusGenerators

/-!
# The meridian of a tube bounds in the tube

A meridian of a knot is a curve on the boundary of a tubular neighbourhood that bounds a disc in
the neighbourhood.  Here this is compared with the meridian of a tube, the class of one explicit
circle: a loop on the boundary torus is null homotopic in the tube exactly when its class is a power
of the class of this circle.

## Main results

* `map_tube_eq_one_iff`: the loops that are null homotopic in the tube.
* `exists_eq_meridian_zpow`: in the knot group they are powers of the meridian.
-/

open Knot

namespace Checks.MeridianDisc

variable {M : Type*} [TopologicalSpace M] {K : Set M}
  {ν : Circle × Metric.closedBall (0 : ℂ) 1 → M}

/-- **A loop on the boundary torus bounds in the tube exactly when it is a power of the meridian
loop.**  The class `α` of a loop on the torus `S¹ × S¹` becomes trivial in the tube, the image of
the solid torus, exactly when it is a power of the class of the circle `{z} × S¹`. -/
theorem map_tube_eq_one_iff (h : IsTube K ν) (p : Circle × Circle)
    (α : FundamentalGroup (Circle × Circle) p) :
    FundamentalGroup.map ((h.1.toHomeomorph : C(_, Set.range ν)).comp torusInclusion) p α = 1 ↔
      α ∈ Subgroup.zpowers
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (torusMeridianLoop p))) := by
  set m := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (torusMeridianLoop p))
  set f : C(Circle × Circle, Set.range ν) :=
    (h.1.toHomeomorph : C(_, Set.range ν)).comp torusInclusion
  constructor
  · intro hα
    obtain ⟨a, b, rfl⟩ := FundamentalGroup.torus_exists_eq_zpow_mul_zpow p.1 p.2
      (torusParallelLoop p) (torusMeridianLoop p) (fun _ => rfl) (fun _ => rfl) α
    -- the projection of the tube to the circle factor counts the turns along the knot
    let π : C(Set.range ν, Circle) :=
      ⟨fun x => (h.1.toHomeomorph.symm x).1, by fun_prop⟩
    have hπ : ∀ q : Circle × Circle, π (f q) = q.1 := fun q =>
      congrArg Prod.fst (h.1.toHomeomorph.symm_apply_apply (torusInclusion q))
    have hl : Circle.fundamentalGroupEquiv _ (FundamentalGroup.map π _ (FundamentalGroup.map f p
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (torusParallelLoop p))))) =
          Multiplicative.ofAdd 1 := by
      refine (Circle.fundamentalGroupEquiv_apply_eq_iff
        (((torusParallelLoop p).map f.continuous).map π.continuous)
        ⟨fun t => Complex.arg p.1 + 2 * Real.pi * t, by fun_prop⟩ (fun t => ?_) 1).2 (by simp)
      refine Eq.trans ?_ (hπ _).symm
      change Circle.exp (Complex.arg p.1 + 2 * Real.pi * t) = p.1 * Circle.exp (2 * Real.pi * t)
      rw [Circle.exp_add, Circle.exp_arg]
    have hm0 : Circle.fundamentalGroupEquiv _ (FundamentalGroup.map π _ (FundamentalGroup.map f p
        m)) = Multiplicative.ofAdd 0 := by
      refine (Circle.fundamentalGroupEquiv_apply_eq_iff
        (((torusMeridianLoop p).map f.continuous).map π.continuous)
        ⟨fun _ => Complex.arg p.1, by fun_prop⟩ (fun t => ?_) 0).2 (by simp)
      refine Eq.trans ?_ (hπ _).symm
      exact Circle.exp_arg p.1
    have h1 := congrArg (fun x => Circle.fundamentalGroupEquiv _ (FundamentalGroup.map π _ x)) hα
    simp only [map_mul, map_zpow, map_one] at h1
    rw [hl, hm0] at h1
    have ha : a = 0 := by simpa using congrArg Multiplicative.toAdd h1
    exact ⟨b, by simp [ha, m]⟩
  · rintro ⟨n, rfl⟩
    have : ContractibleSpace (Metric.closedBall (0 : ℂ) 1) :=
      (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
    let g : C(Metric.closedBall (0 : ℂ) 1, Set.range ν) :=
      ⟨fun v => h.1.toHomeomorph (p.1, v), by fun_prop⟩
    let c : Path (torusInclusion p).2 (torusInclusion p).2 :=
      ((torusMeridianLoop p).map torusInclusion.continuous).map continuous_snd
    have e : FundamentalGroup.map f p m = FundamentalGroup.map g _
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk c)) := rfl
    rw [map_zpow, e, Subsingleton.elim (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk c)) 1,
      map_one]
    exact one_zpow n

/-- **A loop on the boundary torus that bounds in the tube is a power of the meridian** in the
fundamental group of the complement of the knot. -/
theorem exists_eq_meridian_zpow (h : IsTube K ν) (p : Circle × Circle)
    {α : FundamentalGroup (Circle × Circle) p}
    (hα : FundamentalGroup.map ((h.1.toHomeomorph : C(_, Set.range ν)).comp torusInclusion) p α =
      1) : ∃ n : ℤ, FundamentalGroup.map h.boundaryTorus p α = h.meridian p ^ n := by
  obtain ⟨n, rfl⟩ := (map_tube_eq_one_iff h p α).1 hα
  exact ⟨n, map_zpow _ _ n⟩

end Checks.MeridianDisc
