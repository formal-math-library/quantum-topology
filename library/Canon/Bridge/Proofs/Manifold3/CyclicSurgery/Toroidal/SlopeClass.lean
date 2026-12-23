/-
The classes of slopes of a torus mapped into a space.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.FillingGroup
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.Toroidal.Isotropy
import Canon.Lemmas.FundamentalGroup.NullhomotopicMap
import Canon.Lemmas.FundamentalGroup.Torus

/-!
# Slope classes

The class of a slope of the torus at the point `(1, 1)`, pushed into a space along a map and a
path, against the curve of the slope: a homomorphism which kills the class kills all loops through
the curve, and a map in which the curve is null-homotopic kills the class.

## Main definitions

* `Manifold3.CyclicSurgery.slopeClass`

## Main results

* `Manifold3.CyclicSurgery.killsLoopsThrough_of_slopeClass`
* `Manifold3.CyclicSurgery.map_slopeClass_eq_one`
* `Manifold3.CyclicSurgery.map_conj_loop_eq`
-/

noncomputable section

open Set Topology
open FundamentalGroup (fundamentalGroupMulEquivOfPath)
open Path.Homotopic.Quotient renaming mk → qmk

namespace Manifold3.CyclicSurgery

/-- The class with the coordinates `t` of the torus. -/
def slopeClass (t : ℤ × ℤ) : FundamentalGroup (Circle × Circle) (1, 1) :=
  (FundamentalGroup.torusEquiv 1 1).symm (Multiplicative.ofAdd t.1, Multiplicative.ofAdd t.2)

/-- Sums of coordinates are products of classes. -/
theorem slopeClass_add (t s : ℤ × ℤ) : slopeClass (t + s) = slopeClass t * slopeClass s := by
  rw [slopeClass, slopeClass, slopeClass, ← map_mul]
  rfl

/-- Multiples of coordinates are powers of classes. -/
theorem slopeClass_zsmul (n : ℤ) (t : ℤ × ℤ) : slopeClass (n • t) = slopeClass t ^ n := by
  rw [slopeClass, slopeClass, ← map_zpow]
  refine congrArg _ (Prod.ext ?_ ?_) <;> exact ofAdd_zsmul _ _

/-- Every class is that of its coordinates. -/
theorem exists_slopeClass_eq (P : FundamentalGroup (Circle × Circle) (1, 1)) :
    ∃ t, slopeClass t = P :=
  ⟨(Multiplicative.toAdd (FundamentalGroup.torusEquiv 1 1 P).1,
    Multiplicative.toAdd (FundamentalGroup.torusEquiv 1 1 P).2), by
    rw [slopeClass, MulEquiv.symm_apply_eq]
    rfl⟩

/-- The curves start at `(1, 1)`. -/
theorem circlesCurve_one (p q : ℤ) : circlesCurve p q 1 = (1, 1) :=
  Prod.ext (one_zpow p) (one_zpow q)

/-- The curve with coordinates `t` carries the class `t`. -/
theorem mapOfEq_circlesCurve (t : ℤ × ℤ) :
    FundamentalGroup.mapOfEq (circlesCurve t.1 t.2) (circlesCurve_one t.1 t.2)
      (FundamentalGroup.fromPath (qmk Canon.circlePath)) = slopeClass t := by
  let l : Path ((1 : Circle), (1 : Circle)) (1, 1) :=
    (Canon.circlePath.map (circlesCurve t.1 t.2).continuous).cast (circlesCurve_one t.1 t.2).symm
      (circlesCurve_one t.1 t.2).symm
  refine (FundamentalGroup.mapOfEq_apply _ _ _).trans ?_
  rw [slopeClass, MulEquiv.eq_symm_apply]
  refine (FundamentalGroup.torusEquiv_apply_eq_iff l ⟨fun s => t.1 * (2 * Real.pi * (s : ℝ)),
    by fun_prop⟩ ⟨fun s => t.2 * (2 * Real.pi * (s : ℝ)), by fun_prop⟩ (fun s => ?_) (fun s => ?_)
    t.1 t.2).2 ⟨by simp, by simp⟩
  · show Circle.exp (t.1 * (2 * Real.pi * (s : ℝ))) = Circle.exp (2 * Real.pi * (s : ℝ)) ^ t.1
    rw [← Circle.exp_zsmul, zsmul_eq_mul]
  · show Circle.exp (t.2 * (2 * Real.pi * (s : ℝ))) = Circle.exp (2 * Real.pi * (s : ℝ)) ^ t.2
    rw [← Circle.exp_zsmul, zsmul_eq_mul]

variable {A : Type*} [TopologicalSpace A]

/-- The based class of a closed curve, with the point of the curve renamed. -/
theorem ofPath_mapOfEq_circlePath (γ : C(Circle, A)) {y a₀ : A} (h : γ 1 = y) (c : Path a₀ y) :
    fundamentalGroupMulEquivOfPath c.symm
        (FundamentalGroup.mapOfEq γ h (FundamentalGroup.fromPath (qmk Canon.circlePath))) =
      FundamentalGroup.fromPath (qmk (((c.cast rfl h).trans
        (Canon.circlePath.map γ.continuous)).trans (c.cast rfl h).symm)) := by
  subst h
  rw [FundamentalGroup.mapOfEq_apply]
  refine congrArg FundamentalGroup.fromPath ?_
  show (qmk c.symm).symm.trans ((qmk (Canon.circlePath.map γ.continuous)).trans (qmk c.symm)) = _
  rw [← Path.Homotopic.Quotient.mk_symm, Path.symm_symm, ← Path.Homotopic.Quotient.trans_assoc,
    ← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_trans]
  rfl

/-- The pushed class of a slope is the based class of its curve. -/
theorem map_slopeClass (τ : C(Circle × Circle, A)) (t : ℤ × ℤ) :
    FundamentalGroup.map τ (1, 1) (slopeClass t) =
      FundamentalGroup.mapOfEq (τ.comp (circlesCurve t.1 t.2))
        (congrArg τ (circlesCurve_one t.1 t.2))
        (FundamentalGroup.fromPath (qmk Canon.circlePath)) := by
  rw [← mapOfEq_circlesCurve t]
  have key : ∀ {y : Circle × Circle} (h : circlesCurve t.1 t.2 1 = y)
      (g : FundamentalGroup Circle 1),
      FundamentalGroup.map τ y (FundamentalGroup.mapOfEq (circlesCurve t.1 t.2) h g) =
        FundamentalGroup.mapOfEq (τ.comp (circlesCurve t.1 t.2)) (congrArg τ h) g := by
    rintro _ rfl g
    rw [FundamentalGroup.mapOfEq_apply, FundamentalGroup.mapOfEq_apply]
    induction g using Quotient.inductionOn with
    | _ l => rfl
  exact key _ _

/-- **A homomorphism that kills the class of a slope kills the loops through its curve.** -/
theorem killsLoopsThrough_of_slopeClass (τ : C(Circle × Circle, A)) (t : ℤ × ℤ) {a₀ : A}
    (c : Path a₀ (τ (1, 1))) {G : Type*} [Group G] (ψ : FundamentalGroup A a₀ →* G)
    (h : ψ (fundamentalGroupMulEquivOfPath c.symm
      (FundamentalGroup.map τ (1, 1) (slopeClass t))) = 1) :
    Canon.KillsLoopsThrough ψ (τ.comp (circlesCurve t.1 t.2)) := by
  refine Canon.killsLoopsThrough_of_curve ψ _
    (c.cast rfl (congrArg τ (circlesCurve_one t.1 t.2))) ?_
  rw [map_slopeClass, ofPath_mapOfEq_circlePath] at h
  exact h

/-- **A map in which the curve of a slope is null-homotopic kills its class.** -/
theorem map_slopeClass_eq_one (τ : C(Circle × Circle, A)) (t : ℤ × ℤ) {Z : Type*}
    [TopologicalSpace Z] (j : C(A, Z)) (h : (j.comp (τ.comp (circlesCurve t.1 t.2))).Nullhomotopic)
    {a₀ : A} (c : Path a₀ (τ (1, 1))) :
    FundamentalGroup.map j a₀
      (fundamentalGroupMulEquivOfPath c.symm
        (FundamentalGroup.map τ (1, 1) (slopeClass t))) = 1 := by
  rw [FundamentalGroup.map_fundamentalGroupMulEquivOfPath, map_slopeClass]
  refine (congrArg _ ?_).trans (map_one _)
  have key : ∀ {y : A} (hy : τ.comp (circlesCurve t.1 t.2) 1 = y) (g : FundamentalGroup Circle 1),
      FundamentalGroup.map j y
        (FundamentalGroup.mapOfEq (τ.comp (circlesCurve t.1 t.2)) hy g) = 1 := by
    rintro _ rfl g
    rw [FundamentalGroup.mapOfEq_apply]
    induction g using Quotient.inductionOn with
    | _ l =>
      exact (rfl : _ = FundamentalGroup.map (j.comp (τ.comp (circlesCurve t.1 t.2))) 1 ⟦l⟧).trans
        (FundamentalGroup.map_eq_one_of_nullhomotopic _ h 1 _)
  exact key _ _

/-- A homomorphism to a commutative group gives every based copy of the curve of a slope the
value of its class. -/
theorem map_conj_loop_eq (τ : C(Circle × Circle, A)) (t : ℤ × ℤ) {a₀ : A}
    (c : Path a₀ (τ (1, 1))) {H : Type*} [CommGroup H] (φ : FundamentalGroup A a₀ →* H)
    (p : Path a₀ (τ.comp (circlesCurve t.1 t.2) (Circle.exp 0))) :
    φ (FundamentalGroup.fromPath (qmk ((p.trans ((Circle.loop 0 1).map
        (τ.comp (circlesCurve t.1 t.2)).continuous)).trans p.symm))) =
      φ (fundamentalGroupMulEquivOfPath c.symm
        (FundamentalGroup.map τ (1, 1) (slopeClass t))) := by
  let γ := τ.comp (circlesCurve t.1 t.2)
  have h1 : γ 1 = τ (1, 1) := congrArg τ (circlesCurve_one t.1 t.2)
  let p' : Path a₀ (τ (1, 1)) := p.cast rfl (by rw [Circle.exp_zero, h1])
  have hp : (p.trans ((Circle.loop 0 1).map γ.continuous)).trans p.symm =
      ((p'.cast rfl h1).trans (Canon.circlePath.map γ.continuous)).trans
        (p'.cast rfl h1).symm := by
    refine Path.ext (funext fun s => ?_)
    simp only [Path.trans_apply, Path.symm_apply, Path.cast_coe, Path.map_coe, Function.comp_apply, p']
    split_ifs
    · rfl
    · show γ (Circle.exp (0 + ((1 : ℤ) : ℝ) * _ * (2 * Real.pi))) = γ (Circle.exp (2 * Real.pi * _))
      congr 2
      push_cast
      ring
    · rfl
  refine (congrArg (fun q => φ (FundamentalGroup.fromPath (qmk q))) hp).trans ?_
  rw [← ofPath_mapOfEq_circlePath γ h1 p', map_slopeClass]
  set x := FundamentalGroup.mapOfEq γ h1 (FundamentalGroup.fromPath (qmk Canon.circlePath))
  have hh : p'.symm.Homotopic (c.symm.trans (c.trans p'.symm)) := Path.Homotopic.Quotient.eq.1 (by
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
    rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.refl_trans])
  rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_congr hh,
    FundamentalGroup.fundamentalGroupMulEquivOfPath_trans,
    FundamentalGroup.fundamentalGroupMulEquivOfPath_loop, MulAut.conj_apply, map_mul, map_mul,
    map_inv, mul_inv_cancel_comm]

end Manifold3.CyclicSurgery
