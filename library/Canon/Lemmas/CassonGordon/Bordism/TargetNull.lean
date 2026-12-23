/-
Null-bordant maps to the target of the maps which carry a torsion character and a circle map.
-/
import Canon.Lemmas.CassonGordon.Bordism.TorsionTarget
import Canon.Lemmas.CassonGordon.Bordism.TorusNull
import Canon.Lemmas.CassonGordon.Filling.Direction

/-!
# Null-bordant maps to the torsion target times the circle

The part of the torsion target where the first coordinate does not vanish retracts by deformation
onto a circle, and a vector with vanishing last coordinate moves linearly to the last basis
vector without passing zero.  So, if closed 3-manifolds bound, two kinds of maps of closed
3-manifolds to the product of the target and the circle are null-bordant.

## Main results

* `Knot.CassonGordon.mk_eq_zero_of_forall_firstCoord_ne_zero`: maps off the core.
* `Knot.CassonGordon.mk_eq_zero_of_lastCoord_eq_zero`: maps with a lift to a hyperplane.
-/

open scoped Manifold ContDiff Topology unitInterval
open Set Function BordismB Complex

noncomputable section

namespace Knot.CassonGordon

variable {m : ℕ} [NeZero m]

/-- Two points of the circle with the same `m`-th power differ by a root of unity of the action. -/
theorem exists_toCircle_mul_eq_of_pow_eq {u v : Circle} (h : u ^ m = v ^ m) :
    ∃ g : ZMod m, ZMod.toCircle g * u = v := by
  have hw : ((v * u⁻¹ : Circle) : ℂ) ^ m = 1 := by
    rw [← Circle.coe_pow, mul_pow, inv_pow, h, mul_inv_cancel, Circle.coe_one]
  obtain ⟨i, -, hi⟩ :=
    (Complex.isPrimitiveRoot_exp m (NeZero.ne m)).eq_pow_of_pow_eq_one hw
  refine ⟨(i : ZMod m), Circle.ext ?_⟩
  rw [Circle.coe_mul, ZMod.toCircle_natCast]
  rw [← Complex.exp_nat_mul] at hi
  rw [show (2 : ℂ) * Real.pi * Complex.I * (i : ℂ) / (m : ℂ) =
    (i : ℂ) * (2 * Real.pi * Complex.I / (m : ℂ)) by ring, hi, ← Circle.coe_mul,
    inv_mul_cancel_right]

/-- The vector on the first axis with a given point of the circle. -/
def axisVector : C(Circle, TorsionSphere m) :=
  ⟨fun u => ⟨![(u : ℂ), 0, 0], fun h => Circle.coe_ne_zero u (congrFun h 0)⟩,
    Continuous.subtype_mk (continuous_pi fun i => by
      fin_cases i <;> simp <;> fun_prop) _⟩

variable (hpt : ∀ L : ClosedOrientedManifold 3,
  SingularBordismGroup.mk (ContinuousMap.const L.carrier PUnit.unit.{1}) = 0)

include hpt

/-- **Maps off the core are null-bordant.** -/
theorem mk_eq_zero_of_forall_firstCoord_ne_zero {L : ClosedOrientedManifold 3}
    (f : C(L.carrier, TorsionTarget m × Circle))
    (hf : ∀ l, (f l).1 ∈ torsionProj m '' {z | z.1 0 ≠ 0}) :
    SingularBordismGroup.mk f = 0 := by
  let U : Set (TorsionTarget m) := torsionProj m '' {z | z.1 0 ≠ 0}
  have hsmul : ∀ (g : Multiplicative (ZMod m)) (z : TorsionSphere m),
      (g • z).1 0 = (ZMod.toCircle g.toAdd : ℂ) * z.1 0 := fun _ _ => rfl
  have hpre : torsionProj m ⁻¹' U = {z | z.1 0 ≠ 0} := by
    refine Subset.antisymm (fun z ⟨w, hw, hwz⟩ => ?_) fun z hz => ⟨z, hz, rfl⟩
    obtain ⟨g, rfl⟩ := (isQuotientCoveringMap_torsionProj m).apply_eq_iff_mem_orbit.1 hwz
    intro h0
    refine hw ?_
    rw [hsmul, h0, mul_zero]
  let q : C((torsionProj m ⁻¹' U : Set _), U) :=
    ⟨U.restrictPreimage (torsionProj m), (torsionProj m).continuous.restrictPreimage⟩
  have hq : IsOpenQuotientMap q := ⟨fun x => by
    obtain ⟨z, hz, hzx⟩ := x.2
    exact ⟨⟨z, z, hz, rfl⟩, Subtype.ext hzx⟩, q.continuous,
    (isQuotientCoveringMap_torsionProj m).isOpenQuotientMap.isOpenMap.restrictPreimage U⟩
  have hne : ∀ z : (torsionProj m ⁻¹' U : Set _), z.1.1 0 ≠ 0 := fun z =>
    (hpre.le z.2 :)
  -- the deformation onto the first axis
  let coord : C((torsionProj m ⁻¹' U : Set _), Fin 3 → ℂ) :=
    ⟨fun z => z.1.1, (continuous_subtype_val :
      Continuous fun z : {z : Fin 3 → ℂ // z ≠ 0} => z.1).comp continuous_subtype_val⟩
  let def₀ : I × (torsionProj m ⁻¹' U : Set _) → Fin 3 → ℂ := fun p i => if i = 0 then
      (((1 - p.1.1) + p.1.1 * ‖coord p.2 0‖⁻¹ : ℝ) : ℂ) * coord p.2 0
    else ((1 - p.1.1 : ℝ) : ℂ) * coord p.2 i
  have hdef₀ : ∀ p, def₀ p ≠ 0 := fun p h => by
    have h0 := congrFun h 0
    simp only [def₀, if_true, Pi.zero_apply, mul_eq_zero, Complex.ofReal_eq_zero] at h0
    rcases h0 with h0 | h0
    · have h1 : 0 < ‖coord p.2 0‖⁻¹ := inv_pos.2 (norm_pos_iff.2 (hne p.2))
      nlinarith [p.1.2.1, p.1.2.2, mul_nonneg p.1.2.1 h1.le]
    · exact hne p.2 h0
  have hdefc : Continuous def₀ := by
    have hc : ∀ i, Continuous fun p : I × (torsionProj m ⁻¹' U : Set _) => coord p.2 i :=
      fun i => (continuous_apply i).comp (coord.continuous.comp continuous_snd)
    have ht : Continuous fun p : I × (torsionProj m ⁻¹' U : Set _) => (p.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    refine continuous_pi fun i => ?_
    by_cases hi : i = 0
    · simp only [def₀, hi, if_true]
      exact (Complex.continuous_ofReal.comp ((continuous_const.sub ht).add
        (ht.mul ((hc 0).norm.inv₀ fun p => norm_ne_zero_iff.2 (hne p.2))))).mul (hc 0)
    · simp only [def₀, hi, if_false]
      exact (Complex.continuous_ofReal.comp (continuous_const.sub ht)).mul (hc i)
  let H : C(I × (torsionProj m ⁻¹' U : Set _), TorsionTarget m) :=
    (torsionProj m).comp ⟨fun p => ⟨def₀ p, hdef₀ p⟩, hdefc.subtype_mk hdef₀⟩
  have hqI : IsOpenQuotientMap (Prod.map (id : I → I) q) := IsOpenQuotientMap.id.prodMap hq
  have horb : ∀ z z' : (torsionProj m ⁻¹' U : Set _), q z = q z' →
      ∃ g : Multiplicative (ZMod m), g • z'.1 = z.1 := fun z z' h =>
    (isQuotientCoveringMap_torsionProj m).apply_eq_iff_mem_orbit.1 (congrArg Subtype.val h)
  have hHf : FactorsThrough H ((⟨Prod.map id q, hqI.continuous⟩ : C(_, I × U))) := by
    rintro ⟨t, z⟩ ⟨t', z'⟩ h
    obtain ⟨rfl, hz⟩ := Prod.mk.inj h
    obtain ⟨g, hg⟩ := horb z z' hz
    refine (isQuotientCoveringMap_torsionProj m).apply_eq_iff_mem_orbit.2
      ⟨g, Subtype.ext (funext fun i => ?_)⟩
    have hzi : ∀ j, coord z j = (ZMod.toCircle g.toAdd : ℂ) * coord z' j := fun j =>
      (congrArg (fun w : TorsionSphere m => w.1 j) hg).symm
    show (ZMod.toCircle g.toAdd : ℂ) * def₀ (t, z') i = def₀ (t, z) i
    by_cases hi : i = 0
    · simp only [def₀, hi, if_true, hzi, norm_mul, Circle.norm_coe, one_mul]
      ring
    · simp only [def₀, hi, if_false, hzi]
      ring
  let H' : C(I × U, TorsionTarget m) :=
    (hqI.isQuotientMap (f := (⟨Prod.map id q, hqI.continuous⟩ : C(_, I × U)))).lift H hHf
  have hH' : ∀ t z, H' (t, q z) = H (t, z) := fun t z => DFunLike.congr_fun
    ((hqI.isQuotientMap (f := (⟨Prod.map id q, hqI.continuous⟩ : C(_, I × U)))).lift_comp H hHf)
    (t, z)
  -- the retraction to the circle
  let ρ₀ : C((torsionProj m ⁻¹' U : Set _), Circle) :=
    ⟨fun z => circleArg (coord z 0) ^ m, continuous_iff_continuousAt.2 fun z =>
      ((continuousAt_circleArg (hne z)).comp (f := fun w => coord w 0)
        ((continuous_apply 0).comp coord.continuous).continuousAt).pow m⟩
  have hρ₀ : FactorsThrough ρ₀ q := fun z z' h => by
    obtain ⟨g, hg⟩ := horb z z' h
    show circleArg (coord z 0) ^ m = circleArg (coord z' 0) ^ m
    rw [show coord z 0 = (ZMod.toCircle g.toAdd : ℂ) * coord z' 0 from
        (congrArg (fun w : TorsionSphere m => w.1 0) hg).symm,
      circleArg_mul (Circle.coe_ne_zero _) (show coord z' 0 ≠ 0 from hne z'), circleArg_coe, mul_pow, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul,
      ZMod.natCast_self, zero_mul, AddChar.map_zero_eq_one, one_mul]
  let ρ : C(U, Circle) := hq.isQuotientMap.lift ρ₀ hρ₀
  have hρ : ∀ z, ρ (q z) = ρ₀ z := fun z =>
    DFunLike.congr_fun (hq.isQuotientMap.lift_comp ρ₀ hρ₀) z
  -- the circle in the target
  let pw : C(Circle, Circle) := ⟨fun u => u ^ m, continuous_pow m⟩
  have hpw : Topology.IsQuotientMap pw := by
    refine pw.continuous.isClosedMap.isQuotientMap pw.continuous fun w =>
      ⟨Circle.exp ((w : ℂ).arg / m), ?_⟩
    show Circle.exp ((w : ℂ).arg / m) ^ m = w
    rw [← Circle.exp_natCast_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (NeZero.ne m)),
      Circle.exp_arg]
  have hj₀ : FactorsThrough ((torsionProj m).comp axisVector) pw := fun u u' h => by
    obtain ⟨g, hg⟩ := exists_toCircle_mul_eq_of_pow_eq (m := m) h.symm
    refine (isQuotientCoveringMap_torsionProj m).apply_eq_iff_mem_orbit.2
      ⟨Multiplicative.ofAdd g, Subtype.ext (funext fun i => ?_)⟩
    subst hg
    show (ZMod.toCircle g : ℂ) * ![(u' : ℂ), 0, 0] i =
      ![((ZMod.toCircle g * u' : Circle) : ℂ), 0, 0] i
    fin_cases i <;> simp
  let j : C(Circle, TorsionTarget m) := hpw.lift _ hj₀
  have hj : ∀ u, j (u ^ m) = torsionProj m (axisVector u) := fun u =>
    DFunLike.congr_fun (hpw.lift_comp _ hj₀) u
  have h1 : ∀ x : U, H' (1, x) = j (ρ x) := fun x => by
    obtain ⟨z, rfl⟩ := hq.surjective x
    rw [hH', hρ]
    refine Eq.trans ?_ (hj _).symm
    refine congrArg (torsionProj m) (Subtype.ext (funext fun i => ?_))
    show def₀ (1, z) i = ![(circleArg (coord z 0) : ℂ), 0, 0] i
    fin_cases i <;> simp [def₀, coe_circleArg (show coord z 0 ≠ 0 from hne z), div_eq_inv_mul]
  have h0 : ∀ x : U, H' (0, x) = x.1 := fun x => by
    obtain ⟨z, rfl⟩ := hq.surjective x
    rw [hH']
    refine congrArg (torsionProj m) (Subtype.ext (funext fun i => ?_))
    show def₀ (0, z) i = coord z i
    by_cases hi : i = 0 <;> simp [def₀, hi]
  -- the map factors through the product of two circles up to homotopy
  let f₁ : C(L.carrier, U) := ⟨fun l => ⟨(f l).1, hf l⟩, f.continuous.fst.subtype_mk _⟩
  let f₂ : C(L.carrier, Circle) := ⟨fun l => (f l).2, f.continuous.snd⟩
  have hhom : f.Homotopic ((j.prodMap (ContinuousMap.id Circle)).comp
      ((ρ.comp f₁).prodMk f₂)) :=
    ⟨{ toFun := fun p => (H' (p.1, f₁ p.2), f₂ p.2)
       continuous_toFun := by fun_prop
       map_zero_left := fun l => Prod.ext (h0 _) rfl
       map_one_left := fun l => Prod.ext (h1 _) rfl }⟩
  rw [SingularBordismGroup.mk_eq_mk_of_homotopic hhom, ← SingularBordismGroup.map_mk,
    SingularBordismGroup.mk_eq_zero_of_torus hpt, map_zero]

/-- **Maps with a lift to a hyperplane are null-bordant.** -/
theorem mk_eq_zero_of_lastCoord_eq_zero {L : ClosedOrientedManifold 3}
    (f : C(L.carrier, TorsionTarget m × Circle)) (F : C(L.carrier, TorsionSphere m))
    (hF : ∀ l, (F l).1 2 = 0) (hf : ∀ l, (f l).1 = torsionProj m (F l)) :
    SingularBordismGroup.mk f = 0 := by
  let e : TorsionSphere m := ⟨![0, 0, 1], fun h => one_ne_zero (congrFun h 2)⟩
  let H : C(I × L.carrier, TorsionSphere m) :=
    ⟨fun p => ⟨fun i => ((1 - p.1.1 : ℝ) : ℂ) * (F p.2).1 i + (p.1.1 : ℂ) * e.1 i, fun h => by
      have h2 : (p.1.1 : ℂ) = 0 := by simpa [hF, e] using congrFun h 2
      refine (F p.2).2 (funext fun i => ?_)
      simpa [Complex.ofReal_eq_zero.1 h2] using congrFun h i⟩,
      Continuous.subtype_mk (continuous_pi fun i => by
        have hc : Continuous fun p : I × L.carrier => (F p.2).1 i :=
          (continuous_apply i).comp (continuous_subtype_val.comp
            (F.continuous.comp continuous_snd))
        exact ((Complex.continuous_ofReal.comp (continuous_const.sub
          (continuous_subtype_val.comp continuous_fst))).mul hc).add
          ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).mul
            continuous_const)) _⟩
  let f₂ : C(L.carrier, Circle) := ⟨fun l => (f l).2, f.continuous.snd⟩
  have hhom : f.Homotopic
      (((ContinuousMap.const Circle (torsionProj m e)).prodMk (ContinuousMap.id Circle)).comp
        f₂) :=
    ⟨{ toFun := fun p => (torsionProj m (H p), f₂ p.2)
       continuous_toFun := by fun_prop
       map_zero_left := fun l => Prod.ext ((congrArg (torsionProj m) (Subtype.ext
         (funext fun i => show ((1 - 0 : ℝ) : ℂ) * (F l).1 i + ((0 : ℝ) : ℂ) * e.1 i = (F l).1 i
           by simp))).trans (hf l).symm) rfl
       map_one_left := fun l => Prod.ext (congrArg (torsionProj m) (Subtype.ext
         (funext fun i => show ((1 - 1 : ℝ) : ℂ) * (F l).1 i + ((1 : ℝ) : ℂ) * e.1 i = e.1 i
           by simp))) rfl }⟩
  rw [SingularBordismGroup.mk_eq_mk_of_homotopic hhom, ← SingularBordismGroup.map_mk,
    SingularBordismGroup.mk_eq_zero_of_circle hpt, map_zero]

end Knot.CassonGordon
