import Canon.CobordismSingularities.Datum
import Canon.Lemmas.Bordism.Higher.FramedPoint
import Canon.Lemmas.CobordismSingularities.ConeCurve
import Canon.Lemmas.CobordismSingularities.LengthZero
import Canon.Lemmas.CobordismSingularities.LevelCylinder
import Canon.Lemmas.CobordismSingularities.Stratum

/-!
# An interval as a link of codimension two

The datum of length two in dimension `n + 2` with one label in each codimension, a framed point
as link of codimension one and a framed interval as link of codimension two: a link with a
singular stratum, its two ends, at which it is the cone on the link of codimension one.

The interval is the part `r ≥ 0` of the closed curve `coneRise r ^ 2 + x ^ 2 = 1` of the plane of
the radial coordinate `r` and the coordinate `x`, which for `|r| ≤ 1` is the pair of lines
`x = ±1`.  With `(x, s)`, `s = coneRise r`, the point of the unit circle and `λ` the coordinate
of the tangent line that is `± vr` at the ends, the frame of a vector is the rotation by `(x, s)`
of `(λ, v₁)`, followed by `v₂, …`.  So at the end `x` the first frame vector is radial and the
frame of the end is `(x v₁, v₂, …)`: the ends have opposite orientations.

## Main definitions

* `CobordismSingularities.intervalDatum n`: the datum.

## Main results

* `CobordismSingularities.intervalDatum_link_ends`: both ends are in the singular stratum.
* `CobordismSingularities.intervalDatum_link_interval`: the regular stratum reaches them.
-/

open scoped ContDiff
open CategoryTheory Bundle HigherBord HigherCat

namespace CobordismSingularities

/-! ### The curve and its ends -/

/-- The equations of the double of the interval in `ℝ^3`: the coordinates are the radial one and
the first two body coordinates, and the first body coordinate is not used. -/
noncomputable def intervalEquation (v : Fin 3 → ℝ) : Fin 2 → ℝ :=
  ![v 1, coneRise (v 0) ^ 2 + v 2 ^ 2 - 1]

/-- The equations of the ends of the interval. -/
def endsEquation (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![v 0, v 1, v 2 ^ 2 - 1]

/-- The equations of the double are smooth. -/
theorem contDiff_intervalEquation : ContDiff ℝ ∞ intervalEquation := by
  rw [contDiff_pi]
  intro i
  fin_cases i
  · exact contDiff_apply ℝ ℝ 1
  · exact (((contDiff_coneRise.comp (contDiff_apply ℝ ℝ 0)).pow 2).add
      ((contDiff_apply ℝ ℝ 2).pow 2)).sub contDiff_const

/-- The equations of the ends are smooth. -/
theorem contDiff_endsEquation : ContDiff ℝ ∞ endsEquation := by
  rw [contDiff_pi]
  intro i
  fin_cases i
  · exact contDiff_apply ℝ ℝ 0
  · exact contDiff_apply ℝ ℝ 1
  · exact ((contDiff_apply ℝ ℝ 2).pow 2).sub contDiff_const

/-- The derivative of the equations of the double. -/
theorem fderiv_intervalEquation (v u : Fin 3 → ℝ) :
    fderiv ℝ intervalEquation v u =
      ![u 1, 2 * coneRise (v 0) * deriv coneRise (v 0) * u 0 + 2 * v 2 * u 2] := by
  refine fderiv_apply_eq_of_forall_hasDerivAt_line
    (contDiff_intervalEquation.differentiable (by simp) v) fun i => ?_
  have hl : ∀ p, HasDerivAt (fun s : ℝ => v p + s * u p) (u p) 0 := fun p => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (u p)).const_add (v p)
  have hr : HasDerivAt (fun s : ℝ => coneRise (v 0 + s * u 0)) (deriv coneRise (v 0) * u 0) 0 := by
    have h : HasDerivAt coneRise (deriv coneRise (v 0)) (v 0 + 0 * u 0) := by
      rw [zero_mul, add_zero]
      exact ((contDiff_coneRise.differentiable (by simp)) (v 0)).hasDerivAt
    exact h.comp (0 : ℝ) (hl 0)
  fin_cases i
  · simpa [intervalEquation] using hl 1
  · have h : HasDerivAt (fun s : ℝ => coneRise (v 0 + s * u 0) ^ 2 + (v 2 + s * u 2) ^ 2 - 1)
        (2 * coneRise (v 0) * deriv coneRise (v 0) * u 0 + 2 * v 2 * u 2) 0 :=
      (((hr.pow 2).add ((hl 2).pow 2)).sub_const 1).congr_deriv (by simp; ring)
    simpa [intervalEquation] using h

/-- The derivative of the equations of the ends. -/
theorem fderiv_endsEquation (v u : Fin 3 → ℝ) :
    fderiv ℝ endsEquation v u = ![u 0, u 1, 2 * v 2 * u 2] := by
  refine fderiv_apply_eq_of_forall_hasDerivAt_line
    (contDiff_endsEquation.differentiable (by simp) v) fun i => ?_
  have hl : ∀ p, HasDerivAt (fun s : ℝ => v p + s * u p) (u p) 0 := fun p => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (u p)).const_add (v p)
  fin_cases i
  · simpa [endsEquation] using hl 0
  · simpa [endsEquation] using hl 1
  · have h : HasDerivAt (fun s : ℝ => (v 2 + s * u 2) ^ 2 - 1) (2 * v 2 * u 2) 0 :=
      (((hl 2).pow 2).sub_const 1).congr_deriv (by simp)
    simpa [endsEquation] using h

/-- A point is on the double when the unused coordinate is `0` and `(coneRise r, x)` is on the
unit circle. -/
theorem intervalEquation_eq_zero_iff (v : Fin 3 → ℝ) :
    intervalEquation v = 0 ↔ v 1 = 0 ∧ coneRise (v 0) ^ 2 + v 2 ^ 2 = 1 := by
  simp [intervalEquation, sub_eq_zero]

/-- A point is an end when the radial and the unused coordinate are `0` and `x = ±1`. -/
theorem endsEquation_eq_zero_iff (v : Fin 3 → ℝ) :
    endsEquation v = 0 ↔ v 0 = 0 ∧ v 1 = 0 ∧ v 2 ^ 2 = 1 := by
  simp [endsEquation, sub_eq_zero]

/-- At a point of the double the rise and the body coordinate are not both stationary. -/
theorem interval_regular {v : Fin 3 → ℝ} (h : intervalEquation v = 0) :
    0 < v 2 ^ 2 + (coneRise (v 0) * deriv coneRise (v 0)) ^ 2 := by
  obtain ⟨-, h1⟩ := (intervalEquation_eq_zero_iff v).1 h
  by_cases h2 : v 2 = 0
  · have hne : coneRise (v 0) ≠ 0 := fun h0 => by
      rw [h0, h2] at h1
      norm_num at h1
    have h3 := deriv_coneRise_pos_of_ne_zero hne
    have h4 : coneRise (v 0) * deriv coneRise (v 0) ≠ 0 := mul_ne_zero hne h3.ne'
    positivity
  · positivity

/-- The derivative of the equations of the double is surjective on it. -/
theorem surjective_fderiv_intervalEquation (v : Fin 3 → ℝ) (h : intervalEquation v = 0) :
    Function.Surjective (fderiv ℝ intervalEquation v) := by
  intro y
  have hD := interval_regular h
  set p := coneRise (v 0) * deriv coneRise (v 0)
  refine ⟨![y 1 * p / (2 * (v 2 ^ 2 + p ^ 2)), y 0, y 1 * v 2 / (2 * (v 2 ^ 2 + p ^ 2))], ?_⟩
  rw [fderiv_intervalEquation]
  funext i
  fin_cases i
  · simp
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    show 2 * coneRise (v 0) * deriv coneRise (v 0) * (y 1 * p / (2 * (v 2 ^ 2 + p ^ 2))) +
      2 * v 2 * (y 1 * v 2 / (2 * (v 2 ^ 2 + p ^ 2))) = y 1
    rw [show 2 * coneRise (v 0) * deriv coneRise (v 0) = 2 * p by simp [p]; ring]
    field_simp
    ring

/-- The derivative of the equations of the ends is surjective on them. -/
theorem surjective_fderiv_endsEquation (v : Fin 3 → ℝ) (h : endsEquation v = 0) :
    Function.Surjective (fderiv ℝ endsEquation v) := by
  intro y
  obtain ⟨-, -, h2⟩ := (endsEquation_eq_zero_iff v).1 h
  refine ⟨![y 0, y 1, y 2 * v 2 / 2], ?_⟩
  rw [fderiv_endsEquation]
  funext i
  fin_cases i
  · simp
  · simp
  · simp
    linear_combination y 2 * h2

/-- The double is bounded. -/
theorem isBounded_intervalEquation : Bornology.IsBounded (intervalEquation ⁻¹' {0}) := by
  refine (Metric.isBounded_closedBall (x := (0 : Fin 3 → ℝ)) (r := 2)).subset fun v hv => ?_
  obtain ⟨h1, h2⟩ := (intervalEquation_eq_zero_iff v).1 hv
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_two]
  have h0 : |v 0| ≤ 2 := by
    have hs : coneRise (v 0) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (v 2)]
    by_contra hlt
    rcases lt_abs.1 (not_le.1 hlt) with h | h
    · rw [coneRise_of_le (by linarith)] at hs
      nlinarith
    · rw [← neg_sq, ← coneRise_neg, coneRise_of_le (by linarith)] at hs
      nlinarith
  intro i
  fin_cases i
  · exact h0
  · simp [h1]
  · show |v 2| ≤ 2
    have : |v 2| ≤ 1 := (sq_le_one_iff_abs_le_one _).1 (by nlinarith [sq_nonneg (coneRise (v 0))])
    linarith

/-- The ends are bounded. -/
theorem isBounded_endsEquation : Bornology.IsBounded (endsEquation ⁻¹' {0}) := by
  refine isBounded_intervalEquation.subset fun v hv => ?_
  obtain ⟨h0, h1, h2⟩ := (endsEquation_eq_zero_iff v).1 hv
  exact (intervalEquation_eq_zero_iff v).2 ⟨h1, by rw [h0, coneRise_eq_zero (by simp), h2]; simp⟩

/-! ### The frames -/

/-- The frame of the double: the rotation by `(x, coneRise r)` of the coordinate of the tangent
line and the time `1`, followed by the later times. -/
noncomputable def intervalFrame (n : ℕ) (v : Fin 3 → ℝ) :
    (Fin 3 → ℝ) × (Fin (n + 2) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 2)) where
  toFun u := WithLp.toLp 2 fun d : Fin (n + 2) =>
    if (d : ℕ) = 0 then
      v 2 * (v 2 * u.1 0 - coneRise (v 0) * deriv coneRise (v 0) * u.1 2) -
        coneRise (v 0) * u.2 1
    else if (d : ℕ) = 1 then
      coneRise (v 0) * (v 2 * u.1 0 - coneRise (v 0) * deriv coneRise (v 0) * u.1 2) +
        v 2 * u.2 1
    else u.2 d
  map_add' u w := by
    ext d
    simp only [PiLp.add_apply, Prod.fst_add, Prod.snd_add, Pi.add_apply]
    split_ifs <;> ring
  map_smul' a u := by
    ext d
    simp only [PiLp.smul_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply]
    split_ifs <;> ring

/-- The frame of the end `x`: the time `1` times `x`, followed by the later times. -/
noncomputable def endFrame (n : ℕ) (v : Fin 3 → ℝ) :
    (Fin 3 → ℝ) × (Fin (n + 2) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) where
  toFun u := WithLp.toLp 2 fun q : Fin (n + 1) => (if (q : ℕ) = 0 then v 2 else 1) * u.2 q.succ
  map_add' u w := by
    ext q
    simp [mul_add]
  map_smul' a u := by
    ext q
    simp only [PiLp.smul_apply, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- The frame of the double is continuous. -/
theorem continuous_intervalFrame (n : ℕ) :
    Continuous fun q : (Fin 3 → ℝ) × ((Fin 3 → ℝ) × (Fin (n + 2) → ℝ)) =>
      intervalFrame n q.1 q.2 := by
  have hd : Continuous (deriv coneRise) := contDiff_coneRise.continuous_deriv (by simp)
  have hc : Continuous coneRise := contDiff_coneRise.continuous
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun d => ?_)
  split_ifs <;> fun_prop

/-- The frame of the ends is continuous. -/
theorem continuous_endFrame (n : ℕ) :
    Continuous fun q : (Fin 3 → ℝ) × ((Fin 3 → ℝ) × (Fin (n + 2) → ℝ)) =>
      endFrame n q.1 q.2 := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun d => ?_)
  split_ifs <;> fun_prop

/-- The frame of the double is injective on its tangent spaces. -/
theorem intervalFrame_injective {n : ℕ} {v : Fin 3 → ℝ} (hv : intervalEquation v = 0)
    {u : (Fin 3 → ℝ) × (Fin (n + 2) → ℝ)} (hu : fderiv ℝ intervalEquation v u.1 = 0)
    (hu0 : u.2 0 = 0) (h : intervalFrame n v u = 0) : u = 0 := by
  rw [fderiv_intervalEquation] at hu
  have hu1 : u.1 1 = 0 := congrFun hu 0
  have hut : 2 * coneRise (v 0) * deriv coneRise (v 0) * u.1 0 + 2 * v 2 * u.1 2 = 0 :=
    congrFun hu 1
  obtain ⟨-, hc⟩ := (intervalEquation_eq_zero_iff v).1 hv
  have hD := interval_regular hv
  have hval : ∀ d, (intervalFrame n v u : EuclideanSpace ℝ (Fin (n + 2))) d = 0 := fun d => by
    rw [h]
    rfl
  set p := coneRise (v 0) * deriv coneRise (v 0) with hp
  have hA : v 2 * (v 2 * u.1 0 - p * u.1 2) - coneRise (v 0) * u.2 1 = 0 := by
    simpa [intervalFrame] using hval 0
  have hB : coneRise (v 0) * (v 2 * u.1 0 - p * u.1 2) + v 2 * u.2 1 = 0 := by
    simpa [intervalFrame] using hval 1
  have hl : v 2 * u.1 0 - p * u.1 2 = 0 := by
    linear_combination v 2 * hA + coneRise (v 0) * hB - (v 2 * u.1 0 - p * u.1 2) * hc
  have ht : u.2 1 = 0 := by
    linear_combination v 2 * hB - coneRise (v 0) * hA - u.2 1 * hc
  have ha : (v 2 ^ 2 + p ^ 2) * u.1 0 = 0 := by
    linear_combination v 2 * hl + (p / 2) * hut
  have hb : (v 2 ^ 2 + p ^ 2) * u.1 2 = 0 := by
    linear_combination (v 2 / 2) * hut - p * hl
  refine Prod.ext (funext fun i => ?_) (funext fun d => ?_)
  · fin_cases i
    · exact (mul_eq_zero.1 ha).resolve_left hD.ne'
    · exact hu1
    · exact (mul_eq_zero.1 hb).resolve_left hD.ne'
  · show u.2 d = 0
    by_cases h0 : (d : ℕ) = 0
    · rw [show d = 0 from Fin.ext h0]
      exact hu0
    · by_cases h1 : (d : ℕ) = 1
      · rw [show d = 1 from Fin.ext h1]
        exact ht
      · exact ((if_neg h0).trans (if_neg h1)).symm.trans (hval d)

/-- The frame of the ends is injective on their tangent spaces. -/
theorem endFrame_injective {n : ℕ} {v : Fin 3 → ℝ} (hv : endsEquation v = 0)
    {u : (Fin 3 → ℝ) × (Fin (n + 2) → ℝ)} (hu : fderiv ℝ endsEquation v u.1 = 0)
    (hu0 : u.2 0 = 0) (h : endFrame n v u = 0) : u = 0 := by
  rw [fderiv_endsEquation] at hu
  obtain ⟨-, -, hx⟩ := (endsEquation_eq_zero_iff v).1 hv
  have hx0 : v 2 ≠ 0 := fun h0 => by simp [h0] at hx
  have hu2 : 2 * v 2 * u.1 2 = 0 := congrFun hu 2
  refine Prod.ext (funext fun i => ?_) (funext fun d => ?_)
  · fin_cases i
    · exact congrFun hu 0
    · exact congrFun hu 1
    · exact (mul_eq_zero.1 hu2).resolve_left (mul_ne_zero two_ne_zero hx0)
  · induction d using Fin.cases with
    | zero => exact hu0
    | succ q =>
      have hq : (if (q : ℕ) = 0 then v 2 else 1) * u.2 q.succ = 0 :=
        congrArg (fun w : EuclideanSpace ℝ (Fin (n + 1)) => w q) h
      exact (mul_eq_zero.1 hq).resolve_left (by split_ifs <;> simp [hx0])

/-! ### The datum -/

/-- The framed point, as link of codimension one. -/
noncomputable def pointStrata (n : ℕ) : Set (StratumGraph (n + 2) 0 PUnit 0) :=
  {z | z.1.1.1 = 0 ∧ z.1.1.2 ∈ boxFamily (linkIntervals (n + 2) 0) ∧ z.1.2.1 = 0 ∧
    z.2 = ⟨WithTopology.toTopology ⊥ PUnit.unit,
      (WithLp.toLp 2 z.1.2.2 : EuclideanSpace ℝ (Fin (n + 2)))⟩}

/-- The strata of the links: of codimension one a point, of codimension two the interval and its
ends. -/
noncomputable def intervalStrata (n : ℕ) :
    ∀ (_ j : ℕ), Set (StratumGraph (n + 2) j PUnit 0)
  | 0, 0 => pointStrata n
  | 1, 0 => levelCylinderGraph (linkIntervals (n + 2) 1) intervalEquation 1 PUnit.unit
      (intervalFrame n)
  | 1, 1 => levelCylinderGraph (linkIntervals (n + 2) 1) endsEquation 0 PUnit.unit (endFrame n)
  | _, _ => ∅

/-- The shape with a point and an interval as links. -/
noncomputable def intervalShape (n : ℕ) : SingularityShape (n + 2) 2 :=
  ⟨fun _ => PUnit, fun i _ j => intervalStrata n i j⟩

/-- The intervals of a link of codimension two leave the time `1/2` of the direction `0` free. -/
theorem halfFree_interval (n : ℕ) : HalfFree (linkIntervals (n + 2) 1) := by
  intro q s
  simp only [linkIntervals, Fin.val_zero, zero_lt_one, if_true]
  show 1 / 2 < (if (q : ℕ) = 0 then (0 : ℝ) else 3 / 4) ∨
    (if (q : ℕ) = 0 then (1 / 4 : ℝ) else 1) < 1 / 2
  split_ifs
  · right
    norm_num
  · left
    norm_num

/-- The point, framed by the coordinates, is a stratum without corners. -/
theorem isStratum_pointStrata (n : ℕ) :
    IsStratum 0 (linkIntervals (n + 2) 0) fun _ : Fin 1 => pointStrata n := by
  let q : StableStrTuple (EuclideanSpace ℝ (Fin (n + 2)))
      (Trivial PUnit (EuclideanSpace ℝ (Fin (n + 2)))) (n + 2) (n + 2) 1
      (fun d => (morphismIndex (n + 2) 0 d).len) 0 :=
    ⟨(linkIntervals (n + 2) 0, fun _ => (StrSimplex.box (linkIntervals (n + 2) 0) PUnit.unit
      (WithLp.linearEquiv 2 ℝ (Fin (n + 2) → ℝ)).symm).graphInf),
      ⟨0, fun _ => ⟨_, rfl, rfl⟩⟩, Subsingleton.pairwise⟩
  have h := isStratum_label (n := n + 2) (j := 0) (L := PUnit) PUnit.unit q
  have e : ∀ β, (fun z => ((z.1, ⟨WithTopology.toTopology ⊥ PUnit.unit, z.2.snd⟩) :
      StratumGraph (n + 2) 0 PUnit 0)) '' q.1.2 β = pointStrata n := fun β => by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨h1, h2, h3, h4⟩ := (StrSimplex.mem_graphInf_box _ _ _ w).1 hw
      exact ⟨h1, h2, h3, congrArg (fun s : TotalSpace (EuclideanSpace ℝ (Fin (n + 2)))
        (Trivial PUnit (EuclideanSpace ℝ (Fin (n + 2)))) =>
          (⟨WithTopology.toTopology ⊥ PUnit.unit, s.snd⟩ :
            TotalSpace (EuclideanSpace ℝ (Fin (n + 2)))
            (Trivial (WithDiscreteTopology PUnit) (EuclideanSpace ℝ (Fin (n + 2)))))) h4⟩
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨(z.1, ⟨PUnit.unit, WithLp.toLp 2 z.1.2.2⟩),
        (StrSimplex.mem_graphInf_box _ _ _ _).2 ⟨h1, h2, h3, rfl⟩, Prod.ext rfl h4.symm⟩
  exact Eq.mp (congrArg (fun G => IsStratum 0 (linkIntervals (n + 2) 0) G) (funext e)) h

/-- The double is a stratum with one wall. -/
theorem isStratum_interval (n : ℕ) :
    IsStratum 1 (linkIntervals (n + 2) 1) fun _ : Fin 1 => intervalStrata n 1 0 :=
  isStratum_levelCylinderGraph contDiff_intervalEquation surjective_fderiv_intervalEquation
    isBounded_intervalEquation (halfFree_interval n) (by omega)
    (fun v hv p hp => by
      obtain rfl : p = 0 := Fin.ext (Nat.lt_one_iff.1 hp)
      obtain ⟨h1, h2⟩ := (intervalEquation_eq_zero_iff v).1 hv
      refine (intervalEquation_eq_zero_iff _).2 ⟨?_, ?_⟩
      · rw [Function.update_of_ne (by decide)]
        exact h1
      · rw [Function.update_self, Function.update_of_ne (by decide), coneRise_neg, neg_sq]
        exact h2)
    (continuous_intervalFrame n) fun _ hv _ h1 h2 h3 => intervalFrame_injective hv h1 h2 h3

/-- The ends are a stratum without corners. -/
theorem isStratum_ends (n : ℕ) :
    IsStratum 0 (linkIntervals (n + 2) 1) fun _ : Fin 1 => intervalStrata n 1 1 :=
  isStratum_levelCylinderGraph contDiff_endsEquation surjective_fderiv_endsEquation
    isBounded_endsEquation (halfFree_interval n) (by omega)
    (fun _ _ p hp => absurd hp (Nat.not_lt_zero _))
    (continuous_endFrame n) fun _ hv _ h1 h2 h3 => endFrame_injective hv h1 h2 h3

/-- A change of the radial coordinate, after padding with zeros. -/
theorem single_add_extendZero (a : ℝ) (v : Fin 3 → ℝ) :
    (Pi.single 0 a + linkEmb 1 0 0 + extendZero 3 v : ℕ → ℝ) =
      extendZero 3 (Function.update v 0 (a + v 0)) := by
  funext p
  have h0 : linkEmb 1 0 0 p = 0 := congrFun (Function.extend_zero _) p
  simp only [Pi.add_apply, h0, add_zero]
  rcases p with _ | p
  · simp [extendZero]
  · rw [Pi.single_eq_of_ne (Nat.succ_ne_zero p), zero_add]
    unfold extendZero
    split_ifs with h
    · exact (Function.update_of_ne (Fin.ne_of_val_ne (Nat.succ_ne_zero p)) _ _).symm
    · rfl

/-- Near its ends the interval is exactly the cone on the point over them: where the radial
coordinate is below `1`. -/
theorem mem_interval_iff_coneGraph (n : ℕ)
    (z : ((intervalShape n).truncate 1 one_le_two).Graph 0 0)
    (hz : z.1.1.1 0 < 1) :
    z ∈ intervalStrata n 1 0 ↔
      z ∈ ((intervalShape n).truncate 1 one_le_two).coneGraph 0 0 (intervalStrata n 1 1) := by
  constructor
  · rintro ⟨x, hx, hpos, u, hu, hu0, rfl⟩
    have hz' : x.1 0 < 1 := hz
    have hr : |x.1 0| < 1 := abs_lt.2 ⟨by linarith [hpos 0 Nat.zero_lt_one], hz'⟩
    obtain ⟨h1, h2⟩ := (intervalEquation_eq_zero_iff x.1).1 hx.2.1
    rw [coneRise_eq_zero hr.le] at h2
    have hx2 : x.1 2 ^ 2 = 1 := by linarith [h2]
    rw [fderiv_intervalEquation, coneRise_eq_zero hr.le] at hu
    have hu1 : u.1 1 = 0 := congrFun hu 0
    have hv2 : x.1 2 ≠ 0 := fun h => by simp [h] at hx2
    have hu2 : u.1 2 = 0 := by simpa [hv2] using congrFun hu 1
    refine ⟨(((extendZero 3 (Function.update x.1 0 0), x.2),
        (extendZero 3 (Function.update u.1 0 0), u.2)),
        ⟨WithTopology.toTopology ⊥ PUnit.unit, endFrame n (Function.update x.1 0 0) u⟩),
      ⟨(Function.update x.1 0 0, x.2), ⟨hx.1, ?_, hx.2.2⟩, fun p hp => absurd hp p.1.not_lt_zero,
        (Function.update u.1 0 0, u.2), ?_, hu0, ?_⟩, ?_⟩
    · exact (endsEquation_eq_zero_iff _).2 ⟨by simp, by simp [h1], by simp [hx2]⟩
    · rw [fderiv_endsEquation]
      funext i
      fin_cases i <;> simp [hu1, hu2]
    · rfl
    let te : Fin (n + 2) → ℝ := fun d => if (d : ℕ) = 0 then 7 / 8 else 1 / 2
    refine ⟨(((0, (te, ExtSimplex.vertex 0)),
        (0, linkDirection (n + 2) 0 (u.1 0) (endFrame n (Function.update x.1 0 0) u))),
        ⟨WithTopology.toTopology ⊥ PUnit.unit,
          WithLp.toLp 2 (linkDirection (n + 2) 0 (u.1 0)
            (endFrame n (Function.update x.1 0 0) u))⟩), ⟨rfl, ?_, rfl, rfl⟩,
      x.1 0, u.1 0, hpos 0 Nat.zero_lt_one, ?_, ?_, rfl, ?_⟩
    · intro d
      simp only [linkIntervals, Nat.not_lt_zero, if_false]
      by_cases hd : (d : ℕ) = 0
      · simp only [hd, if_true, te]
        exact ⟨show (3 / 4 : ℝ) < 7 / 8 by norm_num, show (7 / 8 : ℝ) < 1 by norm_num⟩
      · simp only [hd, if_false, te]
        exact ⟨show (0 : ℝ) < 1 / 2 by norm_num, show (1 / 2 : ℝ) < 1 by norm_num⟩
    · refine Prod.ext ?_ rfl
      refine Eq.trans ?_ (single_add_extendZero (x.1 0) (Function.update x.1 0 0)).symm
      simp [Total.toInf]
    · refine Prod.ext ?_ rfl
      refine Eq.trans ?_ (single_add_extendZero (u.1 0) (Function.update u.1 0 0)).symm
      simp
    · refine TotalSpace.ext rfl (heq_of_eq ?_)
      ext d
      show (intervalFrame n x.1 u : EuclideanSpace ℝ (Fin (n + 2))) d =
        linkDirection (n + 2) 0 (u.1 0) (endFrame n (Function.update x.1 0 0) u) d
      rcases d with ⟨_ | _ | d, hd⟩
      · simp [intervalFrame, linkDirection, coneRise_eq_zero hr.le]
        linear_combination u.1 0 * hx2
      · simp [intervalFrame, linkDirection, endFrame, coneRise_eq_zero hr.le]
      · simp [intervalFrame, linkDirection, endFrame]
  · rintro ⟨zS, ⟨x, hx, -, u, hu, hu0, rfl⟩, zE, ⟨hE1, -, hE3, hE4⟩, a, b, ha, h1, h2, h3, h4⟩
    obtain ⟨hx0, hx1, hx2⟩ := (endsEquation_eq_zero_iff x.1).1 hx.2.1
    rw [fderiv_endsEquation] at hu
    have hu0' : u.1 0 = 0 := congrFun hu 0
    have hu1 : u.1 1 = 0 := congrFun hu 1
    have hv2 : x.1 2 ≠ 0 := fun h => by simp [h] at hx2
    have hu2 : u.1 2 = 0 := by simpa [hv2] using congrFun hu 2
    have hp1 : z.1.1.1 = extendZero 3 (Function.update x.1 0 a) := by
      rw [congrArg Prod.fst h1, hE1]
      refine (single_add_extendZero a x.1).trans ?_
      rw [hx0, add_zero]
    have hp2 : z.1.2.1 = extendZero 3 (Function.update u.1 0 b) := by
      rw [congrArg Prod.fst h2, hE3]
      refine (single_add_extendZero b u.1).trans ?_
      rw [hu0', add_zero]
    have ha1 : a < 1 := by
      rw [hp1] at hz
      simpa [extendZero] using hz
    have hs : coneRise a = 0 := coneRise_eq_zero (abs_le.2 ⟨by linarith, ha1.le⟩)
    refine ⟨(Function.update x.1 0 a, x.2), ⟨hx.1, ?_, hx.2.2⟩, ?_,
      (Function.update u.1 0 b, u.2), ?_, hu0, ?_⟩
    · exact (intervalEquation_eq_zero_iff _).2 ⟨by simp [hx1], by simp [hs, hx2]⟩
    · intro p hp
      obtain rfl : p = 0 := Fin.ext (Nat.lt_one_iff.1 hp)
      simpa using ha
    · rw [fderiv_intervalEquation]
      funext i
      fin_cases i <;> simp [hs, hu1, hu2]
    refine Prod.ext (Prod.ext (Prod.ext hp1 (congrArg (fun y : TotalInf (n + 2) 0 => y.2) h1 :))
      (Prod.ext hp2 (congrArg (fun y : (ℕ → ℝ) × (Fin (n + 2) → ℝ) => y.2) h2 :))) ?_
    rw [h4, hE4, h3]
    refine TotalSpace.ext rfl (heq_of_eq ?_)
    ext d
    show linkDirection (n + 2) 0 b (endFrame n x.1 u) d =
      (intervalFrame n (Function.update x.1 0 a) (Function.update u.1 0 b, u.2) :
        EuclideanSpace ℝ (Fin (n + 2))) d
    rcases d with ⟨_ | _ | d, hd⟩
    · simp [intervalFrame, linkDirection, hs]
      linear_combination -b * hx2
    · simp [intervalFrame, linkDirection, endFrame, hs]
    · simp [intervalFrame, linkDirection, endFrame]

/-- The point and the interval are links. -/
theorem isLink_intervalShape (n : ℕ) (i : Fin 2) (x : (intervalShape n).Label i.succ) :
    (intervalShape n).IsLink i x := by
  induction i using Fin.cases with
  | zero =>
    refine ⟨⟨fun j => by
        obtain rfl : j = 0 := Fin.eq_zero (j : Fin 1)
        exact isStratum_pointStrata n, SingularityShape.hasCones_zero _ _ _⟩,
      fun j z hz => ?_⟩
    obtain rfl : j = 0 := Fin.eq_zero (j : Fin 1)
    obtain ⟨h1, -, h3, h4⟩ := hz
    exact ⟨fun d hd => absurd hd (Nat.not_lt_zero _), fun t _ ht => ⟨h1, ht, h3, h4⟩⟩
  | succ i =>
    obtain rfl : i = 0 := Fin.eq_zero i
    refine ⟨⟨fun j => ?_, fun j β z hz p hp => ?_, fun i j β => ?_⟩, fun j z hz => ?_⟩
    · match j with
      | ⟨0, _⟩ => exact isStratum_interval n
      | ⟨1, _⟩ => exact isStratum_ends n
    · match j with
      | ⟨0, _⟩ =>
        refine absurd ?_ hp
        exact (lt_or_ge p 1).imp id fun h => ⟨h, one_dvd _⟩
      | ⟨1, _⟩ =>
        obtain ⟨y, hy, -, u, hu, -, rfl⟩ := hz
        obtain ⟨hy0, hy1, hy2⟩ := (endsEquation_eq_zero_iff y.1).1 hy.2.1
        rw [fderiv_endsEquation] at hu
        show extendZero 3 y.1 p = 0 ∧ extendZero 3 u.1 p = 0
        match p with
        | 0 =>
          exact ⟨by simp [extendZero, hy0], by
            simpa [extendZero] using congrFun hu 0⟩
        | 1 =>
          exact ⟨by simp [extendZero, hy1], by
            simpa [extendZero] using congrFun hu 1⟩
        | 2 => exact absurd (Or.inr ⟨Nat.le_succ 1, dvd_refl 2⟩) hp
        | p + 3 => simp [extendZero]
    · obtain rfl : i = (0 : Fin 1) := Fin.eq_zero (i : Fin 1)
      obtain rfl : j = 0 := Fin.eq_zero (j : Fin 1)
      exact ⟨fun _ => 1, continuousOn_const, fun _ _ => one_pos,
        mem_interval_iff_coneGraph n⟩
    · match j with
      | ⟨0, _⟩ =>
        obtain ⟨h0, h1, h2⟩ := levelCylinderGraph_translate hz
        exact ⟨fun d hd => by
          obtain rfl : d = 0 := Fin.ext (Nat.lt_one_iff.1 hd)
          exact ⟨h0, h1⟩, fun t ht hb => h2 t ((ht 0 Nat.zero_lt_one).trans h0) hb⟩
      | ⟨1, _⟩ =>
        obtain ⟨h0, h1, h2⟩ := levelCylinderGraph_translate hz
        exact ⟨fun d hd => by
          obtain rfl : d = 0 := Fin.ext (Nat.lt_one_iff.1 hd)
          exact ⟨h0, h1⟩, fun t ht hb => h2 t ((ht 0 Nat.zero_lt_one).trans h0) hb⟩

/-- The datum of length two in dimension `n + 2` with a point as link of codimension one and an
interval as link of codimension two. -/
noncomputable def intervalDatum (n : ℕ) : SingularityDatum (n + 2) 2 where
  length_le := Nat.le_add_left 2 n
  Label := (intervalShape n).Label
  link := (intervalShape n).link
  isLink := isLink_intervalShape n

/-- Times at the height `1/2` of the direction `0` in the box of a link of codimension two. -/
theorem exists_time_interval (n : ℕ) : ∃ t : Fin (n + 2) → ℝ, t 0 = 1 / 2 ∧
    ((t, ExtSimplex.vertex 0) : (Fin (n + 2) → ℝ) × ExtSimplex 0) ∈
      boxFamily (linkIntervals (n + 2) 1) := by
  refine ⟨fun d => if (d : ℕ) = 1 then 7 / 8 else 1 / 2, by simp, fun d => ?_⟩
  simp only [linkIntervals, Nat.lt_one_iff]
  by_cases h0 : (d : ℕ) = 0
  · simp only [h0, if_true, zero_ne_one, if_false]
    refine ⟨show (0 : ℝ) < 1 / 2 by norm_num, ?_⟩
    show (1 / 2 : ℝ) < if ((Fin.last _ : Fin ((morphismIndex (n + 2) 1 d).len + 1)) : ℕ) = 0
      then 1 / 4 else 1
    have hlen : (morphismIndex (n + 2) 1 d).len = 1 := by simp [morphismIndex, h0]
    rw [Fin.val_last, hlen]
    norm_num
  · simp only [h0, if_false]
    by_cases h1 : (d : ℕ) = 1
    · simp only [h1, if_true]
      exact ⟨show (3 / 4 : ℝ) < 7 / 8 by norm_num, show (7 / 8 : ℝ) < 1 by norm_num⟩
    · simp only [h1, if_false]
      exact ⟨show (0 : ℝ) < 1 / 2 by norm_num, show (1 / 2 : ℝ) < 1 by norm_num⟩

/-- The singular stratum of the interval consists of points with radial coordinate `0` and body
coordinate `±1`, and both occur. -/
theorem intervalDatum_link_ends (n : ℕ) (x : (intervalDatum n).Label (Fin.succ 1)) :
    (∀ z ∈ (intervalDatum n).link 1 x 1, z.1.1.1 0 = 0 ∧ (z.1.1.1 2 = 1 ∨ z.1.1.1 2 = -1)) ∧
      ∀ a : ℝ, a = 1 ∨ a = -1 → ∃ z ∈ (intervalDatum n).link 1 x 1, z.1.1.1 2 = a := by
  refine ⟨?_, fun a ha => ?_⟩
  · rintro z ⟨y, hy, -, u, -, -, rfl⟩
    obtain ⟨h0, -, h2⟩ := (endsEquation_eq_zero_iff y.1).1 hy.2.1
    exact ⟨by simp [Total.toInf, extendZero, h0],
      by simpa [Total.toInf, extendZero] using sq_eq_one_iff.1 h2⟩
  · obtain ⟨t, ht, hbox⟩ := exists_time_interval n
    refine ⟨_, ⟨(![0, 0, a], (t, ExtSimplex.vertex 0)), ⟨hbox, ?_, ht⟩,
      fun p hp => absurd hp p.1.not_lt_zero, 0, map_zero _, rfl, rfl⟩, by
      simp [Total.toInf, extendZero]⟩
    refine (endsEquation_eq_zero_iff _).2 ⟨rfl, rfl, ?_⟩
    rcases ha with rfl | rfl <;> simp

/-- The regular stratum of the interval has points over both ends and one in the middle, at the
body coordinate `0` and a positive radial coordinate. -/
theorem intervalDatum_link_interval (n : ℕ) (x : (intervalDatum n).Label (Fin.succ 1)) :
    (∀ a : ℝ, a = 1 ∨ a = -1 →
        ∃ z ∈ (intervalDatum n).link 1 x 0, z.1.1.1 0 = 0 ∧ z.1.1.1 2 = a) ∧
      ∃ z ∈ (intervalDatum n).link 1 x 0, 0 < z.1.1.1 0 ∧ z.1.1.1 2 = 0 := by
  obtain ⟨t, ht, hbox⟩ := exists_time_interval n
  have key : ∀ r a : ℝ, 0 ≤ r → coneRise r ^ 2 + a ^ 2 = 1 →
      ∃ z ∈ (intervalDatum n).link 1 x 0, z.1.1.1 0 = r ∧ z.1.1.1 2 = a := fun r a hr h =>
    ⟨_, ⟨(![r, 0, a], (t, ExtSimplex.vertex 0)),
      ⟨hbox, (intervalEquation_eq_zero_iff _).2 ⟨rfl, h⟩, ht⟩,
      fun p hp => by
        obtain rfl : p = 0 := Fin.ext (Nat.lt_one_iff.1 hp)
        exact hr,
      0, map_zero _, rfl, rfl⟩, by simp [Total.toInf, extendZero],
      by simp [Total.toInf, extendZero]⟩
  refine ⟨fun a ha => key 0 a le_rfl ?_, ?_⟩
  · rcases ha with rfl | rfl <;> simp [coneRise_eq_zero]
  · obtain ⟨z, hz, h1, h2⟩ := key 2 0 zero_le_two (by rw [coneRise_of_le (by norm_num)]; norm_num)
    exact ⟨z, hz, by rw [h1]; norm_num, h2⟩

end CobordismSingularities
