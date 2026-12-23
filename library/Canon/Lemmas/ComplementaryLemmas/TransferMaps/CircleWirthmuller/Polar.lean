import Canon.Lemmas.ComplementaryLemmas.TransferMaps.CircleWirthmuller.SectorCollapse
import Canon.Lemmas.ComplementaryLemmas.TransferMaps.RootsOfUnity
import Mathlib.Topology.Algebra.Group.OpenMapping

/-!
# Maps on the sphere in polar coordinates

The points of the one-point compactification of the plane other than zero and infinity have the form
`z ^ s * exp x` with a point `z` of the circle, unique up to a root of unity, and a real number `x`.

## Main definitions

* `ComplementaryLemmas.TransferMaps.polarLift`: the map on the sphere given by a map of `z` and `x`.
-/

open Complex Filter Set Topology

noncomputable section

namespace ComplementaryLemmas.TransferMaps

/-- The phase `v / |v|`, with value `1` at the origin and at infinity. -/
def phase (v : OnePoint ℂ) : Circle := v.elim 1 fun v => Circle.exp v.arg

theorem continuousAt_phase {v : ℂ} (h : v ≠ 0) : ContinuousAt phase (.some v) := by
  refine OnePoint.isOpenEmbedding_coe.continuousAt_iff.1
    (IsInducing.subtypeVal.continuousAt_iff.2 ?_)
  have h' : ContinuousAt (fun w : ℂ => w / (‖w‖ : ℂ)) v :=
    continuousAt_id.div (continuous_ofReal.comp continuous_norm).continuousAt (by simpa)
  refine h'.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds h] with w hw
  show ((Circle.exp w.arg : Circle) : ℂ) = w / (‖w‖ : ℂ)
  rw [Circle.coe_exp, eq_div_iff (by simpa), mul_comm, norm_mul_exp_arg_mul_I]

theorem phase_mul_exp (z : Circle) (x : ℝ) : phase (.some (z * exp x)) = z := by
  show Circle.exp (arg (z * exp x)) = z
  rw [← ofReal_exp, arg_mul_real (Real.exp_pos x), Circle.exp_arg]

open Classical in
/-- The logarithm of the absolute value, with value infinity at the origin and at infinity. -/
def logNorm (v : OnePoint ℂ) : OnePoint ℝ :=
  v.elim .infty fun v => if v = 0 then .infty else .some (Real.log ‖v‖)

theorem logNorm_mul_exp (z : Circle) (x : ℝ) : logNorm (.some (z * exp x)) = .some x := by
  have h : (z : ℂ) * exp x ≠ 0 := mul_ne_zero z.coe_ne_zero (exp_ne_zero _)
  refine (if_neg h).trans (congrArg OnePoint.some ?_)
  rw [norm_mul, Circle.norm_coe, one_mul, ← ofReal_exp, norm_real, Real.norm_of_nonneg
    (Real.exp_pos x).le, Real.log_exp]

theorem logNorm_zero : logNorm (.some 0) = .infty := if_pos rfl

theorem exists_polar {v : ℂ} (h : v ≠ 0) : ∃ (z : Circle) (x : ℝ), v = z * exp x := by
  refine ⟨Circle.exp v.arg, Real.log ‖v‖, ?_⟩
  rw [← ofReal_exp, Real.exp_log (norm_pos_iff.2 h), Circle.coe_exp, mul_comm,
    norm_mul_exp_arg_mul_I]

theorem continuous_logNorm : Continuous logNorm := by
  refine continuous_iff_continuousAt.2 fun v => ?_
  by_cases h : logNorm v = .infty
  · show Tendsto logNorm _ (𝓝 (logNorm v))
    rw [h, OnePoint.hasBasis_nhds_infty.tendsto_right_iff]
    rintro C ⟨-, hC⟩
    have hK : IsCompact ((fun p : Circle × ℝ => (((p.1 : ℂ) * exp p.2 : ℂ) : OnePoint ℂ)) ''
        univ ×ˢ C) :=
      (isCompact_univ.prod hC).image (OnePoint.continuous_coe.comp (by fun_prop))
    have hn : v ∉ (fun p : Circle × ℝ => (((p.1 : ℂ) * exp p.2 : ℂ) : OnePoint ℂ)) ''
        univ ×ˢ C := by
      rintro ⟨⟨z, x⟩, -, rfl⟩
      exact OnePoint.coe_ne_infty x ((logNorm_mul_exp z x).symm.trans h)
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hn] with w hw
    induction w using OnePoint.rec with
    | infty => exact Or.inr rfl
    | coe w =>
      obtain rfl | h0 := eq_or_ne w 0
      · exact Or.inr logNorm_zero
      · obtain ⟨z, x, rfl⟩ := exists_polar h0
        exact Or.inl ⟨x, fun hx => hw ⟨(z, x), ⟨trivial, hx⟩, rfl⟩, (logNorm_mul_exp z x).symm⟩
  · induction v using OnePoint.rec with
    | infty => exact (h rfl).elim
    | coe v =>
      have h0 : v ≠ 0 := fun h0 => h (h0 ▸ logNorm_zero)
      refine OnePoint.isOpenEmbedding_coe.continuousAt_iff.1 ?_
      refine (OnePoint.continuous_coe.continuousAt.comp
        (continuous_norm.continuousAt.log (norm_ne_zero_iff.2 h0))).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ne.mem_nhds h0] with w hw
      exact if_neg hw

theorem isOpenQuotientMap_pow (s : ℕ+) : IsOpenQuotientMap fun z : Circle => z ^ (s : ℕ) := by
  have h : Function.Surjective fun z : Circle => z ^ (s : ℕ) := fun z => by
    refine ⟨Circle.exp ((s : ℝ)⁻¹ * (z : ℂ).arg), ?_⟩
    show Circle.exp ((s : ℝ)⁻¹ * (z : ℂ).arg) ^ (s : ℕ) = z
    rw [← Circle.exp_nsmul, nsmul_eq_mul, mul_inv_cancel_left₀ (by simp), Circle.exp_arg]
  exact MonoidHom.isOpenQuotientMap_of_isQuotientMap (φ := powMonoidHom (s : ℕ))
    (IsClosedMap.isQuotientMap (continuous_pow _).isClosedMap (continuous_pow _) h)

section Lift

variable {s : ℕ+} {P Z : Type*} [TopologicalSpace P] [TopologicalSpace Z]

theorem factorsThrough_pow {F : C(Circle × P, Z)}
    (hF : ∀ z (h : rootsOfUnity s) p, F (z * h, p) = F (z, p)) :
    Function.FactorsThrough F (Prod.map (· ^ (s : ℕ)) id) := by
  rintro ⟨z, p⟩ ⟨z', p'⟩ h
  obtain ⟨h₁, rfl : p = p'⟩ := Prod.mk.inj h
  have h₂ : z'⁻¹ * z ∈ rootsOfUnity s := by
    show (z'⁻¹ * z) ^ (s : ℕ) = 1
    rw [mul_pow, inv_pow, inv_mul_eq_one]
    exact h₁.symm
  exact (congrArg (fun w => F (w, p)) (mul_inv_cancel_left z' z).symm).trans (hF z' ⟨_, h₂⟩ p)

/-- The map `(z ^ s, p) ↦ F (z, p)`. -/
def powLift (F : C(Circle × P, Z)) (hF : ∀ z (h : rootsOfUnity s) p, F (z * h, p) = F (z, p)) :
    C(Circle × P, Z) :=
  IsQuotientMap.lift (f := ⟨Prod.map (· ^ (s : ℕ)) id, by fun_prop⟩)
    ((isOpenQuotientMap_pow s).prodMap .id).isQuotientMap F (factorsThrough_pow hF)

theorem powLift_pow (F : C(Circle × P, Z))
    (hF : ∀ z (h : rootsOfUnity s) p, F (z * h, p) = F (z, p)) (z : Circle) (p : P) :
    powLift F hF (z ^ (s : ℕ), p) = F (z, p) :=
  DFunLike.congr_fun (IsQuotientMap.lift_comp (f := ⟨Prod.map (· ^ (s : ℕ)) id, by fun_prop⟩)
    ((isOpenQuotientMap_pow s).prodMap .id).isQuotientMap F (factorsThrough_pow hF)) (z, p)

variable (F : C(Circle × P × OnePoint ℝ, Z)) {b : Z}
  (hF : ∀ z (h : rootsOfUnity s) p, F (z * h, p) = F (z, p)) (hb : ∀ z p, F (z, p, .infty) = b)

include hb in
theorem powLift_infty (z : Circle) (p : P) : powLift F hF (z, p, .infty) = b := by
  obtain ⟨z, rfl⟩ := (isOpenQuotientMap_pow s).surjective z
  exact (powLift_pow F hF z _).trans (hb z p)

/-- The map on the sphere given by `(p, z ^ s * exp x) ↦ F (z, p, x)`. -/
def polarLift : C(P × OnePoint ℂ, Z) where
  toFun x := powLift F hF (phase x.2, x.1, logNorm x.2)
  continuous_toFun := by
    refine continuous_of_constant (K := Circle) (κ := fun x : P × OnePoint ℂ => phase x.2)
      (F := fun x => powLift F hF (x.1, x.2.1, logNorm x.2.2)) ?_ fun ⟨p, v⟩ => ?_
    · have := continuous_logNorm
      fun_prop
    · have key (h : logNorm v = .infty) (z : Circle) : powLift F hF (z, p, logNorm v) = b :=
        h.symm ▸ powLift_infty F hF hb z p
      induction v using OnePoint.rec with
      | infty => exact .inr fun z z' => (key rfl z).trans (key rfl z').symm
      | coe v =>
        obtain rfl | h := eq_or_ne v 0
        · exact .inr fun z z' => (key logNorm_zero z).trans (key logNorm_zero z').symm
        · exact .inl (ContinuousAt.comp (f := Prod.snd) (x := (p, OnePoint.some v))
            (continuousAt_phase h) continuousAt_snd)

theorem polarLift_polar (z : Circle) (p : P) (x : ℝ) :
    polarLift F hF hb (p, .some ((z ^ (s : ℕ) : Circle) * Complex.exp x)) = F (z, p, .some x) := by
  refine Eq.trans ?_ (powLift_pow F hF z (p, .some x))
  show powLift F hF (phase _, p, logNorm _) = _
  rw [phase_mul_exp, logNorm_mul_exp]

theorem polarLift_zero (p : P) : polarLift F hF hb (p, .some 0) = b := by
  show powLift F hF (phase _, p, logNorm _) = _
  rw [logNorm_zero, powLift_infty F hF hb]

theorem polarLift_infty (p : P) : polarLift F hF hb (p, .infty) = b :=
  powLift_infty F hF hb _ p

variable (s) in
/-- A point of the sphere is zero, infinity or `z ^ s * exp x`. -/
theorem polar_ind {motive : OnePoint ℂ → Prop} (infty : motive .infty) (zero : motive (.some 0))
    (polar : ∀ (z : Circle) (x : ℝ), motive (.some ((z ^ (s : ℕ) : Circle) * Complex.exp x)))
    (v : OnePoint ℂ) : motive v := by
  induction v using OnePoint.rec with
  | infty => exact infty
  | coe v =>
    obtain rfl | h := eq_or_ne v 0
    · exact zero
    · obtain ⟨z, x, rfl⟩ := exists_polar h
      obtain ⟨z, rfl⟩ := (isOpenQuotientMap_pow s).surjective z
      exact polar z x

end Lift

end ComplementaryLemmas.TransferMaps
