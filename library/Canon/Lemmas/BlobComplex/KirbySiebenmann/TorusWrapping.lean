/-
The torus as a piecewise-linear quotient.
-/
import Canon.Lemmas.BlobComplex.KirbySiebenmann.Wrapping
import Mathlib.Analysis.Normed.Group.AddCircle

/-!
# The quotient by integer translations

A point of the circle is given by its distances from two points.  This gives a piecewise-linear map
of `ℝⁿ` that identifies two points if and only if they differ by an integer vector in the directions
of a set `S` of coordinates.

## Main definitions and results

* `KirbySiebenmann.torusLattice S`: the integer vectors in the directions of `S`.
* `KirbySiebenmann.wrap S`: the quotient map.
* `KirbySiebenmann.isWrapping_wrap`, `KirbySiebenmann.IsWrapping.prodMap_id`.
-/

open Function Set Topology

noncomputable section

namespace KirbySiebenmann

/-! ### The circle -/

theorem norm_eq_norm_iff {s t : UnitAddCircle} : ‖s‖ = ‖t‖ ↔ s = t ∨ s = -t := by
  refine ⟨fun h => ?_, by rintro (rfl | rfl) <;> simp⟩
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective s
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective t
  have h0 (s : ℝ) : ((s - round s : ℝ) : UnitAddCircle) = s := by
    rw [AddCircle.coe_sub, sub_eq_self]
    exact (AddCircle.coe_eq_zero_iff 1).2 ⟨round s, by simp⟩
  refine (abs_eq_abs.1 ((UnitAddCircle.norm_eq.symm.trans h).trans UnitAddCircle.norm_eq)).imp
    (fun h => (h0 s).symm.trans ((congrArg _ h).trans (h0 t))) fun h => ?_
  refine (h0 s).symm.trans ((congrArg _ h).trans ?_)
  rw [AddCircle.coe_neg, h0]

/-- Two distances determine a point of the circle. -/
theorem eq_of_norm_eq {s t : ℝ} (h : ‖(s : UnitAddCircle)‖ = ‖(t : UnitAddCircle)‖)
    (h' : ‖((s + 4⁻¹ : ℝ) : UnitAddCircle)‖ = ‖((t + 4⁻¹ : ℝ) : UnitAddCircle)‖) :
    (s : UnitAddCircle) = t := by
  rcases norm_eq_norm_iff.1 h with h1 | h1
  · exact h1
  rcases norm_eq_norm_iff.1 h' with h2 | h2
  · simpa using h2
  · have h3 : ((2⁻¹ : ℝ) : UnitAddCircle) = 0 := by
      rw [AddCircle.coe_add, AddCircle.coe_add, h1, neg_add, add_right_inj, eq_neg_iff_add_eq_zero,
        ← AddCircle.coe_add] at h2
      rwa [show (2⁻¹ : ℝ) = 4⁻¹ + 4⁻¹ by norm_num]
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff 1).1 h3
    have h4 : (2 * n : ℝ) = 1 := by
      rw [zsmul_eq_mul, mul_one] at hn
      rw [hn]
      norm_num
    have : (2 * n : ℤ) = 1 := by exact_mod_cast h4
    omega

/-- The distance from a point of the circle is piecewise linear. -/
theorem isAffineSelectionAt_norm (s : ℝ) :
    PL.IsAffineSelectionAt id (fun t : ℝ => ‖(t : UnitAddCircle)‖) s := by
  classical
  let a (n : ℤ) : ℝ →ᵃ[ℝ] ℝ := AffineMap.id ℝ ℝ - AffineMap.const ℝ ℝ (n : ℝ)
  refine ⟨Metric.ball s 1, Metric.ball_mem_nhds s one_pos,
    (Finset.Icc (round s - 2) (round s + 2)).image a ∪
      (Finset.Icc (round s - 2) (round s + 2)).image fun n => -a n, fun t ht => ?_⟩
  have h : round t ∈ Finset.Icc (round s - 2) (round s + 2) := by
    have h1 := abs_le.1 (abs_sub_round s)
    have h2 := abs_le.1 (abs_sub_round t)
    have h3 := abs_lt.1 (Real.dist_eq t s ▸ Metric.mem_ball.1 ht)
    have h4 : ((round s - 2 : ℤ) : ℝ) ≤ round t := by
      push_cast
      linarith
    have h5 : (round t : ℝ) ≤ (round s + 2 : ℤ) := by
      push_cast
      linarith
    exact Finset.mem_Icc.2 ⟨by exact_mod_cast h4, by exact_mod_cast h5⟩
  rcases abs_choice (t - round t) with h' | h'
  · exact ⟨_, Finset.mem_union_left _ (Finset.mem_image_of_mem a h),
      UnitAddCircle.norm_eq.trans h'⟩
  · exact ⟨_, Finset.mem_union_right _ (Finset.mem_image_of_mem (fun n => -a n) h),
      UnitAddCircle.norm_eq.trans h'⟩

/-! ### The torus -/

variable {ι : Type*} (S : Set ι)

/-- The integer vectors in the directions of the torus. -/
def torusLattice : AddSubgroup (ι → ℝ) where
  carrier := {x | ∃ v : ι → ℤ, (∀ i ∉ S, v i = 0) ∧ (fun i => (v i : ℝ)) = x}
  zero_mem' := ⟨0, fun _ _ => rfl, by simp [funext_iff]⟩
  add_mem' := by
    rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
    exact ⟨u + v, fun i hi => by simp [hu i hi, hv i hi], by simp [funext_iff]⟩
  neg_mem' := by
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨-v, fun i hi => by simp [hv i hi], by simp [funext_iff]⟩

open Classical in
/-- The quotient by the integer vectors in the directions of the torus. -/
def wrap (x : ι → ℝ) : (ι → ℝ) × (ι → ℝ) :=
  (fun i => if i ∈ S then ‖(x i : UnitAddCircle)‖ else x i,
    fun i => if i ∈ S then ‖((x i + 4⁻¹ : ℝ) : UnitAddCircle)‖ else 0)

theorem wrap_eq_iff (x y : ι → ℝ) : wrap S x = wrap S y ↔ x - y ∈ torusLattice S := by
  constructor
  · intro h
    have h1 (i) : ∃ n : ℤ, (i ∉ S → n = 0) ∧ (n : ℝ) = x i - y i := by
      have e₁ := congrFun (congrArg Prod.fst h) i
      have e₂ := congrFun (congrArg Prod.snd h) i
      by_cases hi : i ∈ S
      · simp only [wrap, if_pos hi] at e₁ e₂
        have := eq_of_norm_eq e₁ e₂
        rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff] at this
        obtain ⟨n, hn⟩ := this
        exact ⟨n, fun h => (h hi).elim, by simpa using hn⟩
      · simp only [wrap, if_neg hi] at e₁
        exact ⟨0, fun _ => rfl, by simp [e₁]⟩
    choose v hv hv' using h1
    exact ⟨v, hv, funext hv'⟩
  · rintro ⟨v, hv, h⟩
    have h1 (i) : x i = y i + v i := by
      rw [congrFun h i, Pi.sub_apply, add_sub_cancel]
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> by_cases hi : i ∈ S
    · simp [wrap, hi, h1]
    · simp [wrap, hi, h1, hv i hi]
    · simp [wrap, hi, h1]
    · simp [wrap, hi]

theorem continuous_wrap : Continuous (wrap S) := by
  refine (continuous_pi fun i => ?_).prodMk (continuous_pi fun i => ?_) <;> by_cases hi : i ∈ S <;>
    simp only [hi, if_true, if_false]
  · exact continuous_norm.comp ((AddCircle.continuous_mk' 1).comp (continuous_apply i))
  · exact continuous_apply i
  · exact continuous_norm.comp ((AddCircle.continuous_mk' 1).comp (by fun_prop))
  · exact continuous_const

variable [Fintype ι]

/-- The map is the quotient. -/
theorem isWrapping_wrap : IsWrapping (wrap S) (torusLattice S) where
  continuous := continuous_wrap S
  isAffineSelectionAt x := by
    have h0 (i : ι) : PL.IsAffineSelectionAt id (fun y : ι → ℝ => y i) x :=
      PL.isAffineSelectionAt_of_eventually_eq_affine (AffineMap.proj i) (.of_forall fun _ => rfl)
    refine .prodMk (.pi fun i => ?_) (.pi fun i => ?_) <;> by_cases hi : i ∈ S <;>
      simp only [hi, if_true, if_false]
    · exact (isAffineSelectionAt_norm (x i)).comp (f' := fun y : ι → ℝ => y i) (h0 i)
        (continuous_apply i).continuousAt
    · exact h0 i
    · exact (isAffineSelectionAt_norm (x i + 4⁻¹)).comp (f' := fun y : ι → ℝ => y i + 4⁻¹)
        ((h0 i).add (PL.isAffineSelectionAt_const _))
        ((continuous_apply i).add continuous_const).continuousAt
    · exact PL.isAffineSelectionAt_const _
  eq_iff := wrap_eq_iff S
  exists_norm := by
    refine ⟨1, one_pos, ?_⟩
    rintro _ ⟨v, -, rfl⟩ h
    refine funext fun i => ?_
    have h1 := (norm_le_pi_norm (fun i => (v i : ℝ)) i).trans_lt h
    have h2 : |v i| < 1 := by
      rw [Real.norm_eq_abs] at h1
      exact_mod_cast h1
    simp [Int.abs_lt_one_iff.1 h2]

end KirbySiebenmann

end
