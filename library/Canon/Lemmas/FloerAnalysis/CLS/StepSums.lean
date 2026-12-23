/-
Sums of an additive function against the jumps of a periodic step function.
-/
import Canon.Lemmas.FloerAnalysis.CLS.Basic

/-!
# Step functions of an angle against a quasi-periodic primitive

Let `T` be a finite set of angles in `[0, 2π)` containing `0`, let `J` be an integer step function
of the angle that is periodic and changes only at `T + 2πℤ`, and let `Λ` be a function of the
angle with values in an abelian group that grows by `L` with every turn.  The *step sum* of `J`
against `Λ` is the sum of the increases of `Λ` over the steps, weighted by `J`; summed by parts
it is a sum over `T`.  It is linear in `J`, it is `Λ t - Λ s` for the count of the passages of
a path from `s` to `t`, and it only sees, at the points of `T`, the difference of `Λ` and any
function that agrees with it up to a constant on each step where `J` is not zero.

## Main results

* `FloerAnalysis.sum_stepJumps`: the jumps add up to the difference of the end values.
* `FloerAnalysis.stepSum_crossCount`: the count of passages gives the increase of `Λ`.
* `FloerAnalysis.stepSum_eq_of_potential`: the step sum through a local potential.
-/

open Set Filter
open scoped Topology Real

noncomputable section

namespace FloerAnalysis

/-- The angles of `T` in all turns are further apart than twice `δ`, and `δ` is positive. -/
def IsSeparated (T : Finset ℝ) (δ : ℝ) : Prop :=
  0 < δ ∧ δ < π ∧ (∀ v ∈ T, v ∈ Ico 0 (2 * π)) ∧
    ∀ u ∈ T, ∀ v ∈ T, ∀ m : ℤ, u + m * (2 * π) ≠ v → 2 * δ < |u + m * (2 * π) - v|

/-- Finitely many angles are separated for every small enough positive `δ`. -/
theorem eventually_isSeparated {T : Finset ℝ} (hT : ∀ v ∈ T, v ∈ Ico 0 (2 * π)) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), IsSeparated T δ := by
  have hsmall : ∀ x > (0 : ℝ), ∀ᶠ δ in 𝓝[>] (0 : ℝ), 2 * δ < x := fun x hx => by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (half_pos hx))] with δ hδ
    linarith
  have hclose : ∀ u ∈ T, ∀ v ∈ T, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ m ∈ Finset.Icc (-1 : ℤ) 1,
      u + m * (2 * π) ≠ v → 2 * δ < |u + m * (2 * π) - v| := fun u _ v _ =>
    (Finset.eventually_all _).2 fun m _ => by
      by_cases h : u + m * (2 * π) = v
      · exact Eventually.of_forall fun δ hne => absurd h hne
      · exact (hsmall _ (abs_pos.2 (sub_ne_zero.2 h))).mono fun δ hδ _ => hδ
  filter_upwards [(Finset.eventually_all _).2 fun u hu =>
      (Finset.eventually_all _).2 (hclose u hu), hsmall π Real.pi_pos, self_mem_nhdsWithin]
    with δ h1 h2 (h3 : (0 : ℝ) < δ)
  refine ⟨h3, by linarith, hT, fun u hu v hv m hne => ?_⟩
  by_cases hm : m ∈ Finset.Icc (-1 : ℤ) 1
  · exact h1 u hu v hv m hm hne
  · have hu' := hT u hu
    have hv' := hT v hv
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hm
    rcases hm with hm | hm
    · have hm' : m ≤ -2 := by omega
      have hm'' : (m : ℝ) ≤ -2 := by exact_mod_cast hm'
      rw [lt_abs]
      right
      nlinarith [hu'.1, hu'.2, hv'.1, hv'.2, Real.pi_pos]
    · have hm' : 2 ≤ m := by omega
      have hm'' : (2 : ℝ) ≤ m := by exact_mod_cast hm'
      rw [lt_abs]
      left
      nlinarith [hu'.1, hu'.2, hv'.1, hv'.2, Real.pi_pos]

variable {G : Type*} [AddCommGroup G] {T : Finset ℝ} {δ : ℝ}

/-- The closed interval from `a` to `b` meets no angle of `T` in any turn. -/
def IsFree (T : Finset ℝ) (a b : ℝ) : Prop :=
  ∀ v ∈ T, ∀ m : ℤ, v + m * (2 * π) ∉ Icc a b

/-- Just next to an angle of `T` there is none. -/
theorem IsSeparated.isFree_right (h : IsSeparated T δ) {v : ℝ} (hv : v ∈ T) {a b : ℝ}
    (ha : v < a) (hb : b ≤ v + 2 * δ) : IsFree T a b := fun u hu m hm => by
  have hne : u + m * (2 * π) ≠ v := fun e => by linarith [hm.1]
  have := h.2.2.2 u hu v hv m hne
  rw [abs_of_pos (by linarith [hm.1])] at this
  linarith [hm.2]

/-- Just before an angle of `T` there is none. -/
theorem IsSeparated.isFree_left (h : IsSeparated T δ) {v : ℝ} (hv : v ∈ T) {a b : ℝ}
    (ha : v - 2 * δ ≤ a) (hb : b < v) : IsFree T a b := fun u hu m hm => by
  have hne : u + m * (2 * π) ≠ v := fun e => by linarith [hm.2]
  have := h.2.2.2 u hu v hv m hne
  rw [abs_of_neg (by linarith [hm.2])] at this
  linarith [hm.1]

omit [AddCommGroup G] in
/-- A function that is locally constant at the angles outside `T + 2πℤ` is constant on free
intervals. -/
theorem eq_of_isFree {F : ℝ → G} {a b : ℝ}
    (hF : ∀ θ, IsFree T θ θ → ∀ᶠ x in 𝓝 θ, F x = F θ) (hab : a ≤ b) (h : IsFree T a b) :
    F a = F b := by
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  refine isPreconnected_Icc.constant (f := F) (fun x hx => ?_) (left_mem_Icc.2 hab)
    (right_mem_Icc.2 hab)
  refine ContinuousAt.continuousWithinAt (tendsto_nhds_of_eventually_eq (hF x ?_))
  exact fun v hv m hm => h v hv m ⟨hx.1.trans hm.1, hm.2.trans hx.2⟩

/-- The jumps of a step function at the angles of `T` add up to the difference of its end
values over one turn. -/
theorem sum_stepJumps (h : IsSeparated T δ) (h0 : 0 ∈ T) {F : ℝ → G}
    (hF : ∀ a b, a ≤ b → IsFree T a b → F a = F b) :
    ∑ v ∈ T, (F (v + δ) - F (v - δ)) = F (2 * π - δ) - F (-δ) := by
  have hgap : ∀ u ∈ T, ∀ v ∈ T, u < v → u + δ ≤ v - δ := fun u hu v hv huv => by
    have := h.2.2.2 u hu v hv 0 (by simpa using huv.ne)
    rw [Int.cast_zero, zero_mul, add_zero, abs_of_neg (sub_neg.2 huv)] at this
    linarith
  suffices key : ∀ (U : Finset ℝ), U ⊆ T → ∀ b, -δ ≤ b → (∀ v ∈ U, v + δ ≤ b) →
      (∀ v ∈ T, v ∉ U → b < v) → b ≤ 2 * π - δ →
      ∑ v ∈ U, (F (v + δ) - F (v - δ)) = F b - F (-δ) by
    refine key T subset_rfl _ (by linarith [Real.pi_pos]) (fun v hv => ?_)
      (fun v hv hv' => absurd hv hv') le_rfl
    have hv2 := (h.2.2.1 v hv).2
    have := h.2.2.2 0 h0 v hv 1 (by simp; linarith)
    rw [Int.cast_one, one_mul, zero_add, abs_of_pos (by linarith)] at this
    linarith
  intro U
  induction U using Finset.induction_on_max with
  | empty =>
    intro _ b hb _ hrest hb'
    rw [Finset.sum_empty, hF (-δ) b hb, sub_self]
    intro v hv m hm
    have hvm := h.2.2.1 v hv
    have hlt : b < v := hrest v hv (Finset.notMem_empty v)
    have hv0 : b < 0 := hrest 0 h0 (Finset.notMem_empty 0)
    have hm0 : v + m * (2 * π) < 0 := hm.2.trans_lt hv0
    have := h.2.2.2 v hv 0 h0 m hm0.ne
    rw [sub_zero, abs_of_neg hm0] at this
    linarith [hm.1, h.1]
  | insert u U hmax ih =>
    intro hU b _ hle hrest hb'
    have huT : u ∈ T := hU (Finset.mem_insert_self u U)
    have hu0 : 0 ≤ u := (h.2.2.1 u huT).1
    have hnot : u ∉ U := fun hc => lt_irrefl u (hmax u hc)
    rw [Finset.sum_insert hnot, ih (fun v hv => hU (Finset.mem_insert_of_mem hv)) (u - δ)
      (by linarith) (fun v hv => hgap v (hU (Finset.mem_insert_of_mem hv)) u huT (hmax v hv))
      (fun v hv hv' => ?_) (by linarith [hle u (Finset.mem_insert_self u U), h.1]),
      hF (u + δ) b (hle u (Finset.mem_insert_self u U)) ?_]
    · abel
    · intro v hv m hm
      have hvI := h.2.2.1 v hv
      have hu1 := hm.1
      have hm2 := hm.2
      obtain rfl : m = 0 := by
        have h1 : (m : ℝ) * (2 * π) < 2 * π := by linarith [hvI.1, h.1, hb']
        have h2 : -(2 * π) < (m : ℝ) * (2 * π) := by linarith [hvI.2, h.1]
        have hπ : (0 : ℝ) < 2 * π := by positivity
        have h3 : (m : ℝ) < 1 := (mul_lt_iff_lt_one_left hπ).1 h1
        have h4 : (-1 : ℝ) < m := by nlinarith
        have h3' : m < 1 := by exact_mod_cast h3
        have h4' : -1 < m := by exact_mod_cast h4
        omega
      rw [Int.cast_zero, zero_mul, add_zero] at hm
      rcases eq_or_ne v u with rfl | hne
      · linarith [hm.1, h.1]
      by_cases hvU : v ∈ U
      · linarith [hm.1, hmax v hvU, h.1]
      · exact absurd hm.2 (not_le.2 (hrest v hv (by simp [hne, hvU])))
    · rcases eq_or_ne v u with rfl | hne
      · linarith [h.1]
      · have := hrest v hv (by simp [hne, hv'])
        linarith [hle u (Finset.mem_insert_self u U), h.1]

/-- The increases of `Λ` over the steps of `J`, weighted by `J`, summed by parts. -/
def stepSum (T : Finset ℝ) (δ : ℝ) (Λ : ℝ → G) (L : G) (J : ℝ → ℤ) : G :=
  ∑ v ∈ T, (J (v - δ) - J (v + δ)) • Λ v + J (-δ) • L

/-- The step sum is linear in the step function. -/
theorem stepSum_finsetSum (T : Finset ℝ) (δ : ℝ) (Λ : ℝ → G) (L : G) {ι : Type*} (s : Finset ι)
    (J : ι → ℝ → ℤ) :
    stepSum T δ Λ L (fun θ => ∑ m ∈ s, J m θ) = ∑ m ∈ s, stepSum T δ Λ L (J m) := by
  simp only [stepSum, Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.sum_smul]
  rw [Finset.sum_comm]

/-- Step functions that agree next to the angles of `T` have the same step sum. -/
theorem stepSum_congr {Λ : ℝ → G} {L : G} {J J' : ℝ → ℤ} (h0 : 0 ∈ T)
    (h : ∀ v ∈ T, J (v - δ) = J' (v - δ) ∧ J (v + δ) = J' (v + δ)) :
    stepSum T δ Λ L J = stepSum T δ Λ L J' := by
  simp only [stepSum]
  rw [Finset.sum_congr rfl fun v hv => by rw [(h v hv).1, (h v hv).2],
    show J (-δ) = J' (-δ) by simpa using (h 0 h0).1]

/-- The count of the passages of a path from `s` to `t` has the step sum `Λ t - Λ s`. -/
theorem stepSum_crossCount (h : IsSeparated T δ) (h0 : 0 ∈ T) {Λ : ℝ → G} {L : G}
    (hΛ : ∀ θ, Λ (θ + 2 * π) = Λ θ + L) {s t : ℝ}
    (hs : ∃ v ∈ T, ∃ m : ℤ, s = v + m * (2 * π)) (ht : ∃ v ∈ T, ∃ m : ℤ, t = v + m * (2 * π)) :
    stepSum T δ Λ L (fun θ => crossCount θ s t) = Λ t - Λ s := by
  have hπ : (0 : ℝ) < 2 * π := by positivity
  have hturn : ∀ (θ : ℝ) (m : ℤ), Λ (θ + m * (2 * π)) = Λ θ + m • L := by
    intro θ m
    induction m using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [show θ + ((n + 1 : ℤ) : ℝ) * (2 * π) = θ + ((n : ℤ) : ℝ) * (2 * π) + 2 * π by
        push_cast; ring, hΛ, ih, add_assoc, add_zsmul, one_zsmul]
    | pred n ih =>
      have h2 := hΛ (θ + ((-n - 1 : ℤ) : ℝ) * (2 * π))
      rw [show θ + ((-n - 1 : ℤ) : ℝ) * (2 * π) + 2 * π = θ + ((-n : ℤ) : ℝ) * (2 * π) by
        push_cast; ring, ih] at h2
      rw [← sub_eq_iff_eq_add.2 h2, sub_zsmul, one_zsmul]
      abel
  -- one end
  have hone : ∀ r, (∃ v ∈ T, ∃ m : ℤ, r = v + m * (2 * π)) →
      stepSum T δ Λ L (fun θ => ⌊(r - θ) / (2 * π)⌋) = Λ r := by
    rintro r ⟨r', hr', m, rfl⟩
    have hfl : ∀ x : ℝ, ⌊(r' + m * (2 * π) - x) / (2 * π)⌋ = ⌊(r' - x) / (2 * π)⌋ + m :=
      fun x => by
      rw [show (r' + m * (2 * π) - x) / (2 * π) = (r' - x) / (2 * π) + m by field_simp; ring,
        Int.floor_add_intCast]
    have hI := h.2.2.1 r' hr'
    have hmid : ∀ x, 0 ≤ x → x < 2 * π → ⌊x / (2 * π)⌋ = 0 := fun x hx hx' => by
      rw [Int.floor_eq_iff]
      exact ⟨by simpa using div_nonneg hx hπ.le, by simpa using (div_lt_one hπ).2 hx'⟩
    have hneg : ∀ x, -(2 * π) ≤ x → x < 0 → ⌊x / (2 * π)⌋ = -1 := fun x hx hx' => by
      rw [Int.floor_eq_iff]
      refine ⟨?_, ?_⟩
      · push_cast
        rw [le_div_iff₀ hπ]
        linarith
      · push_cast
        rw [neg_add_cancel]
        exact div_neg_of_neg_of_pos hx' hπ
    rw [hturn, stepSum, Finset.sum_eq_single_of_mem r' hr']
    · congr 1
      · rw [hfl, hfl, sub_sub_cancel, hmid δ h.1.le (by linarith [h.2.1]),
          show r' - (r' + δ) = -δ by ring, hneg (-δ) (by linarith [h.2.1]) (neg_lt_zero.2 h.1)]
        simp
      · rw [hfl, sub_neg_eq_add, hmid _ (by linarith [h.1, hI.1]) ?_, zero_add]
        have := h.2.2.2 0 h0 r' hr' 1 (by simp; linarith [hI.2])
        rw [Int.cast_one, one_mul, zero_add, abs_of_pos (by linarith [hI.2])] at this
        linarith [h.1]
    · intro v hv hne
      have hvI := h.2.2.1 v hv
      have d1 := h.2.2.2 r' hr' v hv 0 (by simpa using hne.symm)
      rw [Int.cast_zero, zero_mul, add_zero] at d1
      rw [hfl, hfl]
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · rw [abs_of_pos (sub_pos.2 hlt)] at d1
        have d2 := h.2.2.2 r' hr' v hv (-1) (by simp; linarith [hI.2, hvI.1])
        rw [Int.cast_neg, Int.cast_one, neg_one_mul, abs_of_neg (by linarith [hI.2, hvI.1])] at d2
        rw [hmid _ (by linarith [h.1]) (by linarith [h.1]), hmid _ (by linarith [h.1])
          (by linarith [h.1]),
          sub_self, zero_smul]
      · rw [abs_of_neg (sub_neg.2 hlt)] at d1
        have d2 := h.2.2.2 r' hr' v hv 1 (by simp; linarith [hI.1, hvI.2])
        rw [Int.cast_one, one_mul, abs_of_pos (by linarith [hI.1, hvI.2])] at d2
        rw [hneg _ (by linarith [h.1]) (by linarith [h.1]), hneg _ (by linarith [h.1])
          (by linarith [h.1]),
          sub_self, zero_smul]
  rw [← hone t ht, ← hone s hs, stepSum, stepSum, stepSum]
  simp only [crossCount, sub_smul, Finset.sum_sub_distrib]
  abel

/-- Where `Λ` is a potential `c` up to a constant on every step on which `J` is not zero, the
step sum only sees `Λ - c` at the angles of `T`. -/
theorem stepSum_eq_of_potential (h : IsSeparated T δ) (h0 : 0 ∈ T) {Λ c : ℝ → G} {L : G}
    {J : ℝ → ℤ} (hJ : ∀ a b, a ≤ b → IsFree T a b → J a = J b ∧ (J a ≠ 0 → c a = c b))
    (hend : ∀ v ∈ T, (J (v - δ) ≠ 0 → c (v - δ) = c v) ∧ (J (v + δ) ≠ 0 → c (v + δ) = c v))
    (hper : J (2 * π - δ) = J (-δ) ∧ (J (-δ) ≠ 0 → c (2 * π - δ) = c (-δ) + L)) :
    stepSum T δ Λ L J = ∑ v ∈ T, (J (v - δ) - J (v + δ)) • (Λ v - c v) := by
  have hsum := sum_stepJumps h h0 (F := fun θ => J θ • c θ) fun a b hab hfree => by
    obtain ⟨e1, e2⟩ := hJ a b hab hfree
    by_cases h' : J a = 0
    · simp [← e1, h']
    · simp only [← e1, e2 h']
  have he : ∀ v ∈ T, J (v + δ) • c (v + δ) - J (v - δ) • c (v - δ) =
      -((J (v - δ) - J (v + δ)) • c v) := fun v hv => by
    have h1 : J (v + δ) • c (v + δ) = J (v + δ) • c v := by
      by_cases h' : J (v + δ) = 0
      · simp [h']
      · rw [(hend v hv).2 h']
    have h2 : J (v - δ) • c (v - δ) = J (v - δ) • c v := by
      by_cases h' : J (v - δ) = 0
      · simp [h']
      · rw [(hend v hv).1 h']
    rw [h1, h2, sub_smul]
    abel
  have hlast : J (2 * π - δ) • c (2 * π - δ) - J (-δ) • c (-δ) = J (-δ) • L := by
    rw [hper.1]
    by_cases h' : J (-δ) = 0
    · simp [h']
    · rw [hper.2 h', smul_add]
      abel
  rw [Finset.sum_congr rfl he, hlast, Finset.sum_neg_distrib] at hsum
  rw [stepSum, ← hsum, Finset.sum_congr rfl fun v _ => smul_sub (J (v - δ) - J (v + δ)) (Λ v) (c v),
    Finset.sum_sub_distrib]
  abel

end FloerAnalysis
