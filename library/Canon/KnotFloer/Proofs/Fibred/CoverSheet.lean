/-
A sheet read in the cyclic cover of another: sections over its slabs and tubes.
-/
import Canon.KnotFloer.Proofs.Fibred.CoverBox
import Canon.KnotFloer.Proofs.Fibred.SheetTube
import Canon.Lemmas.FloerApplications.FibredDetection.CoverTransfer

/-!
# A sheet in a cyclic cover

In the cyclic cover of the open side given by `φ` a map `ψ` has the angle `c + ε t`, in turns,
where `c` is a function of the side and `ε = ±1`.  The cover is then in bijection with the pairs
of a point and an angle of `ψ` at it, so each slab `k < c + ε t < k + 1` is a copy of the part off
the sheet of `ψ` and each band `|c + ε t - k| < a` one of its tube.  Equivalences of fundamental
groupoids of these parts of the open side are carried to the copies.

## Main results

* `FarFloer.FibredDetection.exists_sideCover_path`
* `FarFloer.FibredDetection.IsGroupoidEquiv.cover_slab`,
  `IsGroupoidEquiv.cover_band`
-/

noncomputable section

open Set Topology Real unitInterval
open scoped Manifold

namespace FarFloer.FibredDetection

variable {N : Type} [TopologicalSpace N] {h : N → ℝ} {φ ψ : N → ℂ} {c : N → ℝ} {ε : ℝ}

/-- Two angles in turns of one point of the circle that differ by less than one are equal. -/
theorem eq_of_exp_turns_eq {u v : ℝ}
    (he : Complex.exp (((2 * π * u : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((2 * π * v : ℝ) : ℂ) * Complex.I))
    (hlt : |u - v| < 1) : u = v := by
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 he
  have h2 := congrArg Complex.im hk
  simp at h2
  have h3 : u - v = k := mul_left_cancel₀ two_pi_pos.ne' (by linarith)
  rw [h3, ← Int.cast_abs] at hlt
  have hk0 : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hlt)
  simp [hk0] at h3
  linarith

/-- The argument in turns is an angle in turns. -/
theorem exp_turns_arg {z : ℂ} (hz : ‖z‖ = 1) :
    Complex.exp (((2 * π * (z.arg / (2 * π)) : ℝ) : ℂ) * Complex.I) = z := by
  rw [show 2 * π * (z.arg / (2 * π)) = z.arg by field_simp]
  simpa [hz] using Complex.norm_mul_exp_arg_mul_I z

/-- Angles in turns may be moved by integers. -/
theorem exp_turns_int_add (u : ℝ) (k : ℤ) :
    Complex.exp (((2 * π * ((k : ℝ) + u) : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((2 * π * u : ℝ) : ℂ) * Complex.I) := by
  refine Complex.exp_eq_exp_iff_exists_int.2 ⟨k, ?_⟩
  push_cast
  ring

/-- Paths of the open side lift to the cover from any point over their starts. -/
theorem exists_sideCover_path (hφ : ContinuousOn φ {x | 0 < h x})
    (hn : ∀ x, 0 < h x → ‖φ x‖ = 1) {x y : N} (p : Path x y) (hp : ∀ t, 0 < h (p t))
    (q : sideCover h φ) (hq : q.1.1 = x) :
    ∃ (q' : sideCover h φ) (w : Path q q'), q'.1.1 = y ∧ ∀ t, (w t).1.1 = p t := by
  have := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  have : LocallyPathConnectedSpace I := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  obtain ⟨g, hg0, hg⟩ := exists_sideCover_lift hφ hn ⟨p, p.continuous⟩ hp 0
    (t₀ := q.1.2) (by
      show (p 0, q.1.2) ∈ sideCover h φ
      rw [p.source, ← hq]
      exact q.2)
  let w : Path q ⟨g 1, (hg 1).1⟩ :=
    { toFun := fun t => ⟨g t, (hg t).1⟩
      continuous_toFun := by fun_prop
      source' := Subtype.ext (hg0.trans (by simp [← hq]))
      target' := rfl }
  exact ⟨_, w, (hg 1).2.trans p.target, fun t => (hg t).2⟩

variable (hε : ε = 1 ∨ ε = -1) (hc : ContinuousOn c {x | 0 < h x})
  (hψ : ∀ q ∈ sideCover h φ,
    ψ q.1 = Complex.exp (((2 * π * (c q.1 + ε * q.2) : ℝ) : ℂ) * Complex.I))

include hψ in
omit [TopologicalSpace N] in
/-- The map of the sheet has norm one under the cover. -/
theorem norm_eq_one_of_sideCover (q : sideCover h φ) : ‖ψ q.1.1‖ = 1 := by
  rw [hψ _ q.2, Complex.norm_exp_ofReal_mul_I]

include hc in
/-- The angle of the sheet on the cover is continuous. -/
theorem continuous_coverAngle :
    Continuous fun q : sideCover h φ => c q.1.1 + ε * q.1.2 :=
  (hc.comp_continuous (continuous_fst.comp continuous_subtype_val) fun q => q.2.1).add
    (continuous_const.mul (continuous_snd.comp continuous_subtype_val))

include hε in
omit [TopologicalSpace N] in
/-- A point of the cover is known by its image and the angle of the sheet. -/
theorem coverAngle_injective {q q' : sideCover h φ} (hx : q.1.1 = q'.1.1)
    (ht : c q.1.1 + ε * q.1.2 = c q'.1.1 + ε * q'.1.2) : q = q' := by
  refine Subtype.ext (Prod.ext hx ?_)
  rw [hx] at ht
  rcases hε with rfl | rfl <;> linarith

include hε hc hψ

/-- A continuous choice of the angle of the sheet on a part of the open side gives a section. -/
theorem exists_coverSection [Nonempty (sideCover h φ)] (hn : ∀ x, 0 < h x → ‖φ x‖ = 1) {R : Set N}
    (hR : R ⊆ {x | 0 < h x}) {τ : N → ℝ} (hτc : ContinuousOn τ R)
    (hτ : ∀ x ∈ R, ψ x = Complex.exp (((2 * π * τ x : ℝ) : ℂ) * Complex.I)) :
    ∃ s : N → sideCover h φ, ContinuousOn s R ∧
      ∀ x ∈ R, (s x).1.1 = x ∧ c (s x).1.1 + ε * (s x).1.2 = τ x := by
  classical
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hmem : ∀ x ∈ R, (x, ε * (τ x - c x)) ∈ sideCover h φ := fun x hx => by
    obtain ⟨t, ht⟩ := exists_mem_sideCover hn (hR hx)
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 ((hτ x hx).symm.trans (hψ _ ht))
    have h2 := congrArg Complex.im hk
    simp at h2
    have h3 : τ x = c x + ε * t + k := mul_left_cancel₀ two_pi_pos.ne' (by linarith)
    rcases hε with rfl | rfl
    · convert add_int_mem_sideCover ht k using 2
      rw [h3]
      ring
    · convert add_int_mem_sideCover ht (-k) using 2
      rw [h3]
      push_cast
      ring
  refine ⟨fun x => if hx : x ∈ R then ⟨_, hmem x hx⟩ else Classical.arbitrary _, ?_, fun x hx => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine Continuous.congr (f := fun x : R =>
      (⟨((x : N), ε * (τ x - c x)), hmem x x.2⟩ : sideCover h φ)) ?_ fun x => by simp
    exact Continuous.subtype_mk (continuous_subtype_val.prodMk (continuous_const.mul
      ((hτc.comp_continuous continuous_subtype_val fun x => x.2).sub
        (hc.comp_continuous continuous_subtype_val fun x => hR x.2)))) _
  · simp only [dif_pos hx, true_and]
    rw [← mul_assoc, hε2]
    ring

/-- An equivalence in the part off the sheet of its part below `2 π a` or in a germ gives one in
each slab of the cover. -/
theorem IsGroupoidEquiv.cover_slab [Nonempty (sideCover h φ)] (hn : ∀ x, 0 < h x → ‖φ x‖ = 1)
    (hψc : ContinuousOn ψ {x | 0 < h x}) {U : Set N} {a : ℝ} (ha : 0 < a) (ha' : a < 1 / 2)
    (hE : IsGroupoidEquiv ({x | 0 < h x ∧ ψ x ≠ 1} ∩
      ({x | 0 < (ψ x).arg ∧ (ψ x).arg < 2 * π * a} ∪ U)) {x | 0 < h x ∧ ψ x ≠ 1}) (k : ℤ) :
    IsGroupoidEquiv
      ({q : sideCover h φ | (k : ℝ) < c q.1.1 + ε * q.1.2 ∧ c q.1.1 + ε * q.1.2 < k + 1} ∩
        ({q | c q.1.1 + ε * q.1.2 < k + a} ∪ {q | q.1.1 ∈ U}))
      {q | (k : ℝ) < c q.1.1 + ε * q.1.2 ∧ c q.1.1 + ε * q.1.2 < k + 1} := by
  have hπ := Real.pi_pos
  have hn' : ∀ x, 0 < h x → ‖ψ x‖ = 1 := fun x hx => by
    obtain ⟨t, ht⟩ := exists_mem_sideCover hn hx
    exact norm_eq_one_of_sideCover hψ ⟨_, ht⟩
  set M : Set N := {x | 0 < h x ∧ ψ x ≠ 1}
  set τ : N → ℝ := fun x => (k : ℝ) + ((-ψ x).arg / (2 * π) + 1 / 2)
  have hslit : ∀ x ∈ M, -ψ x ∈ Complex.slitPlane := fun x hx => by
    rw [Complex.mem_slitPlane_iff]
    by_contra! hneg
    simp only [Complex.neg_re, neg_nonpos, Complex.neg_im, neg_eq_zero] at hneg
    refine hx.2 (Complex.ext ?_ (by simp [hneg.2]))
    have h1 : ((ψ x).re) ^ 2 = 1 := by
      have := Complex.sq_norm (ψ x)
      rw [hn' x hx.1, Complex.normSq_apply, hneg.2] at this
      nlinarith
    simpa using (sq_eq_one_iff.1 h1).resolve_right (by linarith [hneg.1])
  have hτI : ∀ x ∈ M, (k : ℝ) < τ x ∧ τ x < k + 1 := fun x hx => by
    have h1 := Complex.neg_pi_lt_arg (-ψ x)
    have h2 := lt_of_le_of_ne (Complex.arg_le_pi (-ψ x)) (Complex.slitPlane_arg_ne_pi (hslit x hx))
    have e : (-ψ x).arg / (2 * π) * (2 * π) = (-ψ x).arg := div_mul_cancel₀ _ two_pi_pos.ne'
    constructor <;> simp only [τ] <;> nlinarith
  have hτe : ∀ x ∈ M, ψ x = Complex.exp (((2 * π * τ x : ℝ) : ℂ) * Complex.I) := fun x hx => by
    simp only [τ]
    rw [exp_turns_int_add, mul_add, show 2 * π * (1 / 2) = π by ring, Complex.ofReal_add,
      add_mul, Complex.exp_add, exp_turns_arg (by simp [hn' x hx.1]), Complex.exp_pi_mul_I]
    ring
  have hargc : ContinuousOn (fun x => (-ψ x).arg) M := fun x hx =>
    ContinuousAt.comp_continuousWithinAt (g := Complex.arg) (f := fun y => -ψ y)
      (Complex.continuousAt_arg (hslit x hx))
      ((hψc.mono (s := {x | 0 < h x}) (t := M) fun y hy => hy.1).neg x hx)
  have hτc : ContinuousOn τ M :=
    continuousOn_const.add ((hargc.div_const _).add continuousOn_const)
  obtain ⟨s, hs, hse⟩ := exists_coverSection hε hc hψ hn (fun x hx => hx.1) hτc hτe
  have hone : ∀ q : sideCover h φ, (k : ℝ) < c q.1.1 + ε * q.1.2 →
      c q.1.1 + ε * q.1.2 < k + 1 → q.1.1 ∈ M := fun q h1 h2 => ⟨q.2.1, fun he => by
    have hq := hψ _ q.2
    rw [he] at hq
    obtain ⟨j, hj⟩ := Complex.exp_eq_one_iff.1 hq.symm
    have h3 := congrArg Complex.im hj
    simp at h3
    have h4 : c q.1.1 + ε * q.1.2 = j := mul_left_cancel₀ two_pi_pos.ne' (by linarith)
    rw [h4] at h1 h2
    have h5 : k < j := by exact_mod_cast h1
    have h6 : j < k + 1 := by exact_mod_cast h2
    omega⟩
  have hangle : ∀ q : sideCover h φ, (k : ℝ) < c q.1.1 + ε * q.1.2 →
      c q.1.1 + ε * q.1.2 < k + 1 → τ q.1.1 = c q.1.1 + ε * q.1.2 := fun q h1 h2 => by
    obtain ⟨h3, h4⟩ := hτI _ (hone q h1 h2)
    exact eq_of_exp_turns_eq ((hτe _ (hone q h1 h2)).symm.trans (hψ _ q.2))
      (abs_lt.2 ⟨by linarith, by linarith⟩)
  have hlow : ∀ x ∈ M, τ x < k + a ↔ 0 < (ψ x).arg ∧ (ψ x).arg < 2 * π * a := fun x hx => by
    obtain ⟨h1, h2⟩ := hτI x hx
    have e := div_mul_cancel₀ (ψ x).arg two_pi_pos.ne'
    have hu : Complex.exp (((2 * π * ((k : ℝ) + (ψ x).arg / (2 * π)) : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((2 * π * τ x : ℝ) : ℂ) * Complex.I) := by
      rw [exp_turns_int_add, exp_turns_arg (hn' x hx.1), hτe x hx]
    have hr1 := Complex.neg_pi_lt_arg (ψ x)
    have hr2 := Complex.arg_le_pi (ψ x)
    constructor
    · intro hlt
      have := eq_of_exp_turns_eq hu (abs_lt.2 ⟨by nlinarith, by nlinarith⟩)
      constructor <;> nlinarith
    · rintro ⟨h5, h6⟩
      have := eq_of_exp_turns_eq hu (abs_lt.2 ⟨by nlinarith, by nlinarith⟩)
      nlinarith
  refine hE.of_inverse (f := s) (g := fun q => q.1.1) hs ?_
    (continuous_fst.comp continuous_subtype_val).continuousOn (fun q hq => hone q hq.1 hq.2) ?_
    inter_subset_left ?_ ?_
  · intro x hx
    simp only [mem_ofPred_eq, (hse x hx).2]
    exact hτI x hx
  · rintro q ⟨h1, h2⟩
    exact coverAngle_injective hε (hse _ (hone q h1 h2)).1
      ((hse _ (hone q h1 h2)).2.trans (hangle q h1 h2))
  · rintro x ⟨hx, hx'⟩
    refine ⟨show _ ∧ _ by rw [(hse x hx).2]; exact hτI x hx, hx'.imp (fun hb => ?_) fun hU => ?_⟩
    · rw [mem_ofPred_eq, (hse x hx).2]
      exact (hlow x hx).2 hb
    · show _ ∈ U
      rwa [(hse x hx).1]
  · rintro q ⟨⟨h1, h2⟩, hq⟩
    exact ⟨hone q h1 h2, hq.imp (fun hb => (hlow _ (hone q h1 h2)).1 (by
      rw [hangle q h1 h2]; exact hb)) id⟩

omit hε hc in
omit [TopologicalSpace N] in
/-- In a band of the cover the angle of the sheet is the argument. -/
theorem coverAngle_eq_of_band {a : ℝ} (ha : a ≤ 1 / 2) {k : ℤ} (q : sideCover h φ)
    (hq : |c q.1.1 + ε * q.1.2 - k| < a) :
    (ψ q.1.1).arg = 2 * π * (c q.1.1 + ε * q.1.2 - k) := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hq
  have h3 := hψ _ q.2
  rw [← sub_add_cancel (c q.1.1 + ε * q.1.2) (k : ℝ), add_comm, exp_turns_int_add] at h3
  rw [h3, Complex.arg_exp_mul_I, toIocMod_eq_self two_pi_pos]
  constructor <;> nlinarith [Real.pi_pos]

/-- Over a band of the cover there is a section of the open tube. -/
theorem exists_bandSection [Nonempty (sideCover h φ)] (hn : ∀ x, 0 < h x → ‖φ x‖ = 1)
    (hψc : ContinuousOn ψ {x | 0 < h x}) {a : ℝ} (ha' : a ≤ 1 / 4) (k : ℤ) :
    ∃ s : N → sideCover h φ, ContinuousOn s {x | 0 < h x ∧ |(ψ x).arg| < 2 * π * a} ∧
      (∀ x ∈ {x | 0 < h x ∧ |(ψ x).arg| < 2 * π * a}, (s x).1.1 = x ∧
        |c (s x).1.1 + ε * (s x).1.2 - k| < a) ∧
      ∀ q : sideCover h φ, |c q.1.1 + ε * q.1.2 - k| < a →
        (0 < h q.1.1 ∧ |(ψ q.1.1).arg| < 2 * π * a) ∧ s q.1.1 = q := by
  have hπ := Real.pi_pos
  have hn' : ∀ x, 0 < h x → ‖ψ x‖ = 1 := fun x hx => by
    obtain ⟨t, ht⟩ := exists_mem_sideCover hn hx
    exact norm_eq_one_of_sideCover hψ ⟨_, ht⟩
  set R : Set N := {x | 0 < h x ∧ |(ψ x).arg| < 2 * π * a}
  have hslit : ∀ x ∈ R, ψ x ∈ Complex.slitPlane := fun x hx => by
    rw [Complex.mem_slitPlane_iff]
    left
    exact (Complex.abs_arg_lt_pi_div_two_iff.1 (hx.2.trans_le (by nlinarith))).resolve_right
      fun h0 => by simpa [h0] using hn' x hx.1
  set τ : N → ℝ := fun x => (k : ℝ) + (ψ x).arg / (2 * π)
  have hargc : ContinuousOn (fun x => (ψ x).arg) R := fun x hx =>
    (Complex.continuousAt_arg (hslit x hx)).comp_continuousWithinAt
      (hψc.mono (s := {x | 0 < h x}) (t := R) (fun y hy => hy.1) x hx)
  have hτc : ContinuousOn τ R := continuousOn_const.add (hargc.div_const _)
  obtain ⟨s, hs, hse⟩ := exists_coverSection hε hc hψ hn (fun x hx => hx.1) hτc fun x hx => by
    simp only [τ]
    rw [exp_turns_int_add, exp_turns_arg (hn' x hx.1)]
  refine ⟨s, hs, fun x hx => ⟨(hse x hx).1, ?_⟩, fun q hq => ?_⟩
  · rw [(hse x hx).2]
    simp only [τ, add_sub_cancel_left, abs_div, abs_of_pos two_pi_pos, div_lt_iff₀ two_pi_pos]
    linarith [hx.2]
  · have harg := coverAngle_eq_of_band hψ (ha'.trans (by norm_num)) q hq
    have hR : q.1.1 ∈ R := ⟨q.2.1, by
      rw [harg, abs_mul, abs_of_pos two_pi_pos]
      exact mul_lt_mul_of_pos_left hq two_pi_pos⟩
    refine ⟨hR, coverAngle_injective hε (hse _ hR).1 ((hse _ hR).2.trans ?_)⟩
    simp only [τ, harg]
    field_simp
    ring

/-- An equivalence in the open tube gives one in each band of the cover. -/
theorem IsGroupoidEquiv.cover_band [Nonempty (sideCover h φ)] (hn : ∀ x, 0 < h x → ‖φ x‖ = 1)
    (hψc : ContinuousOn ψ {x | 0 < h x}) {a : ℝ} (ha' : a ≤ 1 / 4) {A B : Set N}
    (hE : IsGroupoidEquiv A B) (hB : B ⊆ {x | 0 < h x ∧ |(ψ x).arg| < 2 * π * a}) (k : ℤ) :
    IsGroupoidEquiv {q : sideCover h φ | |c q.1.1 + ε * q.1.2 - k| < a ∧ q.1.1 ∈ A}
      {q | |c q.1.1 + ε * q.1.2 - k| < a ∧ q.1.1 ∈ B} := by
  obtain ⟨s, hs, hse, hinv⟩ := exists_bandSection hε hc hψ hn hψc ha' k
  refine hE.of_inverse (f := s) (g := fun q => q.1.1) (hs.mono hB) (fun x hx => ?_)
    (continuous_fst.comp continuous_subtype_val).continuousOn (fun q hq => hq.2)
    (fun q hq => (hinv q hq.1).2) (fun q hq => ⟨hq.1, hE.subset hq.2⟩) (fun x hx => ?_)
    fun q hq => hq.2
  · exact ⟨(hse x (hB hx)).2, show _ ∈ B by rwa [(hse x (hB hx)).1]⟩
  · have hxR := hB (hE.subset hx)
    exact ⟨(hse x hxR).2, show _ ∈ A by rwa [(hse x hxR).1]⟩

end FarFloer.FibredDetection
