/-
The quotient of a flat four-torus by the reflection in two of its directions, with its charts.
-/
import Canon.Lemmas.ComplementaryLemmas.ConeOrbifold.Flat
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Topology.Instances.Int

/-!
# The quotient of a flat torus by a reflection

The translations of `ℂ × ℂ` by pairs of Gaussian integers and the reflection `(a, w) ↦ (a, -w)`
generate a group of isometries.  Its quotient is compact and Hausdorff.  The points with stabiliser
of order two form closed surfaces, and around every point of the quotient there is a chart that
comes from a small product of discs in `ℂ × ℂ`.

## Main definitions and results

* `ComplementaryLemmas.Pillow.Space`, `ComplementaryLemmas.Pillow.surface`: the quotient and its singular set.
* `ComplementaryLemmas.Pillow.chart`: the charts.
* `ComplementaryLemmas.Pillow.exists_transition`: the changes of coordinates are isometries of the flat
  metric.
-/

open Set Function Metric Topology
open scoped ContDiff

noncomputable section

namespace ComplementaryLemmas.Pillow

/-- The Gaussian integers in `ℂ`. -/
def lattice : AddSubgroup ℂ where
  carrier := {z | (∃ m : ℤ, (m : ℝ) = z.re) ∧ ∃ n : ℤ, (n : ℝ) = z.im}
  zero_mem' := ⟨⟨0, by simp⟩, 0, by simp⟩
  add_mem' := by
    rintro a b ⟨⟨m, hm⟩, n, hn⟩ ⟨⟨m', hm'⟩, n', hn'⟩
    exact ⟨⟨m + m', by simp [hm, hm']⟩, n + n', by simp [hn, hn']⟩
  neg_mem' := by
    rintro a ⟨⟨m, hm⟩, n, hn⟩
    exact ⟨⟨-m, by simp [hm]⟩, -n, by simp [hn]⟩

/-- The Gaussian integers are closed. -/
theorem isClosed_lattice : IsClosed (lattice : Set ℂ) :=
  (Int.isClosedEmbedding_coe_real.isClosed_range.preimage Complex.continuous_re).inter
    (Int.isClosedEmbedding_coe_real.isClosed_range.preimage Complex.continuous_im)

/-- A Gaussian integer of norm less than one is zero. -/
theorem eq_zero_of_mem_lattice {z : ℂ} (hz : z ∈ lattice) (h : ‖z‖ < 1) : z = 0 := by
  obtain ⟨⟨m, hm⟩, n, hn⟩ := hz
  have h1 : |(m : ℝ)| < 1 := hm ▸ (Complex.abs_re_le_norm z).trans_lt h
  have h2 : |(n : ℝ)| < 1 := hn ▸ (Complex.abs_im_le_norm z).trans_lt h
  have hm0 : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
  have hn0 : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h2)
  exact Complex.ext (by rw [← hm, hm0]; simp) (by rw [← hn, hn0]; simp)

/-- The orbits of the group: translations by Gaussian integers, with or without reflection of the
second coordinate. -/
def orbits : Setoid (ℂ × ℂ) where
  r p q := q.1 - p.1 ∈ lattice ∧ (q.2 - p.2 ∈ lattice ∨ q.2 + p.2 ∈ lattice)
  iseqv := by
    refine ⟨fun p => ⟨by simp, Or.inl (by simp)⟩, fun {p q} h => ⟨?_, ?_⟩, fun {p q r} h h' =>
      ⟨?_, ?_⟩⟩
    · simpa using neg_mem h.1
    · exact h.2.imp (fun h => by simpa using neg_mem h) fun h => by rwa [add_comm]
    · simpa using add_mem h'.1 h.1
    · rcases h.2 with h | h <;> rcases h'.2 with h' | h'
      · exact Or.inl (by simpa using add_mem h' h)
      · exact Or.inr (by convert sub_mem h' h using 1; ring)
      · exact Or.inr (by convert add_mem h' h using 1; ring)
      · exact Or.inl (by convert sub_mem h' h using 1; ring)

/-- The quotient of the flat torus by the reflection. -/
abbrev Space : Type := Quotient orbits

/-- The projection. -/
def proj (p : ℂ × ℂ) : Space := Quotient.mk orbits p

/-- Two points have one image if they lie in one orbit. -/
theorem proj_eq_iff {p q : ℂ × ℂ} : proj p = proj q ↔
    q.1 - p.1 ∈ lattice ∧ (q.2 - p.2 ∈ lattice ∨ q.2 + p.2 ∈ lattice) :=
  Quotient.eq

/-- The projection is continuous. -/
theorem continuous_proj : Continuous proj := continuous_quotient_mk'

/-- The projection is open. -/
theorem isOpenMap_proj : IsOpenMap proj := fun U hU => by
  have e : proj ⁻¹' (proj '' U) = ⋃ (l : lattice) (m : lattice),
      (fun q : ℂ × ℂ => (q.1 + l, q.2 + m)) ⁻¹' U ∪
        (fun q : ℂ × ℂ => (q.1 + l, -q.2 + m)) ⁻¹' U := by
    ext q
    simp only [mem_preimage, mem_image, mem_iUnion, mem_union]
    constructor
    · rintro ⟨p, hp, h⟩
      obtain ⟨h1, h2⟩ := proj_eq_iff.1 h.symm
      rcases h2 with h2 | h2
      · exact ⟨⟨_, h1⟩, ⟨_, h2⟩, Or.inl (by simpa using hp)⟩
      · exact ⟨⟨_, h1⟩, ⟨_, h2⟩, Or.inr (by simpa using hp)⟩
    · rintro ⟨l, m, h | h⟩
      · exact ⟨_, h, proj_eq_iff.2 ⟨by simp, Or.inl (by simp)⟩⟩
      · exact ⟨_, h, proj_eq_iff.2 ⟨by simp, Or.inr (by simp)⟩⟩
  rw [← isQuotientMap_quotient_mk'.isOpen_preimage]
  show IsOpen (proj ⁻¹' (proj '' U))
  rw [e]
  exact isOpen_iUnion fun l => isOpen_iUnion fun m =>
    (hU.preimage (by fun_prop)).union (hU.preimage (by fun_prop))

/-- Every point lies in the orbit of one of the unit cube. -/
theorem exists_proj_eq (x : Space) : ∃ p : ℂ × ℂ, (‖p.1‖ ≤ 2 ∧ ‖p.2‖ ≤ 2) ∧ proj p = x := by
  obtain ⟨q, rfl⟩ := Quotient.exists_rep x
  have h : ∀ z : ℂ, ∃ w : ℂ, ‖w‖ ≤ 2 ∧ z - w ∈ lattice := fun z => by
    refine ⟨⟨Int.fract z.re, Int.fract z.im⟩, ?_, ⟨⌊z.re⌋, ?_⟩, ⌊z.im⌋, ?_⟩
    · refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      rw [abs_of_nonneg (Int.fract_nonneg _), abs_of_nonneg (Int.fract_nonneg _)]
      linarith [Int.fract_lt_one z.re, Int.fract_lt_one z.im]
    · rw [Complex.sub_re]; exact (Int.self_sub_fract _).symm
    · rw [Complex.sub_im]; exact (Int.self_sub_fract _).symm
  obtain ⟨a, ha, ha'⟩ := h q.1
  obtain ⟨b, hb, hb'⟩ := h q.2
  exact ⟨(a, b), ⟨ha, hb⟩, proj_eq_iff.2 ⟨ha', Or.inl hb'⟩⟩

/-- The quotient is compact. -/
theorem compactSpace : CompactSpace Space := by
  refine ⟨?_⟩
  have h : proj '' (closedBall 0 2 ×ˢ closedBall 0 2) = univ := eq_univ_of_forall fun x => by
    obtain ⟨p, ⟨h1, h2⟩, hp⟩ := exists_proj_eq x
    exact ⟨p, ⟨mem_closedBall_zero_iff.2 h1, mem_closedBall_zero_iff.2 h2⟩, hp⟩
  rw [← h]
  exact ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).image continuous_proj

/-- Functions on `ℂ × ℂ` that separate the orbits. -/
private def separate (p : ℂ × ℂ) : (ℂ × ℂ) × ℝ × ℝ × ℝ :=
  ((Complex.exp (p.1.re * (2 * Real.pi * Complex.I)),
      Complex.exp (p.1.im * (2 * Real.pi * Complex.I))),
    Real.cos (2 * Real.pi * p.2.re), Real.cos (2 * Real.pi * p.2.im),
    Real.sin (2 * Real.pi * p.2.re) * Real.sin (2 * Real.pi * p.2.im))

/-- A real number with an integral difference has the same image on the circle. -/
private theorem exp_eq_iff {a b : ℝ} :
    Complex.exp (a * (2 * Real.pi * Complex.I)) = Complex.exp (b * (2 * Real.pi * Complex.I)) ↔
      ∃ n : ℤ, (n : ℝ) = b - a := by
  have h0 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  rw [eq_comm, Complex.exp_eq_exp_iff_exists_int]
  refine exists_congr fun n => ?_
  rw [← add_mul, mul_left_inj' h0, ← sub_eq_iff_eq_add', eq_comm]
  exact_mod_cast Iff.rfl

private theorem cos_eq_iff {a b : ℝ} : Real.cos (2 * Real.pi * a) = Real.cos (2 * Real.pi * b) ↔
    (∃ n : ℤ, (n : ℝ) = b - a) ∨ ∃ n : ℤ, (n : ℝ) = b + a := by
  rw [Real.cos_eq_cos_iff, ← exists_or]
  have h0 : 2 * Real.pi ≠ 0 := by positivity
  refine exists_congr fun n => or_congr ?_ ?_
  · rw [show 2 * (n : ℝ) * Real.pi + 2 * Real.pi * a = 2 * Real.pi * (n + a) by ring,
      mul_right_inj' h0, eq_sub_iff_add_eq, eq_comm]
  · rw [show 2 * (n : ℝ) * Real.pi - 2 * Real.pi * a = 2 * Real.pi * (n - a) by ring,
      mul_right_inj' h0, eq_sub_iff_add_eq, eq_comm]

private theorem sin_add_int {a b : ℝ} (h : ∃ n : ℤ, (n : ℝ) = b - a) :
    Real.sin (2 * Real.pi * b) = Real.sin (2 * Real.pi * a) := by
  obtain ⟨n, hn⟩ := h
  rw [show 2 * Real.pi * b = 2 * Real.pi * a + n * (2 * Real.pi) by rw [hn]; ring,
    Real.sin_add_int_mul_two_pi]

private theorem sin_int_sub {a b : ℝ} (h : ∃ n : ℤ, (n : ℝ) = b + a) :
    Real.sin (2 * Real.pi * b) = -Real.sin (2 * Real.pi * a) := by
  obtain ⟨n, hn⟩ := h
  rw [show 2 * Real.pi * b = -(2 * Real.pi * a) + n * (2 * Real.pi) by rw [hn]; ring,
    Real.sin_add_int_mul_two_pi, Real.sin_neg]

private theorem two_mul_of_sin_eq_zero {a : ℝ} (h : Real.sin (2 * Real.pi * a) = 0) :
    ∃ n : ℤ, (n : ℝ) = 2 * a := by
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 h
  exact ⟨n, mul_right_cancel₀ Real.pi_ne_zero (by rw [hn]; ring)⟩

private theorem separate_eq_iff {p q : ℂ × ℂ} : separate p = separate q ↔ proj p = proj q := by
  rw [proj_eq_iff, separate, separate, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq,
    exp_eq_iff, exp_eq_iff, cos_eq_iff, cos_eq_iff]
  have h1 : q.1 - p.1 ∈ lattice ↔ (∃ n : ℤ, (n : ℝ) = q.1.re - p.1.re) ∧
    ∃ n : ℤ, (n : ℝ) = q.1.im - p.1.im := Iff.rfl
  have h2 : q.2 - p.2 ∈ lattice ↔ (∃ n : ℤ, (n : ℝ) = q.2.re - p.2.re) ∧
    ∃ n : ℤ, (n : ℝ) = q.2.im - p.2.im := Iff.rfl
  have h3 : q.2 + p.2 ∈ lattice ↔ (∃ n : ℤ, (n : ℝ) = q.2.re + p.2.re) ∧
    ∃ n : ℤ, (n : ℝ) = q.2.im + p.2.im := Iff.rfl
  rw [← h1, h2, h3]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · -- if only one coordinate is reflected then one of the sines vanishes
    have key : ∀ {a b a' b' : ℝ}, (∃ n : ℤ, (n : ℝ) = a' - a) → (∃ n : ℤ, (n : ℝ) = b' + b) →
        Real.sin (2 * Real.pi * a) * Real.sin (2 * Real.pi * b) =
          Real.sin (2 * Real.pi * a') * Real.sin (2 * Real.pi * b') →
        (∃ n : ℤ, (n : ℝ) = a' + a) ∨ ∃ n : ℤ, (n : ℝ) = b' - b := by
      intro a b a' b' ha hb h
      rw [sin_add_int ha, sin_int_sub hb] at h
      have h0 : Real.sin (2 * Real.pi * a) * Real.sin (2 * Real.pi * b) = 0 := by linarith
      obtain ⟨n, hn⟩ := ha
      obtain ⟨m, hm⟩ := hb
      rcases mul_eq_zero.1 h0 with h0 | h0 <;> obtain ⟨k, hk⟩ := two_mul_of_sin_eq_zero h0
      · exact Or.inl ⟨n + k, by push_cast; rw [hn, hk]; ring⟩
      · exact Or.inr ⟨m - k, by push_cast; rw [hm, hk]; ring⟩
    rintro ⟨ha | ha, hb | hb, h⟩
    · exact Or.inl ⟨ha, hb⟩
    · exact (key ha hb h).elim (fun h => Or.inr ⟨h, hb⟩) fun h => Or.inl ⟨ha, h⟩
    · rw [mul_comm, mul_comm (Real.sin (2 * Real.pi * q.2.re))] at h
      exact (key hb ha h).elim (fun h => Or.inr ⟨ha, h⟩) fun h => Or.inl ⟨h, hb⟩
    · exact Or.inr ⟨ha, hb⟩
  · rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
    · exact ⟨Or.inl ha, Or.inl hb, by rw [sin_add_int ha, sin_add_int hb]⟩
    · exact ⟨Or.inr ha, Or.inr hb, by rw [sin_int_sub ha, sin_int_sub hb, neg_mul_neg]⟩

/-- The quotient is a Hausdorff space. -/
theorem t2Space : T2Space Space := by
  let f : Space → (ℂ × ℂ) × ℝ × ℝ × ℝ :=
    Quotient.lift separate fun p q h => separate_eq_iff.2 (Quotient.sound h)
  have hf : Continuous f := Continuous.quotient_lift (by unfold separate; fun_prop) _
  refine .of_injective_continuous (f := f) (fun x y h => ?_) hf
  induction x using Quotient.inductionOn
  induction y using Quotient.inductionOn
  exact separate_eq_iff.1 h

/-! ### The charts -/

/-- The singular set: the images of the points fixed by a reflection. -/
def surface : Set Space := proj '' {p | 2 * p.2 ∈ lattice}

/-- The points over the singular set. -/
theorem proj_mem_surface_iff {p : ℂ × ℂ} : proj p ∈ surface ↔ 2 * p.2 ∈ lattice := by
  refine ⟨?_, fun h => ⟨p, h, rfl⟩⟩
  rintro ⟨q, hq, h⟩
  rcases (proj_eq_iff.1 h).2 with h | h
  · convert add_mem (add_mem h h) hq using 1; ring
  · convert sub_mem (add_mem h h) hq using 1; ring

private theorem exists_radius (w : ℂ) : ∃ r : ℝ, 0 < r ∧ r ≤ 1 / 4 ∧
    ∀ z ∈ lattice, ‖2 * w - z‖ < 2 * r → z = 2 * w := by
  by_cases h : 2 * w ∈ lattice
  · exact ⟨1 / 4, by norm_num, le_rfl, fun z hz hn =>
      (sub_eq_zero.1 (eq_zero_of_mem_lattice (sub_mem h hz) (by linarith))).symm⟩
  · have hpos := (isClosed_lattice.notMem_iff_infDist_pos ⟨0, zero_mem lattice⟩).1 h
    refine ⟨min (1 / 4) (infDist (2 * w) lattice / 2), lt_min (by norm_num) (half_pos hpos),
      min_le_left _ _, fun z hz hn => absurd hn (not_lt.2 ?_)⟩
    have h1 : infDist (2 * w) lattice ≤ ‖2 * w - z‖ := by
      rw [← dist_eq_norm]; exact infDist_le_dist_of_mem hz
    linarith [min_le_right (1 / 4) (infDist (2 * w) (lattice : Set ℂ) / 2)]

/-- The radius of the disc in the second direction around `w`. -/
def radius (w : ℂ) : ℝ := (exists_radius w).choose

private theorem radius_pos (w : ℂ) : 0 < radius w := (exists_radius w).choose_spec.1

private theorem radius_le (w : ℂ) : radius w ≤ 1 / 4 := (exists_radius w).choose_spec.2.1

private theorem eq_of_norm_lt {w z : ℂ} (hz : z ∈ lattice) (h : ‖2 * w - z‖ < 2 * radius w) :
    z = 2 * w := (exists_radius w).choose_spec.2.2 z hz h

/-- The map of `ℂ × ℂ` onto a small product of discs around `p`. -/
def disc (p q : ℂ × ℂ) : ℂ × ℂ :=
  (OpenPartialHomeomorph.univBall p.1 (1 / 4) q.1,
    OpenPartialHomeomorph.univBall p.2 (radius p.2) q.2)

/-- Its inverse. -/
def undisc (p q : ℂ × ℂ) : ℂ × ℂ :=
  ((OpenPartialHomeomorph.univBall p.1 (1 / 4)).symm q.1,
    (OpenPartialHomeomorph.univBall p.2 (radius p.2)).symm q.2)

private theorem univBall_apply (c : ℂ) {r : ℝ} (hr : 0 < r) (z : ℂ) :
    OpenPartialHomeomorph.univBall c r z = r • (√(1 + ‖z‖ ^ 2))⁻¹ • z + c := by
  rw [OpenPartialHomeomorph.univBall, dif_pos hr]
  rfl

private theorem univBall_mem (c : ℂ) {r : ℝ} (hr : 0 < r) (z : ℂ) :
    OpenPartialHomeomorph.univBall c r z ∈ ball c r := by
  simpa [OpenPartialHomeomorph.univBall_target _ hr] using
    (OpenPartialHomeomorph.univBall c r).map_source (x := z) (by simp)

/-- The product of discs around `p`. -/
def discs (p : ℂ × ℂ) : Set (ℂ × ℂ) := ball p.1 (1 / 4) ×ˢ ball p.2 (radius p.2)

theorem isOpen_discs (p : ℂ × ℂ) : IsOpen (discs p) := isOpen_ball.prod isOpen_ball

theorem disc_mem (p q : ℂ × ℂ) : disc p q ∈ discs p :=
  ⟨univBall_mem _ (by norm_num) _, univBall_mem _ (radius_pos _) _⟩

theorem undisc_disc (p q : ℂ × ℂ) : undisc p (disc p q) = q := by simp [undisc, disc]

theorem disc_undisc {p q : ℂ × ℂ} (hq : q ∈ discs p) : disc p (undisc p q) = q := by
  unfold disc undisc
  rw [OpenPartialHomeomorph.right_inv, OpenPartialHomeomorph.right_inv]
  · rw [OpenPartialHomeomorph.univBall_target _ (radius_pos _)]; exact hq.2
  · rw [OpenPartialHomeomorph.univBall_target _ (by norm_num)]; exact hq.1

theorem contDiff_disc (p : ℂ × ℂ) : ContDiff ℝ ∞ (disc p) :=
  (OpenPartialHomeomorph.contDiff_univBall.comp contDiff_fst).prodMk
    (OpenPartialHomeomorph.contDiff_univBall.comp contDiff_snd)

theorem contDiffOn_undisc (p : ℂ × ℂ) : ContDiffOn ℝ ∞ (undisc p) (discs p) :=
  (OpenPartialHomeomorph.contDiffOn_univBall_symm.comp contDiff_fst.contDiffOn
    fun _ hr => hr.1).prodMk
    (OpenPartialHomeomorph.contDiffOn_univBall_symm.comp contDiff_snd.contDiffOn fun _ hr => hr.2)

theorem disc_zero (p : ℂ × ℂ) : disc p 0 = p := by simp [disc]

theorem disc_neg (p q : ℂ × ℂ) : disc p (q.1, -q.2) = negSnd (disc p q) + (0, 2 * p.2) := by
  refine Prod.ext (add_zero _).symm ?_
  simp only [disc, univBall_apply _ (radius_pos _), norm_neg, smul_neg, negSnd_apply, Prod.snd_add]
  ring

theorem isOpenMap_disc (p : ℂ × ℂ) : IsOpenMap (disc p) := by
  have h : ∀ (c : ℂ) (r : ℝ), IsOpenMap (OpenPartialHomeomorph.univBall c r) := fun c r U hU =>
    OpenPartialHomeomorph.isOpen_image_of_subset_source _ hU (by simp)
  exact (h _ _).prodMap (h _ _)

/-- The chart around the image of `p`. -/
def chart (p q : ℂ × ℂ) : Space := proj (disc p q)

private theorem add_eq_of_mem {w z z' : ℂ} (hz : z ∈ ball w (radius w))
    (hz' : z' ∈ ball w (radius w)) (h : z + z' ∈ lattice) : z + z' = 2 * w := by
  refine eq_of_norm_lt h ?_
  rw [show 2 * w - (z + z') = (w - z) + (w - z') by ring]
  rw [mem_ball_iff_norm'] at hz hz'
  linarith [norm_add_le (w - z) (w - z')]

private theorem eq_of_mem {w z z' : ℂ} {r : ℝ} (hr : r ≤ 1 / 4) (hz : z ∈ ball w r)
    (hz' : z' ∈ ball w r) (h : z' - z ∈ lattice) : z = z' := by
  refine (sub_eq_zero.1 (eq_zero_of_mem_lattice h ?_)).symm
  rw [show z' - z = (w - z) - (w - z') by ring]
  rw [mem_ball_iff_norm'] at hz hz'
  linarith [norm_sub_le (w - z) (w - z')]

private theorem univBall_injective (c : ℂ) (r : ℝ) :
    Injective (OpenPartialHomeomorph.univBall c r) := fun a b h =>
  (OpenPartialHomeomorph.univBall c r).injOn (by simp) (by simp) h

/-- A chart identifies at most the points that differ by the reflection, and these only around a
point of the singular set. -/
theorem chart_eq_iff {p q q' : ℂ × ℂ} : chart p q = chart p q' ↔
    q.1 = q'.1 ∧ (q.2 = q'.2 ∨ proj p ∈ surface ∧ q.2 = -q'.2) := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := proj_eq_iff.1 h
    refine ⟨univBall_injective _ _ (eq_of_mem le_rfl (disc_mem p q).1 (disc_mem p q').1 h1), ?_⟩
    rcases h2 with h2 | h2
    · exact Or.inl (univBall_injective _ _
        (eq_of_mem (radius_le _) (disc_mem p q).2 (disc_mem p q').2 h2))
    · have e := add_eq_of_mem (disc_mem p q').2 (disc_mem p q).2 h2
      refine Or.inr ⟨proj_mem_surface_iff.2 (e ▸ h2), univBall_injective p.2 (radius p.2) ?_⟩
      have e' := congrArg Prod.snd (disc_neg p q')
      exact (eq_sub_of_add_eq' e).trans ((by ring : 2 * p.2 - (disc p q').2 =
        -(disc p q').2 + 2 * p.2).trans e'.symm)
  · rintro ⟨h1, h2 | ⟨hp, h2⟩⟩
    · rw [Prod.ext h1 h2]
    · rw [show q = (q'.1, -q'.2) from Prod.ext h1 h2, chart, disc_neg]
      exact (proj_eq_iff.2 ⟨by simp [negSnd_apply],
        Or.inr (by simpa [negSnd_apply] using proj_mem_surface_iff.1 hp)⟩).symm

/-- A chart meets the singular set only around a point of it, in the first axis. -/
theorem chart_mem_iff {p q : ℂ × ℂ} : chart p q ∈ surface ↔ proj p ∈ surface ∧ q.2 = 0 := by
  rw [chart, proj_mem_surface_iff, proj_mem_surface_iff]
  constructor
  · intro h
    have e := add_eq_of_mem (disc_mem p q).2 (disc_mem p q).2 (by rwa [← two_mul])
    rw [← two_mul] at e
    refine ⟨e ▸ h, univBall_injective p.2 (radius p.2) ?_⟩
    rw [OpenPartialHomeomorph.univBall_apply_zero]
    exact mul_left_cancel₀ two_ne_zero e
  · rintro ⟨h, h0⟩
    rwa [show (disc p q).2 = p.2 by simp [disc, h0]]

/-- **Changes of coordinates.**  Two points of charts over one point of the quotient have
neighbourhoods that a smooth isometry over the quotient identifies. -/
theorem exists_transition {p p' q q' : ℂ × ℂ} (h : chart p q = chart p' q') :
    ∃ U ∈ 𝓝 q, ∃ φ : ℂ × ℂ → ℂ × ℂ, ∃ φ' : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ,
      φ q = q' ∧ ContDiffOn ℝ ∞ φ U ∧ ∀ r ∈ U, chart p' (φ r) = chart p r ∧
        HasFDerivAt φ (φ' r) r ∧ ∀ v w, pullMetric (disc p') (φ r) (φ' r v) (φ' r w) =
          pullMetric (disc p) r v w := by
  -- the two points over it differ by an isometry that keeps all orbits
  obtain ⟨A, b, hA, hq, hproj⟩ : ∃ (A : ℂ × ℂ →L[ℝ] ℂ × ℂ) (b : ℂ × ℂ),
      (∀ v w, flatForm (A v) (A w) = flatForm v w) ∧ A (disc p q) + b = disc p' q' ∧
        ∀ r, proj (A r + b) = proj r := by
    obtain ⟨h1, h2 | h2⟩ := proj_eq_iff.1 h
    · exact ⟨.id ℝ _, disc p' q' - disc p q, fun v w => rfl, by simp, fun r =>
        (proj_eq_iff.2 ⟨by simpa using h1, Or.inl (by simpa using h2)⟩).symm⟩
    · exact ⟨negSnd, ((disc p' q').1 - (disc p q).1, (disc p' q').2 + (disc p q).2),
        flatForm_negSnd, by ext <;> simp [negSnd_apply],
        fun r => (proj_eq_iff.2 ⟨by simpa [negSnd_apply] using h1,
          Or.inr (by simpa [negSnd_apply] using h2)⟩).symm⟩
  obtain ⟨U, hU, φ, φ', h0, hφ, hr⟩ := exists_flat_transition (contDiff_disc p) (contDiff_disc p')
    (isOpen_discs p') (contDiffOn_undisc p') (disc_mem p') (undisc_disc p')
    (fun _ => disc_undisc) hA hq
  exact ⟨U, hU, φ, φ', h0, hφ, fun r hrU =>
    ⟨(congrArg proj (hr r hrU).1).trans (hproj _), (hr r hrU).2⟩⟩

end ComplementaryLemmas.Pillow
