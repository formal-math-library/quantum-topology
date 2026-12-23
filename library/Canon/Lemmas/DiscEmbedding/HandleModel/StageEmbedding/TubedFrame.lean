import Canon.Lemmas.DiscEmbedding.Grope.StageChart
import Canon.Lemmas.DiscEmbedding.Grope.StoreyCollar
import Canon.Lemmas.DiscEmbedding.HandleModel.StageEmbedding.Collisions
import Canon.Lemmas.DiscEmbedding.HandleModel.StageEmbedding.Frame
import Canon.Lemmas.DiscEmbedding.HandleModel.StageEmbedding.TubedProfile

/-!
# The frame of a tubed stage

A stage of tubed discs whose tori are parallels of the first sheets a little beyond their tubes
has a product neighbourhood: the coordinates of the disc, moved off the feet of the tubes, those
of the tubes, moved off their ends, and those of the tori agree at the corners.  So it is a frame,
with the sockets of the tori as its crossing circles.

## Main results

* `DiscEmbedding.StageEmbedding.exists_tubedFrame`: the frame.
-/

open Set Metric Function Filter Complex
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace DiscEmbedding.StageEmbedding

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {J : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {ι : Type*} {n : ℕ}

/-- The bases of the pieces of a stage: the disc, a tube, a torus cut to a square. -/
def tubedBase (T : TubedDiscs J M ι) (k : ι) : Option (Fin n × Bool) → Set (ℂ × ℝ)
  | none => T.kept k ×ˢ {0}
  | some (_, false) => T.tubeDomain
  | some (_, true) => T.squareAbout 0 ×ˢ {0}

/-- The thickened pieces of a stage. -/
def tubedPiece (T : TubedDiscs J M ι) (k : ι) (q : Fin n → {pq // pq ∈ T.pairs}) (d : ℝ) :
    Option (Fin n × Bool) → (ℂ × ℝ) × ℂ → M
  | none => fun z =>
      T.toFun k (multiShift (fun i => (q i).1.1.2) T.tubeRadius d z.2.re z.1.1, z.2)
  | some (j, false) => fun z => T.toFun k ((q j).1.1.2 + radialShift T.tubeRadius d z.2.re z.1.1,
      ((z.1.2 + z.2.re * (1 - 2 * z.1.2 / T.height) : ℝ) : ℂ) + z.2.im * I)
  | some (j, true) => fun z =>
      T.torus (q j).1 (radialShift T.tubeRadius d z.2.re z.1.1, -conj z.2)

/-- A socket read on its torus. -/
def socketBase (s : Bool) (z : ℂ) : ℂ :=
  (1 + I) / 2 + (if s then 1 else I) *
    (z.re + OpenPartialHomeomorph.univBall (0 : ℝ) (1 / 4) z.im * I)

theorem quarter_lt_norm_socketBase_sub (s : Bool) (z : ℂ) {l : ℂ} (hl : l ∈ gaussLattice) :
    1 / 4 < ‖socketBase s z - l‖ := by
  obtain ⟨⟨m, hm⟩, n, hn⟩ := mem_gaussLattice.1 hl
  have h2 : ∀ j : ℤ, 1 / 2 ≤ |(1 / 2 : ℝ) - j| := fun j => by
    rcases le_or_gt j 0 with h0 | h0
    · have : (j : ℝ) ≤ 0 := by exact_mod_cast h0
      rw [abs_of_nonneg (by linarith)]; linarith
    · have : (1 : ℝ) ≤ j := by exact_mod_cast h0
      rw [abs_of_nonpos (by linarith)]; linarith
  have hg := abs_univBall_quarter_lt z.im
  set g := OpenPartialHomeomorph.univBall (0 : ℝ) (1 / 4) z.im
  cases s
  · have := Complex.abs_re_le_norm (socketBase false z - l)
    rw [show (socketBase false z - l).re = ((1 : ℝ) / 2 - m) - g by
      simp [socketBase, hm, g]; ring] at this
    linarith [abs_sub_abs_le_abs_sub ((1 : ℝ) / 2 - m) g, h2 m]
  · have := Complex.abs_im_le_norm (socketBase true z - l)
    rw [show (socketBase true z - l).im = ((1 : ℝ) / 2 - n) + g by
      simp [socketBase, hn, g]; ring] at this
    have h3 := abs_sub_abs_le_abs_sub ((1 : ℝ) / 2 - n) (-g)
    rw [abs_neg, sub_neg_eq_add] at h3
    linarith [h2 n]

variable {T : TubedDiscs J M ι} {k : ι} {q : Fin n → {pq // pq ∈ T.pairs}} {d r : ℝ}

/-- The thickness of the pieces is small enough. -/
structure IsThin (T : TubedDiscs J M ι) (d r : ℝ) : Prop where
  pos : 0 < r
  lt_width : r < d
  lt_tube : r < T.tubeRadius
  two_lt : 2 * r < T.height
  height : 3 * r + T.height < T.radius
  width : T.tubeRadius + d + 2 * r < T.radius
  quarter : T.tubeRadius + d ≤ 1 / 4
  norm_lt : r < 1

theorem IsThin.width_pos (h : IsThin T d r) : 0 < d := h.pos.trans h.lt_width

theorem IsThin.abs_re_le (_h : IsThin T d r) {v : ℂ} (hv : ‖v‖ ≤ r) : |v.re| ≤ r :=
  (abs_re_le_norm v).trans hv

theorem sep_centre (hq : ∀ j, (q j).1.1.1 = k) (hqi : Injective q) :
    ∀ a b, a ≠ b → 2 * T.radius < ‖(q a).1.1.2 - (q b).1.1.2‖ := fun a b hab =>
  (T.separated _ (q a).2 _ (q b).2).1 ((hq a).trans (hq b).symm) fun he =>
    hab (hqi (Subtype.ext he))

theorem norm_tubeFibre_le (hd : IsThin T d r) {t : ℝ} (ht : t ∈ Icc 0 T.height) {v : ℂ}
    (hv : ‖v‖ ≤ r) :
    ‖((t + v.re * (1 - 2 * t / T.height) : ℝ) : ℂ) + v.im * I‖ ≤ 3 * r + T.height := by
  have h0 := T.height_pos.1
  rw [show ((t + v.re * (1 - 2 * t / T.height) : ℝ) : ℂ) + v.im * I =
    v + ((t * (1 - 2 * v.re / T.height) : ℝ) : ℂ) from
      Complex.ext (by simp; ring) (by simp)]
  refine (norm_add_le _ _).trans ?_
  rw [norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg ht.1]
  have h1 : |1 - 2 * v.re / T.height| ≤ 1 + 2 * r / T.height := by
    refine (abs_sub _ _).trans ?_
    rw [abs_one, abs_div, abs_mul, abs_two, abs_of_pos h0]
    gcongr
    exact hd.abs_re_le hv
  calc ‖v‖ + t * |1 - 2 * v.re / T.height| ≤ r + T.height * (1 + 2 * r / T.height) :=
        add_le_add hv (mul_le_mul ht.2 h1 (abs_nonneg _) h0.le)
    _ = 3 * r + T.height := by field_simp; ring

theorem continuousOn_tubedPiece (hq : ∀ j, (q j).1.1.1 = k) (hqi : Injective q)
    (hd : IsThin T d r) :
    ∀ i, ContinuousOn (tubedPiece T k q d i) (tubedBase T k i ×ˢ closedBall 0 r) := by
  have hre : Continuous fun z : (ℂ × ℝ) × ℂ => z.2.re := continuous_re.comp continuous_snd
  have h1 : Continuous fun z : (ℂ × ℝ) × ℂ => (z.2.re, z.1.1) :=
    hre.prodMk (continuous_fst.comp continuous_fst)
  have hpush : Continuous fun z : (ℂ × ℝ) × ℂ => radialShift T.tubeRadius d z.2.re z.1.1 :=
    (continuous_radialShift T.tubeRadius_pos.1 d).comp h1
  have hR : T.tubeRadius + d ≤ T.radius := by linarith [hd.width, hd.pos]
  rintro (_ | ⟨j, _ | _⟩)
  · refine (T.continuousOn_toFun k).comp ((((continuous_multiShift _ T.tubeRadius_pos.1 d).comp
      h1).prodMk continuous_snd).continuousOn) fun z ⟨⟨hx, _⟩, hv⟩ => ⟨?_, ?_⟩ <;>
      rw [mem_closedBall_zero_iff] at hv <;> rw [mem_ball_zero_iff]
    · have h2 := norm_multiShift_sub_le hd.width_pos T.tubeRadius_pos.1 hR (sep_centre hq hqi)
        (fun a => hx.2 _ (q a).2 (hq a)) z.2.re
      linarith [norm_le_norm_add_norm_sub' (multiShift (fun i => (q i).1.1.2) T.tubeRadius d z.2.re
        z.1.1) z.1.1, hx.1, hd.abs_re_le hv, hd.norm_lt, norm_sub_rev z.1.1
          (multiShift (fun i => (q i).1.1.2) T.tubeRadius d z.2.re z.1.1)]
    · show ‖z.2‖ < T.radius
      linarith [hd.height, hd.pos, T.height_pos.1]
  · refine (T.continuousOn_toFun k).comp ((continuous_const.add hpush).prodMk
      ((continuous_ofReal.comp ((continuous_snd.comp continuous_fst).add
        (hre.mul (by fun_prop)))).add ((continuous_ofReal.comp (continuous_im.comp
          continuous_snd)).mul continuous_const))).continuousOn fun z ⟨⟨ha, ht⟩, hv⟩ => ?_
    rw [mem_closedBall_zero_iff] at hv
    rw [mem_sphere_zero_iff_norm] at ha
    have hT := hd.abs_re_le hv
    refine ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff]
      show ‖(q j).1.1.2 + radialShift T.tubeRadius d z.2.re z.1.1‖ < 2
      linarith [norm_add_le (q j).1.1.2 (radialShift T.tubeRadius d z.2.re z.1.1),
        norm_le_norm_add_norm_sub' (radialShift T.tubeRadius d z.2.re z.1.1) z.1.1,
        norm_radialShift_sub_le hd.width_pos T.tubeRadius_pos.1 ha.ge z.2.re,
        norm_sub_rev z.1.1 (radialShift T.tubeRadius d z.2.re z.1.1),
        (T.norm_pairs _ (q j).2).1, T.tubeRadius_lt_radius, hd.norm_lt]
    · rw [mem_ball_zero_iff]
      exact (norm_tubeFibre_le hd ht hv).trans_lt hd.height
  · exact ((T.isTube_torus _ (q j).2).contMDiff.continuous.comp (hpush.prodMk
      (continuous_conj.comp continuous_snd).neg)).continuousOn

theorem mem_puncturedPlane_norm {z : ℂ} (hz : z ∈ puncturedPlane T.tubeRadius) :
    T.tubeRadius ≤ ‖z‖ := by
  simpa using hz 0 (zero_mem _)

/-- Two points of the square differing by a period lie on its sides. -/
theorem half_le_norm_of_square {z l : ℂ} (hz : z ∈ T.squareAbout 0)
    (hzl : z + l ∈ T.squareAbout 0) (hl : l ∈ gaussLattice) (hne : l ≠ 0) :
    1 / 2 ≤ ‖z‖ ∧ 1 / 2 ≤ ‖z + l‖ := by
  obtain ⟨h1, h2⟩ : |z.re| ≤ 1 / 2 ∧ |z.im| ≤ 1 / 2 := by simpa using hz.2
  obtain ⟨h3, h4⟩ : |z.re + l.re| ≤ 1 / 2 ∧ |z.im + l.im| ≤ 1 / 2 := by simpa using hzl.2
  have key : ∀ x y : ℝ, |x| ≤ 1 / 2 → |x + y| ≤ 1 / 2 → (∃ m : ℤ, y = m) → y ≠ 0 →
      1 / 2 ≤ |x| ∧ 1 / 2 ≤ |x + y| := by
    rintro x y hx hxy ⟨m, rfl⟩ hm
    have h5 : (1 : ℝ) ≤ |(m : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs (by exact_mod_cast hm)
    have h6 := abs_sub (x + m) x
    rw [add_sub_cancel_left] at h6
    constructor <;> linarith
  obtain ⟨hm, hn⟩ := mem_gaussLattice.1 hl
  by_cases hre : l.re = 0
  · have him : l.im ≠ 0 := fun h => hne (Complex.ext hre h)
    obtain ⟨a, b⟩ := key _ _ h2 h4 hn him
    exact ⟨a.trans (abs_im_le_norm z), b.trans (by simpa using abs_im_le_norm (z + l))⟩
  · obtain ⟨a, b⟩ := key _ _ h1 h3 hm hre
    exact ⟨a.trans (abs_re_le_norm z), b.trans (by simpa using abs_re_le_norm (z + l))⟩

theorem tubedPiece_zero (i : Option (Fin n × Bool)) (a : ℂ × ℝ) :
    tubedPiece T k q d i (a, 0) = match i with
      | none => T.toFun k (a.1, 0)
      | some (j, false) => T.toFun k ((q j).1.1.2 + a.1, (a.2 : ℂ))
      | some (j, true) => T.torus (q j).1 (a.1, 0) := by
  rcases i with _ | ⟨j, _ | _⟩ <;> simp [tubedPiece]

/-- The coincidences of the bases of the pieces: a point with itself, two sides of a square, and
the two ends of a tube. -/
theorem of_tubedBase_eq (hq : ∀ j, (q j).1.1.1 = k) (hqi : Injective q)
    {R : Option (Fin n × Bool) → ℂ × ℝ → Option (Fin n × Bool) → ℂ × ℝ → Prop}
    (hsymm : ∀ i a i' b, R i a i' b → R i' b i a)
    (hdisc : ∀ x ∈ T.kept k, R none (x, 0) none (x, 0))
    (htube : ∀ j, ∀ a ∈ T.tubeDomain, R (some (j, false)) a (some (j, false)) a)
    (htorus : ∀ j, ∀ z ∈ T.squareAbout 0, ∀ l ∈ gaussLattice, z + l ∈ T.squareAbout 0 →
      R (some (j, true)) (z, 0) (some (j, true)) (z + l, 0))
    (hfoot : ∀ j, ∀ a : ℂ, ‖a‖ = T.tubeRadius →
      R none ((q j).1.1.2 + a, 0) (some (j, false)) (a, 0))
    (htop : ∀ j, ∀ a : ℂ, ‖a‖ = T.tubeRadius →
      R (some (j, false)) (a, T.height) (some (j, true)) (a, 0)) :
    ∀ i i', ∀ a ∈ tubedBase T k i, ∀ b ∈ tubedBase T k i',
      tubedPiece T k q d i (a, 0) = tubedPiece T k q d i' (b, 0) → R i a i' b := by
  have hfoot' : ∀ j x, x ∈ T.kept k → ∀ a ∈ T.tubeDomain,
      T.toFun k (x, 0) = T.toFun k ((q j).1.1.2 + a.1, (a.2 : ℂ)) →
      R none (x, 0) (some (j, false)) a := fun j x hx a ha he => by
    obtain ⟨-, h1, h2⟩ := T.eq_of_kept_tube (q j).2 hx (mem_sphere_zero_iff_norm.1 ha.1) ha.2
      (by rw [he, hq j])
    rw [h1, show a = (a.1, 0) from Prod.ext rfl h2]
    exact hfoot j a.1 (mem_sphere_zero_iff_norm.1 ha.1)
  have htop' : ∀ j i, ∀ a ∈ T.tubeDomain, ∀ z ∈ T.squareAbout 0,
      T.toFun k ((q j).1.1.2 + a.1, (a.2 : ℂ)) = T.torus (q i).1 (z, 0) →
      R (some (j, false)) a (some (i, true)) (z, 0) := fun j i a ha z hz he => by
    have hn := mem_sphere_zero_iff_norm.1 ha.1
    obtain ⟨h1, h2, l, hl, hzl⟩ := T.torus_mem_tube _ (q i).2 _ (q j).2 z a.1 a.2 ha.2 hn.le
      (by rw [← he, hq j])
    obtain rfl : i = j := hqi (Subtype.ext h1)
    have hq' : T.tubeRadius < 1 / 4 := T.tubeRadius_pos.2.2
    have hl0 : l = 0 := by
      by_contra hne
      obtain ⟨⟨m, hm⟩, m', hm'⟩ := mem_gaussLattice.1 hl
      have h3 : |l.re| < 1 ∧ |l.im| < 1 := by
        rw [show l = z - a.1 by rw [← hzl, sub_sub_cancel]]
        have h4 : |z.re| ≤ 1 / 2 ∧ |z.im| ≤ 1 / 2 := by simpa using hz.2
        exact ⟨(abs_sub _ _).trans_lt (by linarith [abs_re_le_norm a.1, h4.1]),
          (abs_sub _ _).trans_lt (by linarith [abs_im_le_norm a.1, h4.2])⟩
      rw [hm, hm', ← Int.cast_abs, ← Int.cast_abs] at h3
      have hm0 : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h3.1)
      have hm0' : m' = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h3.2)
      exact hne (Complex.ext (by simp [hm, hm0]) (by simp [hm', hm0']))
    rw [hl0, sub_zero] at hzl
    rw [hzl, show a = (a.1, T.height) from Prod.ext rfl h2]
    exact htop i a.1 hn
  rintro (_ | ⟨j, _ | _⟩) (_ | ⟨i, _ | _⟩) ⟨a, t⟩ ha ⟨b, u⟩ hb he <;>
    simp only [tubedPiece_zero] at he
  · obtain ⟨ha, rfl : t = 0⟩ := ha
    obtain ⟨hb, rfl : u = 0⟩ := hb
    obtain rfl := (T.eq_of_kept ha hb he).2
    exact hdisc a ha
  · obtain ⟨ha, rfl : t = 0⟩ := ha
    exact hfoot' i a ha _ hb he
  · exact absurd he (T.kept_ne_punctured (q i).2 ha.1 hb.1.1)
  · obtain ⟨hb, rfl : u = 0⟩ := hb
    exact hsymm _ _ _ _ (hfoot' j b hb _ ha he.symm)
  · have hji : q j = q i := Subtype.ext (T.eq_of_mem_tube_or_punctured (q j).2 (q i).2
      (Or.inl ⟨(a, t), ha, rfl⟩)
      (Or.inl ⟨(b, u), hb, by show T.toFun _ _ = T.toFun _ _; rw [hq i, hq j]; exact he.symm⟩))
    obtain rfl := hqi hji
    have := T.injOn_tubePoint (q j).2 ha hb
      (by simp only [TubedDiscs.tubePoint, hq j]; exact he)
    rw [← this]
    exact htube j _ ha
  · obtain ⟨hb, rfl : u = 0⟩ := hb
    exact htop' j i _ ha b hb he
  · exact absurd he.symm (T.kept_ne_punctured (q j).2 hb.1 ha.1.1)
  · obtain ⟨ha, rfl : t = 0⟩ := ha
    exact hsymm _ _ _ _ (htop' i j _ hb a ha he.symm)
  · obtain ⟨ha, rfl : t = 0⟩ := ha
    obtain ⟨hb, rfl : u = 0⟩ := hb
    obtain rfl : j = i := by
      by_contra hne
      exact T.torus_disjoint _ (q j).2 _ (q i).2 (fun h => hne (hqi (Subtype.ext h))) _ _ he
    obtain ⟨-, hl⟩ := ((T.isTube_torus _ (q j).2).eq_iff _ _).1 he
    have := htorus j a ha (b - a) hl (by rwa [add_sub_cancel])
    rwa [add_sub_cancel] at this

variable [IsManifold J ∞ M]

/-- Two readings in a disc are equal near a point at which they are. -/
theorem eventually_toFun_eq (T : TubedDiscs J M ι) (k : ι) {p : ℂ × ℂ}
    (hp : p ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) T.radius) {X : Type*} [TopologicalSpace X]
    {x₀ : X} {u v : X → ℂ × ℂ} (hu : Continuous u) (hv : Continuous v) (hu₀ : u x₀ = p)
    (hv₀ : v x₀ = p) : ∀ᶠ x in 𝓝 x₀, T.toFun k (u x) = T.toFun k (v x) → u x = v x := by
  simpa using eventually_eq_of_regular (isOpen_ball.prod isOpen_ball) (T.contMDiffOn k) hp
    (T.bijective_mfderiv k p hp) (T.mem_interior k p hp) (s := univ)
    hu.continuousWithinAt hv.continuousWithinAt hu₀ hv₀

omit [IsManifold J ∞ M] in
theorem tubedPiece_seam (hq : ∀ j, (q j).1.1.1 = k) (hqi : Injective q) (hd : IsThin T d r)
    (hthick : ∀ j, ∀ a b : ℂ, ‖a‖ ≤ T.tubeRadius + 2 * r → ‖b‖ ≤ r →
      T.torus (q j).1 (a, b) = T.toFun k ((q j).1.1.2 + a, T.height + b)) :
    ∀ i i', ∀ a ∈ tubedBase T k i, ∀ b ∈ tubedBase T k i',
      tubedPiece T k q d i (a, 0) = tubedPiece T k q d i' (b, 0) →
      ∀ v : ℂ, ‖v‖ ≤ r → tubedPiece T k q d i (a, v) = tubedPiece T k q d i' (b, v) := by
  have hr0 := T.tubeRadius_pos.1
  refine of_tubedBase_eq hq hqi (fun i a i' b h v hv => (h v hv).symm) (fun x _ v _ => rfl)
    (fun j a _ v _ => rfl) (fun j z hz l hl hzl v _ => ?_) (fun j a ha v hv => ?_)
    (fun j a ha v hv => ?_)
  · rcases eq_or_ne l 0 with rfl | hne
    · rw [add_zero]
    obtain ⟨h1, h2⟩ := half_le_norm_of_square hz hzl hl hne
    show T.torus _ (radialShift T.tubeRadius d v.re z, -conj v) =
      T.torus _ (radialShift T.tubeRadius d v.re (z + l), -conj v)
    rw [radialShift_of_le hd.width_pos (by linarith [hd.quarter]),
      radialShift_of_le hd.width_pos (by linarith [hd.quarter]),
      (T.isTube_torus _ (q j).2).apply_add hl]
  · show T.toFun k (multiShift (fun i => (q i).1.1.2) T.tubeRadius d v.re ((q j).1.1.2 + a), v) = _
    rw [multiShift_of_lt hd.width_pos (R := T.radius) (by linarith [hd.width, hd.pos])
      (sep_centre hq hqi) (j := j) (by simpa [ha] using T.tubeRadius_lt_radius)]
    simp [tubedPiece, re_add_im]
  · show T.toFun k _ = T.torus _ (radialShift T.tubeRadius d v.re a, -conj v)
    rw [hthick j _ _ ?_ (by simpa using hv)]
    · refine congrArg (T.toFun k) (Prod.ext rfl (Complex.ext ?_ ?_)) <;>
        (simp [T.height_pos.1.ne']; try ring)
    · linarith [norm_le_norm_add_norm_sub' (radialShift T.tubeRadius d v.re a) a, hd.abs_re_le hv,
        norm_radialShift_sub_le hd.width_pos hr0 ha.ge v.re, hd.pos,
        norm_sub_rev a (radialShift T.tubeRadius d v.re a)]

theorem eventually_tubedPiece_injective (hq : ∀ j, (q j).1.1.1 = k) (hqi : Injective q)
    (hd : IsThin T d r)
    (hthick : ∀ j, ∀ a b : ℂ, ‖a‖ ≤ T.tubeRadius + 2 * r → ‖b‖ ≤ r →
      T.torus (q j).1 (a, b) = T.toFun k ((q j).1.1.2 + a, T.height + b)) :
    ∀ i i', ∀ a ∈ tubedBase T k i, ∀ b ∈ tubedBase T k i',
      tubedPiece T k q d i (a, 0) = tubedPiece T k q d i' (b, 0) →
      ∀ᶠ z in 𝓝 ((a, (0 : ℂ)), (b, (0 : ℂ))), z.1.1 ∈ tubedBase T k i →
        z.2.1 ∈ tubedBase T k i' → tubedPiece T k q d i z.1 = tubedPiece T k q d i' z.2 →
        tubedPiece T k q d i (z.1.1, 0) = tubedPiece T k q d i' (z.2.1, 0) ∧ z.1.2 = z.2.2 := by
  have hr0 := T.tubeRadius_pos.1
  have hwd := hd.width_pos
  have hh := T.height_pos.1
  have hR : T.tubeRadius + d ≤ T.radius := by linarith [hd.width, hd.pos]
  have hsmall : ∀ p₀ : ((ℂ × ℝ) × ℂ) × (ℂ × ℝ) × ℂ, p₀.1.2 = 0 → p₀.2.2 = 0 →
      ∀ᶠ z in 𝓝 p₀, |z.1.2.re| < r ∧ |z.2.2.re| < r ∧ ‖z.1.2‖ ≤ r ∧ ‖z.2.2‖ ≤ r := by
    intro p₀ h1 h2
    filter_upwards [(continuous_norm.comp (continuous_snd.comp continuous_fst)).continuousAt
        |>.eventually_lt_const (show ‖p₀.1.2‖ < r by simpa [h1] using hd.pos),
      (continuous_norm.comp (continuous_snd.comp continuous_snd)).continuousAt
        |>.eventually_lt_const (show ‖p₀.2.2‖ < r by simpa [h2] using hd.pos)] with z e1 e2
    exact ⟨(abs_re_le_norm _).trans_lt e1, (abs_re_le_norm _).trans_lt e2, e1.le, e2.le⟩
  have hbound : ∀ {T' : ℝ}, |T'| < r → |T'| < d ∧ |T'| < T.tubeRadius ∧ 2 * T' < T.height :=
    fun {T'} h => ⟨h.trans hd.lt_width, h.trans hd.lt_tube,
      by linarith [le_abs_self T', hd.two_lt]⟩
  have hu : ∀ c : ℂ × ℝ → ℂ, Continuous c → Continuous fun z : (ℂ × ℝ) × ℂ =>
      radialShift T.tubeRadius d z.2.re (c z.1) := fun c hc =>
    (continuous_radialShift hr0 d).comp
      ((continuous_re.comp continuous_snd).prodMk (hc.comp continuous_fst))
  have hfib : Continuous fun z : (ℂ × ℝ) × ℂ =>
      ((z.1.2 + z.2.re * (1 - 2 * z.1.2 / T.height) : ℝ) : ℂ) + z.2.im * I := by fun_prop
  refine of_tubedBase_eq hq hqi ?_ (fun x hx => ?_) (fun j a ha => ?_)
    (fun j z hz l hl hzl => ?_) (fun j a ha => ?_) (fun j a ha => ?_)
  · intro i a i' b h
    filter_upwards [(continuous_swap.tendsto ((b, (0 : ℂ)), (a, (0 : ℂ)))).eventually h]
      with z hz h1 h2 he
    obtain ⟨e1, e2⟩ := hz h2 h1 he.symm
    exact ⟨e1.symm, e2.symm⟩
  · -- the disc
    let u : (ℂ × ℝ) × ℂ → ℂ × ℂ := fun z =>
      (multiShift (fun i => (q i).1.1.2) T.tubeRadius d z.2.re z.1.1, z.2)
    have huc : Continuous u := ((continuous_multiShift _ hr0 d).comp ((continuous_re.comp
      continuous_snd).prodMk (continuous_fst.comp continuous_fst))).prodMk continuous_snd
    filter_upwards [eventually_toFun_eq T k (p := (x, 0))
        (T.mk_mem_domain (T.kept_subset_closedBall k hx) (by simpa using T.radius_pos))
        (x₀ := (((x, (0 : ℝ)), (0 : ℂ)), ((x, (0 : ℝ)), (0 : ℂ)))) (huc.comp continuous_fst)
        (huc.comp continuous_snd) (by simp [u]) (by simp [u]),
      hsmall _ rfl rfl] with z hz ⟨hT, _, _, _⟩ ⟨h1, _⟩ ⟨h2, _⟩ he
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (hz he)
    simp only [comp_apply, u] at e1 e2
    rw [← e2] at e1
    obtain ⟨ht1, ht2, -⟩ := hbound hT
    have hx' := multiShift_injective hwd hr0 (R := T.radius)
      (by linarith [hd.width]) ht1 ht2 (sep_centre hq hqi)
      (fun i => h1.2 _ (q i).2 (hq i)) (fun i => h2.2 _ (q i).2 (hq i)) e1
    exact ⟨by simp [tubedPiece, hx'], e2⟩
  · -- a tube
    let u : (ℂ × ℝ) × ℂ → ℂ × ℂ := fun z =>
      ((q j).1.1.2 + radialShift T.tubeRadius d z.2.re z.1.1,
        ((z.1.2 + z.2.re * (1 - 2 * z.1.2 / T.height) : ℝ) : ℂ) + z.2.im * I)
    have huc : Continuous u := (continuous_const.add (hu _ continuous_fst)).prodMk hfib
    have hn := mem_sphere_zero_iff_norm.1 ha.1
    filter_upwards [eventually_toFun_eq T k (p := ((q j).1.1.2 + a.1, (a.2 : ℂ)))
        (T.mk_mem_domain (PlumbedDiscs.add_mem_closedBall_fst (q j).2
          (hn.trans_lt T.tubeRadius_lt_radius)) (T.norm_ofReal_lt_radius ha.2))
        (x₀ := ((a, (0 : ℂ)), (a, (0 : ℂ)))) (huc.comp continuous_fst)
        (huc.comp continuous_snd) (by simp [u]) (by simp [u]),
      hsmall _ rfl rfl] with z hz ⟨hT, hT', _, _⟩ h1 h2 he
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (hz he)
    simp only [comp_apply, u, add_right_inj] at e1 e2
    have e3 : z.1.1.2 + z.1.2.re * (1 - 2 * z.1.1.2 / T.height) =
        z.2.1.2 + z.2.2.re * (1 - 2 * z.2.1.2 / T.height) := by simpa using congrArg Complex.re e2
    have e4 : z.1.2.im = z.2.2.im := by simpa using congrArg Complex.im e2
    obtain ⟨ht1, ht2, ht3⟩ := hbound hT
    obtain ⟨ht1', ht2', -⟩ := hbound hT'
    have n1 := mem_sphere_zero_iff_norm.1 h1.1
    have n2 := mem_sphere_zero_iff_norm.1 h2.1
    have hTT : z.1.2.re = z.2.2.re := by
      have := congrArg norm e1
      rw [norm_radialShift hwd ht1 ht2 n1.ge, norm_radialShift hwd ht1' ht2' n2.ge, n1, n2,
        shiftProfile_self] at this
      linarith
    rw [← hTT] at e1 e3
    have hab := radialShift_injective hwd ht1 ht2 n1.ge n2.ge e1
    have htt : z.1.1.2 = z.2.1.2 := by
      have h3 : (z.1.1.2 - z.2.1.2) * (1 - 2 * z.1.2.re / T.height) = 0 := by
        linear_combination e3
      exact sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_right
        (sub_pos.2 ((div_lt_one hh).2 ht3)).ne')
    exact ⟨by rw [show z.1.1 = z.2.1 from Prod.ext hab htt], Complex.ext hTT e4⟩
  · -- a torus
    have hcont : Continuous fun w : ((ℂ × ℝ) × ℂ) × (ℂ × ℝ) × ℂ =>
        ‖radialShift T.tubeRadius d w.2.2.re w.2.1.1 - radialShift T.tubeRadius d w.1.2.re w.1.1.1
          - l‖ := (((hu _ continuous_fst).comp continuous_snd).sub
            ((hu _ continuous_fst).comp continuous_fst) |>.sub continuous_const).norm
    have hfar : ∀ᶠ w in 𝓝 ((((z, (0 : ℝ))), (0 : ℂ)), ((z + l, (0 : ℝ)), (0 : ℂ))), l ≠ 0 →
        T.tubeRadius + d ≤ ‖w.1.1.1‖ ∧ T.tubeRadius + d ≤ ‖w.2.1.1‖ := by
      rcases eq_or_ne l 0 with rfl | hne
      · exact .of_forall fun w h => absurd rfl h
      obtain ⟨hz1, hz2⟩ := half_le_norm_of_square hz hzl hl hne
      filter_upwards [(continuous_fst.comp (continuous_fst.comp continuous_fst)).norm.continuousAt
          |>.eventually_const_lt (show (1 : ℝ) / 4 < ‖((((z, (0 : ℝ))), (0 : ℂ)),
            ((z + l, (0 : ℝ)), (0 : ℂ))).1.1.1‖ by dsimp; linarith),
        (continuous_fst.comp (continuous_fst.comp continuous_snd)).norm.continuousAt
          |>.eventually_const_lt (show (1 : ℝ) / 4 < ‖((((z, (0 : ℝ))), (0 : ℂ)),
            ((z + l, (0 : ℝ)), (0 : ℂ))).2.1.1‖ by dsimp; linarith)] with w w1 w2 _
      exact ⟨hd.quarter.trans w1.le, hd.quarter.trans w2.le⟩
    filter_upwards [hcont.continuousAt.eventually_lt_const (show _ < (1 : ℝ) by simp),
      hfar, hsmall _ rfl rfl] with w hclose hw ⟨hT, _, _, _⟩ h1 h2 he
    obtain ⟨ev, el⟩ := ((T.isTube_torus _ (q j).2).eq_iff _ _).1 he
    have hv : w.1.2 = w.2.2 := (starRingEnd ℂ).injective (neg_injective ev)
    have hl' : radialShift T.tubeRadius d w.2.2.re w.2.1.1 -
        radialShift T.tubeRadius d w.1.2.re w.1.1.1 = l := by
      by_contra hne'
      have h0 := one_le_norm_of_mem_gaussLattice (sub_mem el hl) (sub_ne_zero.2 hne')
      exact h0.not_gt hclose
    refine ⟨?_, hv⟩
    rw [← hv] at hl'
    simp only [tubedPiece_zero]
    rcases eq_or_ne l 0 with rfl | hne
    · obtain ⟨ht1, ht2, -⟩ := hbound hT
      rw [radialShift_injective hwd ht1 ht2 (mem_puncturedPlane_norm h2.1.1)
        (mem_puncturedPlane_norm h1.1.1) (sub_eq_zero.1 hl')]
    · obtain ⟨w1, w2⟩ := hw hne
      rw [radialShift_of_le hwd w2, radialShift_of_le hwd w1] at hl'
      rw [show w.2.1.1 = w.1.1.1 + l by rw [← hl', add_sub_cancel],
        (T.isTube_torus _ (q j).2).apply_add hl]
  · -- a foot
    let u₁ : (ℂ × ℝ) × ℂ → ℂ × ℂ := fun z =>
      ((q j).1.1.2 + radialShift T.tubeRadius d z.2.re (z.1.1 - (q j).1.1.2), z.2)
    let u₂ : (ℂ × ℝ) × ℂ → ℂ × ℂ := fun z =>
      ((q j).1.1.2 + radialShift T.tubeRadius d z.2.re z.1.1,
        ((z.1.2 + z.2.re * (1 - 2 * z.1.2 / T.height) : ℝ) : ℂ) + z.2.im * I)
    have hu₁ : Continuous u₁ :=
      (continuous_const.add (hu (fun a => a.1 - (q j).1.1.2) (by fun_prop))).prodMk continuous_snd
    have hu₂ : Continuous u₂ := (continuous_const.add (hu _ continuous_fst)).prodMk hfib
    filter_upwards [eventually_toFun_eq T k (p := ((q j).1.1.2 + a, 0))
        (T.mk_mem_domain (PlumbedDiscs.add_mem_closedBall_fst (q j).2
          (ha.trans_lt T.tubeRadius_lt_radius)) (by simpa using T.radius_pos))
        (x₀ := ((((q j).1.1.2 + a, (0 : ℝ)), (0 : ℂ)), ((a, (0 : ℝ)), (0 : ℂ))))
        (hu₁.comp continuous_fst) (hu₂.comp continuous_snd) (by simp [u₁]) (by simp [u₂]),
      (((continuous_fst.comp (continuous_fst.comp continuous_fst)).sub continuous_const).norm
        (E := ℂ)).continuousAt.eventually_lt_const (show ‖((((q j).1.1.2 + a, (0 : ℝ)), (0 : ℂ)),
          ((a, (0 : ℝ)), (0 : ℂ))).1.1.1 - (q j).1.1.2‖ < T.radius by
            simpa [ha] using T.tubeRadius_lt_radius),
      hsmall _ rfl rfl] with z hz hxr ⟨hT, hT', _, _⟩ ⟨h1, _⟩ h2 he
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (hz (by
      simp only [comp_apply, u₁, u₂]
      rw [← multiShift_of_lt hwd (p := fun i => (q i).1.1.2) hR (sep_centre hq hqi)
        (show ‖z.1.1.1 - (q j).1.1.2‖ < T.radius from hxr)]
      exact he))
    simp only [comp_apply, u₁, u₂, add_right_inj] at e1 e2
    have e3 : z.1.2.re = z.2.1.2 + z.2.2.re * (1 - 2 * z.2.1.2 / T.height) := by
      simpa using congrArg Complex.re e2
    have e4 : z.1.2.im = z.2.2.im := by simpa using congrArg Complex.im e2
    obtain ⟨ht1, ht2, -⟩ := hbound hT
    obtain ⟨-, ht2', ht3⟩ := hbound hT'
    obtain ⟨hab, ht0, hTT⟩ := corner_eq hwd ht1 ht2 ht2' hh ht3 h2.2.1
      (h1.2 _ (q j).2 (hq j)) (mem_sphere_zero_iff_norm.1 h2.1) e1 e3
    refine ⟨?_, Complex.ext hTT e4⟩
    simp [tubedPiece, ← hab, ht0]
  · -- a top
    let u₁ : (ℂ × ℝ) × ℂ → ℂ × ℂ := fun z =>
      ((q j).1.1.2 + radialShift T.tubeRadius d z.2.re z.1.1,
        ((z.1.2 + z.2.re * (1 - 2 * z.1.2 / T.height) : ℝ) : ℂ) + z.2.im * I)
    let u₂ : (ℂ × ℝ) × ℂ → ℂ × ℂ := fun z =>
      ((q j).1.1.2 + radialShift T.tubeRadius d z.2.re z.1.1, (T.height : ℂ) + -conj z.2)
    have hu₁ : Continuous u₁ := (continuous_const.add (hu _ continuous_fst)).prodMk hfib
    have hu₂ : Continuous u₂ := (continuous_const.add (hu _ continuous_fst)).prodMk
      (continuous_const.add (continuous_conj.comp continuous_snd).neg)
    filter_upwards [eventually_toFun_eq T k (p := ((q j).1.1.2 + a, (T.height : ℂ)))
        (T.mk_mem_domain (PlumbedDiscs.add_mem_closedBall_fst (q j).2
          (ha.trans_lt T.tubeRadius_lt_radius))
          (T.norm_ofReal_lt_radius (right_mem_Icc.2 hh.le)))
        (x₀ := (((a, T.height), (0 : ℂ)), ((a, (0 : ℝ)), (0 : ℂ))))
        (hu₁.comp continuous_fst) (hu₂.comp continuous_snd) (by simp [u₁]) (by simp [u₂]),
      (((hu _ continuous_fst).comp continuous_snd).norm.tendsto
        (((a, T.height), (0 : ℂ)), ((a, (0 : ℝ)), (0 : ℂ)))).eventually_lt_const
        (show _ < T.tubeRadius + 2 * r by simp [ha, hd.pos]),
      hsmall _ rfl rfl] with z hz hnorm ⟨hT, hT', _, hw⟩ h1 ⟨h2, _⟩ he
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (hz (by
      simp only [comp_apply, u₁, u₂]
      rw [← hthick j _ _ (show ‖radialShift T.tubeRadius d z.2.2.re z.2.1.1‖ ≤ _ from hnorm.le)
        (show ‖-conj z.2.2‖ ≤ r by simpa using hw)]
      exact he))
    simp only [comp_apply, u₁, u₂, add_right_inj] at e1 e2
    have e3 : z.1.1.2 + z.1.2.re * (1 - 2 * z.1.1.2 / T.height) = T.height - z.2.2.re := by
      simpa [sub_eq_add_neg] using congrArg Complex.re e2
    have e4 : z.1.2.im = z.2.2.im := by simpa using congrArg Complex.im e2
    obtain ⟨-, ht2, ht3⟩ := hbound hT
    obtain ⟨ht1', ht2', -⟩ := hbound hT'
    obtain ⟨hab, ht0, hTT⟩ := corner_eq hwd ht1' ht2' ht2 hh ht3
      (sub_nonneg.2 h1.2.2) (mem_puncturedPlane_norm h2.1)
      (mem_sphere_zero_iff_norm.1 h1.1) e1.symm
      (by
        have : (T.height - z.1.1.2) + z.1.2.re * (1 - 2 * (T.height - z.1.1.2) / T.height) =
            T.height - (z.1.1.2 + z.1.2.re * (1 - 2 * z.1.1.2 / T.height)) := by field_simp; ring
        linarith)
    refine ⟨?_, Complex.ext hTT.symm e4⟩
    simp only [tubedPiece_zero]
    rw [show z.1.1.2 = T.height by linarith, hab, hthick j _ 0
      (by linarith [mem_sphere_zero_iff_norm.1 h1.1, hd.pos]) (by simpa using hd.pos.le), add_zero]

omit [IsManifold J ∞ M] in
/-- The bases of the pieces make the stage. -/
theorem iUnion_tubedBase (hq : ∀ j, (q j).1.1.1 = k)
    (hall : ∀ pq ∈ T.pairs, pq.1.1 = k → ∃ j, (q j).1 = pq) :
    (⋃ i, (fun a => tubedPiece T k q d i (a, 0)) '' tubedBase T k i) = T.stage k := by
  ext y
  rw [T.mem_stage_iff]
  simp only [mem_iUnion, mem_image, tubedPiece_zero]
  constructor
  · rintro ⟨_ | ⟨j, _ | _⟩, ⟨a, t⟩, ha, rfl⟩
    · exact Or.inl ⟨a, ha.1, rfl⟩
    · exact Or.inr ⟨_, (q j).2, hq j, Or.inl ⟨(a, t), ha, by rw [hq j]⟩⟩
    · exact Or.inr ⟨_, (q j).2, hq j, Or.inr ⟨a, ha.1.1, rfl⟩⟩
  · rintro (⟨x, hx, rfl⟩ | ⟨pq, h, hk, hy⟩)
    · exact ⟨none, (x, 0), ⟨hx, rfl⟩, rfl⟩
    obtain ⟨j, rfl⟩ := hall pq h hk
    rcases hy with ⟨⟨a, t⟩, ha, rfl⟩ | hy
    · exact ⟨some (j, false), (a, t), ha, by rw [hq j]⟩
    · rw [T.punctured_eq (q j).2 0] at hy
      obtain ⟨z, hz, rfl⟩ := hy
      exact ⟨some (j, true), (z, 0), ⟨hz, rfl⟩, rfl⟩

omit [IsManifold J ∞ M] in
/-- The piece at a point of a socket. -/
theorem exists_socketBase_mem (hd : IsThin T d r) (j : Fin n) (s : Bool) (z : ℂ) :
    ∃ w ∈ T.squareAbout 0, ∀ v : ℂ,
      tubedPiece T k q d (some (j, true)) ((w, 0), v) =
        T.torus (q j).1 (socketBase s z, -conj v) := by
  set b := socketBase s z
  set l : ℂ := (_root_.round b.re : ℂ) + (_root_.round b.im : ℂ) * I
  have hl : l ∈ gaussLattice :=
    mem_gaussLattice.2 ⟨⟨_root_.round b.re, by simp [l]⟩, _root_.round b.im, by simp [l]⟩
  have hfar : ∀ m ∈ gaussLattice, 1 / 4 < ‖b - l - m‖ := fun m hm => by
    rw [sub_sub]
    exact quarter_lt_norm_socketBase_sub s z (add_mem hl hm)
  refine ⟨b - l, ⟨fun m hm => (T.tubeRadius_pos.2.2.trans (hfar m hm)).le, ?_, ?_⟩, fun v => ?_⟩
  · simpa [l] using abs_sub_round b.re
  · simpa [l] using abs_sub_round b.im
  · show T.torus _ (radialShift T.tubeRadius d v.re (b - l), -conj v) = _
    rw [radialShift_of_le hd.width_pos (hd.quarter.trans (by simpa using (hfar 0 (zero_mem _)).le))]
    conv_rhs => rw [← sub_add_cancel b l, (T.isTube_torus _ (q j).2).apply_add hl]

omit [IsManifold J ∞ M] in
/-- The sockets of a torus cross once. -/
theorem isCrossing_socket (T : TubedDiscs J M ι) (pq : {pq // pq ∈ T.pairs}) {κ : ℝ} (hκ : 0 < κ) :
    IsCrossing J (fun ε => T.socket (!ε) pq) (fun _ => 0)
      (fun _ => OpenPartialHomeomorph.univBall (0 : ℝ) (1 / 4)) κ where
  isTube ε := T.isTube_socket _ pq
  continuous _ := OpenPartialHomeomorph.continuous_univBall _ _
  strictMono _ := strictMono_univBall_real (r := 1 / 4) (by norm_num)
  pos := hκ
  crossing t u v _ _ _ := by
    simp only [Bool.not_false, Bool.not_true, T.socket_apply, if_true, Bool.false_eq_true, if_false]
    refine congrArg (T.torus pq.1) (Prod.ext ?_ (by simp))
    refine Complex.ext ?_ ?_ <;> simp [-one_div, univBall_quarter_neg]
  meet z z' _ _ he := by
    simp only [Bool.not_false, Bool.not_true, T.socket_apply] at he
    obtain ⟨-, hl⟩ := ((T.isTube_torus _ pq.2).eq_iff _ _).1 he
    obtain ⟨⟨a, ha⟩, b, hb⟩ := mem_gaussLattice.1 hl
    refine ⟨-a, b, ?_, ?_⟩
    · simp [-one_div] at ha
      simp [-one_div]
      linarith
    · simp [-one_div] at hb
      simp [-one_div, univBall_quarter_neg]
      linarith

/-- **The frame of a tubed stage.** -/
theorem exists_tubedFrame [T2Space M] (T : TubedDiscs J M ι) (k : ι)
    (q : Fin n → {pq // pq ∈ T.pairs}) (hq : ∀ j, (q j).1.1.1 = k) (hqi : Injective q)
    (hall : ∀ pq ∈ T.pairs, pq.1.1 = k → ∃ j, (q j).1 = pq) {ρ : ℝ} (hρ : T.tubeRadius < ρ)
    (hthick : ∀ j, ∀ a b : ℂ, ‖a‖ ≤ ρ → ‖b‖ ≤ ρ →
      T.torus (q j).1 (a, b) = T.toFun k ((q j).1.1.2 + a, T.height + b)) :
    ∃ (N : M × ℂ → M) (κ : ℝ), IsStageFrame J (T.toFun k) 1 (fun j ε => T.socket (!ε) (q j))
      (fun _ => 0) (fun _ => OpenPartialHomeomorph.univBall (0 : ℝ) (1 / 4)) (T.stage k) N κ := by
  obtain ⟨d, r, hd, hrρ⟩ : ∃ d r, IsThin T d r ∧ 2 * r ≤ ρ - T.tubeRadius := by
    have h1 := T.height_pos
    have h2 := T.tubeRadius_pos
    have h3 := T.tubeRadius_lt_radius
    set d := min (1 / 4 - T.tubeRadius) ((T.radius - T.tubeRadius) / 2)
    have hd : 0 < d := lt_min (by linarith) (by linarith)
    have hd1 : d ≤ 1 / 4 - T.tubeRadius := min_le_left _ _
    have hd2 : d ≤ (T.radius - T.tubeRadius) / 2 := min_le_right _ _
    obtain ⟨r, hr, a1, a2, a3, a4, a5, a6, a7⟩ := ((eventually_mem_nhdsWithin.and
      ((eventually_lt_nhds hd).and ((eventually_lt_nhds h2.1).and
      ((eventually_lt_nhds (show 0 < T.height / 2 by linarith)).and
      ((eventually_lt_nhds (show 0 < (T.radius - T.height) / 3 by linarith)).and
      ((eventually_lt_nhds (show 0 < (T.radius - T.tubeRadius) / 8 by linarith)).and
      ((eventually_lt_nhds one_pos).and
      (eventually_le_nhds (show 0 < (ρ - T.tubeRadius) / 2 by linarith))))))) |>.filter_mono
        nhdsWithin_le_nhds)) : ∀ᶠ r in 𝓝[>] (0 : ℝ), _).exists
    exact ⟨d, r, ⟨hr, a1, a2, by linarith, by linarith, by linarith, by linarith, a6⟩,
      by linarith⟩
  have hr := hd.pos
  have hthick' : ∀ j, ∀ a b : ℂ, ‖a‖ ≤ T.tubeRadius + 2 * r → ‖b‖ ≤ r →
      T.torus (q j).1 (a, b) = T.toFun k ((q j).1.1.2 + a, T.height + b) := fun j a b ha hb =>
    hthick j a b (by linarith) (by linarith [T.tubeRadius_pos.1])
  have hA : ∀ i, IsCompact (tubedBase T k (n := n) i) := by
    rintro (_ | ⟨j, _ | _⟩)
    exacts [(T.isCompact_kept k).prod isCompact_singleton,
      (isCompact_sphere _ _).prod isCompact_Icc,
      (T.isCompact_squareAbout 0).prod isCompact_singleton]
  have hc := continuousOn_tubedPiece (q := q) hq hqi hd
  obtain ⟨N, κ₁, hκ₁, hκr, hS, hNc, hNi, hN0, hNv⟩ := exists_thickened hA hr hc
    (tubedPiece_seam hq hqi hd hthick') (eventually_tubedPiece_injective hq hqi hd hthick')
  rw [iUnion_tubedBase hq hall] at hS hNc hNi hN0
  -- collisions with the disc near its rim
  have hrim : ∀ i, ∃ κ > 0, ∀ a ∈ tubedBase T k (n := n) i, ∀ x : ℂ, |‖x‖ - 1| < κ →
      ∀ w v : ℂ, ‖w‖ < κ → ‖v‖ < κ → tubedPiece T k q d i (a, w) = T.toFun k (x, v) →
      i = none ∧ a.1 = x := by
    intro i
    obtain ⟨κ, hκ, hκr', h⟩ := exists_collision_radius (hA i) (isCompact_sphere (0 : ℂ) 1)
      Subset.rfl (sphere_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num :
        (1 : ℝ) ≤ 3 / 2))) hr (hc i)
      (g := fun z => T.toFun k (z.1, z.2)) ((T.continuousOn_toFun k).comp (by fun_prop)
        fun z hz => ⟨closedBall_subset_ball (by norm_num) hz.1,
          closedBall_subset_ball (by linarith [hd.height, T.height_pos.1]) hz.2⟩)
      (R := fun z => i = none ∧ z.1.1.1 = z.2.1) fun a ha b hb he => by
        rw [mem_sphere_zero_iff_norm] at hb
        rcases i with _ | ⟨j, _ | _⟩
        · obtain ⟨-, hab⟩ := T.eq_of_kept ha.1 (T.mem_kept_of_norm_eq_one hb)
            (by simpa [tubedPiece] using he)
          let u : (ℂ × ℝ) × ℂ → ℂ × ℂ := fun z => (z.1.1, z.2)
          filter_upwards [eventually_toFun_eq T k (p := (b, 0))
              (T.mk_mem_domain (mem_closedBall_zero_iff.2 hb.le) (by simpa using T.radius_pos))
              (x₀ := ((a, (0 : ℂ)), (b, (0 : ℂ)))) (u := u ∘ Prod.fst)
              (v := fun z => z.2) (by fun_prop) continuous_snd (by simp [u, hab]) rfl,
            eventually_all.2 fun i : Fin n => ((continuous_fst.comp (continuous_fst.comp
              continuous_fst)).sub continuous_const).norm.tendsto
                ((a, (0 : ℂ)), (b, (0 : ℂ))) |>.eventually_const_lt
                (show T.tubeRadius + d < ‖a.1 - (q i).1.1.2‖ by
                  rw [hab]
                  linarith [norm_le_norm_add_norm_sub' b (q i).1.1.2, (T.norm_pairs _ (q i).2).1,
                    norm_sub_rev b (q i).1.1.2, hd.width, hd.pos])]
            with z hz hfar _ _ he
          refine ⟨rfl, congrArg Prod.fst (hz ?_)⟩
          simp only [tubedPiece] at he
          rwa [multiShift_of_le hd.width_pos (p := fun i => (q i).1.1.2) (x := z.1.1.1)
            fun i => (hfar i).le] at he
        · have he' : T.toFun k (b, 0) = T.toFun (q j).1.1.1 ((q j).1.1.2 + a.1, (a.2 : ℂ)) := by
            rw [hq j]; simpa [tubedPiece] using he.symm
          obtain ⟨-, hbp, -⟩ := T.eq_of_kept_tube (q j).2 (T.mem_kept_of_norm_eq_one hb)
            (mem_sphere_zero_iff_norm.1 ha.1) ha.2 he'
          have := T.foot_norm_lt (q j).2 (mem_sphere_zero_iff_norm.1 ha.1)
          rw [← hbp, hb] at this
          exact absurd this (lt_irrefl _)
        · exact absurd (by simpa [tubedPiece] using he.symm)
            (T.kept_ne_punctured (q j).2 (T.mem_kept_of_norm_eq_one hb) ha.1.1)
    refine ⟨min κ (1 / 2), lt_min hκ (by norm_num), fun a ha x hx w v hw hv he => ?_⟩
    have hx1 : |‖x‖ - 1| < 1 / 2 := hx.trans_le (min_le_right _ _)
    have hx0 : x ≠ 0 := fun h => by norm_num [h] at hx1
    refine h ((a, w), (x, v)) ha (mem_closedBall_zero_iff.2 (by linarith [(abs_lt.1 hx1).2]))
      ⟨a, ha, by simpa using hκ⟩ ⟨(‖x‖⁻¹ : ℝ) • x, ?_, ?_⟩ (hw.trans_le (min_le_left _ _))
      (hv.trans_le (min_le_left _ _)) he
    · simp [hx0]
    · rw [dist_eq_norm]
      show ‖x - (‖x‖⁻¹ : ℝ) • x‖ < κ
      rw [show x - (‖x‖⁻¹ : ℝ) • x = (1 - ‖x‖⁻¹) • x by rw [sub_smul, one_smul], norm_smul,
        Real.norm_eq_abs, ← abs_norm x, ← abs_mul, abs_norm, sub_mul,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hx0), one_mul]
      exact hx.trans_le (min_le_left _ _)
  choose k₂ hk₂ hrim using hrim
  obtain ⟨κ, hκ, hκ1, hκ2, hκ3⟩ := ((eventually_mem_nhdsWithin.and
      ((eventually_le_nhds hκ₁).and ((eventually_all.2 fun i => eventually_lt_nhds (hk₂ i)).and
      (eventually_all.2 fun j : Fin n => eventually_le_nhds
        (show 0 < 1 - ‖(q j).1.1.2‖ - (T.tubeRadius + d) by
          linarith [(T.norm_pairs _ (q j).2).1, hd.width, hd.pos])))
        |>.filter_mono nhdsWithin_le_nhds)) : ∀ᶠ κ in 𝓝[>] (0 : ℝ), _).exists
  have hsock : ∀ j ε (z : ℂ), ∃ a ∈ tubedBase T k (some (j, true)), ∀ v : ℂ,
      tubedPiece T k q d (some (j, true)) (a, v) =
        T.socket (!ε) (q j) (z, socketFibre ε v) := fun j ε z => by
    obtain ⟨w, hw, hv⟩ := exists_socketBase_mem (q := q) (k := k) hd j (!ε) z
    refine ⟨(w, 0), ⟨hw, rfl⟩, fun v => (hv v).trans ?_⟩
    rw [T.socket_apply]
    refine congrArg (fun y => T.torus (q j).1 (socketBase (!ε) z, y)) ?_
    cases ε <;> simp [socketFibre, StageHandle.holeLevel]
  have hsmem : ∀ j ε (z : ℂ), T.socket (!ε) (q j) (z, 0) ∈ T.stage k := fun j ε z => by
    obtain ⟨a, ha, hv⟩ := hsock j ε z
    rw [← iUnion_tubedBase (d := d) hq hall]
    exact mem_iUnion.2 ⟨_, a, ha, (hv 0).trans (by simp [socketFibre])⟩
  have hle : closedBall (0 : ℂ) κ ⊆ closedBall 0 κ₁ := closedBall_subset_closedBall hκ1
  have huniq : ∀ s ∈ T.stage k, ∀ x v w : ℂ, |‖x‖ - 1| ≤ κ → ‖v‖ ≤ κ → ‖w‖ ≤ κ →
      N (s, w) = T.toFun k (x, v) → ‖x‖ ≤ 1 ∧ s = T.toFun k (x, 0) := by
    intro s hs x v w hx hv hw he
    rw [← iUnion_tubedBase (d := d) hq hall] at hs
    obtain ⟨i, a, ha, rfl⟩ := mem_iUnion.1 hs
    rw [hNv i a ha w (hw.trans hκ1)] at he
    obtain ⟨rfl, rfl⟩ := hrim i a ha x (hx.trans_lt (hκ2 i)) w v (hw.trans_lt (hκ2 i))
      (hv.trans_lt (hκ2 i)) he
    exact ⟨ha.1.1, by simp [tubedPiece]⟩
  refine ⟨N, κ, ⟨hκ, by simp, fun j => isCrossing_socket T (q j) hκ, ?_, hS,
    hNc.mono (prod_mono Subset.rfl hle), hNi.mono (prod_mono Subset.rfl hle), hN0,
    fun j ε z _ => hsmem j ε z, fun j ε z v _ hv => ?_, fun x hx hx1 => ?_, huniq,
    fun j ε z x _ hx he => ?_⟩⟩
  · intro i j hij ε ε' z z' _ _ he
    simp only [T.socket_apply, mul_zero] at he
    exact T.torus_disjoint _ (q i).2 _ (q j).2 (fun h => hij (hqi (Subtype.ext h))) _ _ he
  · obtain ⟨a, ha, hav⟩ := hsock j ε z
    have h0 := hav 0
    simp only [socketFibre, map_zero, smul_zero] at h0
    rw [← h0, hNv _ a ha v (hv.trans hκ1), hav]
  · have hkept : x ∈ T.kept k := ⟨hx1, fun pq h hpk => by
      obtain ⟨j, rfl⟩ := hall pq h hpk
      linarith [hκ3 j, norm_le_norm_add_norm_sub' x (q j).1.1.2, norm_sub_rev x (q j).1.1.2,
        hd.width_pos]⟩
    have hfix : ∀ v : ℂ, tubedPiece T k q d none ((x, 0), v) = T.toFun k (x, v) := fun v => by
      simp only [tubedPiece]
      rw [multiShift_of_le hd.width_pos fun i => by
        linarith [hκ3 i, norm_le_norm_add_norm_sub' x (q i).1.1.2, norm_sub_rev x (q i).1.1.2]]
    refine ⟨T.mem_stage_iff.2 (Or.inl ⟨x, hkept, rfl⟩), fun v hv => ?_⟩
    have := hNv none (x, 0) ⟨hkept, rfl⟩ v (hv.trans hκ1)
    rw [show tubedPiece T k q d none ((x, 0), 0) = T.toFun k (x, 0) from hfix 0] at this
    rw [this, show tubedPiece T k q d none ((x, 0), v) = T.toFun k (x, v) from hfix v, one_mul]
  · have hm := hsmem j ε z
    have h1 := (huniq _ hm x 0 0 hx (by simpa using hκ.le) (by simpa using hκ.le)
      (by rw [hN0 _ hm]; exact he)).1
    simp only [T.socket_apply, mul_zero] at he
    have hl := T.torus_mem _ (q j).2 (socketBase (!ε) z) (by
      rw [socketBase, he]
      exact mem_iUnion.2 ⟨k, x, mem_closedBall_zero_iff.2 h1, rfl⟩)
    have := quarter_lt_norm_socketBase_sub (!ε) z hl
    rw [sub_self, norm_zero] at this
    linarith

end DiscEmbedding.StageEmbedding
