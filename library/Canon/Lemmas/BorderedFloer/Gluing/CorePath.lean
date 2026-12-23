/-
The cores of the handles of the surface of a pointed matched circle as paths.
-/
import Canon.Lemmas.BorderedFloer.DiagramExistence.PolygonCharts
import Canon.Lemmas.BorderedFloer.DiagramExistence.PolygonDisc

/-!
# Cores as paths and the sectors between them

The core at a point `q` runs out along the radius at the middle of side `q` and back along the
radius at the middle of the partner side.  The sectors of half width one half about the vertices
cover the surface outside the marked disc, and two of their points have one image only if they
have one image in narrower sectors or both are on cores.

## Main definitions

* `BorderedFloer.PointedMatchedCircle.coreAt`: the path of a core.

## Main results

* `BorderedFloer.PointedMatchedCircle.coreAt_eq_iff`: its fibres.
* `BorderedFloer.PointedMatchedCircle.cornerPoint_half_cases`: the fibres on the wide sectors.
* `BorderedFloer.PointedMatchedCircle.range_cornerPoint_half`: their union.
-/

noncomputable section

open scoped Real
open Set Complex Function

namespace BorderedFloer.PointedMatchedCircle

variable {k : ℕ} (Z : PointedMatchedCircle k)

theorem norm_smul_sidePoint {r : ℝ} (hr : 0 ≤ r) (p : Fin (4 * k)) (v : ℝ) :
    ‖(r : ℂ) * sidePoint p v‖ = r := by
  rw [norm_mul, norm_sidePoint_eq, mul_one, Complex.norm_of_nonneg hr]

/-- Points of the plane in the disc have one image exactly when they are equal or glued. -/
theorem planePoint_eq_planePoint_iff {z z' : ℂ} (hz : ‖z‖ ≤ 1) (hz' : ‖z'‖ ≤ 1) :
    Z.planePoint z = Z.planePoint z' ↔ z = z' ∨
      (∃ q, ∃ u ∈ Icc (0 : ℝ) 1, z = sidePoint q u ∧ z' = sidePoint (Z.partner q) (1 - u)) ∨
      (‖z‖ = 1 ∧ z ^ (4 * k) = 1 ∧ ‖z'‖ = 1 ∧ z' ^ (4 * k) = 1) := by
  rw [Z.planePoint_of_le hz, Z.planePoint_of_le hz', Surface.mk_eq_mk_iff, Subtype.ext_iff]
  exact Iff.rfl

/-- A polar point at the turn of the proportion `v` of side `p`. -/
theorem polar_eq_side {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (p : Fin (4 * k)) (v : ℝ) :
    Surface.polar Z r (((p : ℝ) + v) / (4 * k)) = Z.planePoint ((r : ℂ) * sidePoint p v) := by
  rw [Z.polar_eq_planePoint hr, sidePoint]
  push_cast
  ring_nf

/-- A point at the middle of a side is glued only to the middle of the partner side. -/
theorem eq_of_middle {r r' v : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (hr' : r' ∈ Icc (1 / 2 : ℝ) 1)
    {b p : Fin (4 * k)} (hv : |v - 1 / 2| < 1)
    (h : Z.planePoint ((r : ℂ) * sidePoint b (1 / 2)) = Z.planePoint ((r' : ℂ) * sidePoint p v)) :
    r = r' ∧ v = 1 / 2 ∧ (p = b ∨ r = 1 ∧ p = Z.partner b) := by
  have hn := norm_smul_sidePoint hr.1 b (1 / 2)
  have hn' := norm_smul_sidePoint (show 0 ≤ r' by linarith [hr'.1]) p v
  rcases (Z.planePoint_eq_planePoint_iff (hn.le.trans hr.2) (hn'.le.trans hr'.2)).1 h with
    he | ⟨q, u, hu, he, he'⟩ | ⟨h1, h2, -, -⟩
  · have hrr : r = r' := by rw [← hn, he, hn']
    subst hrr
    rw [mul_right_inj' (ofReal_ne_zero.2 (by linarith [hr'.1] : r ≠ 0))] at he
    obtain ⟨rfl, hv'⟩ := (sidePoint_eq_iff (by rwa [abs_sub_comm])).1 he
    exact ⟨rfl, hv'.symm, .inl rfl⟩
  · have h1 : r = 1 := by rw [← hn, he, norm_sidePoint_eq]
    have h1' : r' = 1 := by rw [← hn', he', norm_sidePoint_eq]
    subst h1 h1'
    rw [ofReal_one, one_mul] at he he'
    obtain ⟨rfl, rfl⟩ := (sidePoint_eq_iff (abs_sub_lt_iff.2
      ⟨by linarith [hu.1], by linarith [hu.2]⟩)).1 he
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at he'
    obtain ⟨rfl, hv'⟩ := (sidePoint_eq_iff hv).1 he'
    exact ⟨rfl, hv', .inr ⟨rfl, rfl⟩⟩
  · exfalso
    rw [show r = 1 from hn.symm.trans h1, ofReal_one, one_mul] at h2
    obtain ⟨m, hm⟩ := (sidePoint_pow_eq_one_iff b _).1 h2
    have h2m : (1 : ℤ) = 2 * m := by exact_mod_cast (by linarith : (1 : ℝ) = 2 * m)
    omega

/-- The core at the point `q`, from its point on the marked circle at `0` through the glued middles
at `1/2` to the point of the partner at `1`. -/
def coreAt (q : Fin (4 * k)) (u : ℝ) : Z.Surface :=
  if u ≤ 1 / 2 then Z.planePoint (((1 / 2 + u : ℝ) : ℂ) * sidePoint q (1 / 2))
  else Z.planePoint (((3 / 2 - u : ℝ) : ℂ) * sidePoint (Z.partner q) (1 / 2))

/-- The middles of two partner sides are glued. -/
theorem planePoint_middle (q : Fin (4 * k)) :
    Z.planePoint (sidePoint (Z.partner q) (1 / 2)) = Z.planePoint (sidePoint q (1 / 2)) :=
  (Z.planePoint_eq_planePoint_iff (norm_sidePoint_eq _ _).le (norm_sidePoint_eq _ _).le).2
    (.inr (.inl ⟨_, 1 / 2, by norm_num, rfl, by rw [Z.partner_partner]; norm_num⟩))

/-- The core of the partner is the core reversed. -/
theorem coreAt_partner (q : Fin (4 * k)) (u : ℝ) :
    Z.coreAt (Z.partner q) (1 - u) = Z.coreAt q u := by
  unfold coreAt
  rcases lt_trichotomy u (1 / 2) with h | rfl | h
  · rw [if_neg (by linarith), if_pos h.le, Z.partner_partner]
    ring_nf
  · rw [if_pos (by norm_num), if_pos le_rfl]
    norm_num
    exact Z.planePoint_middle q
  · rw [if_pos (by linarith), if_neg (not_le.2 h)]
    ring_nf

/-- A point of a core by its radius and side. -/
theorem coreAt_spec {q : Fin (4 * k)} {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    ∃ r ∈ Icc (1 / 2 : ℝ) 1, ∃ b, Z.coreAt q u = Z.planePoint ((r : ℂ) * sidePoint b (1 / 2)) ∧
      ((u ≤ 1 / 2 ∧ r = 1 / 2 + u ∧ b = q) ∨ (1 / 2 < u ∧ r = 3 / 2 - u ∧ b = Z.partner q)) := by
  unfold coreAt
  split_ifs with h
  · exact ⟨_, ⟨by linarith [hu.1], by linarith⟩, _, rfl, .inl ⟨h, rfl, rfl⟩⟩
  · exact ⟨_, ⟨by linarith [hu.2], by linarith⟩, _, rfl, .inr ⟨not_le.1 h, rfl, rfl⟩⟩

/-- **The fibres of the cores.** -/
theorem coreAt_eq_iff {a b : Fin (4 * k)} {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hv : v ∈ Icc (0 : ℝ) 1) :
    Z.coreAt a u = Z.coreAt b v ↔ a = b ∧ u = v ∨ b = Z.partner a ∧ v = 1 - u := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨r, hr, c, hc, hcu⟩ := Z.coreAt_spec (q := a) hu
    obtain ⟨r', hr', c', hc', hcv⟩ := Z.coreAt_spec (q := b) hv
    rw [hc, hc'] at h
    obtain ⟨rfl, -, hcc⟩ :=
      Z.eq_of_middle ⟨by linarith [hr.1], hr.2⟩ hr' (by norm_num) h
    rcases hcu with ⟨hu', rfl, rfl⟩ | ⟨hu', rfl, rfl⟩ <;>
      rcases hcv with ⟨hv', hvr, rfl⟩ | ⟨hv', hvr, rfl⟩ <;>
      rcases hcc with hcc | ⟨h1, hcc⟩
    · exact .inl ⟨hcc.symm, by linarith⟩
    · exact .inr ⟨hcc, by linarith⟩
    · exact .inr ⟨by rw [← hcc, Z.partner_partner], by linarith⟩
    · linarith
    · exact .inr ⟨hcc, by linarith⟩
    · linarith
    · exact .inl ⟨by rw [← Z.partner_partner a, ← hcc, Z.partner_partner], by linarith⟩
    · linarith
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    exacts [rfl, (Z.coreAt_partner a u).symm]

/-- A core is the image of the path at either of its points. -/
theorem handleCore_eq_image {i : Fin (2 * k)} {q : Fin (4 * k)} (hq : Z.matching q = i) :
    Surface.handleCore Z i = Z.coreAt q '' Icc 0 1 := by
  ext x
  constructor
  · rintro ⟨p, r, hp, hr, rfl⟩
    rw [Z.polar_eq_side ⟨by linarith [hr.1], hr.2⟩]
    have e : Z.coreAt p (r - 1 / 2) = Z.planePoint ((r : ℂ) * sidePoint p (1 / 2)) := by
      rw [coreAt, if_pos (by linarith [hr.2]), add_sub_cancel]
    rcases Z.eq_or_eq_partner (hp.trans hq.symm) with rfl | rfl
    · exact ⟨_, ⟨by linarith [hr.1], by linarith [hr.2]⟩, e⟩
    · refine ⟨3 / 2 - r, ⟨by linarith [hr.2], by linarith [hr.1]⟩, ?_⟩
      rw [← Z.coreAt_partner q, show 1 - (3 / 2 - r) = r - 1 / 2 by ring, e]
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨r, hr, b, hb, hbu⟩ := Z.coreAt_spec (q := q) hu
    refine ⟨b, r, ?_, hr, by rw [hb, Z.polar_eq_side ⟨by linarith [hr.1], hr.2⟩]⟩
    rcases hbu with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
    exacts [hq, (Z.matching_partner q).trans hq]

variable {Z}

theorem mk_cornerPoint_half (w : Fin (4 * k) × ↥(Icc (-1 : ℝ) 1) × ↥(Icc (0 : ℝ) 1)) :
    (Surface.mk (cornerPoint (1 / 2) w) : Z.Surface) =
      Z.planePoint (((1 - (w.2.2 : ℝ) / 2 : ℝ) : ℂ) * sidePoint w.1 (1 / 2 * w.2.1)) := by
  exact (Z.planePoint_of_le (mem_closedBall_zero_iff.1 (cornerPoint (1 / 2) w).2)).symm

/-- A point of an edge of a sector is on a core. -/
theorem cornerPoint_half_edge {p : Fin (4 * k)} {s : ↥(Icc (-1 : ℝ) 1)} (h : ↥(Icc (0 : ℝ) 1))
    (hs : |(s : ℝ)| = 1) : ∃ (a : Fin (4 * k)) (u : ℝ), u ∈ Icc (0 : ℝ) 1 ∧
      (Surface.mk (cornerPoint (1 / 2) (p, s, h)) : Z.Surface) = Z.coreAt a u ∧
      ((s : ℝ) = 1 ∧ a = p ∧ u = (1 - h) / 2 ∨
        (s : ℝ) = -1 ∧ Z.cornerNext a = p ∧ u = (1 + h) / 2) := by
  have h1 := h.2.1
  have h2 := h.2.2
  rw [mk_cornerPoint_half]
  rcases eq_or_eq_neg_of_abs_eq hs with hs | hs
  · refine ⟨p, (1 - h) / 2, ⟨by linarith, by linarith⟩, ?_, .inl ⟨hs, rfl, rfl⟩⟩
    rw [coreAt, if_pos (by linarith), hs]
    ring_nf
  · set a := Z.partner ((finRotate _).symm p) with ha
    have hn : Z.cornerNext a = p := by
      rw [cornerNext, ha, Z.partner_partner, Equiv.apply_symm_apply]
    refine ⟨a, (1 + h) / 2, ⟨by linarith, by linarith⟩, ?_, .inr ⟨hs, hn, rfl⟩⟩
    have e : sidePoint (Z.partner a) (1 / 2) = sidePoint p (-(1 / 2)) := by
      rw [← hn, ← sidePoint_partner_eq]
      norm_num
    rw [coreAt]
    simp only [hs, show (1 / 2 : ℝ) * (-1) = -(1 / 2) by norm_num]
    split_ifs with h0
    · have h0' : (h : ℝ) = 0 := le_antisymm (by linarith) h1
      rw [h0', ← e]
      norm_num
      exact Z.planePoint_middle a
    · rw [e]
      ring_nf

/-- **The fibres on the wide sectors.**  Two points with one image have one image in narrower
sectors, or both are on edges of sectors. -/
theorem cornerPoint_half_cases (w w' : Fin (4 * k) × ↥(Icc (-1 : ℝ) 1) × ↥(Icc (0 : ℝ) 1))
    (he : (Surface.mk (cornerPoint (1 / 2) w) : Z.Surface) = Surface.mk (cornerPoint (1 / 2) w')) :
    (Surface.mk (cornerPoint (1 / 4) w) : Z.Surface) = Surface.mk (cornerPoint (1 / 4) w') ∨
      |(w.2.1 : ℝ)| = 1 ∧ |(w'.2.1 : ℝ)| = 1 := by
  obtain ⟨p, s, h⟩ := w
  obtain ⟨p', s', h'⟩ := w'
  have hs := abs_le.2 s.2
  have hs' := abs_le.2 s'.2
  have key : ∀ {p p' : Fin (4 * k)} {s s' : ↥(Icc (-1 : ℝ) 1)} {h h' : ↥(Icc (0 : ℝ) 1)},
      (Surface.mk (cornerPoint (1 / 2) (p, s, h)) : Z.Surface) =
        Surface.mk (cornerPoint (1 / 2) (p', s', h')) → |(s : ℝ)| = 1 → |(s' : ℝ)| = 1 := by
    intro p p' s s' h h' he hs
    obtain ⟨a, u, hu, hcore, -⟩ := cornerPoint_half_edge (Z := Z) h (p := p) hs
    obtain ⟨r, hr, b, hb, -⟩ := Z.coreAt_spec (q := a) hu
    by_contra hne
    have hlt := (abs_le.2 s'.2).lt_of_ne hne
    have hlt' := abs_lt.1 hlt
    have h1 := h'.2.1
    have h2 := h'.2.2
    rw [hcore, hb, mk_cornerPoint_half] at he
    obtain ⟨-, hv, -⟩ := Z.eq_of_middle ⟨by linarith [hr.1], hr.2⟩
      ⟨by linarith, by linarith⟩ (abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩) he
    simp only at hv
    linarith
  by_cases h1 : |(s : ℝ)| = 1
  · exact .inr ⟨h1, key he h1⟩
  by_cases h1' : |(s' : ℝ)| = 1
  · exact .inr ⟨key he.symm h1', h1'⟩
  left
  -- both sectors are narrower than the whole
  set a := (1 + max |(s : ℝ)| |(s' : ℝ)|) / 4 with ha₀
  have hm : max |(s : ℝ)| |(s' : ℝ)| < 1 := max_lt (hs.lt_of_ne h1) (hs'.lt_of_ne h1')
  have hm0 : 0 ≤ max |(s : ℝ)| |(s' : ℝ)| := le_max_of_le_left (abs_nonneg _)
  have ha : a ∈ Ioo (0 : ℝ) (1 / 2) := ⟨by linarith, by linarith⟩
  have hdiv : ∀ x : ℝ, |x| ≤ max |(s : ℝ)| |(s' : ℝ)| → x / (2 * a) ∈ Icc (-1 : ℝ) 1 :=
    fun x hx => by
    rw [mem_Icc, ← abs_le, abs_div, abs_of_pos (by linarith : (0 : ℝ) < 2 * a),
      div_le_one (by linarith)]
    linarith
  set t : ↥(Icc (-1 : ℝ) 1) := ⟨_, hdiv s (le_max_left _ _)⟩
  set t' : ↥(Icc (-1 : ℝ) 1) := ⟨_, hdiv s' (le_max_right _ _)⟩
  have hsc : ∀ (q : Fin (4 * k)) (x : ↥(Icc (-1 : ℝ) 1)) (y : ↥(Icc (-1 : ℝ) 1))
      (z : ↥(Icc (0 : ℝ) 1)), (y : ℝ) = x / (2 * a) →
      cornerPoint a (q, y, z) = cornerPoint (1 / 2) (q, x, z) := fun q x y z hy => by
    refine Subtype.ext ?_
    simp only [cornerPoint, hy]
    congr 2
    have := ha.1.ne'
    field_simp
  rw [← hsc p s t h rfl, ← hsc p' s' t' h' rfl, mk_cornerPoint_eq_iff ha] at he
  rw [mk_cornerPoint_eq_iff (by norm_num : (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) (1 / 2))]
  simp only [Prod.ext_iff, Subtype.ext_iff, t, t'] at he ⊢
  have h2a : 0 < 2 * a := by linarith [ha.1]
  have hz : ∀ x : ℝ, x / (2 * a) = 0 ↔ x = 0 := fun x => by simp [div_eq_zero_iff, h2a.ne']
  have hp : ∀ x : ℝ, 0 < x / (2 * a) ↔ 0 < x := fun x => div_pos_iff_of_pos_right h2a
  have hn : ∀ x : ℝ, x / (2 * a) < 0 ↔ x < 0 := fun x => by rw [div_lt_iff₀ h2a, zero_mul]
  have hneg : ∀ x y : ℝ, x / (2 * a) = -(y / (2 * a)) ↔ x = -y := fun x y => by
    rw [← neg_div, div_left_inj' h2a.ne']
  simp only [hz, hp, hn, hneg, div_left_inj' h2a.ne'] at he
  exact he

/-- A point with one image in narrow sectors has one in wide sectors. -/
theorem cornerPoint_half_of_quarter
    {w w' : Fin (4 * k) × ↥(Icc (-1 : ℝ) 1) × ↥(Icc (0 : ℝ) 1)}
    (he : (Surface.mk (cornerPoint (1 / 4) w) : Z.Surface) = Surface.mk (cornerPoint (1 / 4) w')) :
    (Surface.mk (cornerPoint (1 / 2) w) : Z.Surface) = Surface.mk (cornerPoint (1 / 2) w') := by
  rcases (mk_cornerPoint_eq_iff (by norm_num : (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) (1 / 2)) w w').1 he with
    rfl | ⟨hs, hh, hs', hh'⟩ | ⟨hh, hh', hss, hor⟩
  · rfl
  · simp only [mk_cornerPoint_half, hs, hh, hs', hh', mul_zero, zero_div, sub_zero, ofReal_one,
      one_mul]
    exact (Z.planePoint_eq_planePoint_iff (norm_sidePoint_eq _ _).le (norm_sidePoint_eq _ _).le).2
      (.inr (.inr ⟨norm_sidePoint_eq _ _, (sidePoint_pow_eq_one_iff _ _).2 ⟨0, by simp⟩,
        norm_sidePoint_eq _ _, (sidePoint_pow_eq_one_iff _ _).2 ⟨0, by simp⟩⟩))
  · have key : ∀ (p : Fin (4 * k)) (x : ℝ), x ∈ Icc (0 : ℝ) 1 →
        Z.planePoint (sidePoint p (1 / 2 * x)) =
          Z.planePoint (sidePoint (Z.cornerNext p) (1 / 2 * -x)) := fun p x hx =>
      (Z.planePoint_eq_planePoint_iff (norm_sidePoint_eq _ _).le (norm_sidePoint_eq _ _).le).2
        (.inr (.inl ⟨p, 1 / 2 * x, ⟨by linarith [hx.1], by linarith [hx.2]⟩, rfl,
          by rw [sidePoint_partner_eq, mul_neg]⟩))
    simp only [mk_cornerPoint_half, hh, hh', hss, zero_div, sub_zero, ofReal_one, one_mul]
    rcases hor with ⟨h0, hn⟩ | ⟨h0, hn⟩
    · rw [hn]
      exact key _ _ ⟨h0.le, w.2.1.2.2⟩
    · rw [hn]
      simpa using (key w'.1 (-(w.2.1 : ℝ)) ⟨by linarith, by linarith [w.2.1.2.1]⟩).symm

/-- **The wide sectors cover the surface outside the marked disc.** -/
theorem range_cornerPoint_half (hk : 0 < k) :
    range (fun w => (Surface.mk (cornerPoint (n := 4 * k) (1 / 2) w) : Z.Surface)) =
      Surface.markedComplement Z := by
  rw [range_cornerPoint (by norm_num)]
  ext x
  constructor
  · rintro ⟨p, v, r, -, hr, rfl⟩
    exact ⟨r, _, hr, rfl⟩
  · rintro ⟨r, t, hr, rfl⟩
    have hn : (0 : ℝ) < 4 * k := by exact_mod_cast show 0 < 4 * k by omega
    set y := Int.fract t * (4 * k) with hy
    have hy0 : 0 ≤ y := mul_nonneg (Int.fract_nonneg _) hn.le
    have hy1 : ⌊y⌋₊ < 4 * k := (Nat.floor_lt hy0).2 (by
      push_cast
      exact mul_lt_of_lt_one_left hn (Int.fract_lt_one _))
    have hpol : Surface.polar Z r t =
        Z.planePoint ((r : ℂ) * sidePoint (⟨⌊y⌋₊, hy1⟩ : Fin (4 * k)) (y - ⌊y⌋₊)) := by
      rw [Z.polar_eq_planePoint ⟨by linarith [hr.1], hr.2⟩, sidePoint]
      congr 2
      rw [exp_eq_exp_iff_exists_int]
      refine ⟨⌊t⌋, ?_⟩
      rw [show 2 * π * (((⟨⌊y⌋₊, hy1⟩ : Fin (4 * k)) : ℕ) + (y - ⌊y⌋₊)) / ((4 * k : ℕ) : ℝ) =
        2 * π * t - 2 * π * (⌊t⌋ : ℝ) by
          push_cast
          rw [add_sub_cancel, hy, Int.fract]
          field_simp]
      push_cast
      ring
    have hfl := Nat.floor_le hy0
    have hfl' := Nat.lt_floor_add_one y
    rcases le_or_gt (y - ⌊y⌋₊) (1 / 2) with hle | hgt
    · refine ⟨⟨⌊y⌋₊, hy1⟩, y - ⌊y⌋₊, r, abs_le.2 ⟨by linarith, hle⟩, hr, ?_⟩
      rw [hpol, Z.polar_eq_side ⟨by linarith [hr.1], hr.2⟩]
    · refine ⟨finRotate _ ⟨⌊y⌋₊, hy1⟩, y - ⌊y⌋₊ - 1, r,
        abs_le.2 ⟨by linarith, by linarith⟩, hr, ?_⟩
      rw [hpol, Z.polar_eq_side ⟨by linarith [hr.1], hr.2⟩, sidePoint_finRotate, sub_add_cancel]

end BorderedFloer.PointedMatchedCircle
