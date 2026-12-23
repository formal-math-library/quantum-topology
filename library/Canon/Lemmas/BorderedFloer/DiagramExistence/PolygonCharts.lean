/-
The open disc and the open strips across the sides in the surface of a pointed matched circle.
-/
import Canon.Lemmas.BorderedFloer.DiagramExistence.SurfaceQuotient
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Charts of the surface of a pointed matched circle

The open disc is embedded in the surface, and so is, for each point `p`, the strip
`|re w| < 1`, `|im w| < π / 4k`: to the left of the imaginary axis by `w ↦ exp (w + iθ p)`, where
`θ p` is the angle of the middle of side `p`, to the right by `w ↦ exp (-w + iθ p')` for the
partner `p'`.  Where they overlap these agree up to the exponential map, and the strips of
different pairs are disjoint.  The core of a handle is the segment `|w| ≤ log 2` of the real
axis in its strip.

## Main definitions

* `BorderedFloer.PointedMatchedCircle.discEmb`, `BorderedFloer.PointedMatchedCircle.sideEmb`.

## Main results

* `BorderedFloer.PointedMatchedCircle.isOpenEmbedding_discEmb`,
  `BorderedFloer.PointedMatchedCircle.isOpenEmbedding_sideEmb`,
  `BorderedFloer.PointedMatchedCircle.disjoint_range_sideEmb`.
* `BorderedFloer.PointedMatchedCircle.handleCore_eq`: the cores.
-/

open scoped Real Topology
open Topology Set Complex Function

noncomputable section

namespace BorderedFloer.PointedMatchedCircle

variable {k : ℕ} (Z : PointedMatchedCircle k)

/-- The angle of the middle of side `p`. -/
def midAngle (p : Fin (4 * k)) : ℝ :=
  2 * π * ((p : ℝ) + 1 / 2) / (4 * k)

/-- The point `exp (w + iθ p)`. -/
def sectorPoint (p : Fin (4 * k)) (w : ℂ) : ℂ :=
  Complex.exp (w + (midAngle p : ℂ) * I)

/-- The strip of a pair. -/
def sideBox (k : ℕ) : Set ℂ :=
  {w | |w.re| < 1 ∧ |w.im| < π / (4 * k)}

/-- The point of the surface of a point of the plane, the centre outside the closed disc. -/
def planePoint (z : ℂ) : Z.Surface :=
  if h : ‖z‖ ≤ 1 then Surface.mk ⟨z, mem_closedBall_zero_iff.2 h⟩ else Surface.mk ⟨0, by simp⟩

/-- The open disc in the surface. -/
def discEmb (z : Metric.ball (0 : ℂ) 1) : Z.Surface :=
  Z.planePoint z

/-- The points of the surface across the side `p`, as a function on the whole plane. -/
def sideMap (p : Fin (4 * k)) (w : ℂ) : Z.Surface :=
  if w.re ≤ 0 then Z.planePoint (sectorPoint p w)
  else Z.planePoint (sectorPoint (Z.partner p) (-w))

/-- The strip across the side `p` in the surface. -/
def sideEmb (p : Fin (4 * k)) (w : sideBox k) : Z.Surface :=
  Z.sideMap p w

theorem norm_sectorPoint (p : Fin (4 * k)) (w : ℂ) : ‖sectorPoint p w‖ = Real.exp w.re := by
  rw [sectorPoint, Complex.norm_exp]
  congr 1
  simp

theorem planePoint_of_le {z : ℂ} (h : ‖z‖ ≤ 1) : Z.planePoint z = Surface.mk ⟨z, mem_closedBall_zero_iff.2 h⟩ :=
  dif_pos h

theorem polar_eq_planePoint {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    Surface.polar Z r t = Z.planePoint ((r : ℂ) * Complex.exp ((2 * π * t : ℝ) * I)) := by
  have hn : ‖(r : ℂ) * Complex.exp ((2 * π * t : ℝ) * I)‖ ≤ 1 := by
    rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, Complex.norm_of_nonneg hr.1]; exact hr.2
  rw [Surface.polar, dif_pos hr, Z.planePoint_of_le hn]

theorem continuousOn_planePoint : ContinuousOn Z.planePoint (Metric.closedBall 0 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine (continuous_quot_mk : Continuous (Quot.mk Z.IsGlued)).congr fun z => ?_
  show _ = Z.planePoint z
  rw [Z.planePoint_of_le (mem_closedBall_zero_iff.1 z.2)]
  rfl

/-- Inside the disc nothing is glued. -/
theorem eq_of_planePoint_eq {z z' : ℂ} (hz : ‖z‖ < 1) (hz' : ‖z'‖ ≤ 1)
    (h : Z.planePoint z = Z.planePoint z') : z = z' := by
  rw [Z.planePoint_of_le hz.le, Z.planePoint_of_le hz'] at h
  rcases Surface.mk_eq_mk_iff.1 h with h | h
  · exact congrArg Subtype.val h
  · rcases h with ⟨p, u, -, hp, -⟩ | ⟨hp, -⟩
    · exact absurd ((congrArg norm hp).trans (norm_sidePoint_eq p u)) hz.ne
    · exact absurd hp hz.ne

theorem sectorPoint_eq_sidePoint (p : Fin (4 * k)) {w : ℂ} (hw : w.re = 0) :
    sectorPoint p w = sidePoint p (1 / 2 + (4 * k) * w.im / (2 * π)) := by
  have hk : (0 : ℝ) < 4 * k := by
    have := p.2
    exact_mod_cast show 0 < 4 * k by omega
  have hk' : (k : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < k).ne'
  have he : w = (w.im : ℂ) * I := Complex.ext (by simp [hw]) (by simp)
  rw [sectorPoint, sidePoint]
  congr 1
  conv_lhs => rw [he]
  rw [← add_mul, ← ofReal_add, midAngle]
  congr 2
  push_cast
  field_simp
  ring

/-- Inside the open sides a point is given by its side and its place on it. -/
theorem eq_of_sidePoint_eq {p q : Fin (4 * k)} {u v : ℝ} (hu : u ∈ Ico (0 : ℝ) 1)
    (hv : v ∈ Ico (0 : ℝ) 1) (h : sidePoint p u = sidePoint q v) : p = q ∧ u = v := by
  have hk : (0 : ℝ) < 4 * k := by
    have := p.2
    exact_mod_cast show 0 < 4 * k by omega
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have h1 : (p : ℝ) + u = q + v + n * (4 * k) := by
    have := congrArg Complex.im hn
    simp only [add_im, mul_im, ofReal_re, I_im, ofReal_im, I_re, mul_re, mul_one, mul_zero,
      add_zero, intCast_re, intCast_im, zero_mul, sub_zero] at this
    norm_num at this
    have hk' : (k : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < k).ne'
    field_simp at this
    linarith
  have hn0 : n = 0 := by
    by_contra hne
    have hp : (p : ℝ) + 1 ≤ 4 * k := by exact_mod_cast p.2
    have hq : (q : ℝ) + 1 ≤ 4 * k := by exact_mod_cast q.2
    have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
    have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
    rcases lt_or_gt_of_ne hne with h0 | h0
    · have : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
      nlinarith [hu.1, hv.2]
    · have : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      nlinarith [hu.2, hv.1]
  rw [hn0, Int.cast_zero, zero_mul, add_zero] at h1
  have he : (p : ℤ) = q := by
    have ha : ((p : ℤ) : ℝ) < ((q : ℤ) : ℝ) + 1 := by push_cast; linarith [hu.1, hv.2]
    have hb : ((q : ℤ) : ℝ) < ((p : ℤ) : ℝ) + 1 := by push_cast; linarith [hu.2, hv.1]
    have : (p : ℤ) < q + 1 := by exact_mod_cast ha
    have : (q : ℤ) < p + 1 := by exact_mod_cast hb
    omega
  have he' : p = q := Fin.ext (by exact_mod_cast he)
  subst he'
  exact ⟨rfl, by linarith⟩

theorem sidePoint_pow_ne_one (p : Fin (4 * k)) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    sidePoint p u ^ (4 * k) ≠ 1 := by
  rw [sidePoint, ← Complex.exp_nat_mul]
  intro h
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h
  have hk : (0 : ℝ) < 4 * k := by
    have := p.2
    exact_mod_cast show 0 < 4 * k by omega
  have h1 : (p : ℝ) + u = n := by
    have := congrArg Complex.im hn
    simp only [mul_im, natCast_re, natCast_im, ofReal_re, I_im, ofReal_im, I_re, mul_re, mul_one,
      mul_zero, zero_mul, add_zero, intCast_re, intCast_im, sub_zero] at this
    norm_num at this
    have hk' : (k : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < k).ne'
    field_simp at this
    linarith
  have ha : ((p : ℕ) : ℝ) < (n : ℝ) := by linarith [hu.1]
  have hb : (n : ℝ) < ((p : ℕ) : ℝ) + 1 := by linarith [hu.2]
  have : ((p : ℕ) : ℤ) < n := by exact_mod_cast ha
  have : n < ((p : ℕ) : ℤ) + 1 := by exact_mod_cast hb
  omega

theorem sidePoint_one_pow (p : Fin (4 * k)) : sidePoint p 1 ^ (4 * k) = 1 := by
  have hk : ((4 * k : ℕ) : ℂ) ≠ 0 := by
    have := p.2
    exact_mod_cast show 4 * k ≠ 0 by omega
  rw [sidePoint, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
  refine ⟨((p : ℕ) : ℤ) + 1, ?_⟩
  push_cast at hk ⊢
  have hk' : (k : ℂ) ≠ 0 := right_ne_zero_of_mul hk
  field_simp

/-- The classes of the open sides have two points. -/
theorem eq_or_eq_of_planePoint_eq (p : Fin (4 * k)) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) {z : ℂ}
    (hz : ‖z‖ ≤ 1) (h : Z.planePoint z = Z.planePoint (sidePoint p u)) :
    z = sidePoint p u ∨ z = sidePoint (Z.partner p) (1 - u) := by
  rw [Z.planePoint_of_le hz, Z.planePoint_of_le (norm_sidePoint_eq p u).le] at h
  set S : Set ℂ := {sidePoint p u, sidePoint (Z.partner p) (1 - u)}
  have hS : ∀ a ∈ S, ∃ q, ∃ v ∈ Ioo (0 : ℝ) 1, a = sidePoint q v ∧
      sidePoint (Z.partner q) (1 - v) ∈ S := by
    rintro a (rfl | rfl)
    · exact ⟨p, u, hu, rfl, .inr rfl⟩
    · refine ⟨Z.partner p, 1 - u, ⟨by linarith [hu.2], by linarith [hu.1]⟩, rfl, .inl ?_⟩
      rw [Z.partner_partner, sub_sub_cancel]
  -- gluing keeps the class
  have hcl : ∀ x y : Metric.closedBall (0 : ℂ) 1, Z.IsGlued x y → ((x : ℂ) ∈ S ↔ (y : ℂ) ∈ S) := by
    have hdir : ∀ q : Fin (4 * k), ∀ v ∈ Icc (0 : ℝ) 1, sidePoint q v ∈ S →
        sidePoint (Z.partner q) (1 - v) ∈ S := fun q v hv hm => by
      obtain ⟨q', v', hv', he, hm'⟩ := hS _ hm
      have hne := sidePoint_pow_ne_one q' hv'
      rw [← he] at hne
      rcases eq_or_ne v 1 with rfl | hv1
      · exact absurd (sidePoint_one_pow q) hne
      obtain ⟨rfl, rfl⟩ :=
        eq_of_sidePoint_eq ⟨hv.1, hv.2.lt_of_ne hv1⟩ ⟨hv'.1.le, hv'.2⟩ he
      exact hm'
    rintro x y (⟨q, v, hv, hx, hy⟩ | ⟨-, hx, -, hy⟩)
    · rw [hx, hy]
      refine ⟨hdir q v hv, fun hm => ?_⟩
      have := hdir (Z.partner q) (1 - v) ⟨by linarith [hv.2], by linarith [hv.1]⟩ hm
      rwa [Z.partner_partner, sub_sub_cancel] at this
    · refine iff_of_false (fun hm => ?_) fun hm => ?_ <;>
        obtain ⟨q', v', hv', he, -⟩ := hS _ hm
      · exact sidePoint_pow_ne_one q' hv' (he ▸ hx)
      · exact sidePoint_pow_ne_one q' hv' (he ▸ hy)
  have key : ∀ {x y : Metric.closedBall (0 : ℂ) 1}, Relation.EqvGen Z.IsGlued x y →
      ((x : ℂ) ∈ S ↔ (y : ℂ) ∈ S) := fun hxy => by
    induction hxy with
    | rel a b hab => exact hcl a b hab
    | refl a => exact Iff.rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih ih' => exact ih.trans ih'
  exact (key (Quot.eqvGen_exact h)).2 (.inl rfl)

/-- The open disc is openly embedded. -/
theorem isOpenEmbedding_discEmb : IsOpenEmbedding Z.discEmb := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    (Z.continuousOn_planePoint.comp_continuous continuous_subtype_val fun z =>
      Metric.ball_subset_closedBall z.2)
    (fun z z' h => Subtype.ext (Z.eq_of_planePoint_eq (mem_ball_zero_iff.1 z.2)
      (mem_ball_zero_iff.1 z'.2).le h)) fun V hV => ?_
  refine (isQuotientMap_quot_mk).isOpen_preimage.1 ?_
  have hV' : IsOpen ((↑) '' V : Set ℂ) := Metric.isOpen_ball.isOpenMap_subtype_val _ hV
  convert hV'.preimage continuous_subtype_val using 1
  ext x
  constructor
  · rintro ⟨z, hz, he⟩
    refine ⟨z, hz, Z.eq_of_planePoint_eq (mem_ball_zero_iff.1 z.2)
      (mem_closedBall_zero_iff.1 x.2) (he.trans ?_)⟩
    rw [Z.planePoint_of_le (mem_closedBall_zero_iff.1 x.2)]
    rfl
  · rintro ⟨z, hz, he⟩
    refine ⟨z, hz, ?_⟩
    show Z.planePoint z = _
    rw [he, Z.planePoint_of_le (mem_closedBall_zero_iff.1 x.2)]
    rfl

theorem injOn_sectorPoint (p : Fin (4 * k)) : InjOn (sectorPoint p) (sideBox k) := by
  intro w hw w' hw' h
  have hk : (0 : ℝ) < 4 * k := by
    have := p.2
    exact_mod_cast show 0 < 4 * k by omega
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have hn0 : n = 0 := by
    by_contra hne
    have him : w.im = w'.im + n * (2 * π) := by
      have := congrArg Complex.im hn
      simp at this
      linarith
    have hb : π / (4 * k) ≤ π := div_le_self Real.pi_pos.le
      (by exact_mod_cast show 1 ≤ 4 * k by have := p.2; omega)
    have h1 := abs_lt.1 hw.2
    have h2 := abs_lt.1 hw'.2
    rcases lt_or_gt_of_ne hne with h0 | h0
    · have : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
      nlinarith [Real.pi_pos]
    · have : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      nlinarith [Real.pi_pos]
  simpa [hn0] using hn

/-- The place on its side of a point of the imaginary axis of a strip. -/
theorem sidePlace_mem {p : Fin (4 * k)} {w : ℂ} (hw : w ∈ sideBox k) :
    1 / 2 + (4 * k) * w.im / (2 * π) ∈ Ioo (0 : ℝ) 1 := by
  have hk : (0 : ℝ) < 4 * k := by
    have := p.2
    exact_mod_cast show 0 < 4 * k by omega
  have h : |(4 * k) * w.im / (2 * π)| < 1 / 2 := by
    rw [abs_div, abs_mul, abs_of_pos hk, abs_of_pos (by positivity : (0 : ℝ) < 2 * π),
      div_lt_iff₀ (by positivity), mul_comm (4 * (k : ℝ))]
    calc |w.im| * (4 * k) < π / (4 * k) * (4 * k) := mul_lt_mul_of_pos_right hw.2 hk
      _ = 1 / 2 * (2 * π) := by rw [div_mul_cancel₀ _ hk.ne']; ring
  rw [abs_lt] at h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- The two descriptions of the middle of a strip agree. -/
theorem planePoint_sectorPoint_neg {p : Fin (4 * k)} {w : ℂ} (hw : w ∈ sideBox k)
    (h0 : w.re = 0) :
    Z.planePoint (sectorPoint p w) = Z.planePoint (sectorPoint (Z.partner p) (-w)) := by
  set u := 1 / 2 + (4 * k) * w.im / (2 * π) with hu
  have hu' := sidePlace_mem (p := p) hw
  have he : sectorPoint p w = sidePoint p u := sectorPoint_eq_sidePoint p h0
  have he' : sectorPoint (Z.partner p) (-w) = sidePoint (Z.partner p) (1 - u) := by
    rw [sectorPoint_eq_sidePoint _ (by simp [h0]), neg_im, hu]
    congr 1
    ring
  rw [he, he', Z.planePoint_of_le (norm_sidePoint_eq p u).le,
    Z.planePoint_of_le (norm_sidePoint_eq _ _).le]
  exact Quot.sound (Or.inl ⟨p, u, Ioo_subset_Icc_self hu', rfl, rfl⟩)

/-- A point of a strip is described on either side of the axis. -/
theorem sideEmb_eq_or (p : Fin (4 * k)) (w : sideBox k) :
    ((w : ℂ).re ≤ 0 → Z.sideEmb p w = Z.planePoint (sectorPoint p w)) ∧
      (0 ≤ (w : ℂ).re → Z.sideEmb p w = Z.planePoint (sectorPoint (Z.partner p) (-w))) := by
  refine ⟨fun h => if_pos h, fun h => ?_⟩
  rcases h.eq_or_lt with h | h
  · rw [sideEmb, sideMap, if_pos h.ge, Z.planePoint_sectorPoint_neg w.2 h.symm]
  · exact if_neg h.not_ge

/-- The points of the disc in the strip of a pair. -/
def stripSheets (p : Fin (4 * k)) (V : Set ℂ) : Set ℂ :=
  sectorPoint p '' V ∪ sectorPoint (Z.partner p) '' (Neg.neg '' V)

/-- What is glued to a point of the sheets lies in them. -/
theorem preimage_sideEmb (p : Fin (4 * k)) (V : Set (sideBox k)) :
    Quot.mk Z.IsGlued ⁻¹' (Z.sideEmb p '' V) =
      Subtype.val ⁻¹' Z.stripSheets p (Subtype.val '' V) := by
  ext x
  have hx : ‖(x : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 x.2
  have hxs : Quot.mk Z.IsGlued x = Z.planePoint x := (Z.planePoint_of_le hx).symm
  rw [mem_preimage, mem_preimage, hxs]
  constructor
  · rintro ⟨w, hw, he⟩
    rcases lt_trichotomy (w : ℂ).re 0 with h | h | h
    · rw [(Z.sideEmb_eq_or p w).1 h.le] at he
      refine .inl ⟨w, ⟨w, hw, rfl⟩, Z.eq_of_planePoint_eq ?_ hx he⟩
      rw [norm_sectorPoint]; exact Real.exp_lt_one_iff.2 h
    · rw [(Z.sideEmb_eq_or p w).1 h.le, sectorPoint_eq_sidePoint p h] at he
      rcases Z.eq_or_eq_of_planePoint_eq p (sidePlace_mem (p := p) w.2) hx he.symm with he | he
      · exact .inl ⟨w, ⟨w, hw, rfl⟩, (sectorPoint_eq_sidePoint p h).trans he.symm⟩
      · refine .inr ⟨-w, ⟨w, ⟨w, hw, rfl⟩, rfl⟩, ?_⟩
        rw [he, sectorPoint_eq_sidePoint _ (by simp [h]), neg_im]
        congr 1
        ring
    · rw [(Z.sideEmb_eq_or p w).2 h.le] at he
      refine .inr ⟨-w, ⟨w, ⟨w, hw, rfl⟩, rfl⟩, Z.eq_of_planePoint_eq ?_ hx he⟩
      rw [norm_sectorPoint, neg_re]; exact Real.exp_lt_one_iff.2 (by linarith)
  · rintro (⟨_, ⟨w, hw, rfl⟩, he⟩ | ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, he⟩)
    · refine ⟨w, hw, ?_⟩
      rw [(Z.sideEmb_eq_or p w).1 ?_, he]
      rw [← he, norm_sectorPoint] at hx
      simpa using hx
    · refine ⟨w, hw, ?_⟩
      rw [(Z.sideEmb_eq_or p w).2 ?_, he]
      rw [← he, norm_sectorPoint] at hx
      simpa using hx

theorem continuous_sideEmb (p : Fin (4 * k)) : Continuous (Z.sideEmb p) := by
  have hsect : ∀ q : Fin (4 * k), Continuous (sectorPoint q) := fun q => by
    unfold sectorPoint; fun_prop
  refine continuous_if_le (continuous_re.comp continuous_subtype_val) continuous_const
    (Z.continuousOn_planePoint.comp ((hsect p).comp continuous_subtype_val).continuousOn
      fun w hw => mem_closedBall_zero_iff.2 ?_)
    (Z.continuousOn_planePoint.comp
      ((hsect _).comp continuous_subtype_val.neg).continuousOn
      fun w hw => mem_closedBall_zero_iff.2 ?_)
    fun w h => Z.planePoint_sectorPoint_neg w.2 h
  · rw [norm_sectorPoint]; exact Real.exp_le_one_iff.2 hw
  · rw [norm_sectorPoint, neg_re]
    exact Real.exp_le_one_iff.2 (neg_nonpos.2 hw)

/-- The strips are openly embedded. -/
theorem isOpenEmbedding_sideEmb (p : Fin (4 * k)) : IsOpenEmbedding (Z.sideEmb p) := by
  have hbox : IsOpen (sideBox k) :=
    (isOpen_lt continuous_re.abs continuous_const).inter
      (isOpen_lt continuous_im.abs continuous_const)
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap (Z.continuous_sideEmb p)
    (fun w w' h => Subtype.ext ?_) fun V hV => isQuotientMap_quot_mk.isOpen_preimage.1 ?_
  · -- a disc point over `w` is one over `w'`
    have hneg : ∀ {z : ℂ}, z ∈ sideBox k → -z ∈ sideBox k := fun {z} hz => by
      simpa [sideBox] using hz
    have hsep : ∀ {a b : ℂ}, a ∈ sideBox k → b ∈ sideBox k →
        sectorPoint p a ≠ sectorPoint (Z.partner p) b := by
      intro a b ha hb he
      have hre : a.re = b.re := Real.exp_injective (by rw [← norm_sectorPoint, he, norm_sectorPoint])
      have h0 : ∀ q : Fin (4 * k), ∀ z : ℂ, z.re = a.re →
          sectorPoint q z = Real.exp a.re • sectorPoint q (z.im * I) := fun q z hz => by
        rw [sectorPoint, sectorPoint, real_smul, ofReal_exp, ← Complex.exp_add, ← hz]
        congr 1
        apply Complex.ext <;> simp
      rw [h0 p a rfl, h0 _ b hre.symm] at he
      have he' := smul_right_injective ℂ (Real.exp_pos a.re).ne' he
      rw [sectorPoint_eq_sidePoint p (by simp), sectorPoint_eq_sidePoint _ (by simp)] at he'
      have hm : ∀ {z : ℂ}, z ∈ sideBox k →
          1 / 2 + 4 * (k : ℝ) * ((z.im : ℂ) * I).im / (2 * π) ∈ Ico (0 : ℝ) 1 := fun {z} hz =>
        Ioo_subset_Ico_self (sidePlace_mem (p := p) (w := (z.im : ℂ) * I)
          ⟨by simp, by simpa using hz.2⟩)
      exact Z.partner_ne p (eq_of_sidePoint_eq (hm ha) (hm hb) he').1.symm
    have hmem : ∀ v : sideBox k, ∃ z : ℂ, ‖z‖ ≤ 1 ∧ Z.planePoint z = Z.sideEmb p v ∧
        (z = sectorPoint p v ∨ z = sectorPoint (Z.partner p) (-v)) := fun v => by
      rcases le_total (v : ℂ).re 0 with h | h
      · exact ⟨_, by rw [norm_sectorPoint]; exact Real.exp_le_one_iff.2 h,
          ((Z.sideEmb_eq_or p v).1 h).symm, .inl rfl⟩
      · exact ⟨_, by rw [norm_sectorPoint, neg_re]; exact Real.exp_le_one_iff.2 (neg_nonpos.2 h),
          ((Z.sideEmb_eq_or p v).2 h).symm, .inr rfl⟩
    obtain ⟨z, hz, hzw, hz'⟩ := hmem w
    have hm : (⟨z, mem_closedBall_zero_iff.2 hz⟩ : Metric.closedBall (0 : ℂ) 1) ∈
        Quot.mk Z.IsGlued ⁻¹' (Z.sideEmb p '' {w'}) :=
      ⟨w', rfl, h.symm.trans (hzw.symm.trans (Z.planePoint_of_le hz))⟩
    rw [Z.preimage_sideEmb, image_singleton] at hm
    simp only [stripSheets, image_singleton, mem_preimage, mem_union, mem_singleton_iff] at hm
    rcases hm with hm | hm <;> rcases hz' with e | e <;> rw [e] at hm
    · exact injOn_sectorPoint p w.2 w'.2 hm
    · exact absurd hm.symm (hsep w'.2 (hneg w.2))
    · exact absurd hm (hsep w.2 (hneg w'.2))
    · simpa using injOn_sectorPoint _ (hneg w.2) (hneg w'.2) hm
  · refine (congrArg IsOpen (Z.preimage_sideEmb p V)).mpr ?_
    have hopen : ∀ q : Fin (4 * k), IsOpenMap (sectorPoint q) := fun q =>
      isOpenMap_of_hasStrictDerivAt
        (fun w => ((hasStrictDerivAt_id w).add_const _).cexp) fun w => by
          rw [mul_one]; exact Complex.exp_ne_zero _
    have hV' : IsOpen ((↑) '' V : Set ℂ) := hbox.isOpenMap_subtype_val _ hV
    exact (((hopen p) _ hV').union
      ((hopen _) _ ((Homeomorph.neg ℂ).isOpenMap _ hV'))).preimage continuous_subtype_val

/-- The strips of different pairs are disjoint. -/
theorem disjoint_range_sideEmb {p q : Fin (4 * k)} (h : Z.matching p ≠ Z.matching q) :
    Disjoint (range (Z.sideEmb p)) (range (Z.sideEmb q)) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨w, rfl⟩ ⟨w', hw'⟩
  -- both are over one point of the disc
  obtain ⟨z, hz⟩ := Quot.exists_rep (Z.sideEmb p w)
  have h1 : z ∈ Quot.mk Z.IsGlued ⁻¹' (Z.sideEmb p '' {w}) := ⟨w, rfl, hz.symm⟩
  have h2 : z ∈ Quot.mk Z.IsGlued ⁻¹' (Z.sideEmb q '' {w'}) := ⟨w', rfl, hw'.trans hz.symm⟩
  rw [Z.preimage_sideEmb] at h1 h2
  have hr : ∀ {r : Fin (4 * k)} {v : sideBox k}, (z : ℂ) ∈ Z.stripSheets r (Subtype.val '' {v}) →
      ∃ r', Z.matching r' = Z.matching r ∧ ∃ a ∈ sideBox k, (z : ℂ) = sectorPoint r' a := by
    intro r v hv
    simp only [stripSheets, image_singleton, mem_union, mem_singleton_iff] at hv
    rcases hv with hv | hv
    · exact ⟨r, rfl, v, v.2, hv⟩
    · exact ⟨Z.partner r, Z.matching_partner r, -v, by simpa [sideBox] using v.2, hv⟩
  obtain ⟨r, hr1, a, ha, hza⟩ := hr h1
  obtain ⟨r', hr2, b, hb, hzb⟩ := hr h2
  refine h (hr1.symm.trans ((congrArg Z.matching ?_).trans hr2))
  have he := hza.symm.trans hzb
  have hre : a.re = b.re := Real.exp_injective (by rw [← norm_sectorPoint, he, norm_sectorPoint])
  have h0 : ∀ c : ℂ, ∀ t : Fin (4 * k), sectorPoint t c =
      Real.exp c.re • sectorPoint t (c.im * I) := fun c t => by
    rw [sectorPoint, sectorPoint, real_smul, ofReal_exp, ← Complex.exp_add]
    congr 1
    apply Complex.ext <;> simp
  rw [h0 a r, h0 b r', hre] at he
  have he' := smul_right_injective ℂ (Real.exp_pos b.re).ne' he
  rw [sectorPoint_eq_sidePoint r (by simp), sectorPoint_eq_sidePoint r' (by simp)] at he'
  have hm : ∀ {c : ℂ}, c ∈ sideBox k →
      1 / 2 + 4 * (k : ℝ) * ((c.im : ℂ) * I).im / (2 * π) ∈ Ico (0 : ℝ) 1 := fun {c} hc =>
    Ioo_subset_Ico_self (sidePlace_mem (p := r) (w := (c.im : ℂ) * I)
      ⟨by simp, by simpa using hc.2⟩)
  exact (eq_of_sidePoint_eq (hm ha) (hm hb) he').1

/-- A real number of absolute value at most `log 2` is in the strip. -/
theorem ofReal_mem_sideBox (p : Fin (4 * k)) {s : ℝ} (hs : |s| ≤ Real.log 2) :
    (s : ℂ) ∈ sideBox k := by
  refine ⟨by simpa using hs.trans_lt (Real.log_two_lt_d9.trans (by norm_num)), ?_⟩
  have : (0 : ℝ) < 4 * k := by
    have := p.2
    exact_mod_cast show 0 < 4 * k by omega
  simpa using div_pos Real.pi_pos this

/-- The core of a handle is the middle segment of the strip of either of its points. -/
theorem handleCore_eq {i : Fin (2 * k)} {p : Fin (4 * k)} (hp : Z.matching p = i) :
    Surface.handleCore Z i =
      Z.sideEmb p '' {w | (w : ℂ).im = 0 ∧ |(w : ℂ).re| ≤ Real.log 2} := by
  have hq : ∀ (q : Fin (4 * k)) {r : ℝ}, r ∈ Icc (1 / 2 : ℝ) 1 →
      Surface.polar Z r (((q : ℝ) + 1 / 2) / (4 * k)) =
        Z.planePoint (sectorPoint q (Real.log r : ℂ)) := by
    intro q r hr
    rw [Z.polar_eq_planePoint ⟨by linarith [hr.1], hr.2⟩, sectorPoint, Complex.exp_add,
      ← ofReal_exp, Real.exp_log (by linarith [hr.1]), midAngle, mul_div_assoc]
  ext x
  constructor
  · rintro ⟨q, r, hqi, hr, rfl⟩
    have hl : Real.log r ≤ 0 := Real.log_nonpos (by linarith [hr.1]) hr.2
    have habs : |Real.log r| ≤ Real.log 2 := by
      rw [abs_of_nonpos hl, ← Real.log_inv]
      refine Real.log_le_log (inv_pos.2 (by linarith [hr.1])) ?_
      rw [inv_le_comm₀ (by linarith [hr.1]) two_pos]
      linarith [hr.1]
    rw [hq q hr]
    rcases Z.eq_or_eq_partner (hqi.trans hp.symm) with rfl | rfl
    · exact ⟨⟨_, ofReal_mem_sideBox q habs⟩, ⟨by simp, by simpa⟩,
        (Z.sideEmb_eq_or _ _).1 (by simpa)⟩
    · refine ⟨⟨((-Real.log r : ℝ) : ℂ), ofReal_mem_sideBox p (by simpa)⟩,
        ⟨by simp, by simpa⟩, ?_⟩
      rw [(Z.sideEmb_eq_or _ _).2 (by simpa)]
      simp
  · rintro ⟨⟨w, hw⟩, ⟨him, hre⟩, rfl⟩
    change w.im = 0 at him
    change |w.re| ≤ Real.log 2 at hre
    obtain ⟨s, rfl⟩ : ∃ s : ℝ, (s : ℂ) = w := ⟨w.re, Complex.ext (by simp) (by simp [him])⟩
    simp only [ofReal_re] at hre
    have hr : Real.exp (-|s|) ∈ Icc (1 / 2 : ℝ) 1 := by
      refine ⟨?_, Real.exp_le_one_iff.2 (neg_nonpos.2 (abs_nonneg _))⟩
      rw [Real.exp_neg, one_div]
      gcongr
      exact (Real.exp_le_exp.2 hre).trans_eq (Real.exp_log two_pos)
    rcases le_total s 0 with h | h
    · refine ⟨p, _, hp, hr, ?_⟩
      rw [hq p hr, (Z.sideEmb_eq_or _ _).1 (by simpa), Real.log_exp, abs_of_nonpos h, neg_neg]
    · refine ⟨Z.partner p, _, (Z.matching_partner p).trans hp, hr, ?_⟩
      rw [hq _ hr, (Z.sideEmb_eq_or _ _).2 (by simpa), Real.log_exp, abs_of_nonneg h]
      simp

end BorderedFloer.PointedMatchedCircle
