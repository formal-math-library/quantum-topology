/-
An annulus that spans a disc system straight, cut into squares by the slabs.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Compression.CutBalls
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Crossing
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Vertical.BallChambers
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Vertical.Walls
import Canon.Lemmas.SkeinStructure.Guts.SquareRim
import Canon.Lemmas.Topology.FiniteUnionComponents

/-!
# Spanning bands

A spanning band is an annulus that meets the slabs of a disc system only in strips over chords
from rim to rim, two consecutive strips being on different sides.  Outside the open slabs it
consists of one square between each two consecutive strips, and each square divides its ball
into two balls.

## Main definitions

* `SkeinStructure.Guts.SpanningBand`: the strips of an annulus.
* `SkeinStructure.Guts.SpanningBand.piece`: the square after a strip.

## Main results

* `SkeinStructure.Guts.SpanningBand.connectedComponentIn_piece`.
* `SkeinStructure.Guts.SpanningBand.exists_sides_piece`.
* `SkeinStructure.Guts.SpanningBand.forall_of_next`.
-/

open Set Topology Metric TopManifold BallCut
open scoped unitInterval Real

noncomputable section

namespace SkeinStructure.Guts

variable {X : Type*} [TopologicalSpace X] {P : Set X} {m : ℕ}

/-- An annulus that is the product of its chords in the slabs up to height `2`, with the gaps
between consecutive ones. -/
structure SpanningBand (D : DiscSystem P m) (c : C(Circle × I, X)) where
  /-- The parameters of the middles of the strips. -/
  times : Set Circle
  /-- The disc of a strip. -/
  disc : times → Fin m
  /-- The chord of a strip. -/
  chord : times → C(I, closedBall (0 : ℂ) 1)
  /-- The direction of a strip. -/
  sign : times → ℝ
  /-- The angle of a unit of height. -/
  width : ℝ
  /-- The angle to the following strip. -/
  gap : times → ℝ
  /-- The following strip. -/
  next : times → times
  finite : times.Finite
  nonempty : times.Nonempty
  isEmbedding : IsEmbedding c
  mem_iff : ∀ p, c p ∈ P ↔ p.2 = 0 ∨ p.2 = 1
  width_pos : 0 < width
  sign_eq : ∀ w, sign w = 1 ∨ sign w = -1
  norm_chord : ∀ w s, ‖(chord w s : ℂ)‖ = 1 ↔ s = 0 ∨ s = 1
  eq_slab : ∀ (w : times) (t : ℝ), |t| ≤ 2 → ∀ s,
    c (w * Circle.exp (width * t), s) = D.slab (disc w) (chord w s, sign w * t)
  eq_of_slab : ∀ i z (t : ℝ), |t| ≤ 2 → ∀ p, c p = D.slab i (z, t) →
    ∃ w, disc w = i ∧ chord w p.2 = z ∧ p.1 = w * Circle.exp (width * (sign w * t))
  gap_le : ∀ w, gap w ≤ 2 * π
  two_width_lt : ∀ w, 2 * width < gap w
  coe_next : ∀ w, (next w : Circle) = w * Circle.exp (gap w)
  notMem_gap : ∀ w, ∀ v ∈ Ioo 0 (gap w), (w : Circle) * Circle.exp v ∉ times
  exists_between : ∀ z : Circle,
    (∀ (w : times) (t : ℝ), |t| < 1 → z ≠ w * Circle.exp (width * t)) →
    ∃ w : times, ∃ u ∈ Icc width (gap w - width), z = w * Circle.exp u
  side_ne : ∀ w, (disc w, decide (sign w = 1)) ≠ (disc (next w), !decide (sign (next w) = 1))

namespace SpanningBand

variable {D : DiscSystem P m} {c : C(Circle × I, X)} (K : SpanningBand D c)

/-- The side of the disc on which the annulus leaves a strip. -/
def post (w : K.times) : Bool :=
  decide (K.sign w = 1)

/-- The height of the side left through. -/
theorem height_post (w : K.times) : DiscSystem.height (K.post w) = K.sign w := by
  rcases K.sign_eq w with h | h <;> norm_num [post, DiscSystem.height, h]

/-- The height of the side entered through. -/
theorem height_pre (w : K.times) : DiscSystem.height (!K.post w) = -K.sign w := by
  rw [← height_post]
  cases K.post w <;> simp [DiscSystem.height]

/-- The gaps are positive. -/
theorem gap_pos (w : K.times) : 0 < K.gap w :=
  (mul_pos two_pos K.width_pos).trans (K.two_width_lt w)

/-- Within a gap only its two ends are strips. -/
theorem eq_of_mem_times {w v : K.times} {u : ℝ} (hu : u ∈ Icc 0 (K.gap w))
    (h : (v : Circle) = w * Circle.exp u) : (u = 0 ∧ v = w) ∨ (u = K.gap w ∧ v = K.next w) := by
  rcases hu.1.eq_or_lt with rfl | h0
  · exact Or.inl ⟨rfl, Subtype.ext (by simpa using h)⟩
  rcases hu.2.eq_or_lt with rfl | h1
  · exact Or.inr ⟨rfl, Subtype.ext (h.trans (K.coe_next w).symm)⟩
  · exact absurd (h ▸ v.2) (K.notMem_gap w u ⟨h0, h1⟩)

/-- A point inside the gaps is so in one way only. -/
theorem gap_unique {w v : K.times} {u u' : ℝ} (hu : u ∈ Ioo 0 (K.gap w))
    (hu' : u' ∈ Ioo 0 (K.gap v)) (h : (w : Circle) * Circle.exp u = v * Circle.exp u') :
    w = v ∧ u = u' := by
  wlog hle : u' ≤ u generalizing w v u u'
  · obtain ⟨h1, h2⟩ := this hu' hu h.symm (le_of_not_ge hle)
    exact ⟨h1.symm, h2.symm⟩
  have h' : (v : Circle) = w * Circle.exp (u - u') := by
    rw [sub_eq_add_neg, Circle.exp_add, ← mul_assoc, h, mul_assoc, ← Circle.exp_add]
    simp
  rcases K.eq_of_mem_times ⟨sub_nonneg.2 hle, by linarith [hu.2, hu'.1]⟩ h' with ⟨e, hv⟩ | ⟨e, -⟩
  · exact ⟨hv.symm, by linarith⟩
  · linarith [hu.2, hu'.1]

/-- A point of the closed strips is so in one way only. -/
theorem strip_unique {w v : K.times} {t t' : ℝ} (ht : |t| ≤ 1) (ht' : |t'| ≤ 1)
    (h : (w : Circle) * Circle.exp (K.width * t) = v * Circle.exp (K.width * t')) :
    w = v ∧ t = t' := by
  wlog hle : t' ≤ t generalizing w v t t'
  · obtain ⟨h1, h2⟩ := this ht' ht h.symm (le_of_not_ge hle)
    exact ⟨h1.symm, h2.symm⟩
  have h' : (v : Circle) = w * Circle.exp (K.width * (t - t')) := by
    rw [mul_sub, sub_eq_add_neg, Circle.exp_add, ← mul_assoc, h, mul_assoc, ← Circle.exp_add]
    simp
  have hw := K.two_width_lt w
  have h2 : K.width * (t - t') ≤ 2 * K.width := by
    rw [mul_comm 2 K.width]
    exact mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 ht).2, (abs_le.1 ht').1]) K.width_pos.le
  rcases K.eq_of_mem_times ⟨mul_nonneg K.width_pos.le (sub_nonneg.2 hle), by linarith⟩ h' with
    ⟨e, hv⟩ | ⟨e, -⟩
  · exact ⟨hv.symm, sub_eq_zero.1 ((mul_eq_zero.1 e).resolve_left K.width_pos.ne')⟩
  · linarith

/-- A closed strip and the middle of a gap share only the ends of the latter. -/
theorem strip_gap {w v : K.times} {t u : ℝ} (ht : |t| ≤ 1)
    (hu : u ∈ Icc K.width (K.gap v - K.width))
    (h : (w : Circle) * Circle.exp (K.width * t) = v * Circle.exp u) :
    (w = v ∧ t = 1 ∧ u = K.width) ∨ (w = K.next v ∧ t = -1 ∧ u = K.gap v - K.width) := by
  have h' : (w : Circle) = v * Circle.exp (u - K.width * t) := by
    rw [sub_eq_add_neg, Circle.exp_add, ← mul_assoc, ← h, mul_assoc, ← Circle.exp_add]
    simp
  have hη := K.width_pos
  obtain ⟨h1, h2⟩ := abs_le.1 ht
  have hb : -K.width ≤ K.width * t ∧ K.width * t ≤ K.width :=
    ⟨by nlinarith, mul_le_of_le_one_right hη.le h2⟩
  rcases K.eq_of_mem_times ⟨by linarith [hu.1], by linarith [hu.2]⟩ h' with ⟨e, rfl⟩ | ⟨e, rfl⟩
  · have : t = 1 := mul_left_cancel₀ hη.ne' (show K.width * t = K.width * 1 by linarith [hu.1])
    exact Or.inl ⟨rfl, this, by subst this; linarith⟩
  · have : t = -1 := mul_left_cancel₀ hη.ne' (show K.width * t = K.width * -1 by linarith [hu.2])
    exact Or.inr ⟨rfl, this, by subst this; linarith⟩

/-- The angle of a parameter in a gap. -/
def angle (w : K.times) (x : I) : ℝ :=
  K.width + (x : ℝ) * (K.gap w - 2 * K.width)

/-- The angles of a gap run between the strips. -/
theorem angle_mem (w : K.times) (x : I) : K.angle w x ∈ Icc K.width (K.gap w - K.width) := by
  have := K.two_width_lt w
  constructor <;> simp only [angle] <;> nlinarith [x.2.1, x.2.2]

/-- The angles of a gap are inside it. -/
theorem angle_mem_Ioo (w : K.times) (x : I) : K.angle w x ∈ Ioo 0 (K.gap w) := by
  obtain ⟨h1, h2⟩ := K.angle_mem w x
  exact ⟨K.width_pos.trans_le h1, by linarith [K.width_pos]⟩

/-- Different parameters have different angles. -/
theorem angle_injective (w : K.times) : Function.Injective (K.angle w) := fun x y h => by
  refine Subtype.ext (mul_right_cancel₀ (sub_ne_zero.2 (K.two_width_lt w).ne') ?_)
  simp only [angle, add_right_inj] at h
  exact h

/-- The square between a strip and the following one. -/
def piece (w : K.times) : C(I × I, X) :=
  c.comp ⟨fun p => ((w : Circle) * Circle.exp (K.angle w p.1), p.2),
    ((continuous_const.mul (Circle.exp.continuous.comp (by unfold angle; fun_prop))).prodMk
      continuous_snd)⟩

/-- The value of a square. -/
theorem piece_apply (w : K.times) (p : I × I) :
    K.piece w p = c ((w : Circle) * Circle.exp (K.angle w p.1), p.2) :=
  rfl

/-- The squares are embedded and disjoint. -/
theorem eq_of_piece_eq {w v : K.times} {p q : I × I} (h : K.piece w p = K.piece v q) :
    w = v ∧ p = q := by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (K.isEmbedding.injective h)
  obtain ⟨rfl, e⟩ := K.gap_unique (K.angle_mem_Ioo w p.1) (K.angle_mem_Ioo v q.1) h1
  exact ⟨rfl, Prod.ext (K.angle_injective w e) h2⟩

/-- The squares are embedded. -/
theorem injective_piece (w : K.times) : Function.Injective (K.piece w) :=
  fun _ _ h => (K.eq_of_piece_eq h).2

/-- A square starts on the side left through. -/
theorem piece_zero (w : K.times) (u : I) :
    K.piece w (0, u) = D.side (K.disc w) (K.post w) (K.chord w u) := by
  have := K.eq_slab w 1 (by norm_num) u
  rw [mul_one, mul_one] at this
  rw [piece_apply, angle, Icc.coe_zero, zero_mul, add_zero, this, DiscSystem.side, height_post]

/-- A square ends on the side entered through. -/
theorem piece_one (w : K.times) (u : I) :
    K.piece w (1, u) =
      D.side (K.disc (K.next w)) (!K.post (K.next w)) (K.chord (K.next w) u) := by
  have h := K.eq_slab (K.next w) (-1) (by norm_num) u
  rw [mul_neg_one, mul_neg_one, K.coe_next, mul_assoc, ← Circle.exp_add] at h
  rw [piece_apply, angle, Icc.coe_one, one_mul, DiscSystem.side, height_pre, ← h]
  congr 4
  ring

/-- A square meets the sides in its two ends only. -/
theorem eq_of_piece_eq_side {w : K.times} {p : I × I} {i : Fin m} {b : Bool}
    {z : closedBall (0 : ℂ) 1} (h : K.piece w p = D.side i b z) :
    (p.1 = 0 ∧ i = K.disc w ∧ b = K.post w ∧ z = K.chord w p.2) ∨
      (p.1 = 1 ∧ i = K.disc (K.next w) ∧ b = (!K.post (K.next w)) ∧
        z = K.chord (K.next w) p.2) := by
  have hb : |DiscSystem.height b| = 1 := by cases b <;> simp [DiscSystem.height]
  obtain ⟨v, -, -, hv⟩ := K.eq_of_slab i z (DiscSystem.height b) (by rw [hb]; norm_num) _ h
  dsimp only [ContinuousMap.coe_mk] at hv
  have hs : |K.sign v * DiscSystem.height b| ≤ 1 := by
    rcases K.sign_eq v with e | e <;> simp [e, hb]
  obtain ⟨x, u⟩ := p
  rcases K.strip_gap hs (K.angle_mem w x) hv.symm with ⟨-, -, e⟩ | ⟨-, -, e⟩
  · obtain rfl : x = 0 := K.angle_injective w (e.trans (by simp [angle]))
    rw [piece_zero] at h
    obtain ⟨h1, h2⟩ := DiscSystem.side_inj h
    exact Or.inl ⟨rfl, (congrArg Prod.fst h1).symm, (congrArg Prod.snd h1).symm, h2.symm⟩
  · obtain rfl : x = 1 := K.angle_injective w (e.trans (by simp [angle]; ring))
    rw [piece_one] at h
    obtain ⟨h1, h2⟩ := DiscSystem.side_inj h
    exact Or.inr ⟨rfl, (congrArg Prod.fst h1).symm, (congrArg Prod.snd h1).symm, h2.symm⟩

/-- The squares are in the balls. -/
theorem piece_mem_cut (w : K.times) (p : I × I) : K.piece w p ∈ D.cut := by
  rintro i ⟨⟨z, t⟩, ht, h⟩
  have ht' : |t| < 1 := abs_lt.2 ht
  obtain ⟨v, -, -, hv⟩ := K.eq_of_slab i z t (by linarith) _ h.symm
  dsimp only [ContinuousMap.coe_mk] at hv
  have hs : |K.sign v * t| = |t| := by rcases K.sign_eq v with e | e <;> simp [e]
  rcases K.strip_gap (hs ▸ ht'.le) (K.angle_mem w p.1) hv.symm with ⟨-, e, -⟩ | ⟨-, e, -⟩ <;>
    (rw [e] at hs; norm_num at hs; linarith)

/-- A point of the annulus off the open strips is in a square. -/
theorem exists_piece_eq {p : Circle × I} (hp : c p ∈ D.cut) :
    ∃ (w : K.times) (x : I), K.piece w (x, p.2) = c p := by
  obtain ⟨w, u, hu, hz⟩ := K.exists_between p.1 fun w t ht he => by
    have h := K.eq_slab w t (by linarith) p.2
    rw [← he, Prod.mk.eta] at h
    refine hp (K.disc w) ⟨_, ?_, h.symm⟩
    refine abs_lt.1 (show |K.sign w * t| < 1 from ?_)
    rcases K.sign_eq w with e | e <;> simpa [e] using ht
  have hd : 0 < K.gap w - 2 * K.width := sub_pos.2 (K.two_width_lt w)
  refine ⟨w, ⟨(u - K.width) / (K.gap w - 2 * K.width), div_nonneg (by linarith [hu.1]) hd.le,
    (div_le_one hd).2 (by linarith [hu.2])⟩, ?_⟩
  rw [piece_apply, angle, div_mul_cancel₀ _ hd.ne', add_sub_cancel, ← hz]

/-- The squares are what the annulus has in the balls. -/
theorem range_inter_cut : range c ∩ D.cut = ⋃ w, range (K.piece w) := by
  ext x
  constructor
  · rintro ⟨⟨p, rfl⟩, hp⟩
    obtain ⟨w, x, hx⟩ := K.exists_piece_eq hp
    exact mem_iUnion.2 ⟨w, _, hx⟩
  · intro hx
    obtain ⟨w, p, rfl⟩ := mem_iUnion.1 hx
    exact ⟨mem_range_self _, K.piece_mem_cut w p⟩

/-- The squares are preconnected. -/
theorem isPreconnected_piece (w : K.times) : IsPreconnected (range (K.piece w)) :=
  isPreconnected_range (K.piece w).continuous

/-- The squares are the components of what the annulus has in the balls. -/
theorem connectedComponentIn_piece [T2Space X] (w : K.times) (p : I × I) :
    connectedComponentIn (range c ∩ D.cut) (K.piece w p) = range (K.piece w) := by
  have := K.finite.to_subtype
  rw [K.range_inter_cut]
  refine connectedComponentIn_iUnion_eq_of_pairwise_disjoint
    (fun v => isConnected_range (K.piece v).continuous)
    (fun v => (isCompact_range (K.piece v).continuous).isClosed) ?_ (mem_range_self p)
  exact fun v v' hne => disjoint_left.2 fun x ⟨q, hq⟩ ⟨q', hq'⟩ =>
    hne (K.eq_of_piece_eq (hq.trans hq'.symm)).1

/-- A property passed on to the following strip holds for all strips. -/
theorem forall_of_next {Q : K.times → Prop} {w₀ : K.times} (h0 : Q w₀)
    (hnext : ∀ w, Q w → Q (K.next w)) (v : K.times) : Q v := by
  have := K.finite.to_subtype
  have hθ : ∀ w : K.times, ∃ θ ∈ Ico (0 : ℝ) (2 * π), (w : Circle) * Circle.exp θ = v := by
    intro w
    obtain ⟨t, ht⟩ := Circle.exp_surjective ((w : Circle)⁻¹ * v)
    refine ⟨toIcoMod Real.two_pi_pos 0 t, by simpa using toIcoMod_mem_Ico Real.two_pi_pos 0 t, ?_⟩
    rw [show Circle.exp (toIcoMod Real.two_pi_pos 0 t) = Circle.exp t from
      Circle.exp_eq_exp.2 ⟨-toIcoDiv Real.two_pi_pos 0 t, by
        rw [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul]; push_cast; ring⟩, ht]
    simp
  choose θ hθ hθv using hθ
  obtain ⟨⟨w, hw⟩, -, hmin⟩ := Set.exists_min_image (univ : Set {w : K.times // Q w})
    (fun w => θ w.1) finite_univ ⟨⟨w₀, h0⟩, trivial⟩
  rcases lt_or_ge (θ w) (K.gap w) with hlt | hge
  · rcases K.eq_of_mem_times ⟨(hθ w).1, hlt.le⟩ (hθv w).symm with ⟨-, rfl⟩ | ⟨-, rfl⟩
    exacts [hw, hnext w hw]
  · have h := hmin ⟨K.next w, hnext w hw⟩ trivial
    have hnw : (K.next w : Circle) * Circle.exp (θ w - K.gap w) = v := by
      rw [K.coe_next, mul_assoc, ← Circle.exp_add, add_sub_cancel, hθv w]
    have he : θ (K.next w) = θ w - K.gap w := by
      obtain ⟨l, hl⟩ := Circle.exp_eq_exp.1 (mul_left_cancel ((hθv (K.next w)).trans hnw.symm))
      have h1 : (l : ℝ) < 1 := by
        nlinarith [(hθ (K.next w)).2, (hθ w).2, K.gap_pos w, Real.two_pi_pos]
      have h2 : (-1 : ℝ) < l := by
        nlinarith [(hθ (K.next w)).1, (hθ w).2, K.gap_pos w, Real.two_pi_pos]
      norm_cast at h1 h2
      obtain rfl : l = 0 := by omega
      simpa using hl
    exact absurd h (not_le.2 (by dsimp only; linarith [K.gap_pos w]))

/-- The chords are arcs. -/
theorem injective_chord (w : K.times) : Function.Injective (K.chord w) := fun s s' h => by
  have h1 := K.eq_slab w 0 (by norm_num) s
  have h2 := K.eq_slab w 0 (by norm_num) s'
  rw [h, ← h2] at h1
  exact congrArg Prod.snd (K.isEmbedding.injective h1)

/-- Different chords in one disc are disjoint. -/
theorem disjoint_chord {w v : K.times} (hne : w ≠ v) (hd : K.disc w = K.disc v) :
    Disjoint (range (K.chord w)) (range (K.chord v)) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨s, rfl⟩ ⟨s', hs'⟩
  have h1 := K.eq_slab w 0 (by norm_num) s
  have h2 := K.eq_slab v 0 (by norm_num) s'
  rw [mul_zero, mul_zero] at h1 h2
  rw [← hd, hs', ← h1] at h2
  exact hne (Subtype.ext (by simpa using congrArg Prod.fst (K.isEmbedding.injective h2).symm))

/-- The ends of a chord are in edges. -/
theorem chord_mem_edges (w : K.times) {s : I} (hs : s = 0 ∨ s = 1) :
    K.chord w s ∈ D.edges (K.disc w) := by
  have h1 := K.eq_slab w 0 (by norm_num) s
  have h2 := (K.mem_iff ((w : Circle) * Circle.exp (K.width * 0), s)).2 hs
  rw [h1, D.slab_mem_iff] at h2
  exact h2

variable [T2Space X]

/-- **A square divides its ball into two balls.** -/
theorem exists_sides_piece (hM : IsTopologicalManifold 3 X) {e : (Circle × I) × ℝ → X}
    (he : IsOpenEmbedding e) (her : (range fun p => e (p, 0)) = range c) (w : K.times) :
    ∃ A₁ A₂ : Set X,
      IsBallPair (ℂ × ℝ) A₁ ((boundary 3 X ∪ ⋃ l, ⋃ b, range (D.side l b)) ∪ range (K.piece w)) ∧
      IsBallPair (ℂ × ℝ) A₂ ((boundary 3 X ∪ ⋃ l, ⋃ b, range (D.side l b)) ∪ range (K.piece w)) ∧
      A₁ ∪ A₂ = connectedComponentIn D.cut (K.piece w (0, 0)) ∧
      A₁ ∩ A₂ = range (K.piece w) := by
  have := K.finite.to_subtype
  have := (isTopologicalManifold_circle.prod_one
    isTopologicalManifold_unitInterval).locallyPathConnectedSpace
  obtain ⟨ψ, -⟩ := exists_squareChart
  let v : Fin 2 → K.times := ![w, K.next w]
  let β : Fin 2 → Fin m × Bool :=
    ![(K.disc w, K.post w), (K.disc (K.next w), !K.post (K.next w))]
  have hend : ∀ k : Fin 2, (β k).1 = K.disc (v k) ∧
      ∀ u, ∃ x : I, D.side (β k).1 (β k).2 (K.chord (v k) u) = K.piece w (x, u) := by
    intro k
    fin_cases k
    exacts [⟨rfl, fun u => ⟨0, (K.piece_zero w u).symm⟩⟩,
      ⟨rfl, fun u => ⟨1, (K.piece_one w u).symm⟩⟩]
  obtain ⟨d, hd, hdB, hdo, hd0⟩ := D.exists_wallCollar he
    (by rw [her]; exact K.connectedComponentIn_piece w (0, 0))
    (ψ.symm.trans ((K.piece w).continuous.isClosedEmbedding
      (K.injective_piece w)).isEmbedding.toHomeomorph)
    β (fun k => K.chord (v k))
    (fun k => ((K.chord (v k)).continuous.isClosedEmbedding (K.injective_chord _)).isEmbedding)
    (fun k => K.norm_chord (v k))
    (fun k u => let ⟨x, hx⟩ := (hend k).2 u; hx ▸ mem_range_self _)
    (fun k l hkl h => by
      fin_cases k <;> fin_cases l <;>
        first | exact absurd rfl hkl | exact absurd h (K.side_ne w) |
          exact absurd h.symm (K.side_ne w))
    (by
      rintro _ ⟨p, rfl⟩ i b z hz
      rcases K.eq_of_piece_eq_side hz.symm with ⟨-, rfl, rfl, rfl⟩ | ⟨-, rfl, rfl, rfl⟩
      exacts [⟨0, rfl, mem_range_self _⟩, ⟨1, rfl, mem_range_self _⟩])
    (fun k => by
      refine ⟨(⋃ l ∈ {l | l ≠ v k ∧ K.disc l = K.disc (v k)}, range (K.chord l))ᶜ,
        ((toFinite _).isClosed_biUnion fun l _ =>
          (isCompact_range (K.chord l).continuous).isClosed).isOpen_compl, ?_, fun z hz t ht => ?_⟩
      · rintro _ ⟨u, rfl⟩ h
        obtain ⟨l, ⟨hl, hl'⟩, hm⟩ := mem_iUnion₂.1 h
        exact disjoint_left.1 (K.disjoint_chord hl hl') hm (mem_range_self u)
      have hb : |t| ≤ 2 := by
        have h1 : |DiscSystem.height (β k).2| = 1 := by cases (β k).2 <;> simp [DiscSystem.height]
        linarith [abs_sub_abs_le_abs_sub t (DiscSystem.height (β k).2)]
      rw [(hend k).1, her]
      constructor
      · rintro ⟨p, hp⟩
        obtain ⟨l, hl, rfl, -⟩ := K.eq_of_slab _ _ _ hb p hp
        by_contra hne
        exact hz (mem_iUnion₂.2 ⟨l, ⟨fun e => hne (e ▸ mem_range_self _), hl⟩, mem_range_self _⟩)
      · rintro ⟨u, rfl⟩
        refine ⟨((v k : Circle) * Circle.exp (K.width * (K.sign (v k) * t)), u), ?_⟩
        rw [K.eq_slab _ _ (by rcases K.sign_eq (v k) with e | e <;> simpa [e] using hb) u,
          ← mul_assoc]
        rcases K.sign_eq (v k) with e | e <;> simp [e])
  have hball := DiscSystem.isBallPair_component hM (K.piece_mem_cut w (0, 0))
  let d' : closedBall (0 : ℂ) 1 × ℝ → connectedComponentIn D.cut (K.piece w (0, 0)) :=
    codRestrict d _ fun p => hdB (mem_range_self p)
  have hd' : IsOpenEmbedding d' := by
    refine ⟨hd.codRestrict _ _, ?_⟩
    convert hdo.preimage (continuous_inclusion (connectedComponentIn_subset D.cut
      (K.piece w (0, 0)))) using 1
    ext y
    exact ⟨fun ⟨p, hp⟩ => ⟨p, congrArg Subtype.val hp⟩, fun ⟨p, hp⟩ => ⟨p, Subtype.ext hp⟩⟩
  obtain ⟨A₁, A₂, h1, h2, h3, h4⟩ := exists_sides_of_disc hball hd'
    (mem_sphere_iff_of_isOpenEmbedding hball hd')
  exact ⟨A₁, A₂, hd0 ▸ h1, hd0 ▸ h2, h3, h4.trans hd0⟩

end SpanningBand

end SkeinStructure.Guts

end
