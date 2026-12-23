/-
Windows on rounded integer polygons.
-/
import Canon.Knot.BallSurface.Proofs.Khovanov.PolygonFrame
import Canon.Lemmas.FloerApplications.HaydenSundberg.WindowStrands

/-!
# Windows on rounded integer polygons

A window with integer data fits integer polygons if every vertex is clear of it and every edge
misses it, stays in a middle strip or crosses it as one of its two strands.  This is decided by
comparisons of integers.  A link that is at the points of the polygons except near the vertices
then has the two strands in the window outside any set that contains the strip.

## Main definitions

* `FarFloer.HaydenSundberg.IntWindow`, `FarFloer.HaydenSundberg.IntWindow.Fits`.

## Main results

* `FarFloer.HaydenSundberg.IntWindow.Fits.hasStrands`.
-/

noncomputable section

open Diagram Diagram.IntPolygons Set
open scoped Manifold

namespace FarFloer.HaydenSundberg

/-- The affine bijection that turns the window upright onto the rectangle about `(x₀, y₀)` with
the half height `a` and the unit of length `b`. -/
def windowAffine (x₀ y₀ a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) : (EuclideanSpace ℝ (Fin 2)) ≃ᵃ[ℝ]
    (EuclideanSpace ℝ (Fin 2)) where
  toFun v := !₂[x₀ + b * v 1, y₀ + a * v 0]
  invFun w := !₂[(w 1 - y₀) / a, (w 0 - x₀) / b]
  left_inv v := by ext i; fin_cases i <;> simp [ha, hb]
  right_inv w := by ext i; fin_cases i <;> simp <;> field_simp <;> ring
  linear :=
    { toFun := fun v => !₂[b * v 1, a * v 0]
      invFun := fun w => !₂[w 1 / a, w 0 / b]
      map_add' := fun v w => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r v => by ext i; fin_cases i <;> simp <;> ring
      left_inv := fun v => by ext i; fin_cases i <;> simp [ha, hb]
      right_inv := fun w => by ext i; fin_cases i <;> simp <;> field_simp }
  map_vadd' p v := by ext i; fin_cases i <;> simp <;> ring

theorem windowAffine_symm_apply (x₀ y₀ a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0)
    (w : EuclideanSpace ℝ (Fin 2)) :
    (windowAffine x₀ y₀ a b ha hb).symm w = !₂[(w 1 - y₀) / a, (w 0 - x₀) / b] :=
  rfl

/-- A window with integer data: the centre, the half height, half the unit of length across,
the distance of the strands from the middle line and their height in space.  The sign of `β`
tells the directions of the strands. -/
structure IntWindow where
  /-- The first coordinate of the centre. -/
  x₀ : ℤ
  /-- The second coordinate of the centre. -/
  y₀ : ℤ
  /-- The half height. -/
  a : ℤ
  /-- Half the unit of length across. -/
  β : ℤ
  /-- The distance of the strands from the middle line. -/
  cI : ℤ
  /-- The height of the strands. -/
  z : ℤ

namespace IntWindow

variable (W : IntWindow) {k : ℕ} {m : Fin k → ℕ}
  (u : (j : Fin k) → Fin (m j + 1) → ℤ × ℤ × ℤ)

/-- The point is clear of the window. -/
abbrev Clear (P : ℤ × ℤ × ℤ) : Prop :=
  3 * |W.β| < |P.1 - W.x₀| ∨ W.a < |P.2.1 - W.y₀|

/-- The segment misses the window on one side. -/
abbrev Misses (P Q : ℤ × ℤ × ℤ) : Prop :=
  (3 * |W.β| < P.1 - W.x₀ ∧ 3 * |W.β| < Q.1 - W.x₀) ∨
    (P.1 - W.x₀ < -(3 * |W.β|) ∧ Q.1 - W.x₀ < -(3 * |W.β|)) ∨
    (W.a < P.2.1 - W.y₀ ∧ W.a < Q.2.1 - W.y₀) ∨
    (P.2.1 - W.y₀ < -W.a ∧ Q.2.1 - W.y₀ < -W.a)

/-- The segment stays in the strip of half height `s`. -/
abbrev InStrip (s : ℤ) (P Q : ℤ × ℤ × ℤ) : Prop :=
  |P.2.1 - W.y₀| ≤ s ∧ |Q.2.1 - W.y₀| ≤ s

/-- The segment is the strand at the distance `σ * W.cI` from the middle line, run through in
the direction of the window. -/
abbrev IsStrand (σ : ℤ) (P Q : ℤ × ℤ × ℤ) : Prop :=
  P.2.1 - W.y₀ = σ * W.cI ∧ Q.2.1 - W.y₀ = σ * W.cI ∧ P.2.2 = W.z ∧ Q.2.2 = W.z ∧
    (if 0 < σ * W.β then P.1 - W.x₀ < -(3 * |W.β|) ∧ 3 * |W.β| < Q.1 - W.x₀
      else Q.1 - W.x₀ < -(3 * |W.β|) ∧ 3 * |W.β| < P.1 - W.x₀)

/-- The window fits the polygons, with the strip of half height `s` left to other bands. -/
structure Fits (s : ℤ) : Prop where
  /-- The strands are apart. -/
  cI_pos : 0 < W.cI
  /-- The strands are inside. -/
  cI_lt : W.cI < W.a
  /-- The window has width. -/
  β_ne : W.β ≠ 0
  /-- The strip is between the strands. -/
  lt_cI : s < W.cI
  /-- The vertices are clear. -/
  vertex : ∀ p : Σ j : Fin k, Fin (m j + 1), W.Clear (tail u p)
  /-- The edges miss the window, stay in the strip or are strands. -/
  edge : ∀ p, W.Misses (tail u p) (head u p) ∨ W.InStrip s (tail u p) (head u p) ∨
    W.IsStrand 1 (tail u p) (head u p) ∨ W.IsStrand (-1) (tail u p) (head u p)
  /-- There is a strand above the middle line. -/
  top : ∃ p, W.IsStrand 1 (tail u p) (head u p)
  /-- There is a strand below it. -/
  bottom : ∃ p, W.IsStrand (-1) (tail u p) (head u p)

instance (s : ℤ) : Decidable (W.Fits u s) :=
  decidable_of_iff (0 < W.cI ∧ W.cI < W.a ∧ W.β ≠ 0 ∧ s < W.cI ∧
      (∀ p : Σ j : Fin k, Fin (m j + 1), W.Clear (tail u p)) ∧
      (∀ p, W.Misses (tail u p) (head u p) ∨ W.InStrip s (tail u p) (head u p) ∨
        W.IsStrand 1 (tail u p) (head u p) ∨ W.IsStrand (-1) (tail u p) (head u p)) ∧
      (∃ p, W.IsStrand 1 (tail u p) (head u p)) ∧ ∃ p, W.IsStrand (-1) (tail u p) (head u p))
    ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ => ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩,
      fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ => ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩⟩

variable {W u}

theorem a_ne_zero {s : ℤ} (h : W.Fits u s) : (W.a : ℝ) ≠ 0 :=
  Int.cast_ne_zero.2 (h.cI_pos.trans h.cI_lt).ne'

theorem two_β_ne_zero {s : ℤ} (h : W.Fits u s) : (2 * W.β : ℝ) ≠ 0 :=
  mul_ne_zero two_ne_zero (Int.cast_ne_zero.2 h.β_ne)

/-- The placement of the window. -/
def placement {s : ℤ} (h : W.Fits u s) : (EuclideanSpace ℝ (Fin 2)) ≃ᵃ[ℝ] (EuclideanSpace ℝ (Fin 2))
    :=
  windowAffine W.x₀ W.y₀ W.a (2 * W.β) (a_ne_zero h) (two_β_ne_zero h)

/-- The coordinates in the window. -/
theorem windowCoord_placement {s : ℤ} (h : W.Fits u s) (q : ℝ × ℝ) :
    windowCoord (placement h) q 0 = (q.2 - W.y₀) / W.a ∧
      windowCoord (placement h) q 1 = (q.1 - W.x₀) / (2 * W.β) := by
  constructor <;> simp [windowCoord, placement, windowAffine_symm_apply]

/-- Being over the window, in the coordinates of space. -/
theorem over_iff {s : ℤ} (h : W.Fits u s) (q : ℝ × ℝ) :
    |windowCoord (placement h) q 0| ≤ 1 ∧ |windowCoord (placement h) q 1| ≤ 3 / 2 ↔
      |q.2 - W.y₀| ≤ W.a ∧ |q.1 - W.x₀| ≤ 3 * |(W.β : ℝ)| := by
  have ha : (0 : ℝ) < W.a := Int.cast_pos.2 (h.cI_pos.trans h.cI_lt)
  have hβ : (0 : ℝ) < |(W.β : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 h.β_ne)
  rw [(windowCoord_placement h q).1, (windowCoord_placement h q).2, abs_div, abs_div,
    abs_of_pos ha, div_le_one ha, abs_mul, abs_two, div_le_iff₀ (by positivity)]
  exact and_congr_right fun _ => ⟨fun e => by linarith, fun e => by linarith⟩

theorem edgePoint_coord (p : Σ j : Fin k, Fin (m j + 1)) (τ : ℝ) :
    edgePoint u p τ 0 = (1 - τ) * (tail u p).1 + τ * (head u p).1 ∧
    edgePoint u p τ 1 = (1 - τ) * (tail u p).2.1 + τ * (head u p).2.1 ∧
    edgePoint u p τ 2 = (1 - τ) * (tail u p).2.2 + τ * (head u p).2.2 := by
  simpa only [one_mul] using point_eq (s := 1) (u := u) p τ

theorem edgeVector_coord (p : Σ j : Fin k, Fin (m j + 1)) :
    edgeVector u p 0 = (head u p).1 - (tail u p).1 ∧
    edgeVector u p 1 = (head u p).2.1 - (tail u p).2.1 ∧
    edgeVector u p 2 = (head u p).2.2 - (tail u p).2.2 := by
  simp [edgeVector, vertices, IntPolygon.vertices, tail, head]

/-- **A window that fits has its strands.** -/
theorem Fits.hasStrands {s : ℤ} (h : W.Fits u s) {n : ℕ}
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n} {δ : ℝ}
    (hδ₁ : δ < 1) (hδ : ∀ p, δ * |((head u p).1 : ℝ) - (tail u p).1| ≤ 1)
    (hnear : ∀ i θ, (∃ p τ, τ ∈ Ioo (0 : ℝ) 1 ∧ K i θ = edgePoint u p τ ∧
        ∃ a : ℝ, 0 < a ∧ deriv (K i) θ = a • edgeVector u p) ∨
      ∃ p : Σ j : Fin k, Fin (m j + 1), ‖K i θ - vertices 1 u p.1 p.2‖ ≤ δ)
    (hmem : ∀ p τ, τ ∈ Icc δ (1 - δ) → edgePoint u p τ ∈ K.carrier)
    {S : Set (ℝ × ℝ)}
    (hS : ∀ q : ℝ × ℝ, |q.2 - W.y₀| ≤ s → |q.1 - W.x₀| ≤ 3 * |(W.β : ℝ)| → q ∈ S) :
    HasStrands K (placement h) W.z ((W.cI : ℝ) / W.a) S := by
  have ha : (0 : ℝ) < W.a := Int.cast_pos.2 (h.cI_pos.trans h.cI_lt)
  have hcI : (0 : ℝ) < W.cI := Int.cast_pos.2 h.cI_pos
  have hcIa : (W.cI : ℝ) ≤ W.a := Int.cast_le.2 h.cI_lt.le
  have hs : (s : ℝ) < W.cI := Int.cast_lt.2 h.lt_cI
  set B : ℝ := 3 * |(W.β : ℝ)|
  have hB : ((3 * |W.β| : ℤ) : ℝ) = B := by simp [B]
  have hsucc : ∀ {x y : ℤ}, x < y → (x : ℝ) + 1 ≤ y := fun h' => by
    exact_mod_cast h'
  -- a point over the window is on an edge off the vertices
  have key : ∀ i θ, |K i θ 1 - W.y₀| ≤ W.a → |K i θ 0 - W.x₀| ≤ B →
      ∃ p, (W.InStrip s (tail u p) (head u p) ∧ |K i θ 1 - W.y₀| ≤ s) ∨
        ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ W.IsStrand σ (tail u p) (head u p) ∧
          K i θ 2 = W.z ∧ K i θ 1 - W.y₀ = σ * W.cI ∧
            ∃ a : ℝ, 0 < a ∧ deriv (K i) θ = a • edgeVector u p := by
    intro i θ hy hx
    rcases hnear i θ with ⟨p, τ, hτ, he, hv⟩ | ⟨p, hp⟩
    · obtain ⟨e0, e1, e2⟩ := edgePoint_coord (u := u) p τ
      rw [← he] at e0 e1 e2
      have t0 : 0 < τ := hτ.1
      have t1 : 0 < 1 - τ := sub_pos.2 hτ.2
      refine ⟨p, ?_⟩
      rcases h.edge p with hm | hst | hst | hst
      · exfalso
        rw [abs_le] at hy hx
        rcases hm with ⟨g, g'⟩ | ⟨g, g'⟩ | ⟨g, g'⟩ | ⟨g, g'⟩ <;>
          rify at g g' <;> nlinarith [mul_pos t0 t1]
      · refine .inl ⟨hst, ?_⟩
        obtain ⟨g, g'⟩ := hst
        rify at g g'
        rw [abs_le] at g g' ⊢
        constructor <;> nlinarith
      all_goals
        obtain ⟨g1, g1', g2, g2', -⟩ := id hst
        rify at g1 g1' g2 g2'
        refine .inr ⟨_, by norm_num, hst, ?_, ?_, hv⟩
        · rw [e2, g2, g2']; ring
        · rw [e1]; push_cast; linear_combination (1 - τ) * g1 + τ * g1'
    · exfalso
      have hp' : ∀ l, |K i θ l - vertices 1 u p.1 p.2 l| ≤ δ := fun l => by
        have := PiLp.norm_apply_le (K i θ - vertices 1 u p.1 p.2) l
        rw [PiLp.sub_apply, Real.norm_eq_abs] at this
        exact this.trans hp
      have v0 := hp' 0
      have v1 := hp' 1
      simp [vertices, IntPolygon.vertices] at v0 v1
      rcases h.vertex p with g | g <;> have g' := hsucc g <;>
        simp only [Int.cast_abs, Int.cast_sub, hB] at g'
      · have h' := abs_sub_le ((tail u p).1 : ℝ) (K i θ 0) W.x₀
        rw [abs_sub_comm ((tail u p).1 : ℝ) (K i θ 0)] at h'
        exact absurd h' (by simp only [tail] at g' ⊢; linarith)
      · have h' := abs_sub_le ((tail u p).2.1 : ℝ) (K i θ 1) W.y₀
        rw [abs_sub_comm ((tail u p).2.1 : ℝ) (K i θ 1)] at h'
        exact absurd h' (by simp only [tail] at g' ⊢; linarith)
  have hcoord : ∀ x : (EuclideanSpace ℝ (Fin 3)),
      |windowCoord (placement h) (x 0, x 1) 0| = |x 1 - W.y₀| / W.a := fun x => by
    rw [(windowCoord_placement h _).1, abs_div, abs_of_pos ha]
  refine ⟨div_pos hcI ha, (div_lt_one ha).2 (Int.cast_lt.2 h.cI_lt), fun x hx h0 h1 => ?_,
    fun x h1 h0 h2 => ?_, fun i θ h0 h1 h2 => ?_⟩
  · obtain ⟨i, θ, rfl⟩ := (TopologicalFour.BallSurfaces.mem_carrier_iff K).1 hx
    obtain ⟨hy, hx'⟩ := (over_iff h _).1 ⟨h0, h1⟩
    obtain ⟨p, ⟨-, hs'⟩ | ⟨σ, hσ, -, hz, hc, -⟩⟩ := key i θ hy hx'
    · exact .inl (hS _ hs' hx')
    · refine .inr ⟨hz, ?_⟩
      rw [hcoord, hc, abs_mul, abs_of_pos hcI]
      rcases hσ with rfl | rfl <;> norm_num
  · rw [hcoord, div_left_inj' ha.ne'] at h0
    have hx := ((over_iff h (x 0, x 1)).1 ⟨by
      rw [hcoord, div_le_one ha, h0]; exact hcIa, h1⟩).2
    obtain ⟨σ, p, hσ, hp, hy⟩ : ∃ σ p, (σ = 1 ∨ σ = -1) ∧
        W.IsStrand σ (tail u p) (head u p) ∧ x 1 - W.y₀ = σ * W.cI := by
      rcases abs_eq hcI.le |>.1 h0 with e | e
      · obtain ⟨p, hp⟩ := h.top
        exact ⟨1, p, .inl rfl, hp, by simpa using e⟩
      · obtain ⟨p, hp⟩ := h.bottom
        exact ⟨-1, p, .inr rfl, hp, by simpa using e⟩
    obtain ⟨g1, g1', g2, g2', g3⟩ := hp
    rify at g1 g1' g2 g2'
    have hδp := hδ p
    rw [abs_le] at hx
    obtain ⟨τ, hτ, hτx⟩ : ∃ τ, τ ∈ Icc δ (1 - δ) ∧
        x 0 = (1 - τ) * (tail u p).1 + τ * (head u p).1 := by
      split_ifs at g3 with hd <;> obtain ⟨gp, gq⟩ := g3 <;>
        have gp' := hsucc gp <;> have gq' := hsucc gq <;>
        simp only [Int.cast_sub, Int.cast_neg, hB] at gp' gq'
      · have hd' : 0 < ((head u p).1 : ℝ) - (tail u p).1 := by linarith [abs_nonneg (W.β : ℝ)]
        rw [abs_of_pos hd'] at hδp
        refine ⟨(x 0 - (tail u p).1) / ((head u p).1 - (tail u p).1), ⟨?_, ?_⟩, by field_simp; ring⟩
        · rw [le_div_iff₀ hd']; linarith
        · rw [div_le_iff₀ hd']; linarith
      · have hd' : ((head u p).1 : ℝ) - (tail u p).1 < 0 := by linarith [abs_nonneg (W.β : ℝ)]
        rw [abs_of_neg hd'] at hδp
        refine ⟨(x 0 - (tail u p).1) / ((head u p).1 - (tail u p).1), ⟨?_, ?_⟩,
          by field_simp [hd'.ne]; ring⟩
        · rw [le_div_iff_of_neg hd']; linarith
        · rw [div_le_iff_of_neg hd']; linarith
    obtain ⟨e0, e1, e2⟩ := edgePoint_coord (u := u) p τ
    have : x = edgePoint u p τ := by
      ext l
      fin_cases l
      · exact hτx.trans e0.symm
      · exact (show x 1 = _ by linear_combination hy - (1 - τ) * g1 - τ * g1').trans e1.symm
      · exact (show x 2 = _ by linear_combination h2 - (1 - τ) * g2 - τ * g2').trans e2.symm
    rw [this]
    exact hmem p τ hτ
  · obtain ⟨hy, hx⟩ := (over_iff h (K i θ 0, K i θ 1)).1 ⟨by
      rw [h0]; exact (div_le_one ha).2 hcIa, h1⟩
    rw [hcoord, div_left_inj' ha.ne'] at h0
    obtain ⟨p, ⟨-, hs'⟩ | ⟨σ, hσ, hp, -, hc, b, hb, hbd⟩⟩ := key i θ hy hx
    · linarith
    obtain ⟨g1, g1', g2, g2', g3⟩ := hp
    rify at g1 g1' g2 g2'
    obtain ⟨w0, w1, w2⟩ := edgeVector_coord (u := u) p
    have hdir : 0 < (((head u p).1 : ℝ) - (tail u p).1) / (4 * W.β * (σ * W.cI / W.a)) := by
      have hden : ∀ t : ℝ, 0 < t * (σ * W.β : ℤ) →
          0 < t / (4 * W.β * (σ * W.cI / W.a)) := fun t ht => by
        push_cast at ht
        rw [show t / (4 * W.β * (σ * W.cI / W.a)) =
          t * (σ * W.β) * (W.a / (4 * W.cI * ((σ : ℝ) * W.β) ^ 2)) by
          rcases hσ with rfl | rfl <;> field_simp]
        have hne : (σ : ℝ) * W.β ≠ 0 := mul_ne_zero
          (by rcases hσ with rfl | rfl <;> norm_num) (Int.cast_ne_zero.2 h.β_ne)
        exact mul_pos ht (div_pos ha (by positivity))
      split_ifs at g3 with hd <;> obtain ⟨gp, gq⟩ := g3
      · refine hden _ ?_
        rify at gp gq hd
        push_cast
        exact mul_pos (by linarith [abs_nonneg (W.β : ℝ)]) hd
      · refine hden _ ?_
        have hd0 : σ * W.β < 0 := lt_of_le_of_ne (not_lt.1 hd)
          (mul_ne_zero (by rcases hσ with rfl | rfl <;> norm_num) h.β_ne)
        rify at gp gq hd0
        push_cast
        exact mul_pos_of_neg_of_neg (by linarith [abs_nonneg (W.β : ℝ)]) hd0
    refine ⟨b * _, mul_pos hb hdir, by rw [hbd]; simp [w2, g2, g2'], ?_⟩
    rw [hbd, vertProj_smul, mul_smul]
    refine congrArg (b • ·) ?_
    ext l
    have hne : (4 : ℝ) * W.β * (σ * W.cI / W.a) ≠ 0 := fun e => by simp [e] at hdir
    have hco : windowCoord (placement h) (K i θ 0, K i θ 1) 0 = σ * W.cI / W.a := by
      rw [(windowCoord_placement h _).1, hc]
    have hσ0 : (σ : ℝ) ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
    have hβ0 : (W.β : ℝ) ≠ 0 := Int.cast_ne_zero.2 h.β_ne
    fin_cases l
    · rw [hco]
      simp [placement, windowAffine, vertProj, w0]
      field_simp
      ring
    · simp [placement, windowAffine, vertProj, w1]
      linarith

end IntWindow

end FarFloer.HaydenSundberg

end
