/-
The points of the figures of the open Hopf links.
-/
import Canon.Lemmas.CGP.KeychainValue
import Canon.Lemmas.RibbonDiagram.UnknotLoop.Elements

/-!
# The points of the figures of the open Hopf links

The figure of `RibbonDiagramB.openHopf V W`, and of its negative `RibbonDiagramB.openHopfInv V W`,
consists of a strand coloured `V`, which is a graph over the height, two columns coloured `W`
between the heights `3 / 4` and `251 / 256`, and the two arcs that join them.  A sign `ε` tells
the two links apart: it multiplies the offsets of the crossings of the strand with the ring.

## Main definitions

* `RibbonDiagramB.HopfRing.IsColumnElem`, `RibbonDiagramB.HopfRing.IsArcElem`: coloured points
  with direction and framing on a graph over the height, and on an arc.
* `RibbonDiagramB.HopfRing.IsElem`: the coloured points of an open Hopf link of sign `ε`.

## Main results

* `RibbonDiagramB.HopfRing.isElem_openHopf`, `RibbonDiagramB.HopfRing.isElem_openHopfInv`.
-/

universe v u

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped ContDiff

noncomputable section

namespace RibbonDiagramB.HopfRing

/-! ### Boxes -/

/-- The map of space which keeps the first coordinate and moves the other two by affine maps. -/
def slab (p q k m : ℝ) (w : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (w.1, p * w.2.1 + q, k * w.2.2 + m)

theorem hasFDerivAt_slab (p q k m : ℝ) (w : ℝ × ℝ × ℝ) :
    HasFDerivAt (slab p q k m)
      ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
        ((p • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))).prod
          (k • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))))
      w :=
  (hasFDerivAt_fst).prodMk
    (((hasFDerivAt_fst.comp w hasFDerivAt_snd).const_mul p).add_const q |>.prodMk
      (((hasFDerivAt_snd.comp w hasFDerivAt_snd).const_mul k).add_const m))

theorem differentiable_slab (p q k m : ℝ) : Differentiable ℝ (slab p q k m) :=
  fun w => (hasFDerivAt_slab p q k m w).differentiableAt

theorem fderiv_slab (p q k m : ℝ) (w v : ℝ × ℝ × ℝ) :
    fderiv ℝ (slab p q k m) w v = (v.1, p * v.2.1, k * v.2.2) := by
  rw [(hasFDerivAt_slab p q k m w).fderiv]
  rfl

theorem squeeze_false_eq_slab : squeeze false = slab 1 0 (1 / 2) 0 := by
  funext w
  simp [squeeze, slab, level]
  ring

theorem squeeze_true_eq_slab : squeeze true = slab 1 0 (1 / 2) (1 / 2) := by
  funext w
  simp [squeeze, slab, level]
  ring

theorem tube_lHalf_eq_slab : (Block.tube fun _ => Block.lHalf) = slab (1 / 2) 0 1 0 := by
  funext w
  simp [Block.tube, slab, Block.lHalf, Block.app_rect, div_eq_inv_mul]

theorem tube_rHalf_eq_slab : (Block.tube fun _ => Block.rHalf) = slab (1 / 2) (1 / 2) 1 0 := by
  funext w
  simp [Block.tube, slab, Block.rHalf, Block.app_rect]
  ring

variable {C : Type u} [Category.{v} C]

/-- Two boxes in succession are one box. -/
theorem map_slab_map_slab (p q k m p' q' k' m' : ℝ) (T : Figure C) :
    (T.map (slab p q k m)).map (slab p' q' k' m') =
      T.map (slab (p' * p) (p' * q + q') (k' * k) (k' * m + m')) := by
  have hcomp : ∀ w, slab p' q' k' m' (slab p q k m w) =
      slab (p' * p) (p' * q + q') (k' * k) (k' * m + m') w := fun w => by
    simp only [slab, Prod.mk.injEq, true_and]
    constructor <;> ring
  refine Prod.ext ?_ ?_
  · simp only [Figure.map, image_image, fderiv_slab, hcomp, mul_assoc]
  · simp only [Figure.map, image_image]
    refine image_congr fun w _ => Prod.ext (funext fun x => hcomp _) rfl

/-! ### Elements -/

/-- The element `z` lies on the graph of `(X, Y)` over the heights between `lo` and `hi`, with
the colour `col`, the direction `σ` and the horizontal framing `N`. -/
def IsColumnElem (X Y : ℝ → ℝ) (N : ℝ → ℝ × ℝ) (σ lo hi : ℝ) (col : C)
    (z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) : Prop :=
  ∃ τ ∈ Icc lo hi, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ e : ℝ,
    z = ((X τ, Y τ, τ), (a * σ) • (deriv X τ, deriv Y τ, (1 : ℝ)),
      b • ((N τ).1, (N τ).2, (0 : ℝ)) + e • (deriv X τ, deriv Y τ, (1 : ℝ)), col)

/-- The element `z` lies on the arc `P`, run backwards, with the colour `col` and the framing by
the first coordinate direction. -/
def IsArcElem (P : ℝ → ℝ × ℝ × ℝ) (col : C)
    (z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) : Prop :=
  ∃ s ∈ Icc (0 : ℝ) 1, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ e : ℝ,
    z = (P s, (-a) • deriv P s, b • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + e • deriv P s, col)

/-- A piece of a column. -/
theorem isColumnElem_of_piece {X Y : ℝ → ℝ} {N : ℝ → ℝ × ℝ} {σ lo hi : ℝ} {col : C}
    {g h n n' : ℝ → ℝ} {p q k m : ℝ} (hX : Differentiable ℝ X) (hY : Differentiable ℝ Y)
    (hg : Differentiable ℝ g) (hh : Differentiable ℝ h) (hk : 0 < k) (hlo : lo ≤ m)
    (hhi : k + m ≤ hi) (hgX : ∀ t ∈ Icc (0 : ℝ) 1, g t = X (k * t + m))
    (hhY : ∀ t ∈ Icc (0 : ℝ) 1, p * h t + q = Y (k * t + m))
    (hN : ∀ t ∈ Icc (0 : ℝ) 1, ∃ β > (0 : ℝ), n t = β * (N (k * t + m)).1 ∧
      p * n' t = β * (N (k * t + m)).2)
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C}
    (hz : z ∈ ((curveFigure (fun t => (g t, h t, t)) (fun t => (n t, n' t, (0 : ℝ))) σ col).map
      (slab p q k m)).1) :
    IsColumnElem X Y N σ lo hi col z := by
  obtain ⟨_, ⟨t, ht, a, ha, b, hb, e, rfl⟩, rfl⟩ := hz
  have haff : HasDerivAt (fun t : ℝ => k * t + m) k t := by
    simpa using ((hasDerivAt_id t).const_mul k).add_const m
  have hd : deriv (fun t => (g t, h t, t)) t = (deriv g t, deriv h t, 1) :=
    ((hg t).hasDerivAt.prodMk ((hh t).hasDerivAt.prodMk (hasDerivAt_id t))).deriv
  have hg' : deriv g t = k * deriv X (k * t + m) := by
    have hd' : HasDerivAt (fun s => X (k * s + m)) (deriv X (k * t + m) * k) t :=
      (hX (k * t + m)).hasDerivAt.comp t haff
    rw [mul_comm, ← hd'.deriv]
    exact deriv_eq_of_eqOn_Icc zero_lt_one (hg t) hd'.differentiableAt (fun u hu => hgX u hu) ht
  have hh' : p * deriv h t = k * deriv Y (k * t + m) := by
    have hd' : HasDerivAt (fun s => Y (k * s + m)) (deriv Y (k * t + m) * k) t :=
      (hY (k * t + m)).hasDerivAt.comp t haff
    have hp : HasDerivAt (fun s => p * h s + q) (p * deriv h t) t :=
      ((hh t).hasDerivAt.const_mul p).add_const q
    rw [mul_comm k, ← hd'.deriv, ← hp.deriv]
    exact deriv_eq_of_eqOn_Icc zero_lt_one hp.differentiableAt hd'.differentiableAt
      (fun u hu => hhY u hu) ht
  obtain ⟨β, hβ, hn, hn'⟩ := hN t ht
  refine ⟨k * t + m, ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩, a * k, mul_pos ha hk, b * β,
    mul_pos hb hβ, e * k, ?_⟩
  simp only [hd, fderiv_slab, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq]
  refine ⟨by simp [slab, hgX t ht, hhY t ht], ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, trivial⟩
  · linear_combination a * σ * hg'
  · linear_combination a * σ * hh'
  · ring
  · linear_combination b * hn + e * hg'
  · linear_combination b * hn' + e * hh'
  · ring

/-! ### Profiles -/

/-- The offset of the front ribbon of a crossing from the middle plane. -/
def bump (τ : ℝ) : ℝ :=
  (smoothStep (1 / 9) (2 / 9) τ - smoothStep (7 / 9) (8 / 9) τ) / 4

/-- The step in which the two ribbons of a crossing exchange their sides. -/
def swap (τ : ℝ) : ℝ :=
  smoothStep (4 / 9) (5 / 9) τ

/-- The slide from the centre to the middle of a half, done at the bottom and undone at the
top. -/
def outerSlide (t : ℝ) : ℝ :=
  smoothStep (1 / 3) (2 / 3) (2 * t) - smoothStep (1 / 3) (2 / 3) (64 * t - 63)

/-- The slide which brings the ring into the half of the strand, and back. -/
def innerSlide (t : ℝ) : ℝ :=
  smoothStep (1 / 3) (2 / 3) (8 * t - 6) - smoothStep (1 / 3) (2 / 3) (32 * t - 30)

/-- The exchange of the strand and the ring in the first crossing, undone in the second. -/
def exchange (t : ℝ) : ℝ :=
  swap (32 * t - 28) - swap (32 * t - 29)

/-- The offset from the middle plane in the two crossings of the strand with the ring. -/
def linkOffset (t : ℝ) : ℝ :=
  bump (32 * t - 28) - bump (32 * t - 29)

/-- The first coordinate of the strand. -/
def strandX (ε t : ℝ) : ℝ :=
  1 / 2 + ε * linkOffset t

/-- The second coordinate of the strand. -/
def strandY (t : ℝ) : ℝ :=
  1 / 2 - outerSlide t / 4 - innerSlide t / 8 + exchange t / 4

/-- The first coordinate of the upward column of the ring. -/
def upX (ε t : ℝ) : ℝ :=
  1 / 2 - ε * linkOffset t + bump (256 * t - 250)

/-- The second coordinate of the upward column of the ring. -/
def upY (t : ℝ) : ℝ :=
  5 / 8 - innerSlide t / 4 - exchange t / 4 + swap (256 * t - 250) / 4

/-- The framing of the upward column of the ring, with its full turn. -/
def upFraming (t : ℝ) : ℝ × ℝ :=
  (Real.cos (2 * Real.pi * swap (128 * t - 124)),
    Real.sin (2 * Real.pi * swap (128 * t - 124)) / 4)

/-- The first coordinate of the downward column of the ring. -/
def downX (t : ℝ) : ℝ :=
  1 / 2 - bump (256 * t - 250)

/-- The second coordinate of the downward column of the ring. -/
def downY (t : ℝ) : ℝ :=
  7 / 8 - innerSlide t / 8 - swap (256 * t - 250) / 4

/-- The point of parameter `s` of the lower arc of the ring. -/
def lowArc (s : ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2, 5 / 8 + smoothStep (1 / 3) (2 / 3) s / 4, 1 / 2 + (1 - arcHeight s) / 4)

/-- The point of parameter `s` of the upper arc of the ring. -/
def highArc (s : ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2, 5 / 8 + smoothStep (1 / 3) (2 / 3) s / 4, 251 / 256 + arcHeight s / 256)

theorem contDiff_bump : ContDiff ℝ ∞ bump :=
  ((contDiff_smoothStep _ _).sub (contDiff_smoothStep _ _)).div_const _

theorem contDiff_swap : ContDiff ℝ ∞ swap :=
  contDiff_smoothStep _ _

theorem contDiff_outerSlide : ContDiff ℝ ∞ outerSlide :=
  ((contDiff_smoothStep _ _).comp (contDiff_const.mul contDiff_id)).sub
    ((contDiff_smoothStep _ _).comp ((contDiff_const.mul contDiff_id).sub contDiff_const))

theorem contDiff_innerSlide : ContDiff ℝ ∞ innerSlide :=
  ((contDiff_smoothStep _ _).comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).sub
    ((contDiff_smoothStep _ _).comp ((contDiff_const.mul contDiff_id).sub contDiff_const))

theorem contDiff_exchange : ContDiff ℝ ∞ exchange :=
  (contDiff_swap.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).sub
    (contDiff_swap.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))

theorem contDiff_linkOffset : ContDiff ℝ ∞ linkOffset :=
  (contDiff_bump.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).sub
    (contDiff_bump.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))

theorem contDiff_strandX (ε : ℝ) : ContDiff ℝ ∞ (strandX ε) :=
  contDiff_const.add (contDiff_const.mul contDiff_linkOffset)

theorem contDiff_strandY : ContDiff ℝ ∞ strandY :=
  ((contDiff_const.sub (contDiff_outerSlide.div_const _)).sub
    (contDiff_innerSlide.div_const _)).add (contDiff_exchange.div_const _)

theorem contDiff_upX (ε : ℝ) : ContDiff ℝ ∞ (upX ε) :=
  (contDiff_const.sub (contDiff_const.mul contDiff_linkOffset)).add
    (contDiff_bump.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))

theorem contDiff_upY : ContDiff ℝ ∞ upY :=
  ((contDiff_const.sub (contDiff_innerSlide.div_const _)).sub (contDiff_exchange.div_const _)).add
    ((contDiff_swap.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).div_const _)

theorem contDiff_downX : ContDiff ℝ ∞ downX :=
  contDiff_const.sub (contDiff_bump.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))

theorem contDiff_downY : ContDiff ℝ ∞ downY :=
  (contDiff_const.sub (contDiff_innerSlide.div_const _)).sub
    ((contDiff_swap.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).div_const _)

/-- The coloured points of the open Hopf link of sign `ε` of a strand coloured `V` and a ring
coloured `W`. -/
def IsElem (ε : ℝ) (V W : C) (z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) : Prop :=
  IsColumnElem (strandX ε) strandY (fun _ => (1, 0)) 1 0 1 V z ∨
    IsColumnElem (upX ε) upY upFraming 1 (3 / 4) (251 / 256) W z ∨
    IsColumnElem downX downY (fun _ => (1, 0)) (-1) (3 / 4) (251 / 256) W z ∨
    IsArcElem lowArc W z ∨ IsArcElem highArc W z

/-- A piece of a column that is the world line of the centre of the square along a path of
blocks. -/
theorem isColumnElem_of_path {X Y : ℝ → ℝ} {N : ℝ → ℝ × ℝ} {σ lo hi : ℝ} {col : C}
    {P : ℝ → Block} {p q k m : ℝ} (hX : ContDiff ℝ ∞ X) (hY : ContDiff ℝ ∞ Y)
    (hP : ContDiff ℝ ∞ P) (hk : 0 < k) (hlo : lo ≤ m) (hhi : k + m ≤ hi)
    (hgX : ∀ t ∈ Icc (0 : ℝ) 1, ((P t).app (1 / 2, 1 / 2)).1 = X (k * t + m))
    (hhY : ∀ t ∈ Icc (0 : ℝ) 1, p * ((P t).app (1 / 2, 1 / 2)).2 + q = Y (k * t + m))
    (hN : ∀ t ∈ Icc (0 : ℝ) 1, ∃ β > (0 : ℝ), ((P t).lin (1, 0)).1 = β * (N (k * t + m)).1 ∧
      p * ((P t).lin (1, 0)).2 = β * (N (k * t + m)).2)
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C}
    (hz : z ∈ ((curveFigure
      (fun t => (((P t).app (1 / 2, 1 / 2)).1, ((P t).app (1 / 2, 1 / 2)).2, t))
      (fun t => (((P t).lin (1, 0)).1, ((P t).lin (1, 0)).2, (0 : ℝ))) σ col).map
        (slab p q k m)).1) :
    IsColumnElem X Y N σ lo hi col z := by
  have hd := UnknotLoop.differentiable_worldLine hP
  exact isColumnElem_of_piece (hX.differentiable (by simp)) (hY.differentiable (by simp))
    (g := fun t => ((P t).app (1 / 2, 1 / 2)).1)
    (h := fun t => ((P t).app (1 / 2, 1 / 2)).2) hd.fst
    hd.snd.fst
    hk hlo hhi hgX hhY hN hz

/-- A piece of a column that is the vertical line over the centre of the square. -/
theorem isColumnElem_of_line {X Y : ℝ → ℝ} {N : ℝ → ℝ × ℝ} {σ lo hi : ℝ} {col : C}
    {p q k m : ℝ} (hX : ContDiff ℝ ∞ X) (hY : ContDiff ℝ ∞ Y)
    (hk : 0 < k) (hlo : lo ≤ m) (hhi : k + m ≤ hi)
    (hgX : ∀ t ∈ Icc (0 : ℝ) 1, 1 / 2 = X (k * t + m))
    (hhY : ∀ t ∈ Icc (0 : ℝ) 1, p * (1 / 2) + q = Y (k * t + m))
    (hN : ∀ t ∈ Icc (0 : ℝ) 1, N (k * t + m) = (1, 0))
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C}
    (hz : z ∈ ((curveFigure (fun t => ((1 / 2 : ℝ), (1 / 2 : ℝ), t))
      (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ))) σ col).map (slab p q k m)).1) :
    IsColumnElem X Y N σ lo hi col z :=
  isColumnElem_of_piece (g := fun _ => 1 / 2) (h := fun _ => 1 / 2) (n := fun _ => 1)
    (n' := fun _ => 0) (hX.differentiable (by simp)) (hY.differentiable (by simp))
    (differentiable_const _) (differentiable_const _) hk hlo hhi hgX hhY
    (fun t ht => ⟨1, one_pos, by simp [hN t ht], by simp [hN t ht]⟩) hz

/-- A block is shrunk by a positive factor in a crossing. -/
theorem crossScale_pos (t : ℝ) :
    0 < 1 - (smoothStep (1 / 9) (2 / 9) t - smoothStep (7 / 9) (8 / 9) t) / 2 := by
  linarith [smoothStep_le_one (1 / 9) (2 / 9) t, smoothStep_nonneg (7 / 9) (8 / 9) t]

/-- The lower arc. -/
theorem isArcElem_low {col : C} {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C}
    (hz : z ∈ ((arcFigure true 0 (1 / 2, 1 / 2) (1, 0) (-1) col).map
      (slab (1 / 2) (1 / 2) (1 / 4) (1 / 2))).1) : IsArcElem lowArc col z := by
  obtain ⟨_, ⟨s, hs, a, ha, b, hb, e, rfl⟩, rfl⟩ := hz
  have hp : slab (1 / 2) (1 / 2) (1 / 4) (1 / 2) ∘ arc true 0 (1 / 2, 1 / 2) = lowArc := by
    funext u
    simp only [Function.comp_apply, slab, arc, lowArc, level, outward]
    norm_num
    constructor <;> ring
  have hd := (hasFDerivAt_slab (1 / 2) (1 / 2) (1 / 4) (1 / 2) (arc true 0 (1 / 2, 1 / 2) s)
    ).comp_hasDerivAt s (hasDerivAt_arc true 0 (1 / 2, 1 / 2) s)
  refine ⟨s, hs, a, ha, b, hb, e, ?_⟩
  simp only [← hp, hd.deriv, ← (hasDerivAt_arc true 0 (1 / 2, 1 / 2) s).deriv,
    map_add, map_smul,
    UnknotLoop.arcFraming_one_zero, Function.comp_apply, mul_neg, mul_one]
  simp [fderiv_slab]

/-- The upper arc. -/
theorem isArcElem_high {col : C} {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C}
    (hz : z ∈ ((arcFigure false 0 (1 / 2, 1 / 2) (1, 0) (-1) col).map
      (slab (1 / 2) (1 / 2) (1 / 256) (251 / 256))).1) : IsArcElem highArc col z := by
  obtain ⟨_, ⟨s, hs, a, ha, b, hb, e, rfl⟩, rfl⟩ := hz
  have hp : slab (1 / 2) (1 / 2) (1 / 256) (251 / 256) ∘ arc false 0 (1 / 2, 1 / 2) = highArc := by
    funext u
    simp only [Function.comp_apply, slab, arc, highArc, level, outward]
    norm_num
    constructor <;> ring
  have hd := (hasFDerivAt_slab (1 / 2) (1 / 2) (1 / 256) (251 / 256)
    (arc false 0 (1 / 2, 1 / 2) s)).comp_hasDerivAt s (hasDerivAt_arc false 0 (1 / 2, 1 / 2) s)
  refine ⟨s, hs, a, ha, b, hb, e, ?_⟩
  simp only [← hp, hd.deriv, ← (hasDerivAt_arc false 0 (1 / 2, 1 / 2) s).deriv,
    map_add, map_smul,
    UnknotLoop.arcFraming_one_zero, Function.comp_apply, mul_neg, mul_one]
  simp [fderiv_slab]

variable [MonoidalCategory C] [RightRigidCategory C]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The points on the top and bottom of a tensor product. -/
theorem places_tensor' (X Y : FreeMonoidalCategory (C × Bool)) :
    places (X ⊗ Y) = places (X.tensor Y) :=
  rfl

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The unit has no points. -/
theorem places_unit' : places (𝟙_ (FreeMonoidalCategory (C × Bool))) = [] :=
  rfl

-- Each of the twenty-one pieces is evaluated by `simp` in the one proof.
set_option maxHeartbeats 1000000 in
/-- **The figure of the open Hopf link** consists of its coloured points. -/
theorem isElem_openHopf {V W : C} {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C}
    (hz : z ∈ (openHopf V W).figure.1) : IsElem 1 V W z := by
  simp only [openHopf, figure, boundary, arcsFigure_point] at hz
  simp only [Boundary.braidFigure, places, ends, places_tensor', places_unit', List.map_cons,
    List.map_nil, List.cons_append, List.nil_append, List.zip_cons_cons, List.zip_nil_right,
    List.mem_cons, List.not_mem_nil, iSup_or, iSup_sup_eq, iSup_iSup_eq_left, or_false,
    Boundary.tubeFigure_eq_iSup_curveFigure _ (Block.contDiff_slide _ _),
    Boundary.tubeFigure_eq_iSup_curveFigure _ Block.contDiff_fullTurn,
    Boundary.tubeFigure_eq_iSup_curveFigure _ (Block.contDiff_cross _ _ _),
    Boundary.cylinder_eq_iSup_curveFigure, point, iSup_singleton, Figure.map_sup, Prod.fst_sup,
    Set.sup_eq_union, Set.mem_union, squeeze_false_eq_slab, squeeze_true_eq_slab,
    tube_lHalf_eq_slab, tube_rHalf_eq_slab, map_slab_map_slab, or_assoc] at hz
  norm_num [outward] at hz
  rcases (hz) with hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz |
    hz | hz | hz | hz | hz | hz | hz
  on_goal 21 =>
    refine Or.inl (isColumnElem_of_path (contDiff_strandX _) contDiff_strandY
      (Block.contDiff_slide _ _) ?_ ?_ ?_ ?_ ?_
      (fun t ht => ⟨1, one_pos, ?_, ?_⟩) hz)
  on_goal 20 =>
    refine Or.inr <| Or.inr <| Or.inr <| Or.inr (isArcElem_high hz)
  on_goal 19 =>
    refine Or.inr <| Or.inr <| Or.inl (isColumnElem_of_path contDiff_downX contDiff_downY
      (Block.contDiff_cross _ _ _) ?_ ?_ ?_ ?_ ?_
      (fun t ht => ⟨_, crossScale_pos t, ?_, ?_⟩) hz)
  on_goal 18 =>
    refine Or.inr <| Or.inl (isColumnElem_of_path (contDiff_upX _) contDiff_upY
      (Block.contDiff_cross _ _ _) ?_ ?_ ?_ ?_ ?_
      (fun t ht => ⟨_, crossScale_pos t, ?_, ?_⟩) hz)
  on_goal 17 =>
    refine Or.inr <| Or.inr <| Or.inl (isColumnElem_of_line contDiff_downX contDiff_downY ?_ ?_
      ?_ ?_ ?_ ?_ hz)
  on_goal 16 =>
    refine Or.inr <| Or.inl (isColumnElem_of_path (contDiff_upX _) contDiff_upY
      Block.contDiff_fullTurn ?_ ?_ ?_ ?_ ?_
      (fun t ht => ⟨_, crossScale_pos t, ?_, ?_⟩) hz)
  on_goal 15 =>
    refine Or.inl (isColumnElem_of_line (contDiff_strandX _) contDiff_strandY ?_ ?_ ?_ ?_ ?_ ?_
      hz)
  on_goal 14 =>
    refine Or.inr <| Or.inr <| Or.inl (isColumnElem_of_path contDiff_downX contDiff_downY
      (Block.contDiff_slide _ _) ?_ ?_ ?_ ?_ ?_
      (fun t ht => ⟨1, one_pos, ?_, ?_⟩) hz)
  on_goal 13 =>
    refine Or.inr <| Or.inl (isColumnElem_of_path (contDiff_upX _) contDiff_upY
      (Block.contDiff_slide _ _) ?_ ?_ ?_ ?_ ?_
      (fun t ht => ⟨1, one_pos, ?_, ?_⟩) hz)
  on_goal 12 =>
    refine Or.inl (isColumnElem_of_path (contDiff_strandX _) contDiff_strandY
      (Block.contDiff_slide _ _) ?_ ?_ ?_ ?_ ?_
      (fun t ht => ⟨1, one_pos, ?_, ?_⟩) hz)
  on_goal 11 =>
    refine Or.inr <| Or.inr <| Or.inl (isColumnElem_of_line contDiff_downX contDiff_downY ?_ ?_
      ?_ ?_ ?_ ?_ hz)
  on_goal 10 =>
    refine Or.inl (isColumnElem_of_path (contDiff_strandX _) contDiff_strandY
      (Block.contDiff_cross _ _ _) ?_ ?_ ?_ ?_ ?_
      (fun t ht => ⟨_, crossScale_pos t, ?_, ?_⟩) hz)
  on_goal 9 =>
    refine Or.inr <| Or.inl (isColumnElem_of_path (contDiff_upX _) contDiff_upY
      (Block.contDiff_cross _ _ _) ?_ ?_ ?_ ?_ ?_
      (fun t ht => ⟨_, crossScale_pos t, ?_, ?_⟩) hz)
  on_goal 8 =>
    refine Or.inr <| Or.inl (isColumnElem_of_path (contDiff_upX _) contDiff_upY
      (Block.contDiff_cross _ _ _) ?_ ?_ ?_ ?_ ?_
      (fun t ht => ⟨_, crossScale_pos t, ?_, ?_⟩) hz)
  on_goal 7 =>
    refine Or.inl (isColumnElem_of_path (contDiff_strandX _) contDiff_strandY
      (Block.contDiff_cross _ _ _) ?_ ?_ ?_ ?_ ?_
      (fun t ht => ⟨_, crossScale_pos t, ?_, ?_⟩) hz)
  on_goal 6 =>
    refine Or.inr <| Or.inr <| Or.inl (isColumnElem_of_path contDiff_downX contDiff_downY
      (Block.contDiff_slide _ _) ?_ ?_ ?_ ?_ ?_
      (fun t ht => ⟨1, one_pos, ?_, ?_⟩) hz)
  on_goal 5 =>
    refine Or.inr <| Or.inl (isColumnElem_of_path (contDiff_upX _) contDiff_upY
      (Block.contDiff_slide _ _) ?_ ?_ ?_ ?_ ?_
      (fun t ht => ⟨1, one_pos, ?_, ?_⟩) hz)
  on_goal 4 =>
    refine Or.inl (isColumnElem_of_path (contDiff_strandX _) contDiff_strandY
      (Block.contDiff_slide _ _) ?_ ?_ ?_ ?_ ?_
      (fun t ht => ⟨1, one_pos, ?_, ?_⟩) hz)
  on_goal 3 =>
    refine Or.inr <| Or.inr <| Or.inr <| Or.inl (isArcElem_low hz)
  on_goal 2 =>
    refine Or.inl (isColumnElem_of_line (contDiff_strandX _) contDiff_strandY ?_ ?_ ?_ ?_ ?_ ?_
      hz)
  on_goal 1 =>
    refine Or.inl (isColumnElem_of_path (contDiff_strandX _) contDiff_strandY
      (Block.contDiff_slide _ _) ?_ ?_ ?_ ?_ ?_
      (fun t ht => ⟨1, one_pos, ?_, ?_⟩) hz)
  all_goals first | (norm_num; done) | skip
  all_goals try revert t
  all_goals
    intro t ht
    have := ht.1
    have := ht.2
    simp (disch := (by_contra hne; linarith)) only [strandX, strandY, upX, upY, upFraming, downX,
      downY, linkOffset,
      exchange, bump, RibbonDiagramB.HopfRing.swap, outerSlide, innerSlide, smoothStep_of_le,
      smoothStep_of_ge, Block.cross, Block.slide3, Block.slide, Block.fullTurn, Block.spin,
      Block.comp, Block.one, Block.lHalf, Block.rHalf, Block.front, Block.back, Block.rect,
      Block.app_fst, Block.app_snd, Block.lin_fst, Block.lin_snd, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul, sub_self,
        Prod.fst_zero, Prod.snd_zero,
      sub_zero, mul_zero, mul_one, Real.cos_two_pi, Real.sin_two_pi, Real.cos_zero, Real.sin_zero,
      zero_div]
    try ring_nf

-- As above.
set_option maxHeartbeats 1000000 in
/-- **The figure of the negative open Hopf link** consists of its coloured points. -/
theorem isElem_openHopfInv {V W : C} {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C}
    (hz : z ∈ (openHopfInv V W).figure.1) : IsElem (-1) V W z := by
  simp only [openHopfInv, figure, boundary, arcsFigure_point] at hz
  simp only [Boundary.braidFigure, places, ends, places_tensor', places_unit', List.map_cons,
    List.map_nil, List.cons_append, List.nil_append, List.zip_cons_cons, List.zip_nil_right,
    List.mem_cons, List.not_mem_nil, iSup_or, iSup_sup_eq, iSup_iSup_eq_left, or_false,
    Boundary.tubeFigure_eq_iSup_curveFigure _ (Block.contDiff_slide _ _),
    Boundary.tubeFigure_eq_iSup_curveFigure _ Block.contDiff_fullTurn,
    Boundary.tubeFigure_eq_iSup_curveFigure _ (Block.contDiff_cross _ _ _),
    Boundary.cylinder_eq_iSup_curveFigure, point, iSup_singleton, Figure.map_sup, Prod.fst_sup,
    Set.sup_eq_union, Set.mem_union, squeeze_false_eq_slab, squeeze_true_eq_slab,
    tube_lHalf_eq_slab, tube_rHalf_eq_slab, map_slab_map_slab, or_assoc] at hz
  norm_num [outward] at hz
  rcases (hz) with hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz |
    hz | hz | hz | hz | hz | hz | hz
  on_goal 21 =>
    refine Or.inl (isColumnElem_of_path (contDiff_strandX _) contDiff_strandY
      (Block.contDiff_slide _ _) ?_ ?_ ?_ ?_ ?_
      (fun t ht => ⟨1, one_pos, ?_, ?_⟩) hz)
  on_goal 20 =>
    refine Or.inr <| Or.inr <| Or.inr <| Or.inr (isArcElem_high hz)
  on_goal 19 =>
    refine Or.inr <| Or.inr <| Or.inl (isColumnElem_of_path contDiff_downX contDiff_downY
      (Block.contDiff_cross _ _ _) ?_ ?_ ?_ ?_ ?_
      (fun t ht => ⟨_, crossScale_pos t, ?_, ?_⟩) hz)
  on_goal 18 =>
    refine Or.inr <| Or.inl (isColumnElem_of_path (contDiff_upX _) contDiff_upY
      (Block.contDiff_cross _ _ _) ?_ ?_ ?_ ?_ ?_
      (fun t ht => ⟨_, crossScale_pos t, ?_, ?_⟩) hz)
  on_goal 17 =>
    refine Or.inr <| Or.inr <| Or.inl (isColumnElem_of_line contDiff_downX contDiff_downY ?_ ?_
      ?_ ?_ ?_ ?_ hz)
  on_goal 16 =>
    refine Or.inr <| Or.inl (isColumnElem_of_path (contDiff_upX _) contDiff_upY
      Block.contDiff_fullTurn ?_ ?_ ?_ ?_ ?_
      (fun t ht => ⟨_, crossScale_pos t, ?_, ?_⟩) hz)
  on_goal 15 =>
    refine Or.inl (isColumnElem_of_line (contDiff_strandX _) contDiff_strandY ?_ ?_ ?_ ?_ ?_ ?_
      hz)
  on_goal 14 =>
    refine Or.inr <| Or.inr <| Or.inl (isColumnElem_of_path contDiff_downX contDiff_downY
      (Block.contDiff_slide _ _) ?_ ?_ ?_ ?_ ?_
      (fun t ht => ⟨1, one_pos, ?_, ?_⟩) hz)
  on_goal 13 =>
    refine Or.inr <| Or.inl (isColumnElem_of_path (contDiff_upX _) contDiff_upY
      (Block.contDiff_slide _ _) ?_ ?_ ?_ ?_ ?_
      (fun t ht => ⟨1, one_pos, ?_, ?_⟩) hz)
  on_goal 12 =>
    refine Or.inl (isColumnElem_of_path (contDiff_strandX _) contDiff_strandY
      (Block.contDiff_slide _ _) ?_ ?_ ?_ ?_ ?_
      (fun t ht => ⟨1, one_pos, ?_, ?_⟩) hz)
  on_goal 11 =>
    refine Or.inr <| Or.inr <| Or.inl (isColumnElem_of_line contDiff_downX contDiff_downY ?_ ?_
      ?_ ?_ ?_ ?_ hz)
  on_goal 10 =>
    refine Or.inl (isColumnElem_of_path (contDiff_strandX _) contDiff_strandY
      (Block.contDiff_cross _ _ _) ?_ ?_ ?_ ?_ ?_
      (fun t ht => ⟨_, crossScale_pos t, ?_, ?_⟩) hz)
  on_goal 9 =>
    refine Or.inr <| Or.inl (isColumnElem_of_path (contDiff_upX _) contDiff_upY
      (Block.contDiff_cross _ _ _) ?_ ?_ ?_ ?_ ?_
      (fun t ht => ⟨_, crossScale_pos t, ?_, ?_⟩) hz)
  on_goal 8 =>
    refine Or.inr <| Or.inl (isColumnElem_of_path (contDiff_upX _) contDiff_upY
      (Block.contDiff_cross _ _ _) ?_ ?_ ?_ ?_ ?_
      (fun t ht => ⟨_, crossScale_pos t, ?_, ?_⟩) hz)
  on_goal 7 =>
    refine Or.inl (isColumnElem_of_path (contDiff_strandX _) contDiff_strandY
      (Block.contDiff_cross _ _ _) ?_ ?_ ?_ ?_ ?_
      (fun t ht => ⟨_, crossScale_pos t, ?_, ?_⟩) hz)
  on_goal 6 =>
    refine Or.inr <| Or.inr <| Or.inl (isColumnElem_of_path contDiff_downX contDiff_downY
      (Block.contDiff_slide _ _) ?_ ?_ ?_ ?_ ?_
      (fun t ht => ⟨1, one_pos, ?_, ?_⟩) hz)
  on_goal 5 =>
    refine Or.inr <| Or.inl (isColumnElem_of_path (contDiff_upX _) contDiff_upY
      (Block.contDiff_slide _ _) ?_ ?_ ?_ ?_ ?_
      (fun t ht => ⟨1, one_pos, ?_, ?_⟩) hz)
  on_goal 4 =>
    refine Or.inl (isColumnElem_of_path (contDiff_strandX _) contDiff_strandY
      (Block.contDiff_slide _ _) ?_ ?_ ?_ ?_ ?_
      (fun t ht => ⟨1, one_pos, ?_, ?_⟩) hz)
  on_goal 3 =>
    refine Or.inr <| Or.inr <| Or.inr <| Or.inl (isArcElem_low hz)
  on_goal 2 =>
    refine Or.inl (isColumnElem_of_line (contDiff_strandX _) contDiff_strandY ?_ ?_ ?_ ?_ ?_ ?_
      hz)
  on_goal 1 =>
    refine Or.inl (isColumnElem_of_path (contDiff_strandX _) contDiff_strandY
      (Block.contDiff_slide _ _) ?_ ?_ ?_ ?_ ?_
      (fun t ht => ⟨1, one_pos, ?_, ?_⟩) hz)
  all_goals first | (norm_num; done) | skip
  all_goals try revert t
  all_goals
    intro t ht
    have := ht.1
    have := ht.2
    simp (disch := (by_contra hne; linarith)) only [strandX, strandY, upX, upY, upFraming, downX,
      downY, linkOffset,
      exchange, bump, RibbonDiagramB.HopfRing.swap, outerSlide, innerSlide, smoothStep_of_le,
      smoothStep_of_ge, Block.cross, Block.slide3, Block.slide, Block.fullTurn, Block.spin,
      Block.comp, Block.one, Block.lHalf, Block.rHalf, Block.front, Block.back, Block.rect,
      Block.app_fst, Block.app_snd, Block.lin_fst, Block.lin_snd, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul, sub_self,
        Prod.fst_zero, Prod.snd_zero,
      sub_zero, mul_zero, mul_one, Real.cos_two_pi, Real.sin_two_pi, Real.cos_zero, Real.sin_zero,
      zero_div]
    try ring_nf

end RibbonDiagramB.HopfRing

end
