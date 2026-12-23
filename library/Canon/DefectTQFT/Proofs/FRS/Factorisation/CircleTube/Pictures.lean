/-
The pictures in the new tube of the surgery along a circle that is cut.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.BentColours
import Canon.DefectTQFT.FRS.Fragments
import Canon.Lemmas.Analysis.SmoothWave
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CapPiece.Pieces
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CircleFrames
import Canon.Lemmas.RibbonGraph.CurveFigure

/-!
# The pictures in the new tube

In the coordinates `(u, a, b)` of the new tube the windows round the circle and in the two caps
lie in the planes of the angles `0` and `π`, their verticals along the first axis of the disc.
The picture of the sheet is the ring with the bent arc beside the core of one colour, broken by
a coupon below the upper pole.  The picture of a sheet that is cut is that of the two caps with
the columns from the fields to the core and the coupon across the glued disc on the upper arc.

Everything here is a helper for the factorisation of the correlators.

## Main definitions

* `DefectTQFT.FRS.windowPlace b c o`: a window, scaled by `c`, the height `o` at the core.
* `DefectTQFT.FRS.columnStrand b above l s₀`: the column from the field of a cap to the core.
* `DefectTQFT.FRS.ringPicture`: the picture of the sheet.
* `DefectTQFT.FRS.fieldPicture`: the picture of a sheet that is cut.

## Main results

* `DefectTQFT.FRS.columnStrand_of_le`: until it leaves the core a column runs along it.
* `DefectTQFT.FRS.exists_hasDerivAt_columnReach`: from then on its reach grows.
-/

open CategoryTheory MonoidalCategory RibbonGraphB Set Real
open scoped ContDiff

noncomputable section

universe v u

namespace DefectTQFT.FRS

open Net (Plane)

/-! ### Places -/

/-- The point of a window in the plane of the angle of the side `b`: the vertical runs along the
first axis of the disc to the side away from the core, the height `o` is at the core. -/
def windowPlace (b : Bool) (c o : ℝ) (z : Plane) : ℝ × ℝ × ℝ :=
  (capAngle b, -side b * (c * (z 1 - o)), c * z 0)

/-- The framing in a window: the vertical over the sheet. -/
def windowFraming (b : Bool) : ℝ × ℝ × ℝ :=
  (-side b, 0, 0)

/-- The velocity in a window of a curve in it. -/
theorem hasDerivAt_windowPlace (b : Bool) (c o : ℝ) {f : ℝ → Plane} {v : Plane} {t : ℝ}
    (h : HasDerivAt f v t) :
    HasDerivAt (fun t => windowPlace b c o (f t))
      ((0, -side b * (c * v 1), c * v 0) : ℝ × ℝ × ℝ) t := by
  have hp : ∀ i : Fin 2, HasDerivAt (fun t => f t i) (v i) t := fun i =>
    (PiLp.proj 2 (fun _ : Fin 2 => ℝ) i).hasFDerivAt.comp_hasDerivAt t h
  exact (hasDerivAt_const t (capAngle b)).prodMk
    (((((hp 1).sub_const o).const_mul c).const_mul (-side b)).prodMk ((hp 0).const_mul c))

/-- The lower left corner of the rectangle at the site `i`. -/
def apexCorner (i : Fin 4) : Plane :=
  CapPiece.place i - !₂[CapPiece.apexWidth i, CapPiece.apexHeight i]

/-- The side along the bases. -/
def apexBase (i : Fin 4) : Plane :=
  !₂[2 * CapPiece.apexWidth i, 0]

/-- The side from bottom to top. -/
def apexSide (i : Fin 4) : Plane :=
  !₂[0, 2 * CapPiece.apexHeight i]

/-- A rectangle in the two parametrisations. -/
theorem affineSquare_apex (i : Fin 4) (q : ℝ × ℝ) :
    affineSquare (apexCorner i) (apexBase i) (apexSide i) q =
      CapPiece.place i + boxSquare (CapPiece.apexWidth i) (CapPiece.apexHeight i) 1 1 q := by
  ext j
  fin_cases j <;> simp [affineSquare, boxSquare, apexCorner, apexBase, apexSide] <;> ring

/-- The rectangles of a window lie in its box. -/
theorem affineSquare_mem_box {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    (∀ i, affineSquare (apexCorner i) (apexBase i) (apexSide i) q ∈ CapPiece.box) ∧
      ∀ f, affineSquare (CapPiece.fieldCorner f) (CapPiece.fieldBase f) (CapPiece.fieldSide f) q ∈
        CapPiece.box := by
  obtain ⟨⟨a0, a1⟩, b0, b1⟩ := hq
  refine ⟨fun i => ?_, fun f => ?_⟩
  · have h3 : √3 ≤ 2 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
    have h3' : 0 ≤ √3 := Real.sqrt_nonneg 3
    fin_cases i <;>
      simp [CapPiece.box, affineSquare, apexCorner, apexBase, apexSide, CapPiece.place,
        CapPiece.apexWidth, CapPiece.apexHeight] <;>
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · cases f <;>
      simp [CapPiece.box, affineSquare, CapPiece.fieldCorner, CapPiece.fieldBase,
        CapPiece.fieldSide] <;>
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- The inside of the rectangle at the site `i`. -/
def apexInside (i : Fin 4) : Set Plane :=
  affineSquare (apexCorner i) (apexBase i) (apexSide i) '' Ioo 0 1 ×ˢ Ioo 0 1

/-- The inside of a rectangle at a site, by its inequalities. -/
theorem mem_apexInside_iff {z : Plane} {i : Fin 4} :
    z ∈ apexInside i ↔ |z 0 - CapPiece.place i 0| < CapPiece.apexWidth i ∧
      |z 1 - CapPiece.place i 1| < CapPiece.apexHeight i := by
  obtain ⟨hW, hH, -⟩ := CapPiece.apex_pos i
  simp only [abs_lt, apexInside, mem_image]
  constructor
  · rintro ⟨q, ⟨⟨h0, h1⟩, h2, h3⟩, rfl⟩
    simp [affineSquare, apexCorner, apexBase, apexSide]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith
  · rintro ⟨⟨h0, h1⟩, h2, h3⟩
    refine ⟨((z 0 - CapPiece.place i 0 + CapPiece.apexWidth i) / (2 * CapPiece.apexWidth i),
      (z 1 - CapPiece.place i 1 + CapPiece.apexHeight i) / (2 * CapPiece.apexHeight i)),
      ⟨⟨div_pos (by linarith) (by linarith), ?_⟩, div_pos (by linarith) (by linarith), ?_⟩, ?_⟩
    · rw [div_lt_one (by linarith)]; linarith
    · rw [div_lt_one (by linarith)]; linarith
    · ext k
      fin_cases k <;> simp [affineSquare, apexCorner, apexBase, apexSide] <;> field_simp <;> ring

/-- The inside of the rectangle of the field (`true`) or of the pair. -/
def fieldInside (field : Bool) : Set Plane :=
  affineSquare (CapPiece.fieldCorner field) (CapPiece.fieldBase field) (CapPiece.fieldSide field) ''
    Ioo 0 1 ×ˢ Ioo 0 1

/-- How far a column has left the core towards its slot at the time `s`. -/
def columnReach (s₀ s : ℝ) : ℝ :=
  (s - s₀) / (1 - s₀) * smoothTransition (2 * ((s - s₀) / (1 - s₀)))

/-- The part of the framing of a column along the bases: all of it at the core, none at the
field. -/
def columnLean (s₀ s : ℝ) : ℝ :=
  1 - smoothTransition (4 * ((s - s₀) / (1 - s₀)) - 2)

/-- The column from the upper or lower side of the field of the cap `b`: along the core from the
angle a quarter turn away to the time `s₀`, then to the slot of the field. -/
def columnStrand (b above : Bool) (l s₀ s : ℝ) : ℝ × ℝ × ℝ :=
  windowPlace b (l / 16) 0
      (CapPiece.fieldMap ((if above then 1 else 3) * columnReach s₀ s, columnReach s₀ s)) +
    (-side b * (side above * (π / 2 * (1 - s) ^ 2)), 0, 0)

/-- Its framing. -/
def columnFraming (b above : Bool) (s₀ s : ℝ) : ℝ × ℝ × ℝ :=
  (-side b * (1 - columnLean s₀ s), 0, side above * columnLean s₀ s)

/-! ### A column along the core -/

/-- The angle of a column at a time. -/
def columnTurn (b above : Bool) (t : ℝ) : ℝ :=
  capAngle b + -side b * (side above * (π / 2 * (1 - t) ^ 2))

variable {s₀ s : ℝ}

theorem columnReach_of_le (h₀ : s₀ < 1) (hs : s ≤ s₀) : columnReach s₀ s = 0 := by
  rw [columnReach, smoothTransition.zero_of_nonpos, mul_zero]
  exact mul_nonpos_of_nonneg_of_nonpos two_pos.le
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

theorem columnReach_one (h₀ : s₀ < 1) : columnReach s₀ 1 = 1 := by
  rw [columnReach, div_self (sub_ne_zero.2 h₀.ne'), _root_.one_mul,
    smoothTransition.one_of_one_le (by norm_num)]

theorem columnLean_of_le (h₀ : s₀ < 1) (hs : s ≤ s₀) : columnLean s₀ s = 1 := by
  have h : (s - s₀) / (1 - s₀) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  rw [columnLean, smoothTransition.zero_of_nonpos (by linarith), sub_zero]

theorem columnLean_one (h₀ : s₀ < 1) : columnLean s₀ 1 = 0 := by
  rw [columnLean, div_self (sub_ne_zero.2 h₀.ne'),
    smoothTransition.one_of_one_le (by norm_num), sub_self]

theorem contDiff_columnReach (s₀ : ℝ) : ContDiff ℝ ∞ (columnReach s₀) :=
  ((contDiff_id.sub contDiff_const).div_const _).mul (smoothTransition.contDiff.comp
    (contDiff_const.mul ((contDiff_id.sub contDiff_const).div_const _)))

theorem contDiff_columnLean (s₀ : ℝ) : ContDiff ℝ ∞ (columnLean s₀) :=
  contDiff_const.sub (smoothTransition.contDiff.comp
    ((contDiff_const.mul ((contDiff_id.sub contDiff_const).div_const _)).sub contDiff_const))

/-- The reach grows after the time `s₀`. -/
theorem exists_hasDerivAt_columnReach (h₀ : s₀ < 1) (s : ℝ) :
    ∃ r, HasDerivAt (columnReach s₀) r s ∧ 0 ≤ r ∧ (s₀ < s → 0 < r) := by
  set x := (s - s₀) / (1 - s₀)
  have hx : HasDerivAt (fun s => (s - s₀) / (1 - s₀)) (1 / (1 - s₀)) s :=
    ((hasDerivAt_id' s).sub_const s₀).div_const _
  have h := hx.mul ((hasDerivAt_smoothTransition _).comp (h := fun s => 2 * ((s - s₀) / (1 - s₀)))
    s (hx.const_mul 2))
  set r := 1 / (1 - s₀) * smoothTransition (2 * x) +
    x * (deriv smoothTransition (2 * x) * (2 * (1 / (1 - s₀))))
  have hd : HasDerivAt (columnReach s₀) r s := h
  have hnn := deriv_smoothTransition_nonneg (2 * x)
  have hi : 0 < 1 / (1 - s₀) := one_div_pos.2 (by linarith)
  have hpos : s₀ < s → 0 < r := fun hs => by
    have hx0 : 0 < x := div_pos (sub_pos.2 hs) (by linarith)
    exact add_pos_of_pos_of_nonneg
      (mul_pos hi (smoothTransition.pos_of_pos (by linarith)))
      (mul_nonneg hx0.le (mul_nonneg hnn (by positivity)))
  refine ⟨r, hd, ?_, hpos⟩
  rcases le_or_gt s s₀ with hs | hs
  · have hx0 : x ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    simp [r, smoothTransition.zero_of_nonpos (show 2 * x ≤ 0 by linarith),
      deriv_smoothTransition_of_nonpos (show 2 * x ≤ 0 by linarith)]
  · exact (hpos hs).le

theorem monotone_columnReach (h₀ : s₀ < 1) : Monotone (columnReach s₀) :=
  monotone_of_deriv_nonneg ((contDiff_columnReach s₀).differentiable (by simp)) fun s => by
    obtain ⟨r, hr, r0, -⟩ := exists_hasDerivAt_columnReach h₀ s
    rwa [hr.deriv]

theorem columnReach_nonneg (h₀ : s₀ < 1) (s : ℝ) : 0 ≤ columnReach s₀ s := by
  rcases le_total s s₀ with h | h
  · rw [columnReach_of_le h₀ h]
  · exact columnReach_of_le h₀ le_rfl ▸ monotone_columnReach h₀ h

theorem columnReach_le_one (h₀ : s₀ < 1) (hs : s ≤ 1) : columnReach s₀ s ≤ 1 :=
  columnReach_one h₀ ▸ monotone_columnReach h₀ hs

/-- Before it leaves the core a column runs along it and its framing is across it. -/
theorem columnStrand_of_le (b above : Bool) (l : ℝ) (h₀ : s₀ < 1) (hs : s ≤ s₀) :
    columnStrand b above l s₀ s = (columnTurn b above s, 0, 0) ∧
      columnFraming b above s₀ s = (0, 0, side above) := by
  have h0 : CapPiece.fieldMap (0, 0) = 0 := by
    simpa [CapPiece.fieldPlane] using CapPiece.fieldPlane_zero
  exact ⟨by simp [columnStrand, windowPlace, columnTurn, columnReach_of_le h₀ hs, h0],
    by simp [columnFraming, columnLean_of_le h₀ hs]⟩

/-- The times of a column outside the coupon across the glued disc of half length `s`. -/
def columnTimes (s : ℝ) : Set ℝ :=
  {t ∈ Icc (0 : ℝ) 1 | (1 - t) ^ 2 ≤ 1 - s}

/-- The square across the glued disc on the upper arc. -/
def handleSquare (s δ : ℝ) (q : unitSquare) : ℝ × ℝ × ℝ :=
  (π / 2 + π * (s * (2 * (q : ℝ × ℝ).2 - 1)) / 2, δ * ((q : ℝ × ℝ).1 - 1 / 2) / 16, 0)

/-- The square of the coupon on the core between the angles `top` and `bot`. -/
def legSquare (w top bot : ℝ) (q : unitSquare) : ℝ × ℝ × ℝ :=
  (bot - (bot - top) * (q : ℝ × ℝ).2, w * ((q : ℝ × ℝ).1 - 1 / 2), 0)

/-! ### Figures -/

section Figures

variable {C : Type u} [Category.{v} C]

/-- The loop of a window outside the insides `S` of its rectangles, rising. -/
def windowLoop (b : Bool) (c o : ℝ) (S : Set Plane) (X : C) : Figure C :=
  curveFigureOn {t | CapPiece.loop t ∉ S ∧ 0 < CapPiece.loopVel t 1}
      (fun t => windowPlace b c o (CapPiece.loop t)) (fun _ => windowFraming b) 1 X ⊔
    curveFigureOn {t | CapPiece.loop t ∉ S ∧ CapPiece.loopVel t 1 < 0}
      (fun t => windowPlace b c o (CapPiece.loop t)) (fun _ => windowFraming b) (-1) X

/-- A piece of the vertical of a window, rising. -/
def windowLine (b : Bool) (c o : ℝ) (J : Set ℝ) (X : C) : Figure C :=
  curveFigureOn J (fun t => windowPlace b c o !₂[0, t]) (fun _ => windowFraming b) 1 X

variable [MonoidalCategory C] (A : C) [FrobeniusObj A]

/-- The morphism at the site `i`: a vertex at the bottom and at the top, else an edge. -/
def siteMorphism (i : Fin 4) : Arrow C :=
  if i = 0 ∨ i = 1 then Arrow.mk (vertexMorphism A) else Arrow.mk (edgeMorphism A)

/-- The square at the site `i` in a window. -/
def siteCoupon (b : Bool) (c o : ℝ) (i : Fin 4) : (unitSquare → ℝ × ℝ × ℝ) × Arrow C :=
  (fun q => windowPlace b c o (affineSquare (apexCorner i) (apexBase i) (apexSide i) q),
    siteMorphism A i)

/-- **The picture of the sheet**: the ring round the core in the plane of the angle `0` with its
exit, the bent arc from the line in the plane of the angle `π` to it, and the core of colour `x`
broken by the coupon `h` below the upper pole, of colour `y` beyond it. -/
def ringPicture [RightRigidCategory C] {x y : C} (h : y ⟶ (xᘁ : C))
    (l R ρ s w top bot : ℝ) : Figure C :=
  windowLoop false l 3 (⋃ i, apexInside i) A ⊔
    windowLine false l 3 (Icc (1 + CapPiece.apexHeight 0) (3 - ρ / l) ∪
      Ici (5 + CapPiece.apexHeight 1)) A ⊔
    windowLine true 1 0 (Ici ρ) A ⊔
    (arcPoints R ρ A, ∅) ⊔
    curveFigureOn (Icc (-(π / 2) + π * s / 2) top) (fun t => (t, 0, 0)) (fun _ => (0, 0, -1)) 1 x ⊔
    curveFigureOn (Icc bot (3 * π / 2 - π * s / 2)) (fun t => (t, 0, 0)) (fun _ => (0, 0, -1))
      (-1) y ⊔
    (∅, range (siteCoupon A false l 3) ∪ {(legSquare w top bot, Arrow.mk h)})

/-- The picture in the cap `b` with its two columns, the field `φ` between `U` above and `V`
below. -/
def capPicture (b : Bool) {U V : C} (φ : (U ⊗ A) ⊗ V ⟶ A) (l s₀ s : ℝ) : Figure C :=
  windowLoop b (l / 16) 0
      ((⋃ i : {i : Fin 4 // i ≠ 0}, apexInside i.1) ∪ ⋃ f, fieldInside f) A ⊔
    windowLine b (l / 16) 0 (Ici (5 + CapPiece.apexHeight 1)) A ⊔
    curveFigureOn (columnTimes s) (columnStrand b true l s₀) (columnFraming b true s₀) 1 U ⊔
    curveFigureOn (columnTimes s) (columnStrand b false l s₀) (columnFraming b false s₀) 1 V ⊔
    (∅, (range fun i : {i : Fin 4 // i ≠ 0} => siteCoupon A b (l / 16) 0 i.1) ∪
      {(fun q : unitSquare => windowPlace b (l / 16) 0 (affineSquare (CapPiece.fieldCorner true)
          (CapPiece.fieldBase true) (CapPiece.fieldSide true) q),
        Arrow.mk ((α_ U A V).inv ≫ φ)),
       (fun q : unitSquare => windowPlace b (l / 16) 0 (affineSquare (CapPiece.fieldCorner false)
          (CapPiece.fieldBase false) (CapPiece.fieldSide false) q),
        Arrow.mk (pairMorphism A))})

/-- **The picture of a sheet that is cut**: the two caps, `φ` at the upper pole and `φ'` at the
lower, and the coupon `h` across the glued disc on the upper arc. -/
def fieldPicture [RightRigidCategory C] {U V U' V' : C} (φ : (U ⊗ A) ⊗ V ⟶ A)
    (φ' : (U' ⊗ A) ⊗ V' ⟶ A) (h : (U'ᘁ : C) ⟶ U) (l s₀ s δ : ℝ) : Figure C :=
  capPicture A true φ l s₀ s ⊔ capPicture A false φ' l s₀ s ⊔
    (∅, {(handleSquare s δ, Arrow.mk h)})

end Figures

end DefectTQFT.FRS

end
