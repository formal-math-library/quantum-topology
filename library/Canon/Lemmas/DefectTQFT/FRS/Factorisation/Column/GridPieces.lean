/-
The values of the pieces of a flat drawing in units of a fortieth.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Column.Curves
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Column.Pieces

/-!
# Pieces of a drawing on the grid

For a flat drawing in units of a fortieth the conditions on a band between two levels are
conditions on numbers: the rectangles of the coupons and the critical heights of the ribbons.

## Main definitions

* `RibbonGraphB.Diagram.IsGridDrawing`: flat drawings given in units of a fortieth.

## Main results

* `RibbonGraphB.Diagram.IsGridDrawing.exists_section`: the section at a level.
* `RibbonGraphB.Diagram.index_of_pair`, `index_of_label`: places in lists of labels.
* `RibbonGraphB.Diagram.IsGridDrawing.value_cup`, `value_cap`, `value_coupon`: the values of the
  bands.
-/

universe v u

open CategoryTheory MonoidalCategory Set TangleB.RibbonCat Autonomous
  Autonomous.WordCat
open DefectTQFT.FrobeniusNetwork (IsPiece HasOneHorizontalBetween planarValue)
open scoped Topology ContDiff

noncomputable section

namespace RibbonGraphB.Diagram

/-- The places of a doubled label, checked over the length of the list. -/
theorem index_of_pair {α : Type*} {l : List α} {n : ℕ}
    (h : ∀ i ∈ List.range (l.length - 1), l[i]? = l[i + 1]? → i = n) :
    ∀ i (hi : i + 1 < l.length), l[i] = l[i + 1] → i = n := fun i hi e =>
  h i (List.mem_range.2 (by omega)) (by
    rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (by omega : i < l.length), e])

/-- The places of a label, checked over the length of the list. -/
theorem index_of_label {α : Type*} {l : List α} {x : α} {n : ℕ}
    (h : ∀ i ∈ List.range l.length, l[i]? = some x → i = n) :
    ∀ i (hi : i < l.length), l[i] = x → i = n := fun i hi e =>
  h i (List.mem_range.2 hi) (by rw [List.getElem?_eq_getElem hi, e])

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {B B' X Y : Boundary C}

/-- A flat drawing with the curves `u`, `w` and the rectangles `box` in units of a fortieth. -/
structure IsGridDrawing (D : Diagram B B') (u w : Fin D.graph.ribbons → ℝ → ℝ)
    (box : Fin D.graph.coupons → GridBox) : Prop where
  isFlat : D.IsFlat
  strand_eq : ∀ r s, D.strand r s = (1 / 2, u r s / 40, w r s / 40)
  contDiff_height : ∀ r, ContDiff ℝ ∞ (w r)
  plaque_eq : ∀ c q, D.plaque c q = (1 / 2, ((box c).left + (box c).width * q.1) / 40,
    ((box c).bottom + (box c).height * q.2) / 40)
  box_pos : ∀ c, 0 < (box c).width ∧ 0 < (box c).height

variable {D : Diagram B B'} {u w : Fin D.graph.ribbons → ℝ → ℝ}
  {box : Fin D.graph.coupons → GridBox} (G : D.IsGridDrawing u w box)
include G

/-- A coupon keeps to the heights of its rectangle. -/
theorem IsGridDrawing.plaque_height (c : Fin D.graph.coupons) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    (D.plaque c q).2.2 ∈ Icc ((box c).bottom / 40) (((box c).bottom + (box c).height) / 40) := by
  have h := (G.box_pos c).2
  rw [G.plaque_eq]
  constructor <;> dsimp only <;> refine div_le_div_of_nonneg_right ?_ (by norm_num) <;>
    nlinarith [hq.2.1, hq.2.2]

/-- A level beside all rectangles meets no coupon. -/
theorem IsGridDrawing.avoid {a : ℝ}
    (h : ∀ c, a < (box c).bottom ∨ (box c).bottom + (box c).height < a) :
    ∀ c, ∀ q ∈ unitSquare, (D.plaque c q).2.2 ≠ a / 40 := fun c q hq e => by
  obtain ⟨h1, h2⟩ := G.plaque_height c hq
  rcases h c with h | h <;> linarith

/-- **The section at a level**, from the table of its crossings. -/
theorem IsGridDrawing.exists_section {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 40)
    (hbox : ∀ c, a < (box c).bottom ∨ (box c).bottom + (box c).height < a)
    (l : List (Fin D.graph.ribbons × ℝ × ℝ × Bool))
    (hmem : ∀ e ∈ l, e.2.1 ∈ Icc (0 : ℝ) 1 ∧ w e.1 e.2.1 = a ∧
      (if e.2.2.2 then 0 < deriv (w e.1) e.2.1 else deriv (w e.1) e.2.1 < 0) ∧
      ∀ᶠ s in 𝓝 e.2.1, u e.1 s = e.2.2.1)
    (hsort : (l.map fun e => e.2.2.1).Pairwise (· < ·))
    (hcomp : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, w r s = a → (r, s) ∈ l.map fun e => (e.1, e.2.1)) :
    D.toSurface.IsCut (a / 40) ∧ ∃ Z, D.IsLevelSection (a / 40) Z (l.map fun e => e.1)
      (l.map fun e => (D.colouring.ribbon e.1, e.2.2.2)) :=
  exists_levelSection G.isFlat G.strand_eq G.contDiff_height ha (G.avoid hbox) l hmem hsort hcomp

theorem IsGridDrawing.hasDerivAt_height (r : Fin D.graph.ribbons) (s : ℝ) :
    HasDerivAt (fun s => (D.strand r s).2.2) (deriv (w r) s / 40) s := by
  simp only [G.strand_eq]
  exact (((G.contDiff_height r).differentiable (by simp)) s).hasDerivAt.div_const 40

theorem IsGridDrawing.deriv_height (r : Fin D.graph.ribbons) (s : ℝ) :
    (deriv (D.strand r) s).2.2 = deriv (w r) s / 40 := by
  rw [TangleB.Curve.deriv_snd_snd ((D.strand_contDiff r).differentiable (by simp) s)]
  exact (G.hasDerivAt_height r s).deriv

theorem IsGridDrawing.height_mem_iff {a b : ℝ} (r : Fin D.graph.ribbons) (s : ℝ) :
    (D.strand r s).2.2 ∈ Icc (a / 40) (b / 40) ↔ w r s ∈ Icc a b := by
  rw [G.strand_eq]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> dsimp only at * <;> linarith

/-- A band with one turn, which has height `A₀ + B₀ s + C₀ s²`. -/
theorem IsGridDrawing.hasOneHorizontal {a b A₀ B₀ C₀ : ℝ} {r₀ : Fin D.graph.ribbons} {s₀ : ℝ}
    (hw : w r₀ = quadHeight A₀ B₀ C₀) (hC : C₀ ≠ 0) (hv : quadHeight A₀ B₀ C₀ s₀ ∈ Ioo a b)
    (hone : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, w r s ∈ Icc a b → deriv (w r) s = 0 → r = r₀ ∧ s = s₀) :
    HasOneHorizontalBetween D (a / 40) (b / 40) := by
  intro r s hs hab hd
  rw [G.height_mem_iff] at hab
  rw [G.deriv_height, div_eq_zero_iff] at hd
  obtain ⟨hr, hs₀⟩ := hone r s hs hab (hd.resolve_right (by norm_num))
  subst hr hs₀
  refine ⟨?_, ?_, fun r' s' hs' hab' hd' => ?_⟩
  · rw [G.strand_eq, hw]
    constructor <;> dsimp only <;> linarith [hv.1, hv.2]
  · have e : iteratedDeriv 2 (fun s' => (D.strand r s').2.2) s = 2 * C₀ / 40 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      have e1 : deriv (fun s' => (D.strand r s').2.2) = fun s' => (B₀ + 2 * C₀ * s') / 40 :=
        funext fun s' => by rw [(G.hasDerivAt_height r s').deriv, hw, deriv_quadHeight]
      rw [e1]
      exact ((((hasDerivAt_id' s).const_mul (2 * C₀)).const_add B₀).div_const 40).deriv.trans
        (by ring)
    rw [e]
    exact div_ne_zero (mul_ne_zero two_ne_zero hC) (by norm_num)
  · rw [G.height_mem_iff] at hab'
    rw [G.deriv_height, div_eq_zero_iff] at hd'
    exact hone r' s' hs' hab' (hd'.resolve_right (by norm_num))

/-- A band beside all rectangles has no coupon. -/
theorem IsGridDrawing.noCoupon {a b : ℝ}
    (h : ∀ c, b < (box c).bottom ∨ (box c).bottom + (box c).height < a) :
    ∀ c, ∀ q ∈ unitSquare, (D.plaque c q).2.2 ∉ Icc (a / 40) (b / 40) := by
  rintro c q hq ⟨h1, h2⟩
  obtain ⟨h3, h4⟩ := G.plaque_height c hq
  rcases h c with h | h <;> linarith

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  (hθ : TensorCat.IsRibbon θ) {T : Diagram X Y}

/-- **The value of a band with a cup.** -/
theorem IsGridDrawing.value_cup {a b : ℝ} (hT : IsPiece T D (a / 40) (b / 40)) (hab : a < b)
    (hbox : ∀ c, b < (box c).bottom ∨ (box c).bottom + (box c).height < a)
    (hone : HasOneHorizontalBetween D (a / 40) (b / 40)) (hX : X.IsCentred)
    {labels : List (Fin D.graph.ribbons)} {word : List (C × Bool)}
    (hY : D.IsLevelSection (b / 40) Y labels word) (L R : List (C × Bool)) (c : C) (d : Bool)
    (hXw : X.colWord = L ++ ([] ++ R)) (hYw : Y.colWord = L ++ ([(c, d), (c, !d)] ++ R))
    (hpair : ∀ i (h : i + 1 < labels.length), labels[i] = labels[i + 1] → i = L.length) :
    planarValue hθ T hX hY.1 = (castIso signedObj hXw).hom ≫
      listWhiskerLeft signedObj L ((appIso signedObj [] R).hom ≫
        (valuation θ c).gen (.cup d) ▷ listObj signedObj R ≫
          (appIso signedObj [(c, d), (c, !d)] R).inv) ≫ (castIso signedObj hYw).inv := by
  obtain ⟨xs, hxs, hlist, rfl, -⟩ := hY.2.2
  exact hT.planarValue_eq_cup hθ G.isFlat (by linarith) (G.noCoupon hbox) hone hX hY.1 hxs hlist
    L R c d hXw hYw fun i h e => hpair i (by simpa using h) (by simpa using e)

/-- **The value of a band with a cap.** -/
theorem IsGridDrawing.value_cap {a b : ℝ} (hT : IsPiece T D (a / 40) (b / 40)) (hab : a < b)
    (hbox : ∀ c, b < (box c).bottom ∨ (box c).bottom + (box c).height < a)
    (hone : HasOneHorizontalBetween D (a / 40) (b / 40))
    {labels : List (Fin D.graph.ribbons)} {word : List (C × Bool)}
    (hX : D.IsLevelSection (a / 40) X labels word) (hY : Y.IsCentred) (L R : List (C × Bool))
    (c : C) (d : Bool)
    (hXw : X.colWord = L ++ ([(c, !d), (c, d)] ++ R)) (hYw : Y.colWord = L ++ ([] ++ R))
    (hpair : ∀ i (h : i + 1 < labels.length), labels[i] = labels[i + 1] → i = L.length) :
    planarValue hθ T hX.1 hY = (castIso signedObj hXw).hom ≫
      listWhiskerLeft signedObj L ((appIso signedObj [(c, !d), (c, d)] R).hom ≫
        (valuation θ c).gen (.cap d) ▷ listObj signedObj R ≫
          (appIso signedObj [] R).inv) ≫ (castIso signedObj hYw).inv := by
  obtain ⟨xs, hxs, hlist, rfl, -⟩ := hX.2.2
  exact hT.planarValue_eq_cap hθ G.isFlat (by linarith) (G.noCoupon hbox) hone hX.1 hY hxs hlist
    L R c d hXw hYw fun i h e => hpair i (by simpa using h) (by simpa using e)

/-- **The value of a band with a coupon.** -/
theorem IsGridDrawing.value_coupon {a b : ℝ} (hT : IsPiece T D (a / 40) (b / 40))
    (hmono : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, w r s ∈ Icc a b → deriv (w r) s ≠ 0)
    (c₀ : Fin D.graph.coupons) (hin : a < (box c₀).bottom ∧ (box c₀).bottom + (box c₀).height < b)
    (honly : ∀ c, c = c₀ ∨ b < (box c).bottom ∨ (box c).bottom + (box c).height < a)
    (hX : X.IsCentred) (hY : Y.IsCentred) (top : Bool)
    {xs : List (Fin D.graph.ribbons × ℝ)}
    (hxs : D.IsCrossingList (if top then b / 40 else a / 40) xs)
    (hlist : (if top then Y else X).pointList = xs.map fun p =>
      (((1 / 2 : ℝ), (D.strand p.1 p.2).2.1), ((1 : ℝ), (0 : ℝ)), D.crossEnd p))
    {labels : List (Fin D.graph.ribbons)} (hlab : xs.map Prod.fst = labels)
    {p₀ : Fin D.graph.ribbons × Bool} {ps : List (Fin D.graph.ribbons × Bool)}
    (hp₀ : D.graph.legs c₀ top = p₀ :: ps) (L M M' R : List (C × Bool))
    (hfirst : ∀ i (h : i < labels.length), labels[i] = p₀.1 → i = L.length)
    (hM : M.length = (D.graph.legs c₀ false).length)
    (hM' : M'.length = (D.graph.legs c₀ true).length)
    (hXw : X.colWord = L ++ (M ++ R)) (hYw : Y.colWord = L ++ (M' ++ R))
    (g : tensorList (M.map signedObj) ⟶ tensorList (M'.map signedObj))
    (hg : Arrow.mk g = Arrow.mk (D.colouring.coupon c₀)) :
    planarValue hθ T hX hY = (castIso signedObj hXw).hom ≫
      listWhiskerLeft signedObj L ((appIso signedObj M R).hom ≫
        ((tensorListIso signedObj M).inv ≫ g ≫ (tensorListIso signedObj M').hom) ▷
          listObj signedObj R ≫ (appIso signedObj M' R).inv) ≫ (castIso signedObj hYw).inv := by
  subst hlab
  have hpos := G.box_pos c₀
  have hab : a < b := by linarith [hpos.2]
  refine hT.planarValue_eq_coupon hθ G.isFlat (by linarith) (fun r s hs hab' => ?_)
    (fun q hq => ?_) (fun c q hq hc => ?_)
    ⟨(box c₀).left / 40, ((box c₀).left + (box c₀).width) / 40, (box c₀).bottom / 40,
      ((box c₀).bottom + (box c₀).height) / 40, by linarith [hpos.1], by linarith [hpos.2],
      fun q _ => by rw [G.plaque_eq]; simp only [Prod.mk.injEq, true_and]; constructor <;> ring⟩
    hX hY top hxs hlist hp₀ L M M' R (fun i h e => hfirst i (by simpa using h) (by simpa using e))
    hM hM' hXw hYw g hg
  · rw [G.height_mem_iff] at hab'
    rw [G.deriv_height]
    exact div_ne_zero (hmono r s hs hab') (by norm_num)
  · obtain ⟨h1, h2⟩ := G.plaque_height c₀ hq
    constructor <;> linarith [hin.1, hin.2]
  · obtain ⟨h1, h2⟩ := G.plaque_height c hq
    obtain ⟨h3, h4⟩ := hc
    rcases honly c with h | h | h
    · exact h
    all_goals exfalso; linarith

end RibbonGraphB.Diagram

end
