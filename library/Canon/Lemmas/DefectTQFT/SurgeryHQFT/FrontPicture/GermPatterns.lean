/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontPicture.Germ
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontPicture.SaddlePatterns

/-!
# Patterns of events in a germ

Among the spectators of a germ a few events about a coupon have the value of one coupon between
the words of the spectators.  That value has the form of its own hypothesis, so the patterns are
put about each other: a coupon with legs turned once or twice, with one more crossing of the outer
legs below or above, and the saddles.

## Main definitions

* `RibbonGraphB.Diagram.Germ.HasSpanValue`: some branches of a germ have the value of one coupon.

## Main results

* `RibbonGraphB.Diagram.Germ.hasSpanValue_coupon`: a coupon alone.
* `Germ.HasSpanValue.turnRight`, `turnLeft`: a leg turned on each side.
* `Germ.HasSpanValue.crossing_below`, `crossing_above`: a crossing of the two legs on one side.
* `Germ.HasSpanValue.saddle`, `cupBeside`: the saddles.
-/

open CategoryTheory MonoidalCategory Set Autonomous
open TangleB.RibbonCat
open DefectTQFT DefectTQFT.SurgeryHQFT

universe v u

noncomputable section

namespace RibbonGraphB.Diagram.Germ

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {A B : Boundary C} {D : Diagram A B} {lo up : ℝ} {ι : Type*} (G : Germ D lo up ι)

/-- **Between two rows the branches `es` and `es'` of a germ are one coupon of the value `g`**,
among the spectators and the branches `l` and `r`. -/
def HasSpanValue (hθ : TensorCat.IsRibbon θ) (W : Finset (ℝ × ℝ)) (L : Set ℝ) (z z' : ℝ)
    (l es es' r : List ι) {Mc Mc' : List (C × Bool)}
    (g : tensorList (Mc.map signedObj) ⟶ tensorList (Mc'.map signedObj)) : Prop :=
  ∃ (hP : G.IsRow z (l ++ (es ++ r))) (hQ : G.IsRow z' (l ++ (es' ++ r)))
    (he : es.map G.letter = Mc) (he' : es'.map G.letter = Mc'),
    HasSlabValue hθ D W L hP.isRowOf.row hQ.isRowOf.row
      ((castIso signedObj (hP.word_split he)).hom ≫
        couponSlab (G.leftWord ++ l.map G.letter) Mc Mc' (r.map G.letter ++ G.rightWord) g ≫
          (castIso signedObj (hQ.word_split he')).inv)

variable {G} {hθ : TensorCat.IsRibbon θ} {W : Finset (ℝ × ℝ)} {L : Set ℝ}
  {z z' z₀ z₁ z₂ z₃ z₄ c c' : ℝ} {l r es es' : List ι} {i j v v' w w' : ι}
  {Lc Rc : List (C × Bool)} {y t a d : C × Bool} {U V : C} {e f : Bool}

/-- A slab with one cup, its words written in other ways. -/
private theorem cup_slab (hP : G.IsRow z es) (hQ : G.IsRow z' es') (e₀ : es = l ++ r)
    (e₁ : es' = l ++ ([i, j] ++ r)) (hi : G.letter i = (U, f)) (hj : G.letter j = (U, !f))
    (eL : G.leftWord ++ l.map G.letter = Lc) (eR : r.map G.letter ++ G.rightWord = Rc)
    (hlt : z < z') (hW : ∀ x ∈ Icc z z', ∀ w ∈ W, x ∉ Icc w.1 w.2)
    (hc : ∀ k, ∀ q ∈ unitSquare, (D.plaque k q).2.2 ∉ Icc z z') (hJ : G.Joins z z' i j c)
    (p : hP.isRowOf.row.word = Lc ++ ([] ++ Rc))
    (q : hQ.isRowOf.row.word = Lc ++ ([(U, f), (U, !f)] ++ Rc)) :
    HasSlabValue hθ D W L hP.isRowOf.row hQ.isRowOf.row
      ((castIso signedObj p).hom ≫ cupSlab θ Lc U f Rc ≫ (castIso signedObj q).inv) := by
  subst e₀ e₁ eL eR
  exact hasSlabValue_cup hP hQ hlt hW hc hJ hi hj

/-- A slab with one cap, its words written in other ways. -/
private theorem cap_slab (hP : G.IsRow z es) (hQ : G.IsRow z' es')
    (e₀ : es = l ++ ([i, j] ++ r)) (e₁ : es' = l ++ r) (hi : G.letter i = (V, !e))
    (hj : G.letter j = (V, e)) (eL : G.leftWord ++ l.map G.letter = Lc)
    (eR : r.map G.letter ++ G.rightWord = Rc) (hlt : z < z')
    (hW : ∀ x ∈ Icc z z', ∀ w ∈ W, x ∉ Icc w.1 w.2)
    (hc : ∀ k, ∀ q ∈ unitSquare, (D.plaque k q).2.2 ∉ Icc z z') (hJ : G.Joins z z' i j c)
    (p : hP.isRowOf.row.word = Lc ++ ([(V, !e), (V, e)] ++ Rc))
    (q : hQ.isRowOf.row.word = Lc ++ ([] ++ Rc)) :
    HasSlabValue hθ D W L hP.isRowOf.row hQ.isRowOf.row
      ((castIso signedObj p).hom ≫ capSlab θ Lc V e Rc ≫ (castIso signedObj q).inv) := by
  subst e₀ e₁ eL eR
  exact hasSlabValue_cap hP hQ hlt hW hc hJ hi hj

/-- Between two heights the branches `i` and `j`, neighbours among `l` and `r`, cross once, the
left one in front on its way to the right for `p = true`, and nothing else happens. -/
structure CrossOnce (G : Germ D lo up ι) (z z' : ℝ) (l : List ι) (i j : ι) (r : List ι)
    (p : Bool) : Prop where
  plaques : ∀ k, ∀ q ∈ unitSquare, (D.plaque k q).2.2 ∉ Icc z z'
  ends : ∀ k, ∀ s, s = (G.branch k).start ∨ s = (G.branch k).stop →
    (G.branch k).height s ∈ Icc z z' → (deriv (D.strand (G.branch k).ribbon) s).2.2 ≠ 0
  ordered_left : (l ++ i :: r).Pairwise fun k k' =>
    (G.branch k).LeftOn (Icc z z') (G.branch k')
  ordered_right : (l ++ j :: r).Pairwise fun k k' =>
    (G.branch k).LeftOn (Icc z z') (G.branch k')
  front : ∀ s ∈ Icc (G.branch i).start (G.branch i).stop,
    ∀ s' ∈ Icc (G.branch j).start (G.branch j).stop, (G.branch i).height s ∈ Icc z z' →
      (D.strand (G.branch i).ribbon s).2 = (D.strand (G.branch j).ribbon s').2 →
        if p then (D.strand (G.branch j).ribbon s').1 < (D.strand (G.branch i).ribbon s).1
        else (D.strand (G.branch i).ribbon s).1 < (D.strand (G.branch j).ribbon s').1

/-- A slab with one crossing, its words written in other ways. -/
private theorem cross_slab {x : Bool} (hX : G.CrossOnce z z' l i j r x) (hP : G.IsRow z es)
    (hQ : G.IsRow z' es') (e₀ : es = l ++ ([i, j] ++ r)) (e₁ : es' = l ++ ([j, i] ++ r))
    (hi : G.letter i = y) (hj : G.letter j = t) (eL : G.leftWord ++ l.map G.letter = Lc)
    (eR : r.map G.letter ++ G.rightWord = Rc) (hlt : z < z')
    (p : hP.isRowOf.row.word = Lc ++ y :: t :: Rc)
    (q : hQ.isRowOf.row.word = Lc ++ t :: y :: Rc) :
    HasSlabValue hθ D W L hP.isRowOf.row hQ.isRowOf.row
      ((castIso signedObj p).hom ≫ crossSlab Lc x y t Rc ≫ (castIso signedObj q).inv) := by
  subst e₀ e₁ eL eR hi hj
  exact hasSlabValue_crossing hP hQ hlt hX.plaques hX.ends hX.ordered_left hX.ordered_right x
    hX.front

/-- The value of a span, its words written in other ways. -/
private theorem span_slab {Mc Mc' : List (C × Bool)}
    {g : tensorList (Mc.map signedObj) ⟶ tensorList (Mc'.map signedObj)}
    (h : G.HasSpanValue hθ W L z z' l es es' r g) (hP : G.IsRow z (l ++ (es ++ r)))
    (hQ : G.IsRow z' (l ++ (es' ++ r))) (eL : G.leftWord ++ l.map G.letter = Lc)
    (eR : r.map G.letter ++ G.rightWord = Rc)
    (p : hP.isRowOf.row.word = Lc ++ (Mc ++ Rc)) (q : hQ.isRowOf.row.word = Lc ++ (Mc' ++ Rc)) :
    HasSlabValue hθ D W L hP.isRowOf.row hQ.isRowOf.row
      ((castIso signedObj p).hom ≫ couponSlab Lc Mc Mc' Rc g ≫ (castIso signedObj q).inv) := by
  subst eL eR
  obtain ⟨_, _, _, _, h⟩ := h
  exact h

/-- **A coupon alone.** -/
theorem hasSpanValue_coupon (hP : G.IsRow z (l ++ (es ++ r)))
    (hQ : G.IsRow z' (l ++ (es' ++ r))) (hlt : z < z')
    (hW : ∀ x ∈ Icc z z', ∀ w ∈ W, x ∉ Icc w.1 w.2)
    (hends : ∀ k, ∀ s, s = (G.branch k).start ∨ s = (G.branch k).stop →
      (G.branch k).height s ∈ Icc z z' → (deriv (D.strand (G.branch k).ribbon) s).2.2 ≠ 0)
    {c₀ : Fin D.graph.coupons}
    (hout : ∀ r e top, (r, e) ∈ D.graph.legs c₀ top → e = !top ∧ D.graph.dir r = true)
    (hin : ∀ q ∈ unitSquare, (D.plaque c₀ q).2.2 ∈ Ioo z z')
    (honly : ∀ c, ∀ q ∈ unitSquare, (D.plaque c q).2.2 ∈ Icc z z' → c = c₀)
    {Mc Mc' : List (C × Bool)}
    (g : tensorList (Mc.map signedObj) ⟶ tensorList (Mc'.map signedObj))
    (hg : Arrow.mk g = Arrow.mk (D.colouring.coupon c₀))
    (hlegs : ∀ top, (D.graph.legs c₀ top).map (fun p => (D.colouring.ribbon p.1, true)) =
      if top then Mc' else Mc)
    (hMc : Mc ≠ []) (he : es.map G.letter = Mc) (he' : es'.map G.letter = Mc')
    (hend : ∀ i ∈ es, ((G.branch i).ribbon, true) ∈ D.graph.legs c₀ false ∧
      (G.branch i).stop = 1 ∧ (D.strand (G.branch i).ribbon 1).2.2 ∈ Icc z z') :
    G.HasSpanValue hθ W L z z' l es es' r g :=
  ⟨hP, hQ, he, he', hasSlabValue_coupon hP hQ hlt hW hends hout hin honly g hg hlegs hMc he he'
    hend⟩

namespace HasSpanValue

/-- **A turned coupon**: a cup on the right, the coupon, a cap on the left. -/
theorem turnRight {g : signedObj a ⊗ signedObj (U, f) ⟶ signedObj (V, e) ⊗ signedObj d}
    (h : G.HasSpanValue hθ W L z₁ z₂ (l ++ [v']) [i, w] [v, j] (w' :: r)
      (Mc := [a, (U, f)]) (Mc' := [(V, e), d]) g)
    (hv : G.letter v' = (V, !e)) (hw : G.letter w' = (U, !f))
    (hP : G.IsRow z₀ (l ++ ([v', i] ++ r))) (hQ : G.IsRow z₃ (l ++ ([j, w'] ++ r)))
    (hcup : G.Joins z₀ z₁ w w' c) (hcap : G.Joins z₂ z₃ v' v c')
    (hW₀ : ∀ x ∈ Icc z₀ z₁, ∀ w ∈ W, x ∉ Icc w.1 w.2)
    (hW₂ : ∀ x ∈ Icc z₂ z₃, ∀ w ∈ W, x ∉ Icc w.1 w.2)
    (hc₀ : ∀ k, ∀ q ∈ unitSquare, (D.plaque k q).2.2 ∉ Icc z₀ z₁)
    (hc₂ : ∀ k, ∀ q ∈ unitSquare, (D.plaque k q).2.2 ∉ Icc z₂ z₃)
    (hL : L ⊆ Ioo 0 1) (h₀ : z₀ ∈ insert 0 L) (h₁ : z₁ ∈ L) (h₂ : z₂ ∈ L)
    (h₃ : z₃ ∈ insert 1 L) (h₀₁ : z₀ < z₁) (h₁₂ : z₁ < z₂) (h₂₃ : z₂ < z₃) :
    G.HasSpanValue hθ W L z₀ z₃ l [v', i] [j, w'] r (Mc := [(V, !e), a]) (Mc' := [d, (U, !f)])
      (BookPicture.turnRight g (cupPair θ U f) (capPair θ V e)) := by
  obtain ⟨hP₁, hP₂, he, he', -⟩ := id h
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at he he'
  refine ⟨hP, hQ, by simp [hv, he.1], by simp [hw, he'.2], ?_⟩
  refine hasSlabValue_turnRight e f (P₀ := hP.isRowOf.row) (P₁ := hP₁.isRowOf.row)
    (P₂ := hP₂.isRowOf.row) (P₃ := hQ.isRowOf.row)
    (u₀ := by simp [hP.row_word, hv, he.1]) (v₁ := by simp [hP₁.row_word, hv, hw, he.1, he.2])
    (u₁ := by simp [hP₁.row_word, hv, hw, he.1, he.2])
    (v₂ := by simp [hP₂.row_word, hv, hw, he'.1, he'.2])
    (u₂ := by simp [hP₂.row_word, hv, hw, he'.1, he'.2])
    (v₃ := by simp [hQ.row_word, hw, he'.2])
    ?_ ?_ ?_ hL h₀ h₁ h₂ h₃ h₀₁ h₁₂ h₂₃ _ _
  · exact cup_slab (l := l ++ [v', i]) (r := r) hP hP₁ (by simp) (by simp) he.2 hw
      (by simp [hv, he.1]) rfl h₀₁ hW₀ hc₀ hcup _ _
  · exact span_slab h hP₁ hP₂ (by simp [hv]) (by simp [hw]) _ _
  · exact cap_slab (l := l) (r := [j, w'] ++ r) hP₂ hQ (by simp) (by simp) hv he'.1 rfl
      (by simp [hw, he'.2]) h₂₃ hW₂ hc₂ hcap _ _

/-- **A turned coupon**: a cup on the left, the coupon, a cap on the right. -/
theorem turnLeft {g : signedObj (V, !f) ⊗ signedObj a ⟶ signedObj d ⊗ signedObj (U, !e)}
    (h : G.HasSpanValue hθ W L z₁ z₂ (l ++ [v]) [v', i] [j, w'] (w :: r)
      (Mc := [(V, !f), a]) (Mc' := [d, (U, !e)]) g)
    (hv : G.letter v = (V, f)) (hw : G.letter w = (U, e))
    (hP : G.IsRow z₀ (l ++ ([i, w] ++ r))) (hQ : G.IsRow z₃ (l ++ ([v, j] ++ r)))
    (hcup : G.Joins z₀ z₁ v v' c) (hcap : G.Joins z₂ z₃ w' w c')
    (hW₀ : ∀ x ∈ Icc z₀ z₁, ∀ w ∈ W, x ∉ Icc w.1 w.2)
    (hW₂ : ∀ x ∈ Icc z₂ z₃, ∀ w ∈ W, x ∉ Icc w.1 w.2)
    (hc₀ : ∀ k, ∀ q ∈ unitSquare, (D.plaque k q).2.2 ∉ Icc z₀ z₁)
    (hc₂ : ∀ k, ∀ q ∈ unitSquare, (D.plaque k q).2.2 ∉ Icc z₂ z₃)
    (hL : L ⊆ Ioo 0 1) (h₀ : z₀ ∈ insert 0 L) (h₁ : z₁ ∈ L) (h₂ : z₂ ∈ L)
    (h₃ : z₃ ∈ insert 1 L) (h₀₁ : z₀ < z₁) (h₁₂ : z₁ < z₂) (h₂₃ : z₂ < z₃) :
    G.HasSpanValue hθ W L z₀ z₃ l [i, w] [v, j] r (Mc := [a, (U, e)]) (Mc' := [(V, f), d])
      (BookPicture.turnLeft g (cupPair θ V f) (capPair θ U e)) := by
  obtain ⟨hP₁, hP₂, he, he', -⟩ := id h
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at he he'
  refine ⟨hP, hQ, by simp [hw, he.2], by simp [hv, he'.1], ?_⟩
  refine hasSlabValue_turnLeft e f (P₀ := hP.isRowOf.row) (P₁ := hP₁.isRowOf.row)
    (P₂ := hP₂.isRowOf.row) (P₃ := hQ.isRowOf.row)
    (u₀ := by simp [hP.row_word, hw, he.2]) (v₁ := by simp [hP₁.row_word, hv, hw, he.1, he.2])
    (u₁ := by simp [hP₁.row_word, hv, hw, he.1, he.2])
    (v₂ := by simp [hP₂.row_word, hv, hw, he'.1, he'.2])
    (u₂ := by simp [hP₂.row_word, hv, hw, he'.1, he'.2])
    (v₃ := by simp [hQ.row_word, hv, he'.1])
    ?_ ?_ ?_ hL h₀ h₁ h₂ h₃ h₀₁ h₁₂ h₂₃ _ _
  · exact cup_slab (l := l) (r := [i, w] ++ r) hP hP₁ (by simp) (by simp) hv he.1 rfl
      (by simp [hw, he.2]) h₀₁ hW₀ hc₀ hcup _ _
  · exact span_slab h hP₁ hP₂ (by simp [hv]) (by simp [hw]) _ _
  · exact cap_slab (l := l ++ [v, j]) (r := r) hP₂ hQ (by simp) (by simp) he'.2 hw
      (by simp [hv, he'.1]) rfl h₂₃ hW₂ hc₂ hcap _ _

variable {p q : C × Bool}

/-- **A crossing of the two legs below.** -/
theorem crossing_below {g : signedObj t ⊗ signedObj y ⟶ signedObj p ⊗ signedObj q}
    (h : G.HasSpanValue hθ W L z₁ z₂ l [j, i] es' r (Mc := [t, y]) (Mc' := [p, q]) g) {x : Bool}
    (hX : G.CrossOnce z₀ z₁ l i j r x) (hP : G.IsRow z₀ (l ++ ([i, j] ++ r)))
    (hL : L ⊆ Ioo 0 1) (h₀ : z₀ ∈ insert 0 L) (h₁ : z₁ ∈ L) (h₂ : z₂ ∈ insert 1 L)
    (h₀₁ : z₀ < z₁) (h₁₂ : z₁ < z₂) :
    G.HasSpanValue hθ W L z₀ z₂ l [i, j] es' r (Mc := [y, t]) (Mc' := [p, q])
      (crossMap x (signedObj y) (signedObj t) ≫ g) := by
  obtain ⟨hP₁, hP₂, he, he', -⟩ := id h
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at he
  refine ⟨hP, hP₂, by simp [he.1, he.2], he', ?_⟩
  refine hasSlabValue_crossing_coupon (u₀ := hP.word_split (w := [y, t]) (by simp [he.1, he.2]))
    (v₁ := hP₁.word_split (w := [t, y]) (by simp [he.1, he.2]))
    (u₁ := hP₁.word_split (w := [t, y]) (by simp [he.1, he.2]))
    (v₂ := hP₂.word_split he') ?_ ?_ hL h₀ h₁ h₂ h₀₁ h₁₂ _ _
  · exact cross_slab hX hP hP₁ rfl rfl he.2 he.1 rfl rfl h₀₁ _ _
  · exact span_slab h hP₁ hP₂ rfl rfl _ _

/-- **A crossing of the two legs above.** -/
theorem crossing_above {g : signedObj p ⊗ signedObj q ⟶ signedObj y ⊗ signedObj t}
    (h : G.HasSpanValue hθ W L z₀ z₁ l es [i, j] r (Mc := [p, q]) (Mc' := [y, t]) g) {x : Bool}
    (hX : G.CrossOnce z₁ z₂ l i j r x) (hQ : G.IsRow z₂ (l ++ ([j, i] ++ r)))
    (hL : L ⊆ Ioo 0 1) (h₀ : z₀ ∈ insert 0 L) (h₁ : z₁ ∈ L) (h₂ : z₂ ∈ insert 1 L)
    (h₀₁ : z₀ < z₁) (h₁₂ : z₁ < z₂) :
    G.HasSpanValue hθ W L z₀ z₂ l es [j, i] r (Mc := [p, q]) (Mc' := [t, y])
      (g ≫ crossMap x (signedObj y) (signedObj t)) := by
  obtain ⟨hP₁, hP₂, he, he', -⟩ := id h
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at he'
  refine ⟨hP₁, hQ, he, by simp [he'.1, he'.2], ?_⟩
  refine hasSlabValue_coupon_crossing (u₀ := hP₁.word_split he)
    (v₁ := hP₂.word_split (w := [y, t]) (by simp [he'.1, he'.2]))
    (u₁ := hP₂.word_split (w := [y, t]) (by simp [he'.1, he'.2]))
    (v₂ := hQ.word_split (w := [t, y]) (by simp [he'.1, he'.2])) ?_ ?_ hL h₀ h₁ h₂ h₀₁ h₁₂ _ _
  · exact span_slab h hP₁ hP₂ rfl rfl _ _
  · exact cross_slab hX hP₂ hQ rfl rfl he'.1 he'.2 rfl rfl h₁₂ _ _

/-- **A saddle**: a cup on the right, a crossing, the coupon, a cap. -/
theorem saddle {g : signedObj a ⊗ signedObj (U, f) ⟶ signedObj d ⊗ signedObj (V, !e)}
    (h : G.HasSpanValue hθ W L z₂ z₃ l [i, w] [j, v'] (v :: w' :: r)
      (Mc := [a, (U, f)]) (Mc' := [d, (V, !e)]) g)
    (hv : G.letter v = (V, e)) (hw : G.letter w' = (U, !f))
    (hP : G.IsRow z₀ (l ++ ([i, v] ++ r))) (hP₁ : G.IsRow z₁ (l ++ ([i, v, w, w'] ++ r)))
    (hQ : G.IsRow z₄ (l ++ ([j, w'] ++ r))) (hcup : G.Joins z₀ z₁ w w' c) {x : Bool}
    (hX : G.CrossOnce z₁ z₂ (l ++ [i]) v w (w' :: r) x) (hcap : G.Joins z₃ z₄ v' v c')
    (hW₀ : ∀ x ∈ Icc z₀ z₁, ∀ w ∈ W, x ∉ Icc w.1 w.2)
    (hW₃ : ∀ x ∈ Icc z₃ z₄, ∀ w ∈ W, x ∉ Icc w.1 w.2)
    (hc₀ : ∀ k, ∀ q ∈ unitSquare, (D.plaque k q).2.2 ∉ Icc z₀ z₁)
    (hc₃ : ∀ k, ∀ q ∈ unitSquare, (D.plaque k q).2.2 ∉ Icc z₃ z₄)
    (hL : L ⊆ Ioo 0 1) (h₀ : z₀ ∈ insert 0 L) (h₁ : z₁ ∈ L) (h₂ : z₂ ∈ L) (h₃ : z₃ ∈ L)
    (h₄ : z₄ ∈ insert 1 L) (h₀₁ : z₀ < z₁) (h₁₂ : z₁ < z₂) (h₂₃ : z₂ < z₃) (h₃₄ : z₃ < z₄) :
    G.HasSpanValue hθ W L z₀ z₄ l [i, v] [j, w'] r (Mc := [a, (V, e)]) (Mc' := [d, (U, !f)])
      (BookPicture.saddle g (crossMap x (signedObj (V, e)) (signedObj (U, f))) (cupPair θ U f)
        (capPair θ V e)) := by
  obtain ⟨hP₂, hP₃, he, he', -⟩ := id h
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at he he'
  refine ⟨hP, hQ, by simp [hv, he.1], by simp [hw, he'.1], ?_⟩
  refine hasSlabValue_saddle e f (P₀ := hP.isRowOf.row) (P₁ := hP₁.isRowOf.row)
    (P₂ := hP₂.isRowOf.row) (P₃ := hP₃.isRowOf.row) (P₄ := hQ.isRowOf.row)
    (u₀ := by simp [hP.row_word, hv, he.1]) (v₁ := by simp [hP₁.row_word, hv, hw, he.1, he.2])
    (u₁ := by simp [hP₁.row_word, hv, hw, he.1, he.2])
    (v₂ := by simp [hP₂.row_word, hv, hw, he.1, he.2])
    (u₂ := by simp [hP₂.row_word, hv, hw, he.1, he.2])
    (v₃ := by simp [hP₃.row_word, hv, hw, he'.1, he'.2])
    (u₃ := by simp [hP₃.row_word, hv, hw, he'.1, he'.2])
    (v₄ := by simp [hQ.row_word, hw, he'.1])
    ?_ ?_ ?_ ?_ hL h₀ h₁ h₂ h₃ h₄ h₀₁ h₁₂ h₂₃ h₃₄ _ _
  · exact cup_slab (l := l ++ [i, v]) (r := r) hP hP₁ (by simp) (by simp) he.2 hw
      (by simp [hv, he.1]) rfl h₀₁ hW₀ hc₀ hcup _ _
  · exact cross_slab hX hP₁ hP₂ (by simp) (by simp) hv he.2 (by simp [he.1]) (by simp [hw])
      h₁₂ _ _
  · exact span_slab h hP₂ hP₃ rfl (by simp [hv, hw]) _ _
  · exact cap_slab (l := l ++ [j]) (r := w' :: r) hP₃ hQ (by simp) (by simp) he'.2 hv
      (by simp [he'.1]) (by simp [hw]) h₃₄ hW₃ hc₃ hcap _ _

/-- **A saddle with the cup beside the coupon**: a cup between two strands, the coupon, a
crossing above it, a cap on the right. -/
theorem cupBeside {g : signedObj a ⊗ signedObj (U, f) ⟶ signedObj d ⊗ signedObj (V, !e)}
    (h : G.HasSpanValue hθ W L z₁ z₂ l [i, w] [j, v'] (w' :: v :: r)
      (Mc := [a, (U, f)]) (Mc' := [d, (V, !e)]) g)
    (hv : G.letter v = (V, e)) (hw : G.letter w' = (U, !f))
    (hP : G.IsRow z₀ (l ++ ([i, v] ++ r))) (hP₃ : G.IsRow z₃ (l ++ ([j, w', v', v] ++ r)))
    (hQ : G.IsRow z₄ (l ++ ([j, w'] ++ r))) (hcup : G.Joins z₀ z₁ w w' c) {x : Bool}
    (hX : G.CrossOnce z₂ z₃ (l ++ [j]) v' w' (v :: r) x) (hcap : G.Joins z₃ z₄ v' v c')
    (hW₀ : ∀ x ∈ Icc z₀ z₁, ∀ w ∈ W, x ∉ Icc w.1 w.2)
    (hW₃ : ∀ x ∈ Icc z₃ z₄, ∀ w ∈ W, x ∉ Icc w.1 w.2)
    (hc₀ : ∀ k, ∀ q ∈ unitSquare, (D.plaque k q).2.2 ∉ Icc z₀ z₁)
    (hc₃ : ∀ k, ∀ q ∈ unitSquare, (D.plaque k q).2.2 ∉ Icc z₃ z₄)
    (hL : L ⊆ Ioo 0 1) (h₀ : z₀ ∈ insert 0 L) (h₁ : z₁ ∈ L) (h₂ : z₂ ∈ L) (h₃ : z₃ ∈ L)
    (h₄ : z₄ ∈ insert 1 L) (h₀₁ : z₀ < z₁) (h₁₂ : z₁ < z₂) (h₂₃ : z₂ < z₃) (h₃₄ : z₃ < z₄) :
    G.HasSpanValue hθ W L z₀ z₄ l [i, v] [j, w'] r (Mc := [a, (V, e)]) (Mc' := [d, (U, !f)])
      (BookPicture.saddle g (crossMap x (signedObj (V, e)) (signedObj (U, f))) (cupPair θ U f)
        (capPair θ V e)) := by
  obtain ⟨hP₁, hP₂, he, he', -⟩ := id h
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at he he'
  refine ⟨hP, hQ, by simp [hv, he.1], by simp [hw, he'.1], ?_⟩
  refine hasSlabValue_cupBeside e f (P₀ := hP.isRowOf.row) (P₁ := hP₁.isRowOf.row)
    (P₂ := hP₂.isRowOf.row) (P₃ := hP₃.isRowOf.row) (P₄ := hQ.isRowOf.row)
    (u₀ := by simp [hP.row_word, hv, he.1]) (v₁ := by simp [hP₁.row_word, hv, hw, he.1, he.2])
    (u₁ := by simp [hP₁.row_word, hv, hw, he.1, he.2])
    (v₂ := by simp [hP₂.row_word, hv, hw, he'.1, he'.2])
    (u₂ := by simp [hP₂.row_word, hv, hw, he'.1, he'.2])
    (v₃ := by simp [hP₃.row_word, hv, hw, he'.1, he'.2])
    (u₃ := by simp [hP₃.row_word, hv, hw, he'.1, he'.2])
    (v₄ := by simp [hQ.row_word, hw, he'.1])
    ?_ ?_ ?_ ?_ hL h₀ h₁ h₂ h₃ h₄ h₀₁ h₁₂ h₂₃ h₃₄ _ _
  · exact cup_slab (l := l ++ [i]) (r := v :: r) hP hP₁ (by simp) (by simp) he.2 hw
      (by simp [he.1]) (by simp [hv]) h₀₁ hW₀ hc₀ hcup _ _
  · exact span_slab h hP₁ hP₂ rfl (by simp [hv, hw]) _ _
  · exact cross_slab hX hP₂ hP₃ (by simp) (by simp) he'.2 hw (by simp [he'.1]) (by simp [hv])
      h₂₃ _ _
  · exact cap_slab (l := l ++ [j, w']) (r := r) hP₃ hQ (by simp) (by simp) he'.2 hv
      (by simp [hw, he'.1]) rfl h₃₄ hW₃ hc₃ hcap _ _

end HasSpanValue

end RibbonGraphB.Diagram.Germ

end
