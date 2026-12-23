/-
The value of a planar piece with one coupon and no horizontal point.
-/
import Canon.Lemmas.DefectTQFT.FRS.Slicing.CouponStandard

/-!
# The value of a coupon piece

The standard picture of a piece with lanes is the stack of a slide, a drawn coupon between strands
and a slide, so its value is the morphism of the coupon between passive strands.

## Main results

* `DefectTQFT.FrobeniusNetwork.CouponLanes.planarValue_eq`: the value.
-/

universe v u

open CategoryTheory MonoidalCategory Set RibbonGraphB Autonomous
open TangleB.RibbonCat (signedObj)
open scoped ContDiff

noncomputable section

namespace DefectTQFT.FrobeniusNetwork

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- Things indexed by the points of two boundaries with one word, read through a list of their
common index. -/
theorem exists_place_iff {ι : Type*} {B B' : Boundary C} {l : List ι} {f f' : ι → ℝ}
    {c : ι → C × Bool} (hp : places B = l.map f) (hp' : places B' = l.map f')
    (hw : B.colWord = l.map c) (h : B.colWord = B'.colWord) (p : ℝ → ℝ → C × Bool → Prop) :
    (∃ i, p (place B i) (place B' (i.cast (congrArg List.length h))) (B.colWord.get i)) ↔
      ∃ r ∈ l, p (f r) (f' r) (c r) := by
  have hlen : B.colWord.length = l.length := by rw [hw, List.length_map]
  have key : ∀ (n : ℕ) (hn : n < B.colWord.length),
      place B ⟨n, hn⟩ = f (l[n]'(hlen ▸ hn)) ∧
      place B' ⟨n, by rw [← h]; exact hn⟩ = f' (l[n]'(hlen ▸ hn)) ∧
      B.colWord[n] = c (l[n]'(hlen ▸ hn)) := fun n hn => by
    refine ⟨?_, ?_, ?_⟩
    · rw [← places_getElem]
      simp [hp]
    · rw [← places_getElem]
      simp [hp']
    · simp [hw]
  constructor
  · rintro ⟨⟨n, hn⟩, hi⟩
    obtain ⟨h1, h2, h3⟩ := key n hn
    refine ⟨l[n]'(hlen ▸ hn), List.getElem_mem _, ?_⟩
    rw [← h1, ← h2, ← h3]
    exact hi
  · rintro ⟨r, hr, hi⟩
    obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.1 hr
    obtain ⟨h1, h2, h3⟩ := key n (hlen.symm ▸ hn)
    refine ⟨⟨n, hlen.symm ▸ hn⟩, ?_⟩
    rw [← h1, ← h2, ← h3] at hi
    exact hi

variable {X Y : Boundary C} {D : Diagram X Y}

namespace CouponLanes

variable (L : CouponLanes D)

/-- The word of a face is the word of the strands that pass with the legs between them. -/
theorem colWord_face_split (hD : IsUprightDiagram D) (hX : X.IsCentred) (hY : Y.IsCentred) :
    X.colWord = L.lefts.map (endOf D) ++ (L.below.map (endOf D) ++ L.rights.map (endOf D)) ∧
      Y.colWord = L.lefts.map (endOf D) ++ (L.above.map (endOf D) ++ L.rights.map (endOf D)) :=
  ⟨by simpa [face] using L.colWord_face hD hX hY false,
    by simpa [face] using L.colWord_face hD hX hY true⟩

/-- A standard lane is made of the slides and the drawn lane between them. -/
theorem planarFigure_lane {e : Fin D.graph.ribbons → ℝ → ℝ} (he : L.IsTarget e)
    (r : Fin D.graph.ribbons) (a : C × Bool) (z : _) :
    z ∈ (planarFigure (L.targetSpan r) (L.lane e r) a).1 ↔
      (r ∈ L.face false ∧ z ∈ ((planarFigure (Icc 0 1) (slidePath (L.pos r 0) (e r 0)) a).map
        (squeeze false)).1) ∨
      z ∈ (((planarFigure (L.middleSpan r) (e r) a).map (squeeze false)).map (squeeze true)).1 ∨
      (r ∈ L.face true ∧ z ∈ (((planarFigure (Icc 0 1) (slidePath (e r 1) (L.pos r 1)) a).map
        (squeeze true)).map (squeeze true)).1) := by
  have hl : Differentiable ℝ (L.lane e r) :=
    (contDiff_laneTarget (he.contDiff r) _ _).differentiable (by simp)
  have hs : ∀ x y : ℝ, Differentiable ℝ (slidePath x y) := fun x y =>
    (contDiff_slidePath x y).differentiable (by simp)
  have he' : Differentiable ℝ (e r) := (he.contDiff r).differentiable (by simp)
  have h1 : (planarFigure (Icc (0 : ℝ) 1) (slidePath (L.pos r 0) (e r 0)) a).map (squeeze false) =
      planarFigure (Icc 0 (1 / 2)) (L.lane e r) a := by
    rw [map_squeeze_planarFigure (C := C) false zero_lt_one (g := L.lane e r) (hs _ _) hl
      fun h hh => ?_]
    · simp only [level, Bool.false_eq_true, if_false]
      norm_num
    · simp only [level, Bool.false_eq_true, if_false, zero_add, lane]
      rw [laneTarget_of_le (he.const_low r) _ _ (by linarith [hh.2])]
      congr 1
      ring
  have h2 : ∀ {p q : ℝ}, 0 ≤ p → p < q → q ≤ 1 →
      ((planarFigure (Icc p q) (e r) a).map (squeeze false)).map (squeeze true) =
        planarFigure (Icc (1 / 2 + p / 4) (1 / 2 + q / 4)) (L.lane e r) a := by
    intro p q hp hpq hq
    have hm : Differentiable ℝ fun k => e r (2 * k) := he'.comp (differentiable_id.const_mul 2)
    have hpq' : (level false + p) / 2 < (level false + q) / 2 := by linarith
    rw [map_squeeze_planarFigure (C := C) false hpq (g := fun k => e r (2 * k)) he'
        hm fun h _ => by
          simp only [level, Bool.false_eq_true, if_false]; congr 1; ring,
      map_squeeze_planarFigure (C := C) true (g := L.lane e r) hpq' hm hl fun h hh => ?_]
    · congr 2 <;> simp [level] <;> ring
    · simp only [level, if_true, Bool.false_eq_true, if_false, zero_add, mem_Icc] at hh ⊢
      rw [lane, laneTarget_of_mem _ _ _ ⟨by linarith [hh.1], by linarith [hh.2]⟩]
      congr 1
      ring
  have h3 : ((planarFigure (Icc (0 : ℝ) 1) (slidePath (e r 1) (L.pos r 1)) a).map
      (squeeze true)).map (squeeze true) = planarFigure (Icc (3 / 4) 1) (L.lane e r) a := by
    have hm : Differentiable ℝ fun k => slidePath (e r 1) (L.pos r 1) (2 * k - 1) :=
      (hs _ _).comp ((differentiable_id.const_mul 2).sub_const 1)
    have hlt : (level true + 0) / 2 < (level true + 1) / 2 := by linarith
    rw [map_squeeze_planarFigure (C := C) true zero_lt_one
        (g := fun k => slidePath (e r 1) (L.pos r 1) (2 * k - 1)) (hs _ _)
        hm fun h _ => by
          simp only [level, if_true]; congr 1; ring,
      map_squeeze_planarFigure (C := C) true (g := L.lane e r) hlt hm hl fun h hh => ?_]
    · congr 2 <;> norm_num [level]
    · simp only [level, if_true, mem_Icc] at hh ⊢
      rw [lane, laneTarget_of_ge (he.const_high r) _ _ (by linarith [hh.1])]
      congr 1
      ring
  have hn := L.nodup
  simp only [List.nodup_append, List.mem_append] at hn
  rw [h1, h3, targetSpan, middleSpan]
  by_cases hb : r ∈ L.below
  · have hf : r ∈ L.face false := by simp [face, hb]
    have hf' : r ∉ L.face true := by
      simp only [face, if_true, List.mem_append]
      rintro ((h | h) | h)
      exacts [hn.1.1.2.2 r h r hb rfl, hn.2.2 r (Or.inl (Or.inr hb)) r h rfl,
        hn.1.2.2 r (Or.inr hb) r h rfl]
    rw [if_pos hb, if_pos hb, h2 le_rfl (by norm_num) (by norm_num),
      planarFigure_union (show (0 : ℝ) ≤ 1 / 2 by norm_num)
        (show (1 / 2 : ℝ) ≤ 7 / 12 by norm_num)]
    norm_num [hf, hf']
  rw [if_neg hb, if_neg hb]
  by_cases ha : r ∈ L.above
  · have hf : r ∈ L.face true := by simp [face, ha]
    have hf' : r ∉ L.face false := by
      simp only [face, Bool.false_eq_true, if_false, List.mem_append]
      rintro ((h | h) | h)
      exacts [hn.2.2 r (Or.inl (Or.inl h)) r ha rfl, hb h, hn.2.2 r (Or.inr h) r ha rfl]
    rw [if_pos ha, h2 (by norm_num) (by norm_num) le_rfl,
      planarFigure_union (show (2 / 3 : ℝ) ≤ 3 / 4 by norm_num)
        (show (3 / 4 : ℝ) ≤ 1 by norm_num)]
    norm_num [hf, hf']
  have hf : r ∈ L.face false := L.mem_face_of_notMem.1 ha
  have hf' : r ∈ L.face true := L.mem_face_of_notMem.2 hb
  rw [if_neg ha, h2 le_rfl zero_lt_one le_rfl,
    planarFigure_union (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (1 / 2 : ℝ) ≤ 1 by norm_num),
    planarFigure_union (show (1 / 2 : ℝ) ≤ 3 / 4 by norm_num) (show (3 / 4 : ℝ) ≤ 1 by norm_num)]
  norm_num [hf, hf']

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- **The value of a coupon piece.** -/
theorem planarValue_eq (hθ : TensorCat.IsRibbon θ) (hD : IsUprightDiagram D) (hX : X.IsCentred)
    (hY : Y.IsCentred) (hmono : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (deriv (D.strand r) s).2.2 ≠ 0)
    (g : tensorList ((L.below.map (endOf D)).map signedObj) ⟶
      tensorList ((L.above.map (endOf D)).map signedObj))
    (hg : Arrow.mk g = Arrow.mk (D.colouring.coupon L.coupon)) :
    planarValue hθ D hX hY =
      (castIso signedObj (L.colWord_face_split hD hX hY).1).hom ≫
        listWhiskerLeft signedObj (L.lefts.map (endOf D))
          ((appIso signedObj (L.below.map (endOf D)) (L.rights.map (endOf D))).hom ≫
          ((tensorListIso signedObj _).inv ≫ g ≫ (tensorListIso signedObj _).hom) ▷
            listObj signedObj (L.rights.map (endOf D)) ≫
              (appIso signedObj (L.above.map (endOf D)) (L.rights.map (endOf D))).inv) ≫
          (castIso signedObj (L.colWord_face_split hD hX hY).2).inv := by
  obtain ⟨e, he, X', Y', hX', hY', eX, eY, E, hpX', hpY', hfE, hcE, hvE⟩ := L.exists_target hθ g
  obtain ⟨wX, wY⟩ := L.colWord_face_split hD hX hY
  have hXX : X.colWord = X'.colWord := wX.trans eX.symm
  have hYY : Y'.colWord = Y.colWord := eY.trans wY.symm
  obtain ⟨E₁, hc₁, hf₁, hv₁⟩ := exists_slide hθ hX hX' hXX
  obtain ⟨E₂, hc₂, hf₂, hv₂⟩ := exists_slide hθ hY' hY hYY
  obtain ⟨H₁, hH₁⟩ := E.exists_isStack E₂
  obtain ⟨H, hH⟩ := E₁.exists_isStack H₁
  obtain ⟨D₁, hval, hf, hc⟩ := L.exists_deformed hθ hD hX hY hmono he
  have hwF : X.colWord = (L.face false).map (endOf D) := by
    simpa using L.colWord_face hD hX hY false
  have hwF' : Y'.colWord = (L.face true).map (endOf D) := by
    rw [hYY]
    simpa using L.colWord_face hD hX hY true
  have hpX : places X = (L.face false).map fun r => L.pos r 0 := by
    simpa [level] using L.places_face hD hX hY false
  have hpY : places Y = (L.face true).map fun r => L.pos r 1 := by
    simpa [level] using L.places_face hD hX hY true
  have g₁ : E₁.figure.1 = ⋃ r ∈ L.face false,
      (planarFigure (Icc 0 1) (slidePath (L.pos r 0) (e r 0)) (endOf D r)).1 := by
    ext z
    rw [hf₁, exists_place_iff hpX hpX' hwF hXX
      fun a b c => z ∈ (planarFigure (Icc 0 1) (slidePath a b) c).1]
    simp only [mem_iUnion, exists_prop]
  have g₂ : E₂.figure.1 = ⋃ r ∈ L.face true,
      (planarFigure (Icc 0 1) (slidePath (e r 1) (L.pos r 1)) (endOf D r)).1 := by
    ext z
    rw [hf₂, exists_place_iff hpY' hpY hwF' hYY
      fun a b c => z ∈ (planarFigure (Icc 0 1) (slidePath a b) c).1]
    simp only [mem_iUnion, exists_prop]
  have gE : E.figure.1 = ⋃ r, (planarFigure (L.middleSpan r) (e r) (endOf D r)).1 := by
    ext z
    rw [hfE, mem_iUnion]
  have hfig : D₁.figure = H.figure := by
    refine Prod.ext (Set.ext fun z => ?_) ?_
    · rw [hf, hH.1]
      simp only [Figure.map, hH₁.1, g₁, g₂, gE, image_union, image_iUnion, mem_union, mem_iUnion,
        exists_prop]
      refine (exists_congr fun r => L.planarFigure_lane he r (endOf D r) z).trans ?_
      simp only [exists_or]
      rfl
    · rw [hc, hH.2]
      simp only [Figure.map, hH₁.2, hc₁, hc₂, hcE, image_empty, union_empty, empty_union,
        image_singleton]
      refine congrArg _ (Prod.ext (funext fun q => ?_) hg.symm)
      simp only [Function.comp_apply, domRestrict_apply, squeeze, level, if_true,
        Bool.false_eq_true, if_false]
      refine Prod.ext rfl (Prod.ext rfl ?_)
      ring
  have hstack : planarValue hθ D hX hY =
      planarValue hθ E₁ hX hX' ≫ planarValue hθ E hX' hY' ≫ planarValue hθ E₂ hY' hY := by
    simp only [planarValue, hval, Diagram.presentedVal_eq_of_figure_eq hθ hX hY hfig,
      Diagram.IsStack.presentedVal_eq hθ hX hX' hY hH,
      Diagram.IsStack.presentedVal_eq hθ hX' hY' hY hH₁, Category.assoc, Iso.hom_inv_id_assoc]
  rw [hstack, hv₁, hv₂, hvE]
  simp only [castIso_inv, Category.assoc, castIso_hom_trans, castIso_hom_trans_assoc]

end CouponLanes

end DefectTQFT.FrobeniusNetwork

end
