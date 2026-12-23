/-
A piece with one coupon of a planar diagram with a line.
-/
import Canon.Lemmas.DefectTQFT.FRS.Slicing.CouponSlab
import Canon.Lemmas.DefectTQFT.FRS.Slicing.ModuleMerge
import Canon.Lemmas.DefectTQFT.FRS.Slicing.ModuleStep

/-!
# Coupon pieces with a line

In a piece with one coupon of a planar diagram with a line the tail passes on the right of the
coupon, or it goes through the coupon with all other ribbons passing on the left.  So the
description of the row below the piece by an absorbed word gives one of the row above.

## Main results

* `DefectTQFT.FrobeniusNetwork.IsModulePlane.isFilledTo_coupon`: the step.
-/

universe v u

open CategoryTheory MonoidalCategory MonObj ComonObj Set RibbonGraphB Autonomous
open TangleB.RibbonCat (signedObj)

noncomputable section

namespace DefectTQFT.FrobeniusNetwork

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

omit [RightRigidCategory C] in
/-- A morphism beside `r ++ t` is the morphism beside `r` beside `t`. -/
theorem appIso_whisker_append {L : Type*} (o : L → C) {a b : List L} (r t : List L)
    (G : listObj o a ⟶ listObj o b) :
    (appIso o (a ++ r) t).hom ≫
        ((appIso o a r).hom ≫ G ▷ listObj o r ≫ (appIso o b r).inv) ▷ listObj o t ≫
          (appIso o (b ++ r) t).inv =
      (castIso o (List.append_assoc a r t)).hom ≫
        ((appIso o a (r ++ t)).hom ≫ G ▷ listObj o (r ++ t) ≫ (appIso o b (r ++ t)).inv) ≫
          (castIso o (List.append_assoc b r t)).inv := by
  rw [appIso_eq o a r t, appIso_eq o b r t]
  simp only [Iso.trans_hom, Iso.trans_inv, whiskerRightIso_hom, whiskerRightIso_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, Iso.symm_hom, Iso.symm_inv, castIso_inv,
    castIso_hom_trans_assoc, castIso_hom_trans, castIso_refl, Iso.refl_hom, Category.id_comp,
    Category.comp_id, Category.assoc, comp_whiskerRight]
  rw [whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id,
    MonoidalCategory.whiskerLeft_id, Category.id_comp, associator_inv_naturality_left_assoc,
    Iso.hom_inv_id_assoc]

/-- A morphism between passive factors, with some of the right ones further out. -/
theorem slab_append {wl wa wb wr wt v v' s s' : List (C × Bool)}
    (G : listObj signedObj wa ⟶ listObj signedObj wb) (hs : s = wl ++ (wa ++ wr))
    (hs' : s' = wl ++ (wb ++ wr)) (hv : v = s ++ wt) (hv' : v' = s' ++ wt)
    (hV : v = wl ++ (wa ++ (wr ++ wt))) (hV' : v' = wl ++ (wb ++ (wr ++ wt))) :
    (castIso signedObj hV).hom ≫ listWhiskerLeft signedObj wl
        ((appIso signedObj wa (wr ++ wt)).hom ≫ G ▷ listObj signedObj (wr ++ wt) ≫
          (appIso signedObj wb (wr ++ wt)).inv) ≫ (castIso signedObj hV').inv =
      (castIso signedObj hv).hom ≫ (appIso signedObj s wt).hom ≫
        ((castIso signedObj hs).hom ≫ listWhiskerLeft signedObj wl
          ((appIso signedObj wa wr).hom ≫ G ▷ listObj signedObj wr ≫
            (appIso signedObj wb wr).inv) ≫ (castIso signedObj hs').inv) ▷
              listObj signedObj wt ≫ (appIso signedObj s' wt).inv ≫
                (castIso signedObj hv').inv := by
  subst hs hs' hv hv'
  simp only [castIso_refl, Iso.refl_hom, Iso.refl_inv, Category.id_comp, Category.comp_id]
  rw [whiskerRight_listWhiskerLeft, appIso_whisker_append, listWhiskerLeft_comp,
    listWhiskerLeft_comp, castIso_inv signedObj (List.append_assoc wb wr wt),
    listWhiskerLeft_castIso, listWhiskerLeft_castIso]
  simp

variable {A : C} [FrobeniusObj A] {u : List (C × Bool)}
  {Absorbs : ∀ τ : List (C × Bool), (A ⊗ listObj signedObj u ⟶ listObj signedObj τ) → Prop}
  {X Y : Boundary C} {D : Diagram X Y} {tail : Fin D.graph.ribbons → Prop}

/-- The colours of ribbons off the tail form a row. -/
theorem IsModulePlane.map_endOf_eq_row (hD : IsModulePlane A D tail Absorbs)
    {ls : List (Fin D.graph.ribbons)} (h : ∀ r ∈ ls, ¬ tail r) :
    ls.map (endOf D) = row A (ls.map fun r => (endOf D r).2) := by
  rw [row, List.map_map]
  exact List.map_congr_left fun r hr => Prod.ext (hD.colour r (h r hr)) rfl

/-- The tail at a face stands on the right. -/
theorem IsModulePlane.pairwise_face (hD : IsModulePlane A D tail Absorbs) (L : CouponLanes D)
    (top : Bool) : (L.face top).Pairwise fun r r' => tail r → tail r' := by
  refine (L.pairwise_face top).imp_of_mem fun {r r'} hr hr' hlt ht => by_contra fun ht' => ?_
  have key : ∀ x ∈ L.face top, ∃ s ∈ Icc (0 : ℝ) 1,
      D.strand x s = (1 / 2, L.pos x (level top), level top) := fun x hx => by
    obtain ⟨e, he⟩ := (L.mem_face_iff top x).1 hx
    have hs : level e ∈ Icc (0 : ℝ) 1 := by cases e <;> simp [level]
    exact ⟨_, hs, by rw [L.strand_eq x _ hs, he]⟩
  obtain ⟨s, hs, e⟩ := key r hr
  obtain ⟨s', hs', e'⟩ := key r' hr'
  have h := hD.side r r' ht ht' s hs s' hs' (by rw [e, e'])
  rw [e, e'] at h
  exact lt_asymm hlt h

/-- An edge point is on the tail exactly when the ribbon there is tail. -/
theorem IsModulePlane.edgePoints_mem_iff (hD : IsModulePlane A D tail Absorbs)
    (L : CouponLanes D) (hX : X.IsCentred) (hY : Y.IsCentred) (top : Bool)
    (i : Fin (if top then Y else X).colWord.length) (hi : i.1 < (L.face top).length) :
    edgePoints (if top then Y else X) top i ∈ tailTrace D tail ↔ tail (L.face top)[i.1] := by
  obtain ⟨e, he⟩ := (L.mem_face_iff top _).1 (List.getElem_mem hi)
  have hs : level e ∈ Icc (0 : ℝ) 1 := by cases e <;> simp [level]
  have h := List.getElem_of_eq (L.ofFn_edgePoints hD.isUpright hX hY top)
    (i := i.1) (by simp [i.2])
  rw [List.getElem_ofFn, List.getElem_map] at h
  rw [show edgePoints (if top then Y else X) top i = (D.strand ((L.face top)[i.1]) (level e)).2 from
    h.trans (by rw [L.strand_eq _ _ hs, he]), hD.mem_tailTrace_iff _ hs]

omit [FrobeniusObj A] in
/-- The ribbons that pass on the left of a coupon on the tail are not tail. -/
theorem StartsLeft.not_tail {L : CouponLanes D} (h : StartsLeft D tail L.coupon)
    (hmono : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (deriv (D.strand r) s).2.2 ≠ 0) {r : Fin D.graph.ribbons}
    (hr : r ∈ L.lefts) : ¬ tail r := fun hrt => by
  have hI : L.bot ∈ uIcc (ribbonHeight D r 0) (ribbonHeight D r 1) := by
    have := L.bot_pos
    have := L.bot_lt_top
    have := L.top_lt_one
    rcases L.through_ends r (List.mem_append_left _ hr) with ⟨e0, e1⟩ | ⟨e0, e1⟩ <;>
      rw [e0, e1] <;> simp only [mem_uIcc] <;> [left; right] <;> constructor <;> linarith
  rw [← image_ribbonHeight hmono r] at hI
  obtain ⟨s, hs, hsb⟩ := hI
  have hq : ((0 : ℝ), (0 : ℝ)) ∈ unitSquare := by constructor <;> simp
  have h := h r hrt s hs 0 (left_mem_Icc.2 zero_le_one)
    (by rw [L.plaque_eq _ hq, L.strand_eq r s hs, hsb]; simp)
  rw [L.plaque_eq _ hq, L.strand_eq r s hs, hsb] at h
  have := L.mid_left r hr L.bot (left_mem_Icc.2 L.bot_lt_top.le)
  simp at h
  linarith

omit [FrobeniusObj A] in
/-- The morphism of a coupon between equal words, beside passive factors. -/
theorem exists_lineHom_eq {a a' b b' : List (C × Bool)} (ha : a = a') (hb : b = b')
    (g : tensorList (a.map signedObj) ⟶ tensorList (b.map signedObj)) :
    ∃ g' : tensorList (a'.map signedObj) ⟶ tensorList (b'.map signedObj),
      Arrow.mk g' = Arrow.mk g ∧
      ∀ (wl wr v v' : List (C × Bool)) (h₁ : v = wl ++ (a ++ wr)) (h₂ : v' = wl ++ (b ++ wr))
        (h₁' : v = wl ++ (a' ++ wr)) (h₂' : v' = wl ++ (b' ++ wr)),
        (castIso signedObj h₁).hom ≫ listWhiskerLeft signedObj wl (lineHom g wr) ≫
            (castIso signedObj h₂).inv =
          (castIso signedObj h₁').hom ≫ listWhiskerLeft signedObj wl (lineHom g' wr) ≫
            (castIso signedObj h₂').inv := by
  subst ha hb
  exact ⟨g, rfl, fun _ _ _ _ _ _ _ _ => rfl⟩

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

open Classical in
/-- A coupon beside the tail. -/
theorem IsModulePlane.isFilledTo_bulk (hθ : TensorCat.IsRibbon θ)
    (hD : IsModulePlane A D tail Absorbs) (L : CouponLanes D) (hX : X.IsCentred)
    (hY : Y.IsCentred) (hmono : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (deriv (D.strand r) s).2.2 ≠ 0)
    (hc : ReadsAsPieces A (D.graph.legs L.coupon false).length
      (D.graph.legs L.coupon true).length (Arrow.mk (D.colouring.coupon L.coupon)))
    (hno : ∀ r e top, (r, e) ∈ D.graph.legs L.coupon top → ¬ tail r)
    {f : listObj signedObj u ⟶ listObj signedObj X.colWord}
    {K : (Fin X.colWord.length → Bool) → ℕ}
    (h : IsFilledTo A Absorbs f (fun i => edgePoints X false i ∈ tailTrace D tail) K) :
    IsFilledTo A Absorbs (f ≫ planarValue hθ D hX hY)
      (fun i => edgePoints Y true i ∈ tailTrace D tail)
      fun t => ∑ s, K s * Nat.card (colourings (planarTrace D)
        (Sum.elim (edgePoints X false) (edgePoints Y true)) (Sum.elim s t)) := by
  obtain ⟨τ, φ, m, w, habs, hτ, hf, htag, hK⟩ := h
  have hlegs : ∀ r ∈ L.below ++ L.above, ¬ tail r := fun r hr => by
    rcases List.mem_append.1 hr with hr | hr
    · exact hno r true false (L.legs_false ▸ List.mem_map_of_mem hr)
    · exact hno r false true (L.legs_true ▸ List.mem_map_of_mem hr)
  have hlefts : ∀ r ∈ L.lefts, ¬ tail r := fun r hr ht => by
    obtain ⟨top, hne⟩ := hD.isUpright.legs_ne L.coupon
    obtain ⟨r', hr'⟩ : ∃ r', r' ∈ if top then L.above else L.below := by
      refine List.exists_mem_of_ne_nil _ fun h0 => hne ?_
      cases top
      · rw [L.legs_false, show L.below = [] from h0]; rfl
      · rw [L.legs_true, show L.above = [] from h0]; rfl
    have hp := List.pairwise_append.1 (List.pairwise_append.1 (hD.pairwise_face L top)).1
    refine hlegs r' ?_ (hp.2.2 r hr r' hr' ht)
    cases top
    exacts [List.mem_append_left _ hr', List.mem_append_right _ hr']
  obtain ⟨r₀, rt, hrs, hr₀, hrt⟩ := exists_split_pairwise (P := tail)
    (List.pairwise_append.1 (hD.pairwise_face L false)).2.1
  obtain ⟨wX, wY⟩ := L.colWord_face_split hD.isUpright hX hY
  have hno₀ : ∀ x ∈ L.lefts ++ (L.below ++ r₀), ¬ tail x := fun x hx => by
    simp only [List.mem_append] at hx
    rcases hx with hx | hx | hx
    exacts [hlefts x hx, hlegs x (List.mem_append_left _ hx), hr₀ x hx]
  have hno₁ : ∀ x ∈ L.lefts ++ (L.above ++ r₀), ¬ tail x := fun x hx => by
    simp only [List.mem_append] at hx
    rcases hx with hx | hx | hx
    exacts [hlefts x hx, hlegs x (List.mem_append_right _ hx), hr₀ x hx]
  set sign : List (Fin D.graph.ribbons) → List Bool := fun ls => ls.map fun r => (endOf D r).2
  have hlenX : X.colWord.length = (L.face false).length := by
    simpa using congrArg List.length (L.colWord_face hD.isUpright hX hY false)
  have hlenY : Y.colWord.length = (L.face true).length := by
    simpa using congrArg List.length (L.colWord_face hD.isUpright hX hY true)
  have hface : L.face false = (L.lefts ++ (L.below ++ r₀)) ++ rt := by
    simp [CouponLanes.face, hrs]
  have hface' : L.face true = (L.lefts ++ (L.above ++ r₀)) ++ rt := by
    simp [CouponLanes.face, hrs]
  have hm : (L.lefts ++ (L.below ++ r₀)).length = m :=
    length_eq_of_split hface hno₀ hrt (fun i => (hD.edgePoints_mem_iff L hX hY false
      ⟨i.1, lt_of_lt_of_eq i.2 hlenX.symm⟩ i.2).symm.trans
        (htag ⟨i.1, lt_of_lt_of_eq i.2 hlenX.symm⟩))
      (by have := hf.length_eq; omega)
  obtain ⟨l, hv, hl, -⟩ := id hf
  have hXv : X.colWord = row A (sign (L.lefts ++ (L.below ++ r₀))) ++ rt.map (endOf D) := by
    rw [← hD.map_endOf_eq_row hno₀, wX, hrs]; simp
  obtain ⟨e₁, rfl⟩ := List.append_inj (hv.symm.trans hXv) (by simp [sign, row, hl, ← hm])
  have hYv : Y.colWord = row A (sign (L.lefts ++ (L.above ++ r₀))) ++ rt.map (endOf D) := by
    rw [← hD.map_endOf_eq_row hno₁, wY, hrs]; simp
  obtain ⟨g, hg⟩ := L.exists_legHom hD.dir
  have hrep : ∀ ls : List (Fin D.graph.ribbons), (∀ r ∈ ls, r ∈ L.below ++ L.above) →
      ls.map (endOf D) = row A (List.replicate ls.length true) := fun ls h => by
    rw [hD.map_endOf_eq_row fun r hr => hlegs r (h r hr)]
    exact congrArg (row A) (List.eq_replicate_iff.2 ⟨List.length_map _, fun x hx => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
      rw [L.endOf_leg hD.dir (h r hr)]⟩)
  have el := hD.map_endOf_eq_row (ls := L.lefts) hlefts
  have ea := hrep L.below fun r hr => List.mem_append_left _ hr
  have eb := hrep L.above fun r hr => List.mem_append_right _ hr
  have er := hD.map_endOf_eq_row (ls := r₀) hr₀
  have sX : row A (sign (L.lefts ++ (L.below ++ r₀))) =
      L.lefts.map (endOf D) ++ (L.below.map (endOf D) ++ r₀.map (endOf D)) := by
    rw [← hD.map_endOf_eq_row hno₀]; simp
  have sY : row A (sign (L.lefts ++ (L.above ++ r₀))) =
      L.lefts.map (endOf D) ++ (L.above.map (endOf D) ++ r₀.map (endOf D)) := by
    rw [← hD.map_endOf_eq_row hno₁]; simp
  rw [L.legs_false, L.legs_true, List.length_map, List.length_map] at hc
  obtain ⟨π, hπ, hk⟩ := exists_path_cast A (p' := m)
    (q' := (sign (L.lefts ++ (L.above ++ r₀))).length) (by simp [sign, ← hm]) (by simp)
    (CouponAdmits (sign L.lefts).length L.below.length L.above.length)
    (hc.exists_path_of_eq A el ea eb er sX sY g hg)
  have hsum : L.lefts.length + L.below.length + r₀.length = m := by
    rw [← hm]; simp only [List.length_append]; omega
  refine exists_filled_beside A Absorbs habs hτ hf hK (by simp [sign, ← hm]) hXv hYv hπ
    (a := L.lefts.length) (r := r₀.length) (p := L.below.length) (q := L.above.length)
    (M := fun μ₀ μ₁ => ∃ x, μ₀ = List.replicate L.below.length x ∧
      μ₁ = List.replicate L.above.length x)
    (fun _ _ ⟨_, h₁, h₂⟩ => by simp [h₁, h₂]) hsum (fun H T => ?_) ?_ (fun i => ?_) fun s t => ?_
  · rw [hk]
    simp only [sign, List.length_map]
    exact if_congr (couponAdmits_iff_passive (by simp; omega)) rfl rfl
  · rw [L.planarValue_eq hθ hD.isUpright hX hY hmono g hg]
    have key : ∀ (wr : List (C × Bool)) (hwr : wr = r₀.map (endOf D) ++ rt.map (endOf D))
        (h₁ : X.colWord = L.lefts.map (endOf D) ++ (L.below.map (endOf D) ++ wr))
        (h₂ : Y.colWord = L.lefts.map (endOf D) ++ (L.above.map (endOf D) ++ wr)),
        (castIso signedObj h₁).hom ≫ listWhiskerLeft signedObj (L.lefts.map (endOf D))
          ((appIso signedObj (L.below.map (endOf D)) wr).hom ≫
            ((tensorListIso signedObj _).inv ≫ g ≫ (tensorListIso signedObj _).hom) ▷
              listObj signedObj wr ≫ (appIso signedObj (L.above.map (endOf D)) wr).inv) ≫
            (castIso signedObj h₂).inv =
          (castIso signedObj hXv).hom ≫ (appIso signedObj _ (rt.map (endOf D))).hom ≫
            ((castIso signedObj sX).hom ≫ listWhiskerLeft signedObj (L.lefts.map (endOf D))
              ((appIso signedObj (L.below.map (endOf D)) (r₀.map (endOf D))).hom ≫
                ((tensorListIso signedObj _).inv ≫ g ≫ (tensorListIso signedObj _).hom) ▷
                  listObj signedObj (r₀.map (endOf D)) ≫
                  (appIso signedObj (L.above.map (endOf D)) (r₀.map (endOf D))).inv) ≫
                (castIso signedObj sY).inv) ▷ listObj signedObj (rt.map (endOf D)) ≫
              (appIso signedObj _ (rt.map (endOf D))).inv ≫ (castIso signedObj hYv).inv := by
      rintro _ rfl h₁ h₂
      exact slab_append _ sX sY hXv hYv h₁ h₂
    exact key _ (by rw [hrs, List.map_append]) wX wY
  · simp only [sign, List.length_map]
    exact (hD.edgePoints_mem_iff L hX hY true i (i.2.trans_eq hlenY)).trans
      (getElem_split_iff hface' hno₁ hrt ⟨i.1, i.2.trans_eq hlenY⟩)
  · rw [L.card_colourings hD.isUpright hX hY]
    refine if_congr (couponAdmits_iff_passive ?_) rfl rfl
    have := congrArg List.length wX
    simp only [List.length_append, List.length_map, hrs] at this
    simp [List.length_ofFn]
    omega

open Classical in
/-- A coupon on the tail. -/
theorem IsModulePlane.isFilledTo_line (hθ : TensorCat.IsRibbon θ)
    (hD : IsModulePlane A D tail Absorbs) (L : CouponLanes D) (hX : X.IsCentred)
    (hY : Y.IsCentred) (hmono : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (deriv (D.strand r) s).2.2 ≠ 0)
    (hline : IsLineCoupon A D tail Absorbs L.coupon)
    {f : listObj signedObj u ⟶ listObj signedObj X.colWord}
    {K : (Fin X.colWord.length → Bool) → ℕ}
    (h : IsFilledTo A Absorbs f (fun i => edgePoints X false i ∈ tailTrace D tail) K) :
    IsFilledTo A Absorbs (f ≫ planarValue hθ D hX hY)
      (fun i => edgePoints Y true i ∈ tailTrace D tail)
      fun t => ∑ s, K s * Nat.card (colourings (planarTrace D)
        (Sum.elim (edgePoints X false) (edgePoints Y true)) (Sum.elim s t)) := by
  obtain ⟨τ, φ, m, w, habs, hτ, hf, htag, hK⟩ := h
  obtain ⟨hleft, bs, as, x₁, hbs, hb, ht, hbt, hat, hxt, halg⟩ := hline
  have hinj : ∀ b : Bool, Function.Injective fun r : Fin D.graph.ribbons => (r, b) :=
    fun b r r' h => congrArg Prod.fst h
  obtain rfl : L.below = bs := (hinj true).list_map (L.legs_false.symm.trans hb)
  have habove : L.above = as ++ [x₁] := (hinj false).list_map (L.legs_true.symm.trans ht)
  have hlefts : ∀ r ∈ L.lefts, ¬ tail r := fun r hr => hleft.not_tail hmono hr
  have hrights : ∀ r ∈ L.rights, tail r := fun r hr => by
    obtain ⟨r', hr'⟩ := List.exists_mem_of_ne_nil _ hbs
    exact (List.pairwise_append.1 (hD.pairwise_face L false)).2.2 r'
      (List.mem_append_right _ hr') r hr (hbt r' hr')
  have htailEnd : ∀ r, tail r → endOf D r = (D.colouring.ribbon r, true) := fun r hr => by
    obtain ⟨hd, hpos⟩ := hD.rises r hr
    refine Prod.ext rfl ?_
    have h01 : ribbonHeight D r 0 < ribbonHeight D r 1 :=
      lt_of_le_of_ne (not_lt.1 fun h => lt_asymm (hpos 0 (left_mem_Icc.2 zero_le_one))
        ((deriv_ribbonHeight_sign hmono r (left_mem_Icc.2 zero_le_one)).2 h))
        fun e => zero_ne_one (injOn_ribbonHeight hmono r (left_mem_Icc.2 zero_le_one)
          (right_mem_Icc.2 zero_le_one) e)
    simp only [endOf, if_pos h01, hd]
  set n := as.length
  set τ' : List (C × Bool) := (D.colouring.ribbon x₁, true) :: L.rights.map (endOf D) with hτ'
  have hnas : as.map (endOf D) = row A (List.replicate n true) := by
    rw [hD.map_endOf_eq_row hat]
    congr 1
    refine List.eq_replicate_iff.2 ⟨List.length_map _, fun x hx => ?_⟩
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
    rw [L.endOf_leg hD.dir (List.mem_append_right _
      (habove ▸ List.mem_append_left _ hr))]
  have hbot : L.below.map (endOf D) = L.below.map fun r => (D.colouring.ribbon r, true) :=
    List.map_congr_left fun r hr => htailEnd r (hbt r hr)
  have htop : L.above.map (endOf D) =
      row A (List.replicate n true) ++ [(D.colouring.ribbon x₁, true)] := by
    rw [habove, List.map_append, hnas, List.map_singleton, htailEnd x₁ hxt]
  obtain ⟨wX, wY⟩ := L.colWord_face_split hD.isUpright hX hY
  have hlenX : X.colWord.length = (L.face false).length := by
    simpa using congrArg List.length (L.colWord_face hD.isUpright hX hY false)
  have hlenY : Y.colWord.length = (L.face true).length := by
    simpa using congrArg List.length (L.colWord_face hD.isUpright hX hY true)
  have hface : L.face false = L.lefts ++ (L.below ++ L.rights) := by simp [CouponLanes.face]
  have hface' : L.face true = (L.lefts ++ as) ++ (x₁ :: L.rights) := by
    simp [CouponLanes.face, habove]
  have hbr : ∀ x ∈ L.below ++ L.rights, tail x := fun x hx => by
    rcases List.mem_append.1 hx with hx | hx
    exacts [hbt x hx, hrights x hx]
  have hm : L.lefts.length = m :=
    length_eq_of_split hface hlefts hbr (fun i => (hD.edgePoints_mem_iff L hX hY false
      ⟨i.1, lt_of_lt_of_eq i.2 hlenX.symm⟩ i.2).symm.trans
        (htag ⟨i.1, lt_of_lt_of_eq i.2 hlenX.symm⟩))
      (by have := hf.length_eq; omega)
  obtain ⟨l, hv, hl, -⟩ := id hf
  have hXv : X.colWord = row A (L.lefts.map fun r => (endOf D r).2) ++
      ((L.below.map fun r => (D.colouring.ribbon r, true)) ++ L.rights.map (endOf D)) := by
    rw [← hD.map_endOf_eq_row hlefts, ← hbot, wX]
  obtain ⟨e₁, rfl⟩ := List.append_inj (hv.symm.trans hXv) (by simp [hl, hm])
  obtain ⟨g, hg⟩ := L.exists_legHom hD.dir
  obtain ⟨g', hg', hgval⟩ := exists_lineHom_eq hbot htop g
  have hpass : L.below.length + (L.rights.map (endOf D)).length =
      (linePassing D tail L.coupon).ncard := by
    have hset : linePassing D tail L.coupon = ↑(L.below ++ L.rights).toFinset := by
      ext r
      have hq : ((0 : ℝ), (0 : ℝ)) ∈ unitSquare :=
        ⟨left_mem_Icc.2 zero_le_one, left_mem_Icc.2 zero_le_one⟩
      simp only [linePassing, L.plaque_eq _ hq, mul_zero, add_zero, mem_setOf_eq,
        List.coe_toFinset]
      have hcross : r ∈ L.below ++ L.rights →
          L.bot ∈ uIcc (ribbonHeight D r 0) (ribbonHeight D r 1) := fun hr => by
        have := L.bot_pos
        have := L.bot_lt_top
        have := L.top_lt_one
        rcases List.mem_append.1 hr with hr | hr
        · rw [(L.below_ends r hr).1, (L.below_ends r hr).2]
          exact right_mem_uIcc
        · rcases L.through_ends r (List.mem_append_right _ hr) with ⟨e0, e1⟩ | ⟨e0, e1⟩ <;>
            rw [e0, e1] <;> simp only [mem_uIcc] <;> [left; right] <;> constructor <;> linarith
      refine ⟨fun ⟨hrt, s, hs, e⟩ => ?_, fun hr => ⟨hbr r hr, ?_⟩⟩
      · have hall := L.mem_all r
        simp only [List.mem_append] at hall ⊢
        rcases hall with ((hl | hb) | hr) | ha
        · exact absurd hrt (hlefts r hl)
        · exact Or.inl hb
        · exact Or.inr hr
        · exfalso
          obtain ⟨e0, e1⟩ := L.above_ends r ha
          have hI : ribbonHeight D r s ∈ uIcc (ribbonHeight D r 0) (ribbonHeight D r 1) :=
            image_ribbonHeight hmono r ▸ mem_image_of_mem _ hs
          rw [e0, e1, uIcc_of_le L.top_lt_one.le] at hI
          exact absurd (e ▸ hI.1 : L.top ≤ L.bot) (not_le.2 L.bot_lt_top)
      · have hI := hcross hr
        rw [← image_ribbonHeight hmono r] at hI
        exact hI
    rw [hset, ncard_coe_finset, List.toFinset_card_of_nodup, List.length_append, List.length_map]
    exact L.nodup.sublist
      (((List.sublist_append_right L.lefts L.below).append (List.Sublist.refl L.rights)).trans
        (List.sublist_append_left _ L.above))
  obtain ⟨φ', habs', heq⟩ :=
    halg (L.rights.map (endOf D)) g' (hg'.trans hg) hpass φ habs
  have hYv : Y.colWord = row A (L.lefts.map fun r => (endOf D r).2) ++
      (row A (List.replicate n true) ++ τ') := by
    rw [← hD.map_endOf_eq_row hlefts, wY, htop, hτ', List.append_assoc]
    rfl
  have hfill := hf.comp hXv (lineHom g' (L.rights.map (endOf D)) ≫
    (castIso signedObj (List.append_assoc _ _ _)).hom) hYv
  rw [heq] at hfill
  obtain ⟨w', hw', hcount⟩ := Fills.exists_line n hfill
  have hval : f ≫ planarValue hθ D hX hY = f ≫ (castIso signedObj hXv).hom ≫
      listWhiskerLeft signedObj (row A (L.lefts.map fun r => (endOf D r).2))
        (lineHom g' (L.rights.map (endOf D)) ≫
          (castIso signedObj (List.append_assoc _ _ _)).hom) ≫ (castIso signedObj hYv).inv := by
    rw [L.planarValue_eq hθ hD.isUpright hX hY hmono g hg]
    have hstep : ∀ (wl : List (C × Bool)) (_ : wl = L.lefts.map (endOf D))
        (h₁ : X.colWord = wl ++ ((L.below.map fun r => (D.colouring.ribbon r, true)) ++
          L.rights.map (endOf D)))
        (h₂ : Y.colWord = wl ++ (row A (List.replicate n true) ++ τ')),
        (castIso signedObj wX).hom ≫ listWhiskerLeft signedObj (L.lefts.map (endOf D))
            (lineHom g (L.rights.map (endOf D))) ≫ (castIso signedObj wY).inv =
          (castIso signedObj h₁).hom ≫ listWhiskerLeft signedObj wl
            (lineHom g' (L.rights.map (endOf D)) ≫
              (castIso signedObj (List.append_assoc _ _ _)).hom) ≫
                (castIso signedObj h₂).inv := by
      rintro _ rfl h₁ h₂
      rw [hgval _ _ _ _ wX wY h₁ (h₂.trans (by rw [hτ', List.append_assoc]; rfl)),
        listWhiskerLeft_comp, listWhiskerLeft_castIso]
      simp
    exact congrArg (f ≫ ·) (hstep _ (hD.map_endOf_eq_row hlefts).symm hXv hYv)
  rw [hval]
  have hno₁ : ∀ x ∈ L.lefts ++ as, ¬ tail x := fun x hx => by
    rcases List.mem_append.1 hx with hx | hx
    exacts [hlefts x hx, hat x hx]
  have hyes₁ : ∀ x ∈ x₁ :: L.rights, tail x := List.forall_mem_cons.2 ⟨hxt, hrights⟩
  refine ⟨τ', φ', m + n, w', habs', List.cons_ne_nil _ _, hw',
    fun i => (hD.edgePoints_mem_iff L hX hY true i (i.2.trans_eq hlenY)).trans
      ((getElem_split_iff hface' hno₁ hyes₁ ⟨i.1, i.2.trans_eq hlenY⟩).trans
        (by simp [hm, n])), fun t S hS => ?_⟩
  obtain ⟨α, xs, b, σ, hαx, hα, hxs⟩ : ∃ α xs b σ, List.ofFn t = α ++ xs ++ b :: σ ∧
      α.length = m ∧ xs.length = n := by
    have hlen : (List.ofFn t).length = m + n + 1 + L.rights.length := by
      rw [List.length_ofFn, hlenY, hface']
      simp [hm, n]
      omega
    refine ⟨((List.ofFn t).take (m + n)).take m, ((List.ofFn t).take (m + n)).drop m,
      (List.ofFn t)[m + n]'(by omega), (List.ofFn t).drop (m + n + 1), ?_, ?_, ?_⟩
    · rw [List.take_append_drop, ← List.drop_eq_getElem_cons, List.take_append_drop]
    · simp only [List.length_take]; omega
    · simp only [List.length_drop, List.length_take]; omega
  have hσ : σ.length = L.rights.length := by
    have := congrArg List.length hαx
    rw [List.length_ofFn, hlenY, hface'] at this
    simp [hm, hα, hxs, n] at this
    omega
  rw [hαx, List.take_append, List.take_of_length_le (by simp [hα, hxs]),
    show m + n + 1 - (α ++ xs).length = 1 by simp [hα, hxs]] at hS
  simp only [List.take_succ_cons, List.take_zero] at hS
  obtain ⟨S₀, hS₀⟩ := exists_col_list (n := m + 1) (α ++ [b]) (by simp [hα])
  rw [hcount α xs b S S₀ hα hxs hS hS₀]
  simp only [L.card_colourings hD.isUpright hX hY, hαx]
  have hadm : ∀ s : Fin X.colWord.length → Bool,
      CouponAdmits L.lefts.length L.below.length L.above.length (List.ofFn s) (α ++ xs ++ b :: σ) ↔
        (∀ x ∈ xs, x = b) ∧ List.ofFn s = α ++ (List.replicate L.below.length b ++ σ) := by
    intro s
    have hab : L.above.length = n + 1 := by rw [habove]; simp [n]
    constructor
    · rintro ⟨L₀, R, x, hL₀, h₁, h₂⟩
      rw [List.append_assoc] at h₂
      obtain ⟨rfl, h₃⟩ := List.append_inj h₂ (by rw [hα, hL₀, hm])
      rw [hab, List.replicate_succ', List.append_assoc] at h₃
      obtain ⟨rfl, h₄⟩ := List.append_inj h₃ (by simp [hxs])
      simp only [List.singleton_append, List.cons.injEq] at h₄
      obtain ⟨rfl, rfl⟩ := h₄
      exact ⟨fun y hy => List.eq_of_mem_replicate hy, h₁⟩
    · rintro ⟨hx, h₁⟩
      refine ⟨α, σ, b, hα.trans hm.symm, h₁, ?_⟩
      rw [hab, List.replicate_succ', List.eq_replicate_iff.2 ⟨hxs, hx⟩]
      simp
  simp only [hadm]
  split
  · next hx =>
    obtain ⟨T₀, hT₀⟩ := exists_col_list (n := X.colWord.length)
      (α ++ (List.replicate L.below.length b ++ σ)) (by
        rw [hlenX, hface]; simp [hα, hm, hσ])
    rw [Finset.sum_eq_single (ofCol T₀)]
    · rw [if_pos ⟨hx, hT₀⟩, _root_.mul_one]
      refine hK (ofCol T₀) S₀ ?_
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero
        (fun h0 => hbs (List.length_eq_zero_iff.1 h0) : L.below.length ≠ 0)
      rw [hS₀, hT₀, hk, List.take_append, List.take_of_length_le (by omega), hα]
      simp [List.replicate_succ]
    · intro s _ hs
      rw [if_neg fun h => hs (List.ofFn_injective (h.2.trans hT₀.symm)), Nat.mul_zero]
    · simp
  · next hx =>
    exact Finset.sum_eq_zero fun s _ => by rw [if_neg fun h => hx h.1, Nat.mul_zero]

open Classical in
/-- An action on the tail. -/
theorem IsModulePlane.isFilledTo_action (hθ : TensorCat.IsRibbon θ)
    (hD : IsModulePlane A D tail Absorbs) (L : CouponLanes D) (hX : X.IsCentred)
    (hY : Y.IsCentred) (hmono : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (deriv (D.strand r) s).2.2 ≠ 0)
    (hact : IsLineAction A D tail Absorbs L.coupon)
    {f : listObj signedObj u ⟶ listObj signedObj X.colWord}
    {K : (Fin X.colWord.length → Bool) → ℕ}
    (h : IsFilledTo A Absorbs f (fun i => edgePoints X false i ∈ tailTrace D tail) K) :
    IsFilledTo A Absorbs (f ≫ planarValue hθ D hX hY)
      (fun i => edgePoints Y true i ∈ tailTrace D tail)
      fun t => ∑ s, K s * Nat.card (colourings (planarTrace D)
        (Sum.elim (edgePoints X false) (edgePoints Y true)) (Sum.elim s t)) := by
  obtain ⟨τ, φ, m, w, habs, hτ, hf, htag, hK⟩ := h
  obtain ⟨hleft, a, r₁, x₁, hb, ht, ha, hr₁, hx₁, halg⟩ := hact
  have hinj : ∀ b : Bool, Function.Injective fun r : Fin D.graph.ribbons => (r, b) :=
    fun b r r' h => congrArg Prod.fst h
  have hbelow : L.below = [a, r₁] := (hinj true).list_map (L.legs_false.symm.trans hb)
  have habove : L.above = [x₁] := (hinj false).list_map (L.legs_true.symm.trans ht)
  have hlefts : ∀ r ∈ L.lefts, ¬ tail r := fun r hr => hleft.not_tail hmono hr
  have hrights : ∀ r ∈ L.rights, tail r := fun r hr =>
    (List.pairwise_append.1 (hD.pairwise_face L false)).2.2 r₁
      (List.mem_append_right _ (by simp [hbelow])) r hr hr₁
  obtain ⟨wX, wY⟩ := L.colWord_face_split hD.isUpright hX hY
  have hlenX : X.colWord.length = (L.face false).length := by
    simpa using congrArg List.length (L.colWord_face hD.isUpright hX hY false)
  have hlenY : Y.colWord.length = (L.face true).length := by
    simpa using congrArg List.length (L.colWord_face hD.isUpright hX hY true)
  have hface : L.face false = (L.lefts ++ [a]) ++ (r₁ :: L.rights) := by
    simp [CouponLanes.face, hbelow]
  have hface' : L.face true = L.lefts ++ (x₁ :: L.rights) := by
    simp [CouponLanes.face, habove]
  have hno : ∀ x ∈ L.lefts ++ [a], ¬ tail x := fun x hx => by
    rcases List.mem_append.1 hx with hx | hx
    exacts [hlefts x hx, List.mem_singleton.1 hx ▸ ha]
  have hm : (L.lefts ++ [a]).length = m :=
    length_eq_of_split hface hno (List.forall_mem_cons.2 ⟨hr₁, hrights⟩) (fun i =>
      (hD.edgePoints_mem_iff L hX hY false ⟨i.1, lt_of_lt_of_eq i.2 hlenX.symm⟩ i.2).symm.trans
        (htag ⟨i.1, lt_of_lt_of_eq i.2 hlenX.symm⟩))
      (by have := hf.length_eq; omega)
  obtain rfl : L.lefts.length + 1 = m := by simpa using hm
  have hleg : ∀ r ∈ L.below ++ L.above, endOf D r = (D.colouring.ribbon r, true) := fun r hr =>
    L.endOf_leg hD.dir hr
  have hbot : L.below.map (endOf D) = [(A, true), (D.colouring.ribbon r₁, true)] := by
    rw [hbelow, List.map_cons, List.map_singleton, hleg a (by simp [hbelow]),
      hleg r₁ (by simp [hbelow]), hD.colour a ha]
  have htop : L.above.map (endOf D) = [(D.colouring.ribbon x₁, true)] := by
    rw [habove, List.map_singleton, hleg x₁ (by simp [habove])]
  have hXv : X.colWord = row A (L.lefts.map fun r => (endOf D r).2) ++
      (A, true) :: ((D.colouring.ribbon r₁, true) :: L.rights.map (endOf D)) := by
    rw [← hD.map_endOf_eq_row hlefts, wX, hbot]
    rfl
  have hYv : Y.colWord = row A (L.lefts.map fun r => (endOf D r).2) ++
      (D.colouring.ribbon x₁, true) :: L.rights.map (endOf D) := by
    rw [← hD.map_endOf_eq_row hlefts, wY, htop]
    rfl
  obtain ⟨l, hv, hl, -⟩ := id hf
  obtain ⟨-, rfl⟩ := List.append_inj (hv.symm.trans (hXv.trans
    (List.append_cons _ _ _))) (by simp [row, hl])
  obtain ⟨g, hg⟩ := L.exists_legHom hD.dir
  obtain ⟨g', hg', hgval⟩ := exists_lineHom_eq hbot htop g
  obtain ⟨φ', habs', heq⟩ := halg (L.rights.map (endOf D)) g' (hg'.trans hg) φ habs
  have hval : planarValue hθ D hX hY = (castIso signedObj hXv).hom ≫
      listWhiskerLeft signedObj (row A (L.lefts.map fun r => (endOf D r).2))
        (lineHom g' (L.rights.map (endOf D))) ≫ (castIso signedObj hYv).inv := by
    rw [L.planarValue_eq hθ hD.isUpright hX hY hmono g hg]
    have hstep : ∀ (wl : List (C × Bool)) (_ : wl = L.lefts.map (endOf D))
        (h₁ : X.colWord = wl ++ ([(A, true), (D.colouring.ribbon r₁, true)] ++
          L.rights.map (endOf D)))
        (h₂ : Y.colWord = wl ++ ([(D.colouring.ribbon x₁, true)] ++ L.rights.map (endOf D))),
        (castIso signedObj wX).hom ≫ listWhiskerLeft signedObj (L.lefts.map (endOf D))
            (lineHom g (L.rights.map (endOf D))) ≫ (castIso signedObj wY).inv =
          (castIso signedObj h₁).hom ≫ listWhiskerLeft signedObj wl
            (lineHom g' (L.rights.map (endOf D))) ≫ (castIso signedObj h₂).inv := by
      rintro _ rfl h₁ h₂
      exact hgval _ _ _ _ wX wY h₁ h₂
    exact hstep _ (hD.map_endOf_eq_row hlefts).symm hXv hYv
  rw [hval]
  refine ⟨_, φ', L.lefts.length, _, habs', List.cons_ne_nil _ _,
    hf.merge hXv (lineHom g' (L.rights.map (endOf D))) heq hYv,
    fun i => (hD.edgePoints_mem_iff L hX hY true i (i.2.trans_eq hlenY)).trans
      (getElem_split_iff hface' hlefts (List.forall_mem_cons.2 ⟨hx₁, hrights⟩)
        ⟨i.1, i.2.trans_eq hlenY⟩), fun t S hS => ?_⟩
  obtain ⟨α, b, σ, hαb, hα⟩ : ∃ α b σ, List.ofFn t = α ++ b :: σ ∧ α.length = L.lefts.length := by
    have hlen : L.lefts.length < (List.ofFn t).length := by
      rw [List.length_ofFn, hlenY, hface']
      simp
    exact ⟨_, _, _, by rw [← List.drop_eq_getElem_cons hlen, List.take_append_drop],
      (List.length_take ..).trans (min_eq_left hlen.le)⟩
  have hσ : σ.length = L.rights.length := by
    have := congrArg List.length hαb
    rw [List.length_ofFn, hlenY, hface'] at this
    simp only [List.length_append, List.length_cons, hα] at this
    omega
  rw [hαb, List.take_append, List.take_of_length_le (by omega), hα, Nat.add_sub_cancel_left] at hS
  simp only [List.take_succ_cons, List.take_zero] at hS
  obtain ⟨T₀, hT₀⟩ := exists_col_list (n := X.colWord.length) (α ++ [b] ++ [b] ++ σ) (by
    rw [hlenX, hface]; simp [hα, hσ])
  obtain ⟨S₀, hS₀⟩ := exists_col_list (n := L.lefts.length + 1 + 1) (α ++ [b] ++ [b]) (by simp [hα])
  have hadm : ∀ s : Fin X.colWord.length → Bool,
      CouponAdmits L.lefts.length L.below.length L.above.length (List.ofFn s) (List.ofFn t) ↔
        List.ofFn s = α ++ [b] ++ [b] ++ σ := fun s => by
    rw [hbelow, habove, hαb]
    constructor
    · rintro ⟨L₀, R, x, hL₀, h₁, h₂⟩
      obtain ⟨rfl, h₃⟩ := List.append_inj h₂ (hα.trans hL₀.symm)
      obtain ⟨rfl, rfl⟩ : b = x ∧ σ = R := by simpa using h₃
      simpa using h₁
    · exact fun h₁ => ⟨α, σ, b, hα, by simpa using h₁, rfl⟩
  simp only [L.card_colourings hD.isUpright hX hY, hadm]
  rw [count_lastMerge_list w α b S hS S₀ hS₀, Finset.sum_eq_single (ofCol T₀)]
  · rw [if_pos hT₀, _root_.mul_one]
    exact hK _ _ (by rw [hS₀, hT₀, List.take_left' (by simp [hα])])
  · exact fun s _ hs => by
      rw [if_neg fun h => hs (List.ofFn_injective (h.trans hT₀.symm)), Nat.mul_zero]
  · simp

/-- **A piece with one coupon of a planar diagram with a line.** -/
theorem IsModulePlane.isFilledTo_coupon (hθ : TensorCat.IsRibbon θ)
    (hD : IsModulePlane A D tail Absorbs) (h1 : D.graph.coupons = 1) (hX : X.IsCentred)
    (hY : Y.IsCentred) (hmono : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (deriv (D.strand r) s).2.2 ≠ 0)
    {f : listObj signedObj u ⟶ listObj signedObj X.colWord}
    {K : (Fin X.colWord.length → Bool) → ℕ}
    (h : IsFilledTo A Absorbs f (fun i => edgePoints X false i ∈ tailTrace D tail) K) :
    IsFilledTo A Absorbs (f ≫ planarValue hθ D hX hY)
      (fun i => edgePoints Y true i ∈ tailTrace D tail)
      fun t => ∑ s, K s * Nat.card (colourings (planarTrace D)
        (Sum.elim (edgePoints X false) (edgePoints Y true)) (Sum.elim s t)) := by
  obtain ⟨L⟩ := exists_couponLanes hD.isUpright h1 hmono
  rcases hD.coupon L.coupon with ⟨hc, hno⟩ | hline | hact
  · exact hD.isFilledTo_bulk hθ L hX hY hmono hc hno h
  · exact hD.isFilledTo_line hθ L hX hY hmono hline h
  · exact hD.isFilledTo_action hθ L hX hY hmono hact h

end DefectTQFT.FrobeniusNetwork

end
