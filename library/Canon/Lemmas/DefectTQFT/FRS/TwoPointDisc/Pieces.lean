/-
The values of pieces of planar diagrams of any colours with one event.
-/
import Canon.Lemmas.DefectTQFT.FRS.Slicing.Assembly
import Canon.Lemmas.DefectTQFT.FRS.Slicing.CouponValue
import Canon.Lemmas.Tangle.Coloured.ValueCup
import Canon.Lemmas.Tangle.Coloured.ValueSlab

/-!
# Pieces between given words

The value of a diagram between three cuts is the composite of the values of its pieces.  A piece
with one turn has the value of the coloured slab read between its words, and a piece with one
coupon that of the coupon between the passing strands, when the signs tell where it sits.

## Main results

* `DefectTQFT.FrobeniusNetwork.IsPiece.planarValue_comp`: the composite.
* `DefectTQFT.FrobeniusNetwork.exists_slab_of_turn`,
  `DefectTQFT.FrobeniusNetwork.IsPiece.planarValue_eq_turn`: the piece with a turn.
* `DefectTQFT.FrobeniusNetwork.IsPiece.planarValue_eq_uprightCoupon`: the piece with a coupon.

The variants `_of_plane` ask that the pieces between the two heights lie in the plane of the
centres, not the whole diagram.
-/

universe v u

open CategoryTheory MonoidalCategory Set RibbonGraphB Autonomous Autonomous.WordCat
open TangleB TangleB.RibbonCat

noncomputable section

namespace DefectTQFT.FrobeniusNetwork

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  (hθ : TensorCat.IsRibbon θ)

/-- **The value across a cut** is the composite of the values of the two pieces. -/
theorem IsPiece.planarValue_comp {B B' X Y Z : Boundary C} {D : Diagram B B'} {a b c : ℝ}
    (hab : a < b) (hbc : b < c) {T₀ : Diagram X Y} {T₁ : Diagram Y Z} {T : Diagram X Z}
    (h₀ : IsPiece T₀ D a b) (h₁ : IsPiece T₁ D b c) (h : IsPiece T D a c) (hX : X.IsCentred)
    (hY : Y.IsCentred) (hZ : Z.IsCentred) :
    planarValue hθ T hX hZ = planarValue hθ T₀ hX hY ≫ planarValue hθ T₁ hY hZ := by
  obtain ⟨E, hE, hiso⟩ := SurfaceDiagram.exists_isStack_of_slabPart (S := D.toSurface) hab hbc
    (T₀ := T₀.toSurface) (T₁ := T₁.toSurface) (T := T.toSurface)
    (by rw [T₀.figure_toSurface, D.figure_toSurface]; exact h₀)
    (by rw [T₁.figure_toSurface, D.figure_toSurface]; exact h₁)
    (by rw [T.figure_toSurface, D.figure_toSurface]; exact h)
  obtain ⟨E', rfl⟩ := Diagram.surfaceEquiv.surjective E
  rw [planarValue, planarValue, planarValue,
    ((Diagram.isomorphic_of_toSurface hiso.isomorphic).isDeformableTo hX hZ).presentedVal_eq
      hθ hX hZ,
    ((Diagram.isStack_toSurface_iff _ _ _).1 hE).presentedVal_eq hθ hX hY hZ]
  simp

variable {X Y : Boundary C} {D : Diagram X Y}

/-- **A piece with a turn** between words of different lengths is a slab with a cup or a cap: it
has the colourings which that admits and its coloured value. -/
theorem exists_slab_of_turn (hplane : D.InCentrePlane) (hann : ∀ r, D.graph.annular r = false)
    (h0 : D.graph.coupons = 0) (hX : X.IsCentred) (hY : Y.IsCentred) (hone : D.HasAtMostOneTurn)
    (hne : X.colWord.length ≠ Y.colWord.length) :
    ∃ (l : List Bool) (g : Gen RibbonCat.sig) (r : List Bool),
      (∃ s, g = .cup s ∨ g = .cap s) ∧
      X.colWord.map Prod.snd = l ++ (g.dom ++ r) ∧ Y.colWord.map Prod.snd = l ++ (g.cod ++ r) ∧
      (∀ (h : Fin X.colWord.length → Bool) (t : Fin Y.colWord.length → Bool),
        (FramedHom.stacking.slabClass ⟨l, g, r⟩).Admits (List.ofFn h) (List.ofFn t) →
        (colourings (planarTrace D) (Sum.elim (edgePoints X false) (edgePoints Y true))
          (Sum.elim h t)).Nonempty) ∧
      ∀ Lc Mc Mc' Rc : List (C × Bool), Lc.map Prod.snd = l → Rc.map Prod.snd = r →
        Mc.map Prod.snd = g.dom → Mc'.map Prod.snd = g.cod →
        (genClass g).Admits (Mc.map Prod.fst) (Mc'.map Prod.fst) →
        ∀ (hx : X.colWord = Lc ++ (Mc ++ Rc)) (hy : Y.colWord = Lc ++ (Mc' ++ Rc)),
          planarValue hθ D hX hY = (castIso signedObj hx).hom ≫
            listWhiskerLeft signedObj Lc ((appIso signedObj Mc Rc).hom ≫
              (genClass g).cval hθ Mc Mc' ▷ listObj signedObj Rc ≫
                (appIso signedObj Mc' Rc).inv) ≫ (castIso signedObj hy).inv := by
  classical
  have hval : planarValue hθ D hX hY =
      (D.tangleClass h0 hX hY).cval hθ X.colWord Y.colWord := by
    rw [planarValue, Diagram.presentedVal_eq_val hθ hX hY hann,
      Diagram.val_eq_freeVal hθ h0 hX hY, Diagram.freeVal]
    simp
  obtain ⟨W, hW, hshape⟩ := hplane.exists_isMorseWord h0 hX hY hann hone
  obtain ⟨hp, hclass⟩ := hplane.exists_tangleClass_eq_wordClass h0 hX hY hann hW
  obtain ⟨l, g, r, hg, rfl⟩ : ∃ (l : List Bool) (g : Gen RibbonCat.sig) (r : List Bool),
      (∃ s, g = .cup s ∨ g = .cap s) ∧ W = [⟨l, g, r⟩] := by
    rcases hshape with rfl | ⟨l, s, r, rfl | rfl⟩
    · refine absurd ?_ hne
      have := congrArg List.length (show X.signs = Y.signs from hp)
      simpa [hX.signs_eq, hY.signs_eq] using this
    · exact ⟨l, _, r, ⟨s, Or.inl rfl⟩, rfl⟩
    · exact ⟨l, _, r, ⟨s, Or.inr rfl⟩, rfl⟩
  refine ⟨l, g, r, hg, hX.signs_eq.symm.trans hp.1, hY.signs_eq.symm.trans hp.2.symm, ?_⟩
  have key : ∀ (v w : List Bool) (F : FramedHom v w)
      (hp : IsPath v [(⟨l, g, r⟩ : Slab RibbonCat.sig)] w),
      F = FramedHom.stacking.wordClass [⟨l, g, r⟩] hp → F.NoCircles →
      (∀ α β : List Bool, (FramedHom.stacking.slabClass ⟨l, g, r⟩).Admits α β → F.Admits α β) ∧
      ∀ (vb vt Lc Mc Mc' Rc : List (C × Bool)), Lc.map Prod.snd = l → Rc.map Prod.snd = r →
        Mc.map Prod.snd = g.dom → Mc'.map Prod.snd = g.cod →
        (genClass g).Admits (Mc.map Prod.fst) (Mc'.map Prod.fst) →
        ∀ (hx : vb = Lc ++ (Mc ++ Rc)) (hy : vt = Lc ++ (Mc' ++ Rc)),
          F.cval hθ vb vt = (castIso signedObj hx).hom ≫
            listWhiskerLeft signedObj Lc ((appIso signedObj Mc Rc).hom ≫
              (genClass g).cval hθ Mc Mc' ▷ listObj signedObj Rc ≫
                (appIso signedObj Mc' Rc).inv) ≫ (castIso signedObj hy).inv := by
    intro v w F hp hF hnc
    obtain rfl : v = (⟨l, g, r⟩ : Slab RibbonCat.sig).src := hp.1
    obtain rfl : (⟨l, g, r⟩ : Slab RibbonCat.sig).tgt = w := hp.2
    rw [FramedHom.stacking.wordClass_singleton] at hF
    subst hF
    refine ⟨fun _ _ h => h, fun vb vt Lc Mc Mc' Rc hl hr hm hm' hA hx hy => ?_⟩
    subst hx hy
    rw [FramedHom.cval_slabClass hθ ⟨l, g, r⟩ hnc Lc Mc Mc' Rc hl hr hm hm' hA]
    simp
  obtain ⟨k₁, k₂⟩ := key _ _ _ hp hclass (D.noCircles_tangleClass h0 hX hY hann)
  refine ⟨fun h t hadm => ?_, fun Lc Mc Mc' Rc hl hr hm hm' hA hx hy =>
    hval.trans (k₂ _ _ Lc Mc Mc' Rc hl hr hm hm' hA hx hy)⟩
  have hcard := card_colourings_free h0 hX hY hplane hann h t
  rw [if_pos (k₁ _ _ hadm)] at hcard
  exact nonempty_coe_sort.1 (Nat.card_ne_zero.1 (by omega)).1

variable {B B' : Boundary C} {E : Diagram B B'} {a b : ℝ}

/-- **A piece with a coupon** whose bases carry `Mc` and `Mc'` is the coupon between passing
strands, with as many on the left as the lanes of the piece show.  The pieces between the heights
are assumed to lie in the plane of the centres. -/
theorem IsPiece.planarValue_eq_uprightCoupon_of_plane {T : Diagram X Y} (h : IsPiece T E a b)
    (hplane : ∀ T' : Diagram X Y, IsPiece T' E a b → T'.InCentrePlane) (hab : a < b)
    (hmono : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (E.strand r s).2.2 ∈ Icc a b →
      (deriv (E.strand r) s).2.2 ≠ 0)
    {c₀ : Fin E.graph.coupons}
    (hends : ∀ r e top, (r, e) ∈ E.graph.legs c₀ top → e = !top ∧ E.graph.dir r = true)
    (hrect : ∃ l r lo hi : ℝ, l < r ∧ lo < hi ∧
      ∀ q ∈ unitSquare, E.plaque c₀ q = (1 / 2, l + (r - l) * q.1, lo + (hi - lo) * q.2))
    (hne₀ : ∃ top, E.graph.legs c₀ top ≠ []) (hin : ∀ q ∈ unitSquare, (E.plaque c₀ q).2.2 ∈ Ioo a b)
    (honly : ∀ c, ∀ q ∈ unitSquare, (E.plaque c q).2.2 ∈ Icc a b → c = c₀)
    (hX : X.IsCentred) (hY : Y.IsCentred) {Lc Mc Mc' Rc : List (C × Bool)}
    (f : tensorList (Mc.map signedObj) ⟶ tensorList (Mc'.map signedObj))
    (hf : Arrow.mk f = Arrow.mk (E.colouring.coupon c₀))
    (hlegs : ∀ top, (E.graph.legs c₀ top).map (fun p => (E.colouring.ribbon p.1, true)) =
      if top then Mc' else Mc)
    (hlen : ∀ T' : Diagram X Y, T'.figure = T.figure → IsUprightDiagram T' →
      ∀ L : CouponLanes T', L.below.map (endOf T') = Mc → L.lefts.length = Lc.length)
    (hx : X.colWord = Lc ++ (Mc ++ Rc)) (hy : Y.colWord = Lc ++ (Mc' ++ Rc)) :
    planarValue hθ T hX hY = (castIso signedObj hx).hom ≫
      listWhiskerLeft signedObj Lc ((appIso signedObj Mc Rc).hom ≫
        ((tensorListIso signedObj Mc).inv ≫ f ≫ (tensorListIso signedObj Mc').hom) ▷
          listObj signedObj Rc ≫ (appIso signedObj Mc' Rc).inv) ≫
      (castIso signedObj hy).inv := by
  obtain ⟨T', hfig, hdir, hu, h1, hmono', hc⟩ := h.exists_coupon_upright hplane hab hmono hin
    honly hends hrect hne₀
  have hT : planarValue hθ T hX hY = planarValue hθ T' hX hY := by
    rw [planarValue, planarValue, Diagram.presentedVal_eq_of_figure_eq hθ hX hY hfig]
  rw [hT]
  obtain ⟨L⟩ := exists_couponLanes hu h1 hmono'
  obtain ⟨hcoupon, -, hF⟩ := hc L.coupon
  have hmap : ∀ (top : Bool) (ls : List (Fin T'.graph.ribbons)),
      T'.graph.legs L.coupon top = ls.map (fun r => (r, !top)) →
      (∀ r ∈ ls, endOf T' r = (T'.colouring.ribbon r, true)) →
      ls.map (endOf T') = if top then Mc' else Mc := fun top ls hl hend => by
    rw [← hlegs top, List.map_congr_left hend]
    have := hF top
    rw [hl, List.forall₂_map_left_iff] at this
    have hr : List.Forall₂
        (fun x p => (T'.colouring.ribbon x, true) = (E.colouring.ribbon p.1, true)) ls
        (E.graph.legs c₀ top) := this.imp fun x p h => congrArg (·, true) h.2
    rw [← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact hr
  have em : L.below.map (endOf T') = Mc := hmap false _ L.legs_false fun r hr => by
    obtain ⟨e0, e1⟩ := L.below_ends r hr
    rw [endOf, e0, e1, if_pos L.bot_pos, hdir]
  have em' : L.above.map (endOf T') = Mc' := hmap true _ L.legs_true fun r hr => by
    obtain ⟨e0, e1⟩ := L.above_ends r hr
    rw [endOf, e0, e1, if_pos L.top_lt_one, hdir]
  obtain ⟨wX, wY⟩ := L.colWord_face_split hu hX hY
  have hlen' : (L.lefts.map (endOf T')).length = Lc.length :=
    (List.length_map _).trans (hlen T' hfig hu L em)
  obtain ⟨el, erest⟩ := List.append_inj (wX.symm.trans hx) hlen'
  obtain ⟨-, er⟩ := List.append_inj erest (congrArg List.length em)
  have key : ∀ {l m m' r : List (C × Bool)}, l = Lc → m = Mc → m' = Mc' → r = Rc →
      ∀ (hx' : X.colWord = l ++ (m ++ r)) (hy' : Y.colWord = l ++ (m' ++ r)),
      ∃ f' : tensorList (m.map signedObj) ⟶ tensorList (m'.map signedObj),
        Arrow.mk f' = Arrow.mk f ∧
        (castIso signedObj hx').hom ≫ listWhiskerLeft signedObj l ((appIso signedObj m r).hom ≫
          ((tensorListIso signedObj m).inv ≫ f' ≫ (tensorListIso signedObj m').hom) ▷
            listObj signedObj r ≫ (appIso signedObj m' r).inv) ≫ (castIso signedObj hy').inv =
        (castIso signedObj hx).hom ≫ listWhiskerLeft signedObj Lc ((appIso signedObj Mc Rc).hom ≫
          ((tensorListIso signedObj Mc).inv ≫ f ≫ (tensorListIso signedObj Mc').hom) ▷
            listObj signedObj Rc ≫ (appIso signedObj Mc' Rc).inv) ≫
          (castIso signedObj hy).inv := by
    rintro l m m' r rfl rfl rfl rfl hx' hy'
    exact ⟨f, rfl, rfl⟩
  obtain ⟨f', hf', e⟩ := key el em em' er wX wY
  rw [L.planarValue_eq hθ hu hX hY hmono' f' (hf'.trans (hf.trans hcoupon.symm))]
  exact e

/-- **A piece with a coupon** whose bases carry `Mc` and `Mc'` is the coupon between passing
strands, where the signs leave one place for it. -/
theorem IsPiece.planarValue_eq_uprightCoupon {T : Diagram X Y} (h : IsPiece T E a b)
    (hE : IsUprightDiagram E) (hdirE : ∀ r, E.graph.dir r = true) (hab : a < b)
    (hmono : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (E.strand r s).2.2 ∈ Icc a b →
      (deriv (E.strand r) s).2.2 ≠ 0)
    {c₀ : Fin E.graph.coupons} (hin : ∀ q ∈ unitSquare, (E.plaque c₀ q).2.2 ∈ Ioo a b)
    (honly : ∀ c, ∀ q ∈ unitSquare, (E.plaque c q).2.2 ∈ Icc a b → c = c₀)
    (hX : X.IsCentred) (hY : Y.IsCentred) {Lc Mc Mc' Rc : List (C × Bool)}
    (f : tensorList (Mc.map signedObj) ⟶ tensorList (Mc'.map signedObj))
    (hf : Arrow.mk f = Arrow.mk (E.colouring.coupon c₀))
    (hlegs : ∀ top, (E.graph.legs c₀ top).map (fun p => (E.colouring.ribbon p.1, true)) =
      if top then Mc' else Mc)
    (huniq : ∀ l r, X.colWord.map Prod.snd = l ++ (Mc.map Prod.snd ++ r) → l.length = Lc.length)
    (hx : X.colWord = Lc ++ (Mc ++ Rc)) (hy : Y.colWord = Lc ++ (Mc' ++ Rc)) :
    planarValue hθ T hX hY = (castIso signedObj hx).hom ≫
      listWhiskerLeft signedObj Lc ((appIso signedObj Mc Rc).hom ≫
        ((tensorListIso signedObj Mc).inv ≫ f ≫ (tensorListIso signedObj Mc').hom) ▷
          listObj signedObj Rc ≫ (appIso signedObj Mc' Rc).inv) ≫
      (castIso signedObj hy).inv :=
  h.planarValue_eq_uprightCoupon_of_plane hθ (fun _ h' => h'.inCentrePlane hE.inPlane) hab hmono
    (fun r e top hm => ⟨hE.ends r e c₀ top hm, hdirE r⟩) (hE.upright c₀) (hE.legs_ne c₀) hin honly
    hX hY f hf hlegs (fun T' _ hu L em => by
      obtain ⟨wX, -⟩ := L.colWord_face_split hu hX hY
      rw [← huniq ((L.lefts.map (endOf T')).map Prod.snd) ((L.rights.map (endOf T')).map Prod.snd)
        (by rw [wX, em]; simp)]
      simp only [List.length_map]) hx hy

/-- A colouring takes one value at the edge points that a preconnected part of the trace joins. -/
theorem eq_of_mem_colourings {α : Type*} {S : Set (ℝ × ℝ)} {e : α → ℝ × ℝ} {g : α → Bool}
    {f : S → Bool} (hf : f ∈ colourings S e g) {K : Set (ℝ × ℝ)} (hK : _root_.IsPreconnected K)
    (hKS : K ⊆ S) {i j : α} (hi : e i ∈ K) (hj : e j ∈ K) : g i = g j := by
  have hpre : _root_.IsPreconnected (Subtype.val ⁻¹' K : Set S) := by
    refine (Topology.IsInducing.subtypeVal.isPreconnected_image).1 ?_
    rwa [Subtype.image_preimage_coe, inter_eq_right.2 hKS]
  rw [← hf.2 i (hKS hi), ← hf.2 j (hKS hj)]
  exact hf.1.apply_eq_of_isPreconnected hpre hi hj

/-- **A piece with a turn** between given words, where the signs and the colourings leave one slab
for it, has the coloured value of that slab.  The pieces between the heights are assumed to lie in
the plane of the centres. -/
theorem IsPiece.planarValue_eq_turn_of_plane {T : Diagram X Y} (h : IsPiece T E a b)
    (hplane : ∀ T' : Diagram X Y, IsPiece T' E a b → T'.InCentrePlane)
    (hann : ∀ r, E.graph.annular r = false) (hab : a < b)
    (hc : ∀ c, ∀ q ∈ unitSquare, (E.plaque c q).2.2 ∉ Icc a b)
    (hone : HasOneHorizontalBetween E a b) (hX : X.IsCentred) (hY : Y.IsCentred)
    (hne : X.colWord.length ≠ Y.colWord.length) {Lc Mc Mc' Rc : List (C × Bool)}
    (G : Gen RibbonCat.sig) (hm : Mc.map Prod.snd = G.dom) (hm' : Mc'.map Prod.snd = G.cod)
    (hA : (genClass G).Admits (Mc.map Prod.fst) (Mc'.map Prod.fst))
    (huniq : ∀ (l : List Bool) (g : Gen RibbonCat.sig) (r : List Bool),
      (∃ s, g = .cup s ∨ g = .cap s) → X.colWord.map Prod.snd = l ++ (g.dom ++ r) →
      Y.colWord.map Prod.snd = l ++ (g.cod ++ r) →
      (∀ (h : Fin X.colWord.length → Bool) (t : Fin Y.colWord.length → Bool),
        (FramedHom.stacking.slabClass ⟨l, g, r⟩).Admits (List.ofFn h) (List.ofFn t) →
        (colourings (planarTrace T) (Sum.elim (edgePoints X false) (edgePoints Y true))
          (Sum.elim h t)).Nonempty) →
      l = Lc.map Prod.snd ∧ g = G ∧ r = Rc.map Prod.snd)
    (hx : X.colWord = Lc ++ (Mc ++ Rc)) (hy : Y.colWord = Lc ++ (Mc' ++ Rc)) :
    planarValue hθ T hX hY = (castIso signedObj hx).hom ≫
      listWhiskerLeft signedObj Lc ((appIso signedObj Mc Rc).hom ≫
        (genClass G).cval hθ Mc Mc' ▷ listObj signedObj Rc ≫
          (appIso signedObj Mc' Rc).inv) ≫ (castIso signedObj hy).inv := by
  obtain ⟨T', hfig, -, hu, h0, ht⟩ := h.exists_turn_upright hplane hann hab hc hone
  obtain ⟨l, g, r, hg, hl, hr, hcol, hv⟩ :=
    exists_slab_of_turn hθ hu.inPlane hu.annular h0 hX hY ht hne
  rw [← planarTrace_eq_of_figure_eq hfig] at huniq
  obtain ⟨rfl, rfl, rfl⟩ := huniq l g r hg hl hr hcol
  rw [planarValue, ← Diagram.presentedVal_eq_of_figure_eq hθ hX hY hfig]
  exact hv Lc Mc Mc' Rc rfl rfl hm hm' hA hx hy

/-- **A piece with a turn** between given words, where the signs and the colourings leave one slab
for it, has the coloured value of that slab. -/
theorem IsPiece.planarValue_eq_turn {T : Diagram X Y} (h : IsPiece T E a b)
    (hE : IsUprightDiagram E) (hab : a < b)
    (hc : ∀ c, ∀ q ∈ unitSquare, (E.plaque c q).2.2 ∉ Icc a b)
    (hone : HasOneHorizontalBetween E a b) (hX : X.IsCentred) (hY : Y.IsCentred)
    (hne : X.colWord.length ≠ Y.colWord.length) {Lc Mc Mc' Rc : List (C × Bool)}
    (G : Gen RibbonCat.sig) (hm : Mc.map Prod.snd = G.dom) (hm' : Mc'.map Prod.snd = G.cod)
    (hA : (genClass G).Admits (Mc.map Prod.fst) (Mc'.map Prod.fst))
    (huniq : ∀ (l : List Bool) (g : Gen RibbonCat.sig) (r : List Bool),
      (∃ s, g = .cup s ∨ g = .cap s) → X.colWord.map Prod.snd = l ++ (g.dom ++ r) →
      Y.colWord.map Prod.snd = l ++ (g.cod ++ r) →
      (∀ (h : Fin X.colWord.length → Bool) (t : Fin Y.colWord.length → Bool),
        (FramedHom.stacking.slabClass ⟨l, g, r⟩).Admits (List.ofFn h) (List.ofFn t) →
        (colourings (planarTrace T) (Sum.elim (edgePoints X false) (edgePoints Y true))
          (Sum.elim h t)).Nonempty) →
      l = Lc.map Prod.snd ∧ g = G ∧ r = Rc.map Prod.snd)
    (hx : X.colWord = Lc ++ (Mc ++ Rc)) (hy : Y.colWord = Lc ++ (Mc' ++ Rc)) :
    planarValue hθ T hX hY = (castIso signedObj hx).hom ≫
      listWhiskerLeft signedObj Lc ((appIso signedObj Mc Rc).hom ≫
        (genClass G).cval hθ Mc Mc' ▷ listObj signedObj Rc ≫
          (appIso signedObj Mc' Rc).inv) ≫ (castIso signedObj hy).inv :=
  h.planarValue_eq_turn_of_plane hθ (fun _ h' => h'.inCentrePlane hE.inPlane) hE.annular hab hc hone
    hX hY hne G hm hm' hA huniq hx hy

end DefectTQFT.FrobeniusNetwork

end
