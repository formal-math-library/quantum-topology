import Canon.Bridge.Proofs.CGP.GraphLabelling

/-!
# Words and labels along an equivalence

When a ribbon functor is full and faithful and a bijection on objects, every word of slices of
the target is the image of a word of the source, and the label of a coupon determines its ends
and its morphism.

## Main results

* `CGP.Bridge.RibbonTransfer.exists_mapDiagram_eq`
* `CGP.Bridge.RibbonTransfer.arrow_eq_of_labelling_lab_eq`
-/

universe v v' u u'

open CategoryTheory MonoidalCategory

noncomputable section

namespace CGP.Bridge.RibbonTransfer

open Canon Canon.SlicedTangle

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [RibbonCategory C] {C' : Type u'} [Category.{v'} C'] [MonoidalCategory C']
  [RightRigidCategory C'] [BraidedCategory C'] [RibbonCategory C']
  {Φ : C ⥤ C'} [Φ.Braided] (D : RibbonTransfer Φ)

/-- A faithful functor translates different colours of coupons differently. -/
theorem translateCoupon_injective [Φ.Faithful] {s t : List (TangleEnd C)} :
    Function.Injective (D.translateCoupon : CouponColour C s t → _) := fun f f' h => by
  change _ ≫ ((D.endsIso s).inv ≫ Φ.map f ≫ (D.endsIso t).hom) ≫ _ =
    _ ≫ ((D.endsIso s).inv ≫ Φ.map f' ≫ (D.endsIso t).hom) ≫ _ at h
  simp only [cancel_epi, ← Category.assoc, cancel_mono] at h
  exact Φ.map_injective h

/-- A full functor translates onto all colours of coupons. -/
theorem translateCoupon_surjective [Φ.Full] {s t : List (TangleEnd C)} :
    Function.Surjective (D.translateCoupon : CouponColour C s t → _) := fun g => by
  obtain ⟨f, hf⟩ := Φ.map_surjective ((D.endsIso s).hom ≫
    eqToHom (endsObject_map_comp (_root_.id : C' → C') Φ.obj s).symm ≫ g ≫
      eqToHom (endsObject_map_comp (_root_.id : C' → C') Φ.obj t) ≫ (D.endsIso t).inv)
  refine ⟨f, ?_⟩
  show _ ≫ ((D.endsIso s).inv ≫ Φ.map f ≫ (D.endsIso t).hom) ≫ _ = g
  simp [hf]

variable (hobj : Function.Bijective Φ.obj)
include hobj

omit [MonoidalCategory C] [RightRigidCategory C] [BraidedCategory C] [RibbonCategory C]
  [MonoidalCategory C'] [RightRigidCategory C'] [BraidedCategory C'] [RibbonCategory C']
  [Φ.Braided] in
/-- The translation of lines of ends is a bijection. -/
theorem bijective_map_ends :
    Function.Bijective (List.map (Prod.map Φ.obj (_root_.id : Bool → Bool))) :=
  ⟨List.map_injective_iff.2 (hobj.1.prodMap Function.injective_id),
    List.map_surjective_iff.2 (hobj.2.prodMap Function.surjective_id)⟩

/-- Every slice of the target is the image of one of the source. -/
theorem exists_slice_eq [Φ.Full] (y : Slice C' (CouponColour C')) :
    ∃ x : Slice C (CouponColour C), Slice.mapColours Φ.obj D.translateCoupon x = y := by
  have hP : Function.Surjective (Prod.map Φ.obj (_root_.id : Bool → Bool)) :=
    hobj.2.prodMap Function.surjective_id
  obtain ⟨l, g, r⟩ := y
  obtain ⟨l, rfl⟩ := (bijective_map_ends hobj).2 l
  obtain ⟨r, rfl⟩ := (bijective_map_ends hobj).2 r
  suffices ∃ g₀ : Generator C (CouponColour C),
      Generator.mapColours Φ.obj D.translateCoupon g₀ = g by
    obtain ⟨g₀, rfl⟩ := this
    exact ⟨⟨l, g₀, r⟩, rfl⟩
  cases g with
  | crossing a b o =>
    obtain ⟨a, rfl⟩ := hP a
    obtain ⟨b, rfl⟩ := hP b
    exact ⟨.crossing a b o, rfl⟩
  | cup a =>
    obtain ⟨a, rfl⟩ := hP a
    exact ⟨.cup a, rfl⟩
  | cap a =>
    obtain ⟨a, rfl⟩ := hP a
    exact ⟨.cap a, rfl⟩
  | @coupon s t box =>
    obtain ⟨s, rfl⟩ := (bijective_map_ends hobj).2 s
    obtain ⟨t, rfl⟩ := (bijective_map_ends hobj).2 t
    obtain ⟨box, rfl⟩ := D.translateCoupon_surjective box
    exact ⟨.coupon box, rfl⟩

/-- **Every word of the target is the image of a word of the source.** -/
theorem exists_mapDiagram_eq [Φ.Full] {s t : List (TangleEnd C)}
    (d : SlicedTangle C' (CouponColour C') (s.map (Prod.map Φ.obj _root_.id))
      (t.map (Prod.map Φ.obj _root_.id))) :
    ∃ d₀ : SlicedTangle C (CouponColour C) s t, D.mapDiagram d₀ = d := by
  have key : ∀ (w : List (Slice C' (CouponColour C'))) (s : List (TangleEnd C)),
      IsPath (s.map (Prod.map Φ.obj _root_.id)) w (t.map (Prod.map Φ.obj _root_.id)) →
      ∃ w₀ : List (Slice C (CouponColour C)), IsPath s w₀ t ∧
        w₀.map (Slice.mapColours Φ.obj D.translateCoupon) = w := by
    intro w
    induction w with
    | nil => exact fun s h => ⟨[], (bijective_map_ends hobj).1 h, rfl⟩
    | cons y w ih =>
      intro s h
      obtain ⟨hs, hw⟩ := h
      obtain ⟨x, rfl⟩ := D.exists_slice_eq hobj y
      rw [Slice.src_mapColours] at hs
      rw [Slice.tgt_mapColours] at hw
      obtain ⟨w₀, h₀, rfl⟩ := ih _ hw
      exact ⟨x :: w₀, ⟨(bijective_map_ends hobj).1 hs, h₀⟩, rfl⟩
  obtain ⟨w₀, h₀, hw⟩ := key d.slices s d.isPath
  exact ⟨⟨w₀, h₀⟩, SlicedTangle.ext hw⟩

/-- Equal labels of a faithful functor come from equal ends and equal morphisms. -/
theorem arrow_eq_of_boxLabel_eq [Φ.Faithful] {s t s' t' : List (TangleEnd C)} {X Y X' Y' : C}
    {f : X ⟶ Y} {f' : X' ⟶ Y'} {hX : X = RibbonGraphB.tensorList (s.map (endObject id))}
    {hY : Y = RibbonGraphB.tensorList (t.map (endObject id))}
    {hX' : X' = RibbonGraphB.tensorList (s'.map (endObject id))}
    {hY' : Y' = RibbonGraphB.tensorList (t'.map (endObject id))}
    (h : D.boxLabel s t hX hY f = D.boxLabel s' t' hX' hY' f') : Arrow.mk f = Arrow.mk f' := by
  obtain rfl : s = s' := (bijective_map_ends hobj).1 (congrArg Sigma.fst h :)
  obtain rfl : t = t' := (bijective_map_ends hobj).1 (congrArg (fun a => a.2.1) h :)
  subst hX hY hX' hY'
  have h' := D.translateCoupon_injective
    (eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj h).2)).2)
  simp only [eqToHom_refl, Category.id_comp, cancel_epi, cancel_mono] at h'
  rw [h']

/-- **The label of a coupon determines its morphism.** -/
theorem arrow_eq_of_labelling_lab_eq [Φ.Faithful] {Γ Γ' : RibbonGraphB} (K : Γ.Colouring C)
    (K' : Γ'.Colouring C) {c : Fin Γ.coupons} {c' : Fin Γ'.coupons}
    (h : (D.labelling K).lab c = (D.labelling K').lab c') :
    Arrow.mk (K.coupon c) = Arrow.mk (K'.coupon c') :=
  D.arrow_eq_of_boxLabel_eq hobj (hX := Γ.baseColour_eq K.ribbon c false)
    (hX' := Γ'.baseColour_eq K'.ribbon c' false) h

end CGP.Bridge.RibbonTransfer

end
