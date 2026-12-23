import Canon.Other.Proofs.Knot.Tangle.MapColours
import Canon.Other.Proofs.Lemmas.QuantumInvariant.EvaluationColourIso
import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.Value.Transport

/-!
# Evaluation of recoloured diagrams

A map of colours with isomorphisms of the objects, and a map of coupons that they carry to each
other, sends the morphism of a sliced diagram to that of the recoloured diagram.

## Main definitions

* `Canon.endsTransportIso`: the isomorphism of a line of ends and the recoloured line.

## Main results

* `Canon.SlicedTangle.eval_mapColours`
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon

universe v u w w'

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {κ : Type w} {κ' : Type w'} {F : κ → C} {F' : κ' → C} {f : κ → κ'}

/-- The isomorphism of a line of ends and the line with new colours. -/
def endsTransportIso (e : ∀ c, F c ≅ F' (f c)) (s : List (TangleEnd κ)) :
    endsObject F s ≅ endsObject F' (s.map (Prod.map f id)) :=
  tensorListTransportIso (Prod.map f id)
    (fun a ↦ (endObjectMapIso (F' := F' ∘ f) e a : endObject F a ≅ endObject F' (Prod.map f id a)))
    s

variable (e : ∀ c, F c ≅ F' (f c))

private lemma transport_append (l m : List (TangleEnd κ)) {M : List (TangleEnd κ')}
    (h : (l ++ m).map (Prod.map f id) = l.map (Prod.map f id) ++ M)
    (h' : m.map (Prod.map f id) = M) :
    ((endsTransportIso e (l ++ m)).hom ≫ eqToHom (congrArg (endsObject F') h)) ≫
        (tensorListAppendIso (endObject F') (l.map (Prod.map f id)) M).hom =
      (tensorListAppendIso (endObject F) l m).hom ≫
        ((endsTransportIso e l).hom ⊗ₘ
          ((endsTransportIso e m).hom ≫ eqToHom (congrArg (endsObject F') h'))) := by
  subst h'
  rw [eqToHom_refl, Category.comp_id, Category.assoc]
  exact tensorListTransportIso_append _ _ l m

private lemma transport_pad (l r : List (TangleEnd κ)) {s t : List (TangleEnd κ)}
    {s' t' : List (TangleEnd κ')} (hs : s.map (Prod.map f id) = s')
    (ht : t.map (Prod.map f id) = t') {g : endsObject F s ⟶ endsObject F t}
    {g' : endsObject F' s' ⟶ endsObject F' t'}
    (h : g ≫ (endsTransportIso e t).hom ≫ eqToHom (congrArg (endsObject F') ht) =
      ((endsTransportIso e s).hom ≫ eqToHom (congrArg (endsObject F') hs)) ≫ g') :
    padEnds F l r g ≫ (endsTransportIso e (l ++ (t ++ r))).hom ≫
        eqToHom (congrArg (endsObject F') (by rw [List.map_append, List.map_append, ht] :
          (l ++ (t ++ r)).map (Prod.map f id) =
            l.map (Prod.map f id) ++ (t' ++ r.map (Prod.map f id)))) =
      ((endsTransportIso e (l ++ (s ++ r))).hom ≫
        eqToHom (congrArg (endsObject F') (by rw [List.map_append, List.map_append, hs] :
          (l ++ (s ++ r)).map (Prod.map f id) =
            l.map (Prod.map f id) ++ (s' ++ r.map (Prod.map f id))))) ≫
        padEnds F' (l.map (Prod.map f id)) (r.map (Prod.map f id)) g' := by
  subst hs ht
  simp only [eqToHom_refl, Category.comp_id] at h
  refine conjugate_whiskerLeft
    (transport_append e l (s ++ r) (by rw [List.map_append, List.map_append]) List.map_append)
    (transport_append e l (t ++ r) (by rw [List.map_append, List.map_append]) List.map_append)
    (conjugate_whiskerRight (u := (endsTransportIso e r).hom) ?_ ?_ h)
  · rw [Category.assoc]; exact tensorListTransportIso_append _ _ s r
  · rw [Category.assoc]; exact tensorListTransportIso_append _ _ t r

namespace SlicedTangle

variable [BraidedCategory C] [RibbonCategory C]
  {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type*}
  {Coupon' : List (TangleEnd κ') → List (TangleEnd κ') → Type*}
  {G : ∀ ⦃s t : List (TangleEnd κ)⦄, Coupon s t → (endsObject F s ⟶ endsObject F t)}
  {G' : ∀ ⦃s t : List (TangleEnd κ')⦄, Coupon' s t → (endsObject F' s ⟶ endsObject F' t)}
  {g : ∀ {s t : List (TangleEnd κ)}, Coupon s t →
    Coupon' (s.map (Prod.map f _root_.id)) (t.map (Prod.map f _root_.id))}
  (hG : ∀ ⦃s t : List (TangleEnd κ)⦄ (box : Coupon s t),
    G box ≫ (endsTransportIso e t).hom = (endsTransportIso e s).hom ≫ G' (g box))

include hG

private lemma transport_generator : ∀ (x : Generator κ Coupon)
    (hs : x.src.map (Prod.map f _root_.id) = (x.mapColours f g).src)
    (ht : x.tgt.map (Prod.map f _root_.id) = (x.mapColours f g).tgt),
    x.eval F G ≫ (endsTransportIso e x.tgt).hom ≫ eqToHom (congrArg (endsObject F') ht) =
      ((endsTransportIso e x.src).hom ≫ eqToHom (congrArg (endsObject F') hs)) ≫
        (x.mapColours f g).eval F' G' := by
  intro x
  cases x with
  | crossing a b o =>
    intro hs ht
    refine ((congrArg (_ ≫ ·) (Category.comp_id _)).trans ?_).trans
      (congrArg (· ≫ _) (Category.comp_id _).symm)
    exact rightUnitor_square (crossingMap_natural (F' := F' ∘ f) e a b o)
  | cup a =>
    intro hs ht
    refine ((congrArg (_ ≫ ·) (Category.comp_id _)).trans ?_).trans
      (congrArg (· ≫ _) (Category.comp_id _).symm)
    rcases a with ⟨c, _ | _⟩
    · exact cup_square (cupMap_natural (F' := F' ∘ f) e (c, false))
    · exact cup_square (cupMap_natural (F' := F' ∘ f) e (c, true))
  | cap a =>
    intro hs ht
    refine ((congrArg (_ ≫ ·) (Category.comp_id _)).trans ?_).trans
      (congrArg (· ≫ _) (Category.comp_id _).symm)
    rcases a with ⟨c, _ | _⟩
    · exact cap_square (capMap_natural (F' := F' ∘ f) e (c, false))
    · exact cap_square (capMap_natural (F' := F' ∘ f) e (c, true))
  | coupon box =>
    intro hs ht
    refine ((congrArg (_ ≫ ·) (Category.comp_id _)).trans ?_).trans
      (congrArg (· ≫ _) (Category.comp_id _).symm)
    exact hG box

private lemma transport_path : ∀ {s t : List (TangleEnd κ)} (w : List (Slice κ Coupon))
    (h : IsPath s w t),
    evalPath F G w h ≫ (endsTransportIso e t).hom =
      (endsTransportIso e s).hom ≫ evalPath F' G' (w.map (Slice.mapColours f g))
        (h.mapColours f g)
  | s, t, [], h => by
    obtain rfl : s = t := h
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  | s, t, x :: w, h => by
    obtain ⟨rfl, h₂⟩ := h
    have key : ∀ {A : List (TangleEnd κ')} (e₁ : x.tgt.map (Prod.map f _root_.id) = A)
        (h₁ : IsPath A (w.map (Slice.mapColours f g)) (t.map (Prod.map f _root_.id))),
        evalPath F G w h₂ ≫ (endsTransportIso e t).hom =
          (endsTransportIso e x.tgt).hom ≫ eqToHom (congrArg (endsObject F') e₁) ≫
            evalPath F' G' (w.map (Slice.mapColours f g)) h₁ := by
      rintro A rfl h₁
      rw [eqToHom_refl, Category.id_comp]
      exact transport_path w h₂
    have hgs : x.gen.src.map (Prod.map f _root_.id) = (x.gen.mapColours f g).src := by
      cases x.gen <;> rfl
    have hgt : x.gen.tgt.map (Prod.map f _root_.id) = (x.gen.mapColours f g).tgt := by
      cases x.gen <;> rfl
    have hx := transport_pad e x.left x.right hgs hgt (transport_generator e hG x.gen hgs hgt)
    show (eqToHom _ ≫ x.eval F G ≫ evalPath F G w h₂) ≫ _ =
      _ ≫ eqToHom _ ≫ (x.mapColours f g).eval F' G' ≫ evalPath F' G' (w.map _) _
    rw [eqToHom_refl, Category.id_comp, Category.assoc,
      key (x.tgt_mapColours f g).symm (h₂.mapColours f g |> fun h ↦ by rwa [x.tgt_mapColours])]
    simp only [← Category.assoc]
    congr 1
    refine (Category.assoc _ _ _).trans ?_
    exact hx

/-- The morphism of a recoloured diagram is that of the diagram, read through the isomorphisms of
the lines of ends. -/
theorem eval_mapColours {s t : List (TangleEnd κ)} (d : SlicedTangle κ Coupon s t) :
    d.eval F G ≫ (endsTransportIso e t).hom =
      (endsTransportIso e s).hom ≫ (d.mapColours f g).eval F' G' :=
  transport_path e hG d.slices d.isPath

end SlicedTangle

end Canon

end
