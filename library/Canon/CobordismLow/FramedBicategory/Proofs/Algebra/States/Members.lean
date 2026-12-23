import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.LiftForms

/-!
# Members of the agreement of forms

Cells of images of members agree, and every extended layer is, up to a member, the image of a
layer or the insertion at the head followed by the image of a path.

## Main results

* `CobordismLow.Inserted.of_image`: images of members are members.
* `CobordismLow.isImageLayer_or_pair`: the two kinds of extended layers.
-/

namespace CobordismLow

open CategoryTheory Bicategory Canon Canon.SymmetricMonoidalBicategoryData
  SymmetricMonoidalBicategory

universe w v u o

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  {O : Type o} {obj : O → M} {a b : O} {G : List O → List O → Type o}
  {hom : ∀ {L L' : List O}, G L L' → (nest obj L ⟶ nest obj L')}
  {d : unit ⟶ tensorObj (obj a) (obj b)}
  {C : ∀ {L L' : List O} {p q : Layers G L L'}, (p.eval obj hom ≅ q.eval obj hom) → Prop}
  {L L' : List O}

/-- A member between paths is a member between their images. -/
theorem Inserted.of_image {p q : Layers (InsertLayer a b G) L L'} {p₀ q₀ : Layers G L L'}
    {ι : p.eval obj (InsertLayer.eval hom d) ≅ p₀.eval obj hom}
    {ι' : q.eval obj (InsertLayer.eval hom d) ≅ q₀.eval obj hom}
    (hp : IsImage hom d p p₀ ι) (hq : IsImage hom d q q₀ ι')
    {m : p₀.eval obj hom ≅ q₀.eval obj hom} (hm : C m) :
    Inserted d C (ι ≪≫ m ≪≫ ι'.symm) := by
  obtain ⟨e, he⟩ := IsImage.extract_eq hom d hp
  obtain ⟨e', he'⟩ := IsImage.extract_eq hom d hq
  have key : ∀ (E E' : Extracted a b G L L') (i : p.eval obj (InsertLayer.eval hom d) ≅
      E.eval hom d) (i' : q.eval obj (InsertLayer.eval hom d) ≅ E'.eval hom d)
      (h : E = .none p₀) (h' : E' = .none q₀),
      i.hom ≫ eqToHom (congrArg (Extracted.eval hom d) h) = ι.hom →
      i'.hom ≫ eqToHom (congrArg (Extracted.eval hom d) h') = ι'.hom →
      Agrees d C E E' (i.symm ≪≫ (ι ≪≫ m ≪≫ ι'.symm) ≪≫ i') := by
    intro E E' i i' h h' hi hi'
    subst h h'
    simp only [eqToHom_refl, Category.comp_id] at hi hi'
    obtain rfl : i = ι := Iso.ext hi
    obtain rfl : i' = ι' := Iso.ext hi'
    exact (Agrees.none hm).of_eq (by simp)
  exact key _ _ _ _ e e' he he'

variable (hC : IsLayerCongruence (obj := obj) (hom := hom) C)

include hC in
/-- An extended layer is the image of a layer, or its cell to an insertion at the head followed by
the image of a path is a member. -/
theorem isImageLayer_or_pair (f : Layer (InsertLayer a b G) L L') :
    (∃ g ι, IsImageLayer hom d f g ι) ∨
      ∃ (q : Layers G (a :: b :: L) L') (p : Layers (InsertLayer a b G) (a :: b :: L) L')
        (ι : p.eval obj (InsertLayer.eval hom d) ≅ q.eval obj hom)
        (κ : (Layers.single f).eval obj (InsertLayer.eval hom d) ≅
          (Layers.cons (.of (.ins L)) p).eval obj (InsertLayer.eval hom d)),
        IsImage hom d p q ι ∧ Inserted d C κ := by
  have key : ∀ {L L' : List O} (f : Layer (InsertLayer a b G) L L'),
      (∃ g ι, IsImageLayer hom d f g ι) ∨ ∃ post, insertSplit f = .ins post := by
    intro L L' f
    induction f with
    | swap x y L => exact .inl ⟨_, _, .swap x y L⟩
    | @of L L' f =>
      cases f with
      | old g => exact .inl ⟨_, _, .old g⟩
      | ins => exact .inr ⟨_, rfl⟩
    | @cons x L L' f ih =>
      rcases ih with ⟨g, ι, h⟩ | ⟨post, h⟩
      · exact .inl ⟨_, _, .cons x h⟩
      · exact .inr ⟨(shiftPath a b G x L).append (post.lift x), congrArg (InsertSplit.cons x) h⟩
  rcases key f with h | ⟨post, hs⟩
  · exact .inl h
  refine .inr ?_
  obtain ⟨p, ι, hp⟩ := exists_isImage (obj := obj) hom d post
  have hf : extract (Layers.single f) = .once post := by
    change Extracted.cons _ (insertSplit f) _ = _
    rw [hs]
    exact congrArg Extracted.once (Layers.append_nil post)
  have hq : extract (Layers.cons (.of (.ins L)) p) = .once post := by
    obtain ⟨e, -⟩ := IsImage.extract_eq hom d hp
    change Extracted.cons _ _ (extract p) = _
    rw [e]
  refine ⟨post, p, ι, extractIso hom d (Layers.single f) ≪≫
    eqToIso (congrArg (Extracted.eval hom d) (hf.trans hq.symm)) ≪≫
      (extractIso hom d (Layers.cons (.of (.ins L)) p)).symm, hp, ?_⟩
  exact (Agrees.eqToIso hC (hf.trans hq.symm)).of_eq (by simp)

end CobordismLow
