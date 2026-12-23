import Canon.AlgebraicTopology.TQFT.FiniteGauge.Extended

open CategoryTheory

universe u

noncomputable section

namespace CategoryTheory.Groupoid.Correspondence

variable {Y Z W V : Type u} [Groupoid.{u} Y] [Groupoid.{u} Z] [Groupoid.{u} W] [Groupoid.{u} V]

/-- The graph 2-morphism `X ← X → X'` of a functor of apexes `f : X → X'` that commutes with the
projections to `Y × Z` up to the given natural isomorphism `e`: apex `X`, first leg the identity,
second leg `f`. This is how a map of correspondences over `Y × Z` is read as a correspondence of
correspondences.
See more: Teleman, Five lectures on topological field theory, §3.7, unnumbered, pdf p. 16.

Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
@[simps]
def Hom2.ofFunctor {X X' : Correspondence.{u} Y Z} (f : X.apex ⥤ X'.apex)
    (e : X.toProd ≅ f ⋙ X'.toProd) : X.Hom2 X' where
  apex := X.apex
  fst := 𝟭 _
  snd := f
  iso := Functor.leftUnitor _ ≪≫ e

/-- The comparison functor `Y ×^h_Y X → X` of the left unit law: `(y, x, α : y ⟶ fst x) ↦ x`.
See more: Teleman, Five lectures on topological field theory, §3.7, unnumbered, pdf p. 16.

Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
abbrev leftUnitorFunctor (X : Correspondence.{u} Y Z) :
    ((Correspondence.id Y).comp X).apex ⥤ X.apex :=
  Comma.snd (𝟭 Y) X.fst

/-- The left unitor `id_Y ∘ X ⇒ X` of `Cor_2`: the graph of `leftUnitorFunctor`, compatible over
`Y × Z` by the comma arrow `α : y ≅ fst x` on the `Y`-component and the identity on `Z`.
See more: Teleman, Five lectures on topological field theory, §3.7, unnumbered, pdf p. 16.

Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
def leftUnitor (X : Correspondence.{u} Y Z) : ((Correspondence.id Y).comp X).Hom2 X :=
  Hom2.ofFunctor X.leftUnitorFunctor <| NatIso.ofComponents
    (fun c : ((Correspondence.id Y).comp X).apex =>
      Iso.prod (Groupoid.isoEquivHom _ _ |>.symm c.hom) (Iso.refl _))
    (fun {c c'} f => by
      ext
      · exact f.w
      · exact (Category.comp_id _).trans (Category.id_comp _).symm)

/-- The comparison functor `X ×^h_Z Z → X` of the right unit law: `(x, z, α : snd x ⟶ z) ↦ x`.
See more: Teleman, Five lectures on topological field theory, §3.7, unnumbered, pdf p. 16.

Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
abbrev rightUnitorFunctor (X : Correspondence.{u} Y Z) :
    (X.comp (Correspondence.id Z)).apex ⥤ X.apex :=
  Comma.fst X.snd (𝟭 Z)

/-- The right unitor `X ∘ id_Z ⇒ X` of `Cor_2`: the graph of `rightUnitorFunctor`, compatible
over `Y × Z` by the identity on `Y` and the inverse of the comma arrow `α : snd x ≅ z` on `Z`.
See more: Teleman, Five lectures on topological field theory, §3.7, unnumbered, pdf p. 16.

Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
def rightUnitor (X : Correspondence.{u} Y Z) : (X.comp (Correspondence.id Z)).Hom2 X :=
  Hom2.ofFunctor X.rightUnitorFunctor <| NatIso.ofComponents
    (fun c : (X.comp (Correspondence.id Z)).apex =>
      Iso.prod (Iso.refl _) (Groupoid.isoEquivHom _ _ |>.symm c.hom).symm)
    (fun {c c'} f => by
      ext
      · exact (Category.comp_id _).trans (Category.id_comp _).symm
      · have key : ∀ {a b a' b' : Z} (g : a ⟶ a') (h : a' ⟶ b') (k : a ⟶ b) (l : b ⟶ b'),
            g ≫ h = k ≫ l → l ≫ Groupoid.inv h = Groupoid.inv k ≫ g := by
          intro a b a' b' g h k l e
          simp only [Groupoid.inv_eq_inv]
          rw [IsIso.comp_inv_eq, Category.assoc, e, IsIso.inv_hom_id_assoc]
        exact key (X.snd.map f.left) c'.hom c.hom f.right f.w)

/-- The comparison functor `(X ×^h X') ×^h X'' → X ×^h (X' ×^h X'')` of the associative law:
`((x, x', a), x'', b) ↦ (x, (x', x'', b), a)`.
See more: Teleman, Five lectures on topological field theory, §3.7, unnumbered, pdf p. 16.

Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
@[simps]
def associatorFunctor (X : Correspondence.{u} Y Z) (X' : Correspondence.{u} Z W)
    (X'' : Correspondence.{u} W V) :
    ((X.comp X').comp X'').apex ⥤ (X.comp (X'.comp X'')).apex where
  obj c := ⟨c.left.left, ⟨c.left.right, c.right, c.hom⟩, c.left.hom⟩
  map f := ⟨f.left.left, ⟨f.left.right, f.right, f.w⟩, f.left.w⟩

/-- The inverse comparison functor `X ×^h (X' ×^h X'') → (X ×^h X') ×^h X''`:
`(x, (x', x'', b), a) ↦ ((x, x', a), x'', b)`.
See more: Teleman, Five lectures on topological field theory, §3.7, unnumbered, pdf p. 16.

Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
@[simps]
def associatorInvFunctor (X : Correspondence.{u} Y Z) (X' : Correspondence.{u} Z W)
    (X'' : Correspondence.{u} W V) :
    (X.comp (X'.comp X'')).apex ⥤ ((X.comp X').comp X'').apex where
  obj c := ⟨⟨c.left, c.right.left, c.hom⟩, c.right.right, c.right.hom⟩
  map f := ⟨⟨f.left, f.right.left, f.w⟩, f.right.right, f.right.w⟩

/-- The associator `(X ∘ X') ∘ X'' ⇒ X ∘ (X' ∘ X'')` of `Cor_2`: the graph of
`associatorFunctor`, compatible over `Y × V` by identities (both composites send
`((x, x', a), x'', b)` to `(fst x, snd x'')`).
See more: Teleman, Five lectures on topological field theory, §3.7, unnumbered, pdf p. 16.

Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
def associator (X : Correspondence.{u} Y Z) (X' : Correspondence.{u} Z W)
    (X'' : Correspondence.{u} W V) : ((X.comp X').comp X'').Hom2 (X.comp (X'.comp X'')) :=
  Hom2.ofFunctor (associatorFunctor X X' X'') <| NatIso.ofComponents (fun _ => Iso.refl _)
    (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)

/-- The comparison functor of the left unit law is an equivalence: its inverse sends `x` to
`(fst x, x, 𝟙)`.
See more: Teleman, Five lectures on topological field theory, §3.7, unnumbered, pdf p. 16.

Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
def leftUnitorEquivalence (X : Correspondence.{u} Y Z) :
    ((Correspondence.id Y).comp X).apex ≌ X.apex where
  functor := X.leftUnitorFunctor
  inverse :=
    { obj x := ⟨X.fst.obj x, x, 𝟙 _⟩
      map f := ⟨X.fst.map f, f, (Category.comp_id _).trans (Category.id_comp _).symm⟩ }
  unitIso := NatIso.ofComponents
    (fun c : ((Correspondence.id Y).comp X).apex =>
      Comma.isoMk (Groupoid.isoEquivHom _ _ |>.symm c.hom) (Iso.refl _)
        (by
          change c.hom ≫ 𝟙 _ = c.hom ≫ X.fst.map (𝟙 _)
          rw [Functor.map_id]))
    (fun {c c'} f => by
      have w : f.left ≫ c'.hom = c.hom ≫ X.fst.map f.right := f.w
      exact Comma.hom_ext _ _ w ((Category.comp_id _).trans (Category.id_comp _).symm))
  counitIso := NatIso.ofComponents (fun _ => Iso.refl _)
    (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)

/-- The comparison functor of the right unit law is an equivalence: its inverse sends `x` to
`(x, snd x, 𝟙)`.
See more: Teleman, Five lectures on topological field theory, §3.7, unnumbered, pdf p. 16.

Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
def rightUnitorEquivalence (X : Correspondence.{u} Y Z) :
    (X.comp (Correspondence.id Z)).apex ≌ X.apex where
  functor := X.rightUnitorFunctor
  inverse :=
    { obj x := ⟨x, X.snd.obj x, 𝟙 _⟩
      map f := ⟨f, X.snd.map f, (Category.comp_id _).trans (Category.id_comp _).symm⟩ }
  unitIso := NatIso.ofComponents
    (fun c : (X.comp (Correspondence.id Z)).apex =>
      Comma.isoMk (Iso.refl _) (Groupoid.isoEquivHom _ _ |>.symm c.hom).symm
        (by
          change X.snd.map (𝟙 _) ≫ 𝟙 _ = c.hom ≫ Groupoid.inv c.hom
          rw [Groupoid.comp_inv, Functor.map_id, Category.comp_id]))
    (fun {c c'} f => by
      have w : X.snd.map f.left ≫ c'.hom = c.hom ≫ f.right := f.w
      refine Comma.hom_ext _ _ ((Category.comp_id _).trans (Category.id_comp _).symm) ?_
      have key : ∀ {a b a' b' : Z} (g : a ⟶ a') (h : a' ⟶ b') (k : a ⟶ b) (l : b ⟶ b'),
          g ≫ h = k ≫ l → l ≫ Groupoid.inv h = Groupoid.inv k ≫ g := by
        intro a b a' b' g h k l e
        simp only [Groupoid.inv_eq_inv]
        rw [IsIso.comp_inv_eq, Category.assoc, e, IsIso.inv_hom_id_assoc]
      exact key (X.snd.map f.left) c'.hom c.hom f.right w)
  counitIso := NatIso.ofComponents (fun _ => Iso.refl _)
    (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)

/-- The comparison functor of the associative law is an equivalence (indeed an isomorphism of
categories), with inverse `associatorInvFunctor`.
See more: Teleman, Five lectures on topological field theory, §3.7, unnumbered, pdf p. 16.

Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
def associatorEquivalence (X : Correspondence.{u} Y Z) (X' : Correspondence.{u} Z W)
    (X'' : Correspondence.{u} W V) :
    ((X.comp X').comp X'').apex ≌ (X.comp (X'.comp X'')).apex where
  functor := associatorFunctor X X' X''
  inverse := associatorInvFunctor X X' X''
  unitIso := NatIso.ofComponents (fun _ => Iso.refl _)
    (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)
  counitIso := NatIso.ofComponents (fun _ => Iso.refl _)
    (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)
  functor_unitIso_comp c := (Category.comp_id _).trans ((associatorFunctor X X' X'').map_id c)

end CategoryTheory.Groupoid.Correspondence

namespace CategoryTheory.FinGroupoid.Hom

open Groupoid.Correspondence

/-- Over 1-morphisms of `Cor_2` (correspondences of finite groupoids), the left unitor is a
2-morphism of finite apex.
See more: Teleman, Five lectures on topological field theory, §3.7, unnumbered, pdf pp. 15–16.

Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
theorem isFinite_leftUnitor_apex {Y Z : FinGroupoid.{u}} (X : Y.Hom Z) :
    Groupoid.IsFinite (leftUnitor X.toCorrespondence).apex :=
  ((Hom.id Y).comp X).isFinite

/-- Over 1-morphisms of `Cor_2`, the right unitor is a 2-morphism of finite apex.
See more: Teleman, Five lectures on topological field theory, §3.7, unnumbered, pdf pp. 15–16.

Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
theorem isFinite_rightUnitor_apex {Y Z : FinGroupoid.{u}} (X : Y.Hom Z) :
    Groupoid.IsFinite (rightUnitor X.toCorrespondence).apex :=
  (X.comp (Hom.id Z)).isFinite

/-- Over 1-morphisms of `Cor_2`, the associator is a 2-morphism of finite apex.
See more: Teleman, Five lectures on topological field theory, §3.7, unnumbered, pdf pp. 15–16.

Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
theorem isFinite_associator_apex {Y Z W V : FinGroupoid.{u}} (X : Y.Hom Z) (X' : Z.Hom W)
    (X'' : W.Hom V) :
    Groupoid.IsFinite
      (associator X.toCorrespondence X'.toCorrespondence X''.toCorrespondence).apex :=
  ((X.comp X').comp X'').isFinite

end CategoryTheory.FinGroupoid.Hom
