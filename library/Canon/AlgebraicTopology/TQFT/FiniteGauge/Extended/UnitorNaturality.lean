import Canon.AlgebraicTopology.TQFT.FiniteGauge.Extended.FiniteHomCategory

open CategoryTheory

universe u

noncomputable section

namespace CategoryTheory

namespace Groupoid.Correspondence

variable {Y Z : Type u} [Groupoid.{u} Y] [Groupoid.{u} Z]

/-- A 2-morphism `C : X ⇒ X'` followed by a functor of apexes `f : X' → X''` compatible over
`Y × Z` by `e`: apex `C`, first leg `C.fst`, second leg `C.snd ⋙ f`, compatibility `C.iso`
followed by `e` along `C.snd`. It stands for the composite of `C` with the graph of `f`.
See more: Teleman, Five lectures on topological field theory, §3.7, unnumbered, pdf p. 16.

Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
def Hom2.postcomp {X X' X'' : Correspondence.{u} Y Z} (C : X.Hom2 X') (f : X'.apex ⥤ X''.apex)
    (e : X'.toProd ≅ f ⋙ X''.toProd) : X.Hom2 X'' where
  apex := C.apex
  fst := C.fst
  snd := C.snd ⋙ f
  iso := C.iso ≪≫ Functor.isoWhiskerLeft C.snd e ≪≫ (Functor.associator _ _ _).symm

/-- The vertical composite `C ∘ graph(f)` of a 2-morphism with a graph is equivalent over both
legs to `Hom2.postcomp C f e`: the apex `C ×^h_{X'} X'` (objects `(c, x', m : C.snd c ⟶ x')`) is
equivalent to `C` by `(c, x', m) ↦ c`.
See more: Teleman, Five lectures on topological field theory, §3.7, unnumbered, pdf p. 16.

Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
theorem Hom2.vcomp_ofFunctor_equivOver {X X' X'' : Correspondence.{u} Y Z} (C : X.Hom2 X')
    (f : X'.apex ⥤ X''.apex) (e : X'.toProd ≅ f ⋙ X''.toProd) :
    (C.vcomp (Hom2.ofFunctor f e)).EquivOver (C.postcomp f e) := by
  refine ⟨rightUnitorEquivalence ⟨C.apex, C.fst, C.snd⟩,
    NatIso.ofComponents (fun _ => Iso.refl _)
      (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm),
    NatIso.ofComponents (fun (t : Comma C.snd (𝟭 X'.apex)) =>
      f.mapIso (Groupoid.isoEquivHom _ _ |>.symm t.hom))
      (fun {t t'} φ => (f.map_comp _ _).symm.trans ((congrArg f.map φ.w).trans (f.map_comp _ _))),
    fun (t : Comma C.snd (𝟭 X'.apex)) => ?_⟩
  have hn := e.hom.naturality t.hom
  change (C.iso.hom.app t.left ≫ e.hom.app (C.snd.obj t.left) ≫ 𝟙 _) ≫
      X''.toProd.map (f.map t.hom) =
    X.toProd.map (𝟙 _) ≫ (C.iso.hom.app t.left ≫ X'.toProd.map t.hom ≫
      (𝟙 _ ≫ e.hom.app t.right))
  simp only [Category.id_comp, Category.comp_id, Category.assoc, Functor.map_id]
  exact congrArg (C.iso.hom.app t.left ≫ ·) hn.symm

/-- The equivalence of apexes `Y ×^h C ≌ (Y ×^h X) ×^h C` behind the naturality of the left
unitor: `(y, c, a) ↦ ((y, C.fst c, a), c, 𝟙)`, inverse `((y, x, a), c, m) ↦ (y, c, a ≫ X.fst m)`.
It is not an isomorphism: `m` need not be an identity.
See more: Teleman, Five lectures on topological field theory, §3.7, unnumbered, pdf p. 16.

Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
def leftUnitorCompEquivalence {X X' : Correspondence.{u} Y Z} (C : X.Hom2 X') :
    Comma (𝟭 Y) (C.fst ⋙ X.fst) ≌ Comma X.leftUnitorFunctor C.fst :=
  Equivalence.mk
    { obj p := ⟨⟨p.left, C.fst.obj p.right, p.hom⟩, p.right, 𝟙 _⟩
      map {p q} φ := ⟨⟨φ.left, C.fst.map φ.right, φ.w⟩, φ.right,
        (Category.comp_id _).trans (Category.id_comp _).symm⟩ }
    { obj r := ⟨r.left.left, r.right, r.left.hom ≫ X.fst.map r.hom⟩
      map {r s} φ := ⟨φ.left.left, φ.right, by
        have h1 : φ.left.left ≫ s.left.hom = r.left.hom ≫ X.fst.map φ.left.right := φ.left.w
        have h2 : φ.left.right ≫ s.hom = r.hom ≫ C.fst.map φ.right := φ.w
        have h3 : X.fst.map φ.left.right ≫ X.fst.map s.hom =
            X.fst.map r.hom ≫ X.fst.map (C.fst.map φ.right) :=
          (X.fst.map_comp _ _).symm.trans ((congrArg X.fst.map h2).trans (X.fst.map_comp _ _))
        change φ.left.left ≫ (s.left.hom ≫ X.fst.map s.hom) =
          (r.left.hom ≫ X.fst.map r.hom) ≫ X.fst.map (C.fst.map φ.right)
        exact (Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ X.fst.map s.hom) h1).trans ((Category.assoc _ _ _).trans
            ((congrArg (r.left.hom ≫ ·) h3).trans (Category.assoc _ _ _).symm)))⟩ }
    (NatIso.ofComponents (fun p => Comma.isoMk (Iso.refl _) (Iso.refl _) (by
        change 𝟙 _ ≫ (p.hom ≫ X.fst.map (𝟙 _)) = p.hom ≫ X.fst.map (C.fst.map (𝟙 _))
        simp only [Functor.map_id, Category.id_comp]))
      (fun {p q} φ => by
        refine Comma.hom_ext _ _ ?_ ?_
        · exact (Category.comp_id _).trans (Category.id_comp _).symm
        · exact (Category.comp_id _).trans (Category.id_comp _).symm))
    (NatIso.ofComponents (fun r =>
      Comma.isoMk
        (Comma.isoMk (Iso.refl _) (Groupoid.isoEquivHom _ _ |>.symm (Groupoid.inv r.hom)) (by
          change 𝟙 _ ≫ r.left.hom = (r.left.hom ≫ X.fst.map r.hom) ≫ X.fst.map (Groupoid.inv r.hom)
          have e1 : X.fst.map r.hom ≫ X.fst.map (Groupoid.inv r.hom) = 𝟙 _ :=
            (X.fst.map_comp _ _).symm.trans
              ((congrArg X.fst.map (Groupoid.comp_inv _)).trans (X.fst.map_id _))
          exact (Category.id_comp _).trans (((Category.assoc _ _ _).trans
            ((congrArg (r.left.hom ≫ ·) e1).trans (Category.comp_id _))).symm)))
        (Iso.refl _)
        ((Groupoid.inv_comp _).trans
          (((congrArg (𝟙 _ ≫ ·) (C.fst.map_id _)).trans (Category.comp_id _)).symm)))
      (fun {r s} φ => by
        have key : ∀ {A : Type u} [Groupoid.{u} A] {a b c d : A} (p : a ⟶ b) (q : b ⟶ d)
            (m : a ⟶ c) (n : c ⟶ d), p ≫ q = m ≫ n → n ≫ Groupoid.inv q = Groupoid.inv m ≫ p := by
          intro A _ a b c d p q m n h
          rw [Groupoid.inv_eq_inv, Groupoid.inv_eq_inv, IsIso.comp_inv_eq, Category.assoc, h,
            IsIso.inv_hom_id_assoc]
        have h2 : φ.left.right ≫ s.hom = r.hom ≫ C.fst.map φ.right := φ.w
        refine Comma.hom_ext _ _ ?_ ?_
        · refine Comma.hom_ext _ _ ?_ ?_
          · exact (Category.comp_id _).trans (Category.id_comp _).symm
          · exact key _ _ _ _ h2
        · exact (Category.comp_id _).trans (Category.id_comp _).symm))

/-- Naturality of the left unitor against a 2-morphism `C : X ⇒ X'`, up to the relation:
`(id_Y ◁ C) ∘ λ_{X'} ~ λ_X ∘ C`, both sides equivalent to `Y ×^h C` with legs `(y, C.fst c, a)`
and `C.snd c`.
See more: Teleman, Five lectures on topological field theory, §3.4 and §3.7, pdf pp. 14, 16.

Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
theorem Hom2.whiskerLeft_id_vcomp_leftUnitor_equivOver {X X' : Correspondence.{u} Y Z}
    (C : X.Hom2 X') :
    ((Hom2.whiskerLeft (Correspondence.id Y) C).vcomp (leftUnitor X')).EquivOver
      ((leftUnitor X).vcomp C) := by
  refine (Hom2.vcomp_ofFunctor_equivOver _ _ _).trans ⟨leftUnitorCompEquivalence C,
    NatIso.ofComponents (fun (p : Comma (𝟭 Y) (C.fst ⋙ X.fst)) =>
      Comma.isoMk (Iso.refl _) (Iso.refl _) ?_) ?_,
    NatIso.ofComponents (fun _ => Iso.refl _)
      (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm),
    fun (p : Comma (𝟭 Y) (C.fst ⋙ X.fst)) => ?_⟩
  · change 𝟙 _ ≫ ((𝟙 _ ≫ 𝟙 _) ≫ p.hom ≫ 𝟙 _) = p.hom ≫ X.fst.map (𝟙 _)
    simp only [Functor.map_id, Category.id_comp, Category.comp_id]
    exact (Category.comp_id _).symm
  · intro p q f
    refine Comma.hom_ext _ _ ?_ ?_
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · refine _root_.Prod.ext ?_ ?_
    · change ((𝟙 _ ≫ p.hom) ≫ X.fst.map (𝟙 _) ≫ (C.iso.hom.app p.right).1) ≫ X'.fst.map (𝟙 _) =
        𝟙 _ ≫ (𝟙 _ ≫ ((𝟙 _ ≫ 𝟙 _) ≫ p.hom ≫ (𝟙 _ ≫ (C.iso.hom.app p.right).1)) ≫ 𝟙 _)
      simp only [Functor.map_id, Category.id_comp, Category.comp_id]
      exact (Category.comp_id _).trans (congrArg (p.hom ≫ ·) (Category.id_comp _))
    · change ((𝟙 _ ≫ 𝟙 _) ≫ X.snd.map (𝟙 _) ≫ (C.iso.hom.app p.right).2) ≫ X'.snd.map (𝟙 _) =
        X.snd.map (𝟙 _) ≫ ((C.iso.hom.app p.right).2 ≫ 𝟙 _ ≫ 𝟙 _)
      simp only [Functor.map_id, Category.id_comp, Category.comp_id]
      exact Category.comp_id _

end Groupoid.Correspondence

namespace FinGroupoid

/-- Naturality of the left unitor in the hom-categories of `Cor_2` (the field `id_whiskerLeft`
of a bicategory, as a naturality square): for a class `f : X ⟶ X'` in `Cor_2(Y, Z)`,
`(id_Y ◁ f) ≫ λ_{X'} = λ_X ≫ f` in `Cor_2(Y, Z)`.
See more: Teleman, Five lectures on topological field theory, §3.4 and §3.7, pdf pp. 14, 16.

Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
theorem Hom2Class.id_whiskerLeft {Y Z : FinGroupoid.{u}} {X X' : Y.Hom Z} (f : Hom2Class X X') :
    @CategoryStruct.comp _ (homCategory Y Z).toCategoryStruct _ _ _
        (Hom2Class.whiskerLeft (Hom.id Y) f)
        (Quot.mk _ (Hom2.leftUnitor X') : Hom2Class ((Hom.id Y).comp X') X') =
      @CategoryStruct.comp _ (homCategory Y Z).toCategoryStruct _ _ _
        (Quot.mk _ (Hom2.leftUnitor X) : Hom2Class ((Hom.id Y).comp X) X) f := by
  induction f using Quot.ind
  exact Quot.sound (Groupoid.Correspondence.Hom2.whiskerLeft_id_vcomp_leftUnitor_equivOver _)

end FinGroupoid

end CategoryTheory
