import Canon.AlgebraicTopology.TQFT.FiniteGauge.Extended.UnitorNaturality

open CategoryTheory

universe u

noncomputable section

namespace CategoryTheory

namespace Groupoid.Correspondence

variable {Y Z : Type u} [Groupoid.{u} Y] [Groupoid.{u} Z]

/-- The equivalence of apexes `C ×^h Z ≌ (X ×^h Z) ×^h C` behind the naturality of the right
unitor: `(c, z, a) ↦ ((C.fst c, z, a), c, 𝟙)`, inverse `((x, z, a), c, m) ↦ (c, z, m⁻¹ ≫ a)`.
It is not an isomorphism: `m` need not be an identity.
See more: Teleman, Five lectures on topological field theory, §3.7, unnumbered, pdf p. 16.

Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
def rightUnitorCompEquivalence {X X' : Correspondence.{u} Y Z} (C : X.Hom2 X') :
    Comma (C.fst ⋙ X.snd) (𝟭 Z) ≌ Comma X.rightUnitorFunctor C.fst :=
  Equivalence.mk
    { obj p := ⟨⟨C.fst.obj p.left, p.right, p.hom⟩, p.left, 𝟙 _⟩
      map {p q} φ := ⟨⟨C.fst.map φ.left, φ.right, φ.w⟩, φ.left,
        (Category.comp_id _).trans (Category.id_comp _).symm⟩ }
    { obj r := ⟨r.right, r.left.right, X.snd.map (Groupoid.inv r.hom) ≫ r.left.hom⟩
      map {r s} φ := ⟨φ.right, φ.left.right, by
        have key : ∀ {A : Type u} [Groupoid.{u} A] {a b c d : A} (p : a ⟶ b) (q : b ⟶ d)
            (m : a ⟶ c) (n : c ⟶ d), p ≫ q = m ≫ n → n ≫ Groupoid.inv q = Groupoid.inv m ≫ p := by
          intro A _ a b c d p q m n h
          rw [Groupoid.inv_eq_inv, Groupoid.inv_eq_inv, IsIso.comp_inv_eq, Category.assoc, h,
            IsIso.inv_hom_id_assoc]
        have h1 : X.snd.map φ.left.left ≫ s.left.hom = r.left.hom ≫ φ.left.right := φ.left.w
        have h2 : φ.left.left ≫ s.hom = r.hom ≫ C.fst.map φ.right := φ.w
        have h3 : X.snd.map (C.fst.map φ.right) ≫ X.snd.map (Groupoid.inv s.hom) =
            X.snd.map (Groupoid.inv r.hom) ≫ X.snd.map φ.left.left :=
          (X.snd.map_comp _ _).symm.trans ((congrArg X.snd.map (key _ _ _ _ h2)).trans
            (X.snd.map_comp _ _))
        change X.snd.map (C.fst.map φ.right) ≫ (X.snd.map (Groupoid.inv s.hom) ≫ s.left.hom) =
          (X.snd.map (Groupoid.inv r.hom) ≫ r.left.hom) ≫ φ.left.right
        exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ s.left.hom) h3).trans
          ((Category.assoc _ _ _).trans ((congrArg (X.snd.map (Groupoid.inv r.hom) ≫ ·) h1).trans
            (Category.assoc _ _ _).symm)))⟩ }
    (NatIso.ofComponents (fun p => Comma.isoMk (Iso.refl _) (Iso.refl _) (by
        change X.snd.map (C.fst.map (𝟙 _)) ≫ X.snd.map (Groupoid.inv (𝟙 _)) ≫ p.hom = p.hom ≫ 𝟙 _
        simp only [Functor.map_id, Category.id_comp, Category.comp_id, Groupoid.inv_eq_inv,
          IsIso.inv_id]))
      (fun {p q} φ => by
        refine Comma.hom_ext _ _ ?_ ?_
        · exact (Category.comp_id _).trans (Category.id_comp _).symm
        · exact (Category.comp_id _).trans (Category.id_comp _).symm))
    (NatIso.ofComponents (fun r =>
      Comma.isoMk
        (Comma.isoMk (Groupoid.isoEquivHom _ _ |>.symm (Groupoid.inv r.hom)) (Iso.refl _) (by
          change X.snd.map (Groupoid.inv r.hom) ≫ r.left.hom =
            (X.snd.map (Groupoid.inv r.hom) ≫ r.left.hom) ≫ 𝟙 _
          exact (Category.comp_id _).symm))
        (Iso.refl _)
        ((Groupoid.inv_comp _).trans
          (((congrArg (𝟙 _ ≫ ·) (C.fst.map_id _)).trans (Category.comp_id _)).symm)))
      (fun {r s} φ => by
        have key : ∀ {A : Type u} [Groupoid.{u} A] {a b c d : A} (p : a ⟶ b) (q : b ⟶ d)
            (m : a ⟶ c) (n : c ⟶ d), p ≫ q = m ≫ n → n ≫ Groupoid.inv q = Groupoid.inv m ≫ p := by
          intro A _ a b c d p q m n h
          rw [Groupoid.inv_eq_inv, Groupoid.inv_eq_inv, IsIso.comp_inv_eq, Category.assoc, h,
            IsIso.inv_hom_id_assoc]
        have h2 : φ.left.left ≫ s.hom = r.hom ≫ C.fst.map φ.right := φ.w
        refine Comma.hom_ext _ _ ?_ ?_
        · refine Comma.hom_ext _ _ ?_ ?_
          · exact key _ _ _ _ h2
          · exact (Category.comp_id _).trans (Category.id_comp _).symm
        · exact (Category.comp_id _).trans (Category.id_comp _).symm))

/-- Naturality of the right unitor against a 2-morphism `C : X ⇒ X'`, up to the relation:
`(C ▷ id_Z) ∘ ρ_{X'} ~ ρ_X ∘ C`, both sides equivalent to `C ×^h Z` with legs `(C.fst c, z, a)`
and `C.snd c`.
See more: Teleman, Five lectures on topological field theory, §3.4 and §3.7, pdf pp. 14, 16.

Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
theorem Hom2.whiskerRight_id_vcomp_rightUnitor_equivOver {X X' : Correspondence.{u} Y Z}
    (C : X.Hom2 X') :
    ((C.whiskerRight (Correspondence.id Z)).vcomp (rightUnitor X')).EquivOver
      ((rightUnitor X).vcomp C) := by
  refine (Hom2.vcomp_ofFunctor_equivOver _ _ _).trans ⟨rightUnitorCompEquivalence C,
    NatIso.ofComponents (fun (p : Comma (C.fst ⋙ X.snd) (𝟭 Z)) =>
      Comma.isoMk (Iso.refl _) (Iso.refl _) ?_) ?_,
    NatIso.ofComponents (fun _ => Iso.refl _)
      (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm),
    fun (p : Comma (C.fst ⋙ X.snd) (𝟭 Z)) => ?_⟩
  · change X.snd.map (𝟙 _) ≫ (𝟙 _ ≫ p.hom ≫ (𝟙 _ ≫ 𝟙 _)) = p.hom ≫ 𝟙 _
    simp only [Functor.map_id, Category.id_comp, Category.comp_id]
  · intro p q f
    refine Comma.hom_ext _ _ ?_ ?_
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · refine _root_.Prod.ext ?_ ?_
    · change ((𝟙 _ ≫ 𝟙 _) ≫ X.fst.map (𝟙 _) ≫ (C.iso.hom.app p.left).1) ≫ X'.fst.map (𝟙 _) =
        X.fst.map (𝟙 _) ≫ ((C.iso.hom.app p.left).1 ≫ 𝟙 _ ≫ 𝟙 _)
      simp only [Functor.map_id, Category.id_comp, Category.comp_id]
      exact Category.comp_id _
    · have hC : (C.iso.hom.app p.left).2 ≫ (C.iso.inv.app p.left).2 = 𝟙 _ := by
        have h := congrArg _root_.Prod.snd (C.iso.hom_inv_id_app p.left)
        exact h
      change ((𝟙 _ ≫ Groupoid.inv p.hom) ≫ X.snd.map (𝟙 _) ≫ (C.iso.hom.app p.left).2) ≫
          X'.snd.map (𝟙 _) = 𝟙 _ ≫ (𝟙 _ ≫ Groupoid.inv (((C.iso.inv.app p.left).2 ≫ 𝟙 _) ≫
            p.hom ≫ (𝟙 _ ≫ 𝟙 _)) ≫ 𝟙 _)
      simp only [Functor.map_id, Category.id_comp, Category.comp_id, Groupoid.inv_eq_inv,
        IsIso.inv_comp]
      rw [IsIso.inv_eq_of_inv_hom_id hC]
      erw [Category.id_comp, Category.comp_id]

/-- A 2-morphism `D : X' ⇒ X''` preceded by an equivalence of apexes `E : X ≌ X'` compatible over
`Y × Z` by `e`: apex `D`, first leg `D.fst ⋙ E.inverse`, second leg `D.snd`, compatibility `e`
and the counit of `E` followed by `D.iso`. It stands for the composite of the graph of `E` with
`D`.
See more: Teleman, Five lectures on topological field theory, §3.7, unnumbered, pdf p. 16.

Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
def Hom2.precompInv {X X' X'' : Correspondence.{u} Y Z} (E : X.apex ≌ X'.apex)
    (e : X.toProd ≅ E.functor ⋙ X'.toProd) (D : X'.Hom2 X'') : X.Hom2 X'' where
  apex := D.apex
  fst := D.fst ⋙ E.inverse
  snd := D.snd
  iso := Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft D.fst
    (Functor.isoWhiskerLeft E.inverse e ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight E.counitIso X'.toProd ≪≫ Functor.leftUnitor _) ≪≫ D.iso

/-- The equivalence of apexes `D ≌ X ×^h_{X'} D` behind a graph on the left:
`d ↦ (E⁻¹ (D.fst d), d, ε)`, with `ε` the counit of `E`, inverse `(x, d, k) ↦ d`.
See more: Teleman, Five lectures on topological field theory, §3.7, unnumbered, pdf p. 16.

Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
def ofFunctorCompEquivalence {A B : Type u} [Groupoid.{u} A] [Groupoid.{u} B]
    {T : Type u} [Groupoid.{u} T] (E : A ≌ B) (G : T ⥤ B) : T ≌ Comma E.functor G :=
  Equivalence.mk
    { obj d := ⟨E.inverse.obj (G.obj d), d, E.counit.app (G.obj d)⟩
      map {d d'} φ := ⟨E.inverse.map (G.map φ), φ, E.counit.naturality (G.map φ)⟩ }
    (Comma.snd E.functor G)
    (NatIso.ofComponents (fun _ => Iso.refl _)
      (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm))
    (NatIso.ofComponents (fun t =>
      Comma.isoMk (Groupoid.isoEquivHom _ _ |>.symm
          (E.inverse.map (Groupoid.inv t.hom) ≫ E.unitInv.app t.left)) (Iso.refl _) (by
        change E.functor.map (E.inverse.map (Groupoid.inv t.hom) ≫ E.unitInv.app t.left) ≫ t.hom =
          E.counit.app (G.obj t.right) ≫ G.map (𝟙 _)
        rw [Functor.map_comp, ← E.counit_app_functor, Category.assoc]
        have hn := E.counit.naturality (Groupoid.inv t.hom)
        change E.functor.map (E.inverse.map (Groupoid.inv t.hom)) ≫ E.counit.app _ =
          E.counit.app _ ≫ Groupoid.inv t.hom at hn
        rw [← Category.assoc, hn, Category.assoc, Groupoid.inv_comp, Functor.map_id]
        rfl))
      (fun {t t'} φ => by
        have key : ∀ {a b c d : B} (p : a ⟶ b) (q : b ⟶ d) (m : a ⟶ c) (n : c ⟶ d),
            p ≫ q = m ≫ n → n ≫ Groupoid.inv q = Groupoid.inv m ≫ p := by
          intro a b c d p q m n h
          rw [Groupoid.inv_eq_inv, Groupoid.inv_eq_inv, IsIso.comp_inv_eq, Category.assoc, h,
            IsIso.inv_hom_id_assoc]
        have w : E.functor.map φ.left ≫ t'.hom = t.hom ≫ G.map φ.right := φ.w
        have hu := E.unitInv.naturality φ.left
        change E.inverse.map (E.functor.map φ.left) ≫ E.unitInv.app t'.left =
          E.unitInv.app t.left ≫ φ.left at hu
        refine Comma.hom_ext _ _ ?_ ?_
        · change E.inverse.map (G.map φ.right) ≫
              (E.inverse.map (Groupoid.inv t'.hom) ≫ E.unitInv.app t'.left) =
            (E.inverse.map (Groupoid.inv t.hom) ≫ E.unitInv.app t.left) ≫ φ.left
          rw [Category.assoc, ← hu, ← Category.assoc, ← Category.assoc, ← E.inverse.map_comp,
            ← E.inverse.map_comp, key _ _ _ _ w]
        · exact (Category.comp_id _).trans (Category.id_comp _).symm))

/-- A graph on the left of a vertical composite: `graph(E) ∘ D` is equivalent over both legs to
`Hom2.precompInv E e D`, through `D ≌ X ×^h_{X'} D`.
See more: Teleman, Five lectures on topological field theory, §3.7, unnumbered, pdf p. 16.

Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
theorem Hom2.precompInv_equivOver_ofFunctor_vcomp {X X' X'' : Correspondence.{u} Y Z}
    (E : X.apex ≌ X'.apex) (e : X.toProd ≅ E.functor ⋙ X'.toProd) (D : X'.Hom2 X'') :
    (D.precompInv E e).EquivOver ((Hom2.ofFunctor E.functor e).vcomp D) := by
  refine ⟨ofFunctorCompEquivalence E D.fst,
    NatIso.ofComponents (fun _ => Iso.refl _)
      (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm),
    NatIso.ofComponents (fun _ => Iso.refl _)
      (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm), fun d => ?_⟩
  change ((𝟙 _ ≫ e.hom.app (E.inverse.obj (D.fst.obj d))) ≫
      X'.toProd.map (E.counit.app (D.fst.obj d)) ≫ D.iso.hom.app d) ≫ X''.toProd.map (𝟙 _) =
    X.toProd.map (𝟙 _) ≫ (𝟙 _ ≫ (e.hom.app (E.inverse.obj (D.fst.obj d)) ≫ 𝟙 _ ≫
      X'.toProd.map (E.counit.app (D.fst.obj d)) ≫ 𝟙 _) ≫ D.iso.hom.app d)
  simp only [Functor.map_id, Category.id_comp, Category.comp_id, Category.assoc]
  erw [Category.comp_id]

variable {V U : Type u} [Groupoid.{u} V] [Groupoid.{u} U]

/-- Naturality of the associator in its third argument, against a 2-morphism `C : X ⇒ X'`, up to
the relation: `((W ∘ W') ◁ C) ∘ α_{W,W',X'} ~ α_{W,W',X} ∘ (W ◁ (W' ◁ C))`, both sides
equivalent, through a reassociation of iterated homotopy fibre products, to the apex
`(W ×^h W') ×^h C`.
See more: Teleman, Five lectures on topological field theory, §3.4 and §3.7, pdf pp. 14, 16.

Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
theorem Hom2.comp_whiskerLeft_vcomp_associator_equivOver (W : Correspondence.{u} Y Z)
    (W' : Correspondence.{u} Z V) {X X' : Correspondence.{u} V U} (C : X.Hom2 X') :
    ((Hom2.whiskerLeft (W.comp W') C).vcomp (associator W W' X')).EquivOver
      ((associator W W' X).vcomp (Hom2.whiskerLeft W (Hom2.whiskerLeft W' C))) := by
  refine ((Hom2.vcomp_ofFunctor_equivOver _ _ _).trans ?_).trans
    (Hom2.precompInv_equivOver_ofFunctor_vcomp (associatorEquivalence W W' X) _ _)
  refine ⟨Equivalence.mk
    { obj p := ⟨p.left.left, ⟨p.left.right, p.right, p.hom⟩, p.left.hom⟩
      map {p q} φ := ⟨φ.left.left, ⟨φ.left.right, φ.right, φ.w⟩, φ.left.w⟩ }
    { obj r := ⟨⟨r.left, r.right.left, r.hom⟩, r.right.right, r.right.hom⟩
      map {r s} φ := ⟨⟨φ.left, φ.right.left, φ.w⟩, φ.right.right, φ.right.w⟩ }
    (NatIso.ofComponents (fun _ => Iso.refl _)
      (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm))
    (NatIso.ofComponents (fun _ => Iso.refl _)
      (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)),
    NatIso.ofComponents (fun p => Comma.isoMk (Comma.isoMk (Iso.refl _) (Iso.refl _) ?_)
      (Iso.refl _) ?_) ?_,
    NatIso.ofComponents (fun p => Comma.isoMk (Iso.refl _)
      (Comma.isoMk (Iso.refl _) (Iso.refl _) ?_) ?_) ?_, fun p => ?_⟩
  · change W.snd.map (𝟙 _) ≫ p.left.hom = ((𝟙 _ ≫ 𝟙 _) ≫ p.left.hom ≫ 𝟙 _) ≫ W'.fst.map (𝟙 _)
    simp only [Functor.map_id, Category.id_comp, Category.comp_id]
  · change W'.snd.map (𝟙 _) ≫ ((𝟙 _ ≫ 𝟙 _) ≫ p.hom ≫ 𝟙 _) =
      ((𝟙 _ ≫ 𝟙 _) ≫ p.hom ≫ 𝟙 _) ≫ X.fst.map (𝟙 _)
    simp only [Functor.map_id, Category.id_comp, Category.comp_id]
    rfl
  · intro p q f
    refine Comma.hom_ext _ _ (Comma.hom_ext _ _ ?_ ?_) ?_ <;>
      exact (Category.comp_id _).trans (Category.id_comp _).symm
  · change W'.snd.map (𝟙 _) ≫ ((𝟙 _ ≫ 𝟙 _) ≫ p.hom ≫ (𝟙 _ ≫ (C.iso.hom.app p.right).1)) =
      ((𝟙 _ ≫ 𝟙 _) ≫ p.hom ≫ (𝟙 _ ≫ (C.iso.hom.app p.right).1)) ≫ X'.fst.map (𝟙 _)
    simp only [Functor.map_id, Category.id_comp, Category.comp_id]
    exact (Category.comp_id _).symm
  · change W.snd.map (𝟙 _) ≫ p.left.hom =
      ((𝟙 _ ≫ 𝟙 _) ≫ p.left.hom ≫ (𝟙 _ ≫ 𝟙 _)) ≫ W'.fst.map (𝟙 _)
    simp only [Functor.map_id, Category.id_comp, Category.comp_id]
  · intro p q f
    refine Comma.hom_ext _ _ ?_ (Comma.hom_ext _ _ ?_ ?_) <;>
      exact (Category.comp_id _).trans (Category.id_comp _).symm
  · refine _root_.Prod.ext ?_ ?_
    · change (𝟙 _ ≫ (𝟙 _ ≫ 𝟙 _ ≫ W.fst.map (𝟙 _) ≫ 𝟙 _) ≫ 𝟙 _) ≫ W.fst.map (𝟙 _) =
        W.fst.map (𝟙 _) ≫ (𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _)
      simp only [Functor.map_id, Category.comp_id]
    · change (𝟙 _ ≫ (𝟙 _ ≫ 𝟙 _ ≫ X.snd.map (𝟙 _) ≫ 𝟙 _) ≫ (C.iso.hom.app p.right).2) ≫
          X'.snd.map (𝟙 _) = X.snd.map (𝟙 _) ≫ ((C.iso.hom.app p.right).2 ≫ 𝟙 _ ≫ 𝟙 _)
      simp only [Functor.map_id, Category.id_comp, Category.comp_id]
      exact Category.comp_id _

/-- Naturality of the associator in its first argument, against a 2-morphism `C : X ⇒ X'`, up to
the relation: `α_{X,W,W'} ∘ (C ▷ (W ∘ W')) ~ ((C ▷ W) ▷ W') ∘ α_{X',W,W'}`, both sides
equivalent, through a reassociation of iterated homotopy fibre products, to the apex
`C ×^h (W ×^h W')`.
See more: Teleman, Five lectures on topological field theory, §3.4 and §3.7, pdf pp. 14, 16.

Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
theorem Hom2.associator_vcomp_whiskerRight_comp_equivOver {X X' : Correspondence.{u} Y Z}
    (C : X.Hom2 X') (W : Correspondence.{u} Z V) (W' : Correspondence.{u} V U) :
    ((associator X W W').vcomp (C.whiskerRight (W.comp W'))).EquivOver
      (((C.whiskerRight W).whiskerRight W').vcomp (associator X' W W')) := by
  refine (Hom2.precompInv_equivOver_ofFunctor_vcomp (associatorEquivalence X W W') _ _).symm.trans
    (Hom2.EquivOver.trans ?_ (Hom2.vcomp_ofFunctor_equivOver _ _ _).symm)
  refine ⟨Equivalence.mk
    { obj p := ⟨⟨p.left, p.right.left, p.hom⟩, p.right.right, p.right.hom⟩
      map {p q} φ := ⟨⟨φ.left, φ.right.left, φ.w⟩, φ.right.right, φ.right.w⟩ }
    { obj r := ⟨r.left.left, ⟨r.left.right, r.right, r.hom⟩, r.left.hom⟩
      map {r s} φ := ⟨φ.left.left, ⟨φ.left.right, φ.right, φ.w⟩, φ.left.w⟩ }
    (NatIso.ofComponents (fun _ => Iso.refl _)
      (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm))
    (NatIso.ofComponents (fun _ => Iso.refl _)
      (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)),
    NatIso.ofComponents (fun p => Comma.isoMk (Comma.isoMk (Iso.refl _) (Iso.refl _) ?_)
      (Iso.refl _) ?_) ?_,
    NatIso.ofComponents (fun p => Comma.isoMk (Iso.refl _)
      (Comma.isoMk (Iso.refl _) (Iso.refl _) ?_) ?_) ?_, fun p => ?_⟩
  · change X.snd.map (𝟙 _) ≫ (𝟙 _ ≫ p.hom ≫ (𝟙 _ ≫ 𝟙 _)) =
      (𝟙 _ ≫ p.hom ≫ (𝟙 _ ≫ 𝟙 _)) ≫ W.fst.map (𝟙 _)
    simp only [Functor.map_id, Category.id_comp, Category.comp_id]
    exact (Category.comp_id _).symm
  · change W.snd.map (𝟙 _) ≫ p.right.hom = (𝟙 _ ≫ p.right.hom ≫ (𝟙 _ ≫ 𝟙 _)) ≫ W'.fst.map (𝟙 _)
    simp only [Functor.map_id, Category.id_comp, Category.comp_id]
  · intro p q f
    refine Comma.hom_ext _ _ (Comma.hom_ext _ _ ?_ ?_) ?_ <;>
      exact (Category.comp_id _).trans (Category.id_comp _).symm
  · change W.snd.map (𝟙 _) ≫ p.right.hom =
      ((𝟙 _ ≫ 𝟙 _) ≫ p.right.hom ≫ (𝟙 _ ≫ 𝟙 _)) ≫ W'.fst.map (𝟙 _)
    simp only [Functor.map_id, Category.id_comp, Category.comp_id]
  · change X'.snd.map (𝟙 _) ≫ (((C.iso.inv.app p.left).2 ≫ 𝟙 _) ≫ p.hom ≫ (𝟙 _ ≫ 𝟙 _)) =
      (((C.iso.inv.app p.left).2 ≫ 𝟙 _) ≫ p.hom ≫ (𝟙 _ ≫ 𝟙 _)) ≫ W.fst.map (𝟙 _)
    simp only [Functor.map_id, Category.id_comp, Category.comp_id]
    exact (Category.comp_id _).symm
  · intro p q f
    refine Comma.hom_ext _ _ ?_ (Comma.hom_ext _ _ ?_ ?_) <;>
      exact (Category.comp_id _).trans (Category.id_comp _).symm
  · refine _root_.Prod.ext ?_ ?_
    · change ((C.iso.hom.app p.left).1 ≫ 𝟙 _ ≫ 𝟙 _) ≫ X'.fst.map (𝟙 _) =
        X.fst.map (𝟙 _) ≫ (𝟙 _ ≫ (𝟙 _ ≫ 𝟙 _ ≫ X.fst.map (𝟙 _) ≫ 𝟙 _) ≫
          (C.iso.hom.app p.left).1)
      simp only [Functor.map_id, Category.id_comp, Category.comp_id]
      exact Category.comp_id _
    · change (𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _) ≫ W'.snd.map (𝟙 _) =
        W'.snd.map (𝟙 _) ≫ (𝟙 _ ≫ (𝟙 _ ≫ 𝟙 _ ≫ W'.snd.map (𝟙 _) ≫ 𝟙 _) ≫ 𝟙 _)
      simp only [Functor.map_id, Category.comp_id]

/-- Naturality of the associator in its middle argument, against a 2-morphism `C : X ⇒ X'`, up
to the relation: `((W ◁ C) ▷ W') ∘ α_{W,X',W'} ~ α_{W,X,W'} ∘ (W ◁ (C ▷ W'))`, both sides
equivalent, through a reassociation of iterated homotopy fibre products, to the apex
`(W ×^h C) ×^h W'`.
See more: Teleman, Five lectures on topological field theory, §3.4 and §3.7, pdf pp. 14, 16.

Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
theorem Hom2.whisker_assoc_vcomp_associator_equivOver (W : Correspondence.{u} Y Z)
    {X X' : Correspondence.{u} Z V} (C : X.Hom2 X') (W' : Correspondence.{u} V U) :
    (((Hom2.whiskerLeft W C).whiskerRight W').vcomp (associator W X' W')).EquivOver
      ((associator W X W').vcomp (Hom2.whiskerLeft W (C.whiskerRight W'))) := by
  refine ((Hom2.vcomp_ofFunctor_equivOver _ _ _).trans ?_).trans
    (Hom2.precompInv_equivOver_ofFunctor_vcomp (associatorEquivalence W X W') _ _)
  refine ⟨Equivalence.mk
    { obj p := ⟨p.left.left, ⟨p.left.right, p.right, p.hom⟩, p.left.hom⟩
      map {p q} φ := ⟨φ.left.left, ⟨φ.left.right, φ.right, φ.w⟩, φ.left.w⟩ }
    { obj r := ⟨⟨r.left, r.right.left, r.hom⟩, r.right.right, r.right.hom⟩
      map {r s} φ := ⟨⟨φ.left, φ.right.left, φ.w⟩, φ.right.right, φ.right.w⟩ }
    (NatIso.ofComponents (fun _ => Iso.refl _)
      (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm))
    (NatIso.ofComponents (fun _ => Iso.refl _)
      (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)),
    NatIso.ofComponents (fun p => Comma.isoMk (Comma.isoMk (Iso.refl _) (Iso.refl _) ?_)
      (Iso.refl _) ?_) ?_,
    NatIso.ofComponents (fun p => Comma.isoMk (Iso.refl _)
      (Comma.isoMk (Iso.refl _) (Iso.refl _) ?_) ?_) ?_, fun p => ?_⟩
  · change W.snd.map (𝟙 _) ≫ ((𝟙 _ ≫ 𝟙 _) ≫ p.left.hom ≫ 𝟙 _) =
      ((𝟙 _ ≫ 𝟙 _) ≫ p.left.hom ≫ 𝟙 _) ≫ X.fst.map (𝟙 _)
    simp only [Functor.map_id, Category.id_comp, Category.comp_id]
    exact (Category.comp_id _).symm
  · change X.snd.map (𝟙 _) ≫ (𝟙 _ ≫ p.hom ≫ (𝟙 _ ≫ 𝟙 _)) =
      (𝟙 _ ≫ p.hom ≫ (𝟙 _ ≫ 𝟙 _)) ≫ W'.fst.map (𝟙 _)
    simp only [Functor.map_id, Category.id_comp, Category.comp_id]
    exact Category.comp_id _
  · intro p q f
    refine Comma.hom_ext _ _ (Comma.hom_ext _ _ ?_ ?_) ?_ <;>
      exact (Category.comp_id _).trans (Category.id_comp _).symm
  · change X'.snd.map (𝟙 _) ≫ (((C.iso.inv.app p.left.right).2 ≫ 𝟙 _) ≫ p.hom ≫ (𝟙 _ ≫ 𝟙 _)) =
      (((C.iso.inv.app p.left.right).2 ≫ 𝟙 _) ≫ p.hom ≫ (𝟙 _ ≫ 𝟙 _)) ≫ W'.fst.map (𝟙 _)
    simp only [Functor.map_id, Category.id_comp, Category.comp_id]
  · change W.snd.map (𝟙 _) ≫ ((𝟙 _ ≫ 𝟙 _) ≫ p.left.hom ≫
        (𝟙 _ ≫ (C.iso.hom.app p.left.right).1)) =
      ((𝟙 _ ≫ 𝟙 _) ≫ p.left.hom ≫ (𝟙 _ ≫ (C.iso.hom.app p.left.right).1)) ≫ X'.fst.map (𝟙 _)
    simp only [Functor.map_id, Category.id_comp, Category.comp_id]
    exact (Category.comp_id _).symm
  · intro p q f
    refine Comma.hom_ext _ _ ?_ (Comma.hom_ext _ _ ?_ ?_) <;>
      exact (Category.comp_id _).trans (Category.id_comp _).symm
  · refine _root_.Prod.ext ?_ ?_
    · change (𝟙 _ ≫ (𝟙 _ ≫ 𝟙 _ ≫ W.fst.map (𝟙 _) ≫ 𝟙 _) ≫ 𝟙 _) ≫ W.fst.map (𝟙 _) =
        W.fst.map (𝟙 _) ≫ (𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _)
      simp only [Functor.map_id, Category.comp_id]
    · change (𝟙 _ ≫ (𝟙 _ ≫ 𝟙 _ ≫ W'.snd.map (𝟙 _) ≫ 𝟙 _) ≫ 𝟙 _) ≫ W'.snd.map (𝟙 _) =
        W'.snd.map (𝟙 _) ≫ (𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _)
      simp only [Functor.map_id, Category.comp_id]

/-- The triangle law of `Cor_2` up to the relation: `α_{X,id_Z,W} ∘ (X ◁ λ_W) ~ ρ_X ▷ W`, both
sides equivalent, through a reassociation of iterated homotopy fibre products, to the apex
`X ×^h (Z ×^h W)` with second leg `(x, w, a ≫ b)`.
See more: Teleman, Five lectures on topological field theory, §3.4 and §3.7, pdf pp. 14, 16.

Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
theorem Hom2.associator_vcomp_whiskerLeft_leftUnitor_equivOver (X : Correspondence.{u} Y Z)
    (W : Correspondence.{u} Z V) :
    ((associator X (Correspondence.id Z) W).vcomp (Hom2.whiskerLeft X (leftUnitor W))).EquivOver
      ((rightUnitor X).whiskerRight W) := by
  refine (Hom2.precompInv_equivOver_ofFunctor_vcomp
    (associatorEquivalence X (Correspondence.id Z) W) _ _).symm.trans ?_
  refine ⟨Equivalence.mk
    { obj p := ⟨⟨p.left, p.right.left, p.hom⟩, p.right.right, p.right.hom⟩
      map {p q} φ := ⟨⟨φ.left, φ.right.left, φ.w⟩, φ.right.right, φ.right.w⟩ }
    { obj r := ⟨r.left.left, ⟨r.left.right, r.right, r.hom⟩, r.left.hom⟩
      map {r s} φ := ⟨φ.left.left, ⟨φ.left.right, φ.right, φ.w⟩, φ.left.w⟩ }
    (NatIso.ofComponents (fun _ => Iso.refl _)
      (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm))
    (NatIso.ofComponents (fun _ => Iso.refl _)
      (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)),
    NatIso.ofComponents (fun p => Comma.isoMk (Comma.isoMk (Iso.refl _) (Iso.refl _) ?_)
      (Iso.refl _) ?_) ?_,
    NatIso.ofComponents (fun p => Comma.isoMk (Iso.refl _) (Iso.refl _) ?_) ?_, fun p => ?_⟩
  · change X.snd.map (𝟙 _) ≫ ((𝟙 _ ≫ 𝟙 _) ≫ p.hom ≫ 𝟙 _) = p.hom ≫ 𝟙 _
    simp only [Functor.map_id, Category.id_comp, Category.comp_id]
  · change 𝟙 _ ≫ p.right.hom = (𝟙 _ ≫ p.right.hom ≫ (𝟙 _ ≫ 𝟙 _)) ≫ W.fst.map (𝟙 _)
    simp only [Functor.map_id, Category.id_comp, Category.comp_id]
  · intro p q f
    refine Comma.hom_ext _ _ (Comma.hom_ext _ _ ?_ ?_) ?_ <;>
      exact (Category.comp_id _).trans (Category.id_comp _).symm
  · change X.snd.map (𝟙 _) ≫ ((𝟙 _ ≫ 𝟙 _) ≫ p.hom ≫ (𝟙 _ ≫ (𝟙 _ ≫ p.right.hom))) =
      (((p.hom ≫ 𝟙 _) ≫ 𝟙 _) ≫ p.right.hom ≫ (𝟙 _ ≫ 𝟙 _)) ≫ W.fst.map (𝟙 _)
    simp only [Functor.map_id, Category.id_comp, Category.comp_id]
    erw [Category.id_comp, Category.comp_id]
  · intro p q f
    refine Comma.hom_ext _ _ ?_ ?_ <;>
      exact (Category.comp_id _).trans (Category.id_comp _).symm
  · refine _root_.Prod.ext ?_ ?_
    · change (𝟙 _ ≫ 𝟙 _) ≫ X.fst.map (𝟙 _) =
        X.fst.map (𝟙 _) ≫ (𝟙 _ ≫ (𝟙 _ ≫ 𝟙 _ ≫ X.fst.map (𝟙 _) ≫ 𝟙 _) ≫ 𝟙 _)
      simp only [Functor.map_id, Category.comp_id]
    · change 𝟙 _ ≫ W.snd.map (𝟙 _) =
        W.snd.map (𝟙 _) ≫ (𝟙 _ ≫ (𝟙 _ ≫ 𝟙 _ ≫ W.snd.map (𝟙 _) ≫ 𝟙 _) ≫ (𝟙 _ ≫ 𝟙 _))
      simp only [Functor.map_id, Category.comp_id]

/-- A 2-morphism `D : X ⇒ X'` whose first leg is, up to an equivalence `E : X ≌ D` and a natural
isomorphism `φ : E ⋙ D.fst ≅ 𝟭`, the identity, is equivalent over both legs to the graph of
`E ⋙ D.snd` (its compatibility `φ⁻¹` followed by `D.iso`). For instance a whiskered graph is a
graph up to the relation.
See more: Teleman, Five lectures on topological field theory, §3.7, unnumbered, pdf p. 16.

Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
theorem Hom2.ofFunctor_equivOver_of_fst_iso {X X' : Correspondence.{u} Y Z} (D : X.Hom2 X')
    (E : X.apex ≌ D.apex) (φ : E.functor ⋙ D.fst ≅ 𝟭 X.apex) :
    (Hom2.ofFunctor (X := X) (X' := X') (E.functor ⋙ D.snd)
      ((Functor.leftUnitor X.toProd).symm ≪≫ Functor.isoWhiskerRight φ.symm X.toProd ≪≫
        Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft E.functor D.iso ≪≫
        (Functor.associator _ _ _).symm)).EquivOver D := by
  refine ⟨E, φ, Iso.refl _, fun x => ?_⟩
  change D.iso.hom.app (E.functor.obj x) ≫ X'.toProd.map (𝟙 _) =
    X.toProd.map (φ.hom.app x) ≫ (𝟙 _ ≫ (𝟙 _ ≫ X.toProd.map (φ.inv.app x) ≫ 𝟙 _ ≫
      D.iso.hom.app (E.functor.obj x) ≫ 𝟙 _))
  simp only [Functor.map_id, Category.id_comp, Category.comp_id]
  have h : X.toProd.map (φ.hom.app x) ≫ X.toProd.map (φ.inv.app x) = 𝟙 _ :=
    (X.toProd.map_comp _ _).symm.trans
      ((congrArg X.toProd.map (φ.hom_inv_id_app x)).trans (X.toProd.map_id _))
  exact (Category.comp_id _).trans ((Category.id_comp _).symm.trans
    ((congrArg (· ≫ D.iso.hom.app (E.functor.obj x)) h.symm).trans (Category.assoc _ _ _)))

variable {T : Type u} [Groupoid.{u} T]

/-- The pentagon law of `Cor_2` up to the relation:
`(α_{X,W,W'} ▷ W'') ∘ (α_{X,W∘W',W''} ∘ (X ◁ α_{W,W',W''})) ~ α_{X∘W,W',W''} ∘ α_{X,W,W'∘W''}`.
Both sides are, up to the relation, graphs of the same reassociation
`(((x, w, a), w', b), w'', c) ↦ (x, (w, (w', w'', c), b), a)` of iterated homotopy fibre
products.
See more: Teleman, Five lectures on topological field theory, §3.4 and §3.7, pdf pp. 14, 16.

Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
theorem Hom2.pentagon_equivOver (X : Correspondence.{u} Y Z) (W : Correspondence.{u} Z V)
    (W' : Correspondence.{u} V U) (W'' : Correspondence.{u} U T) :
    (((associator X W W').whiskerRight W'').vcomp ((associator X (W.comp W') W'').vcomp
      (Hom2.whiskerLeft X (associator W W' W'')))).EquivOver
      ((associator (X.comp W) W' W'').vcomp (associator X W (W'.comp W''))) := by
  refine (Hom2.equivOver_vcomp_assoc _ _ _).symm.trans
    (((Hom2.EquivOver.vcomp_left (Hom2.vcomp_ofFunctor_equivOver _ _ _) _).trans
      ((Hom2.EquivOver.vcomp_right _ (Hom2.ofFunctor_equivOver_of_fst_iso
        (Hom2.whiskerLeft X (associator W W' W'')) Equivalence.refl
          (NatIso.ofComponents (fun p => Comma.isoMk (Iso.refl _) (Iso.refl _) ?_)
            ?_)).symm).trans
        ((Hom2.vcomp_ofFunctor_equivOver _ _ _).trans ?_))).trans
      (Hom2.ofFunctor_vcomp_equivOver _ _ _ _).symm)
  · change X.snd.map (𝟙 _) ≫ p.hom =
      ((𝟙 _ ≫ 𝟙 _) ≫ p.hom ≫ 𝟙 _) ≫ ((W.comp W').comp W'').fst.map (𝟙 _)
    simp only [Functor.map_id, Category.id_comp, Category.comp_id]
  · intro p q f
    refine Comma.hom_ext _ _ ?_ ?_ <;>
      exact (Category.comp_id _).trans (Category.id_comp _).symm
  refine ⟨Equivalence.refl,
    NatIso.ofComponents (fun p => Comma.isoMk (Iso.refl _) (Iso.refl _) ?_) ?_,
    NatIso.ofComponents (fun p => Comma.isoMk (Iso.refl _) (Comma.isoMk (Iso.refl _)
      (Comma.isoMk (Iso.refl _) (Iso.refl _) ?_) ?_) ?_) ?_, fun p => ?_⟩
  · change W'.snd.map (𝟙 _) ≫ (𝟙 _ ≫ p.hom ≫ (𝟙 _ ≫ 𝟙 _)) = p.hom ≫ W''.fst.map (𝟙 _)
    simp only [Functor.map_id, Category.id_comp, Category.comp_id]
    exact Category.comp_id _
  · intro p q f
    refine Comma.hom_ext _ _ ?_ ?_ <;>
      exact (Category.comp_id _).trans (Category.id_comp _).symm
  · change W'.snd.map (𝟙 _) ≫ (((𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _) ≫ p.hom ≫ (𝟙 _ ≫ 𝟙 _)) =
      p.hom ≫ W''.fst.map (𝟙 _)
    simp only [Functor.map_id, Category.id_comp, Category.comp_id]
    exact Category.comp_id _
  · change W.snd.map (𝟙 _) ≫ p.left.hom = p.left.hom ≫ W'.fst.map (𝟙 _)
    simp only [Functor.map_id, Category.id_comp, Category.comp_id]
    exact Category.id_comp _
  · change X.snd.map (𝟙 _) ≫ ((𝟙 _ ≫ 𝟙 _) ≫ p.left.left.hom ≫ (𝟙 _ ≫ (𝟙 _ ≫ 𝟙 _))) =
      p.left.left.hom ≫ W.fst.map (𝟙 _)
    simp only [Functor.map_id, Category.id_comp, Category.comp_id]
  · intro p q f
    refine Comma.hom_ext _ _ ?_ (Comma.hom_ext _ _ ?_ (Comma.hom_ext _ _ ?_ ?_)) <;>
      exact (Category.comp_id _).trans (Category.id_comp _).symm
  · refine _root_.Prod.ext ?_ ?_
    · change (𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _) ≫ X.fst.map (𝟙 _) = X.fst.map (𝟙 _) ≫
        (((𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _ ≫ 𝟙 _) ≫ (𝟙 _ ≫ X.fst.map (𝟙 _) ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _)
      simp only [Functor.map_id, Category.id_comp, Category.comp_id]
    · change (𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _) ≫ W''.snd.map (𝟙 _) = W''.snd.map (𝟙 _) ≫
        ((𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _) ≫ (𝟙 _ ≫ W''.snd.map (𝟙 _) ≫ 𝟙 _ ≫ (𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _) ≫ 𝟙 _)
      simp only [Functor.map_id, Category.id_comp, Category.comp_id]

end Groupoid.Correspondence

namespace FinGroupoid

variable {Y Z V U : FinGroupoid.{u}}

/-- Naturality of the right unitor in the hom-categories of `Cor_2` (the field `whiskerRight_id`
of a bicategory, as a naturality square): for a class `f : X ⟶ X'` in `Cor_2(Y, Z)`,
`(f ▷ id_Z) ≫ ρ_{X'} = ρ_X ≫ f` in `Cor_2(Y, Z)`.
See more: Teleman, Five lectures on topological field theory, §3.4 and §3.7, pdf pp. 14, 16.

Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
theorem Hom2Class.whiskerRight_id {X X' : Y.Hom Z} (f : Hom2Class X X') :
    @CategoryStruct.comp _ (homCategory Y Z).toCategoryStruct _ _ _
        (Hom2Class.whiskerRight (Hom.id Z) f)
        (Quot.mk _ (Hom2.rightUnitor X') : Hom2Class (X'.comp (Hom.id Z)) X') =
      @CategoryStruct.comp _ (homCategory Y Z).toCategoryStruct _ _ _
        (Quot.mk _ (Hom2.rightUnitor X) : Hom2Class (X.comp (Hom.id Z)) X) f := by
  induction f using Quot.ind
  exact Quot.sound (Groupoid.Correspondence.Hom2.whiskerRight_id_vcomp_rightUnitor_equivOver _)

/-- Naturality of the associator in its third argument in the hom-categories of `Cor_2` (the
field `comp_whiskerLeft` of a bicategory, as a naturality square): for a class `f : X ⟶ X'` in
`Cor_2(V, U)`, `((W ∘ W') ◁ f) ≫ α_{W,W',X'} = α_{W,W',X} ≫ (W ◁ W' ◁ f)` in `Cor_2(Y, U)`.
See more: Teleman, Five lectures on topological field theory, §3.4 and §3.7, pdf pp. 14, 16.

Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
theorem Hom2Class.comp_whiskerLeft (W : Y.Hom Z) (W' : Z.Hom V) {X X' : V.Hom U}
    (f : Hom2Class X X') :
    @CategoryStruct.comp _ (homCategory Y U).toCategoryStruct _ _ _
        (Hom2Class.whiskerLeft (W.comp W') f)
        (Quot.mk _ (Hom2.associator W W' X') : Hom2Class ((W.comp W').comp X') _) =
      @CategoryStruct.comp _ (homCategory Y U).toCategoryStruct _ _ _
        (Quot.mk _ (Hom2.associator W W' X) : Hom2Class ((W.comp W').comp X) _)
        (Hom2Class.whiskerLeft W (Hom2Class.whiskerLeft W' f)) := by
  induction f using Quot.ind
  exact Quot.sound
    (Groupoid.Correspondence.Hom2.comp_whiskerLeft_vcomp_associator_equivOver _ _ _)

/-- Naturality of the associator in its first argument in the hom-categories of `Cor_2` (the
field `whiskerRight_comp` of a bicategory, as a naturality square): for a class `f : X ⟶ X'` in
`Cor_2(Y, Z)`, `α_{X,W,W'} ≫ (f ▷ (W ∘ W')) = ((f ▷ W) ▷ W') ≫ α_{X',W,W'}` in `Cor_2(Y, U)`.
See more: Teleman, Five lectures on topological field theory, §3.4 and §3.7, pdf pp. 14, 16.

Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
theorem Hom2Class.whiskerRight_comp {X X' : Y.Hom Z} (f : Hom2Class X X') (W : Z.Hom V)
    (W' : V.Hom U) :
    @CategoryStruct.comp _ (homCategory Y U).toCategoryStruct _ _ _
        (Quot.mk _ (Hom2.associator X W W') : Hom2Class ((X.comp W).comp W') _)
        (Hom2Class.whiskerRight (W.comp W') f) =
      @CategoryStruct.comp _ (homCategory Y U).toCategoryStruct _ _ _
        (Hom2Class.whiskerRight W' (Hom2Class.whiskerRight W f))
        (Quot.mk _ (Hom2.associator X' W W') : Hom2Class ((X'.comp W).comp W') _) := by
  induction f using Quot.ind
  exact Quot.sound
    (Groupoid.Correspondence.Hom2.associator_vcomp_whiskerRight_comp_equivOver _ _ _)

/-- Naturality of the associator in its middle argument in the hom-categories of `Cor_2` (the
field `whisker_assoc` of a bicategory, as a naturality square): for a class `f : X ⟶ X'` in
`Cor_2(Z, V)`, `((W ◁ f) ▷ W') ≫ α_{W,X',W'} = α_{W,X,W'} ≫ (W ◁ (f ▷ W'))` in `Cor_2(Y, U)`.
See more: Teleman, Five lectures on topological field theory, §3.4 and §3.7, pdf pp. 14, 16.

Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
theorem Hom2Class.whisker_assoc (W : Y.Hom Z) {X X' : Z.Hom V} (f : Hom2Class X X')
    (W' : V.Hom U) :
    @CategoryStruct.comp _ (homCategory Y U).toCategoryStruct _ _ _
        (Hom2Class.whiskerRight W' (Hom2Class.whiskerLeft W f))
        (Quot.mk _ (Hom2.associator W X' W') : Hom2Class ((W.comp X').comp W') _) =
      @CategoryStruct.comp _ (homCategory Y U).toCategoryStruct _ _ _
        (Quot.mk _ (Hom2.associator W X W') : Hom2Class ((W.comp X).comp W') _)
        (Hom2Class.whiskerLeft W (Hom2Class.whiskerRight W' f)) := by
  induction f using Quot.ind
  exact Quot.sound
    (Groupoid.Correspondence.Hom2.whisker_assoc_vcomp_associator_equivOver _ _ _)

/-- The triangle law in the hom-categories of `Cor_2` (the field `triangle` of a bicategory): for
1-morphisms `X : Y → Z`, `W : Z → V`, `α_{X,id_Z,W} ≫ (X ◁ λ_W) = ρ_X ▷ W` in `Cor_2(Y, V)`.
See more: Teleman, Five lectures on topological field theory, §3.4 and §3.7, pdf pp. 14, 16.

Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
theorem Hom2Class.triangle (X : Y.Hom Z) (W : Z.Hom V) :
    @CategoryStruct.comp _ (homCategory Y V).toCategoryStruct _ _ _
        (Quot.mk _ (Hom2.associator X (Hom.id Z) W) :
          Hom2Class ((X.comp (Hom.id Z)).comp W) (X.comp ((Hom.id Z).comp W)))
        (Hom2Class.whiskerLeft X (Quot.mk _ (Hom2.leftUnitor W))) =
      Hom2Class.whiskerRight W (Quot.mk _ (Hom2.rightUnitor X)) :=
  Quot.sound
    (Groupoid.Correspondence.Hom2.associator_vcomp_whiskerLeft_leftUnitor_equivOver _ _)

/-- The pentagon law in the hom-categories of `Cor_2` (the field `pentagon` of a bicategory): for
1-morphisms `X, W, W', W''`,
`(α_{X,W,W'} ▷ W'') ≫ α_{X,W∘W',W''} ≫ (X ◁ α_{W,W',W''}) = α_{X∘W,W',W''} ≫ α_{X,W,W'∘W''}`.
See more: Teleman, Five lectures on topological field theory, §3.4 and §3.7, pdf pp. 14, 16.

Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
theorem Hom2Class.pentagon {T : FinGroupoid.{u}} (X : Y.Hom Z) (W : Z.Hom V) (W' : V.Hom U)
    (W'' : U.Hom T) :
    @CategoryStruct.comp _ (homCategory Y T).toCategoryStruct _ _ _
        (Hom2Class.whiskerRight W'' (Quot.mk _ (Hom2.associator X W W')))
        (@CategoryStruct.comp _ (homCategory Y T).toCategoryStruct _ _ _
          (Quot.mk _ (Hom2.associator X (W.comp W') W'') :
            Hom2Class ((X.comp (W.comp W')).comp W'') (X.comp ((W.comp W').comp W'')))
          (Hom2Class.whiskerLeft X (Quot.mk _ (Hom2.associator W W' W'')))) =
      @CategoryStruct.comp _ (homCategory Y T).toCategoryStruct _ _ _
        (Quot.mk _ (Hom2.associator (X.comp W) W' W'') :
          Hom2Class (((X.comp W).comp W').comp W'') ((X.comp W).comp (W'.comp W'')))
        (Quot.mk _ (Hom2.associator X W (W'.comp W''))) :=
  Quot.sound (Groupoid.Correspondence.Hom2.pentagon_equivOver _ _ _ _)

end FinGroupoid

end CategoryTheory
