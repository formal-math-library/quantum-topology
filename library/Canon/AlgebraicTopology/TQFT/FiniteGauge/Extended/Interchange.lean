import Canon.AlgebraicTopology.TQFT.FiniteGauge.Extended.FiniteHomCategory

open CategoryTheory

universe u

noncomputable section

namespace CategoryTheory

namespace Groupoid.Correspondence

variable {Y Z V : Type u} [Groupoid.{u} Y] [Groupoid.{u} Z] [Groupoid.{u} V]

/-- The horizontal composite `C ∗ D : X ∘ W ⇒ X' ∘ W'` of 2-morphisms `C : X ⇒ X'` (over
`Y × Z`) and `D : W ⇒ W'` (over `Z × V`), as a homotopy fibre product: apex `C ×^h_Z D`
(`Comma (C.fst ⋙ X.snd) (D.fst ⋙ W.fst)`, objects `(c, d, k : X.snd (C.fst c) ⟶ W.fst (D.fst d))`).
The leg to `X ∘ W` is `(c, d, k) ↦ (C.fst c, D.fst d, k)`; the leg to `X' ∘ W'` is
`(c, d, k) ↦ (C.snd c, D.snd d, C.iso₂⁻¹ ≫ k ≫ D.iso₁)`; the compatibility over `Y × V` is the
first component of `C.iso` and the second of `D.iso`.
See more: Teleman, Five lectures on topological field theory, §3.7, unnumbered, pdf p. 16.

Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
def Hom2.hcomp {X X' : Correspondence.{u} Y Z} {W W' : Correspondence.{u} Z V} (C : X.Hom2 X')
    (D : W.Hom2 W') : (X.comp W).Hom2 (X'.comp W') where
  apex := Comma (C.fst ⋙ X.snd) (D.fst ⋙ W.fst)
  fst := Comma.map (F₁ := C.fst) (F₂ := D.fst) (F := 𝟭 Z) (Functor.rightUnitor _).inv
    (Functor.rightUnitor _).hom
  snd := Comma.map (F₁ := C.snd) (F₂ := D.snd) (F := 𝟭 Z)
    ((Functor.isoWhiskerRight C.iso (Prod.snd Y Z)).inv ≫ (Functor.rightUnitor _).inv)
    ((Functor.rightUnitor _).hom ≫ (Functor.isoWhiskerRight D.iso (Prod.fst Z V)).hom)
  iso := NatIso.ofComponents
    (fun p => Iso.prod ((Functor.isoWhiskerRight C.iso (Prod.fst Y Z)).app p.left)
      ((Functor.isoWhiskerRight D.iso (Prod.snd Z V)).app p.right))
    (fun {p q} f => by
      ext
      · exact (Functor.isoWhiskerRight C.iso (Prod.fst Y Z)).hom.naturality f.left
      · exact (Functor.isoWhiskerRight D.iso (Prod.snd Z V)).hom.naturality f.right)

/-- The equivalence of apexes behind `(C ▷ W) ∘ (X' ◁ D) ~ C ∗ D`: the horizontal composite's
apex `C ×^h_Z D` (objects `(c, d, k)`) is equivalent to the apex of `(C ▷ W) ∘ (X' ◁ D)` (objects
`((c, w, a), (x', d, b), m)`), by
`(c, d, k) ↦ ((c, D.fst d, k), (C.snd c, d, C.iso₂⁻¹ ≫ k), (𝟙, 𝟙))` with inverse
`((c, w, a), (x', d, b), m) ↦ (c, d, a ≫ W.fst m.right)`. It is not an isomorphism:
`m` need not be an identity.
See more: Teleman, Five lectures on topological field theory, §3.7, unnumbered, pdf p. 16.

Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
def whiskerExchangeLeftEquivalence {X X' : Correspondence.{u} Y Z}
    {W W' : Correspondence.{u} Z V} (C : X.Hom2 X') (D : W.Hom2 W') :
    Comma (C.fst ⋙ X.snd) (D.fst ⋙ W.fst) ≌
      Comma (C.whiskerRight W).snd (Hom2.whiskerLeft X' D).fst :=
  Equivalence.mk
    { obj p := ⟨⟨p.left, D.fst.obj p.right, p.hom⟩,
        ⟨C.snd.obj p.left, p.right, (C.iso.inv.app p.left).2 ≫ p.hom⟩,
        ⟨𝟙 _, 𝟙 _, by
          change X'.snd.map (𝟙 _) ≫ ((𝟙 _ ≫ 𝟙 _) ≫ ((C.iso.inv.app p.left).2 ≫ p.hom) ≫ 𝟙 _) =
            (((C.iso.inv.app p.left).2 ≫ 𝟙 _) ≫ p.hom ≫ (𝟙 _ ≫ 𝟙 _)) ≫ W.fst.map (𝟙 _)
          simp only [Functor.map_id, Category.id_comp, Category.comp_id, Category.assoc]
          exact congrArg (_ ≫ ·) (Category.comp_id _).symm⟩⟩
      map {p q} φ := ⟨⟨φ.left, D.fst.map φ.right, φ.w⟩, ⟨C.snd.map φ.left, φ.right, by
          have h1 : X.snd.map (C.fst.map φ.left) ≫ q.hom =
              p.hom ≫ W.fst.map (D.fst.map φ.right) := φ.w
          have h2 : X'.snd.map (C.snd.map φ.left) ≫ (C.iso.inv.app q.left).2 =
              (C.iso.inv.app p.left).2 ≫ X.snd.map (C.fst.map φ.left) :=
            congrArg _root_.Prod.snd (C.iso.inv.naturality φ.left)
          change X'.snd.map (C.snd.map φ.left) ≫ ((C.iso.inv.app q.left).2 ≫ q.hom) =
            ((C.iso.inv.app p.left).2 ≫ p.hom) ≫ W.fst.map (D.fst.map φ.right)
          rw [reassoc_of% h2, h1, Category.assoc]⟩, by
          refine Comma.hom_ext _ _ ?_ ?_
          · exact (Category.comp_id _).trans (Category.id_comp _).symm
          · exact (Category.comp_id _).trans (Category.id_comp _).symm⟩ }
    { obj r := ⟨r.left.left, r.right.right, r.left.hom ≫ W.fst.map r.hom.right⟩
      map {r s} φ := ⟨φ.left.left, φ.right.right, by
          have h1 : X.snd.map (C.fst.map φ.left.left) ≫ s.left.hom =
              r.left.hom ≫ W.fst.map φ.left.right := φ.left.w
          have h2 : φ.left.right ≫ s.hom.right = r.hom.right ≫ D.fst.map φ.right.right :=
            congrArg CommaMorphism.right φ.w
          have h3 : W.fst.map φ.left.right ≫ W.fst.map s.hom.right =
              W.fst.map r.hom.right ≫ W.fst.map (D.fst.map φ.right.right) :=
            (W.fst.map_comp _ _).symm.trans ((congrArg W.fst.map h2).trans (W.fst.map_comp _ _))
          change X.snd.map (C.fst.map φ.left.left) ≫ (s.left.hom ≫ W.fst.map s.hom.right) =
            (r.left.hom ≫ W.fst.map r.hom.right) ≫ W.fst.map (D.fst.map φ.right.right)
          exact (Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ W.fst.map s.hom.right) h1).trans ((Category.assoc _ _ _).trans
              ((congrArg (r.left.hom ≫ ·) h3).trans (Category.assoc _ _ _).symm)))⟩ }
    (NatIso.ofComponents (fun p => Comma.isoMk (Iso.refl _) (Iso.refl _) (by
        change X.snd.map (C.fst.map (𝟙 _)) ≫ (p.hom ≫ W.fst.map (𝟙 _)) =
          p.hom ≫ W.fst.map (D.fst.map (𝟙 _))
        simp only [Functor.map_id, Category.id_comp]))
      (fun {p q} φ => by
        refine Comma.hom_ext _ _ ?_ ?_
        · exact (Category.comp_id _).trans (Category.id_comp _).symm
        · exact (Category.comp_id _).trans (Category.id_comp _).symm))
    (NatIso.ofComponents (fun r =>
      Comma.isoMk
        (Comma.isoMk (Iso.refl _)
          (Groupoid.isoEquivHom _ _ |>.symm (Groupoid.inv r.hom.right)) (by
          change X.snd.map (C.fst.map (𝟙 _)) ≫ r.left.hom =
            (r.left.hom ≫ W.fst.map r.hom.right) ≫ W.fst.map (Groupoid.inv r.hom.right)
          have e0 : X.snd.map (C.fst.map (𝟙 _)) ≫ r.left.hom = r.left.hom := by
            simp only [Functor.map_id, Category.id_comp]
          have e1 : W.fst.map r.hom.right ≫ W.fst.map (Groupoid.inv r.hom.right) = 𝟙 _ :=
            (W.fst.map_comp _ _).symm.trans
              ((congrArg W.fst.map (Groupoid.comp_inv _)).trans (W.fst.map_id _))
          exact e0.trans (((Category.assoc _ _ _).trans
            ((congrArg (r.left.hom ≫ ·) e1).trans (Category.comp_id _))).symm)))
        (Comma.isoMk (Groupoid.isoEquivHom _ _ |>.symm r.hom.left) (Iso.refl _) (by
          have hm := r.hom.w
          change X'.snd.map r.hom.left ≫ ((𝟙 _ ≫ 𝟙 _) ≫ r.right.hom ≫ 𝟙 _) =
            (((C.iso.inv.app r.left.left).2 ≫ 𝟙 _) ≫ r.left.hom ≫ (𝟙 _ ≫ 𝟙 _)) ≫
              W.fst.map r.hom.right at hm
          change X'.snd.map r.hom.left ≫ r.right.hom =
            ((C.iso.inv.app r.left.left).2 ≫ (r.left.hom ≫ W.fst.map r.hom.right)) ≫
              W.fst.map (D.fst.map (𝟙 _))
          simp only [Category.id_comp, Category.comp_id, Category.assoc] at hm
          erw [Category.comp_id] at hm
          simp only [Functor.map_id, Category.assoc]
          erw [Functor.map_id, Category.comp_id]
          exact hm))
        (by
          refine Comma.hom_ext _ _ ?_ ?_
          · change C.snd.map (𝟙 _) ≫ r.hom.left = 𝟙 _ ≫ r.hom.left
            rw [Functor.map_id]
            rfl
          · change Groupoid.inv r.hom.right ≫ r.hom.right = 𝟙 _ ≫ D.fst.map (𝟙 _)
            rw [Groupoid.inv_comp, Functor.map_id, Category.comp_id]
            rfl))
      (fun {r s} φ => by
        have key : ∀ {A : Type u} [Groupoid.{u} A] {a b c d : A} (p : a ⟶ b) (q : b ⟶ d)
            (m : a ⟶ c) (n : c ⟶ d), p ≫ q = m ≫ n → n ≫ Groupoid.inv q = Groupoid.inv m ≫ p := by
          intro A _ a b c d p q m n h
          rw [Groupoid.inv_eq_inv, Groupoid.inv_eq_inv, IsIso.comp_inv_eq, Category.assoc, h,
            IsIso.inv_hom_id_assoc]
        have h2 : φ.left.right ≫ s.hom.right = r.hom.right ≫ D.fst.map φ.right.right :=
          congrArg CommaMorphism.right φ.w
        refine Comma.hom_ext _ _ ?_ ?_
        · refine Comma.hom_ext _ _ ?_ ?_
          · exact (Category.comp_id _).trans (Category.id_comp _).symm
          · exact key _ _ _ _ h2
        · refine Comma.hom_ext _ _ ?_ ?_
          · change C.snd.map φ.left.left ≫ s.hom.left = r.hom.left ≫ φ.right.left
            exact congrArg CommaMorphism.left φ.w
          · exact (Category.comp_id _).trans (Category.id_comp _).symm))

/-- The horizontal composite is equivalent over both legs to right whiskering followed by left
whiskering: `C ∗ D ~ (C ▷ W) ∘ (X' ◁ D)`, through `whiskerExchangeLeftEquivalence`.
See more: Teleman, Five lectures on topological field theory, §3.7, unnumbered, pdf p. 16.

Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
theorem Hom2.hcomp_equivOver_whiskerRight_vcomp {X X' : Correspondence.{u} Y Z}
    {W W' : Correspondence.{u} Z V} (C : X.Hom2 X') (D : W.Hom2 W') :
    (C.hcomp D).EquivOver ((C.whiskerRight W).vcomp (Hom2.whiskerLeft X' D)) := by
  refine ⟨whiskerExchangeLeftEquivalence C D,
    NatIso.ofComponents (fun (p : Comma (C.fst ⋙ X.snd) (D.fst ⋙ W.fst)) =>
      Comma.isoMk (Iso.refl _) (Iso.refl _) ?_) ?_,
    NatIso.ofComponents (fun (p : Comma (C.fst ⋙ X.snd) (D.fst ⋙ W.fst)) =>
      Comma.isoMk (Iso.refl _) (Iso.refl _) ?_) ?_,
    fun (p : Comma (C.fst ⋙ X.snd) (D.fst ⋙ W.fst)) => ?_⟩
  · change X.snd.map (𝟙 _) ≫ (𝟙 _ ≫ p.hom ≫ 𝟙 _) = (𝟙 _ ≫ p.hom ≫ (𝟙 _ ≫ 𝟙 _)) ≫ W.fst.map (𝟙 _)
    simp only [Functor.map_id, Category.id_comp, Category.comp_id]
    exact (Category.comp_id _).symm
  · intro p q f
    refine Comma.hom_ext _ _ ?_ ?_
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · change X'.snd.map (𝟙 _) ≫ (((C.iso.inv.app p.left).2 ≫ 𝟙 _) ≫ p.hom ≫
        (𝟙 _ ≫ (D.iso.hom.app p.right).1)) =
      ((𝟙 _ ≫ 𝟙 _) ≫ ((C.iso.inv.app p.left).2 ≫ p.hom) ≫ (𝟙 _ ≫ (D.iso.hom.app p.right).1)) ≫
        W'.fst.map (𝟙 _)
    simp only [Functor.map_id, Category.id_comp, Category.comp_id, Category.assoc]
    exact congrArg (_ ≫ _ ≫ ·) (Category.comp_id _).symm
  · intro p q f
    refine Comma.hom_ext _ _ ?_ ?_
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · refine _root_.Prod.ext ?_ ?_
    · change ((C.iso.hom.app p.left).1 ≫ X'.fst.map (𝟙 _) ≫ 𝟙 _) ≫ X'.fst.map (𝟙 _) =
        X.fst.map (𝟙 _) ≫ (C.iso.hom.app p.left).1
      simp only [Functor.map_id, Category.id_comp, Category.comp_id]
      exact Category.comp_id _
    · change (𝟙 _ ≫ W.snd.map (𝟙 _) ≫ (D.iso.hom.app p.right).2) ≫ W'.snd.map (𝟙 _) =
        W.snd.map (𝟙 _) ≫ (D.iso.hom.app p.right).2
      simp only [Functor.map_id, Category.id_comp]
      exact Category.comp_id _

/-- The equivalence of apexes behind `(X ◁ D) ∘ (C ▷ W') ~ C ∗ D`: the horizontal composite's
apex `C ×^h_Z D` (objects `(c, d, k)`) is equivalent to the apex of `(X ◁ D) ∘ (C ▷ W')` (objects
`((x, d, b), (c, w', a), n)`), by `(c, d, k) ↦ ((C.fst c, d, k), (c, D.snd d, k ≫ D.iso₁), (𝟙, 𝟙))`
with inverse `((x, d, b), (c, w', a), n) ↦ (c, d, X.snd n.left⁻¹ ≫ b)`. It is not an
isomorphism: `n` need not be an identity.
See more: Teleman, Five lectures on topological field theory, §3.7, unnumbered, pdf p. 16.

Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
def whiskerExchangeRightEquivalence {X X' : Correspondence.{u} Y Z}
    {W W' : Correspondence.{u} Z V} (C : X.Hom2 X') (D : W.Hom2 W') :
    Comma (C.fst ⋙ X.snd) (D.fst ⋙ W.fst) ≌
      Comma (Hom2.whiskerLeft X D).snd (C.whiskerRight W').fst :=
  Equivalence.mk
    { obj p := ⟨⟨C.fst.obj p.left, p.right, p.hom⟩,
        ⟨p.left, D.snd.obj p.right, p.hom ≫ (D.iso.hom.app p.right).1⟩,
        ⟨𝟙 _, 𝟙 _, by
          change X.snd.map (𝟙 _) ≫ (𝟙 _ ≫ (p.hom ≫ (D.iso.hom.app p.right).1) ≫ (𝟙 _ ≫ 𝟙 _)) =
            ((𝟙 _ ≫ 𝟙 _) ≫ p.hom ≫ (𝟙 _ ≫ (D.iso.hom.app p.right).1)) ≫ W'.fst.map (𝟙 _)
          simp only [Functor.map_id, Category.id_comp, Category.comp_id, Category.assoc]
          exact congrArg (_ ≫ ·) (Category.comp_id _).symm⟩⟩
      map {p q} φ := ⟨⟨C.fst.map φ.left, φ.right, φ.w⟩, ⟨φ.left, D.snd.map φ.right, by
          have h1 : X.snd.map (C.fst.map φ.left) ≫ q.hom =
              p.hom ≫ W.fst.map (D.fst.map φ.right) := φ.w
          have h2 : W.fst.map (D.fst.map φ.right) ≫ (D.iso.hom.app q.right).1 =
              (D.iso.hom.app p.right).1 ≫ W'.fst.map (D.snd.map φ.right) :=
            congrArg _root_.Prod.fst (D.iso.hom.naturality φ.right)
          change X.snd.map (C.fst.map φ.left) ≫ (q.hom ≫ (D.iso.hom.app q.right).1) =
            (p.hom ≫ (D.iso.hom.app p.right).1) ≫ W'.fst.map (D.snd.map φ.right)
          rw [← Category.assoc, h1, Category.assoc, h2, Category.assoc]⟩, by
          refine Comma.hom_ext _ _ ?_ ?_
          · exact (Category.comp_id _).trans (Category.id_comp _).symm
          · exact (Category.comp_id _).trans (Category.id_comp _).symm⟩ }
    { obj r := ⟨r.right.left, r.left.right, X.snd.map (Groupoid.inv r.hom.left) ≫ r.left.hom⟩
      map {r s} φ := ⟨φ.right.left, φ.left.right, by
          have key : ∀ {A : Type u} [Groupoid.{u} A] {a b c d : A} (p : a ⟶ b) (q : b ⟶ d)
              (m : a ⟶ c) (n : c ⟶ d), p ≫ q = m ≫ n →
                n ≫ Groupoid.inv q = Groupoid.inv m ≫ p := by
            intro A _ a b c d p q m n h
            rw [Groupoid.inv_eq_inv, Groupoid.inv_eq_inv, IsIso.comp_inv_eq, Category.assoc, h,
              IsIso.inv_hom_id_assoc]
          have h1 : φ.left.left ≫ s.hom.left = r.hom.left ≫ C.fst.map φ.right.left :=
            congrArg CommaMorphism.left φ.w
          have h3 : X.snd.map φ.left.left ≫ s.left.hom =
              r.left.hom ≫ W.fst.map (D.fst.map φ.left.right) := φ.left.w
          have h4 : X.snd.map (C.fst.map φ.right.left) ≫ X.snd.map (Groupoid.inv s.hom.left) =
              X.snd.map (Groupoid.inv r.hom.left) ≫ X.snd.map φ.left.left :=
            (X.snd.map_comp _ _).symm.trans ((congrArg X.snd.map (key _ _ _ _ h1)).trans
              (X.snd.map_comp _ _))
          change X.snd.map (C.fst.map φ.right.left) ≫
              (X.snd.map (Groupoid.inv s.hom.left) ≫ s.left.hom) =
            (X.snd.map (Groupoid.inv r.hom.left) ≫ r.left.hom) ≫
              W.fst.map (D.fst.map φ.left.right)
          exact (Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ s.left.hom) h4).trans ((Category.assoc _ _ _).trans
              ((congrArg (X.snd.map (Groupoid.inv r.hom.left) ≫ ·) h3).trans
                (Category.assoc _ _ _).symm)))⟩ }
    (NatIso.ofComponents (fun p => Comma.isoMk (Iso.refl _) (Iso.refl _) (by
        change X.snd.map (C.fst.map (𝟙 _)) ≫ (X.snd.map (Groupoid.inv (𝟙 _)) ≫ p.hom) =
          p.hom ≫ W.fst.map (D.fst.map (𝟙 _))
        simp only [Groupoid.inv_eq_inv, IsIso.inv_id, Functor.map_id, Category.id_comp]
        exact (Category.comp_id _).symm))
      (fun {p q} φ => by
        refine Comma.hom_ext _ _ ?_ ?_
        · exact (Category.comp_id _).trans (Category.id_comp _).symm
        · exact (Category.comp_id _).trans (Category.id_comp _).symm))
    (NatIso.ofComponents (fun r =>
      Comma.isoMk
        (Comma.isoMk (Groupoid.isoEquivHom _ _ |>.symm (Groupoid.inv r.hom.left)) (Iso.refl _)
          (by
          change X.snd.map (Groupoid.inv r.hom.left) ≫ r.left.hom =
            (X.snd.map (Groupoid.inv r.hom.left) ≫ r.left.hom) ≫ W.fst.map (D.fst.map (𝟙 _))
          simp only [Functor.map_id]
          exact (Category.comp_id _).symm))
        (Comma.isoMk (Iso.refl _) (Groupoid.isoEquivHom _ _ |>.symm r.hom.right) (by
          have hm := r.hom.w
          change X.snd.map r.hom.left ≫ (𝟙 _ ≫ r.right.hom ≫ (𝟙 _ ≫ 𝟙 _)) =
            ((𝟙 _ ≫ 𝟙 _) ≫ r.left.hom ≫ (𝟙 _ ≫ (D.iso.hom.app r.left.right).1)) ≫
              W'.fst.map r.hom.right at hm
          change X.snd.map (C.fst.map (𝟙 _)) ≫ r.right.hom =
            ((X.snd.map (Groupoid.inv r.hom.left) ≫ r.left.hom) ≫
              (D.iso.hom.app r.left.right).1) ≫ W'.fst.map r.hom.right
          simp only [Category.id_comp, Category.assoc] at hm
          erw [Category.comp_id] at hm
          have e0 : X.snd.map (Groupoid.inv r.hom.left) ≫ X.snd.map r.hom.left = 𝟙 _ :=
            (X.snd.map_comp _ _).symm.trans
              ((congrArg X.snd.map (Groupoid.inv_comp _)).trans (X.snd.map_id _))
          simp only [Functor.map_id, Category.id_comp, Category.assoc]
          exact ((Category.id_comp _).symm.trans ((congrArg (· ≫ r.right.hom) e0).symm.trans
            ((Category.assoc _ _ _).trans
              ((congrArg (X.snd.map (Groupoid.inv r.hom.left) ≫ ·) hm).trans
                (Category.assoc _ _ _).symm))))))
        (by
          refine Comma.hom_ext _ _ ?_ ?_
          · change Groupoid.inv r.hom.left ≫ r.hom.left = 𝟙 _ ≫ C.fst.map (𝟙 _)
            rw [Groupoid.inv_comp, Functor.map_id, Category.comp_id]
            rfl
          · change D.snd.map (𝟙 _) ≫ r.hom.right = 𝟙 _ ≫ r.hom.right
            rw [Functor.map_id]
            rfl))
      (fun {r s} φ => by
        have key : ∀ {A : Type u} [Groupoid.{u} A] {a b c d : A} (p : a ⟶ b) (q : b ⟶ d)
            (m : a ⟶ c) (n : c ⟶ d), p ≫ q = m ≫ n → n ≫ Groupoid.inv q = Groupoid.inv m ≫ p := by
          intro A _ a b c d p q m n h
          rw [Groupoid.inv_eq_inv, Groupoid.inv_eq_inv, IsIso.comp_inv_eq, Category.assoc, h,
            IsIso.inv_hom_id_assoc]
        have h1 : φ.left.left ≫ s.hom.left = r.hom.left ≫ C.fst.map φ.right.left :=
          congrArg CommaMorphism.left φ.w
        refine Comma.hom_ext _ _ ?_ ?_
        · refine Comma.hom_ext _ _ ?_ ?_
          · exact key _ _ _ _ h1
          · exact (Category.comp_id _).trans (Category.id_comp _).symm
        · refine Comma.hom_ext _ _ ?_ ?_
          · exact (Category.comp_id _).trans (Category.id_comp _).symm
          · change D.snd.map φ.left.right ≫ s.hom.right = r.hom.right ≫ φ.right.right
            exact congrArg CommaMorphism.right φ.w))

/-- The horizontal composite is equivalent over both legs to left whiskering followed by right
whiskering: `C ∗ D ~ (X ◁ D) ∘ (C ▷ W')`, through `whiskerExchangeRightEquivalence`.
See more: Teleman, Five lectures on topological field theory, §3.7, unnumbered, pdf p. 16.

Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
theorem Hom2.hcomp_equivOver_whiskerLeft_vcomp {X X' : Correspondence.{u} Y Z}
    {W W' : Correspondence.{u} Z V} (C : X.Hom2 X') (D : W.Hom2 W') :
    (C.hcomp D).EquivOver ((Hom2.whiskerLeft X D).vcomp (C.whiskerRight W')) := by
  refine ⟨whiskerExchangeRightEquivalence C D,
    NatIso.ofComponents (fun (p : Comma (C.fst ⋙ X.snd) (D.fst ⋙ W.fst)) =>
      Comma.isoMk (Iso.refl _) (Iso.refl _) ?_) ?_,
    NatIso.ofComponents (fun (p : Comma (C.fst ⋙ X.snd) (D.fst ⋙ W.fst)) =>
      Comma.isoMk (Iso.refl _) (Iso.refl _) ?_) ?_,
    fun (p : Comma (C.fst ⋙ X.snd) (D.fst ⋙ W.fst)) => ?_⟩
  · change X.snd.map (𝟙 _) ≫ (𝟙 _ ≫ p.hom ≫ 𝟙 _) = ((𝟙 _ ≫ 𝟙 _) ≫ p.hom ≫ 𝟙 _) ≫ W.fst.map (𝟙 _)
    simp only [Functor.map_id, Category.id_comp, Category.comp_id]
    exact (Category.comp_id _).symm
  · intro p q f
    refine Comma.hom_ext _ _ ?_ ?_
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · change X'.snd.map (𝟙 _) ≫ (((C.iso.inv.app p.left).2 ≫ 𝟙 _) ≫ p.hom ≫
        (𝟙 _ ≫ (D.iso.hom.app p.right).1)) =
      (((C.iso.inv.app p.left).2 ≫ 𝟙 _) ≫ (p.hom ≫ (D.iso.hom.app p.right).1) ≫ (𝟙 _ ≫ 𝟙 _)) ≫
        W'.fst.map (𝟙 _)
    simp only [Functor.map_id, Category.id_comp, Category.comp_id, Category.assoc]
    exact congrArg (_ ≫ _ ≫ ·) (Category.comp_id _).symm
  · intro p q f
    refine Comma.hom_ext _ _ ?_ ?_
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · refine _root_.Prod.ext ?_ ?_
    · change (𝟙 _ ≫ X.fst.map (𝟙 _) ≫ (C.iso.hom.app p.left).1) ≫ X'.fst.map (𝟙 _) =
        X.fst.map (𝟙 _) ≫ (C.iso.hom.app p.left).1
      simp only [Functor.map_id, Category.id_comp]
      exact Category.comp_id _
    · change ((D.iso.hom.app p.right).2 ≫ W'.snd.map (𝟙 _) ≫ 𝟙 _) ≫ W'.snd.map (𝟙 _) =
        W.snd.map (𝟙 _) ≫ (D.iso.hom.app p.right).2
      simp only [Functor.map_id, Category.id_comp, Category.comp_id]
      exact Category.comp_id _

/-- The interchange law of `Cor_2` up to the relation: for `C : X ⇒ X'` and `D : W ⇒ W'`,
`(C ▷ W) ∘ (X' ◁ D) ~ (X ◁ D) ∘ (C ▷ W')`, both sides being equivalent over both legs to the
horizontal composite `C ∗ D` (the homotopy fibre product `C ×^h_Z D`).
See more: Teleman, Five lectures on topological field theory, §3.7, unnumbered, pdf p. 16.

Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
theorem Hom2.equivOver_whisker_exchange {X X' : Correspondence.{u} Y Z}
    {W W' : Correspondence.{u} Z V} (C : X.Hom2 X') (D : W.Hom2 W') :
    ((C.whiskerRight W).vcomp (Hom2.whiskerLeft X' D)).EquivOver
      ((Hom2.whiskerLeft X D).vcomp (C.whiskerRight W')) :=
  (Hom2.hcomp_equivOver_whiskerRight_vcomp C D).symm.trans
    (Hom2.hcomp_equivOver_whiskerLeft_vcomp C D)

end Groupoid.Correspondence

namespace FinGroupoid

variable {Y Z V : FinGroupoid.{u}}

/-- The horizontal composite `C ∗ D : X ∘ W ⇒ X' ∘ W'` of finite 2-morphisms of `Cor_2`
(`C : X ⇒ X'` between 1-morphisms `Y → Z`, `D : W ⇒ W'` between 1-morphisms `Z → V`): the homotopy
fibre product `C ×^h_Z D` of `Correspondence.Hom2.hcomp`, whose apex is again finite.
See more: Teleman, Five lectures on topological field theory, §3.7, unnumbered, pdf p. 16.

Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
def Hom2.hcomp {X X' : Y.Hom Z} {W W' : Z.Hom V} (C : Hom2 X X') (D : Hom2 W W') :
    Hom2 (X.comp W) (X'.comp W') where
  toHom2 := C.toHom2.hcomp D.toHom2
  isFinite := by
    have := C.isFinite
    have := D.isFinite
    exact Groupoid.IsFinite.comma _ _

/-- The interchange law in the hom-categories of `Cor_2` (the field `whisker_exchange` of a
bicategory, read right to left): for classes `f : X ⟶ X'` in `Cor_2(Y, Z)` and `g : W ⟶ W'` in
`Cor_2(Z, V)`, `(f ▷ W) ≫ (X' ◁ g) = (X ◁ g) ≫ (f ▷ W')` in `Cor_2(Y, V)`.
See more: Teleman, Five lectures on topological field theory, §3.4 and §3.7, pdf pp. 14, 16.

Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
theorem Hom2Class.whisker_exchange {X X' : Y.Hom Z} {W W' : Z.Hom V} (f : Hom2Class X X')
    (g : Hom2Class W W') :
    @CategoryStruct.comp _ (homCategory Y V).toCategoryStruct _ _ _
        (Hom2Class.whiskerRight W f) (Hom2Class.whiskerLeft X' g) =
      @CategoryStruct.comp _ (homCategory Y V).toCategoryStruct _ _ _
        (Hom2Class.whiskerLeft X g) (Hom2Class.whiskerRight W' f) := by
  induction f using Quot.ind
  induction g using Quot.ind
  exact Quot.sound (Groupoid.Correspondence.Hom2.equivOver_whisker_exchange _ _)

/-- The class of the horizontal composite `C ∗ D` is the composite of the whiskerings
`[C] ▷ W ≫ X' ◁ [D]` in the hom-category `Cor_2(Y, V)`: horizontal composition of 2-morphisms,
read directly as a homotopy fibre product, agrees with the one a bicategory builds from whiskering.
See more: Teleman, Five lectures on topological field theory, §3.7, unnumbered, pdf p. 16.

Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
theorem Hom2Class.mk_hcomp_eq_whiskerRight_comp {X X' : Y.Hom Z} {W W' : Z.Hom V}
    (C : Hom2 X X') (D : Hom2 W W') :
    (Quot.mk _ (C.hcomp D) : Hom2Class (X.comp W) (X'.comp W')) =
      @CategoryStruct.comp _ (homCategory Y V).toCategoryStruct _ _ _
        (Hom2Class.whiskerRight W (Quot.mk _ C)) (Hom2Class.whiskerLeft X' (Quot.mk _ D)) :=
  Quot.sound (Groupoid.Correspondence.Hom2.hcomp_equivOver_whiskerRight_vcomp _ _)

/-- The class of the horizontal composite `C ∗ D` is also the composite of the whiskerings in the
other order, `X ◁ [D] ≫ [C] ▷ W'`, in the hom-category `Cor_2(Y, V)`.
See more: Teleman, Five lectures on topological field theory, §3.7, unnumbered, pdf p. 16.

Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
theorem Hom2Class.mk_hcomp_eq_whiskerLeft_comp {X X' : Y.Hom Z} {W W' : Z.Hom V}
    (C : Hom2 X X') (D : Hom2 W W') :
    (Quot.mk _ (C.hcomp D) : Hom2Class (X.comp W) (X'.comp W')) =
      @CategoryStruct.comp _ (homCategory Y V).toCategoryStruct _ _ _
        (Hom2Class.whiskerLeft X (Quot.mk _ D)) (Hom2Class.whiskerRight W' (Quot.mk _ C)) :=
  Quot.sound (Groupoid.Correspondence.Hom2.hcomp_equivOver_whiskerLeft_vcomp _ _)

end FinGroupoid

end CategoryTheory
