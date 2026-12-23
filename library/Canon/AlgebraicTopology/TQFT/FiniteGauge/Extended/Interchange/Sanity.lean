import Canon.AlgebraicTopology.TQFT.FiniteGauge.Extended.Interchange

noncomputable section

namespace InterchangeSanity

open CategoryTheory CategoryTheory.FinGroupoid

/-- The point groupoid, one object and only its identity arrow.
See more: Teleman, Five lectures on topological field theory, Example 3.8, pdf p. 16.

Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
abbrev P : Type := Discrete PUnit.{1}

/-- The point groupoid is finite.
See more: Teleman, Five lectures on topological field theory, Example 3.8, pdf p. 16.

Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
instance isFinite_P : Groupoid.IsFinite P :=
  ⟨Finite.of_surjective Discrete.mk fun x => ⟨x.as, rfl⟩, fun _ _ => inferInstance⟩

/-- The two-point discrete groupoid is finite.
See more: Teleman, Five lectures on topological field theory, §3.7, pdf p. 15.

Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
instance isFinite_bool : Groupoid.IsFinite (Discrete Bool) :=
  ⟨Finite.of_surjective Discrete.mk fun x => ⟨x.as, rfl⟩, fun _ _ => inferInstance⟩

/-- The empty groupoid is finite.
See more: Teleman, Five lectures on topological field theory, §3.7, pdf p. 15.

Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
instance isFinite_empty : Groupoid.IsFinite (Discrete PEmpty.{1}) :=
  ⟨Finite.of_surjective Discrete.mk fun x => ⟨x.as, rfl⟩, fun x _ => x.as.elim⟩

/-- The point as an object of `Cor_2`.
See more: Teleman, Five lectures on topological field theory, Example 3.8, pdf p. 16.

Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
abbrev pt : FinGroupoid.{0} := ⟨P⟩

/-- The identity 1-morphism `∗ ← ∗ → ∗` of the point in `Cor_2`.
See more: Teleman, Five lectures on topological field theory, §3.7, pdf p. 16.

Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
abbrev X0 : pt.Hom pt := Hom.id pt

/-- The finite 2-morphism `∗ ← {0, 1} → ∗` of `X0` with a two-point discrete apex.
See more: Teleman, Five lectures on topological field theory, §3.7, pdf p. 16.

Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
def finTwo : FinGroupoid.Hom2 X0 X0 where
  apex := Discrete Bool
  fst := (Functor.const _).obj ⟨PUnit.unit⟩
  snd := (Functor.const _).obj ⟨PUnit.unit⟩
  iso := Iso.refl _

/-- The finite 2-morphism `∗ ← ∅ → ∗` of `X0` with empty apex.
See more: Teleman, Five lectures on topological field theory, §3.7, pdf p. 16.

Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
def finEmpty : FinGroupoid.Hom2 X0 X0 where
  apex := Discrete PEmpty.{1}
  fst := (Functor.const _).obj ⟨PUnit.unit⟩
  snd := (Functor.const _).obj ⟨PUnit.unit⟩
  iso := Iso.refl _

/-- The cyclic group of order three, written multiplicatively.
See more: Teleman, Five lectures on topological field theory, Example 3.8, pdf p. 16.

Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
abbrev G : Type := Multiplicative (ZMod 3)

/-- The classifying groupoid `BG`, one object with automorphism group `G`.
See more: Teleman, Five lectures on topological field theory, Example 3.8, pdf p. 16.

Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
abbrev BG : Type := SingleObj G

/-- `BG` is a finite groupoid.
See more: Teleman, Five lectures on topological field theory, Example 3.8, pdf p. 16.

Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
instance isFinite_BG : Groupoid.IsFinite BG :=
  ⟨inferInstanceAs (Finite Unit), fun _ _ => inferInstanceAs (Finite G)⟩

/-- `BG` as an object of `Cor_2`.
See more: Teleman, Five lectures on topological field theory, Example 3.8, pdf p. 16.

Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
abbrev BGf : FinGroupoid.{0} := ⟨BG⟩

/-- An arrow of `BG` read as the group element that it is.
See more: Teleman, Five lectures on topological field theory, Example 3.8, pdf p. 16.

Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
def toG {a b : BG} (f : a ⟶ b) : G := f

/-- The generator `g` of `G`.
See more: Teleman, Five lectures on topological field theory, Example 3.8, pdf p. 16.

Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
def g : G := Multiplicative.ofAdd 1

/-- The only object of `BG`.
See more: Teleman, Five lectures on topological field theory, Example 3.8, pdf p. 16.

Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
abbrev star : BG := SingleObj.star G

/-- The interval 1-morphism `BG ← BG → BG` of `Cor_2`.
See more: Teleman, Five lectures on topological field theory, §3.5 and §3.7, pdf pp. 15–16.

Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
abbrev I : BGf.Hom BGf := Hom.id BGf

/-- The interval correspondence `BG ← BG → BG` as a correspondence of groupoids.
See more: Teleman, Five lectures on topological field theory, §3.5 and §3.7, pdf pp. 15–16.

Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
abbrev Ic : Groupoid.Correspondence.{0} BG BG := Groupoid.Correspondence.id BG

/-- The compatibility over `BG × BG` that multiplies by `(a, b)`, for `a, b ∈ G`: a natural
isomorphism `Ic.toProd ≅ 𝟭 ⋙ Ic.toProd` (natural because `G` is abelian).
See more: Teleman, Five lectures on topological field theory, §3.7, pdf p. 16.

Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
def twist (a b : G) : Ic.toProd ≅ 𝟭 BG ⋙ Ic.toProd :=
  NatIso.ofComponents
    (fun _ =>
      { hom := show _ ⟶ _ from ((a, b) : G × G)
        inv := show _ ⟶ _ from ((a⁻¹, b⁻¹) : G × G)
        hom_inv_id := Prod.ext (@inv_mul_cancel G _ a) (@inv_mul_cancel G _ b)
        inv_hom_id := Prod.ext (@mul_inv_cancel G _ a) (@mul_inv_cancel G _ b) })
    (fun f => Prod.ext (@mul_comm G _ a f) (@mul_comm G _ b f))

/-- The twisted graph `Ic ← BG → Ic` of `𝟭`, compatible over `BG × BG` by `(a, b)`.
See more: Teleman, Five lectures on topological field theory, §3.7, pdf p. 16.

Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
abbrev tw (a b : G) : Ic.Hom2 Ic :=
  Groupoid.Correspondence.Hom2.ofFunctor (X := Ic) (X' := Ic) (𝟭 BG) (twist a b)

/-- The twisted graph `tw a b` as a finite 2-morphism `I ⇒ I` of `Cor_2`.
See more: Teleman, Five lectures on topological field theory, §3.7, pdf p. 16.

Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
def twF (a b : G) : FinGroupoid.Hom2 I I where
  toHom2 := tw a b
  isFinite := isFinite_BG

/-- The horizontal composite is the homotopy fibre product and carries both compatibilities: for
`C = tw g g` and `D = tw 1 g` on `BG`, at the object `(∗, ∗, 1)` of `C ×^h_{BG} D` the leg to
`X' ∘ W'` has comma arrow `C.iso₂⁻¹ ≫ 1 ≫ D.iso₁ = g⁻¹ = g²` (a reading that carried the comma
arrow unchanged gives `1`); for `C = tw g 1` and `D = tw 1 g` the compatibility over `BG × BG` is
`(C.iso₁, D.iso₂) = (g, g)` (the identity compatibility, or the components swapped, give `(1, 1)`;
both components from `C` give `(g, 1)`; both from `D` give `(1, g)`).
See more: Teleman, Five lectures on topological field theory, §3.7 and Example 3.8, pdf p. 16.
Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
theorem hcomp_BG :
    toG (((tw g g).hcomp (tw 1 g)).snd.obj ⟨star, star, (1 : G)⟩).hom =
        Multiplicative.ofAdd 2 ∧
      toG (((tw g 1).hcomp (tw 1 g)).iso.hom.app ⟨star, star, (1 : G)⟩).1 = g ∧
      toG (((tw g 1).hcomp (tw 1 g)).iso.hom.app ⟨star, star, (1 : G)⟩).2 = g := by
  decide

/-- The horizontal composite of finite 2-morphisms on `BG` is a homotopy fibre product: the apex
of `id_I ∗ id_I` has `|G| = 3` objects `(∗, ∗, a)`, where the product of the two apexes (or a strict
fibre product) has one.
See more: Teleman, Five lectures on topological field theory, §3.7 and Example 3.8, pdf p. 16.
Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
theorem card_hcomp_apex_BG : Nat.card (Hom2.hcomp (Hom2.id I) (Hom2.id I)).apex = 3 := by
  let e : (Hom2.hcomp (Hom2.id I) (Hom2.id I)).apex ≃ G :=
    { toFun c := c.hom
      invFun a := ⟨star, star, a⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  rfl

/-- The horizontal composite uses both factors: on the point, the class of `two ∗ empty` and of
`empty ∗ two` differ from the class of `two ∗ two` in `Cor_2(∗, ∗)` (an empty factor gives an
empty apex, `two ∗ two` has four objects), though all have the same legs to `∗ × ∗`.
See more: Teleman, Five lectures on topological field theory, §3.7, pdf p. 16.
Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
theorem hcomp_uses_both_factors :
    (Quot.mk _ (finTwo.hcomp finEmpty) : Hom2Class (X0.comp X0) (X0.comp X0)) ≠
        Quot.mk _ (finTwo.hcomp finTwo) ∧
      (Quot.mk _ (finEmpty.hcomp finTwo) : Hom2Class (X0.comp X0) (X0.comp X0)) ≠
        Quot.mk _ (finTwo.hcomp finTwo) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨e⟩ := (Hom2Class.equivalent_of_mk_eq h).nonempty_apex_equivalence
    exact (e.inverse.obj ⟨Discrete.mk true, Discrete.mk true, 𝟙 _⟩).right.as.elim
  · obtain ⟨e⟩ := (Hom2Class.equivalent_of_mk_eq h).nonempty_apex_equivalence
    exact (e.inverse.obj ⟨Discrete.mk true, Discrete.mk true, 𝟙 _⟩).left.as.elim

/-- The comparison `C ×^h D ≃ (C ▷ W) ∘ (X' ◁ D)` on `BG`: for `C = tw 1 g`, `D = id`, the object
`(∗, ∗, 1)` goes to an object whose second comma arrow is `C.iso₂⁻¹ ≫ 1 = g⁻¹ = g²` (a reading
without the transport along `C.iso` gives `1`); back, for `C = D = id`, the object
`((∗, ∗, g), (∗, ∗, g), (g, g))` goes to `(∗, ∗, g ≫ m.right) = (∗, ∗, g²)` (a reading that dropped
the comma arrow `m` gives `g`).
See more: Teleman, Five lectures on topological field theory, §3.7 and Example 3.8, pdf p. 16.
Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
theorem whiskerExchangeLeftEquivalence_BG :
    toG ((Groupoid.Correspondence.whiskerExchangeLeftEquivalence (tw 1 g)
        (Groupoid.Correspondence.Hom2.id Ic)).functor.obj ⟨star, star, (1 : G)⟩).right.hom =
        Multiplicative.ofAdd 2 ∧
      toG ((Groupoid.Correspondence.whiskerExchangeLeftEquivalence
        (Groupoid.Correspondence.Hom2.id Ic) (Groupoid.Correspondence.Hom2.id Ic)).inverse.obj
          ⟨⟨star, star, g⟩, ⟨star, star, g⟩, ⟨g, g, rfl⟩⟩).hom = Multiplicative.ofAdd 2 := by
  decide

/-- The comparison `C ×^h D ≃ (X ◁ D) ∘ (C ▷ W')` on `BG`: for `C = id`, `D = tw g 1`, the object
`(∗, ∗, 1)` goes to an object whose second comma arrow is `1 ≫ D.iso₁ = g` (a reading without the
transport along `D.iso` gives `1`); back, for `C = D = id`, the object
`((∗, ∗, 1), (∗, ∗, 1), (g, g))` goes to `(∗, ∗, X.snd n.left⁻¹ ≫ 1) = (∗, ∗, g²)` (a reading
without the inverse gives `g`, one that dropped `n` gives `1`).
See more: Teleman, Five lectures on topological field theory, §3.7 and Example 3.8, pdf p. 16.
Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
theorem whiskerExchangeRightEquivalence_BG :
    toG ((Groupoid.Correspondence.whiskerExchangeRightEquivalence
        (Groupoid.Correspondence.Hom2.id Ic) (tw g 1)).functor.obj
          ⟨star, star, (1 : G)⟩).right.hom = g ∧
      toG ((Groupoid.Correspondence.whiskerExchangeRightEquivalence
        (Groupoid.Correspondence.Hom2.id Ic) (Groupoid.Correspondence.Hom2.id Ic)).inverse.obj
          ⟨⟨star, star, (1 : G)⟩, ⟨star, star, (1 : G)⟩, ⟨g, g, rfl⟩⟩).hom =
        Multiplicative.ofAdd 2 := by
  decide

/-- The interchange law up to the relation, applied on `BG` to the twisted graphs `C = tw g 1`
and `D = tw 1 g`: both `(C ▷ Ic) ∘ (Ic ◁ D)` and `(Ic ◁ D) ∘ (C ▷ Ic)` are equivalent over both
legs to the horizontal composite `C ∗ D`, hence to each other.
See more: Teleman, Five lectures on topological field theory, §3.7 and Example 3.8, pdf p. 16.
Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
theorem interchange_BG :
    ((tw g 1).hcomp (tw 1 g)).EquivOver
        (((tw g 1).whiskerRight Ic).vcomp (Groupoid.Correspondence.Hom2.whiskerLeft Ic (tw 1 g))) ∧
      ((tw g 1).hcomp (tw 1 g)).EquivOver
        ((Groupoid.Correspondence.Hom2.whiskerLeft Ic (tw 1 g)).vcomp ((tw g 1).whiskerRight Ic)) ∧
      (((tw g 1).whiskerRight Ic).vcomp
          (Groupoid.Correspondence.Hom2.whiskerLeft Ic (tw 1 g))).EquivOver
        ((Groupoid.Correspondence.Hom2.whiskerLeft Ic (tw 1 g)).vcomp ((tw g 1).whiskerRight Ic)) :=
  ⟨Groupoid.Correspondence.Hom2.hcomp_equivOver_whiskerRight_vcomp _ _,
    Groupoid.Correspondence.Hom2.hcomp_equivOver_whiskerLeft_vcomp _ _,
    Groupoid.Correspondence.Hom2.equivOver_whisker_exchange _ _⟩

attribute [local instance] FinGroupoid.homCategory

/-- The interchange law in the hom-category `Cor_2(BG, BG)`, applied to the classes of the twisted
graphs `[tw g 1]` and `[tw 1 g]`: `([C] ▷ I) ≫ (I ◁ [D]) = (I ◁ [D]) ≫ ([C] ▷ I)`, and the class of
the horizontal composite `C ∗ D` equals both sides.
See more: Teleman, Five lectures on topological field theory, §3.4 and §3.7, pdf pp. 14, 16.
Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
theorem whisker_exchange_classes_BG :
    (show I.comp I ⟶ I.comp I from Hom2Class.whiskerRight I (Quot.mk _ (twF g 1))) ≫
        (show I.comp I ⟶ I.comp I from Hom2Class.whiskerLeft I (Quot.mk _ (twF 1 g))) =
      (show I.comp I ⟶ I.comp I from Hom2Class.whiskerLeft I (Quot.mk _ (twF 1 g))) ≫
        (show I.comp I ⟶ I.comp I from Hom2Class.whiskerRight I (Quot.mk _ (twF g 1))) ∧
    (show I.comp I ⟶ I.comp I from Quot.mk _ ((twF g 1).hcomp (twF 1 g))) =
      (show I.comp I ⟶ I.comp I from Hom2Class.whiskerRight I (Quot.mk _ (twF g 1))) ≫
        (show I.comp I ⟶ I.comp I from Hom2Class.whiskerLeft I (Quot.mk _ (twF 1 g))) ∧
    (show I.comp I ⟶ I.comp I from Quot.mk _ ((twF g 1).hcomp (twF 1 g))) =
      (show I.comp I ⟶ I.comp I from Hom2Class.whiskerLeft I (Quot.mk _ (twF 1 g))) ≫
        (show I.comp I ⟶ I.comp I from Hom2Class.whiskerRight I (Quot.mk _ (twF g 1))) :=
  ⟨Hom2Class.whisker_exchange _ _, Hom2Class.mk_hcomp_eq_whiskerRight_comp _ _,
    Hom2Class.mk_hcomp_eq_whiskerLeft_comp _ _⟩

/-- The interchange law in `Cor_2(∗, ∗)`, applied to the two-point class on both sides, with the
class of the horizontal composite `two ∗ two` (four objects) equal to both composites.
See more: Teleman, Five lectures on topological field theory, §3.4 and §3.7, pdf pp. 14, 16.
Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
theorem whisker_exchange_classes_pt :
    (show X0.comp X0 ⟶ X0.comp X0 from Hom2Class.whiskerRight X0 (Quot.mk _ finTwo)) ≫
        (show X0.comp X0 ⟶ X0.comp X0 from Hom2Class.whiskerLeft X0 (Quot.mk _ finTwo)) =
      (show X0.comp X0 ⟶ X0.comp X0 from Hom2Class.whiskerLeft X0 (Quot.mk _ finTwo)) ≫
        (show X0.comp X0 ⟶ X0.comp X0 from Hom2Class.whiskerRight X0 (Quot.mk _ finTwo)) ∧
    (show X0.comp X0 ⟶ X0.comp X0 from Quot.mk _ (finTwo.hcomp finTwo)) =
      (show X0.comp X0 ⟶ X0.comp X0 from Hom2Class.whiskerRight X0 (Quot.mk _ finTwo)) ≫
        (show X0.comp X0 ⟶ X0.comp X0 from Hom2Class.whiskerLeft X0 (Quot.mk _ finTwo)) :=
  ⟨Hom2Class.whisker_exchange _ _, Hom2Class.mk_hcomp_eq_whiskerRight_comp _ _⟩

end InterchangeSanity
