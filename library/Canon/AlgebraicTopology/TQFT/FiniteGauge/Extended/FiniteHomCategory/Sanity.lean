import Canon.AlgebraicTopology.TQFT.FiniteGauge.Extended.FiniteHomCategory

noncomputable section

namespace FinHomCategorySanity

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

/-- The finite 2-morphism `∗ ← {0, 1} → ∗` of `X0` with a two-point discrete apex: over `∗ × ∗`
it has the same legs as the identity 2-morphism.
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

attribute [local instance] FinGroupoid.homCategory

/-- In the hom-category `Cor_2(∗, ∗)`, the classes of the two-point, the empty and the identity
2-morphisms are pairwise distinct, although all three have the same legs to `∗ × ∗`: a reading
that compares only the legs over `Y × Z` would identify them.
See more: Teleman, Five lectures on topological field theory, §3.7, pdf p. 16.
Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
theorem homCategory_classes_distinct :
    (show X0 ⟶ X0 from Quot.mk _ finTwo) ≠ 𝟙 X0 ∧
      (show X0 ⟶ X0 from Quot.mk _ finEmpty) ≠ 𝟙 X0 ∧
      (show X0 ⟶ X0 from Quot.mk _ finEmpty) ≠ Quot.mk _ finTwo := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨e⟩ := (Hom2Class.equivalent_of_mk_eq (C := finTwo) (D := Hom2.id X0) h)
      |>.nonempty_apex_equivalence
    have h1 : e.functor.obj (Discrete.mk true) = e.functor.obj (Discrete.mk false) :=
      Discrete.ext (Subsingleton.elim _ _)
    have h2 := Discrete.eq_of_hom (e.fullyFaithfulFunctor.preimage (eqToHom h1))
    exact Bool.noConfusion h2
  · obtain ⟨e⟩ := (Hom2Class.equivalent_of_mk_eq (C := finEmpty) (D := Hom2.id X0) h)
      |>.nonempty_apex_equivalence
    exact (e.inverse.obj ⟨PUnit.unit⟩).as.elim
  · obtain ⟨e⟩ := (Hom2Class.equivalent_of_mk_eq (C := finEmpty) (D := finTwo) h)
      |>.nonempty_apex_equivalence
    exact (e.inverse.obj (Discrete.mk true)).as.elim

/-- Composition in `Cor_2(∗, ∗)` uses both arguments: the composite of the two-point class with
the empty class, on either side, is not the two-point class (the homotopy fibre product over an
empty apex is empty).
See more: Teleman, Five lectures on topological field theory, §3.7, pdf p. 16.
Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
theorem homCategory_comp_empty :
    (show X0 ⟶ X0 from Quot.mk _ finTwo) ≫ (show X0 ⟶ X0 from Quot.mk _ finEmpty) ≠
        Quot.mk _ finTwo ∧
      (show X0 ⟶ X0 from Quot.mk _ finEmpty) ≫ (show X0 ⟶ X0 from Quot.mk _ finTwo) ≠
        Quot.mk _ finTwo := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨e⟩ := (Hom2Class.equivalent_of_mk_eq (C := finTwo.vcomp finEmpty) (D := finTwo) h)
      |>.nonempty_apex_equivalence
    exact (e.inverse.obj (Discrete.mk true)).right.as.elim
  · obtain ⟨e⟩ := (Hom2Class.equivalent_of_mk_eq (C := finEmpty.vcomp finTwo) (D := finTwo) h)
      |>.nonempty_apex_equivalence
    exact (e.inverse.obj (Discrete.mk true)).left.as.elim

/-- Whiskering on classes of finite 2-morphisms separates the empty and the two-point classes:
`X0 ◁ [empty] ≠ X0 ◁ [two]` and `[empty] ▷ X0 ≠ [two] ▷ X0`.
See more: Teleman, Five lectures on topological field theory, §3.7, pdf p. 16.
Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
theorem hom2Class_whisker_distinct :
    Hom2Class.whiskerLeft X0 (Quot.mk _ finEmpty) ≠
        Hom2Class.whiskerLeft X0 (Quot.mk _ finTwo) ∧
      Hom2Class.whiskerRight X0 (Quot.mk _ finEmpty) ≠
        Hom2Class.whiskerRight X0 (Quot.mk _ finTwo) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨e⟩ := (Hom2Class.equivalent_of_mk_eq (C := Hom2.whiskerLeft X0 finEmpty)
      (D := Hom2.whiskerLeft X0 finTwo) h).nonempty_apex_equivalence
    exact (e.inverse.obj ⟨⟨PUnit.unit⟩, Discrete.mk true, 𝟙 _⟩).right.as.elim
  · obtain ⟨e⟩ := (Hom2Class.equivalent_of_mk_eq (C := finEmpty.whiskerRight X0)
      (D := finTwo.whiskerRight X0) h).nonempty_apex_equivalence
    exact (e.inverse.obj ⟨Discrete.mk true, ⟨PUnit.unit⟩, 𝟙 _⟩).left.as.elim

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

/-- The interval 1-morphism `BG ← BG → BG` of `Cor_2`.
See more: Teleman, Five lectures on topological field theory, §3.5 and §3.7, pdf pp. 15–16.

Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
abbrev I : BGf.Hom BGf := Hom.id BGf

/-- The finite 2-morphism `id_I ∘ id_I : I ⇒ I`: its apex is the homotopy fibre product
`BG ×^h_{BG} BG`, one object `(∗, ∗, a)` for each `a ∈ G`, and its compatibility over `BG × BG`
is the comma arrow on both factors.
See more: Teleman, Five lectures on topological field theory, §3.7 and Example 3.8, pdf p. 16.

Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
def idId : FinGroupoid.Hom2 I I := (Hom2.id I).vcomp (Hom2.id I)

/-- The objects of the apex of `id_I ∘ id_I` are the elements of `G`.
See more: Teleman, Five lectures on topological field theory, §3.7 and Example 3.8, pdf p. 16.

Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
def idIdApexEquiv : idId.apex ≃ G where
  toFun c := c.hom
  invFun a := ⟨SingleObj.star G, SingleObj.star G, a⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The vertical composite `id_I ∘ id_I` on `BG` is a homotopy fibre product: its apex has
`|G| = 3` objects (a strict fibre product would have one), and its compatibility at the object
`(∗, ∗, g)` is `(g, g)`, not the identity.
See more: Teleman, Five lectures on topological field theory, §3.7 and Example 3.8, pdf p. 16.
Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
theorem card_idId_apex : Nat.card idId.apex = 3 ∧
    toG (idId.iso.hom.app (idIdApexEquiv.symm (Multiplicative.ofAdd 1))).1 =
      Multiplicative.ofAdd 1 ∧
    toG (idId.iso.hom.app (idIdApexEquiv.symm (Multiplicative.ofAdd 1))).2 =
      Multiplicative.ofAdd 1 := by
  refine ⟨?_, by decide, by decide⟩
  rw [Nat.card_congr idIdApexEquiv, Nat.card_eq_fintype_card]
  rfl

/-- In `Cor_2(BG, BG)` the class of `id_I ∘ id_I` is the identity arrow of `I`, though its
apex is not even in bijection with that of `id_I` (three objects against one): the hom-category
identifies 2-morphisms up to equivalence of apexes, not up to isomorphism.
See more: Teleman, Five lectures on topological field theory, §3.7 and Example 3.8, pdf p. 16.
Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
theorem homCategory_idId :
    (show I ⟶ I from Quot.mk _ idId) = 𝟙 I ∧ IsEmpty (idId.apex ≃ (Hom2.id I).apex) := by
  refine ⟨Category.id_comp (𝟙 I), ⟨fun e => ?_⟩⟩
  have h1 := (card_idId_apex).1
  rw [Nat.card_congr e] at h1
  have h2 : Nat.card (Hom2.id I).apex = 1 :=
    Nat.card_eq_one_iff_unique.2 ⟨⟨fun _ _ => rfl⟩, ⟨SingleObj.star G⟩⟩
  omega

/-- Left whiskering of a finite 2-morphism on `BG`: `I ◁ id_I` has apex `BG ×^h_{BG} BG` with
`|G| = 3` objects.
See more: Teleman, Five lectures on topological field theory, §3.7 and Example 3.8, pdf p. 16.
Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
theorem card_whiskerLeft_apex : Nat.card (Hom2.whiskerLeft I (Hom2.id I)).apex = 3 := by
  let e : (Hom2.whiskerLeft I (Hom2.id I)).apex ≃ G :=
    { toFun c := c.hom
      invFun a := ⟨SingleObj.star G, SingleObj.star G, a⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  rfl

/-- Right whiskering of a finite 2-morphism on `BG`: `id_I ▷ I` has apex `BG ×^h_{BG} BG` with
`|G| = 3` objects.
See more: Teleman, Five lectures on topological field theory, §3.7 and Example 3.8, pdf p. 16.
Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
theorem card_whiskerRight_apex : Nat.card ((Hom2.id I).whiskerRight I).apex = 3 := by
  let e : ((Hom2.id I).whiskerRight I).apex ≃ G :=
    { toFun c := c.hom
      invFun a := ⟨SingleObj.star G, SingleObj.star G, a⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  rfl

/-- On `BG`, whiskering the identity arrow of `I` by `I`, on either side, is the identity arrow of
`I ∘ I` in `Cor_2(BG, BG)` (the identity laws applied at `BG`).
See more: Teleman, Five lectures on topological field theory, §3.7 and Example 3.8, pdf p. 16.
Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
theorem hom2Class_whisker_id_BG :
    Hom2Class.whiskerLeft I (𝟙 I) = 𝟙 (I.comp I) ∧
      Hom2Class.whiskerRight I (𝟙 I) = 𝟙 (I.comp I) :=
  ⟨Hom2Class.whiskerLeft_id I I, Hom2Class.id_whiskerRight I I⟩

/-- The left and right unitors of `I` on `BG` as finite 2-morphisms have apexes with `|G| = 3`
objects (`BG ×^h_{BG} BG`), and the associator of `I, I, I` one with `|G|² = 9` objects: the
apexes are iterated homotopy fibre products, not strict ones.
See more: Teleman, Five lectures on topological field theory, §3.7 and Example 3.8, pdf p. 16.
Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
theorem card_structural_apex : Nat.card (Hom2.leftUnitor I).apex = 3 ∧
    Nat.card (Hom2.rightUnitor I).apex = 3 ∧ Nat.card (Hom2.associator I I I).apex = 9 := by
  let eL : (Hom2.leftUnitor I).apex ≃ G :=
    { toFun c := c.hom
      invFun a := ⟨SingleObj.star G, SingleObj.star G, a⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  let eR : (Hom2.rightUnitor I).apex ≃ G :=
    { toFun c := c.hom
      invFun a := ⟨SingleObj.star G, SingleObj.star G, a⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  let eA : (Hom2.associator I I I).apex ≃ G × G :=
    { toFun c := (c.left.hom, c.hom)
      invFun a := ⟨⟨SingleObj.star G, SingleObj.star G, a.1⟩, SingleObj.star G, a.2⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.card_congr eL, Nat.card_eq_fintype_card]
    rfl
  · rw [Nat.card_congr eR, Nat.card_eq_fintype_card]
    rfl
  · rw [Nat.card_congr eA, Nat.card_eq_fintype_card]
    rfl

/-- Symmetry of the one-step relation applied on `BG`: `id_I` (apex with one object) is
equivalent over both legs to `id_I ∘ id_I` (apex with three objects), by the inverse of the unit
law's equivalence; and transitivity: `(id_I ∘ id_I) ∘ id_I` is equivalent over both legs to
`id_I`, composing the congruence of the unit law with the unit law.
See more: Teleman, Five lectures on topological field theory, §3.7 and Example 3.8, pdf p. 16.
Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
theorem equivOver_symm_trans_BG :
    (Hom2.id I).toHom2.EquivOver idId.toHom2 ∧
      (idId.vcomp (Hom2.id I)).toHom2.EquivOver (Hom2.id I).toHom2 :=
  ⟨(Groupoid.Correspondence.Hom2.equivOver_id_vcomp (Hom2.id I).toHom2).symm,
    ((Groupoid.Correspondence.Hom2.equivOver_id_vcomp (Hom2.id I).toHom2).vcomp_left
      (Hom2.id I).toHom2).trans (Groupoid.Correspondence.Hom2.equivOver_vcomp_id _)⟩

/-- The generated equivalence relation agrees with the one-step relation, applied on `BG`: since
`id_I ∘ id_I` and `id_I` have the same class in `Cor_2(BG, BG)`, they are equivalent over both
legs in one step; and on the point, the class of the two-point 2-morphism is not that of the
identity because no one-step equivalence exists.
See more: Teleman, Five lectures on topological field theory, §3.7 and Example 3.8, pdf p. 16.
Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
theorem mk_eq_mk_iff_applied :
    idId.toHom2.EquivOver (Hom2.id I).toHom2 ∧
      ¬ finTwo.toHom2.EquivOver (Hom2.id X0).toHom2 := by
  refine ⟨Hom2Class.mk_eq_mk_iff.1 (homCategory_idId).1, fun h => ?_⟩
  exact (homCategory_classes_distinct).1 (Hom2Class.mk_eq_mk_iff.2 h)

/-- Equal classes give equivalent 2-morphisms, applied on `BG`: `id_I ∘ id_I` and `id_I` have
the same class in `Cor_2(BG, BG)`, so their apexes (three objects, one object) are equivalent.
See more: Teleman, Five lectures on topological field theory, §3.7 and Example 3.8, pdf p. 16.
Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
theorem equivalent_of_mk_eq_BG : Nonempty (idId.apex ≌ (Hom2.id I).apex) :=
  (Hom2Class.equivalent_of_mk_eq (homCategory_idId).1).nonempty_apex_equivalence

/-- The generated equivalence relation adds nothing, applied on `BG`: `id_I` is equivalent to
`id_I ∘ id_I` (by symmetry of the generated relation), hence equivalent over both legs in one
step.
See more: Teleman, Five lectures on topological field theory, §3.7 and Example 3.8, pdf p. 16.
Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
theorem equivalent_iff_equivOver_BG :
    (Hom2.id I).toHom2.EquivOver idId.toHom2 :=
  Groupoid.Correspondence.Hom2.equivalent_iff_equivOver.1
    (Relation.EqvGen.symm _ _ (Groupoid.Correspondence.Hom2.equivalent_id_vcomp _))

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

/-- The natural automorphism of the identity functor of `BG` given by an element `a ∈ G`.
See more: Teleman, Five lectures on topological field theory, §3.7, pdf p. 16.

Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
def central (a : G) : 𝟭 BG ≅ 𝟭 BG :=
  NatIso.ofComponents (fun _ => asIso (show _ ⟶ _ from a)) (fun f => @mul_comm G _ a f)

/-- The twisted graph `Ic ← BG → Ic` of `𝟭`, compatible over `BG × BG` by `(a, b)`.
See more: Teleman, Five lectures on topological field theory, §3.7, pdf p. 16.

Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
abbrev tw (a b : G) : Ic.Hom2 Ic :=
  Groupoid.Correspondence.Hom2.ofFunctor (X := Ic) (X' := Ic) (𝟭 BG) (twist a b)

/-- The inverse graph of the twisted graph `tw a b`.
See more: Teleman, Five lectures on topological field theory, §3.7, pdf p. 16.

Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
abbrev twInv (a b : G) : Ic.Hom2 Ic :=
  Groupoid.Correspondence.Hom2.graphInv (X := Ic) (X' := Ic)
    (CategoryTheory.Equivalence.refl (C := BG)) (twist a b)

/-- The compatibility of the graph of `𝟭 ⋙ 𝟭` composed from two twists by `(g, 1)`.
See more: Teleman, Five lectures on topological field theory, §3.7, pdf p. 16.

Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
abbrev twist2 : Ic.toProd ≅ (𝟭 BG ⋙ 𝟭 BG) ⋙ Ic.toProd :=
  twist g 1 ≪≫ Functor.isoWhiskerLeft (𝟭 BG) (twist g 1) ≪≫
    (Functor.associator (𝟭 BG) (𝟭 BG) Ic.toProd).symm

/-- Graphs of isomorphic functors, applied on `BG`: the graph of `𝟭` with compatibility `(g, 1)`
is equivalent to the graph of `𝟭` with compatibility `(g², g)`, through the automorphism of `𝟭`
by `g` (which multiplies both components by `g`).
See more: Teleman, Five lectures on topological field theory, §3.7, pdf p. 16.
Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
theorem ofFunctor_equivOver_twist : (tw g 1).EquivOver (tw (g * g) g) :=
  Groupoid.Correspondence.Hom2.ofFunctor_equivOver _ _ (central g) fun _ => rfl

/-- The graph of the identity is the identity 2-morphism up to the relation, applied on `BG`;
and the composite of two twisted graphs is equivalent to the graph of `𝟭 ⋙ 𝟭` whose
compatibility at `∗` is the product `(g², 1)` of the two twists.
See more: Teleman, Five lectures on topological field theory, §3.7, pdf p. 16.
Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
theorem ofFunctor_id_vcomp_BG :
    (Groupoid.Correspondence.Hom2.ofFunctor (X := Ic) (X' := Ic) (𝟭 BG)
        (Functor.leftUnitor Ic.toProd).symm).EquivOver (Groupoid.Correspondence.Hom2.id Ic) ∧
      ((tw g 1).vcomp (tw g 1)).EquivOver
        (Groupoid.Correspondence.Hom2.ofFunctor (X := Ic) (X' := Ic) (𝟭 BG ⋙ 𝟭 BG) twist2) ∧
      toG (twist2.hom.app (SingleObj.star G)).1 = Multiplicative.ofAdd 2 :=
  ⟨Groupoid.Correspondence.Hom2.ofFunctor_id_equivOver Ic,
    Groupoid.Correspondence.Hom2.ofFunctor_vcomp_equivOver _ _ _ _, by decide⟩

/-- The inverse graph of the twisted graph of `𝟭` (compatibility `(g, 1)`) has compatibility
`(g⁻¹, 1) = (g², 1)` at `∗`: a reading that re-used the compatibility `(g, 1)` unchanged would
give `g` here. Its composites with the twisted graph, on either side, are equivalent to the
identity 2-morphism, and the class of the twisted graph is an isomorphism in `Cor(BG, BG)`.
See more: Teleman, Five lectures on topological field theory, §3.4 and §3.7, pdf pp. 14, 16.
Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
theorem graphInv_twist :
    toG ((twInv g 1).iso.hom.app (SingleObj.star G)).1 = Multiplicative.ofAdd 2 ∧
      toG ((twInv g 1).iso.hom.app (SingleObj.star G)).2 = 1 ∧
      ((tw g 1).vcomp (twInv g 1)).EquivOver (Groupoid.Correspondence.Hom2.id Ic) ∧
      ((twInv g 1).vcomp (tw g 1)).EquivOver (Groupoid.Correspondence.Hom2.id Ic) ∧
      @IsIso _ (Groupoid.Correspondence.homCategory (Y := BG) (Z := BG)) Ic Ic
        (Quot.mk _ (tw g 1)) :=
  ⟨by decide, by decide,
    Groupoid.Correspondence.Hom2.ofFunctor_vcomp_graphInv CategoryTheory.Equivalence.refl _,
    Groupoid.Correspondence.Hom2.graphInv_vcomp_ofFunctor CategoryTheory.Equivalence.refl _,
    Groupoid.Correspondence.Hom2.isIso_ofFunctor CategoryTheory.Equivalence.refl _⟩

/-- The unitors and the associator of `Cor_2`, applied at the interval `I` of `BG`, are
isomorphisms of the hom-categories `Cor_2(BG, BG)` (their apexes have 3, 3 and 9 objects,
`card_structural_apex`, against 1 for the identity).
See more: Teleman, Five lectures on topological field theory, §3.4 and §3.7, pdf pp. 14, 16.
Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
theorem isIso_structural_BG :
    IsIso (show (Hom.id BGf).comp I ⟶ I from Quot.mk _ (Hom2.leftUnitor I)) ∧
      IsIso (show I.comp (Hom.id BGf) ⟶ I from Quot.mk _ (Hom2.rightUnitor I)) ∧
      IsIso (show (I.comp I).comp I ⟶ I.comp (I.comp I) from
        Quot.mk _ (Hom2.associator I I I)) ∧
      IsIso (show (Hom.id BGf).comp I ⟶ I from Quot.mk _ (Hom2.leftUnitor I)) :=
  ⟨isIso_leftUnitor I, isIso_rightUnitor I, isIso_associator I I I,
    Hom2.isIso_mk_of_eq_ofFunctor _
      (Groupoid.Correspondence.leftUnitorEquivalence I.toCorrespondence) _ rfl⟩

/-- The comparison of apexes for left whiskering of a composite, on `BG` (`W = C = C' = id`):
the object `(∗, (∗, ∗, g), 1)` of the apex of `W ◁ (C ∘ C')` goes to an object whose second
comma arrow is `1 ≫ g = g` (the comma arrow `k = g` of `C ∘ C'` is carried along; a reading that
dropped it would give `1`); back, an object with `m = (1, g)` goes to an object whose inner comma
arrow is `m.right = g`, not `m.left = 1`.
See more: Teleman, Five lectures on topological field theory, §3.7 and Example 3.8, pdf p. 16.
Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
theorem whiskerLeftCompEquivalence_BG :
    toG ((Groupoid.Correspondence.whiskerLeftCompEquivalence Ic
        (Groupoid.Correspondence.Hom2.id Ic) (Groupoid.Correspondence.Hom2.id Ic)).functor.obj
          ⟨SingleObj.star G, ⟨SingleObj.star G, SingleObj.star G, g⟩, (1 : G)⟩).right.hom = g ∧
      toG ((Groupoid.Correspondence.whiskerLeftCompEquivalence Ic
        (Groupoid.Correspondence.Hom2.id Ic) (Groupoid.Correspondence.Hom2.id Ic)).inverse.obj
          ⟨⟨SingleObj.star G, SingleObj.star G, (1 : G)⟩, ⟨SingleObj.star G, SingleObj.star G, g⟩,
            ⟨(1 : G), g, rfl⟩⟩).right.hom = g := by
  decide

/-- The comparison of apexes for right whiskering of a composite, on `BG` (`C = C' = W = id`):
the object `((∗, ∗, g), ∗, 1)` of the apex of `(C ∘ C') ▷ W` goes to an object whose second comma
arrow is `g⁻¹ = g²` (the comma arrow `k = g` is undone; a reading without the inverse would give
`g`).
See more: Teleman, Five lectures on topological field theory, §3.7 and Example 3.8, pdf p. 16.
Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
theorem whiskerRightCompEquivalence_BG :
    toG ((Groupoid.Correspondence.whiskerRightCompEquivalence
        (Groupoid.Correspondence.Hom2.id Ic) (Groupoid.Correspondence.Hom2.id Ic) Ic).functor.obj
          ⟨⟨SingleObj.star G, SingleObj.star G, g⟩, SingleObj.star G, (1 : G)⟩).right.hom =
      Multiplicative.ofAdd 2 := by
  decide

/-- Whiskering of composites up to the relation, applied on `BG` to the twisted graphs:
`Ic ◁ (tw g 1 ∘ tw g 1)` is equivalent to `(Ic ◁ tw g 1) ∘ (Ic ◁ tw g 1)`, and mirror; on classes
of finite 2-morphisms, whiskering by `I` preserves the composite `[idId] ≫ [idId]`.
See more: Teleman, Five lectures on topological field theory, §3.7 and Example 3.8, pdf p. 16.
Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
theorem whisker_vcomp_BG :
    (Groupoid.Correspondence.Hom2.whiskerLeft Ic ((tw g 1).vcomp (tw g 1))).EquivOver
        ((Groupoid.Correspondence.Hom2.whiskerLeft Ic (tw g 1)).vcomp
          (Groupoid.Correspondence.Hom2.whiskerLeft Ic (tw g 1))) ∧
      (((tw g 1).vcomp (tw g 1)).whiskerRight Ic).EquivOver
        (((tw g 1).whiskerRight Ic).vcomp ((tw g 1).whiskerRight Ic)) ∧
      (show I.comp I ⟶ I.comp I from
          Hom2Class.whiskerLeft I ((show I ⟶ I from Quot.mk _ idId) ≫ Quot.mk _ idId)) =
        (show I.comp I ⟶ I.comp I from Hom2Class.whiskerLeft I (Quot.mk _ idId)) ≫
          (show I.comp I ⟶ I.comp I from Hom2Class.whiskerLeft I (Quot.mk _ idId)) ∧
      (show I.comp I ⟶ I.comp I from
          Hom2Class.whiskerRight I ((show I ⟶ I from Quot.mk _ idId) ≫ Quot.mk _ idId)) =
        (show I.comp I ⟶ I.comp I from Hom2Class.whiskerRight I (Quot.mk _ idId)) ≫
          (show I.comp I ⟶ I.comp I from Hom2Class.whiskerRight I (Quot.mk _ idId)) :=
  ⟨Groupoid.Correspondence.Hom2.equivOver_whiskerLeft_vcomp _ _ _,
    Groupoid.Correspondence.Hom2.equivOver_vcomp_whiskerRight _ _ _,
    Hom2Class.whiskerLeft_comp _ _ _, Hom2Class.comp_whiskerRight _ _ _⟩

/-- The functor `∗ → BG` of Example 3.8.
See more: Teleman, Five lectures on topological field theory, Example 3.8, pdf p. 16.

Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
abbrev ptToBG : P ⥤ BG := (Functor.const P).obj (SingleObj.star G)

/-- Example 3.8: the homotopy fibre product `∗ ×^h_{BG} ∗` is a finite groupoid
(`Groupoid.IsFinite.comma` applied at `∗ → BG ← ∗`), with one object for each element of `G`.
See more: Teleman, Five lectures on topological field theory, Example 3.8, pdf p. 16.
Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
theorem example_3_8 :
    Groupoid.IsFinite (Comma ptToBG ptToBG) ∧ Nat.card (Comma ptToBG ptToBG) = 3 := by
  refine ⟨Groupoid.IsFinite.comma _ _, ?_⟩
  let e : Comma ptToBG ptToBG ≃ G :=
    { toFun c := c.hom
      invFun a := ⟨⟨PUnit.unit⟩, ⟨PUnit.unit⟩, a⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  rfl

end FinHomCategorySanity
