import Canon.AlgebraicTopology.TQFT.FiniteGauge.Extended.HomCategory

noncomputable section

namespace Hom2EquivalenceSanity

open CategoryTheory CategoryTheory.Groupoid CategoryTheory.Groupoid.Correspondence

/-- The point groupoid, one object and only its identity arrow.
See more: Teleman, Five lectures on topological field theory, Example 3.8, pdf p. 16.

Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
abbrev P : Type := Discrete PUnit.{1}

/-- The identity correspondence `∗ ← ∗ → ∗` of the point.
See more: Teleman, Five lectures on topological field theory, §3.7 and Example 3.8, pdf p. 16.

Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
abbrev X0 : Correspondence.{0} P P := Correspondence.id P

/-- The 2-morphism `∗ ← ∅ → ∗` of `X0` with empty apex.
See more: Teleman, Five lectures on topological field theory, §3.7, pdf p. 16.

Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
def emptyHom2 : X0.Hom2 X0 where
  apex := Discrete PEmpty.{1}
  fst := (Functor.const _).obj ⟨PUnit.unit⟩
  snd := (Functor.const _).obj ⟨PUnit.unit⟩
  iso := Iso.refl _

/-- The 2-morphism `∗ ← {0, 1} → ∗` of `X0` with a two-point discrete apex: over `∗ × ∗` it has
the same legs as the identity 2-morphism.
See more: Teleman, Five lectures on topological field theory, §3.7, pdf p. 16.

Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
def twoHom2 : X0.Hom2 X0 where
  apex := Discrete Bool
  fst := (Functor.const _).obj ⟨PUnit.unit⟩
  snd := (Functor.const _).obj ⟨PUnit.unit⟩
  iso := Iso.refl _

/-- Non-example: the 2-morphism with empty apex is not equivalent to the identity 2-morphism.
See more: Teleman, Five lectures on topological field theory, §3.7, pdf p. 16.
Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
theorem not_equivalent_empty_id : ¬ emptyHom2.Equivalent (Hom2.id X0) := by
  intro h
  obtain ⟨e⟩ := h.nonempty_apex_equivalence
  exact (e.inverse.obj ⟨PUnit.unit⟩).as.elim

/-- Non-example: the 2-morphism with two-point apex is not equivalent to the identity, although
both have constant legs to the point; a reading that compares only the legs over `Y × Z` would
identify them.
See more: Teleman, Five lectures on topological field theory, §3.7, pdf p. 16.
Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
theorem not_equivalent_two_id : ¬ twoHom2.Equivalent (Hom2.id X0) := by
  intro h
  obtain ⟨e⟩ := h.nonempty_apex_equivalence
  have h1 : e.functor.obj (Discrete.mk true) = e.functor.obj (Discrete.mk false) :=
    Discrete.ext (Subsingleton.elim _ _)
  have h2 := Discrete.eq_of_hom (e.fullyFaithfulFunctor.preimage (eqToHom h1))
  exact Bool.noConfusion h2

attribute [local instance] homCategory

/-- In the hom-category of the point, the class of the two-point 2-morphism is not the identity
arrow, and the class of the empty 2-morphism is neither.
See more: Teleman, Five lectures on topological field theory, §3.7, pdf p. 16.
Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
theorem homCategory_classes_distinct :
    (show X0 ⟶ X0 from Quot.mk _ twoHom2) ≠ 𝟙 X0 ∧
      (show X0 ⟶ X0 from Quot.mk _ emptyHom2) ≠ 𝟙 X0 ∧
      (show X0 ⟶ X0 from Quot.mk _ emptyHom2) ≠ Quot.mk _ twoHom2 := by
  refine ⟨fun h => not_equivalent_two_id (Hom2Class.mk_eq_mk_iff.1 h),
    fun h => not_equivalent_empty_id (Hom2Class.mk_eq_mk_iff.1 h), fun h => ?_⟩
  obtain ⟨e⟩ := (Hom2Class.mk_eq_mk_iff.1 h).nonempty_apex_equivalence
  exact (e.inverse.obj (Discrete.mk true)).as.elim

/-- Composition in the hom-category uses both arguments: composing the two-point 2-morphism with
the empty one, on either side, gives a class other than that of the two-point 2-morphism (the
composite has empty apex).
See more: Teleman, Five lectures on topological field theory, §3.7, pdf p. 16.
Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
theorem homCategory_comp_empty :
    (show X0 ⟶ X0 from Quot.mk _ twoHom2) ≫ (show X0 ⟶ X0 from Quot.mk _ emptyHom2) ≠
        Quot.mk _ twoHom2 ∧
      (show X0 ⟶ X0 from Quot.mk _ emptyHom2) ≫ (show X0 ⟶ X0 from Quot.mk _ twoHom2) ≠
        Quot.mk _ twoHom2 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨e⟩ := (Hom2Class.mk_eq_mk_iff (C := twoHom2.vcomp emptyHom2) (D := twoHom2)).1 h
      |>.nonempty_apex_equivalence
    exact (e.inverse.obj (Discrete.mk true)).right.as.elim
  · obtain ⟨e⟩ := (Hom2Class.mk_eq_mk_iff (C := emptyHom2.vcomp twoHom2) (D := twoHom2)).1 h
      |>.nonempty_apex_equivalence
    exact (e.inverse.obj (Discrete.mk true)).left.as.elim

/-- Whiskering on classes separates the classes of the empty and the two-point 2-morphisms:
`X0 ◁ [empty] ≠ X0 ◁ [two]` and `[empty] ▷ X0 ≠ [two] ▷ X0` (the whiskered empty 2-morphism has
empty apex, the whiskered two-point one does not).
See more: Teleman, Five lectures on topological field theory, §3.7, pdf p. 16.
Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
theorem hom2Class_whisker_distinct :
    Hom2Class.whiskerLeft X0 (Quot.mk _ emptyHom2) ≠
        Hom2Class.whiskerLeft X0 (Quot.mk _ twoHom2) ∧
      Hom2Class.whiskerRight X0 (Quot.mk _ emptyHom2) ≠
        Hom2Class.whiskerRight X0 (Quot.mk _ twoHom2) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨e⟩ := (Hom2Class.mk_eq_mk_iff (C := Hom2.whiskerLeft X0 emptyHom2)
      (D := Hom2.whiskerLeft X0 twoHom2)).1 h |>.nonempty_apex_equivalence
    exact (e.inverse.obj ⟨⟨PUnit.unit⟩, Discrete.mk true, 𝟙 _⟩).right.as.elim
  · obtain ⟨e⟩ := (Hom2Class.mk_eq_mk_iff (C := emptyHom2.whiskerRight X0)
      (D := twoHom2.whiskerRight X0)).1 h |>.nonempty_apex_equivalence
    exact (e.inverse.obj ⟨Discrete.mk true, ⟨PUnit.unit⟩, 𝟙 _⟩).left.as.elim

/-- The cyclic group of order three, written multiplicatively.
See more: Teleman, Five lectures on topological field theory, Example 3.8, pdf p. 16.

Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
abbrev G : Type := Multiplicative (ZMod 3)

/-- The classifying groupoid `BG`, one object with automorphism group `G`.
See more: Teleman, Five lectures on topological field theory, Example 3.8, pdf p. 16.

Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
abbrev BG : Type := SingleObj G

/-- The interval correspondence `BG ← BG → BG`.
See more: Teleman, Five lectures on topological field theory, §3.5 and §3.7, pdf pp. 15–16.

Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
abbrev I : Correspondence.{0} BG BG := Correspondence.id BG

/-- The object `(∗, ∗, a)` of the apex of `id_I ∘ id_I` for an element `a` of `G`.
See more: Teleman, Five lectures on topological field theory, §3.7, pdf p. 16.

Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
def obj (a : G) : ((Hom2.id I).vcomp (Hom2.id I)).apex :=
  ⟨SingleObj.star G, SingleObj.star G, a⟩

/-- `id_I ∘ id_I` is equivalent over both legs to `id_I` (left unit law at `id_I`).
See more: Teleman, Five lectures on topological field theory, §3.7, pdf p. 16.
Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
theorem equivOver_id_vcomp_id : ((Hom2.id I).vcomp (Hom2.id I)).EquivOver (Hom2.id I) :=
  Hom2.equivOver_id_vcomp _

/-- `id_I ∘ id_I` is equivalent to `id_I` (right unit law at `id_I`), and the relation is
symmetric: `id_I` is equivalent to `id_I ∘ id_I`.
See more: Teleman, Five lectures on topological field theory, §3.7, pdf p. 16.
Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
theorem equivalent_id_vcomp_id :
    ((Hom2.id I).vcomp (Hom2.id I)).Equivalent (Hom2.id I) ∧
      (Hom2.id I).Equivalent ((Hom2.id I).vcomp (Hom2.id I)) :=
  ⟨Hom2.equivalent_vcomp_id _, (Hom2.equivalent_equivalence I I).symm (Hom2.equivalent_id_vcomp _)⟩

/-- In the hom-category of `BG`, the class of `id_I ∘ id_I` is the identity arrow of `I`, and the
identity arrow is idempotent.
See more: Teleman, Five lectures on topological field theory, §3.7 and Example 3.8, pdf p. 16.
Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
theorem homCategory_id_vcomp_id :
    (show I ⟶ I from Quot.mk _ ((Hom2.id I).vcomp (Hom2.id I))) = 𝟙 I ∧ 𝟙 I ≫ 𝟙 I = 𝟙 I :=
  ⟨Hom2Class.mk_eq_mk_iff.2 (Hom2.equivalent_id_vcomp _), Category.id_comp _⟩

/-- Associativity up to the relation on `BG`: `(id ∘ id) ∘ id` is equivalent over both legs to
`id ∘ (id ∘ id)`, whose apexes have one object for each pair of elements of `G`.
See more: Teleman, Five lectures on topological field theory, §3.7 and Example 3.8, pdf p. 16.
Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
theorem equivOver_assoc_BG :
    (((Hom2.id I).vcomp (Hom2.id I)).vcomp (Hom2.id I)).EquivOver
      ((Hom2.id I).vcomp ((Hom2.id I).vcomp (Hom2.id I))) :=
  Hom2.equivOver_vcomp_assoc _ _ _

/-- The equivalence of the unit law is not an isomorphism of apexes: no functor from the apex of
`id_I ∘ id_I` to `BG` is injective on objects, since `(∗, ∗, 1)` and `(∗, ∗, g)` are distinct.
A reading of the relation as isomorphism of apexes would fail the unit law here.
See more: Teleman, Five lectures on topological field theory, §3.7 and Example 3.8, pdf p. 16.
Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
theorem vcomp_apex_not_iso (F : ((Hom2.id I).vcomp (Hom2.id I)).apex ⥤ BG) :
    ¬ Function.Injective F.obj := by
  intro hF
  have h := hF (a₁ := obj 1) (a₂ := obj (Multiplicative.ofAdd 1)) (Subsingleton.elim _ _)
  have h' := congrArg (fun c : ((Hom2.id I).vcomp (Hom2.id I)).apex => (c.hom : G)) h
  change (1 : G) = Multiplicative.ofAdd 1 at h'
  exact absurd h' (by decide)

/-- An arrow of `BG` read as the group element that it is.
See more: Teleman, Five lectures on topological field theory, Example 3.8, pdf p. 16.

Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
def toG (f : SingleObj.star G ⟶ SingleObj.star G) : G := f

/-- The generator `g` of `G`, an arrow of `BG`.
See more: Teleman, Five lectures on topological field theory, Example 3.8, pdf p. 16.

Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
def g : SingleObj.star G ⟶ SingleObj.star G := Multiplicative.ofAdd (1 : ZMod 3)

/-- The object `(∗, ∗, g)` of the apex of `id ∘ I`.
See more: Teleman, Five lectures on topological field theory, §3.7, pdf p. 16.

Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
def cL : ((Correspondence.id BG).comp I).apex := ⟨SingleObj.star G, SingleObj.star G, g⟩

/-- The object `(∗, ∗, g)` of the apex of `I ∘ id`.
See more: Teleman, Five lectures on topological field theory, §3.7, pdf p. 16.

Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
def cR : (I.comp (Correspondence.id BG)).apex := ⟨SingleObj.star G, SingleObj.star G, g⟩

/-- Left whiskering by `I` of the left unitor of `I` (whose compatibility at `(∗, ∗, g)` is
`(g, 1)`): at `(∗, (∗, ∗, g), 1)` the target leg transports the comma arrow `1` along the first
component `g` (not its inverse `g²`), and the compatibility is the identity on the first factor.
See more: Teleman, Five lectures on topological field theory, §3.7 and Example 3.8, pdf p. 16.
Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
theorem whiskerLeft_leftUnitor :
    toG ((Hom2.whiskerLeft I (leftUnitor I)).snd.obj ⟨SingleObj.star G, cL, 𝟙 _⟩).hom =
        Multiplicative.ofAdd 1 ∧
      toG ((Hom2.whiskerLeft I (leftUnitor I)).fst.obj ⟨SingleObj.star G, cL, 𝟙 _⟩).hom = 1 ∧
      toG ((Hom2.whiskerLeft I (leftUnitor I)).iso.hom.app
        ⟨SingleObj.star G, cL, 𝟙 _⟩).1 = 1 := by
  decide

/-- Left whiskering by `I` of the right unitor of `I` (compatibility `(1, g²)` at `(∗, ∗, g)`):
the compatibility of the whiskered 2-morphism carries the second component `g²` of `C.iso`.
See more: Teleman, Five lectures on topological field theory, §3.7 and Example 3.8, pdf p. 16.
Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
theorem whiskerLeft_rightUnitor_iso :
    toG ((Hom2.whiskerLeft I (rightUnitor I)).iso.hom.app
        ⟨SingleObj.star G, cR, 𝟙 _⟩).2 = Multiplicative.ofAdd 2 := by
  decide

/-- Right whiskering by `I` of the right unitor of `I` (compatibility `(1, g²)` at `(∗, ∗, g)`):
at `((∗, ∗, g), ∗, 1)` the target leg transports the comma arrow along the inverse `g` of the
second component `g²`; the source leg keeps the comma arrow; the compatibility on the first
factor `Y` is the first component `1` of `C.iso`.
See more: Teleman, Five lectures on topological field theory, §3.7 and Example 3.8, pdf p. 16.
Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
theorem whiskerRight_rightUnitor :
    toG ((Hom2.whiskerRight (rightUnitor I) I).snd.obj ⟨cR, SingleObj.star G, 𝟙 _⟩).hom =
        Multiplicative.ofAdd 1 ∧
      toG ((Hom2.whiskerRight (rightUnitor I) I).fst.obj ⟨cR, SingleObj.star G, g⟩).hom =
        Multiplicative.ofAdd 1 ∧
      toG ((Hom2.whiskerRight (rightUnitor I) I).iso.hom.app
        ⟨cR, SingleObj.star G, 𝟙 _⟩).1 = 1 := by
  decide

/-- Right whiskering by `I` of the left unitor of `I` (compatibility `(g, 1)` at `(∗, ∗, g)`): the
compatibility on the first factor `Y` is `g`, and on the second factor `V` the identity.
See more: Teleman, Five lectures on topological field theory, §3.7 and Example 3.8, pdf p. 16.
Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
theorem whiskerRight_leftUnitor_iso :
    toG ((Hom2.whiskerRight (leftUnitor I) I).iso.hom.app
        ⟨cL, SingleObj.star G, 𝟙 _⟩).1 = Multiplicative.ofAdd 1 ∧
      toG ((Hom2.whiskerRight (leftUnitor I) I).iso.hom.app
        ⟨cL, SingleObj.star G, 𝟙 _⟩).2 = 1 := by
  decide

/-- `BG` is a finite groupoid.
See more: Teleman, Five lectures on topological field theory, Example 3.8, pdf p. 16.

Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
instance isFinite_BG : IsFinite BG :=
  ⟨inferInstanceAs (Finite Unit), fun _ _ => inferInstanceAs (Finite G)⟩

/-- `BG` as an object of `Cor_2`.
See more: Teleman, Five lectures on topological field theory, Example 3.8, pdf p. 16.

Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
abbrev BGf : FinGroupoid.{0} := ⟨BG⟩

/-- Over the identity 1-morphism of `BG` in `Cor_2`, `id ∘ id` has finite apex.
See more: Teleman, Five lectures on topological field theory, §3.7, pdf pp. 15–16.
Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
theorem isFinite_vcomp_BG :
    IsFinite ((Hom2.id (FinGroupoid.Hom.id BGf).toCorrespondence).vcomp
      (Hom2.id (FinGroupoid.Hom.id BGf).toCorrespondence)).apex :=
  haveI : IsFinite (Hom2.id (FinGroupoid.Hom.id BGf).toCorrespondence).apex :=
    inferInstanceAs (IsFinite BG)
  FinGroupoid.Hom.isFinite_vcomp_apex _ _

/-- On `BG`, whiskering the identity arrow of `I` by `I`, on either side, gives the identity arrow
of `I ∘ I` in the hom-category (the 2-morphisms are not syntactically the same).
See more: Teleman, Five lectures on topological field theory, §3.7 and Example 3.8, pdf p. 16.
Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
theorem hom2Class_whisker_id :
    Hom2Class.whiskerLeft I (show I ⟶ I from Quot.mk _ (Hom2.id I)) = 𝟙 (I.comp I) ∧
      Hom2Class.whiskerRight I (show I ⟶ I from Quot.mk _ (Hom2.id I)) = 𝟙 (I.comp I) :=
  ⟨Quot.sound (Hom2.equivOver_whiskerLeft_id I I), Quot.sound (Hom2.equivOver_id_whiskerRight I I)⟩

end Hom2EquivalenceSanity
