import Canon.AlgebraicGeometry.RanSpace.Monoidal
import Canon.CategoryTheory.Presentable.DGCategory.BraidingLaws.Sanity
import Canon.Lemmas.ComplementaryLemmas.NerveMonoidal.Data
import Canon.Lemmas.SSet.NerveAction

/-!
# Tests for monoidal structures on sections over the Ran space

On a nerve a natural isomorphism is the associativity of a structure without unit exactly if it
satisfies the pentagon.  So of the elements of a commutative group only the unit is an associativity
of the multiplication.  A monoidal structure gives one without unit, and a constant product on two
points has an associativity but no unit.

If `union_!` is the identity, the convolution is the external product.  For vector spaces the
exchange of the factors, multiplied by a scalar `c`, is then the braiding of a symmetric structure
if and only if `c = 1`.
-/

namespace SSet.RanMonoidalSanity

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open AdditionalLemmas.NerveAction ComplementaryLemmas ComplementaryLemmas.NerveMonoidal

universe u

section NonUnital

variable {E : Type u} [Category.{u} E] {T : E × E ⥤ E}

/-- **On a nerve** a natural isomorphism `α` from `(x y) z` to `x (y z)` is the associativity of a
structure without unit if and only if it satisfies the pentagon. -/
theorem exists_nerve_iff
    (α : (prod.associativity E E E).inverse ⋙ T.prod (𝟭 E) ⋙ T ≅ (𝟭 E).prod T ⋙ T) :
    (∃ μ : NonUnitalMonoidalData (nerve E), μ.tensor = nerveTwo T ∧
      μ.associator.h = (assocHomotopy α.hom).h) ↔
    ∀ w x y z : E, T.map (Prod.mkHom (α.hom.app (w, x, y)) (𝟙 z)) ≫
      α.hom.app (w, T.obj (x, y), z) ≫ T.map (Prod.mkHom (𝟙 w) (α.hom.app (x, y, z))) =
        α.hom.app (T.obj (w, x), y, z) ≫ α.hom.app (w, x, T.obj (y, z)) := by
  refine Iff.trans ⟨?_, fun h => ?_⟩ (pentagon_iff α.hom α.hom)
  · rintro ⟨⟨t, a, ha, hp⟩, rfl, h⟩
    obtain rfl : a = assocHomotopy α.hom := RelativeMorphism.Homotopy.ext h
    exact hp
  · exact ⟨⟨nerveTwo T, assocHomotopy α.hom, componentwiseInvertible_homotopyOn _ α _ _, h⟩, rfl,
      rfl⟩

/-- An element `a` of a commutative group is an associativity of the multiplication only if it is
the unit. -/
theorem exists_scalar_iff {G : Type} [CommGroup G] (a : G) :
    (∃ μ : NonUnitalMonoidalData (nerve (SingleObj G)), μ.tensor = nerveTwo (mulFunctor G) ∧
      μ.associator.h = (assocHomotopy (scalarAssoc a)).h) ↔ a = 1 := by
  have h (p : SingleObj G × SingleObj G × SingleObj G) : IsIso ((scalarAssoc a).app p) :=
    inferInstanceAs (IsIso (C := SingleObj G) (X := SingleObj.star G) (Y := SingleObj.star G) a)
  have : IsIso (scalarAssoc a) := NatIso.isIso_of_isIso_app _
  refine (exists_nerve_iff (asIso (scalarAssoc a))).trans ⟨fun h => ?_, fun h w x y m => ?_⟩
  · have h' : (1 * a) * a * (a * 1) = a * a := h (SingleObj.star G) (SingleObj.star G)
      (SingleObj.star G) (SingleObj.star G)
    simpa using h'
  · change (1 * a) * a * (a * 1) = a * a
    simp [h]

/-- A monoidal structure gives one without unit. -/
def ofMonoidalData {C : SSet.{u}} (μ : MonoidalData C) : NonUnitalMonoidalData C where
  tensor := μ.tensor
  associator := μ.associator
  invertible := μ.invertible.1
  pentagon := μ.coherent.pentagon

/-- The constant product on two points. -/
def constProduct : Discrete Bool × Discrete Bool ⥤ Discrete Bool :=
  (Functor.const _).obj ⟨false⟩

/-- **Not every structure has a unit**: the constant product on two points is associative, but has
no unit. -/
theorem exists_not_unital : (∃ μ : NonUnitalMonoidalData (nerve (Discrete Bool)),
    μ.tensor = nerveTwo constProduct) ∧
    ¬ ∃ μ : MonoidalData (nerve (Discrete Bool)), μ.tensor = nerveTwo constProduct := by
  constructor
  · obtain ⟨μ, h, -⟩ := (exists_nerve_iff (T := constProduct) (Iso.refl _)).2 fun _ _ _ _ =>
      Subsingleton.elim _ _
    exact ⟨μ, h⟩
  · rintro ⟨⟨t, x, -, l, -, -, -⟩, rfl⟩
    exact Bool.false_ne_true
      (Discrete.eq_of_hom (nerve.homEquiv (l.component (nerveEquiv.symm ⟨true⟩))))

end NonUnital

section Symmetric

/-- The situation in which `union_!` is the identity. -/
noncomputable def identityUnion (C : QCat.{u}) (T : C.obj ⊗ C.obj ⟶ C.obj) : UnionPullPush.{u} where
  sections := C
  pairSections := C
  external := T
  unionPull := 𝟙 C
  unionPush := 𝟙 C
  unionAdj := Bicategory.Adjunction.id C

/-- The infinity-category of vector spaces. -/
abbrev vect : QCat.{1} := ⟨nerve (ModuleCat.{0} ℚ), inferInstance⟩

/-- **For vector spaces** the exchange of the factors of a tensor product, multiplied by `c`, is the
braiding of a symmetric structure if and only if `c = 1`. -/
theorem exists_symmetric_iff (c : ℚ) :
    (∃ S : (identityUnion vect (nerveTensor _)).NonUnitalSymmetricConvolution,
      S.associator.h = (nerveAssociator (ModuleCat.{0} ℚ)).h ∧
        S.braiding.h = (nerveBraiding (c • braidTrans (ModuleCat.{0} ℚ))).h) ↔ c = 1 := by
  refine Iff.trans ⟨?_, fun h => ?_⟩ (BraidingLawsSanity.smul_braidTrans_iff c)
  · rintro ⟨⟨⟨⟨t, a, ha, hp⟩, ht⟩, b, hb, hl⟩, h, h'⟩
    obtain rfl : t = nerveTensor _ := ht.trans (Category.comp_id _)
    obtain rfl : a = nerveAssociator _ := RelativeMorphism.Homotopy.ext h
    obtain rfl : b = nerveBraiding _ := RelativeMorphism.Homotopy.ext h'
    exact hl
  · obtain rfl := (BraidingLawsSanity.smul_braidTrans_iff c).1 h
    exact ⟨{  toNonUnitalMonoidalData := ofMonoidalData (nerveMonoidalData _)
              tensor_eq := (Category.comp_id _).symm
              braiding := nerveBraiding ((1 : ℚ) • braidTrans _)
              braiding_invertible := nerveBraiding_componentwiseInvertible fun a b => by
                rw [one_smul]
                exact inferInstanceAs (IsIso (β_ b a).hom)
              braiding_laws := h }, rfl, rfl⟩

end Symmetric

end SSet.RanMonoidalSanity
