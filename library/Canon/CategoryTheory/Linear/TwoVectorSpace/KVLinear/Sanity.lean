import Canon.CategoryTheory.Linear.TwoVectorSpace.KVLinear
import Canon.CategoryTheory.Linear.TwoVectorSpace.KapranovVoevodsky
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Field.Rat

open CategoryTheory

universe u

namespace KV2Vect.LinearSanity

variable {k : Type u} [Field k]

/-- Agreement: on the dual `X ⟶ 1` the new additive structure is the existing
`KV2Vect.preadditiveDual`, definitionally. -/
theorem homPreadditive_eq_preadditiveDual (X : KV2Vect k) :
    KV2Vect.homPreadditive X ⟨1⟩ = KV2Vect.preadditiveDual X := rfl

/-- Agreement: on the dual `X ⟶ 1` the new `k`-linear structure is the existing
`KV2Vect.linearDual`, definitionally. -/
theorem homLinear_eq_linearDual (X : KV2Vect k) :
    KV2Vect.homLinear X ⟨1⟩ = KV2Vect.linearDual X := rfl

/-- The sum of two 2-morphisms is computed componentwise. -/
theorem add_app {X Y : KV2Vect k} {F G : X ⟶ Y} (η θ : F ⟶ G) (M : X.Carrier) :
    NatTrans.app (F := F.functor) (G := G.functor) (η + θ) M =
      NatTrans.app (F := F.functor) (G := G.functor) η M +
        NatTrans.app (F := F.functor) (G := G.functor) θ M := rfl

/-- The scalar multiple of a 2-morphism is computed componentwise. -/
theorem smul_app {X Y : KV2Vect k} {F G : X ⟶ Y} (r : k) (η : F ⟶ G) (M : X.Carrier) :
    NatTrans.app (F := F.functor) (G := G.functor) (r • η) M =
      r • NatTrans.app (F := F.functor) (G := G.functor) η M := rfl

/-- The zero 2-morphism has zero components. -/
theorem zero_app {X Y : KV2Vect k} (F G : X ⟶ Y) (M : X.Carrier) :
    NatTrans.app (F := F.functor) (G := G.functor) (0 : F ⟶ G) M = 0 := rfl

/-- The object `2` of `Vect₂` over `ℚ` (the 2-vector space `Vect²`). -/
def two : KV2Vect ℚ := ⟨2⟩

/-- A module over `ℚ²` whose identity is zero is a subsingleton. -/
theorem subsingleton_of_id_eq_zero {M : two.Carrier} (h : 𝟙 M = 0) : Subsingleton M :=
  ModuleCat.isZero_iff_subsingleton.1
    ((forget₂ (FGModuleCat.{0} (Fin 2 → ℚ)) (ModuleCat.{0} (Fin 2 → ℚ))).map_isZero
      ((Limits.IsZero.iff_id_eq_zero M).2 h))

/-- Non-degeneracy: on the object `2` over `ℚ` the identity 2-morphism of the identity
1-morphism is not the zero 2-morphism (its component at the regular module `ℚ²` is the identity
of a nonzero module). So `𝟙 2` is not a zero 1-morphism and `2` is not a zero object. -/
theorem id_id_two_ne_zero : (𝟙 (𝟙 two) : (𝟙 two : two ⟶ two) ⟶ 𝟙 two) ≠ 0 := by
  intro h
  have h2 : 𝟙 two.regular = 0 :=
    congrArg (fun η : (𝟙 two : two ⟶ two) ⟶ 𝟙 two =>
      NatTrans.app (F := (𝟙 two : two ⟶ two).functor) (G := (𝟙 two : two ⟶ two).functor) η
        two.regular) h
  exact not_subsingleton (Fin 2 → ℚ) (subsingleton_of_id_eq_zero h2)

/-- Non-degeneracy of the sum: the identity 2-morphism of `𝟙 2` plus itself is not itself. -/
theorem id_add_id_two_ne_id :
    (𝟙 (𝟙 two) + 𝟙 (𝟙 two) : (𝟙 two : two ⟶ two) ⟶ 𝟙 two) ≠ 𝟙 (𝟙 two) := fun h =>
  id_id_two_ne_zero (add_left_cancel (h.trans (add_zero _).symm))

/-- Non-degeneracy of the scalar action: scaling the identity 2-morphism of `𝟙 2` by `2 : ℚ`
does not give it back. -/
theorem two_smul_id_two_ne_id :
    ((2 : ℚ) • 𝟙 (𝟙 two) : (𝟙 two : two ⟶ two) ⟶ 𝟙 two) ≠ 𝟙 (𝟙 two) := fun h =>
  id_add_id_two_ne_id ((two_smul ℚ _).symm.trans h)

/-- The instances are present on a hom-category with different source and target, not a dual:
2-morphisms between 1-morphisms `1 ⟶ 2` over `ℚ` add commutatively, and scaling distributes. -/
theorem add_comm_one_two {F G : (⟨1⟩ : KV2Vect ℚ) ⟶ ⟨2⟩} (η θ : F ⟶ G) (r : ℚ) :
    η + θ = θ + η ∧ r • (η + θ) = r • η + r • θ :=
  ⟨add_comm η θ, smul_add r η θ⟩

/-- Composition of 2-morphisms is bilinear on a hom-category `1 ⟶ 2` (read from the instance). -/
theorem add_comp_one_two {F G H : (⟨1⟩ : KV2Vect ℚ) ⟶ ⟨2⟩} (η θ : F ⟶ G) (ζ : G ⟶ H) (r : ℚ) :
    (η + θ) ≫ ζ = η ≫ ζ + θ ≫ ζ ∧ (r • η) ≫ ζ = r • (η ≫ ζ) :=
  ⟨Preadditive.add_comp _ _ _ η θ ζ, Linear.smul_comp _ _ _ r η ζ⟩

end KV2Vect.LinearSanity

#print axioms KV2Vect.LinearSanity.homPreadditive_eq_preadditiveDual
#print axioms KV2Vect.LinearSanity.homLinear_eq_linearDual
#print axioms KV2Vect.LinearSanity.add_app
#print axioms KV2Vect.LinearSanity.smul_app
#print axioms KV2Vect.LinearSanity.id_id_two_ne_zero
#print axioms KV2Vect.LinearSanity.id_add_id_two_ne_id
#print axioms KV2Vect.LinearSanity.two_smul_id_two_ne_id
#print axioms KV2Vect.LinearSanity.add_comm_one_two
#print axioms KV2Vect.LinearSanity.add_comp_one_two

