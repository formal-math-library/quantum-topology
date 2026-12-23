/-
Tests for the tautological functor.
-/
import Canon.BarNatan.TautologicalFunctor
import Canon.BarNatan.Cob3.Sanity
import Canon.Lemmas.BarNatan.Cob3Relations

/-!
# Tests for the tautological functor

The value of `F_O` on an object `O'` is the group `Mor(O, O')`, and `F_O` of a morphism composes
with it.  Forgetting the module structure gives the functor represented by `O`.  The functor is
additive, it tells apart the morphisms out of `O`, and `O` is determined by `F_O` up to
isomorphism.  The local relations hold after `F_O`: a cobordism with a closed sphere acts by
zero, a closed torus acts as a factor of two, and the four-tube relation holds.  For the empty
smoothing the group `F_∅(∅)` is not zero, and the torus acts on it as twice the identity, which
is neither zero nor the identity.
-/

namespace BarNatan

namespace TautologicalFunctorSanity

open CategoryTheory Cob3Sanity

variable {k : ℕ}

/-! ### Values on objects and morphisms -/

/-- The value of `F_O` on an object `O'` is the group `Mor(O, O')`. -/
theorem tautologicalFunctor_obj (X Y : Cob3l k) :
    (tautologicalFunctor X).obj Y = ModuleCat.of ℤ (X ⟶ Y) :=
  rfl

/-- `F_O` of a morphism `F` sends `G` to `G` followed by `F`. -/
theorem tautologicalFunctor_map_apply (X : Cob3l k) {Y Z : Cob3l k} (f : Y ⟶ Z) (g : X ⟶ Y) :
    ((tautologicalFunctor X).map f).hom g = g ≫ f :=
  rfl

/-- `F_O` of an identity is the identity map, and `F_O` of a composite applies the two maps one
after the other. -/
theorem tautologicalFunctor_map_comp_apply (X : Cob3l k) {Y Z W : Cob3l k} (f : Y ⟶ Z)
    (f' : Z ⟶ W) (g : X ⟶ Y) :
    ((tautologicalFunctor X).map (𝟙 Y)).hom g = g ∧
      ((tautologicalFunctor X).map (f ≫ f')).hom g =
        ((tautologicalFunctor X).map f').hom (((tautologicalFunctor X).map f).hom g) := by
  constructor
  · rw [CategoryTheory.Functor.map_id]
    rfl
  · rw [Functor.map_comp]
    rfl

/-! ### The link with the functors represented by an object -/

/-- Forgetting the module structure gives the functor represented by the object. -/
theorem tautologicalFunctor_comp_forget (X : Cob3l k) :
    tautologicalFunctor X ⋙ forget (ModuleCat ℤ) = coyoneda.obj (Opposite.op X) :=
  rfl

/-- Forgetting the action of the integers gives the additive functor represented by the
object. -/
theorem tautologicalFunctor_comp_forget₂ (X : Cob3l k) :
    tautologicalFunctor X ⋙ forget₂ (ModuleCat ℤ) AddCommGrpCat =
      preadditiveCoyoneda.obj (Opposite.op X) :=
  rfl

/-- The object is determined by its tautological functor up to isomorphism. -/
theorem nonempty_iso_iff (X Y : Cob3l k) :
    Nonempty (tautologicalFunctor X ≅ tautologicalFunctor Y) ↔ Nonempty (X ≅ Y) := by
  constructor
  · rintro ⟨e⟩
    exact ⟨(((linearCoyoneda ℤ (Cob3l k)).preimageIso e).unop).symm⟩
  · rintro ⟨e⟩
    exact ⟨(linearCoyoneda ℤ (Cob3l k)).mapIso e.symm.op⟩

/-! ### Additivity and faithfulness on the morphisms out of the object -/

/-- `F_O` is additive. -/
instance tautologicalFunctor_additive (X : Cob3l k) : (tautologicalFunctor X).Additive :=
  inferInstanceAs ((linearCoyoneda ℤ (Cob3l k)).obj (Opposite.op X)).Additive

/-- `F_O` of a sum is the sum of the two homomorphisms. -/
theorem tautologicalFunctor_map_add (X : Cob3l k) {Y Z : Cob3l k} (f f' : Y ⟶ Z) :
    (tautologicalFunctor X).map (f + f') =
      (tautologicalFunctor X).map f + (tautologicalFunctor X).map f' :=
  Functor.map_add _

/-- `F_O` tells apart the morphisms out of `O`: it sends the identity of `O` to the morphism
itself. -/
theorem tautologicalFunctor_map_injective (X Y : Cob3l k) :
    Function.Injective fun f : X ⟶ Y => (tautologicalFunctor X).map f := by
  intro f f' h
  have h₁ : ((tautologicalFunctor X).map f).hom (𝟙 X) =
      ((tautologicalFunctor X).map f').hom (𝟙 X) := by
    rw [show (tautologicalFunctor X).map f = (tautologicalFunctor X).map f' from h]
  rwa [tautologicalFunctor_map_apply, tautologicalFunctor_map_apply, Category.id_comp,
    Category.id_comp] at h₁

/-! ### The local relations -/

/-- The relation `S`: a cobordism with a closed sphere among its components acts by zero. -/
theorem tautologicalFunctor_map_sphere (X : Cob3l k) {O O' : Smoothing k} (C : Cobordism O O')
    (h : 0 ∈ C.closed) : (tautologicalFunctor X).map (Cob3l.homMk C) = 0 := by
  rw [Cob3l.homMk_eq_zero_of_sphere C h, Functor.map_zero]

/-- The relation `T`: a cobordism with one more closed torus acts as twice the cobordism. -/
theorem tautologicalFunctor_map_addClosed_one (X : Cob3l k) {O O' : Smoothing k}
    (C : Cobordism O O') :
    (tautologicalFunctor X).map (Cob3l.homMk (C.addClosed 1)) =
      (tautologicalFunctor X).map (Cob3l.homMk C) +
        (tautologicalFunctor X).map (Cob3l.homMk C) := by
  rw [Cob3l.homMk_addClosed_one, Functor.map_add]

/-- The relation `4Tu` holds after the tautological functor. -/
theorem tautologicalFunctor_map_fourTu (X : Cob3l k) {O O' : Smoothing k}
    (D : Cobordism (O.addLoops 4) O') :
    (tautologicalFunctor X).map (Cob3l.homMk ((Cobordism.tube O 0 1).comp D)) +
        (tautologicalFunctor X).map (Cob3l.homMk ((Cobordism.tube O 2 3).comp D)) =
      (tautologicalFunctor X).map (Cob3l.homMk ((Cobordism.tube O 0 2).comp D)) +
        (tautologicalFunctor X).map (Cob3l.homMk ((Cobordism.tube O 1 3).comp D)) := by
  rw [← Functor.map_add, ← Functor.map_add, Cob3l.homMk_fourTu]

/-! ### The empty smoothing -/

/-- The group `F_∅(∅)` is not zero: the identity of the empty smoothing is not zero. -/
theorem tautologicalFunctor_obj_empty_ne_zero :
    ∃ g : (tautologicalFunctor (Cob3l.of (loops 0))).obj (Cob3l.of (loops 0)), g ≠ 0 :=
  ⟨𝟙 (Cob3l.of (loops 0)), fun h =>
    one_ne_zero ((zsmul_id_eq_zero_iff 1).1 ((one_smul ℤ _).trans h))⟩

/-- The torus acts on `F_∅(∅)` as twice the identity. -/
theorem tautologicalFunctor_map_torus_apply (g : Cob3l.of (loops 0) ⟶ Cob3l.of (loops 0)) :
    ((tautologicalFunctor (Cob3l.of (loops 0))).map (Cob3l.homMk (closedSurface 1))).hom g =
      (2 • g : Cob3l.of (loops 0) ⟶ Cob3l.of (loops 0)) := by
  rw [tautologicalFunctor_map_apply, torus_eq_two, Preadditive.comp_nsmul, Category.comp_id]

/-- On the empty smoothing the torus, the identity and zero have three different images under
the tautological functor of the empty smoothing. -/
theorem tautologicalFunctor_map_torus_ne :
    (tautologicalFunctor (Cob3l.of (loops 0))).map (Cob3l.homMk (closedSurface 1)) ≠
        (tautologicalFunctor (Cob3l.of (loops 0))).map (𝟙 _) ∧
      (tautologicalFunctor (Cob3l.of (loops 0))).map (Cob3l.homMk (closedSurface 1)) ≠
        (tautologicalFunctor (Cob3l.of (loops 0))).map 0 ∧
      (tautologicalFunctor (Cob3l.of (loops 0))).map (𝟙 (Cob3l.of (loops 0))) ≠
        (tautologicalFunctor (Cob3l.of (loops 0))).map 0 := by
  have h₁ : (1 : ℤ) • 𝟙 (Cob3l.of (loops 0)) ≠ 0 := fun h =>
    one_ne_zero ((zsmul_id_eq_zero_iff 1).1 h)
  rw [one_smul] at h₁
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have h₂ := tautologicalFunctor_map_injective _ _ h
    rw [torus_eq_two, two_nsmul] at h₂
    exact h₁ (add_eq_left.1 h₂)
  · exact torus_ne_zero (tautologicalFunctor_map_injective _ _ h)
  · exact h₁ (tautologicalFunctor_map_injective _ _ h)

end TautologicalFunctorSanity

end BarNatan
