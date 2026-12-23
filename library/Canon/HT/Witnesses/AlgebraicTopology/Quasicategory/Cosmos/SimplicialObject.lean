import Canon.AlgebraicTopology.Quasicategory.Cosmos.SimplicialObject
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Data.ZMod.Basic

open CategoryTheory MonoidalCategory

namespace HT.Witnesses.AlgebraicTopology.Quasicategory.Cosmos.SimplicialObject

/-- The reduction `ℤ → ℤ/2`, written multiplicatively. -/
def reduceMod2 : Multiplicative ℤ →* Multiplicative (ZMod 2) :=
  AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod 2))

/-- Reduction `ℤ → ℤ/2` is surjective. -/
theorem reduceMod2_surjective : Function.Surjective reduceMod2 :=
  fun x => ⟨Multiplicative.ofAdd (ZMod.intCast_surjective (Multiplicative.toAdd x)).choose,
    congrArg Multiplicative.ofAdd (ZMod.intCast_surjective (Multiplicative.toAdd x)).choose_spec⟩

/-- The functor `Bℤ ⥤ B(ℤ/2)` induced by reduction mod 2. -/
def deloopReduce : SingleObj (Multiplicative ℤ) ⥤ SingleObj (Multiplicative (ZMod 2)) :=
  SingleObj.mapHom _ _ reduceMod2

/-- `Bℤ ⥤ B(ℤ/2)` is not faithful: it identifies the morphisms `0` and `2`. -/
theorem deloopReduce_not_faithful : ¬ deloopReduce.Faithful := by
  intro h
  have := h.map_injective (X := SingleObj.star _) (Y := SingleObj.star _)
    (a₁ := (Multiplicative.ofAdd (2 : ℤ))) (a₂ := (1 : Multiplicative ℤ)) (by
      change reduceMod2 (Multiplicative.ofAdd (2 : ℤ)) = reduceMod2 1
      rw [map_one]
      rfl)
  exact absurd (congrArg Multiplicative.toAdd this) (by decide)

/-- The functor `Bℤ ⥤ B(ℤ/2)` of one-object groupoids induced by the surjection `ℤ → ℤ/2` is
smothering (and not an equivalence, `deloopReduce_not_faithful`). -/
theorem reduce_isSmothering : deloopReduce.IsSmothering where
  surjective_obj _ := ⟨SingleObj.star _, rfl⟩
  full := ⟨fun {_ _} g => reduceMod2_surjective g⟩
  reflectsIsomorphisms := ⟨fun _ _ => inferInstance⟩

section Deloop2

variable (M : Type) [CommMonoid M]

/-- Horizontal composition `BM × BM ⥤ BM` of the double delooping: multiplication of 2-cells,
a functor because `M` is commutative. -/
def deloopMul : (Cat.of (SingleObj M) : Cat.{0, 0}) ⊗ Cat.of (SingleObj M) ⟶
    Cat.of (SingleObj M) :=
  Functor.toCatHom (C := SingleObj M × SingleObj M) (D := SingleObj M)
    { obj := fun _ => SingleObj.star M
      map := fun {_ _} f => (f.1 * f.2 : M)
      map_id := fun _ => (mul_one (1 : M) : _)
      map_comp := fun {_ _ _} f g => (mul_mul_mul_comm g.1 g.2 f.1 f.2).symm }

/-- The identity 1-cell of the double delooping, as a morphism `𝟙_ Cat ⟶ BM`. -/
def deloopOne : 𝟙_ Cat.{0, 0} ⟶ Cat.of (SingleObj M) :=
  Functor.toCatHom (C := ↥(𝟙_ Cat.{0, 0})) ((Functor.const _).obj (SingleObj.star M))

/-- Functors into a one-object category `BM` agree when they agree on morphisms. -/
theorem singleObj_functor_ext {X : Type} [Category.{0} X] {F G : X ⥤ SingleObj M}
    (h : ∀ {x y : X} (f : x ⟶ y), (F.map f : M) = G.map f) : F = G :=
  CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ f => by
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    exact h f)

/-- The double delooping `B²M` of a commutative monoid: one object, one 1-cell, 2-cells `M`. -/
structure Deloop2 (M : Type) : Type where
  /-- The unique object. -/
  star ::

instance : EnrichedCategory Cat.{0, 0} (Deloop2 M) where
  Hom _ _ := Cat.of (SingleObj M)
  id _ := deloopOne M
  comp _ _ _ := deloopMul M
  id_comp _ _ := Cat.Hom.ext (singleObj_functor_ext M fun f => one_mul (M := M) f)
  comp_id _ _ := Cat.Hom.ext (singleObj_functor_ext M fun f => mul_one (M := M) f)
  assoc _ _ _ _ := Cat.Hom.ext (singleObj_functor_ext M fun f =>
    mul_assoc (G := M) f.1 f.2.1 f.2.2)

end Deloop2

/-- The 2-functor `B²ℤ ⥤ B²(ℤ/2)` induced by reduction mod 2. -/
def deloop2Reduce :
    TwoFunctor (Deloop2 (Multiplicative ℤ)) (Deloop2 (Multiplicative (ZMod 2))) where
  obj _ := .star
  map _ _ := deloopReduce.toCatHom
  map_id _ := Cat.Hom.ext (singleObj_functor_ext _ fun _ => map_one reduceMod2)
  map_comp _ _ _ := Cat.Hom.ext (singleObj_functor_ext _ fun f =>
    map_mul reduceMod2 (M := Multiplicative ℤ) f.1 f.2)

/-- The 2-functor `B²ℤ ⥤ B²(ℤ/2)` between double deloopings induced by `ℤ → ℤ/2` is
smothering; on the hom-category it is the non-faithful functor `deloopReduce`. -/
theorem reduce2_isSmothering : deloop2Reduce.IsSmothering where
  surjective_obj _ := ⟨.star, rfl⟩
  surjective_map _ _ := reduce_isSmothering.surjective_obj
  full_map _ _ := reduce_isSmothering.full
  conservative_map _ _ := reduce_isSmothering.reflectsIsomorphisms

end HT.Witnesses.AlgebraicTopology.Quasicategory.Cosmos.SimplicialObject
