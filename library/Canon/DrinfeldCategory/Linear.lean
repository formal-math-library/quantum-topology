import Mathlib.CategoryTheory.Linear.LinearFunctor
import Canon.DrinfeldCategory.Basic

/-!
# The `k[[ℏ]]`-linear structure on the category of topologically free modules

The morphisms between two topologically free modules of a Lie algebra `g` over `k[[ℏ]]` form a
module over the ring `k[[ℏ]]` of formal power series: series of linear maps are added degree by
degree, and a series of scalars multiplies a series of linear maps by the Cauchy product.
Composition is bilinear for this structure, so that the category is preadditive and linear
over `k[[ℏ]]`.

## Main definitions

* the instances `Preadditive` and `Linear (PowerSeries k)` on `TopologicallyFreeLieModule k g`.
-/

universe u

open CategoryTheory

attribute [local instance] LieRing.ofAssociativeRing

namespace TopologicallyFreeLieModule

variable {k : Type u} [CommRing k] {g : Type u} [LieRing g] [LieAlgebra k g]

theorem isEquivariant_zero (X Y : TopologicallyFreeLieModule k g) : IsEquivariant X Y 0 :=
  fun x => by rw [FormalHom.zero_comp, FormalHom.comp_zero]

theorem isEquivariant_add {X Y : TopologicallyFreeLieModule k g} {f f' : ℕ → (X.V →ₗ[k] Y.V)}
    (hf : IsEquivariant X Y f) (hf' : IsEquivariant X Y f') : IsEquivariant X Y (f + f') :=
  fun x => by rw [FormalHom.add_comp, FormalHom.comp_add, hf x, hf' x]

theorem isEquivariant_neg {X Y : TopologicallyFreeLieModule k g} {f : ℕ → (X.V →ₗ[k] Y.V)}
    (hf : IsEquivariant X Y f) : IsEquivariant X Y (-f) :=
  fun x => by rw [FormalHom.neg_comp, FormalHom.comp_neg, hf x]

theorem isEquivariant_smul {X Y : TopologicallyFreeLieModule k g} (s : PowerSeries k)
    {f : ℕ → (X.V →ₗ[k] Y.V)} (hf : IsEquivariant X Y f) :
    IsEquivariant X Y (FormalHom.comp
      (FormalHom.ofSeries (PowerSeries.map (algebraMap k (Module.End k Y.V)) s)) f) := fun x => by
  rw [FormalHom.comp_assoc, hf x, ← FormalHom.comp_assoc, ← FormalHom.comp_assoc,
    ← FormalHom.ofSeries_mul, ← FormalHom.ofSeries_mul,
    (FormalHom.commute_map_algebraMap s (Y.ρ x)).eq]

theorem smul_one_val {V W : Type u} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (f : ℕ → (V →ₗ[k] W)) :
    FormalHom.comp (FormalHom.ofSeries ((1 : PowerSeries k).map (algebraMap k (Module.End k W))))
      f = f := by
  rw [map_one, FormalHom.ofSeries_one, FormalHom.const_id_comp]

theorem mul_smul_val {V W : Type u} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (s s' : PowerSeries k) (f : ℕ → (V →ₗ[k] W)) :
    FormalHom.comp (FormalHom.ofSeries ((s * s').map (algebraMap k (Module.End k W)))) f =
      FormalHom.comp (FormalHom.ofSeries (s.map (algebraMap k (Module.End k W))))
        (FormalHom.comp (FormalHom.ofSeries (s'.map (algebraMap k (Module.End k W)))) f) := by
  rw [map_mul, FormalHom.ofSeries_mul, FormalHom.comp_assoc]

theorem add_smul_val {V W : Type u} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (s s' : PowerSeries k) (f : ℕ → (V →ₗ[k] W)) :
    FormalHom.comp (FormalHom.ofSeries ((s + s').map (algebraMap k (Module.End k W)))) f =
      FormalHom.comp (FormalHom.ofSeries (s.map (algebraMap k (Module.End k W)))) f +
        FormalHom.comp (FormalHom.ofSeries (s'.map (algebraMap k (Module.End k W)))) f := by
  rw [map_add, FormalHom.ofSeries_add, FormalHom.add_comp]

theorem zero_smul_val {V W : Type u} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (f : ℕ → (V →ₗ[k] W)) :
    FormalHom.comp (FormalHom.ofSeries ((0 : PowerSeries k).map (algebraMap k (Module.End k W))))
      f = 0 := by
  rw [map_zero, FormalHom.ofSeries_zero, FormalHom.zero_comp]

theorem comp_smul_val {V W Z : Type u} [AddCommGroup V] [Module k V] [AddCommGroup W]
    [Module k W] [AddCommGroup Z] [Module k Z] (h : ℕ → (W →ₗ[k] Z)) (s : PowerSeries k)
    (f : ℕ → (V →ₗ[k] W)) :
    FormalHom.comp h
        (FormalHom.comp (FormalHom.ofSeries (s.map (algebraMap k (Module.End k W)))) f) =
      FormalHom.comp (FormalHom.ofSeries (s.map (algebraMap k (Module.End k Z))))
        (FormalHom.comp h f) := by
  rw [← FormalHom.comp_assoc, FormalHom.comp_ofSeries_map_algebraMap, FormalHom.comp_assoc]

/-- The equivariant series of linear maps from `V` to `W` form an additive group. -/
def homAddSubgroup (X Y : TopologicallyFreeLieModule k g) :
    AddSubgroup (ℕ → (X.V →ₗ[k] Y.V)) where
  carrier := {f | IsEquivariant X Y f}
  add_mem' := isEquivariant_add
  zero_mem' := isEquivariant_zero X Y
  neg_mem' := isEquivariant_neg

/-- Morphisms are added degree by degree. -/
instance homAddCommGroup (X Y : TopologicallyFreeLieModule k g) : AddCommGroup (X ⟶ Y) :=
  inferInstanceAs (AddCommGroup (homAddSubgroup X Y))

theorem add_val {X Y : TopologicallyFreeLieModule k g} (f f' : X ⟶ Y) :
    (f + f').1 = f.1 + f'.1 := rfl

instance preadditive : Preadditive (TopologicallyFreeLieModule k g) where
  add_comp _ _ _ f f' h := Subtype.ext (FormalHom.comp_add h.1 f.1 f'.1)
  comp_add _ _ _ f h h' := Subtype.ext (FormalHom.add_comp h.1 h'.1 f.1)

/-- A series of scalars multiplies a morphism by the Cauchy product. -/
noncomputable instance homModule (X Y : TopologicallyFreeLieModule k g) : Module (PowerSeries k) (X ⟶ Y) where
  smul s f := ⟨FormalHom.comp (FormalHom.ofSeries (s.map (algebraMap k _))) f.1,
    isEquivariant_smul s f.2⟩
  one_smul f := Subtype.ext (smul_one_val f.1)
  mul_smul s s' f := Subtype.ext (mul_smul_val s s' f.1)
  smul_zero _ := Subtype.ext (FormalHom.comp_zero _)
  smul_add _ f f' := Subtype.ext (FormalHom.comp_add _ f.1 f'.1)
  add_smul s s' f := Subtype.ext (add_smul_val s s' f.1)
  zero_smul f := Subtype.ext (zero_smul_val f.1)

theorem smul_val {X Y : TopologicallyFreeLieModule k g} (s : PowerSeries k) (f : X ⟶ Y) :
    (s • f).1 = FormalHom.comp
      (FormalHom.ofSeries (PowerSeries.map (algebraMap k (Module.End k Y.V)) s)) f.1 := rfl

noncomputable instance linear : Linear (PowerSeries k) (TopologicallyFreeLieModule k g) where
  smul_comp _ _ _ s f h := Subtype.ext (comp_smul_val h.1 s f.1)
  comp_smul _ _ _ f s h := Subtype.ext (FormalHom.comp_assoc _ h.1 f.1)

end TopologicallyFreeLieModule
