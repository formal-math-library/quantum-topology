import Canon.Algebra.Module.GradedModule.Basic
import Canon.AlgebraicTopology.SingularHomology.CupProduct

open CategoryTheory Opposite Simplicial

universe u

namespace DirectSum

@[instance_reducible]
noncomputable def GNonUnitalRing.singularCohomologyRing {R : Type u} [CommRing R]
    {X : TopCat.{u}} : GNonUnitalRing (fun n : ℕ => AlgebraicTopology.singularCohomology R R X n) :=
  { (inferInstance :
      GNonUnitalNonAssocSemiring (fun n : ℕ => AlgebraicTopology.singularCohomology R R X n)) with
    mul_assoc := GradedMonoid.GMonoid.mul_assoc }

theorem GNonUnitalRing.singularCochain_gradedMonoid_mk_eq {R : Type u} [CommRing R]
    {X : TopCat.{u}} {m n : ℕ} (h : m = n) (z : (TopCat.toSSet.obj X) _⦋m⦌ → R)
    (w : (TopCat.toSSet.obj X) _⦋n⦌ → R)
    (hzw : ∀ σ, z ((TopCat.toSSet.obj X).map (SimplexCategory.subinterval 0 m (by omega)).op σ) =
      w σ) :
    GradedMonoid.mk (A := fun k : ℕ => (TopCat.toSSet.obj X) _⦋k⦌ → R) m z =
      GradedMonoid.mk n w := by
  subst h
  have : z = w := funext fun σ => by
    rw [← hzw σ]
    exact AlgebraicTopology.singularCochain_cast_apply X rfl z σ
  rw [this]

@[instance_reducible]
noncomputable def GNonUnitalRing.singularCochainRing {R : Type u} [CommRing R]
    {X : TopCat.{u}} : GNonUnitalRing (fun n : ℕ => (TopCat.toSSet.obj X) _⦋n⦌ → R) where
  mul a b := AlgebraicTopology.singularCupProduct X a b
  mul_zero a := AlgebraicTopology.singularCupProduct_zero_right a
  zero_mul b := AlgebraicTopology.singularCupProduct_zero_left b
  mul_add a b c := AlgebraicTopology.singularCupProduct_add_right (A := R) a b c
  add_mul a b c := AlgebraicTopology.singularCupProduct_add_left (A := R) a b c
  mul_assoc := by
    rintro ⟨i, a⟩ ⟨j, b⟩ ⟨k, c⟩
    exact GNonUnitalRing.singularCochain_gradedMonoid_mk_eq (Nat.add_assoc i j k) _ _
      (AlgebraicTopology.singularCupProduct_assoc_apply a b c)

end DirectSum
