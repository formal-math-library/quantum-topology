import Canon.AlgebraicTopology.Spectrum.Symmetric.NonSymmetric
import Mathlib.CategoryTheory.Limits.Lattice
import Mathlib.CategoryTheory.Monoidal.OfHasFiniteProducts

open CategoryTheory Limits MonoidalCategory

namespace SymmetricAlgebraWidening

/-- The cocartesian monoidal structure on the poset `ℕ`: `m ⊗ n = m ⨿ n`, unit `⊥_ ℕ`. -/
noncomputable scoped instance monoidal : MonoidalCategory ℕ := monoidalOfHasFiniteCoproducts ℕ

/-- The coproduct symmetry on the poset `ℕ`. -/
noncomputable scoped instance symmetric : SymmetricCategory ℕ := symmetricOfHasFiniteCoproducts ℕ

/-- Every `n : ℕ` is a monoid: unit `0 ≤ n`, multiplication `max n n ≤ n`. -/
noncomputable scoped instance monObj (n : ℕ) : MonObj n where
  one := initial.to n
  mul := coprod.desc (𝟙 n) (𝟙 n)
  one_mul := Subsingleton.elim _ _
  mul_one := Subsingleton.elim _ _
  mul_assoc := Subsingleton.elim _ _

/-- Every `n : ℕ` is a commutative monoid. -/
scoped instance isCommMonObj (n : ℕ) : IsCommMonObj n :=
  ⟨Subsingleton.elim _ _⟩

/-- Two maps of commutative monoids in `ℕ` with the same ends are equal. -/
theorem commMon_hom_ext {A B : CommMon ℕ} (f g : A ⟶ B) : f = g :=
  CommMon.hom_ext _ _ (Subsingleton.elim _ _)

/-- The free commutative monoid functor `ℕ ⥤ CommMon ℕ`: `n` with its one structure. -/
noncomputable def free : ℕ ⥤ CommMon ℕ where
  obj n := CommMon.mk n
  map f := CommMon.homMk (Mon.Hom.mk' f (Subsingleton.elim _ _) (Subsingleton.elim _ _))
  map_id _ := commMon_hom_ext _ _
  map_comp _ _ := commMon_hom_ext _ _

/-- The free commutative monoid functor is left adjoint to the forgetful functor
`CommMon.forget ℕ`. -/
noncomputable def adj : free ⊣ CommMon.forget ℕ :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun _ _ =>
        { toFun := fun g => g.hom.hom
          invFun := fun f =>
            CommMon.homMk (Mon.Hom.mk' f (Subsingleton.elim _ _) (Subsingleton.elim _ _))
          left_inv := fun _ => commMon_hom_ext _ _
          right_inv := fun _ => rfl }
      homEquiv_naturality_left_symm := fun _ _ => commMon_hom_ext _ _
      homEquiv_naturality_right := fun _ _ => Subsingleton.elim _ _ }

/-- The forgetful functor `CommMon ℕ ⥤ ℕ` has a left adjoint. -/
scoped instance isRightAdjoint : (CommMon.forget ℕ).IsRightAdjoint := ⟨_, ⟨adj⟩⟩

/-- The symmetric algebra of this module, evaluated at the poset `ℕ`: the free commutative monoid
on `n` has underlying object `n`. -/
theorem symmetricAlgebra_obj_X (n : ℕ) : ((CommMon.symmetricAlgebra ℕ).obj n).X = n := by
  let a := Adjunction.ofIsRightAdjoint (CommMon.forget ℕ)
  exact le_antisymm (leOfHom ((a.homEquiv n (free.obj n)).symm (𝟙 n)).hom.hom)
    (leOfHom (a.unit.app n))

/-- In this `ℕ`, `⊗` does not preserve colimits: `1 ⊗ 0 = 1` is not initial, though `0` is. -/
theorem not_forall_preservesColimits_tensorLeft :
    ¬ ∀ X : ℕ, PreservesColimits (tensorLeft X) := by
  intro h
  have := h 1
  have hI := IsInitial.isInitialObj (tensorLeft (1 : ℕ)) (⊥_ ℕ) initialIsInitial
  have h₁ : 1 ≤ ⊥_ ℕ := leOfHom ((coprod.inl : (1 : ℕ) ⟶ 1 ⨿ ⊥_ ℕ) ≫ hI.to (⊥_ ℕ))
  have h₂ : (⊥_ ℕ) ≤ 0 := leOfHom (initial.to 0)
  omega

end SymmetricAlgebraWidening
