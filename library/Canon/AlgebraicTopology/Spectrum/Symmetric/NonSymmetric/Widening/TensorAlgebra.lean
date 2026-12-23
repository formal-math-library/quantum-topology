import Canon.AlgebraicTopology.Spectrum.Symmetric.NonSymmetric
import Mathlib.CategoryTheory.Limits.Lattice
import Mathlib.CategoryTheory.Monoidal.OfHasFiniteProducts

open CategoryTheory Limits MonoidalCategory

namespace TensorAlgebraWidening

/-- The cocartesian monoidal structure on the poset `ℕ`: `m ⊗ n = m ⨿ n`, unit `⊥_ ℕ`. -/
noncomputable scoped instance monoidal : MonoidalCategory ℕ := monoidalOfHasFiniteCoproducts ℕ

/-- Every `n : ℕ` is a monoid: unit `0 ≤ n`, multiplication `max n n ≤ n`. -/
noncomputable scoped instance monObj (n : ℕ) : MonObj n where
  one := initial.to n
  mul := coprod.desc (𝟙 n) (𝟙 n)
  one_mul := Subsingleton.elim _ _
  mul_one := Subsingleton.elim _ _
  mul_assoc := Subsingleton.elim _ _

/-- Two maps of monoids in `ℕ` with the same ends are equal. -/
theorem mon_hom_ext {A B : Mon ℕ} (f g : A ⟶ B) : f = g :=
  Mon.Hom.ext (Subsingleton.elim _ _)

/-- The free monoid functor `ℕ ⥤ Mon ℕ`: `n` with its one monoid structure. -/
noncomputable def free : ℕ ⥤ Mon ℕ where
  obj n := Mon.mk n
  map f := Mon.Hom.mk' f (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  map_id _ := mon_hom_ext _ _
  map_comp _ _ := mon_hom_ext _ _

/-- The free monoid functor is left adjoint to the forgetful functor `Mon.forget ℕ`. -/
noncomputable def adj : free ⊣ Mon.forget ℕ :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun _ _ =>
        { toFun := fun g => g.hom
          invFun := fun f => Mon.Hom.mk' f (Subsingleton.elim _ _) (Subsingleton.elim _ _)
          left_inv := fun _ => mon_hom_ext _ _
          right_inv := fun _ => rfl }
      homEquiv_naturality_left_symm := fun _ _ => mon_hom_ext _ _
      homEquiv_naturality_right := fun _ _ => Subsingleton.elim _ _ }

/-- The forgetful functor `Mon ℕ ⥤ ℕ` has a left adjoint. -/
scoped instance isRightAdjoint : (Mon.forget ℕ).IsRightAdjoint := ⟨_, ⟨adj⟩⟩

/-- The tensor algebra of this module, evaluated at the poset `ℕ`: the free monoid on `n` has
underlying object `n`. -/
theorem tensorAlgebra_obj_X (n : ℕ) : ((Mon.tensorAlgebra ℕ).obj n).X = n := by
  let a := Adjunction.ofIsRightAdjoint (Mon.forget ℕ)
  exact le_antisymm (leOfHom ((a.homEquiv n (free.obj n)).symm (𝟙 n)).hom)
    (leOfHom (a.unit.app n))

/-- The poset `ℕ` is not cocomplete: its identity diagram has no colimit, since a colimit `c`
would bound every `n`, `c + 1` among them. -/
theorem not_hasColimits : ¬ HasColimits ℕ := by
  intro _
  exact Nat.not_succ_le_self _ (leOfHom (colimit.ι (𝟭 ℕ) (colimit (𝟭 ℕ) + 1)))

end TensorAlgebraWidening
