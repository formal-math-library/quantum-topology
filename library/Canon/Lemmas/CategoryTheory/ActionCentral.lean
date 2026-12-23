/-
Central elements of a group as monoidal automorphisms of the identity functor of the category
of objects with an action of the group.
-/
import Mathlib.CategoryTheory.Action.Monoidal
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# The action of a central element

For a group `M` and a category `V`, a central element of `M` acts on every object of
`Action V M` by an automorphism of that object, naturally; when `V` is monoidal this natural
automorphism of the identity functor is monoidal.
-/

namespace CategoryTheory

open MonoidalCategory Functor.LaxMonoidal

universe w v u

namespace ActionCentral

variable (V : Type u) [Category.{v} V] {M : Type w} [Group M]

/-- A central element `z` of a group `M` acts on every object with an action of `M` by an
automorphism that commutes with the action; these automorphisms form a natural isomorphism
of the identity functor of the category of such objects. -/
def iso (z : M) (hz : ∀ g : M, z * g = g * z) : 𝟭 (Action V M) ≅ 𝟭 (Action V M) :=
  NatIso.ofComponents
    (fun X => Action.mkIso (X.ρAut z) (fun g => by
      change X.ρ g ≫ X.ρ z = X.ρ z ≫ X.ρ g
      rw [← End.mul_def, ← End.mul_def, ← map_mul, ← map_mul, hz]))
    (fun f => by
      ext
      exact (f.comm z).symm)

/-- The component of the natural isomorphism of a central element is the action of that
element. -/
theorem iso_hom_app_hom (z : M) (hz : ∀ g : M, z * g = g * z) (X : Action V M) :
    ((iso V z hz).hom.app X).hom = X.ρ z :=
  rfl

variable [MonoidalCategory V]

/-- The natural isomorphism of the identity functor given by a central element is monoidal. -/
instance iso_isMonoidal (z : M) (hz : ∀ g : M, z * g = g * z) :
    NatTrans.IsMonoidal (iso V z hz).hom where
  unit := by
    ext
    simp [iso_hom_app_hom]
  tensor X Y := by
    ext
    simp [iso_hom_app_hom]

end ActionCentral

end CategoryTheory
