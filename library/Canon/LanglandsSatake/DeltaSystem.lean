import Canon.ClassicalLanglands.DModule.PushforwardModule
import Canon.LanglandsStatement.Satake.SatakeCategory

/-!
# The delta module at the base point

The base point `Λ₀` of the affine Grassmannian is a rational point of each lattice ambient.  An
object of the Satake category is the delta module there when from some level on its members are
the direct images of the structure sheaf of the point.

## Main definitions

* `LanglandsSatake.IsDeltaAtBasePoint`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands DerivedGeometry LanglandsStatement

namespace LanglandsSatake

attribute [local instance] MatrixRealisation.smooth_latticeAmbient

variable {k : Type u} [Field k]

/-- The point `Spec k` of the loops over `k` is smooth. -/
theorem smooth_rationalPoint :
    Smooth (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k)))).hom := by
  have : IsIso (Spec.map (CommRingCat.ofHom (algebraMap k k))) := by
    rw [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]
    infer_instance
  exact inferInstanceAs (Smooth (Spec.map (CommRingCat.ofHom (algebraMap k k))))

attribute [local instance] smooth_rationalPoint

variable [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (ρ : MatrixRealisation k H) (P : HopfAlgebra.BorelTorus k H X)

/-- An object of the Satake category is the **delta module at the base point**, the unit `IC_0`,
when from some level on its member is isomorphic to the direct image of the structure sheaf of the
point `Λ₀`.

Convention: `Gr_{≤ 0}` is the point `Λ₀`, so `IC_0` is that direct image at each large level; as an object it is meant up to isomorphism, so being one is a property.
See more: zhu-intro-affine-grassmannians p.58, zhu-intro-affine-grassmannians p.63 -/
def IsDeltaAtBasePoint : ObjectProperty (ρ.SatakeCategory P) :=
  fun A => ∃ n₀, ∀ n, n₀ ≤ n → Nonempty (StableSystem.obj A.obj n ≅
    (pushforwardDModule (ρ.loopPoint (K := k) n 1)).obj
      (DModule.structureSheaf (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k))))).obj)

end LanglandsSatake

end
