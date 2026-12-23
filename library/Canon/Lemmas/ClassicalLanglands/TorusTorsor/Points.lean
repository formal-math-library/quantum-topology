import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra

/-!
# Points of a split torus

The points of `T = Spec k[M]` over a `k`-algebra `B` are the homomorphisms `M → Bˣ`, as groups and
naturally in `B`.

## Main results

* `AlgebraicGeometry.SplitTorus.pointsEquiv`: the group isomorphism.
* `AlgebraicGeometry.SplitTorus.pointsEquiv_comp`: its naturality.
-/

universe u

open CategoryTheory WithConv
open scoped MonObj

noncomputable section

namespace AlgebraicGeometry.SplitTorus

variable (k : Type u) [CommRing k] (M : Type u) [AddCommGroup M]

/-- The split torus `Spec k[M]` with character lattice `M`, as a scheme over `k`. -/
abbrev scheme : Over (Spec (CommRingCat.of k)) :=
  (Spec (CommRingCat.of (AddMonoidAlgebra k M))).asOver (Spec (CommRingCat.of k))

/-- The spectrum of an algebra as a scheme over `k`. -/
abbrev spec (B : Type u) [CommRing B] [Algebra k B] : Over (Spec (CommRingCat.of k)) :=
  (Spec (CommRingCat.of B)).asOver (Spec (CommRingCat.of k))

/-- The morphism of spectra given by a map of algebras. -/
abbrev specMap {B B' : Type u} [CommRing B] [CommRing B'] [Algebra k B] [Algebra k B']
    (φ : B →ₐ[k] B') : spec k B' ⟶ spec k B :=
  (Spec.map (CommRingCat.ofHom φ.toRingHom)).asOver _

variable {M}

/-- Homomorphisms `M → Bˣ` are the algebra maps `k[M] → B`, with convolution as product. -/
def convEquiv (B : Type u) [CommRing B] [Algebra k B] :
    (Multiplicative M →* Bˣ) ≃* WithConv (AddMonoidAlgebra k M →ₐ[k] B) where
  toEquiv := MonoidHom.toHomUnitsMulEquiv.symm.toEquiv.trans
    ((AddMonoidAlgebra.lift k B M).trans (WithConv.equiv _).symm)
  map_mul' f g := by
    apply WithConv.ofConv_injective
    refine AddMonoidAlgebra.algHom_ext (fun m ↦ ?_) (Subsingleton.elim _ _)
    change AddMonoidAlgebra.lift k B M _ (AddMonoidAlgebra.single m 1) =
      (toConv (AddMonoidAlgebra.lift k B M _) * toConv (AddMonoidAlgebra.lift k B M _) :
        WithConv (AddMonoidAlgebra k M →ₐ[k] B)) (AddMonoidAlgebra.single m 1)
    simp

/-- **The points of a split torus** over an algebra `B` are the homomorphisms `M → Bˣ`. -/
def pointsEquiv (B : Type u) [CommRing B] [Algebra k B] :
    (Multiplicative M →* Bˣ) ≃* (spec k B ⟶ scheme k M) :=
  (convEquiv k B).trans Spec.mapMulEquiv

/-- The points of a split torus are natural in the algebra. -/
theorem pointsEquiv_comp {B B' : Type u} [CommRing B] [CommRing B'] [Algebra k B] [Algebra k B']
    (φ : B →ₐ[k] B') (f : Multiplicative M →* Bˣ) :
    specMap k φ ≫ pointsEquiv k B f = pointsEquiv k B' ((Units.map φ.toMonoidHom).comp f) := by
  have h : φ.comp (convEquiv k B f).ofConv =
      (convEquiv k B' ((Units.map φ.toMonoidHom).comp f)).ofConv := by
    refine AddMonoidAlgebra.algHom_ext (fun m ↦ ?_) (Subsingleton.elim _ _)
    change φ (AddMonoidAlgebra.lift k B M _ (AddMonoidAlgebra.single m 1)) =
      AddMonoidAlgebra.lift k B' M _ (AddMonoidAlgebra.single m 1)
    simp
  ext1
  change Spec.map (CommRingCat.ofHom φ.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (convEquiv k B f).ofConv.toRingHom) =
    Spec.map (CommRingCat.ofHom (convEquiv k B' _).ofConv.toRingHom)
  rw [← Spec.map_comp, ← h]
  rfl

/-- An equation between points of a split torus holds character by character. -/
theorem val_eq_mul_of_pointsEquiv {B : Type u} [CommRing B] [Algebra k B]
    {a b c : Multiplicative M →* Bˣ}
    (h : pointsEquiv k B a = pointsEquiv k B b * pointsEquiv k B c) (m : Multiplicative M) :
    (a m : B) = b m * c m := by
  rw [← map_mul] at h
  exact congrArg Units.val (DFunLike.congr_fun ((pointsEquiv k B).injective h) m)

end AlgebraicGeometry.SplitTorus
