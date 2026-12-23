import Canon.DerivedGeometry.ClassicalDeRham
import Canon.DerivedGeometry.DeRham
import Canon.DerivedGeometry.PrestackFibreProduct

/-!
# Homotopies of maps of de Rham prestacks

As `Y ↦ Y_dR` is evaluation at reduced quotients, a homotopy of maps of prestacks gives one of
the maps of de Rham prestacks.  For a fibre product this fills the square of de Rham prestacks,
and so the square of pullbacks of D-modules.

## Main definitions

* `DerivedGeometry.Prestack.deRhamHomotopy h hh`: the homotopy on de Rham prestacks.
* `DerivedGeometry.Prestack.fibreProduct.dmodTransformation f g`: the transformation between the
  two composite pullbacks of D-modules to a fibre product.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory SSet

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] {X Y : Prestack k}

/-- The homotopy of maps of de Rham prestacks that a homotopy `h` of maps of prestacks over
animated algebras gives: at `A` it is `h` at the reduced quotient of `π₀(A)`.  Here `k` may be any
commutative ring; the source has a field of characteristic zero.

See more: standard notion (functoriality of the de Rham prestack `Maps(S, Y_dR) = Maps(S_red, Y)`; Gaitsgory)
Convention: de Rham prestacks are strict pullbacks of left fibrations, on which a homotopy over the base acts by base change. -/
def deRhamHomotopy (h : X.points ⊗ Δ[1] ⟶ Y.points) (hh : h ≫ Y.proj = fst _ _ ≫ X.proj) :
    (deRham X).points ⊗ Δ[1] ⟶ (deRham Y).points :=
  Subcomplex.lift _ (range_fibreProductHomotopy_le (animatedAlgebras.reducedPoints k) hh)

/-- The homotopy lies over animated algebras. -/
theorem deRhamHomotopy_proj (h : X.points ⊗ Δ[1] ⟶ Y.points)
    (hh : h ≫ Y.proj = fst _ _ ≫ X.proj) :
    deRhamHomotopy h hh ≫ (deRham Y).proj = fst _ _ ≫ (deRham X).proj :=
  (Subcomplex.lift_ι_assoc _ _ _).trans (lift_snd _ _)

variable {U V : Prestack k}

/-- The natural transformation between the two composite pullbacks of D-modules to the fibre
product of `f` and `g`, from pullback along the first projection after `f` to pullback along the
second after `g`: the paths of the points of the fibre product, read at reduced quotients.

See more: standard notion (the square of pullbacks of D-modules of a fibre product, which defines base change)
Convention: the commutation of the square is recorded as the transformation given by the paths in the points of the fibre product. -/
def fibreProduct.dmodTransformation [Algebra ℚ k] (f : X ⟶ V) (g : U ⟶ V) :
    (QCoh (deRham V) : SSet.{u + 1}) ⊗ Δ[1] ⟶ QCoh (deRham (fibreProduct f g)) :=
  pullbackHomotopy _ (deRhamHomotopy_proj (X := fibreProduct f g)
    (InfinityCat.pathFibreProduct.homotopy f.hom g.hom) (fibreProduct.homotopy_proj f g))

end DerivedGeometry.Prestack

end
