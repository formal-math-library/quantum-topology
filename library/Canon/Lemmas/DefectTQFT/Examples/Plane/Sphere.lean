import Canon.Lemmas.DefectTQFT.Examples.Plane.Datum
import Canon.Lemmas.DefectTQFT.Orbifold.SphereDual

/-!
# Colourings of the triangulated 2-sphere

The 2-sphere, as a bordism between empty manifolds of dimension one, is triangulated by the
boundary of the tetrahedron, and its decorated dual is that of the whole boundary of the simplex
with the positive sign.  It has one colour, so the theory of colourings gives it the number of
colours.

## Main definitions

* `DefectTQFT.PlaneModel.sphereBordism`: the triangulated sphere.

## Main results

* `DefectTQFT.PlaneModel.theory_map_sphere`: its value.
-/

noncomputable section

open Finset CategoryTheory
open scoped Manifold ContDiff

namespace DefectTQFT

universe u

namespace PlaneModel

open ColourModel

/-- The 2-sphere, triangulated by the boundary of the tetrahedron as a bordism between empty
manifolds of dimension one. -/
def sphereBordism : BordismTriangulation (BordismB.sphere 1)
    (EmptyModel.triangulation _) (EmptyModel.triangulation _) :=
  FurtherTheory.sphereBordism 1

/-- Its decorated dual is that of the whole boundary of the simplex with the positive sign. -/
theorem dualBordismComplex_sphereBordism {D : DefectData.{u} 2} (A : OrbifoldLabels D) :
    A.dualBordismComplex sphereBordism = A.ballComplex univ 1 :=
  A.dualBordismComplex_sphereBordism

variable {X : Type} [Inhabited X] [Finite X] {k : Type} [Field k]

/-- **The value of the sphere**: the number of colours. -/
theorem theory_map_sphere (t : k) {M N : DefectObj triangleData}
    (hM : DefectObj.empty triangleData = M) (hN : DefectObj.empty triangleData = N)
    (B : DefectBordism M N)
    (hB : B.complex = (planeTuple true).dualBordismComplex sphereBordism)
    (φ : State (DefectObj.empty triangleData) X) :
    ((theory X (pointValue t)).map (eqToHom hM ≫ B.toHom ≫ eqToHom hN.symm)).hom
        (Finsupp.single φ 1) = Finsupp.single φ (Nat.card X : k) := by
  subst hM hN
  rw [dualBordismComplex_sphereBordism] at hB
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
  show amplitudeMap X (pointValue t) B.toHom (Finsupp.single φ 1) = _
  have hu : ∀ ψ : State (DefectObj.empty triangleData) X, ψ = φ := fun ψ =>
    Colouring.ext_low fun v hv => absurd hv.mem_faces (by
      simp [DefectObj.empty, StratifiedComplex.faces, StratifiedComplex.empty])
  let := fintypeColouring (X := X) (DefectObj.empty triangleData).complex
  rw [amplitudeMap_single, sum_eq_single φ (fun ψ _ h => absurd (hu ψ) h)
    (fun h => absurd (mem_univ _) h), amplitudeHom_toHom,
    amplitude_side _ univ_nonempty hB, pointWeight_side_eq_one, one_mul,
    Nat.card_congr (Equiv.subtypeUnivEquiv fun c => hu _)]

end PlaneModel

end DefectTQFT

end
