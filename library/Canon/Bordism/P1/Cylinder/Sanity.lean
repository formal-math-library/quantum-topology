/-
Tests of the product cylinder over a surface with p₁-structure.
-/
import Canon.Bordism.P1.Cylinder
import Canon.Lemmas.Manifold.P1Sphere

/-!
# Tests of the product cylinder over a surface with `p₁`-structure

The structure of the cylinder depends on a tangent vector through its height and its projection to
the surface.  Over the sphere in `ℝ³` a vector of height `a` and projection `v` at a point over `p`
goes to `a p + v`, so the structure is real.
-/

noncomputable section

namespace BordismB.P1CylinderSanity

open Manifold P1Cylinder
open scoped Manifold

/-- The oriented manifold of the product cylinder is the cylinder over the surface. -/
theorem bordism_cylinder (M : P1Surface) :
    (P1Cobordism.cylinder M).bordism = BordismB.cylinder M.manifold :=
  rfl

/-- Tangent vectors at two points over one point of the surface have the same value if their heights
and their projections agree. -/
theorem toFun_eq_of_height_proj (M : P1Surface) (x x' : (BordismB.cylinder M.manifold).carrier)
    (u : TangentSpace (𝓡∂ 3) x) (u' : TangentSpace (𝓡∂ 3) x')
    (hx : proj M.manifold x = proj M.manifold x')
    (h : mvfderiv (𝓡∂ 3) (height M.manifold) x u = mvfderiv (𝓡∂ 3) (height M.manifold) x' u')
    (hp : (mfderiv (𝓡∂ 3) (𝓡 2) (proj M.manifold) x u : EuclideanSpace ℝ (Fin 2)) =
      mfderiv (𝓡∂ 3) (𝓡 2) (proj M.manifold) x' u') :
    (P1Cobordism.cylinder M).p1Structure.toFun x (0, u) =
      (P1Cobordism.cylinder M).p1Structure.toFun x' (0, u') := by
  have hq : (⟨proj M.manifold x, mfderiv (𝓡∂ 3) (𝓡 2) (proj M.manifold) x u⟩ :
      TangentBundle (𝓡 2) M.manifold.carrier) =
      ⟨proj M.manifold x', mfderiv (𝓡∂ 3) (𝓡 2) (proj M.manifold) x' u'⟩ :=
    Bundle.TotalSpace.ext hx (heq_of_eq hp)
  exact congrArg₂ (fun (a : ℝ) (q : TangentBundle (𝓡 2) M.manifold.carrier) =>
    M.p1Structure.toFun q.proj (fun _ => a, q.2)) h hq

/-- The sphere with the `p₁`-structure of its embedding in `ℝ³`. -/
def sphere : P1Surface where
  manifold := { carrier := P1Sphere.S2, orientation := sphereOrientation 2 }
  p1Structure := P1Sphere.sphere

/-- Over the sphere a vector goes to its height times the position, plus its projection. -/
theorem toFun_sphere (x : (P1Cobordism.cylinder sphere).bordism.carrier)
    (u : TangentSpace (𝓡∂ 3) x) :
    (P1Cobordism.cylinder sphere).p1Structure.toFun x (0, u) =
      P1Sphere.toC (mvfderiv (𝓡∂ 3) (height sphere.manifold) x u •
          (proj sphere.manifold x : P1Sphere.S2).1 +
        mvfderiv (𝓡 2) (Subtype.val : P1Sphere.S2 → EuclideanSpace ℝ (Fin 3))
          (proj sphere.manifold x) (mfderiv (𝓡∂ 3) (𝓡 2) (proj sphere.manifold) x u)) :=
  rfl

/-- Over the sphere the structure is real. -/
theorem im_toFun_sphere (x : (P1Cobordism.cylinder sphere).bordism.carrier)
    (u : TangentSpace (𝓡∂ 3) x) (i : Fin 3) :
    ((P1Cobordism.cylinder sphere).p1Structure.toFun x (0, u) i).im = 0 :=
  Complex.ofReal_im _

end BordismB.P1CylinderSanity

end
