/-
Tests of the functor that forgets p₁-structures.
-/
import Canon.Bordism.P1.Forget
import Canon.Lemmas.Bordism.P1.SurfaceStructure
import Canon.Lemmas.Manifold.P1Sphere
import Canon.Lemmas.FurtherNotions.P1Number.Caps

/-!
# Tests of the functor that forgets `p₁`-structures

Every closed oriented surface and every oriented bordism is a value of the functor: `p₁`-structures
always exist, on a bordism also with given restrictions to its ends.
-/

noncomputable section

namespace BordismB.P1ForgetSanity

open CategoryTheory MonoidalCategory Manifold

variable {M N P : P1Surface}

/-- The morphism of a bordism with `p₁`-structure goes to that of the oriented bordism. -/
theorem forgetFunctor_map_mk (W : P1Cobordism M N) :
    P1Surface.forgetFunctor.map (P1CobordismClass.mk W : M ⟶ N) = Hom.mk W.bordism :=
  rfl

/-- Every closed oriented surface has a `p₁`-structure. -/
theorem surjective_obj : Function.Surjective P1Surface.forgetFunctor.obj := fun M =>
  (nonempty_p1Structure M).elim fun α => ⟨⟨M, α⟩, rfl⟩

/-- Every oriented bordism has a `p₁`-structure with the given restrictions to its ends. -/
theorem surjective_map (M N : P1Surface) :
    Function.Surjective (P1Surface.forgetFunctor.map : (M ⟶ N) → _) := fun f => by
  obtain ⟨W, rfl⟩ := Hom.exists_rep f
  obtain ⟨X, rfl⟩ := FurtherNotions.P1.exists_p1Cobordism (M := M) (N := N) W
  exact ⟨P1CobordismClass.mk X, rfl⟩

/-- The functor takes the symmetry to the symmetry. -/
theorem forgetFunctor_map_braiding (M N : P1Surface) :
    P1Surface.forgetFunctor.map (β_ M N).hom =
      ((β_ M.manifold N.manifold).hom : M.manifold ⊗ N.manifold ⟶ N.manifold ⊗ M.manifold) :=
  rfl

/-- Different mapping cylinders go to different morphisms: the functor is not constant. -/
theorem forgetFunctor_map_braiding_ne (M : P1Surface) [Nonempty M.manifold.carrier] :
    P1Surface.forgetFunctor.map (β_ M M).hom ≠ P1Surface.forgetFunctor.map (𝟙 (M ⊗ M)) :=
  Hom.ofDiffeo_sumComm_ne_id M.manifold

/-- The sphere with the `p₁`-structure of its embedding in `ℝ³`. -/
def sphere : P1Surface where
  manifold := { carrier := P1Sphere.S2, orientation := sphereOrientation 2 }
  p1Structure := P1Sphere.sphere

/-- The sphere with that structure turned by a diagonal matrix. -/
def turnedSphere : P1Surface where
  manifold := { carrier := P1Sphere.S2, orientation := sphereOrientation 2 }
  p1Structure := P1Sphere.sphere.twist (fun _ => P1Sphere.turn) continuous_const
    fun _ => P1Sphere.hasPosDet_turn

/-- The two spheres differ, and the functor takes them to the same surface. -/
theorem sphere_ne_turnedSphere : sphere ≠ turnedSphere ∧
    P1Surface.forgetFunctor.obj sphere = P1Surface.forgetFunctor.obj turnedSphere := by
  refine ⟨fun h => ?_, rfl⟩
  have h₁ : P1Sphere.sphere.toFun P1Sphere.pole (Pi.single 0 1, 0) 0 = 1 := by
    refine (congrFun (P1Sphere.sphere_apply P1Sphere.pole (Pi.single 0 1) 0) 0).trans ?_
    rw [map_zero]
    simp [P1Sphere.toC, P1Sphere.pole]
  have h₂ := congrArg (fun α => α.toFun P1Sphere.pole (Pi.single 0 1, 0) 0)
    (eq_of_heq (P1Surface.mk.inj h).2)
  change _ = (P1Sphere.turn.mulVec (P1Sphere.sphere.toFun P1Sphere.pole (Pi.single 0 1, 0))) 0 at h₂
  rw [P1Sphere.turn, Matrix.mulVec_diagonal, h₁] at h₂
  exact absurd (congrArg Complex.re h₂) (by simp)

end BordismB.P1ForgetSanity

end
