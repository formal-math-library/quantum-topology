/-
The genus of a surface with the opposite orientation.
-/
import Canon.Bordism.GlueAlong
import Canon.Lemmas.Bordism.HandledCount
import Canon.Lemmas.Surface.TorusOrientation
import Canon.Lemmas.Topology.PlanarSign

/-!
# The genus of a surface with the opposite orientation

A surface and its mirror image have the same components and the same genera.  The surface with
the opposite orientation has the same underlying space and the same collar, but its boundary
circles are parametrised compatibly with the opposite orientation of the boundary, so they run
backwards: the degrees of a class along them change their signs, and the classes with degree zero
along all the boundary circles are the same.

## Main results

* `Bruschlinsky.degree_comp_invMap`: running a circle backwards changes the signs of the degrees
  along it.
* `BordismB.ClosedOrientedManifold.IsParam.comp_invMap`: a parametrisation of a component of the
  manifold with the opposite orientation, run backwards, parametrises the component of the
  manifold.
* `BordismB.genus_opposite`: the genus of a component of the surface with the opposite
  orientation is its genus in the surface.
* `BordismB.Hom.compCount_opposite`, `BordismB.Hom.genusSum_opposite`: the number of components
  and the sum of the genera of a class of surfaces do not change under reversal of the
  orientation.
-/

open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory Module

noncomputable section

namespace Bruschlinsky

/-- Running a circle backwards changes the signs of the degrees along it. -/
theorem degree_comp_invMap {X : Type*} [TopologicalSpace X] (γ : C(Circle, X)) (α : H1 X) :
    degree (γ.comp Circle.invMap) α = -degree γ α := by
  obtain ⟨u, rfl⟩ := cls_surjective α
  have h : Circle.degree Circle.invMap = -1 := by
    have h' := Circle.degree_invMap_comp (ContinuousMap.id Circle)
    rwa [ContinuousMap.comp_id, Circle.degree_id] at h'
  rw [degree_cls, degree_cls, ← ContinuousMap.comp_assoc, Circle.degree_comp, h, mul_neg, mul_one]

end Bruschlinsky

namespace BordismB

open Bruschlinsky ClosedOrientedManifold

variable {N : ClosedOrientedManifold 1}

/-- A parametrisation of a component of the manifold with the opposite orientation, run
backwards, parametrises the component of the manifold. -/
theorem ClosedOrientedManifold.IsParam.comp_invMap {c : ConnectedComponents N.carrier}
    {φ : C(Circle, N.carrier)} (h : IsParam N.reverse c φ) :
    IsParam N c (φ.comp Circle.invMap) := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hφ : (-circle.orientation).Preserves N.orientation φ :=
    Manifold.Orientation.neg_preserves_iff.2 h.preserves
  let ι : circle.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ circle.carrier :=
    show Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle from
      { toEquiv := Equiv.inv Circle
        contMDiff_toFun := contMDiff_id.inv
        contMDiff_invFun := contMDiff_id.inv }
  have hι : circle.orientation.Preserves (-circle.orientation) ι :=
    Surface.reverses_circleOrientation_inv
  let φ₀ : circle.carrier → N.carrier := φ
  refine ⟨h.injective.comp inv_injective, ?_, fun z => ?_, fun z => ?_⟩
  · exact ((Equiv.inv Circle).surjective.range_comp φ).trans h.range_eq
  · exact IsLocalDiffeomorphAt.comp (𝓡 1) N.carrier (ι.isLocalDiffeomorph z)
      (h.isLocalDiffeomorph (ι z))
  · exact Manifold.Orientation.PreservesAt.comp (f := ι) (g := φ₀) (x := z)
      (hφ (ι z)) (hι z)
      ((h.isLocalDiffeomorph.contMDiff.mdifferentiable hn) (ι z))
      ((ι.contMDiff.mdifferentiable hn) z)

/-- The boundary circles of the surface with the opposite orientation run backwards: the degree
of a class along each of them is the opposite of its degree along the boundary circle of the
surface. -/
theorem degree_endCircles_opposite (S : BordismB (empty 1) N)
    (j : ConnectedComponents N.carrier) (α : H1 S.carrier) :
    degree (endCircles S.opposite (Sum.inr j)) α = -degree (endCircles S (Sum.inr j)) α := by
  have h : IsParam N j ((N.reverse.param j).comp Circle.invMap) :=
    (N.reverse.isParam_param j).comp_invMap
  have h' := h.degree_comp_eq (Colouring.outMap S) α
  have h2 : degree (((Colouring.outMap S).comp (N.reverse.param j)).comp Circle.invMap) α =
      -degree ((Colouring.outMap S).comp (N.reverse.param j)) α :=
    degree_comp_invMap _ α
  exact neg_eq_iff_eq_neg.1 (h2.symm.trans h')

/-- The classes with degree zero along the boundary circles of the surface with the opposite
orientation are those of the surface. -/
theorem kernel_endCircles_opposite (S : BordismB (empty 1) N) :
    (kernel (endCircles S.opposite) : Submodule ℤ (H1 S.carrier)) = kernel (endCircles S) := by
  refine Submodule.ext fun α => ⟨fun h => mem_kernel.2 ?_, fun h => mem_kernel.2 ?_⟩
  · rintro (i | j)
    · exact isEmptyElim (i : ConnectedComponents (empty 1).carrier)
    · exact neg_eq_zero.1
        ((degree_endCircles_opposite S j α).symm.trans (mem_kernel.1 h (Sum.inr j)))
  · rintro (i | j)
    · exact isEmptyElim (i : ConnectedComponents (empty 1).carrier)
    · exact (degree_endCircles_opposite S j α).trans
        (neg_eq_zero.2 (mem_kernel.1 h (Sum.inr j)))

/-- The classes of maps to the circle on a component of the surface with the opposite
orientation with degree zero along the boundary circles are those of the surface. -/
theorem genusModule_opposite (S : BordismB (empty 1) N) (c : ConnectedComponents S.carrier) :
    (genusModule S.opposite c : Submodule ℤ (H1 S.carrier)) = genusModule S c :=
  congrArg (fun K : Submodule ℤ (H1 S.carrier) => K ⊓ supported (ConnectedComponents.mk ⁻¹' {c}))
    (kernel_endCircles_opposite S)

/-- The genus of a component of the surface with the opposite orientation is its genus in the
surface: a surface and its mirror image have the same genus. -/
theorem genus_opposite (S : BordismB (empty 1) N) (c : ConnectedComponents S.carrier) :
    genus S.opposite c = genus S c :=
  congrArg (fun K : Submodule ℤ (H1 S.carrier) => finrank ℤ K / 2) (genusModule_opposite S c)

/-- The classes of surfaces with the opposite orientation have as many components. -/
theorem Hom.compCount_opposite (s : Hom (empty 1) N) :
    Hom.compCount (show 𝟙_ _ ⟶ N.reverse from s.opposite) =
      Hom.compCount (show 𝟙_ _ ⟶ N from s) := by
  induction s using Quotient.inductionOn with
  | _ S => rfl

/-- The sum of the genera of the components of a class of surfaces does not change when the
orientation is reversed. -/
theorem Hom.genusSum_opposite (s : Hom (empty 1) N) :
    Hom.genusSum (show 𝟙_ _ ⟶ N.reverse from s.opposite) =
      Hom.genusSum (show 𝟙_ _ ⟶ N from s) := by
  induction s using Quotient.inductionOn with
  | _ S => exact Finset.sum_congr rfl fun c _ => genus_opposite S c

end BordismB
