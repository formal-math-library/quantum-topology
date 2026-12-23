import Canon.CobordismProgram.Excision.Proofs.ConstantTarget
import Canon.HigherCat.Adjoints
import Canon.HigherCat.InvertibleObj
import Canon.Lemmas.CategoryTheory.TensorInverse
import Canon.Lemmas.CobordismLow.DimensionOne.FullyDualizable
import Canon.Lemmas.HigherCat.AdjunctionUnit
import Canon.Lemmas.HigherCat.HoMonoidalBraided

/-!
# Grouplike Γ-spaces have duals

A special `Γ`-space all of whose objects are invertible, regarded as an `(∞, n)`-category, has
duals: an inverse for the monoidal product is a dual, and in a constant diagram every morphism
is an identity up to paths.

## Main results

* `CobordismProgram.isDualizable_of_isInvertibleObj`
* `CobordismProgram.hasDuals_constantTarget`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat CobordismLow
open CobordismLow.DualLink
open HigherCat.NUpleSimplicialSpace

namespace CobordismProgram

/-- An invertible object of a symmetric monoidal Segal space has a dual in the homotopy
category. -/
theorem isDualizable_of_isInvertibleObj {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1}
    (hC : IsSymmetricMonoidal C) {x : (C.obj (1 : ℕ)).Obj} (h : IsInvertibleObj C x) :
    IsDualizable hC x := by
  let m : MonoidalCategory (hoCat (C.obj (1 : ℕ))) := (segalDiagram_hoDiagram hC).monoidalCategory
  let s : SymmetricCategory (hoCat (C.obj (1 : ℕ))) :=
    (segalDiagram_hoDiagram hC).symmetricCategory
  obtain ⟨⟨-, τ, ε, -, -, -⟩⟩ := nonempty_inducedComparisons_hoDiagram hC
  obtain ⟨y, p, e, hx, hy, hxy⟩ := h
  obtain ⟨ix⟩ := nonempty_iso_of_isEquivalentObj hx
  obtain ⟨iy⟩ := nonempty_iso_of_isEquivalentObj hy
  obtain ⟨ixy⟩ := nonempty_iso_of_isEquivalentObj hxy
  have hf : (TensorCat.foldMorphism : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ)) =
      SegalGamma.ofFun ![1, 1] := SegalGamma.hom_ext (by decide)
  have hu : (TensorCat.unitMorphism : @Quiver.Hom SegalGamma _ (0 : ℕ) (1 : ℕ)) =
      SegalGamma.unitHom (1 : ℕ) := SegalGamma.hom_ext (by decide)
  have t := τ.app (hoCat.mk p)
  have u := ε.app (hoCat.mk e)
  rw [hoCat.map_obj_mk] at u
  simp only [Functor.comp_obj, Functor.prod'_obj, hoCat.map_obj_mk] at t
  rw [← hu] at u
  rw [← hf] at t
  let i : hoCat.mk x ⊗ hoCat.mk y ≅ 𝟙_ (hoCat (C.obj (1 : ℕ))) :=
    (ix.symm ⊗ᵢ iy.symm) ≪≫ t ≪≫ ixy ≪≫ u.symm
  obtain ⟨q, -, -⟩ := ExactPairing.exists_of_tensorIso i.symm ((β_ _ _) ≪≫ i)
  exact (isDualizable_iff_hasRightDual hC x).2 ⟨@HasRightDual.mk _ _ m _ _ q⟩

variable {D : SegalGamma ⥤ SSet.{0}}

/-- A special `Γ`-space with invertible objects has duals in every dimension. -/
theorem hasDuals_constantTarget (hD : IsSegalSpecial D)
    (hG : ∀ x, IsInvertibleObj (constantTarget 1 D) x) (n : ℕ) :
    HasDuals (constantTarget n D) := by
  have h₁ := (hasDuals_iff_forall_isDualizable
    (isSymmetricMonoidalComplete_constantTarget hD 1).1).2 fun x =>
      isDualizable_of_isInvertibleObj _ (hG x)
  refine ⟨?_, fun j _ _ f => ?_⟩
  swap
  · -- every morphism of a constant diagram is an identity, adjoint to itself
    let Y := (NUpleSimplicialSpace.const n (D.obj (1 : ℕ))).cells j
    have h := exists_simplex_edges_degenerateSimplex (cell := UnitCounitCell Y) Y f
      (unitCounitCell_degenerateSimplex (Y := Y) f) 1 2 2 3
    exact ⟨⟨f, h⟩, ⟨f, h⟩⟩
  exact h₁.1

end CobordismProgram
