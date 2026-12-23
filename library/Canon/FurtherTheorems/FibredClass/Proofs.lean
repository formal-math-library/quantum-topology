/-
The real fibred classes of a 3-manifold fill the open cones over faces of the Thurston norm ball:
proofs.
-/
import Canon.Lemmas.FurtherTheorems.FibredClass.Proofs.Fibred
import Canon.FurtherTheorems.FibredClass.Statements

/-!
# Real fibred classes and the Thurston norm ball: proofs

## Main results

* `FurtherTheorems.FibredClass.setOf_isFibred_eq_iUnion_proved`
-/

open Manifold3
open scoped Manifold ContDiff

namespace FurtherTheorems.FibredClass

/-- **The real fibred classes fill the open fibred cones** (Thurston).  Let `N` be a compact,
connected, orientable 3-manifold whose Thurston norm is not identically zero.  There are finitely
many top-dimensional faces `F₁, …, F_k` of the Thurston norm ball, possibly none, such that a class
in `H¹(N; ℝ)` is represented by a non-degenerate closed one-form if and only if it lies in the
open cone over one of them.

Route: near a fibred class there are fibred integral classes, after Tischler, and the norm is
additive there, `IsPositiveAlong.seminorm_add`; so the class lies in the open cone over a face that
has fibred integral classes in its cone, `exists_isFibredFace`.  For the converse Thurston moves a
surface of least norm until it is tangent to the fibres at saddles only, by a theorem of Roussarie
and himself, and adds the form dual to it.  Departure: that theorem is not used.  A class in the
open cone over such a face is seen as a height on the universal covering.  The monodromy of a fibre
is isotopic to a homeomorphism that permutes annuli and pieces, and that is of finite order or
pseudo-Anosov on the pieces, `exists_isReduced` and `IsCut.exists_isPieceModel`.  The height rises
along the orbits over the pieces, `exists_forall_add_le_of_isPieceModel`, and, after a twist of the
annuli, along all orbits, `exists_rising_lift`.  A class whose height rises along all orbits is
fibred, `IsHeight.isFibred_of_isotopicThrough`. -/
theorem setOf_isFibred_eq_iUnion_proved
    {N : Type} [TopologicalSpace N] [T2Space N] [SecondCountableTopology N] [CompactSpace N]
    [ConnectedSpace N] [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N]
    (o : Manifold.Orientation (𝓡∂ 3) N) (x₀ : N) :
    ∃ p : Seminorm ℝ (RealFirstCohomology N x₀), IsThurstonSeminorm p ∧
      (∀ q : Seminorm ℝ (RealFirstCohomology N x₀), IsThurstonSeminorm q → q = p) ∧
      (p ≠ 0 → ∃ 𝓕 : Set (Set (RealFirstCohomology N x₀)), 𝓕.Finite ∧
        (∀ F ∈ 𝓕, p.IsTopDimensionalFace F) ∧
        {v | IsFibred v} = ⋃ F ∈ 𝓕, Seminorm.openConeOver F) :=
  setOf_isFibred_eq_iUnion_of_subset o x₀ fun _ _ hF _ => isFibred_of_mem_openConeOver hF

end FurtherTheorems.FibredClass
