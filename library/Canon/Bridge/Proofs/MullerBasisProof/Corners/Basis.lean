/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.MullerBasisProof.Corners.CornerData
import Canon.Bridge.Proofs.MullerBasisProof.Corners.FamilyBasis
import Canon.Lemmas.Skein.MullerBasisProof.Reduction.Boundaryless

/-!
# Müller's basis theorem for a glued space of ideal triangles

The classes of the arcs around the cusps exist, so the diagrams of Müller's basis give a basis
of the reduced stated skein algebra of every space glued from finitely many ideal triangles.

## Main statements

* `Skein.ReducedStatedSkein.mullerBasis_basis_idealRealization`: the theorem.
-/

universe u t

open scoped Manifold ContDiff
open Set Surface

noncomputable section

namespace Skein.ReducedStatedSkein

/-- **Müller's basis theorem for a glued space of ideal triangles.** -/
theorem mullerBasis_basis_idealRealization {F : Type u} {E : Type t} [Finite F]
    {side : F → Fin 3 → E} [hs : Fact (SideLeTwo side)] (hsurj : ∀ e, ∃ f k, side f k = e)
    (R : Type*) [CommRing R] (r : Rˣ) :
    LinearIndependent R
        (fun x : mullerBasis (IdealRealization.orientation (side := side)) R r =>
          (x : ReducedStatedSkein (IdealRealization.orientation (side := side)) R r)) ∧
      Submodule.span R (mullerBasis (IdealRealization.orientation (side := side)) R r) = ⊤ := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · have := Module.subsingleton R
      (ReducedStatedSkein (IdealRealization.orientation (side := side)) R r)
    exact ⟨linearIndependent_of_subsingleton, Subsingleton.elim _ _⟩
  rcases isEmpty_or_nonempty F with hF | hF
  · have := IdealRealization.t2Space hs.out
    exact mullerBasis_basis_of_boundary_eq_empty _ (eq_empty_of_forall_notMem fun z _ => by
      obtain ⟨f, -⟩ := Quot.exists_rep z |>.choose
      exact isEmpty_iff.1 hF f) R r
  · obtain ⟨v, C, hC⟩ := exists_isCornerClasses hsurj r (R := R)
    exact hC.mullerBasis_basis

end Skein.ReducedStatedSkein
