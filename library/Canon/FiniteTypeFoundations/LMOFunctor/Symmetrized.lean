/-
Preimages of series on a skeleton under symmetrisation followed by closing.
-/
import Canon.FiniteTypeFoundations.LMOFunctor.OpenDiagrams
import Canon.Jacobi.SkeletonSpace
import Canon.Jacobi.Symmetrization
import Canon.Lemmas.Jacobi.CloseStrands
import Canon.Lemmas.Jacobi.CompletedSymmetrization
import Canon.Lemmas.Jacobi.Forest.PBWFiltration

/-!
# The inverse of symmetrisation on a skeleton with circles

On intervals the symmetrisation `χ` is invertible.  On circles its composite with the closing of
intervals is onto, and its kernel is spanned by link relations; so a series on a skeleton has
preimages among series of open diagrams, one for each choice modulo these relations.

## Main definitions

* `FiniteTypeFoundations.symmetrizeClose closed`: `χ` followed by the closing of the circles.
* `FiniteTypeFoundations.IsSymmetrizedLift closed Z G`: `G` represents `χ⁻¹ Z`.
* `FiniteTypeFoundations.openSeries Z`: the series `χ⁻¹ Z` of a series on intervals.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi

variable {X : Type} [Fintype X] [DecidableEq X]

/-- The symmetrisation along all colours, onto intervals, followed by the closing of those
intervals that are circles of the skeleton. -/
def symmetrizeClose (closed : X → Bool) :
    TangleSpace ℚ (fun _ : X => SiteKind.asterisk) →ₗ[ℚ] TangleSpace ℚ (skeletonKinds closed) :=
  (TangleSpace.closeStrands ℚ (fun _ : X => SiteKind.interval) (skeletonKinds closed)
      (fun x => by cases h : closed x <;> simp [skeletonKinds, h])).comp
    (symmetrization ℚ (Finset.univ : Finset X).toList (fun _ : X => SiteKind.asterisk)
      (fun _ : X => SiteKind.interval) (Finset.nodup_toList _) (fun _ _ => ⟨rfl, rfl⟩)
      (fun t ht => absurd (Finset.mem_toList.2 (Finset.mem_univ t)) ht))

/-- `IsSymmetrizedLift closed Z G`: the series `G` of open diagrams coloured by the components of
the skeleton is a value of `χ⁻¹ Z` for the series `Z` on the skeleton, that is, placing its legs
in all orders on intervals, averaging and closing the circles gives `Z`.  For a skeleton of
intervals it is `χ⁻¹ Z`; on circles it is determined modulo link relations.

See more: chm-functorial-lmo-invariant p.16
Convention: `χ⁻¹` of a skeleton with circles has its values modulo link relations, so it is given here by its representatives, with no choice of one. -/
def IsSymmetrizedLift (closed : X → Bool)
    (Z : GradedCompletion.space (TangleSpace.degreePart ℚ (skeletonKinds closed)))
    (G : GradedCompletion.space (TangleSpace.degreePart ℚ (fun _ : X => SiteKind.asterisk))) :
    Prop :=
  ∀ d, symmetrizeClose closed (G.1 d) = Z.1 d

/-- The symmetrisation along all the colours onto intervals is bijective (Poincaré–Birkhoff–Witt). -/
theorem symmetrization_univ_bijective :
    Function.Bijective (symmetrization ℚ (Finset.univ : Finset X).toList
      (fun _ : X => SiteKind.asterisk) (skeletonKinds fun _ : X => false) (Finset.nodup_toList _)
      (fun _ _ => ⟨rfl, rfl⟩)
      (fun t ht => absurd (Finset.mem_toList.2 (Finset.mem_univ t)) ht)) :=
  (symmetrizationEquiv ℚ (Finset.univ : Finset X).toList (fun _ : X => SiteKind.asterisk)
    (skeletonKinds fun _ : X => false) (Finset.nodup_toList _) (fun _ _ => ⟨rfl, rfl⟩)
    (fun t ht => absurd (Finset.mem_toList.2 (Finset.mem_univ t)) ht)
    (fun _ h => nomatch h)).bijective

/-- The Poincaré–Birkhoff–Witt isomorphism `χ : A(X) ≅ A(↑^X)` for all the colours. -/
def intervalEquiv :
    TangleSpace ℚ (fun _ : X => SiteKind.asterisk) ≃ₗ[ℚ]
      TangleSpace ℚ (skeletonKinds fun _ : X => false) :=
  LinearEquiv.ofBijective _ symmetrization_univ_bijective

/-- The inverse isomorphism keeps the degree. -/
theorem intervalEquiv_symm_mem_degreePart {d : ℕ}
    {y : TangleSpace ℚ (skeletonKinds fun _ : X => false)}
    (hy : y ∈ TangleSpace.degreePart ℚ (skeletonKinds fun _ : X => false) d) :
    intervalEquiv.symm y ∈ TangleSpace.degreePart ℚ (fun _ : X => SiteKind.asterisk) d := by
  refine TangleSpace.mem_degreePart_of_map_mem intervalEquiv.toLinearMap (fun e x hx => ?_)
    intervalEquiv.injective (by simpa using hy)
  exact symmetrization_mem_span (l := (Finset.univ : Finset X).toList)
    (κ := fun _ : X => SiteKind.asterisk) (κ' := skeletonKinds fun _ : X => false)
    (Finset.nodup_toList _) (fun _ _ => ⟨rfl, rfl⟩)
    (fun t ht => absurd (Finset.mem_toList.2 (Finset.mem_univ t)) ht)
    (P := fun D => D.degree = e) (fun _ _ _ h _ => h) hx

/-- The series `χ⁻¹ Z` of a series `Z` of Jacobi diagrams on intervals indexed by `X`: in every
degree the combination of diagrams with legs coloured by `X` that placing the legs in all orders
on the intervals and averaging sends to that term of `Z`.

See more: chm-functorial-lmo-invariant p.16
Convention: the inverse of the isomorphism `χ_S`, extended degree by degree, for `S = X` and no other skeleton or colours, with values among the series that may have components without legs. -/
def openSeries
    (Z : GradedCompletion.space (TangleSpace.degreePart ℚ (skeletonKinds fun _ : X => false))) :
    JacobiSeries ℚ X :=
  ofOpenSeries X
    ⟨fun d => intervalEquiv.symm (Z.1 d), fun d => intervalEquiv_symm_mem_degreePart (Z.2 d)⟩

end FiniteTypeFoundations

end
