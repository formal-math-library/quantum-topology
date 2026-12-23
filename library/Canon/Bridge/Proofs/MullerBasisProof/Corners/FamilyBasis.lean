/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.MullerBasisProof.Corners.Realisation

/-!
# Müller's basis from the classes of the corner arcs

Let the classes of the arcs around the cusps of a glued space of ideal triangles be given.  The
diagrams of Müller's basis then are, up to units, exactly the products of arcs with the states
`-` and of plus diagrams from which none of these arcs can be cancelled: these products span, and
their weights, the totals of the plus diagram less those of the arcs, are pairwise different.

## Main statements

* `Skein.IsCornerClasses.mullerBasis_basis`: Müller's basis is a basis.
-/

universe u t

open scoped Manifold ContDiff
open Set Function MulAction Surface Surface.IdealRealization Surface.ClosurePattern

noncomputable section

namespace Skein.IsCornerClasses

variable {F : Type u} {E : Type t} [Finite F] [Nonempty F] {side : F → Fin 3 → E}
  [hs : Fact (SideLeTwo side)] {hsurj : ∀ e, ∃ f k, side f k = e} {R : Type*} [CommRing R]
  [Nontrivial R] {r : Rˣ} {v : BoundarySide side → E → ℤ}
  {C : BoundarySide side → ℤˣ → ReducedStatedSkein (orientation (side := side)) R r}

/-- **Müller's basis is a basis**, given the classes of the corner arcs. -/
theorem mullerBasis_basis (hC : IsCornerClasses hsurj r v C) :
    LinearIndependent R
        (fun x : ReducedStatedSkein.mullerBasis (orientation (side := side)) R r =>
          (x : ReducedStatedSkein (orientation (side := side)) R r)) ∧
      Submodule.span R (ReducedStatedSkein.mullerBasis (orientation (side := side)) R r) = ⊤ := by
  classical
  have := Fintype.ofFinite F
  constructor
  · choose T hT hx using fun x : ReducedStatedSkein.mullerBasis
      (orientation (side := side)) R r => x.2
    choose L ν hν hL hmk hst using fun x => hC.exists_decomposition (hT x)
    refine hC.isCornerFamily.linearIndependent_of_weight_injective (L := L) (ν := ν) hν
      (fun x => by rw [hx x]; exact hmk x) fun x y hxy => ?_
    obtain ⟨e1, hperm⟩ := eq_and_perm_of_cornerWeight_eq (y := cornerExcess side) hC.excess_eq_two
      (fun p q hpq d hd => hC.excess_eq_zero q d fun hd' => hpq (eq_of_mem_cuspCorners hd hd'))
      (cornerExcess_nonneg (hν x)) (cornerExcess_nonneg (hν y)) (hL x) (hL y) hxy
    have h1 := hst x
    rw [e1, (hperm.map v).sum_eq, show {b | b ∈ L x} = {b | b ∈ L y} from
      Set.ext fun b => hperm.mem_iff] at h1
    refine Subtype.ext ?_
    rw [hx x, hx y]
    exact h1.reducedClass_eq (hst y)
  · refine eq_top_iff.2 ?_
    rw [← hC.isCornerFamily.span_cornerProduct_eq_top
      (fun ν => ∑ d, (cornerExcess side ν d).toNat)
      (fun b ν => ∃ d ∈ cuspCorners hs.out b, cornerExcess side ν d ≤ 0)
      fun b ν hν hred => by
        push Not at hred
        exact ⟨hC.sub_mem_plusTypes hν hred, sum_toNat_sub_lt hC.excess_eq_two
          (fun d hd => hC.excess_eq_zero b d hd) (cuspCorners_nonempty hs.out b) hred⟩,
      Submodule.span_le]
    rintro z ⟨L, ν, hν, hL, rfl⟩
    obtain ⟨T, hT, u, hu⟩ := hC.exists_isMullerDiagram hν hL
    rw [SetLike.mem_coe, show _ = u • reducedClass r T from hu.symm, Units.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨T, hT, rfl⟩)

end Skein.IsCornerClasses
