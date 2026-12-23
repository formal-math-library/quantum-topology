/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.BangleBasis
import Canon.Other.Proofs.Lemmas.Skein.MarkedSpecialization
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.SpanningGeneralPosition

/-!
# The algebra of links at `q = 1`

When all marked points are on the boundary, forgetting the crossing data identifies the Muller
algebra of links over `ℤ` at `v = 1` with the classical skein algebra.  So Muller's comparison of
skein and cluster algebras applies to the classical algebra, in which bangles and bracelets are
bases.

## Main results

* `Canon.MarkedSurface.exists_ringEquiv_classical`: forgetting crossing data is an isomorphism.
-/

noncomputable section

namespace Canon.MarkedSurface

open CurveDiagram

variable {S : MarkedSurface}

/-- **The algebra of links at `q = 1` is the classical skein algebra**, a link going to its
diagram. -/
theorem exists_ringEquiv_classical (hS : S.BoundaryMarked)
    (hS₁ : ¬S.HasOncePuncturedSphereComponent) :
    ∃ ψ : MullerAlgebra S ℤ 1 ≃+* ClassicalSkeinAlgebra S,
      ∀ L, ψ (MullerAlgebra.mk ℤ 1 L) = ClassicalSkeinAlgebra.mk L.toCurveDiagram := by
  classical
  obtain ⟨ψ, hψr, hψ⟩ := MullerAlgebra.exists_forget S (1 : ℤˣ) (RingHom.id ℤ) rfl
  obtain ⟨Φ, hΦ⟩ := exists_linearMap_mk_eq_value hS₁
  let r : CurveDiagram S → MullerAlgebra S ℤ 1 := fun A =>
    if h : A.IsCrossingless ∧ A.IsIrreducible then MullerAlgebra.mk ℤ 1 h.1.flatLink else 0
  have hr : ∀ A B : CurveDiagram S, A.IsIsotopic B → r A = r B := fun A B h => by
    by_cases hA : A.IsCrossingless ∧ A.IsIrreducible
    · have hB := hA.2.of_isIsotopic h
      simp only [r, dif_pos hA, dif_pos (show B.IsCrossingless ∧ B.IsIrreducible from ⟨hB.1, hB⟩)]
      exact MullerAlgebra.mk_eq_of_isHomotopic
        (IsCrossingless.flatLink_isHomotopic_of_isIsotopic h hA.1 hB.1)
    · have hB : ¬(B.IsCrossingless ∧ B.IsIrreducible) := fun hB => hA
        ⟨(hB.2.of_isIsotopic (.symm _ _ h)).1, hB.2.of_isIsotopic (.symm _ _ h)⟩
      simp only [r, dif_neg hA, dif_neg hB]
  -- a section of the value, on the classes of irreducible diagrams
  let s : ClassModule S →ₗ[ℤ] MullerAlgebra S ℤ 1 :=
    Finsupp.linearCombination ℤ (Quot.lift r hr)
  let g : MullerAlgebra S ℤ 1 →ₗ[ℤ] MullerAlgebra S ℤ 1 :=
    s.comp (Φ.comp ψ.toAddMonoidHom.toIntLinearMap)
  have hg : g = LinearMap.id := by
    refine LinearMap.ext_on (MullerAlgebra.span_irreducible S ℤ 1 hS) ?_
    rintro _ ⟨L, ⟨hL, hL0⟩, rfl⟩
    show s (Φ (ψ (MullerAlgebra.mk ℤ 1 L))) = MullerAlgebra.mk ℤ 1 L
    rw [hψ, hΦ, value_of_isCrossingless hL.1, hL.crossinglessValue_eq]
    simp only [s, r, Finsupp.linearCombination_single, one_smul,
      dif_pos (show L.IsCrossingless ∧ L.IsIrreducible from ⟨hL.1, hL⟩)]
    exact MullerAlgebra.mk_eq_of_isHomotopic (.of_eq rfl
      (hL.1.flatLink_isOver.trans
        (funext fun _ => funext₂ fun _ _ => eq_false (Link.not_isOver_of_const hL0)).symm))
  have hinj : Function.Injective ψ := fun a b h => by
    simpa [g] using congrArg (fun f : _ →ₗ[ℤ] _ => f a) hg.symm |>.trans
      ((congrArg (fun x => s (Φ x)) h).trans (congrArg (fun f : _ →ₗ[ℤ] _ => f b) hg))
  have hsurj : Function.Surjective ψ := fun x => by
    have hle : Submodule.span ℤ (Set.range (IntegerLamination.bangle (S := S))) ≤
        ψ.range.toAddSubgroup.toIntSubmodule := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨μ, rfl⟩
      change μ.bangle ∈ ψ.range
      rw [IntegerLamination.bangle, IntegerLamination.classicalProduct]
      refine prod_mem fun i _ => ?_
      have hi : ClassicalSkeinAlgebra.mk (μ.single i) ∈ ψ.range :=
        ⟨_, hψ (μ.componentLink i)⟩
      cases μ.isArc i <;> simpa using pow_mem hi _
    rw [IntegerLamination.span_range_bangle] at hle
    exact hle (Submodule.mem_top (x := x))
  exact ⟨RingEquiv.ofBijective ψ ⟨hinj, hsurj⟩, hψ⟩

end Canon.MarkedSurface

end
