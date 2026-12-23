/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FurtherTheory.ConnectedPart
import Canon.Lemmas.Jacobi.Forest.PBWFiltration
import Canon.Lemmas.Jacobi.SymmetrizationLegCount
import Canon.Lemmas.SkeinStructure.LoopExpansion.ColouredPrimitive

/-!
# The connected elements are the primitive ones

The page states that the primitive elements of the Hopf algebra of Jacobi diagrams, with legs on
oriented intervals and free legs of given colours, are the linear combinations of connected
diagrams.  We prove this over every field of characteristic zero.

## Main definitions

* `Checks.ConnectedElements.coproduct`: the coproduct of the page, which distributes the components
  of a diagram over the two factors in all possible ways.

## Main results

* `Checks.ConnectedElements.mem_connectedPart_iff`: an element is connected exactly when its
  coproduct is `x ⊗ 1 + 1 ⊗ x`, where `1` is the empty diagram.

## See more

* I. Moffatt, *The Aarhus integral and the μ-invariants*, §3
-/

open scoped TensorProduct

noncomputable section

namespace Checks.ConnectedElements

open Jacobi TangleSpace TangleDiagram FurtherTheory SkeinStructure.LoopExpansion

variable {k : Type*} [Field k] {S : Type} {κ : S → SiteKind}

/-- The coproduct of the page: the sum, over all ways of distributing the components of a diagram
over two diagrams, of the tensor products of these. -/
def coproduct (hκ : ∀ s, κ s ≠ SiteKind.circledAsterisk) :
    TangleSpace k κ →ₗ[k] TangleSpace k κ ⊗[k] TangleSpace k κ :=
  splitMap hκ (TensorProduct.mk k _ _)

/-- Connected elements are primitive. -/
theorem coproduct_of_mem (hκ : ∀ s, κ s ≠ SiteKind.circledAsterisk) {x : TangleSpace k κ}
    (hx : x ∈ connectedPart k κ) :
    coproduct hκ x = x ⊗ₜ of k κ (empty S) + of k κ (empty S) ⊗ₜ x := by
  refine LinearMap.eqOn_span (f := coproduct hκ) (g := (TensorProduct.mk k _ _).flip
    (of k κ (empty S)) + TensorProduct.mk k _ _ (of k κ (empty S))) ?_ hx
  rintro _ ⟨D, hD, rfl⟩
  rw [coproduct, splitMap_of, splitSum_of_connected _ D hD]
  rfl

section Free

variable [CharZero k] [Fact (∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.asterisk)]

/-- When all legs are free, an element which the splittings double is connected. -/
theorem mem_connectedPart_of_splitDouble (hast : ∀ s, κ s = SiteKind.asterisk)
    {x : TangleSpace k κ} (h : ColouredPrimitive.splitDouble k κ x = (2 : k) • x) :
    x ∈ connectedPart k κ := by
  let f := ColouredPrimitive.splitDouble k κ
  have h1 : ∀ y : TangleSpace k κ, y ∈ connectedPart k κ ⊔
      (⨆ μ ≠ (2 : k), Module.End.eigenspace f μ) := fun y => by
    induction y using TangleSpace.induction_on with
    | h0 => exact zero_mem _
    | hof D =>
      by_cases hD : D.colourCount = 2
      · exact Submodule.mem_sup_left
          (Submodule.subset_span ⟨D, connected_of_colourCount D hD, rfl⟩)
      · refine Submodule.mem_sup_right (Submodule.mem_iSup_of_mem (D.colourCount : k)
          (Submodule.mem_iSup_of_mem (fun e => hD ?_) (Module.End.mem_eigenspace_iff.2
            (ColouredPrimitive.splitDouble_of hast D))))
        exact_mod_cast e
    | hadd a b ha hb => exact add_mem ha hb
    | hsmul c a ha => exact Submodule.smul_mem _ c ha
  have h2 : connectedPart k κ ≤ Module.End.eigenspace f 2 := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨D, hD, rfl⟩
    refine Module.End.mem_eigenspace_iff.2 ?_
    show splitMap _ _ _ = _
    rw [splitMap_of, splitSum_of_connected _ D hD, LinearMap.mul_apply', LinearMap.mul_apply',
      ← stack_one_def, mul_one, one_mul, two_smul]
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (h1 x)
  have hb2 : b ∈ Module.End.eigenspace f 2 := by
    simpa using sub_mem (Module.End.mem_eigenspace_iff.2 h) (h2 ha)
  have hb0 : b = 0 := by
    simpa using (Module.End.eigenspaces_iSupIndep f (2 : k)).le_bot ⟨hb2, hb⟩
  rwa [hb0, add_zero]

end Free

/-- **The primitive elements are the connected ones.**  The sites are oriented intervals, which
form the skeleton, and colours of free legs. -/
theorem mem_connectedPart_iff [CharZero k] [Finite S]
    (hκ : ∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.asterisk)
    (hno : ∀ s, κ s ≠ SiteKind.circledAsterisk) (x : TangleSpace k κ) :
    x ∈ connectedPart k κ ↔
      coproduct hno x = x ⊗ₜ of k κ (empty S) + of k κ (empty S) ⊗ₜ x := by
  classical
  have := Fintype.ofFinite S
  refine ⟨coproduct_of_mem hno, fun hx => ?_⟩
  let κ₀ : S → SiteKind := fun _ => SiteKind.asterisk
  have : Fact (∀ s, κ₀ s = SiteKind.interval ∨ κ₀ s = SiteKind.asterisk) := ⟨fun _ => .inr rfl⟩
  have hno₀ : ∀ s, κ₀ s ≠ SiteKind.circledAsterisk := fun _ h => by cases h
  let l := (Finset.univ.filter fun s => κ s = SiteKind.interval).toList
  have hl : l.Nodup := Finset.nodup_toList _
  have hs : ∀ s ∈ l, κ₀ s = SiteKind.asterisk ∧ κ s = SiteKind.interval := fun s hs =>
    ⟨rfl, (Finset.mem_filter.1 (Finset.mem_toList.1 hs)).2⟩
  have ht : ∀ t, t ∉ l → κ t = κ₀ t := fun t ht => (hκ t).resolve_left fun h =>
    ht (Finset.mem_toList.2 (Finset.mem_filter.2 ⟨Finset.mem_univ t, h⟩))
  let χ := symmetrizationEquiv k l κ₀ κ hl hs ht hno₀
  have hχ1 : χ.symm (of k κ (empty S)) = 1 := (LinearEquiv.symm_apply_eq _).2
    (symmetrization_of_of_numLegs_le_one k l κ₀ κ hl hs ht (empty S) fun _ _ => zero_le_one).symm
  let μ := LinearMap.mul k (TangleSpace k κ₀)
  let β := μ.compl₁₂ χ.symm.toLinearMap χ.symm.toLinearMap
  have hβ : β.compl₁₂ χ.toLinearMap χ.toLinearMap = μ := LinearMap.ext₂ fun a b =>
    congrArg₂ (fun a b => μ a b) (χ.symm_apply_apply a) (χ.symm_apply_apply b)
  have h1 : splitMap hno β (χ (χ.symm x)) = splitMap hno₀ μ (χ.symm x) := by
    have h := splitMap_symmetrizationAlong l hl hs ht hno₀ hno β (χ.symm x)
    rw [← symmetrization_eq_symmetrizationAlong] at h
    exact h.trans (congrArg (fun γ => splitMap hno₀ γ (χ.symm x)) hβ)
  have h2 : splitMap hno β x = TensorProduct.lift β (coproduct hno x) :=
    (map_splitMap hno (TensorProduct.mk k _ _) (TensorProduct.lift β) x).symm
  have h3 : ColouredPrimitive.splitDouble k κ₀ (χ.symm x) = (2 : k) • χ.symm x := by
    refine h1.symm.trans ?_
    rw [χ.apply_symm_apply, h2, hx, map_add, TensorProduct.lift.tmul, TensorProduct.lift.tmul,
      two_smul]
    show χ.symm x * χ.symm _ + χ.symm _ * χ.symm x = _
    rw [hχ1, mul_one, one_mul]
  rw [← χ.apply_symm_apply x]
  exact symmetrization_mem_span hl hs ht (P := fun D => D.graph.Connected) (fun _ _ _ hD _ => hD)
    (mem_connectedPart_of_splitDouble (fun _ => rfl) h3)

end Checks.ConnectedElements
