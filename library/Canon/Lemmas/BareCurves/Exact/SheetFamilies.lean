/-
Lemmas only: structures that are moved by templates whose coefficients depend on the sheet.
-/
import Canon.Lemmas.BareCurves.Exact.Basic
import Canon.Lemmas.BareCurves.Neck.Times

/-!
# Moved structures on the sheets of a curve

Almost complex structures are moved by templates.  If the coefficients are locally constant over the
windows of the templates, the structures depend on the sheet of the curve only.

## Main results

* `BareCurves.movedField_congr`: the products of coefficients and templates matter only.
* `BareCurves.IsWindowed.isSheetFamily`: structures that depend on the sheet.
-/

open Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {N : ℕ} {R : Fin N → EndoField E X}

/-- Moved structures depend on the products of the coefficients and the templates only. -/
theorem movedField_congr {J' : EndoField E X} {c c' : Fin N → ℝ} {x : X}
    (h : ∀ j, c j = c' j ∨ R j x = 0) : movedField R J' c x = movedField R J' c' x := by
  refine congrArg (conjugateStructure _) (Finset.sum_congr rfl fun j _ => ?_)
  obtain h | h := h j
  · rw [h]
  · have h1 : structureAt (R j) x = 0 := h
    rw [h1, smul_zero, smul_zero]

variable [IsManifold 𝓘(ℝ, E) ∞ X] [T2Space X] {L O : Set X} {W : Fin N → Set X} {P S : Type}
  [NormedAddCommGroup P] [TopologicalSpace S] {u : S → X} {e₀ : P} {c : P → S → Fin N → ℝ}

/-- Near a point of a curve only the templates count whose coefficients are constant there. -/
theorem IsWindowed.eventually_eq (hR : IsWindowed L O R W) {p : S}
    (hc : ∀ j, u p ∈ W j → ∀ᶠ q in 𝓝 (e₀, p), c q.1 q.2 j = c q.1 p j) :
    ∀ᶠ q in 𝓝 (e₀, p, u p), ∀ j, c q.1 q.2.1 j = c q.1 p j ∨ R j q.2.2 = 0 := by
  refine Filter.eventually_all.2 fun j => ?_
  by_cases hj : u p ∈ W j
  · have h1 : ContinuousAt (fun q : P × S × X => (q.1, q.2.1)) (e₀, p, u p) := by fun_prop
    exact (h1.eventually (hc j hj)).mono fun q hq => .inl hq
  · obtain ⟨C, hC, hCW, hRC⟩ := hR.exists_support j
    have h1 : ContinuousAt (fun q : P × S × X => q.2.2) (e₀, p, u p) := by fun_prop
    filter_upwards [h1.eventually (hC.isClosed.isOpen_compl.mem_nhds fun h => hj (hCW h).1)] with
      _ hq using .inr (hRC _ hq)

/-- **Structures on sheets**: the structures `J' e` are moved by templates, with coefficients that
are locally constant over the windows. -/
theorem IsWindowed.isSheetFamily [FiniteDimensional ℝ E] [NormedSpace ℝ P]
    (hR : IsWindowed L O R W) {J' : P → EndoField E X} (hJ : IsSmoothFamily J' e₀)
    (hc : ∀ p, ContDiff ℝ ∞ fun e => c e p)
    (hu : ∀ p x, IsUnit (1 + ∑ j, c e₀ p j • structureAt (R j) x : E →L[ℝ] E))
    (hc' : ∀ j p, u p ∈ W j → ∀ᶠ q in 𝓝 (e₀, p), c q.1 q.2 j = c q.1 p j) :
    IsSheetFamily (fun e p => movedField R (J' e) (c e p)) e₀ u :=
  ⟨fun p => IsSmoothFamily.comp (J' := fun e : P × (Fin N → ℝ) => movedField R (J' e.1) e.2)
    (g := fun e => (e, c e p)) (hR.isTemplate.isSmoothFamily_movedField hJ (hu p)) Filter.univ_mem
      (contDiff_id.prodMk (hc p)).contDiffOn, fun p =>
    (hR.eventually_eq fun j hj => hc' j p hj).mono fun _ hq => movedField_congr hq⟩

end BareCurves
