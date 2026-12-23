import Canon.CobordismProgram.Wall.Proofs.Strands.Sheets
import Canon.CobordismLow.Structured.Proofs.Opens.Fields
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.TangentFields
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The velocities of sheets and the frames along them

The velocity of a sheet, with time component one, spans the tangent line of the family along it.
So a frame along a sheet is the velocity scaled by the time component of the frame.

## Main definitions

* `CobordismProgram.Strands.velocity F q`, `liftVelocity F q`: the velocity of a map of times and
  parameters, and the same with time component one.

## Main results

* `CobordismProgram.Strands.mem_verticalTangent_of_curve`, `mem_verticalTangent_velocity`: it is
  tangent.
* `CobordismProgram.Strands.value_eq_smul_velocity`: frames along sheets.
-/

open CategoryTheory Set Filter Topology Canon Canon.Bordism
open scoped ContDiff

noncomputable section

namespace CobordismProgram.Strands

variable {l : ℕ} {k : Fin 1 → ℕ} {I : IntervalGrid k l} {M : Set (Point 1 l)} {N : ℕ}

/-- The point over a time and a parameter on the graph of a map of times and parameters. -/
def sheetPoint (F : ℝ × TopologicalSimplex l → ℕ → ℝ) (q : ℝ × TopologicalSimplex l) : Point 1 l :=
  ((F q, fun _ ↦ q.1), q.2)

/-- The velocity of a map of times and parameters. -/
def velocity (F : ℝ × TopologicalSimplex l → ℕ → ℝ) (q : ℝ × TopologicalSimplex l) : ℕ → ℝ :=
  fun j ↦ deriv (fun t ↦ F (t, q.2) j) q.1

/-- The velocity with time component one. -/
def liftVelocity (F : ℝ × TopologicalSimplex l → ℕ → ℝ) (q : ℝ × TopologicalSimplex l) :
    Ambient 1 :=
  (velocity F q, fun _ ↦ 1)

/-- Coordinates which vanish nearby have no velocity. -/
theorem velocity_eq_zero {F : ℝ × TopologicalSimplex l → ℕ → ℝ} {q : ℝ × TopologicalSimplex l}
    {j : ℕ} (h : ∀ᶠ t in 𝓝 q.1, F (t, q.2) j = 0) : velocity F q j = 0 :=
  (Filter.EventuallyEq.deriv_eq (f := fun _ : ℝ ↦ (0 : ℝ)) h).trans (deriv_const _ _)

/-- **The velocity of a curve in a family is tangent to it.** -/
theorem mem_verticalTangent_of_curve (hN : ∀ p ∈ M, ∀ j, N ≤ j → p.1.1 j = 0)
    {F : ℝ × TopologicalSimplex l → ℕ → ℝ} {q : ℝ × TopologicalSimplex l}
    (hmem : ∀ᶠ t in 𝓝 q.1, sheetPoint F (t, q.2) ∈ M)
    (hd : ∀ j < N, HasDerivAt (fun t ↦ F (t, q.2) j) (velocity F q j) q.1) :
    liftVelocity F q ∈ verticalTangent M (sheetPoint F q) := by
  have hz : ∀ j, N ≤ j → velocity F q j = 0 := fun j hj ↦
    velocity_eq_zero (hmem.mono fun t ht ↦ hN _ ht j hj)
  have hq : sheetPoint F q ∈ M := hmem.self_of_nhds
  let c : ℝ → (Fin N → ℝ) × (Fin 1 → ℝ) := fun t ↦ ((fun j : Fin N ↦ F (t, q.2) j), fun _ ↦ t)
  have e : inclPoint N (c q.1, q.2) = sheetPoint F q := inclPoint_projLinear (hN _ hq)
  rw [← e, verticalTangent_inclPoint hN]
  refine ⟨((fun j : Fin N ↦ velocity F q j), fun _ ↦ 1), Submodule.subset_span ?_, ?_⟩
  · have hc : HasFDerivAt c (ContinuousLinearMap.toSpanSingleton ℝ
        (((fun j : Fin N ↦ velocity F q j), fun _ ↦ 1) : (Fin N → ℝ) × (Fin 1 → ℝ))) q.1 :=
      ((hasDerivAt_pi.2 fun j : Fin N ↦ hd j j.2).prodMk
        (hasDerivAt_pi.2 fun _ : Fin 1 ↦ hasDerivAt_id q.1)).hasFDerivAt
    set U : Set ℝ := {t | sheetPoint F (t, q.2) ∈ M}
    have h1 := (hc.hasFDerivWithinAt (s := U)).mapsTo_tangent_cone
      (show (1 : ℝ) ∈ tangentConeAt ℝ U q.1 by rw [tangentConeAt_of_mem_nhds hmem]; trivial)
    rw [ContinuousLinearMap.toSpanSingleton_apply, one_smul] at h1
    refine tangentConeAt_mono ?_ h1
    rintro _ ⟨t, ht, rfl⟩
    change inclPoint N (c t, q.2) ∈ M
    exact (inclPoint_projLinear (hN _ ht)).symm ▸ ht
  · refine Prod.ext (funext fun j ↦ ?_) rfl
    by_cases hj : j < N
    · simp [inclLinear, liftVelocity, hj]
    · simp [inclLinear, liftVelocity, hj, hz j (not_lt.1 hj)]

/-- The point of a sheet lies in the family. -/
theorem IsSheet.sheetPoint_mem {f : C(span I, ℕ → ℝ)} (hf : IsSheet I M f)
    {q : ℝ × TopologicalSimplex l} (hq : q ∈ span I) : sheetPoint (onPlane f) q ∈ M := by
  rw [sheetPoint, onPlane_apply f hq]
  exact hf.mem ⟨q, hq⟩

variable (hM : IsBordismFamily I M) (hr : IsMoving M) {f : C(span I, ℕ → ℝ)}

include hM hr in
/-- Each coordinate of a sheet has the velocity as derivative. -/
theorem IsSheet.hasDerivAt (hf : IsSheet I M f) {q : ℝ × TopologicalSimplex l} (hq : q ∈ span I)
    (j : ℕ) : HasDerivAt (fun t ↦ onPlane f (t, q.2) j) (velocity (onPlane f) q j) q.1 := by
  obtain ⟨N, hN⟩ := hM.exists_chart_le
  obtain ⟨hz, hfam⟩ := hN (max N (j + 1)) (le_max_left _ _)
  have h := (hf.exists_isSmoothAlongFibres hr hz hfam).1 q hq
  exact ((contDiffAt_pi.1 h ⟨j, lt_of_lt_of_le (Nat.lt_succ_self j)
    (le_max_right _ _)⟩).differentiableAt (by simp)).hasDerivAt

include hM hr in
/-- A sheet moves along the tangent lines of its family. -/
theorem mem_verticalTangent_velocity (hf : IsSheet I M f) {q : ℝ × TopologicalSimplex l}
    (hq : q ∈ span I) :
    liftVelocity (onPlane f) q ∈ verticalTangent M (sheetPoint (onPlane f) q) := by
  obtain ⟨N, hN, -⟩ := hM.exists_chart
  refine mem_verticalTangent_of_curve hN ?_ fun j _ ↦ hf.hasDerivAt hM hr hq j
  filter_upwards [((isOpen_span I).preimage (Continuous.prodMk_left q.2)).mem_nhds (x := q.1) hq]
    with t ht
  exact hf.sheetPoint_mem ht

variable {m : ℕ} {a : SimplexCategory} {k' : Fin 1 → ℕ}
  (σ : StructuredFamily (fieldStructure (frameType 1 1)) m k' a)

/-- The frame vector at a point. -/
abbrev frameVec (p : σ.family.total) : Ambient 1 :=
  (CobordismLow.Opens.value σ p : Fin 1 → Ambient 1) 0

/-- **A frame along a sheet is the velocity scaled by its time component.** -/
theorem value_eq_smul_velocity (hr : IsMoving σ.family.total)
    {f : C(span σ.family.intervals, ℕ → ℝ)} (hf : IsSheet σ.family.intervals σ.family.total f)
    {q : ℝ × TopologicalSimplex a.len} (hq : q ∈ span σ.family.intervals) :
    frameVec σ ⟨sheetPoint (onPlane f) q, hf.sheetPoint_mem hq⟩ =
      (frameVec σ ⟨sheetPoint (onPlane f) q, hf.sheetPoint_mem hq⟩).2 0 •
        liftVelocity (onPlane f) q := by
  set p : σ.family.total := ⟨sheetPoint (onPlane f) q, hf.sheetPoint_mem hq⟩
  set v := frameVec σ p
  obtain ⟨hrank, hfin⟩ := σ.family.finrank_verticalTangent_total p.2
  have hw := mem_verticalTangent_velocity σ.family.isBordismFamily_total hr hf hq
  have hne : liftVelocity (onPlane f) q ≠ 0 := fun h ↦
    one_ne_zero (congrFun (congrArg Prod.snd h) (0 : Fin 1))
  have hspan : Submodule.span ℝ {liftVelocity (onPlane f) q} =
      verticalTangent σ.family.total p.1 :=
    Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).2 hw)
      ((finrank_span_singleton hne).trans hrank.symm)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (hspan ▸
    ((σ.str : TangentField (frameType 1 1) σ.family.total).isAdmissible p).2 0 :
      v ∈ Submodule.span ℝ {liftVelocity (onPlane f) q})
  rw [show v.2 0 = c by rw [← hc]; simp [liftVelocity], hc]

end CobordismProgram.Strands
