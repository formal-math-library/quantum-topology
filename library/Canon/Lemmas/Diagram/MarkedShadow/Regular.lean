/-
Marked shadows of a core system: regularity, the sign rule at a vertex, uniqueness up to flips.
-/
import Canon.Lemmas.Skein.MarkedReidemeister.Basic
import Canon.Lemmas.Diagram.MarkedShadow.Chart
import Canon.Lemmas.Diagram.PlaneCrossings
import Canon.Lemmas.Skein.Fibred.ShadowUnique

/-!
# Marked shadows of a core system

Let `p : M → F` be a fibred map from an oriented three-manifold to a surface and let `c` be a
system of disjoint embedded closed curves of period `2π` in the interior of `M`: a core system
once the curves are run through at the speed `2π`.  Let the marked diagram `D` on `F` be a marked
shadow of `c` (`Diagram.MarkedDiagram.IsMarkedShadow`).

* The shadows of `c` are regular (`Diagram.MarkedDiagram.IsMarkedShadow.isRegularOver`).
* At a vertex the marks make the branch which is higher in a fibre chart the upper one, and
  conversely (`Diagram.MarkedDiagram.IsMarkedShadow.overIn_iff`).
* **The sign rule** (`Diagram.MarkedDiagram.IsMarkedShadow.isAhead_iff_isAhead_iff`): the marked
  corner at a vertex is bounded by two half-branches ahead or by two half-branches behind exactly
  if, in a fibre chart, the determinant of the velocities of the two shadows times the difference
  of the heights of the two branches is positive.  So the sign of a vertex is read off the curves.
* Two marked shadows of the same curves have the same or the opposite marked corner at every
  vertex (`Diagram.MarkedDiagram.IsMarkedShadow.flipEquivalent`).
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

/-! ### Core systems of period `2π` -/

namespace Skein.Fibred.IsCoreSystem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {n : ℕ} {c : Fin n → ℝ → M}

/-- The curves of a core system of period `2π` are smooth. -/
theorem contMDiff_of_two_pi (hc : IsCoreSystem I fun i s => c i (2 * Real.pi * s)) (i : Fin n) :
    ContMDiff 𝓘(ℝ, ℝ) I ∞ (c i) := by
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have h1 : c i = (fun s => c i (2 * Real.pi * s)) ∘ fun s : ℝ => s / (2 * Real.pi) := by
    funext s
    simp only [comp_apply]
    rw [mul_div_cancel₀ s hpi]
  rw [h1]
  exact (hc.1 i).comp (contDiff_id.div_const _).contMDiff

/-- The curves of a core system of period `2π` have period `2π`. -/
theorem periodic_of_two_pi (hc : IsCoreSystem I fun i s => c i (2 * Real.pi * s)) (i : Fin n) :
    Periodic (c i) (2 * Real.pi) := fun s => by
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have h1 := hc.2.1 i (s / (2 * Real.pi))
  simp only [mul_add, mul_one, mul_div_cancel₀ s hpi] at h1
  exact h1

/-- The curves of a core system of period `2π` lie in the interior. -/
theorem isInteriorPoint_of_two_pi (hc : IsCoreSystem I fun i s => c i (2 * Real.pi * s))
    (i : Fin n) (s : ℝ) : I.IsInteriorPoint (c i s) := by
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have h1 := hc.2.2.2.2 i (s / (2 * Real.pi))
  simp only [mul_div_cancel₀ s hpi] at h1
  exact h1

/-- Two parameter points of a core system of period `2π` with the same image are the same point
of the circles. -/
theorem sameParam_of_eq (hc : IsCoreSystem I fun i s => c i (2 * Real.pi * s)) {i j : Fin n}
    {s t : ℝ} (h : c i s = c j t) : Diagram.SameParam i j s t := by
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have h1 : (fun i s => c i (2 * Real.pi * s)) i (s / (2 * Real.pi)) =
      (fun i s => c i (2 * Real.pi * s)) j (t / (2 * Real.pi)) := by
    simp only [mul_div_cancel₀ _ hpi]
    exact h
  obtain ⟨hij, k, hk⟩ := hc.2.2.2.1 i j _ _ h1
  refine ⟨hij, -k, ?_⟩
  field_simp at hk
  push_cast
  linarith

/-- The same point of the circles has the same image under a core system of period `2π`. -/
theorem eq_of_sameParam (hc : IsCoreSystem I fun i s => c i (2 * Real.pi * s)) {i j : Fin n}
    {s t : ℝ} (h : Diagram.SameParam i j s t) : c i s = c j t := by
  obtain ⟨rfl, k, hk⟩ := h
  have h1 := (hc.periodic_of_two_pi i).int_mul k t
  rw [← h1]
  congr 1
  linarith

end Skein.Fibred.IsCoreSystem

namespace Diagram

variable {n : ℕ}

/-- Two parameter points of circles of period `2π`, written as `2π s` and `2π s'`, are the same
point exactly if `s` and `s'` differ by an integer. -/
theorem sameParam_two_pi_mul_iff {i j : Fin n} {s s' : ℝ} :
    SameParam i j (2 * Real.pi * s) (2 * Real.pi * s') ↔ i = j ∧ ∃ k : ℤ, s' = s + k := by
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  constructor
  · rintro ⟨rfl, k, hk⟩
    refine ⟨rfl, -k, ?_⟩
    have h1 : (s - s' - k) * (2 * Real.pi) = 0 := by linarith
    have h2 : s - s' - k = 0 := (mul_eq_zero.1 h1).resolve_right hpi
    push_cast
    linarith
  · rintro ⟨rfl, k, rfl⟩
    exact ⟨rfl, -k, by push_cast; ring⟩

/-- Curves of period `2π` have the same velocity at the same point of the circles. -/
theorem deriv_eq_of_sameParam {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : Fin n → ℝ → V} (hf : ∀ i, Periodic (f i) (2 * Real.pi)) {i j : Fin n} {s t : ℝ}
    (h : SameParam i j s t) : deriv (f i) s = deriv (f j) t := by
  obtain ⟨rfl, k, hk⟩ := h
  have h1 : (fun u => f i (u + k * (2 * Real.pi))) = f i := funext ((hf i).int_mul k)
  have h2 : s = t + k * (2 * Real.pi) := by linarith
  calc deriv (f i) s = deriv (f i) (t + k * (2 * Real.pi)) := by rw [h2]
    _ = deriv (fun u => f i (u + k * (2 * Real.pi))) t :=
        (deriv_comp_add_const (f i) (k * (2 * Real.pi)) t).symm
    _ = deriv (f i) t := by rw [h1]

end Diagram

namespace Diagram.MarkedDiagram

open Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {F : Type*} [TopologicalSpace F] [ChartedSpace H' F] {n : ℕ}
  {D D' : MarkedDiagram J F n} {o : Manifold.Orientation I M} {p : M → F} {sec : F → M}
  {c : Fin n → ℝ → M} {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
  {ψ : EuclideanSpace ℝ (Fin 3) → M}

/-! ### Reading the marks -/

/-- The product of the signs of the marks at two parameters: `1` if the two half-branches which
bound the marked corner are both ahead or both behind, and `-1` otherwise. -/
theorem aheadSign_mul_aheadSign (D : MarkedDiagram J F n) (i j : Fin n) (s t : ℝ) :
    D.aheadSign i s * D.aheadSign j t =
      open Classical in if (D.IsAhead i s ↔ D.IsAhead j t) then 1 else -1 := by
  classical
  by_cases hi : D.IsAhead i s <;> by_cases hj : D.IsAhead j t <;> simp [aheadSign, hi, hj]

/-- Which branch passes over at a vertex, in terms of the velocities of the two branches and the
signs of the marks. -/
theorem overIn_iff_aheadSign (D : MarkedDiagram J F n)
    (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))) (i j : Fin n) (s t : ℝ) :
    D.OverIn e i s j t ↔ 0 < D.aheadSign i s * D.aheadSign j t *
      planeDet (deriv (fun u => e (D i u)) s) (deriv (fun u => e (D j u)) t) := by
  simp only [OverIn, markedDir, planeDet, PiLp.smul_apply, smul_eq_mul]
  constructor <;> intro h <;> nlinarith [h]

/-- Of two branches at a vertex at most one passes over the other. -/
theorem OverIn.not_symm {i j : Fin n} {s t : ℝ} (h : D.OverIn e i s j t) :
    ¬ D.OverIn e j t i s := by
  intro h'
  rw [OverIn, planeDet_swap] at h'
  rw [OverIn] at h
  linarith

namespace IsMarkedShadow

/-- The curves of a marked shadow read in a chart are the shadows read in the chart. -/
theorem chart_comp_eq (h : IsMarkedShadow o p c D)
    (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))) (i : Fin n) :
    (fun u => e (p (c i u))) = fun u => e (D i u) :=
  funext fun u => by rw [h.1]

/-- **The upper branch passes over.**  At a vertex of a marked shadow of a core system, read in
a fibre chart, the marks make a branch pass over the other exactly if it is the higher one. -/
theorem overIn_iff (h : IsMarkedShadow o p c D)
    (hc : IsCoreSystem I fun i s => c i (2 * Real.pi * s)) (hψ : IsFibreChart o p e ψ)
    {i j : Fin n} {s t : ℝ} (hst : D i s = D j t) (hne : ¬ SameParam i j s t)
    (hsrc : D i s ∈ e.source) :
    D.OverIn e i s j t ↔ chartHeight ψ (c j t) < chartHeight ψ (c i s) := by
  refine ⟨fun hover => ?_, h.2 e ψ hψ i j s t hst hne hsrc⟩
  have hi : c i s ∈ range ψ :=
    hψ.mem_range _ (hc.isInteriorPoint_of_two_pi i s) (by rw [h.1]; exact hsrc)
  have hj : c j t ∈ range ψ :=
    hψ.mem_range _ (hc.isInteriorPoint_of_two_pi j t) (by rw [h.1, ← hst]; exact hsrc)
  have hpp : p (c i s) = p (c j t) := by rw [h.1, h.1, hst]
  have hcne : c i s ≠ c j t := fun heq => hne (hc.sameParam_of_eq heq)
  rcases lt_trichotomy (chartHeight ψ (c j t)) (chartHeight ψ (c i s)) with hlt | heq | hgt
  · exact hlt
  · exact absurd heq.symm (hψ.chartHeight_ne hi hj hpp hcne)
  · exact absurd (h.2 e ψ hψ j i t s hst.symm (fun h' => hne h'.symm) (hst ▸ hsrc) hgt)
      hover.not_symm

/-- **The sign rule.**  At a vertex of a marked shadow of a core system the marked corner is
bounded by two half-branches ahead or by two half-branches behind exactly if, in a fibre chart,
the determinant of the velocities of the two shadows times the difference of the heights of the
two branches is positive. -/
theorem isAhead_iff_isAhead_iff (h : IsMarkedShadow o p c D)
    (hc : IsCoreSystem I fun i s => c i (2 * Real.pi * s)) (hψ : IsFibreChart o p e ψ)
    {i j : Fin n} {s t : ℝ} (hst : D i s = D j t) (hne : ¬ SameParam i j s t)
    (hsrc : D i s ∈ e.source) :
    (D.IsAhead i s ↔ D.IsAhead j t) ↔
      0 < planeDet (deriv (fun u => e (D i u)) s) (deriv (fun u => e (D j u)) t) *
        (chartHeight ψ (c i s) - chartHeight ψ (c j t)) := by
  classical
  have h1 := h.overIn_iff hc hψ hst hne hsrc
  have h2 := h.overIn_iff hc hψ hst.symm (fun h' => hne h'.symm) (hst ▸ hsrc)
  rw [overIn_iff_aheadSign, aheadSign_mul_aheadSign] at h1
  rw [overIn_iff_aheadSign, aheadSign_mul_aheadSign, planeDet_swap] at h2
  have hi : c i s ∈ range ψ :=
    hψ.mem_range _ (hc.isInteriorPoint_of_two_pi i s) (by rw [h.1]; exact hsrc)
  have hj : c j t ∈ range ψ :=
    hψ.mem_range _ (hc.isInteriorPoint_of_two_pi j t) (by rw [h.1, ← hst]; exact hsrc)
  have hpp : p (c i s) = p (c j t) := by rw [h.1, h.1, hst]
  have hcne : c i s ≠ c j t := fun heq => hne (hc.sameParam_of_eq heq)
  have hne' := hψ.chartHeight_ne hi hj hpp hcne
  set X := planeDet (deriv (fun u => e (D i u)) s) (deriv (fun u => e (D j u)) t) with hX
  set a := chartHeight ψ (c i s) with ha
  set b := chartHeight ψ (c j t) with hb
  have hsymm : (D.IsAhead j t ↔ D.IsAhead i s) ↔ (D.IsAhead i s ↔ D.IsAhead j t) :=
    ⟨Iff.symm, Iff.symm⟩
  simp only [hsymm] at h2
  by_cases hA : (D.IsAhead i s ↔ D.IsAhead j t)
  · simp only [hA, if_true, one_mul, true_iff] at h1 h2 ⊢
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · have h3 := h2.2 hlt
      nlinarith
    · have h3 := h1.2 hgt
      nlinarith
  · simp only [hA, if_false, false_iff, not_lt] at h1 h2 ⊢
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · have h3 := h2.2 hlt
      nlinarith
    · have h3 := h1.2 hgt
      nlinarith

/-- **Two marked shadows of the same curves.**  Two marked diagrams which are marked shadows of
the same core system have the same curves, and at every vertex the same or the opposite marked
corner. -/
theorem flipEquivalent (h : IsMarkedShadow o p c D) (h' : IsMarkedShadow o p c D')
    (hc : IsCoreSystem I fun i s => c i (2 * Real.pi * s)) (hp : IsFibred o p) :
    D.FlipEquivalent D' := by
  have hcurve : ∀ i s, D' i s = D i s := fun i s => by rw [← h.1, ← h'.1]
  refine ⟨hcurve, fun i j s t hst hne => ?_⟩
  obtain ⟨e, ψ, hψ, hsrc⟩ := hp (c i s) (hc.isInteriorPoint_of_two_pi i s)
  rw [h.1] at hsrc
  have h1 := h.isAhead_iff_isAhead_iff hc hψ hst hne hsrc
  have hst' : D' i s = D' j t := by rw [hcurve, hcurve, hst]
  have h2 := h'.isAhead_iff_isAhead_iff hc hψ hst' hne (by rw [hcurve]; exact hsrc)
  have e1 : (fun u => e (D' i u)) = fun u => e (D i u) := funext fun u => by rw [hcurve]
  have e2 : (fun u => e (D' j u)) = fun u => e (D j u) := funext fun u => by rw [hcurve]
  rw [e1, e2, ← h1] at h2
  by_cases a : D.IsAhead i s <;> by_cases b : D.IsAhead j t <;>
    by_cases a' : D'.IsAhead i s <;> by_cases b' : D'.IsAhead j t <;> simp_all

/-- **The shadows are regular.**  The shadows of curves which have a marked shadow are regular:
they are the curves of a marked diagram. -/
theorem isRegularOver (h : IsMarkedShadow o p c D) (hps : IsSectioned I J p sec) :
    IsRegularOver o p (fun i s => c i (2 * Real.pi * s)) univ := by
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hderiv : ∀ (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))) (i : Fin n) (s : ℝ),
      deriv (fun s => e (p (c i (2 * Real.pi * s)))) s =
        (2 * Real.pi) • deriv (fun u => e (D i u)) (2 * Real.pi * s) := fun e i s => by
    have h1 : (fun s => e (p (c i (2 * Real.pi * s)))) =
        fun s => (fun u => e (D i u)) (2 * Real.pi * s) := funext fun s => by rw [h.1]
    rw [h1]
    exact deriv_comp_mul_left (2 * Real.pi) (fun u => e (D i u)) s
  refine ⟨fun e ψ hψ i s _ hs => ?_, fun e ψ hψ i j s s' _ hs hij hne => ?_,
    fun i j k s s' s'' _ h1 h2 => ?_⟩
  · have hd := hψ.isDiscChart hps
    rw [hderiv]
    have hs' : D i (2 * Real.pi * s) ∈ e.source := by rw [← h.1]; exact hs
    exact smul_ne_zero hpi (D.deriv_chart_ne_zero hd.1 hd.2.1 i hs')
  · have hd := hψ.isDiscChart hps
    rw [hderiv, hderiv]
    have hs' : D i (2 * Real.pi * s) ∈ e.source := by rw [← h.1]; exact hs
    have hst : D i (2 * Real.pi * s) = D j (2 * Real.pi * s') := by rw [← h.1, ← h.1]; exact hij
    have hli := D.linearIndependent_deriv_chart hd.1 hd.2.1 hst
      (fun h' => hne (sameParam_two_pi_mul_iff.1 h')) hs'
    have h3 := hli.units_smul fun _ => Units.mk0 (2 * Real.pi) hpi
    convert h3 using 1
    ext k : 1
    fin_cases k <;> rfl
  · have e1 : D i (2 * Real.pi * s) = D j (2 * Real.pi * s') := by rw [← h.1, ← h.1]; exact h1
    have e2 : D j (2 * Real.pi * s') = D k (2 * Real.pi * s'') := by
      rw [← h.1, ← h.1]; exact h2
    rcases D.no_triple e1 e2 with h3 | h3 | h3
    · exact Or.inl (sameParam_two_pi_mul_iff.1 h3)
    · exact Or.inr (Or.inl (sameParam_two_pi_mul_iff.1 h3))
    · exact Or.inr (Or.inr (sameParam_two_pi_mul_iff.1 h3))

end IsMarkedShadow

end Diagram.MarkedDiagram
