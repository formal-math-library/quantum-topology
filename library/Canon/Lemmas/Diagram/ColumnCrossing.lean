/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Kauffman.StandardCrossing
import Canon.Lemmas.Diagram.PresentsUnique
import Canon.Lemmas.Diagram.MarkingCrossingChange

/-!
# The crossing in the column of a standard crossing, and its change

A family of bands in standard position at a crossing (`Skein.KauffmanSphere.IsStandardCrossing`)
projects onto a plane diagram `D`, and the point of the plane under the centre `q₀` of the chart
is a crossing of `D`: the cores of the upper and of the lower band pass over it, at the heights
`η` and `-η` above `q₀`.  So every code placed on `D` has a crossing sitting at that point.

Let a link `K` project onto `D` and let a second link have the same vertical projection as `K`,
with the order of the heights of the two branches reversed over one crossing of `D` and kept over
the others.  Then the second link projects onto the plane diagram `D` with that crossing changed,
and a code placed on `D`, with the corresponding crossing changed, is placed on that diagram.

## Main results

* `Skein.KauffmanSphere.IsStandardCrossing.exists_isMarking`: a code placed on the projection of
  a family of bands in standard position, with a crossing sitting under the centre of the chart.
* `Skein.KauffmanSphere.exists_presents_crossingChange`: the projection of a link with the
  order of the heights over one crossing reversed is presented by the code with that crossing
  changed.
-/

open scoped Manifold ContDiff

open Diagram

noncomputable section

namespace Skein

namespace KauffmanSphere

/-- The core of the band `b i` at the parameter `2π s` is the point `b i (s, 0)`. -/
private theorem coreLink_two_pi_mul {n : ℕ} (b : Fin n → ℝ × ℝ → E3)
    (hb : IsBandFamily 𝓘(ℝ, E3) b) (i : Fin n) (s : ℝ) :
    coreLink b hb i (2 * Real.pi * s) = b i (s, 0) := by
  show b i (2 * Real.pi * s / (2 * Real.pi), 0) = b i (s, 0)
  rw [mul_div_cancel_left₀ _ (by positivity)]

/-- The centre of the upper band of the standard crossing is the point `(0, 0, 1)`. -/
private theorem overStrip_zero : overStrip (0, 0) = !₂[0, 0, 1] := by
  simp [overStrip, hill, Real.smoothTransition.one_of_one_le]

/-- The centre of the lower band of the standard crossing is the point `(0, 0, -1)`. -/
private theorem underStrip_zero : underStrip (0, 0) = !₂[0, 0, -1] := by
  simp [underStrip, hill, Real.smoothTransition.one_of_one_le]

/-- **A code of the projection with its crossing in the box.**  Let the family of bands `b` be in
standard position at a crossing, for the chart `boxChart q₀ ε η` and the vertical projection `D`
of its cores.  Then the point of the plane under `q₀` is a crossing of `D`, so there are a code
`P`, directed by `o`, a placing `comp`, `par` of `P` on `D` and a crossing `c` of `P` that sits
at the point under `q₀`. -/
theorem IsStandardCrossing.exists_isMarking {n : ℕ} {b : Fin n → ℝ × ℝ → E3}
    {hb : IsBandFamily 𝓘(ℝ, E3) b} {D : PlaneDiagram n} {q₀ : E3} {ε η : ℝ}
    (hs : IsStandardCrossing b hb D q₀ ε η) :
    ∃ (P : PD) (o : P.Orientation) (comp : P.Dart → Fin n) (par : P.Dart → ℝ) (c : P.Crossing),
      P.IsMarking o D comp par ∧ D (comp (c, 0)) (par (c, 0)) = vertProj q₀ := by
  obtain ⟨i, t₀, c₁, e₁, -, -, h₁⟩ := hs.cross_over
  obtain ⟨j, u₀, c₂, e₂, -, -, h₂⟩ := hs.cross_under
  -- the centres of the two bands, on the cores
  have hi : coreLink b hb i (2 * Real.pi * t₀) = boxChart q₀ ε η !₂[0, 0, 1] := by
    rw [coreLink_two_pi_mul, ← overStrip_zero]
    simpa using h₁ 0 (by norm_num) 0 (by norm_num)
  have hj : coreLink b hb j (2 * Real.pi * u₀) = boxChart q₀ ε η !₂[0, 0, -1] := by
    rw [coreLink_two_pi_mul, ← underStrip_zero]
    simpa using h₂ 0 (by norm_num) 0 (by norm_num)
  -- both project onto the point under `q₀`
  have hDi : D i (2 * Real.pi * t₀) = vertProj q₀ := by
    rw [hs.proj.1, hi]
    ext k
    fin_cases k <;> simp [vertProj, boxChart]
  have hDj : D j (2 * Real.pi * u₀) = vertProj q₀ := by
    rw [hs.proj.1, hj]
    ext k
    fin_cases k <;> simp [vertProj, boxChart]
  -- they are different parameter points, since their heights differ by `2 η`
  have hne : ¬ SameParam i j (2 * Real.pi * t₀) (2 * Real.pi * u₀) := by
    rintro ⟨rfl, k, hk⟩
    have hper : coreLink b hb i (2 * Real.pi * t₀) = coreLink b hb i (2 * Real.pi * u₀) := by
      have h := ((coreLink b hb).periodic i).int_mul k (2 * Real.pi * u₀)
      rw [← h]
      congr 1
      linarith
    rw [hi, hj] at hper
    have h2 := congrArg (fun p : E3 => p 2) hper
    simp [boxChart] at h2
    have := hs.pos_snd
    linarith
  have hmem : vertProj q₀ ∈ D.crossings := hDi ▸ D.mem_crossings (hDi.trans hDj.symm) hne
  obtain ⟨P, o, comp, par, hm⟩ := PD.exists_marking D
  have hm' : P.IsMarking o D comp par := hm
  obtain ⟨c, -, hc⟩ := hm'.bijOn.surjOn hmem
  exact ⟨P, o, comp, par, c, hm', hc⟩

/-- **The changed crossing.**  Let the plane diagram `D` be the vertical projection of the link
`K` and let the code `P`, directed by `o`, be placed on `D`.  Let `K'` be a link with the same
vertical projection as `K`, in which the order of the heights of the two branches is reversed
over the crossing of `D` where the crossing `c` of `P` sits, and is that of `K` over every other
crossing of `D`.  Then `K'` projects onto a plane diagram, and this diagram is presented by the
code `P` with the crossing `c` changed, directed as before. -/
theorem exists_presents_crossingChange {n : ℕ} {K K' : Knot.Link 𝓘(ℝ, E3) E3 n}
    {D : PlaneDiagram n} (hD : D.IsProjectionOf K) {P : PD} {o : P.Orientation}
    {comp : P.Dart → Fin n} {par : P.Dart → ℝ} (hm : P.IsMarking o D comp par) (c : P.Crossing)
    (hproj : ∀ i t, vertProj (K' i t) = vertProj (K i t))
    (hord : ∀ i j s t, D i s = D j t → ¬ SameParam i j s t →
      (K' j t 2 < K' i s 2 ↔ (K j t 2 < K i s 2 ↔ D i s ≠ D (comp (c, 0)) (par (c, 0))))) :
    ∃ D' : PlaneDiagram n, D'.IsProjectionOf K' ∧
      (P.crossingChange c).Presents (o.crossingChange c) D' := by
  obtain ⟨D', hfun, hov, hm'⟩ := hm.exists_crossingChange c
  refine ⟨D', ⟨fun i t => ?_, fun i j s t hst hne => ?_⟩, comp, par, hm'⟩
  · rw [hfun, hD.1, hproj]
  · rw [hfun, hfun] at hst
    rw [hov, hord i j s t hst hne, hD.2 i j s t hst hne]

end KauffmanSphere

end Skein
