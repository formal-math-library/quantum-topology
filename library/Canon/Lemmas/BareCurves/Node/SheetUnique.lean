/-
The power series of the sheets are determined by the surface.
-/
import Canon.Lemmas.BareCurves.Node.NeckSize
import Canon.Lemmas.BareCurves.Node.SheetSeries

/-!
# The series of the sheets are unique

## Main results

* `BareCurves.IsNodeKind.eq_zero`
* `BareCurves.HasSheetSeries.eq`
* `BareCurves.IsNodeKind.exists_hasSheetSeries`: the series exist, at both kinds of nodes.
-/

open Filter Manifold Metric Set SkeinCount Topology
open scoped ComplexConjugate ContDiff

noncomputable section

namespace BareCurves

open Series

variable {X : Type} {S : Type} {φ : ℝ → X → Fin 3 → ℂ} {n : ℕ} {Ω : Set ℂ} {κ : Fin n → ℂ → S}
  {ε : Fin n → ℂ}

/-- At both kinds of nodes the sheets determine the two functions of which they are made. -/
theorem IsNodeKind.eq_zero (hε : IsNodeKind Ω ε) {A B : ℂ → ℂ}
    (hA : ∀ s, A (conj s) = conj (A s)) (hB : ∀ s, B (conj s) = conj (B s)) {P : ℝ → Prop}
    (h : ∀ k, ∀ s ∈ Ω, P ‖s‖ → A s + ε k * B s = 0) {s : ℂ} (hs : ‖s‖ < 2) (hs' : P ‖s‖) :
    A s = 0 ∧ B s = 0 := by
  rcases hε with ⟨rfl, hε⟩ | ⟨rfl, hε⟩
  · obtain rfl : n = 2 := by simpa using congrArg List.length hε
    obtain ⟨h0, h1⟩ : ε 0 = 1 ∧ ε 1 = -1 := by simpa using hε
    have h2 {s : ℂ} (hi : 0 ≤ s.im) (hs : ‖s‖ < 2) (hs' : P ‖s‖) : A s = 0 ∧ B s = 0 := by
      have h3 := h 0 s ⟨hi, hs⟩ hs'
      have h4 := h 1 s ⟨hi, hs⟩ hs'
      rw [h0] at h3
      rw [h1] at h4
      exact ⟨by linear_combination (h3 + h4) / 2, by linear_combination (h3 - h4) / 2⟩
    rcases le_total 0 s.im with hi | hi
    · exact h2 hi hs hs'
    · have h3 := h2 (s := conj s) (by simpa using hi) (by rwa [Complex.norm_conj])
        (by rwa [Complex.norm_conj])
      rwa [hA, hB, map_eq_zero, map_eq_zero] at h3
  · obtain rfl : n = 1 := by simpa using congrArg List.length hε
    obtain h0 : ε 0 = Complex.I := by simpa using hε
    have h1 := h 0 s (mem_ball_zero_iff.2 hs) hs'
    have h2 := congrArg conj (h 0 (conj s) (mem_ball_zero_iff.2 (by rwa [Complex.norm_conj]))
      (by rwa [Complex.norm_conj]))
    rw [hA, hB, h0, map_add, map_mul, Complex.conj_conj, Complex.conj_conj, Complex.conj_I,
      map_zero] at h2
    rw [h0] at h1
    exact ⟨by linear_combination (h1 + h2) / 2,
      by linear_combination (h2 - h1) / 2 * Complex.I + B s * Complex.I_sq⟩

/-- **The series of the sheets** are determined by the surface. -/
theorem HasSheetSeries.eq (hε : IsNodeKind Ω ε) {t : ℝ} {w : S → X} {x y x' y' : Series × Series}
    (h : HasSheetSeries φ Ω κ ε t w x y) (h' : HasSheetSeries φ Ω κ ε t w x' y') :
    x = x' ∧ y = y' := by
  have h1 (k a) (ha : a ∈ Ω) (ha' : ‖a‖ ≤ 1) := (h k a ha ha').symm.trans (h' k a ha ha')
  have key {a b a' b' : Series} (h : ∀ k, ∀ s ∈ Ω, ‖s‖ ≤ 1 →
      a.inner s + ε k * b.inner s = a'.inner s + ε k * b'.inner s) : a = a' ∧ b = b' := by
    have h2 (s : ℂ) (hs : ‖s‖ ≤ 1) := hε.eq_zero (P := fun r => r ≤ 1)
      (A := fun s => a.inner s - a'.inner s) (B := fun s => b.inner s - b'.inner s)
      (fun s => by simp only [inner_conj, map_sub]) (fun s => by simp only [inner_conj, map_sub])
      (fun k s hs hs' => by linear_combination h k s hs hs') (hs.trans_lt one_lt_two) hs
    exact ⟨(eq_of_inner_add_outer_eq (b := 0) (b' := 0) fun s _ hs =>
      congrArg (· + outer 0 s) (sub_eq_zero.1 (h2 s hs).1)).1,
      (eq_of_inner_add_outer_eq (b := 0) (b' := 0) fun s _ hs =>
        congrArg (· + outer 0 s) (sub_eq_zero.1 (h2 s hs).2)).1⟩
  obtain ⟨h2, h3⟩ := key fun k s hs hs' => congrFun (h1 k s hs hs') 1
  obtain ⟨h4, h5⟩ := key fun k s hs hs' => congrFun (h1 k s hs hs') 2
  exact ⟨Prod.ext h2 h4, Prod.ext h3 h5⟩

/-- The tails at a node have the size one, and real tails at the boundary. -/
theorem IsNodeKind.norm_eq_one (hε : IsNodeKind Ω ε) (k : Fin n) :
    ‖ε k‖ = 1 ∧ (Ω = halfDisc 2 → (ε k).im = 0) := by
  rcases hε with ⟨rfl, hε⟩ | ⟨rfl, hε⟩
  · obtain rfl : n = 2 := by simpa using congrArg List.length hε
    obtain ⟨h0, h1⟩ : ε 0 = 1 ∧ ε 1 = -1 := by simpa using hε
    fin_cases k <;> simp [h0, h1]
  · obtain rfl : n = 1 := by simpa using congrArg List.length hε
    obtain h0 : ε 0 = Complex.I := by simpa using hε
    obtain rfl : k = 0 := Subsingleton.elim _ _
    refine ⟨by rw [h0, Complex.norm_I], fun h => ?_⟩
    have h1 : -Complex.I ∈ halfDisc 2 := h ▸ by simp
    exact absurd h1.1 (by simp)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
  [ChartedSpace E X] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {M : Type}
  {J' : ℝ → EndoField E X} {i : M → X} {t₀ : ℝ} {U : Set (ℝ × X)}

/-- **The sheets at a node** are given by power series, which depend smoothly on the time and the
tails. -/
theorem IsNodeKind.exists_hasSheetSeries (hε : IsNodeKind Ω ε) {O : Set (ℝ × Series × Series)}
    {w : ℝ × Series × Series → S → X} (hO : O ∈ 𝓝 (t₀, 0, 0))
    (hw : ContMDiffOn (𝓘(ℝ, ℝ × Series × Series).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞
      (fun q : (ℝ × Series × Series) × S => w q.1 q.2) (O ×ˢ univ))
    (h : HasSheets J' i t₀ (w (t₀, 0, 0)) φ U Ω κ)
    (hT : ∀ e ∈ O, IsTailed J' i φ U Ω κ ε e (w e)) :
    ∃ x y : ℝ × Series × Series → Series × Series, ∀ᶠ e in 𝓝 (t₀, 0, 0), ContDiffAt ℝ ∞ x e ∧
      ContDiffAt ℝ ∞ y e ∧ HasSheetSeries φ Ω κ ε e.1 (w e) (x e) (y e) := by
  rcases hε with ⟨rfl, hε⟩ | ⟨rfl, hε⟩
  · obtain rfl : n = 2 := by simpa using congrArg List.length hε
    obtain rfl : ε = ![1, -1] := List.ofFn_injective (by simpa using hε)
    exact exists_hasSheetSeries_two hO hw h hT
  · obtain rfl : n = 1 := by simpa using congrArg List.length hε
    obtain rfl : ε = ![Complex.I] := List.ofFn_injective (by simpa using hε)
    exact exists_hasSheetSeries_one hO hw h hT

end BareCurves
