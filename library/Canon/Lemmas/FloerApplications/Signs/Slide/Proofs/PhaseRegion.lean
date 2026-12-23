/-
Lemmas only: regions between a core and a graph with the signs of a shifted cosine.
-/
import Canon.Lemmas.FloerApplications.Signs.Slide.Proofs.MovingRegion

/-!
# Small triangles at graphs of cosine type

The moved circles of a thin slide and its waves are, in positive bands, graphs of functions with
the sign of `c - cos (s - φ)`, for values `c` in a small interval.  At a crossing whose cosine is
outside the interval they bound triangles with the strand and the core whose third vertex is the
rising zero, and these triangles keep clear of the falling zero.

## Main results

* `FarFloer.Signs.exists_phaseRegion`: the regions.
-/

noncomputable section

open Set Filter Topology Function Complex HeegaardFloer HeegaardFloer.ClassMaslov
open HeegaardFloer.CurveFamily Manifold3 FloerAnalysis FloerAnalysis.HS
open scoped Manifold ContDiff Real ComplexConjugate

namespace FarFloer.Signs

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [PreconnectedSpace S]
  {d : ℕ}

/-- An angle whose cosine avoids an interval has a representative between the angles of the
interval, with a window about all of them. -/
theorem exists_arc_of_cos_notMem {c₁ c₂ : ℝ} (h₁ : -1 < c₁) (h₁' : c₁ < 1) (h₂ : c₂ ≤ 1)
    (h₁₂ : c₁ ≤ c₂) {x : ℝ}
    (hx : Real.cos x ∉ Icc c₁ c₂) :
    ∃ σ L U lo : ℝ, (∃ m : ℤ, x = σ + m * (2 * π)) ∧ L < σ ∧ σ < U ∧ lo < Real.arccos c₂ ∧
      lo ≤ L ∧ Real.arccos c₁ < lo + 2 * π ∧ U ≤ lo + 2 * π ∧
      ((L = -Real.arccos c₂ ∧ U = Real.arccos c₂ ∧ c₂ < Real.cos x) ∨
        (L = Real.arccos c₁ ∧ U = 2 * π - Real.arccos c₁ ∧ Real.cos x < c₁)) := by
  have hc₁ : c₁ ≤ 1 := h₁'.le
  have hc₂ : -1 ≤ c₂ := h₁.le.trans h₁₂
  have e₁ := Real.cos_arccos h₁.le hc₁
  have e₂ := Real.cos_arccos hc₂ h₂
  have b₁ : Real.arccos c₁ < π := lt_of_le_of_ne (Real.arccos_le_pi _) fun e => by
    rw [e, Real.cos_pi] at e₁; linarith
  have b₂ : Real.arccos c₂ ≤ Real.arccos c₁ := Real.arccos_le_arccos h₁₂
  have n₁ := Real.arccos_nonneg c₁
  have n₂ := Real.arccos_nonneg c₂
  by_cases hA : c₂ < Real.cos x
  · obtain ⟨hl, hu⟩ := toIocMod_mem_Ioc Real.two_pi_pos (-π) x
    set σ := toIocMod Real.two_pi_pos (-π) x with hσ
    have hm : ∃ m : ℤ, x = σ + m * (2 * π) := ⟨toIocDiv Real.two_pi_pos (-π) x, by
      rw [hσ, toIocMod, zsmul_eq_mul]; ring⟩
    have hcos : Real.cos σ = Real.cos x := by
      obtain ⟨m, hm⟩ := hm; rw [hm, Real.cos_add_int_mul_two_pi]
    have habs : |σ| < Real.arccos c₂ := by
      by_contra hle
      have := Real.cos_le_cos_of_nonneg_of_le_pi n₂ (abs_le.2 ⟨hl.le, by linarith⟩) (not_lt.1 hle)
      rw [Real.cos_abs, hcos, e₂] at this
      linarith
    exact ⟨σ, _, _, -π, hm, (abs_lt.1 habs).1, (abs_lt.1 habs).2, by linarith [Real.pi_pos],
      by linarith, by linarith, by linarith, Or.inl ⟨rfl, rfl, hA⟩⟩
  · have hB : Real.cos x < c₁ := not_le.1 fun h => hx ⟨h, not_lt.1 hA⟩
    obtain ⟨hl, hu⟩ := toIcoMod_mem_Ico Real.two_pi_pos 0 x
    set σ := toIcoMod Real.two_pi_pos 0 x with hσ
    have hm : ∃ m : ℤ, x = σ + m * (2 * π) := ⟨toIcoDiv Real.two_pi_pos 0 x, by
      rw [hσ, toIcoMod, zsmul_eq_mul]; ring⟩
    have hcos : Real.cos σ = Real.cos x := by
      obtain ⟨m, hm⟩ := hm; rw [hm, Real.cos_add_int_mul_two_pi]
    have hlo : Real.arccos c₁ < σ := by
      by_contra hle
      have := Real.cos_le_cos_of_nonneg_of_le_pi hl (Real.arccos_le_pi c₁) (not_lt.1 hle)
      rw [hcos, e₁] at this
      linarith
    have hhi : σ < 2 * π - Real.arccos c₁ := by
      by_contra hle
      have := Real.cos_le_cos_of_nonneg_of_le_pi (x := 2 * π - σ) (y := Real.arccos c₁)
        (by linarith) (Real.arccos_le_pi c₁) (by linarith [not_lt.1 hle])
      rw [Real.cos_two_pi_sub, hcos, e₁] at this
      linarith
    have : 0 < Real.arccos c₁ := Real.arccos_pos.2 h₁'
    exact ⟨σ, _, _, -Real.arccos c₁, hm, hlo, hhi, by linarith, by linarith, by linarith,
      by linarith, Or.inr ⟨rfl, rfl, hB⟩⟩

/-- **The triangle at a graph of cosine type.**  In a positive band let the cosine at a crossing,
measured from `φ`, avoid `[c₁, c₂]`.  There are a neighbourhood and a bound so that every graph
below the bound with its derivative, of the sign of `c - cos (s - φ)` with `c` in the interval and
rising at `φ + arccos c`, bounds a region with the strand and the core at its common points with
the strand near the crossing; it avoids the falling zero and keeps on its side of the zeros. -/
theorem exists_phaseRegion {G : ℝ × ℝ → S} (hG : Isotopy.IsBand G)
    (hpos : Isotopy.IsPositiveAt G 0) {a : Fin d → Circle → S} (ha : IsCurveFamily a) (k : Fin d)
    {β : Circle → S}
    (hβ1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => β (Circle.exp θ))
    (hβ : ∀ s : ℝ, β (Circle.exp s) = G (s, 0)) {u₀ : Circle} {s₀ φ : ℝ}
    (h₀ : a k u₀ = G (s₀, 0))
    (htr : (conj (velocity (a k) u₀) * velocity β (Circle.exp s₀)).im ≠ 0) {c₁ c₂ : ℝ}
    (h₁ : -1 < c₁) (h₁' : c₁ < 1) (h₂ : c₂ ≤ 1) (h₁₂ : c₁ ≤ c₂)
    (hx : Real.cos (s₀ - φ) ∉ Icc c₁ c₂) :
    ∃ N ∈ 𝓝 (G (s₀, 0)), ∃ τ > 0, ∀ h : ℝ → ℝ, ContDiff ℝ 1 h → Periodic h (2 * π) →
      (∀ s, |h s| < τ) → (∀ s, |deriv h s| < τ) → ∀ c ∈ Icc c₁ c₂, c < 1 →
      (∀ s, (0 < h s ↔ Real.cos (s - φ) < c) ∧ (h s < 0 ↔ c < Real.cos (s - φ))) →
      0 < deriv h (φ + Real.arccos c) →
      ∀ γ : Circle → S, (∀ s : ℝ, γ (Circle.exp s) = G (s, h s)) →
      ∀ v ∈ range (a k) ∩ range γ, v ∈ N →
      ∃ (K E : Set S) (Φ : S → ℂ) (Ψ : ℂ → S) (χ : OpenPartialHomeomorph S ℂ),
        IsTranslateRegion (circleSet a) (a k) β γ K E Φ Ψ χ ∧
        K ⊆ G '' {p | (Real.cos (s₀ - φ) < c₁ → Real.cos (p.1 - φ) ≤ c) ∧ p.2 ∈ uIcc 0 (h p.1) ∧
          |p.2| < 1} ∧
        G (φ - Real.arccos c, 0) ∉ K ∧
        Ψ (-I) = G (s₀, 0) ∧ Ψ I = v ∧ Ψ (-1) = G (φ + Real.arccos c, 0) := by
  obtain ⟨σ, L, U, lo, ⟨m, hm⟩, hL, hU, hlo₂, hloL, hlo₁, hUlo, hcase⟩ :=
    exists_arc_of_cos_notMem h₁ h₁' h₂ h₁₂ hx
  set ρ := min (σ - L) (U - σ) / 2 with hρdef
  have hρ : 0 < ρ := half_pos (lt_min (sub_pos.2 hL) (sub_pos.2 hU))
  have hρL : L < σ - ρ ∧ σ + ρ < U := by
    constructor <;>
      linarith [min_le_left (σ - L) (U - σ), min_le_right (σ - L) (U - σ), lt_min (sub_pos.2 hL)
        (sub_pos.2 hU)]
  have hs₀ : G (φ + σ, 0) = G (s₀, 0) := by
    rw [show s₀ = φ + σ + m * (2 * π) by linarith, hG.periodic_int]
  have htr' : (conj (velocity (a k) u₀) * velocity β (Circle.exp (φ + σ))).im ≠ 0 := by
    rwa [show Circle.exp (φ + σ) = Circle.exp s₀ from
      Circle.exp_eq_exp.2 ⟨-m, by push_cast; linarith⟩]
  have haway : Disjoint (Icc (φ + σ - ρ) (φ + σ + ρ))
      (Icc (φ + Real.arccos c₂) (φ + Real.arccos c₁)) := disjoint_left.2 fun x hx hx' => by
    rcases hcase with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩
    · linarith [hx.2, hx'.1, hρL.2]
    · linarith [hx.1, hx'.2, hρL.1]
  obtain ⟨N, hN, τ, hτ, hreg⟩ := exists_movingRegion hG hpos ha k hβ1 hβ (h₀.trans hs₀.symm) htr'
    (lo := φ + lo) (hi := φ + (lo + 2 * π)) (by linarith) (by linarith) (by linarith) hρ
    (fun x hx => ⟨by linarith [hx.1, hρL.1], by linarith [hx.2, hρL.2]⟩) haway
  refine ⟨N, hs₀ ▸ hN, τ, hτ, fun h hh hper hval hder c hc hc1 hsign hslope γ hγ v hv hvN => ?_⟩
  have hcl : -1 ≤ c := h₁.le.trans hc.1
  have hcos := Real.cos_arccos hcl hc1.le
  set t := Real.arccos c with htdef
  have ht0 : 0 < t := Real.arccos_pos.2 hc1
  have htπ : t < π := lt_of_le_of_ne (Real.arccos_le_pi _) fun e => by
    rw [e, Real.cos_pi] at hcos; linarith [hc.1]
  have ht : t ∈ Icc (Real.arccos c₂) (Real.arccos c₁) :=
    ⟨Real.arccos_le_arccos hc.2, Real.arccos_le_arccos hc.1⟩
  have hzero : h (φ + t) = 0 := by
    obtain ⟨hp, hn⟩ := hsign (φ + t)
    rw [add_sub_cancel_left, hcos] at hp hn
    exact le_antisymm (not_lt.1 fun h' => lt_irrefl _ (hp.1 h'))
      (not_lt.1 fun h' => lt_irrefl _ (hn.1 h'))
  -- the arc from the zero to the crossing, on one side of the zeros
  have harc : ∀ s' ∈ Icc (φ + σ - ρ) (φ + σ + ρ), ∀ s ∈ uIcc (φ + t) s',
      (L = -Real.arccos c₂ ∧ -t < s - φ ∧ s - φ ≤ t) ∨
        (L = Real.arccos c₁ ∧ t ≤ s - φ ∧ s - φ < 2 * π - t) := by
    intro s' hs' s hs
    rcases mem_uIcc.1 hs with ⟨k1, k2⟩ | ⟨k1, k2⟩ <;>
      rcases hcase with ⟨eL, eU, -⟩ | ⟨eL, eU, -⟩ <;>
      first
        | exact Or.inl ⟨eL, by linarith [hs'.1, hρL.1, ht.1], by linarith [hs'.2, hρL.2, ht.1]⟩
        | exact Or.inr ⟨eL, by linarith [hs'.1, hρL.1, ht.2], by linarith [hs'.2, hρL.2, ht.2]⟩
  have hAB : ∀ x, -t < x → x < t → c < Real.cos x := fun x h1 h2 => by
    rw [← hcos, ← Real.cos_abs x]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg x) htπ.le (abs_lt.2 ⟨h1, h2⟩)
  have hBA : ∀ x, t < x → x < 2 * π - t → Real.cos x < c := fun x h1 h2 => by
    rw [← hcos]
    rcases le_or_gt x π with hle | hgt
    · exact Real.cos_lt_cos_of_nonneg_of_le_pi ht0.le hle h1
    · rw [← Real.cos_two_pi_sub x]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi ht0.le (by linarith) (by linarith)
  obtain ⟨K, E, Φ, Ψ, χ, hR, hK, hx', hI, hy⟩ := hreg h hh hper hval hder (φ + t)
    ⟨by linarith [ht.1], by linarith [ht.2]⟩ hzero hslope (fun s' hs' s hs hne => by
      rcases harc s' hs' s hs with ⟨-, e1, e2⟩ | ⟨-, e1, e2⟩
      · have hlt : s - φ < t := lt_of_le_of_ne e2 fun e => hne (by linarith)
        exact mul_pos_of_neg_of_neg (by linarith) ((hsign s).2.2 (hAB _ e1 hlt))
      · have hlt : t < s - φ := lt_of_le_of_ne e1 fun e => hne (by linarith)
        exact mul_pos (by linarith) ((hsign s).1.2 (hBA _ hlt e2)))
    γ hγ v hv hvN
  refine ⟨K, E, Φ, Ψ, χ, hR, fun q hq => ?_, fun hmem => ?_, hx'.trans hs₀, hI, hy⟩
  · obtain ⟨p, ⟨⟨s', hs', hps⟩, hp2, hp3⟩, rfl⟩ := hK hq
    refine ⟨p, ⟨fun hlt => ?_, hp2, hp3⟩, rfl⟩
    rcases hcase with ⟨-, -, hA⟩ | ⟨eL, -, -⟩
    · linarith
    rcases harc s' hs' p.1 hps with ⟨eL', -⟩ | ⟨-, e1, e2⟩
    · rw [eL] at eL'
      linarith [Real.arccos_nonneg c₂, ht.1, ht.2]
    · rcases e1.lt_or_eq with e | e
      · exact (hBA _ e e2).le
      · rw [← e, hcos]
  · obtain ⟨p, ⟨⟨s', hs', hps⟩, -, hp3⟩, hpq⟩ := hK hmem
    obtain ⟨-, n, hn⟩ := hG.injective p (φ - t, 0) hp3 (by norm_num) hpq
    simp only at hn
    have hnc : (n : ℝ) ≤ -1 ∨ (n : ℝ) = 0 ∨ 1 ≤ (n : ℝ) := by
      rcases lt_trichotomy n 0 with h' | h' | h'
      · exact Or.inl (by exact_mod_cast (by omega : n ≤ -1))
      · exact Or.inr (Or.inl (by exact_mod_cast h'))
      · exact Or.inr (Or.inr (by exact_mod_cast (by omega : 1 ≤ n)))
    have := Real.two_pi_pos
    rcases harc s' hs' p.1 hps with ⟨-, e1, e2⟩ | ⟨-, e1, e2⟩ <;>
      rcases hnc with h' | h' | h' <;> nlinarith

end FarFloer.Signs

end
