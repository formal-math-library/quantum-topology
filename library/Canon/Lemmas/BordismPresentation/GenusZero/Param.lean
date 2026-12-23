/-
Existence of parametrisations of genus zero e-surfaces by the model disc.
-/
import Canon.Lemmas.BordismPresentation.GenusZero.ModelHomeo
import Canon.Lemmas.BordismPresentation.GenusZero.PlanarModel

/-!
# Parametrisations exist

An e-surface of genus zero with `n ≥ 3` boundary circles is parametrised by the model disc with
`n - 1` holes: this is the planar model at the model's centres.

## Main results

* `BordismPresentation.GenusZero.exists_isParam`.
* `BordismPresentation.GenusZero.IsParam.apply_mem_boundary_iff`: interior to interior.
-/

open scoped Manifold ContDiff ComplexConjugate
open Metric Set Surface

noncomputable section

namespace BordismPresentation.GenusZero

/-- The centres of the holes are distinct. -/
theorem holeCentre_injective (k : ℕ) : Function.Injective (holeCentre k) := fun i j h =>
  by_contra fun hne => by
    have := two_le_norm_holeCentre_sub (k := k) hne
    rw [h, sub_self, norm_zero] at this
    linarith

/-- A model disc has as many centres as holes. -/
theorem card_holeCentres (k : ℕ) : (holeCentres k).card = k := by
  rw [holeCentres, Finset.card_image_of_injective _ (holeCentre_injective k), Finset.card_range]

/-- The closed holes lie inside the outer circle. -/
theorem norm_holeCentre_add_lt {k i : ℕ} (hk : 2 ≤ k) (hi : i < k) :
    ‖holeCentre k i‖ + 1 / 2 < nodeRadius k := by
  have h1 : (i : ℝ) + 1 ≤ k := by exact_mod_cast hi
  have h2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have h3 : 1 / (2 * (k : ℝ)) < 1 / 2 := by gcongr; linarith
  have h4 : |(2 * i + 1 - k : ℝ)| ≤ k - 1 := abs_le.2 ⟨by linarith, by linarith⟩
  rw [holeCentre, Complex.norm_real, Real.norm_eq_abs, nodeRadius]
  linarith

/-- The centres are symmetric in the imaginary axis. -/
theorem neg_conj_mem_holeCentres {k : ℕ} {z : ℂ} (hz : z ∈ holeCentres k) :
    -conj z ∈ holeCentres k := by
  obtain ⟨i, hi, rfl⟩ := mem_holeCentres.1 hz
  refine mem_holeCentres.2 ⟨k - 1 - i, by omega, ?_⟩
  rw [holeCentre, holeCentre, Complex.conj_ofReal, ← Complex.ofReal_neg, Nat.cast_sub (by omega),
    Nat.cast_sub (by omega)]
  push_cast
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- **Existence of parametrisations.**  An e-surface of genus zero with `n ≥ 3` boundary circles
is parametrised by the model disc with `n - 1` holes. -/
theorem exists_isParam [T2Space S] (X : ESurface I S) {n : ℕ} (hS : IsOfType S 0 n 0)
    (hn : 3 ≤ n) : ∃ Φ : ℂ → S, IsParam X (n - 1) Φ := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hk : 2 ≤ k := by omega
  obtain ⟨Φ, hc, hb, hbd, hC, hv, ho⟩ := exists_planarModel X
    (R := nodeRadius k) (a := holeCentres k) (nodeRadius_pos (by omega))
    (fun z hz => by
      obtain ⟨i, hi, rfl⟩ := mem_holeCentres.1 hz
      exact norm_holeCentre_add_lt hk hi)
    (fun z hz w hw hne => by
      obtain ⟨i, hi, rfl⟩ := mem_holeCentres.1 hz
      obtain ⟨j, hj, rfl⟩ := mem_holeCentres.1 hw
      exact one_lt_two.trans_le (two_le_norm_holeCentre_sub fun h => hne (congrArg _ h)))
    (fun z hz => neg_conj_mem_holeCentres hz) (by rwa [card_holeCentres])
  refine ⟨Φ, hc, hb.injOn, hb.image_eq, ho, ?_, hv⟩
  rw [boundary_eq_iUnion_circles hb hbd hC, image_sUnion, sUnion_image]
  rfl

/-- The model is its interior and its circles. -/
theorem modelDisc_eq (k : ℕ) (hk : 2 ≤ k) :
    modelDisc k = modelRegion k ∪ ⋃₀ modelCircles k ∧
      Disjoint (modelRegion k) (⋃₀ modelCircles k) := by
  refine ⟨subset_antisymm (fun z hz => ?_) ?_, ?_⟩
  · by_cases h : z ∈ modelRegion k
    · exact Or.inl h
    refine Or.inr ?_
    rcases (mem_closedBall_zero_iff.1 hz.1).lt_or_eq with hlt | heq
    · obtain ⟨w, hw, hzw⟩ := mem_iUnion₂.1 (not_not.1 fun h' => h ⟨mem_ball_zero_iff.2 hlt, h'⟩)
      exact ⟨_, Or.inr ⟨w, hw, rfl⟩, le_antisymm (mem_closedBall.1 hzw)
        (not_lt.1 fun h' => hz.2 (mem_iUnion₂.2 ⟨w, hw, h'⟩))⟩
    · exact ⟨_, Or.inl rfl, mem_sphere_zero_iff_norm.2 heq⟩
  · rintro z (hz | ⟨C, hC, hz⟩)
    · exact sdiff_subset_sdiff ball_subset_closedBall
        (iUnion₂_mono fun w _ => ball_subset_closedBall) hz
    · rcases hC with rfl | ⟨w, hw, rfl⟩
      · refine ⟨sphere_subset_closedBall hz, fun h => ?_⟩
        obtain ⟨w, hw, hzw⟩ := mem_iUnion₂.1 h
        obtain ⟨i, hi, rfl⟩ := mem_holeCentres.1 hw
        have h1 := norm_holeCentre_add_lt hk hi
        have h2 := norm_le_norm_add_norm_sub' z (holeCentre k i)
        rw [mem_sphere_zero_iff_norm] at hz
        rw [mem_ball, dist_eq_norm] at hzw
        linarith
      · obtain ⟨i, hi, rfl⟩ := mem_holeCentres.1 hw
        rw [mem_sphere, dist_eq_norm] at hz
        refine ⟨?_, fun h => ?_⟩
        · rw [mem_closedBall_zero_iff]
          linarith [norm_holeCentre_add_lt hk hi, norm_le_norm_add_norm_sub' z (holeCentre k i)]
        · obtain ⟨w', hw', hzw⟩ := mem_iUnion₂.1 h
          obtain ⟨j, hj, rfl⟩ := mem_holeCentres.1 hw'
          rw [mem_ball, dist_eq_norm] at hzw
          rcases eq_or_ne i j with rfl | hne
          · linarith
          · have h1 := norm_sub_le_norm_sub_add_norm_sub (holeCentre k i) z (holeCentre k j)
            rw [norm_sub_rev] at hz
            linarith [two_le_norm_holeCentre_sub (k := k) hne]
  · rw [disjoint_left]
    rintro z ⟨hz1, hz2⟩ ⟨C, rfl | ⟨w, hw, rfl⟩, hzC⟩
    · exact (mem_ball_zero_iff.1 hz1).ne (mem_sphere_zero_iff_norm.1 hzC)
    · exact hz2 (mem_iUnion₂.2 ⟨w, hw, sphere_subset_closedBall hzC⟩)

omit [FiniteDimensional ℝ E] in
/-- A point of the model goes to the boundary exactly when it is on a circle. -/
theorem IsParam.apply_mem_boundary_iff {X : ESurface I S} {k : ℕ} {Φ : ℂ → S}
    (hΦ : IsParam X k Φ) (hk : 2 ≤ k) {z : ℂ} (hz : z ∈ modelDisc k) :
    Φ z ∈ I.boundary S ↔ z ∉ modelRegion k := by
  rw [hΦ.boundary_eq]
  obtain ⟨he, hd⟩ := modelDisc_eq k hk
  constructor
  · rintro ⟨w, hw, e⟩ h
    have : w = z := hΦ.injOn (he ▸ Or.inr hw) hz e
    exact disjoint_left.1 hd h (this ▸ hw)
  · intro h
    rw [he] at hz
    exact mem_image_of_mem _ (hz.resolve_left h)

end BordismPresentation.GenusZero
