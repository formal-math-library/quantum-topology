/-
Paths of lines with complements in a complex bundle.
-/
import Canon.Lemmas.BareCurves.Linear.FieldsWithoutZeros
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Paths of lines with complements

Two fields of complex lines in a bundle over a surface, with complements, are given by sections
without zeros and by forms that are one on them.  If segments join the sections over a closed set
that contains the boundary, then the sections are joined by a path of sections without zeros over
the whole surface, as the bundle has real rank greater than three.  The forms are joined as well.

## Main result

* `BareCurves.exists_linePath`: the path.
-/

open Filter Function Manifold Module Set Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H N] [IsManifold I ∞ N] [SigmaCompactSpace N] [T2Space N]
  [SecondCountableTopology N] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [FiniteDimensional ℂ V] {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P]

/-- **Paths of lines with complements** between `z₀`, `μ₀` and `z₁`, `μ₁`.  On the closed set `B`
the sections are on a segment, and the forms vanish on the segment from `y₀` to `y₁`. -/
theorem exists_linePath {z₀ z₁ y₀ y₁ : N → V} (hz₀ : ContMDiff I 𝓘(ℝ, V) ∞ z₀)
    (hz₁ : ContMDiff I 𝓘(ℝ, V) ∞ z₁) (hy₀ : ContMDiff I 𝓘(ℝ, V) ∞ y₀)
    (hy₁ : ContMDiff I 𝓘(ℝ, V) ∞ y₁) {μ₀ μ₁ : N → V →L[ℂ] ℂ}
    (hμ₀ : ContMDiff I 𝓘(ℝ, V →L[ℂ] ℂ) ∞ μ₀) (hμ₁ : ContMDiff I 𝓘(ℝ, V →L[ℂ] ℂ) ∞ μ₁)
    (hμz₀ : ∀ p, μ₀ p (z₀ p) = 1) (hμz₁ : ∀ p, μ₁ p (z₁ p) = 1) {B : Set N} (hB : IsClosed B)
    (hBi : Bᶜ ⊆ I.interior N) (hμy₀ : ∀ p ∈ B, μ₀ p (y₀ p) = 0) (hμy₁ : ∀ p ∈ B, μ₁ p (y₁ p) = 0)
    (hind : ∀ p ∈ B, ∀ t ∈ Icc (0 : ℝ) 1,
      LinearIndependent ℂ ![(1 - t) • z₀ p + t • z₁ p, (1 - t) • y₀ p + t • y₁ p])
    {L : N → P →L[ℝ] V} (hL : ∀ c, ContMDiff I 𝓘(ℝ, V) ∞ fun p => L p c)
    (hd : ∀ p, finrank ℝ E + 1 < finrank ℝ (LinearMap.range (L p).toLinearMap)) :
    ∃ (z : ℝ × N → V) (μ : ℝ × N → V →L[ℂ] ℂ), ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, V) ∞ z ∧
      ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, V →L[ℂ] ℂ) ∞ μ ∧ (∀ q, μ q (z q) = 1) ∧
      (∀ p, (z (0, p) = z₀ p ∧ μ (0, p) = μ₀ p) ∧ z (1, p) = z₁ p ∧ μ (1, p) = μ₁ p) ∧
      ∀ q, ∃ t ∈ Icc (0 : ℝ) 1, (∃ c, z q = (1 - t) • z₀ q.2 + t • z₁ q.2 + L q.2 c) ∧
        (q.2 ∈ B → z q = (1 - t) • z₀ q.2 + t • z₁ q.2 ∧
          μ q ((1 - t) • y₀ q.2 + t • y₁ q.2) = 0) := by
  have : LocallyCompactSpace N := Manifold.locallyCompact_of_finiteDimensional I
  have : FiniteDimensional ℝ V := Module.Finite.trans ℂ V
  have hτ : ∀ a b : ℝ, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × N =>
      Real.smoothTransition (a * q.1 + b) := fun a b =>
    (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).add
      contDiff_const)).contMDiff.comp contMDiff_fst
  let σ : ℝ → ℝ := fun s => Real.smoothTransition (3 * s + -1)
  have hσ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × N => σ q.1 := hτ 3 (-1)
  have hσ' : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × N => 1 - σ q.1 :=
    contMDiff_const.sub hσ
  have hσI : ∀ s, σ s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  -- the segment, and a small change of it
  let w : ℝ × N → V := fun q => (1 - σ q.1) • z₀ q.2 + σ q.1 • z₁ q.2
  let y : ℝ × N → V := fun q => (1 - σ q.1) • y₀ q.2 + σ q.1 • y₁ q.2
  have hw : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, V) ∞ w :=
    (hσ'.smul (hz₀.comp contMDiff_snd)).add (hσ.smul (hz₁.comp contMDiff_snd))
  have hy : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, V) ∞ y :=
    (hσ'.smul (hy₀.comp contMDiff_snd)).add (hσ.smul (hy₁.comp contMDiff_snd))
  obtain ⟨χ, hχs, hχ, -⟩ := hB.isOpen_compl.exists_contMDiff_support_eq (n := ⊤) I
  have hχ0 : ∀ p, χ p ≠ 0 ↔ p ∉ B := fun p => Set.ext_iff.1 hχs p
  let ψ : ℝ × N → ℝ := fun q => σ q.1 * (1 - σ q.1) * χ q.2
  have hψ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ ψ := (hσ.mul hσ').mul (hχ.comp contMDiff_snd)
  obtain ⟨c, hc⟩ := (dense_setOf_forall_add_smul_ne_zero (I := 𝓘(ℝ, ℝ).prod I)
    (L := fun q : ℝ × N => L q.2) (fun c => ((hL c).comp contMDiff_snd).of_le (by simp))
    (hw.of_le (by simp)) (hψ.of_le (by simp)) (fun q hq => by
      rw [ModelWithCorners.interior_prod]
      exact ⟨by simp [ModelWithCorners.interior_eq_univ],
        hBi ((hχ0 _).1 (right_ne_zero_of_mul hq))⟩)
    fun q _ => by
      rw [finrank_prod, finrank_self, add_comm]
      exact hd q.2).nonempty
  let z : ℝ × N → V := fun q => w q + ψ q • L q.2 c
  have hz : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, V) ∞ z :=
    hw.add (hψ.smul ((hL c).comp contMDiff_snd))
  have hne : ∀ {μ : V →L[ℂ] ℂ} {x : V}, μ x = 1 → x ≠ 0 := fun h h0 => by
    rw [h0, map_zero] at h
    exact zero_ne_one h
  have hzw : ∀ q, ψ q = 0 → z q = w q := fun q hq => by
    simp only [z, hq, zero_smul, add_zero]
  have hzB : ∀ q, q.2 ∈ B → z q = w q := fun q hq => hzw q (by
    simp only [ψ, not_not.1 fun h => (hχ0 _).1 h hq, mul_zero])
  have h0 : ∀ q, σ q.1 = 0 → z q = z₀ q.2 ∧ y q = y₀ q.2 := fun q hq => by
    rw [hzw q (by simp only [ψ, hq, zero_mul])]
    simp [w, y, hq]
  have h1 : ∀ q, σ q.1 = 1 → z q = z₁ q.2 ∧ y q = y₁ q.2 := fun q hq => by
    rw [hzw q (by simp only [ψ, hq, sub_self, mul_zero, zero_mul])]
    simp [w, y, hq]
  have hz0 : ∀ q, z q ≠ 0 := fun q => by
    by_cases hq : ψ q = 0
    · obtain h | h := mul_eq_zero.1 hq
      · obtain h | h := mul_eq_zero.1 h
        · rw [(h0 q h).1]
          exact hne (hμz₀ _)
        · rw [(h1 q (by linarith)).1]
          exact hne (hμz₁ _)
      · have hqB : q.2 ∈ B := by_contra fun h' => (hχ0 _).2 h' h
        rw [hzB q hqB]
        exact (hind _ hqB _ (hσI q.1)).ne_zero 0
    · exact hc q hq
  -- the forms
  obtain ⟨θ, hθ, hθz, hθy⟩ := exists_form_apply_eq_one hz hy hz0 (hB.preimage continuous_snd)
    fun q hq => by
      rw [hzB q hq]
      exact hind _ hq _ (hσI q.1)
  let α : ℝ × N → ℝ := fun q => 1 - Real.smoothTransition (3 * q.1 + 0)
  let β : ℝ × N → ℝ := fun q => Real.smoothTransition (3 * q.1 + -2)
  have hα : ∀ q, α q ≠ 0 → σ q.1 = 0 := fun q hq => by
    refine Real.smoothTransition.zero_of_nonpos ?_
    by_contra h
    exact hq (by
      simp only [α, Real.smoothTransition.one_of_one_le (x := 3 * q.1 + 0) (by linarith), sub_self])
  have hβ : ∀ q, β q ≠ 0 → σ q.1 = 1 := fun q hq => by
    refine Real.smoothTransition.one_of_one_le ?_
    by_contra h
    exact hq (Real.smoothTransition.zero_of_nonpos (by linarith))
  let μ : ℝ × N → V →L[ℂ] ℂ := fun q => θ q + α q • (μ₀ q.2 - θ (0, q.2)) +
    β q • (μ₁ q.2 - θ (1, q.2))
  have hp : ∀ s : ℝ, ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞ fun q : ℝ × N => (s, q.2) :=
    fun s => contMDiff_const.prodMk contMDiff_snd
  have hμ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, V →L[ℂ] ℂ) ∞ μ :=
    (hθ.add ((contMDiff_const.sub (hτ 3 0)).smul ((hμ₀.comp contMDiff_snd).sub
      (hθ.comp (hp 0))))).add ((hτ 3 (-2)).smul ((hμ₁.comp contMDiff_snd).sub (hθ.comp (hp 1))))
  have hμx : ∀ q x, μ q x = θ q x + α q • (μ₀ q.2 x - θ (0, q.2) x) +
      β q • (μ₁ q.2 x - θ (1, q.2) x) := fun _ _ => rfl
  have hσ0 : σ 0 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
  have hσ1 : σ 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
  have hα0 : ∀ q x, (σ q.1 = 0 → μ₀ q.2 x = θ (0, q.2) x) →
      α q • (μ₀ q.2 x - θ (0, q.2) x) = 0 := fun q x h => by
    by_cases hq : α q = 0
    · rw [hq, zero_smul]
    · rw [h (hα q hq), sub_self, smul_zero]
  have hβ0 : ∀ q x, (σ q.1 = 1 → μ₁ q.2 x = θ (1, q.2) x) →
      β q • (μ₁ q.2 x - θ (1, q.2) x) = 0 := fun q x h => by
    by_cases hq : β q = 0
    · rw [hq, zero_smul]
    · rw [h (hβ q hq), sub_self, smul_zero]
  refine ⟨z, μ, hz, hμ, fun q => ?_, fun p => ⟨⟨(h0 (0, p) hσ0).1, ?_⟩, (h1 (1, p) hσ1).1, ?_⟩,
    fun q => ⟨σ q.1, hσI _, ⟨ψ q • c, ?_⟩, fun hq => ⟨hzB q hq, ?_⟩⟩⟩
  · rw [hμx, hα0, hβ0, hθz, add_zero, add_zero]
    · intro h
      rw [(h1 q h).1, hμz₁, ← (h1 (1, q.2) hσ1).1, hθz]
    · intro h
      rw [(h0 q h).1, hμz₀, ← (h0 (0, q.2) hσ0).1, hθz]
  · have h2 : α (0, p) = 1 := by simp [α]
    have h3 : β (0, p) = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
    refine ContinuousLinearMap.ext fun x => ?_
    rw [hμx, h2, h3, one_smul, zero_smul, add_zero, add_sub_cancel]
  · have h2 : α (1, p) = 0 := by
      simp only [α, Real.smoothTransition.one_of_one_le (x := 3 * 1 + 0) (by norm_num), sub_self]
    have h3 : β (1, p) = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
    refine ContinuousLinearMap.ext fun x => ?_
    rw [hμx, h2, h3, one_smul, zero_smul, add_zero, add_sub_cancel]
  · rw [map_smul]
  · show μ q (y q) = 0
    rw [hμx, hα0, hβ0, hθy q hq, add_zero, add_zero]
    · intro h
      rw [(h1 q h).2, hμy₁ _ hq, ← (h1 (1, q.2) hσ1).2, hθy (1, q.2) hq]
    · intro h
      rw [(h0 q h).2, hμy₀ _ hq, ← (h0 (0, q.2) hσ0).2, hθy (0, q.2) hq]

end BareCurves
