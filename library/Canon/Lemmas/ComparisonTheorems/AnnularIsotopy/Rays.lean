/-
Vertical continuations of the strings of annular tangles beyond the annulus.
-/
import Canon.Lemmas.AnnularIsotopy.AnnulusMarks

/-!
# Strings continued beyond the annulus

The strings of an annular tangle are continued beyond the annulus by vertical lines: through the
hole from the marked points on its lower edge to those on its upper edge, and from the marked points
of the outer rectangle upwards and downwards. Then horizontal lines near a marked point meet the
continued curve on both sides of the edge.
-/

open Set Filter Topology Complex PlanarAlgebra

namespace ComparisonTheorems.AnnularIsotopy

/-- The vertical continuations of the strings of annular tangles in `A_{j,k}`: segments through the
hole and rays upwards and downwards from the outer rectangle. -/
def rays (j k : ℕ) : Set ℂ :=
  {z | (∃ i : ℕ, 1 ≤ i ∧ i ≤ j ∧ z.re = i) ∧ z.im ∈ Icc 0 1} ∪
    {z | (∃ i : ℕ, 1 ≤ i ∧ i ≤ k ∧ z.re = ((j : ℝ) + 2) * i - 1 / 2) ∧
      (z.im ≤ -(1 / 2) ∨ (j : ℝ) + 3 / 2 ≤ z.im)}

/-- The continuations form a closed set. -/
theorem isClosed_rays (j k : ℕ) : IsClosed (rays j k) := by
  have h : ∀ (n : ℕ) (f : ℕ → ℝ), IsClosed {z : ℂ | ∃ i : ℕ, 1 ≤ i ∧ i ≤ n ∧ z.re = f i} := by
    intro n f
    have h1 : {z : ℂ | ∃ i : ℕ, 1 ≤ i ∧ i ≤ n ∧ z.re = f i} = re ⁻¹' (f '' Icc 1 n) := by
      ext z
      simp only [mem_ofPred_eq, mem_preimage, mem_image, mem_Icc, and_assoc, eq_comm]
    rw [h1]
    exact ((finite_Icc 1 n).image f).isClosed.preimage continuous_re
  refine ((h j _).inter (isClosed_Icc.preimage continuous_im)).union ((h k _).inter ?_)
  exact (isClosed_Iic.preimage continuous_im).union (isClosed_Ici.preimage continuous_im)

/-- The marked points are on the continuations. -/
theorem annulusMarks_subset_rays (j k : ℕ) : annulusMarks j k ⊆ rays j k := by
  intro z hz
  rcases mem_annulusMarks.1 hz with ⟨h, h1⟩ | ⟨h, h1⟩
  · exact Or.inl ⟨h, by rcases h1 with h1 | h1 <;> rw [h1] <;> simp⟩
  · exact Or.inr ⟨h, by rcases h1 with h1 | h1 <;> rw [h1] <;> simp⟩

/-- The continuations meet the annulus only in the marked points. -/
theorem mem_annulusMarks_of_mem_rays {j k : ℕ} {z : ℂ} (hz : z ∈ rays j k)
    (hA : z ∈ annulus j k) : z ∈ annulusMarks j k := by
  rw [mem_annulus' rfl rfl rfl] at hA
  refine mem_annulusMarks.2 ?_
  rcases hz with ⟨⟨i, h1, h2, h3⟩, h4⟩ | ⟨h, h4⟩
  · have h1' : (1 : ℝ) ≤ i := by exact_mod_cast h1
    have h2' : (i : ℝ) ≤ j := by exact_mod_cast h2
    refine Or.inl ⟨⟨i, h1, h2, h3⟩, ?_⟩
    by_contra hcon
    rw [not_or] at hcon
    exact hA.2 ⟨⟨by linarith, by linarith⟩, lt_of_le_of_ne h4.1 (Ne.symm hcon.1),
      lt_of_le_of_ne h4.2 hcon.2⟩
  · refine Or.inr ⟨h, ?_⟩
    rcases h4 with h4 | h4
    · exact Or.inl (le_antisymm h4 hA.1.2.1)
    · exact Or.inr (le_antisymm hA.1.2.2 h4)

/-- Near each of their points the continuations are the part of a vertical line outside the interior
of the annulus. -/
theorem eventually_mem_rays_iff {j k : ℕ} {p : ℂ} (hp : p ∈ rays j k) :
    ∀ᶠ z in 𝓝 p, z ∈ rays j k ↔ z.re = p.re ∧ (z ∈ annulus j k → z.im = p.im) := by
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hre : ∀ᶠ z : ℂ in 𝓝 p, z.re ∈ Ioo (p.re - 1 / 2) (p.re + 1 / 2) :=
    continuous_re.continuousAt.eventually (Ioo_mem_nhds (by linarith) (by linarith))
  have him : ∀ᶠ z : ℂ in 𝓝 p, z.im ∈ Ioo (p.im - 1 / 2) (p.im + 1 / 2) :=
    continuous_im.continuousAt.eventually (Ioo_mem_nhds (by linarith) (by linarith))
  -- strict inequalities for the height persist near `p`
  have hlt : ∀ c : ℝ, ∀ᶠ z : ℂ in 𝓝 p, p.im < c → z.im < c := fun c => by
    by_cases h : p.im < c
    · filter_upwards [continuous_im.continuousAt.eventually (Iio_mem_nhds h)] with z hz _ using hz
    · exact Eventually.of_forall fun z h' => absurd h' h
  have hgt : ∀ c : ℝ, ∀ᶠ z : ℂ in 𝓝 p, c < p.im → c < z.im := fun c => by
    by_cases h : c < p.im
    · filter_upwards [continuous_im.continuousAt.eventually (Ioi_mem_nhds h)] with z hz _ using hz
    · exact Eventually.of_forall fun z h' => absurd h' h
  have huniq : ∀ (c : ℝ) (i i' : ℕ), 1 ≤ c → |c * i' - c * i| < 1 → i' = i := by
    intro c i i' hc h
    by_contra hne
    have h1 : (1 : ℝ) ≤ |(i' : ℝ) - i| := by
      have h2 : (1 : ℤ) ≤ |(i' : ℤ) - i| := Int.one_le_abs (by omega)
      exact_mod_cast h2
    rw [← mul_sub, abs_mul, abs_of_pos (by linarith)] at h
    nlinarith
  have hmem := fun z : ℂ => mem_annulus' (j := j) (k := k) rfl rfl rfl (z := z)
  rcases hp with ⟨⟨i, h1, h2, h3⟩, h4, h5⟩ | ⟨⟨i, h1, h2, h3⟩, h4 | h4⟩
  · have h1' : (1 : ℝ) ≤ i := by exact_mod_cast h1
    have h2' : (i : ℝ) ≤ j := by exact_mod_cast h2
    filter_upwards [hre, him, hlt 1, hgt 0] with z hr hi hl hg
    have hA : z ∈ annulus j k ↔ z.im ≤ 0 ∨ 1 ≤ z.im := by
      rw [hmem]
      constructor
      · rintro ⟨-, h⟩
        by_contra hcon
        rw [not_or, not_le, not_le] at hcon
        exact h ⟨⟨by linarith [hr.1], by linarith [hr.2]⟩, hcon⟩
      · intro h
        refine ⟨⟨⟨by linarith [hr.1], by nlinarith [hr.2]⟩, by linarith [hi.1], by linarith [hi.2]⟩,
          fun h' => ?_⟩
        rcases h with h | h
        · exact absurd h'.2.1 (not_lt.2 h)
        · exact absurd h'.2.2 (not_lt.2 h)
    rw [hA]
    constructor
    · rintro (⟨⟨i', -, -, h6⟩, h7, h8⟩ | ⟨-, h7⟩)
      · have h9 : i' = i := huniq 1 i i' le_rfl (by
          rw [one_mul, one_mul, ← h6, ← h3, abs_lt]
          constructor <;> linarith [hr.1, hr.2])
        refine ⟨by rw [h6, h3, h9], fun h => ?_⟩
        rcases h with h | h
        · have h10 : z.im = 0 := le_antisymm h h7
          by_contra hne
          exact absurd (hg (lt_of_le_of_ne h4 fun h => hne (by rw [h10, h]))) (not_lt.2 h)
        · have h10 : z.im = 1 := le_antisymm h8 h
          by_contra hne
          exact absurd (hl (lt_of_le_of_ne h5 fun h => hne (by rw [h10, h]))) (not_lt.2 h)
      · rcases h7 with h7 | h7
        · linarith [hi.1]
        · linarith [hi.2]
    · rintro ⟨h6, h7⟩
      refine Or.inl ⟨⟨i, h1, h2, h6.trans h3⟩, ?_, ?_⟩
      · by_contra hcon
        have := h7 (Or.inl (not_le.1 hcon).le)
        linarith
      · by_contra hcon
        have := h7 (Or.inr (not_le.1 hcon).le)
        linarith
  · have h1' : (1 : ℝ) ≤ i := by exact_mod_cast h1
    have h2' : (i : ℝ) ≤ k := by exact_mod_cast h2
    have h6 : (j : ℝ) + 2 ≤ (j + 2) * i := by nlinarith
    have h7 : ((j : ℝ) + 2) * i ≤ (j + 2) * k := by nlinarith
    filter_upwards [hre, hlt 0, hlt (-(1 / 2))] with z hr hl hl'
    have hz0 : z.im < 0 := hl (by linarith)
    have hA : z ∈ annulus j k ↔ -(1 / 2) ≤ z.im := by
      rw [hmem]
      exact ⟨fun h => h.1.2.1, fun h => ⟨⟨⟨by linarith [hr.1], by linarith [hr.2]⟩, h, by linarith⟩,
        fun h' => by linarith [h'.2.1]⟩⟩
    rw [hA]
    constructor
    · rintro (⟨-, h8, -⟩ | ⟨⟨i', -, -, h8⟩, h9⟩)
      · linarith
      · have h10 : i' = i := huniq (j + 2) i i' (by linarith) (by
          rw [abs_lt]
          constructor <;> linarith [hr.1, hr.2])
        refine ⟨by rw [h8, h3, h10], fun h => ?_⟩
        by_contra hne
        rcases h9 with h9 | h9
        · exact absurd (hl' (lt_of_le_of_ne h4 fun h' => hne (by rw [h']; linarith))) (not_lt.2 h)
        · linarith
    · rintro ⟨h8, h9⟩
      refine Or.inr ⟨⟨i, h1, h2, h8.trans h3⟩, Or.inl ?_⟩
      by_contra hcon
      have := h9 (not_le.1 hcon).le
      linarith
  · have h1' : (1 : ℝ) ≤ i := by exact_mod_cast h1
    have h2' : (i : ℝ) ≤ k := by exact_mod_cast h2
    have h6 : (j : ℝ) + 2 ≤ (j + 2) * i := by nlinarith
    have h7 : ((j : ℝ) + 2) * i ≤ (j + 2) * k := by nlinarith
    filter_upwards [hre, hgt 1, hgt ((j : ℝ) + 3 / 2)] with z hr hg hg'
    have hz1 : 1 < z.im := hg (by linarith)
    have hA : z ∈ annulus j k ↔ z.im ≤ (j : ℝ) + 3 / 2 := by
      rw [hmem]
      exact ⟨fun h => h.1.2.2, fun h => ⟨⟨⟨by linarith [hr.1], by linarith [hr.2]⟩, by linarith, h⟩,
        fun h' => by linarith [h'.2.2]⟩⟩
    rw [hA]
    constructor
    · rintro (⟨-, -, h8⟩ | ⟨⟨i', -, -, h8⟩, h9⟩)
      · linarith
      · have h10 : i' = i := huniq (j + 2) i i' (by linarith) (by
          rw [abs_lt]
          constructor <;> linarith [hr.1, hr.2])
        refine ⟨by rw [h8, h3, h10], fun h => ?_⟩
        by_contra hne
        rcases h9 with h9 | h9
        · linarith
        · exact absurd (hg' (lt_of_le_of_ne h4 fun h' => hne (by rw [← h']; linarith))) (not_lt.2 h)
    · rintro ⟨h8, h9⟩
      refine Or.inr ⟨⟨i, h1, h2, h8.trans h3⟩, Or.inr ?_⟩
      by_contra hcon
      have := h9 (not_le.1 hcon).le
      linarith

end ComparisonTheorems.AnnularIsotopy
