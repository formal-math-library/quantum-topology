/-
Humphries systems from meridians, longitudes and the curves between neighbouring handles.
-/
import Canon.Lemmas.Surface.DualCurveComplement
import Canon.Surface.HumphriesSystem

/-!
# Humphries systems from the curves of the handles

For `g` handles take a meridian `a i` and a longitude `b i` of each, and for two neighbouring
handles a curve `v i` between them.  If `a i` crosses only `b i`, and `v i` crosses only `b i`
and `b (i + 1)`, each once, then `a 0, b 0, v 0, b 1, …, b (g - 1)` with the further curve `a 1`
is a Humphries system: no curve separates, as each is crossed once by another.

## Main definitions

* `BordismPresentation.Generation.humphriesChain a b v`: the labelled curves.
* `BordismPresentation.Generation.IsHandleCurves g a b v`: the crossing pattern of the curves of
  `g` handles.

## Main results

* `BordismPresentation.Generation.IsHandleCurves.isHumphriesSystem`: the criterion.
* `BordismPresentation.Generation.isSimpleClosedCurve_of_two_arcs`: two arcs with common ends
  only make a simple closed curve.
-/

open Set Topology Surface

noncomputable section

namespace BordismPresentation.Generation

variable {X : Type*} [TopologicalSpace X]

/-- The curves labelled as by Humphries: `0` is the meridian `a 1`, `1` the meridian `a 0`, the
positive even labels are the longitudes and the other odd labels the curves between handles. -/
def humphriesChain (a b v : ℕ → Set X) : ℕ → Set X
  | 0 => a 1
  | 1 => a 0
  | n + 2 => if Even n then b (n / 2) else v (n / 2)

/-- The curves `a i`, `b i` of `g` handles and `v i` between the handles `i` and `i + 1` are
simple closed curves, `a i` crosses `b i` once, `v i` crosses `b i` and `b (i + 1)` once, and
all other pairs are disjoint, except perhaps two meridians other than the first two. -/
structure IsHandleCurves (g : ℕ) (a b v : ℕ → Set X) : Prop where
  /-- The meridians are simple closed curves. -/
  isSimpleClosedCurve_a : ∀ i < g, IsSimpleClosedCurve (a i)
  /-- The longitudes are simple closed curves. -/
  isSimpleClosedCurve_b : ∀ i < g, IsSimpleClosedCurve (b i)
  /-- The curves between handles are simple closed curves. -/
  isSimpleClosedCurve_v : ∀ i, i + 1 < g → IsSimpleClosedCurve (v i)
  /-- A meridian crosses the longitude of its handle once. -/
  crossOnce_ab : ∀ i < g, CrossOnce (a i) (b i)
  /-- A curve between handles crosses the longitude of the first once. -/
  crossOnce_bv : ∀ i, i + 1 < g → CrossOnce (b i) (v i)
  /-- A curve between handles crosses the longitude of the second once. -/
  crossOnce_vb : ∀ i, i + 1 < g → CrossOnce (v i) (b (i + 1))
  /-- Different meridians are disjoint. -/
  disjoint_aa : ∀ i < g, ∀ j < g, i ≠ j → Disjoint (a i) (a j)
  /-- A meridian misses the longitudes of other handles. -/
  disjoint_ab : ∀ i < g, ∀ j < g, i ≠ j → Disjoint (a i) (b j)
  /-- A meridian misses the curves between handles. -/
  disjoint_av : ∀ i < g, ∀ j, j + 1 < g → Disjoint (a i) (v j)
  /-- Different longitudes are disjoint. -/
  disjoint_bb : ∀ i < g, ∀ j < g, i ≠ j → Disjoint (b i) (b j)
  /-- A longitude misses the curves between two other handles. -/
  disjoint_bv : ∀ i < g, ∀ j, j + 1 < g → i ≠ j → i ≠ j + 1 → Disjoint (b i) (v j)
  /-- Different curves between handles are disjoint. -/
  disjoint_vv : ∀ i, i + 1 < g → ∀ j, j + 1 < g → i ≠ j → Disjoint (v i) (v j)

namespace IsHandleCurves

variable {g : ℕ} {a b v : ℕ → Set X}

omit [TopologicalSpace X] in
/-- A label of Humphries is that of one of the curves of the handles. -/
theorem label_cases {n : ℕ} (hn : n ∈ humphriesIndices g) :
    (∃ i, i < g ∧ ((n = 0 ∧ i = 1) ∨ (n = 1 ∧ i = 0)) ∧ humphriesChain a b v n = a i) ∨
      (∃ i, i < g ∧ n = 2 * i + 2 ∧ humphriesChain a b v n = b i) ∨
      ∃ i, i + 1 < g ∧ n = 2 * i + 3 ∧ humphriesChain a b v n = v i := by
  unfold humphriesIndices at hn
  split_ifs at hn with h2 <;> simp only [Finset.mem_range, Finset.mem_Icc] at hn
  all_goals rcases n with - | - | n
  all_goals first
    | exact Or.inl ⟨1, by omega, by omega, rfl⟩
    | exact Or.inl ⟨0, by omega, by omega, rfl⟩
    | omega
    | rcases Nat.even_or_odd' n with ⟨i, rfl | rfl⟩
      · refine Or.inr (Or.inl ⟨i, by omega, by omega, ?_⟩)
        simp [humphriesChain]
      · refine Or.inr (Or.inr ⟨i, by omega, by omega, ?_⟩)
        simp only [humphriesChain, Nat.not_even_bit1, if_false]
        congr 1
        omega

/-- Every curve of the chain is a simple closed curve crossed once by another. -/
theorem exists_crossOnce (h : IsHandleCurves g a b v) {n : ℕ} (hn : n ∈ humphriesIndices g) :
    IsSimpleClosedCurve (humphriesChain a b v n) ∧
      ∃ d, IsSimpleClosedCurve d ∧ CrossOnce (humphriesChain a b v n) d := by
  rcases label_cases (a := a) (b := b) (v := v) hn with
    ⟨i, hi, -, e⟩ | ⟨i, hi, -, e⟩ | ⟨i, hi, -, e⟩ <;> rw [e]
  · exact ⟨h.isSimpleClosedCurve_a i hi, _, h.isSimpleClosedCurve_b i hi, h.crossOnce_ab i hi⟩
  · exact ⟨h.isSimpleClosedCurve_b i hi, _, h.isSimpleClosedCurve_a i hi,
      (h.crossOnce_ab i hi).symm⟩
  · exact ⟨h.isSimpleClosedCurve_v i hi, _, h.isSimpleClosedCurve_b i (by omega),
      (h.crossOnce_bv i hi).symm⟩

/-- Consecutive curves of the chain cross once, and so do the curves `0` and `4`. -/
theorem crossOnce_of_meets (h : IsHandleCurves g a b v) {n n' : ℕ} (hn : n ∈ humphriesIndices g)
    (hn' : n' ∈ humphriesIndices g) (hm : 1 ≤ n ∧ n' = n + 1 ∨ n = 0 ∧ n' = 4) :
    CrossOnce (humphriesChain a b v n) (humphriesChain a b v n') := by
  rcases label_cases (a := a) (b := b) (v := v) hn with
      ⟨i, hi, hni, e⟩ | ⟨i, hi, hni, e⟩ | ⟨i, hi, hni, e⟩ <;>
    rcases label_cases (a := a) (b := b) (v := v) hn' with
      ⟨j, hj, hnj, e'⟩ | ⟨j, hj, hnj, e'⟩ | ⟨j, hj, hnj, e'⟩ <;>
    rw [e, e'] <;> try (exfalso; omega)
  · obtain rfl : j = i := by omega
    exact h.crossOnce_ab _ hj
  · obtain rfl : i = j := by omega
    exact h.crossOnce_bv _ hj
  · obtain rfl : j = i + 1 := by omega
    exact h.crossOnce_vb _ hi

/-- **The curves of the handles form a Humphries system** on a connected surface. -/
theorem isHumphriesSystem [T2Space X] [PreconnectedSpace X]
    (hX : ∀ x : X, ∃ e : OpenPartialHomeomorph X ℂ, x ∈ e.source) (h : IsHandleCurves g a b v) :
    IsHumphriesSystem g (humphriesChain a b v) where
  isNonseparatingCurve n hn := by
    obtain ⟨hc, d, hd, hcd⟩ := h.exists_crossOnce hn
    obtain ⟨φ, -, -, hφc, -⟩ := id hcd
    refine ⟨hc, ⟨φ (0, 1), fun hmem => ?_⟩, isPreconnected_compl_of_crossOnce hX hc hd hcd⟩
    have : ((0 : ℝ), (1 : ℝ)) ∈ φ ⁻¹' humphriesChain a b v n := hmem
    rw [hφc] at this
    exact one_ne_zero (α := ℝ) this
  crossOnce n hn n' hn' hm := by
    rcases hm with hm | hm | hm | hm
    exacts [h.crossOnce_of_meets hn hn' (Or.inl hm), (h.crossOnce_of_meets hn' hn (Or.inl hm)).symm,
      h.crossOnce_of_meets hn hn' (Or.inr hm),
      (h.crossOnce_of_meets hn' hn (Or.inr ⟨hm.2, hm.1⟩)).symm]
  disjoint n hn n' hn' hne hm := by
    unfold humphriesMeets at hm
    rcases label_cases (a := a) (b := b) (v := v) hn with
        ⟨i, hi, hni, e⟩ | ⟨i, hi, hni, e⟩ | ⟨i, hi, hni, e⟩ <;>
      rcases label_cases (a := a) (b := b) (v := v) hn' with
        ⟨j, hj, hnj, e'⟩ | ⟨j, hj, hnj, e'⟩ | ⟨j, hj, hnj, e'⟩ <;> rw [e, e']
    · exact h.disjoint_aa i hi j hj (by omega)
    · exact h.disjoint_ab i hi j hj (by omega)
    · exact h.disjoint_av i hi j hj
    · exact (h.disjoint_ab j hj i hi (by omega)).symm
    · exact h.disjoint_bb i hi j hj (by omega)
    · exact h.disjoint_bv i hi j hj (by omega) (by omega)
    · exact (h.disjoint_av j hj i hi).symm
    · exact (h.disjoint_bv j hj i hi (by omega) (by omega)).symm
    · exact h.disjoint_vv i hi j hj (by omega)

end IsHandleCurves

/-- Two arcs which meet only in their common ends make a simple closed curve. -/
theorem isSimpleClosedCurve_of_two_arcs [T2Space X] {f g : ℝ → X}
    (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1)) (hfi : InjOn f (Icc 0 1))
    (hgi : InjOn g (Icc 0 1)) (h0 : f 0 = g 0) (h1 : f 1 = g 1)
    (hfg : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, f s = g t → s = t ∧ (s = 0 ∨ s = 1)) :
    IsSimpleClosedCurve (f '' Icc 0 1 ∪ g '' Icc 0 1) := by
  let T : Circle → ℝ := fun z => (1 - (z : ℂ).re) / 2
  have hre : ∀ z : Circle, (z : ℂ).re * (z : ℂ).re + (z : ℂ).im * (z : ℂ).im = 1 := fun z => by
    rw [← Complex.normSq_apply, Circle.normSq_coe]
  have hT : ∀ z, T z ∈ Icc (0 : ℝ) 1 := fun z => by
    have := hre z
    constructor <;> simp only [T] <;> nlinarith
  have hTc : Continuous T := (continuous_const.sub
    (Complex.continuous_re.comp continuous_subtype_val)).div_const 2
  let γ : Circle → X := fun z => if 0 ≤ (z : ℂ).im then f (T z) else g (T z)
  have hend : ∀ z : Circle, (z : ℂ).im = 0 → f (T z) = g (T z) := fun z hz => by
    have := hre z
    rw [hz, mul_zero, add_zero, mul_self_eq_one_iff] at this
    rcases this with h | h <;> norm_num [T, h, h0, h1]
  have hc : Continuous γ := continuous_if_le continuous_const
    (Complex.continuous_im.comp continuous_subtype_val)
    ((hf.comp_continuous hTc hT).continuousOn) ((hg.comp_continuous hTc hT).continuousOn)
    fun z hz => hend z hz.symm
  have hinj : Function.Injective γ := fun z z' h => by
    have key : T z = T z' ∧ ((0 ≤ (z : ℂ).im ↔ 0 ≤ (z' : ℂ).im) ∨ (z : ℂ).im = 0) := by
      simp only [γ] at h
      split_ifs at h with h₁ h₂ h₂
      · exact ⟨hfi (hT z) (hT z') h, Or.inl (iff_of_true h₁ h₂)⟩
      · obtain ⟨e, he⟩ := hfg _ (hT z) _ (hT z') h
        refine ⟨e, Or.inr ?_⟩
        have := hre z
        rcases he with he | he <;> simp only [T] at he <;> nlinarith
      · obtain ⟨e, he⟩ := hfg _ (hT z') _ (hT z) h.symm
        refine ⟨e.symm, Or.inr ?_⟩
        have := hre z
        rw [e] at he
        rcases he with he | he <;> simp only [T] at he <;> nlinarith
      · exact ⟨hgi (hT z) (hT z') h, Or.inl (iff_of_false h₁ h₂)⟩
    obtain ⟨hTe, hs⟩ := key
    have hx : (z : ℂ).re = (z' : ℂ).re := by simp only [T] at hTe; linarith
    have hy : (z : ℂ).im * (z : ℂ).im = (z' : ℂ).im * (z' : ℂ).im := by
      have := hre z
      rw [hx] at this
      linarith [hre z']
    refine Circle.ext (Complex.ext hx ?_)
    rcases mul_self_eq_mul_self_iff.1 hy with e | e
    · exact e
    · rcases hs with hs | hs
      · by_cases hz : 0 ≤ (z : ℂ).im
        · have := hs.1 hz
          linarith
        · have := mt hs.2 hz
          linarith
      · rw [hs] at e ⊢
        linarith
  refine ⟨γ, (hc.isClosedEmbedding hinj).isEmbedding, subset_antisymm ?_ ?_⟩
  · rintro _ ⟨z, rfl⟩
    simp only [γ]
    split_ifs
    exacts [Or.inl ⟨_, hT z, rfl⟩, Or.inr ⟨_, hT z, rfl⟩]
  · have hpt : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s : ℝ, (1 - 2 * t) * (1 - 2 * t) + s * s = 1 →
        ∃ z : Circle, (z : ℂ).im = s ∧ T z = t := fun t _ s h =>
      ⟨⟨⟨1 - 2 * t, s⟩, mem_sphere_zero_iff_norm.2 (by
        rw [Complex.norm_def, Complex.normSq_apply, h, Real.sqrt_one])⟩,
        rfl, by simp only [T]; ring⟩
    rintro x (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) <;>
      have hnn : 0 ≤ 1 - (1 - 2 * t) * (1 - 2 * t) := by nlinarith [ht.1, ht.2]
    · obtain ⟨z, hz, rfl⟩ := hpt t ht √(1 - (1 - 2 * t) * (1 - 2 * t)) (by
        rw [Real.mul_self_sqrt hnn]; ring)
      exact ⟨z, if_pos (hz ▸ Real.sqrt_nonneg _)⟩
    · obtain ⟨z, hz, rfl⟩ := hpt t ht (-√(1 - (1 - 2 * t) * (1 - 2 * t))) (by
        rw [neg_mul_neg, Real.mul_self_sqrt hnn]; ring)
      refine ⟨z, ?_⟩
      simp only [γ]
      split_ifs with hp
      · exact hend z (le_antisymm (hz ▸ neg_nonpos.2 (Real.sqrt_nonneg _)) hp)
      · rfl

end BordismPresentation.Generation
