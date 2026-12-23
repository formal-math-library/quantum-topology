/-
A radial push of a circle, and maps on quotients times a plane.
-/
import Canon.Lemmas.DiscEmbedding.Good.CopySets
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Radial pushes, and thickenings of compact quotients

`radialPush r₀ τ s` moves the points at distance `r₀` from the origin by `s` outwards, those at
distance at least `τ` not at all, and those between linearly.  It is the shift by which parallels
of a stage go round the corners at the ends of its tubes.

A family of maps of a compact parameter space which respects a quotient descends to the quotient,
also times any space; a property holding near all pairs of points of two compact cores holds on
thin thickenings of them.

## Main results

* `DiscEmbedding.injOn_radialPush`, `DiscEmbedding.norm_radialPush`.
* `DiscEmbedding.continuous_descend`, `DiscEmbedding.exists_forall_squareNorm_lt`.
-/

open Set Filter Complex Topology Function

namespace DiscEmbedding

/-- The proportion by which a point at distance `r` moves: `1` at `r₀`, `0` from `τ` on. -/
noncomputable def radialCut (r₀ τ r : ℝ) : ℝ := max 0 (min 1 ((τ - r) / (τ - r₀)))

/-- The radial push by `s`. -/
noncomputable def radialPush (r₀ τ s : ℝ) (a : ℂ) : ℂ := a + (s * radialCut r₀ τ ‖a‖ / ‖a‖ : ℝ) • a

variable {r₀ τ s : ℝ} {a b : ℂ}

theorem radialCut_mem (r : ℝ) : radialCut r₀ τ r ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem radialCut_of_ge (h : r₀ < τ) {r : ℝ} (hr : τ ≤ r) : radialCut r₀ τ r = 0 :=
  max_eq_left ((min_le_right _ _).trans
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)))

theorem radialCut_self (h : r₀ < τ) : radialCut r₀ τ r₀ = 1 := by
  rw [radialCut, div_self (by linarith), min_self, max_eq_right zero_le_one]

theorem radialPush_of_ge (h : r₀ < τ) (ha : τ ≤ ‖a‖) : radialPush r₀ τ s a = a := by
  simp [radialPush, radialCut_of_ge h ha]

theorem radialPush_zero (a : ℂ) : radialPush r₀ τ 0 a = a := by simp [radialPush]

theorem radialPush_eq_smul (a : ℂ) :
    radialPush r₀ τ s a = (1 + s * radialCut r₀ τ ‖a‖ / ‖a‖ : ℝ) • a := by
  rw [radialPush, add_smul, one_smul]

/-- The distance of a pushed point. -/
theorem norm_radialPush (ha : a ≠ 0) (hs : |s| ≤ ‖a‖) :
    ‖radialPush r₀ τ s a‖ = ‖a‖ + s * radialCut r₀ τ ‖a‖ := by
  have hn : 0 < ‖a‖ := norm_pos_iff.2 ha
  obtain ⟨hc0, hc1⟩ := radialCut_mem (r₀ := r₀) (τ := τ) ‖a‖
  have h1 : |s * radialCut r₀ τ ‖a‖| ≤ ‖a‖ := by
    rw [abs_mul, abs_of_nonneg hc0]
    exact (mul_le_of_le_one_right (abs_nonneg s) hc1).trans hs
  have h2 : 0 ≤ 1 + s * radialCut r₀ τ ‖a‖ / ‖a‖ := by
    rw [one_add_div hn.ne']
    exact div_nonneg (by linarith [(abs_le.1 h1).1]) hn.le
  rw [radialPush_eq_smul, norm_smul, Real.norm_of_nonneg h2, add_mul, one_mul,
    div_mul_cancel₀ _ hn.ne']

/-- The cut changes at most as fast as the distance, up to the width of the ring. -/
theorem abs_radialCut_sub_le (h : r₀ < τ) (r r' : ℝ) :
    |radialCut r₀ τ r - radialCut r₀ τ r'| ≤ |r - r'| / (τ - r₀) := by
  rw [radialCut, radialCut, max_comm 0, max_comm 0, min_comm 1, min_comm 1]
  refine (abs_max_sub_max_le_abs _ _ 0).trans ?_
  refine (abs_min_sub_min_le_max _ 1 _ 1).trans ?_
  rw [sub_self, abs_zero, max_eq_left (abs_nonneg _), ← sub_div, abs_div,
    abs_of_pos (show 0 < τ - r₀ by linarith), show τ - r - (τ - r') = r' - r by ring, abs_sub_comm]

/-- **Pushes are injective.** -/
theorem injOn_radialPush (h₀ : 0 < r₀) (h : r₀ < τ) (hs : |s| < τ - r₀) (hs' : |s| < r₀) :
    InjOn (radialPush r₀ τ s) {a | r₀ ≤ ‖a‖} := by
  intro a (ha : r₀ ≤ ‖a‖) b (hb : r₀ ≤ ‖b‖) he
  have ha0 : a ≠ 0 := norm_pos_iff.1 (h₀.trans_le ha)
  have hb0 : b ≠ 0 := norm_pos_iff.1 (h₀.trans_le hb)
  have hn := congrArg norm he
  rw [norm_radialPush ha0 (by linarith), norm_radialPush hb0 (by linarith)] at hn
  have hr : ‖a‖ = ‖b‖ := by
    by_contra hne
    have h1 : |‖a‖ - ‖b‖| ≤ |s| * (|‖a‖ - ‖b‖| / (τ - r₀)) := by
      calc |‖a‖ - ‖b‖| = |s * (radialCut r₀ τ ‖b‖ - radialCut r₀ τ ‖a‖)| := by
              congr 1; linarith
        _ ≤ |s| * (|‖a‖ - ‖b‖| / (τ - r₀)) := by
              rw [abs_mul, abs_sub_comm ‖a‖]
              exact mul_le_mul_of_nonneg_left (abs_radialCut_sub_le h _ _) (abs_nonneg s)
    have h2 : 0 < |‖a‖ - ‖b‖| := abs_pos.2 (sub_ne_zero.2 hne)
    rw [mul_div_assoc', le_div_iff₀ (by linarith)] at h1
    nlinarith
  rw [radialPush_eq_smul, radialPush_eq_smul, hr] at he
  refine smul_right_injective ℂ (R := ℝ) ?_ he
  obtain ⟨hc0, hc1⟩ := radialCut_mem (r₀ := r₀) (τ := τ) ‖b‖
  have h1 : |s * radialCut r₀ τ ‖b‖| < ‖b‖ := by
    rw [abs_mul, abs_of_nonneg hc0]
    exact (mul_le_of_le_one_right (abs_nonneg s) hc1).trans_lt (hs'.trans_le hb)
  rw [one_add_div (norm_pos_iff.2 hb0).ne']
  exact (div_pos (by linarith [(abs_lt.1 h1).1]) (norm_pos_iff.2 hb0)).ne'

/-- The push is continuous off the origin. -/
theorem continuousOn_radialPush :
    ContinuousOn (fun u : ℝ × ℂ => radialPush r₀ τ u.1 u.2) {u | u.2 ≠ 0} := by
  have hc : Continuous fun u : ℝ × ℂ => radialCut r₀ τ ‖u.2‖ := by
    unfold radialCut
    fun_prop
  unfold radialPush
  exact continuous_snd.continuousOn.add
    (((continuous_fst.mul hc).continuousOn.div (continuous_norm.comp continuous_snd).continuousOn
      fun u hu => norm_ne_zero_iff.2 hu).smul continuous_snd.continuousOn)

/-- A map on a compact parameter space times any space which respects a quotient of the parameters
is continuous on the quotient. -/
theorem continuous_descend {P Ω Y Z : Type*} [TopologicalSpace P] [CompactSpace P]
    [TopologicalSpace Ω] [T2Space Ω] [TopologicalSpace Y] [TopologicalSpace Z] {g : P → Ω}
    (hg : Continuous g) (hs : Surjective g) {F : P × Y → Z} (hF : Continuous F) {Φ : Ω × Y → Z}
    (hΦ : ∀ p y, Φ (g p, y) = F (p, y)) : Continuous Φ := by
  have hq : IsQuotientMap (Prod.map g (id : Y → Y)) :=
    (hg.isProperMap.prodMap isProperMap_id).isClosedMap.isQuotientMap
      (hg.prodMap continuous_id) (hs.prodMap surjective_id)
  exact hq.continuous_iff.2 (hF.congr fun u => (hΦ u.1 u.2).symm)

/-- A property which holds near all pairs of points of two compact cores holds on thin
thickenings of them. -/
theorem exists_forall_squareNorm_lt {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [CompactSpace Y] {P : (X × ℂ) → (Y × ℂ) → Prop}
    (h : ∀ x y, ∀ᶠ q : (X × Y) × ℂ × ℂ in 𝓝 ((x, y), 0, 0),
      P (q.1.1, q.2.1) (q.1.2, q.2.2)) :
    ∃ δ > 0, ∀ u v, squareNorm u.2 < δ → squareNorm v.2 < δ → P u v := by
  set O := interior {q : (X × Y) × ℂ × ℂ | P (q.1.1, q.2.1) (q.1.2, q.2.2)}
  obtain ⟨U, V, -, hV, hU, h0, hUV⟩ := generalized_tube_lemma (isCompact_univ (X := X × Y))
    (isCompact_singleton (x := ((0 : ℂ), (0 : ℂ)))) isOpen_interior
    (show univ ×ˢ {((0 : ℂ), (0 : ℂ))} ⊆ O by
      rintro ⟨⟨x, y⟩, w⟩ ⟨-, rfl : w = _⟩
      exact mem_interior_iff_mem_nhds.2 (h x y))
  obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.1 hV _ (h0 rfl)
  refine ⟨ε / 2, half_pos hε, fun u v hu hv => interior_subset (s := {q : (X × Y) × ℂ × ℂ |
    P (q.1.1, q.2.1) (q.1.2, q.2.2)}) (hUV (a := ((u.1, v.1), u.2, v.2))
      ⟨hU (mem_univ _), hεV ?_⟩)⟩
  have key : ∀ w : ℂ, squareNorm w < ε / 2 → ‖w‖ < ε := fun w hw =>
    (Complex.norm_le_abs_re_add_abs_im w).trans_lt
      (by linarith [(le_max_left |w.re| |w.im|).trans_lt hw,
        (le_max_right |w.re| |w.im|).trans_lt hw])
  simp [Prod.dist_eq, key _ hu, key _ hv]

end DiscEmbedding
