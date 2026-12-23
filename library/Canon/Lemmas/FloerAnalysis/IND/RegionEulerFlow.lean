/-
Pushing the superlevel sets of a proper function on an open region upwards by flows.
-/
import Canon.Lemmas.Manifold.LevelBicollar.Fields
import Canon.Lemmas.Manifold.SmoothFlow
import Canon.Lemmas.Manifold.InteriorInverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Homotopy.Contractible

/-!
# Superlevel sets between critical values

Let `R` be an open subset of a surface and `f` a smooth function whose bands `a ≤ f ≤ b`, `0 < a`,
in `R` are compact.  Where a band has no critical point, the flow of a cut-off field with `df = 1`
pushes the superlevel set above its lower end into that above its upper end, so the two are
homotopy equivalent.  When no small positive value is critical, infinitely many such pushes,
almost all trivial near every point, carry the whole region, on which `f > 0`, into one
superlevel set.

## Main results

* `FloerAnalysis.MorseCount.exists_push`: one push.
* `FloerAnalysis.MorseCount.nonempty_homotopyEquiv_above`: regular bands do not change the
  superlevel set up to homotopy.
* `FloerAnalysis.MorseCount.nonempty_homotopyEquiv_region`: a low superlevel set is homotopy
  equivalent to the region.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerAnalysis

namespace MorseCount

variable {S : Type} [TopologicalSpace S]

/-- The superlevel set in the region `R`. -/
def above (R : Set S) (f : S → ℝ) (a : ℝ) : Set S := R ∩ {x | a < f x}

theorem isOpen_above {R : Set S} (hR : IsOpen R) {f : S → ℝ} (hf : Continuous f) (a : ℝ) :
    IsOpen (above R f a) :=
  hR.inter (isOpen_lt continuous_const hf)

/-- A closed band inside a compact superlevel set is compact. -/
theorem isCompact_band {R : Set S} {f : S → ℝ} (hf : Continuous f) {a : ℝ}
    (hK : IsCompact {x | x ∈ R ∧ a ≤ f x}) {b : ℝ} :
    IsCompact {x | x ∈ R ∧ f x ∈ Icc a b} := by
  convert! hK.inter_right (isClosed_le hf (continuous_const (y := b))) using 1
  ext x
  exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩

/-- A set that is pushed into a smaller one within itself is homotopy equivalent to it. -/
theorem nonempty_homotopyEquiv_of_push {A B : Set S} (hAB : A ⊆ B) (H : ℝ × S → S)
    (hc : ContinuousOn H (univ ×ˢ B)) (h0 : ∀ x ∈ B, H (0, x) = x)
    (hB : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ B, H (s, x) ∈ B)
    (hA : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ A, H (s, x) ∈ A) (h1 : ∀ x ∈ B, H (1, x) ∈ A) :
    Nonempty (ContinuousMap.HomotopyEquiv A B) := by
  have hcc : Continuous fun p : unitInterval × B => H ((p.1 : ℝ), (p.2 : S)) :=
    hc.comp_continuous (by fun_prop) fun p => ⟨mem_univ _, p.2.2⟩
  refine ⟨{
    toFun := ContinuousMap.inclusion hAB
    invFun := ⟨fun x => ⟨H (1, x), h1 x x.2⟩,
      (hc.comp_continuous (by fun_prop) fun x => ⟨mem_univ _, x.2⟩).subtype_mk _⟩
    left_inv := ContinuousMap.Homotopic.symm ⟨{
      toFun := fun p => ⟨H ((p.1 : ℝ), (p.2 : S)), hA _ p.1.2 _ p.2.2⟩
      continuous_toFun :=
        (hc.comp_continuous (f := fun p : unitInterval × A => ((p.1 : ℝ), (p.2 : S)))
          (by fun_prop) fun p => ⟨mem_univ _, hAB p.2.2⟩).subtype_mk _
      map_zero_left := fun x => Subtype.ext (h0 _ (hAB x.2))
      map_one_left := fun x => rfl }⟩
    right_inv := ContinuousMap.Homotopic.symm ⟨{
      toFun := fun p => ⟨H ((p.1 : ℝ), (p.2 : S)), hB _ p.1.2 _ p.2.2⟩
      continuous_toFun := hcc.subtype_mk _
      map_zero_left := fun x => Subtype.ext (h0 _ x.2)
      map_one_left := fun x => rfl }⟩ }⟩

variable [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] [T2Space S] [SigmaCompactSpace S]

/-- **One push.**  Above a band without critical points, a continuous family of maps starts at
the identity, keeps the region, does not lower the function, fixes what is high enough and ends
by carrying the points above `a` above `b`. -/
theorem exists_push {R : Set S} (hR : IsOpen R) {f : S → ℝ}
    (hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ f) {a' a b b' : ℝ} (h1 : a' < a) (h2 : a ≤ b) (h3 : b < b')
    (hK : IsCompact {x | x ∈ R ∧ f x ∈ Icc a' b'})
    (hreg : ∀ x ∈ R, f x ∈ Icc a' b' → mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) f x ≠ 0) :
    ∃ Φ : ℝ → S → S, Continuous (uncurry Φ) ∧ (∀ x, Φ 0 x = x) ∧
      (∀ s, ∀ x ∈ R, Φ s x ∈ R) ∧ (∀ s, 0 ≤ s → ∀ x ∈ R, f x ≤ f (Φ s x)) ∧
      (∀ s, ∀ x ∈ R, b' < f x → Φ s x = x) ∧ ∀ x ∈ R, a < f x → b < f (Φ 1 x) := by
  set K : Set S := {x | x ∈ R ∧ f x ∈ Icc a' b'}
  obtain ⟨Y, hY, hY1⟩ :=
    Manifold.exists_field_mfderiv_eq_one hf hK.isClosed fun x hx => hreg x hx.1 hx.2
  set χ : ℝ → ℝ := fun u =>
    Real.smoothTransition ((u - a') / (a - a')) * Real.smoothTransition ((b' - u) / (b' - b))
    with hχ
  have hχs : ContDiff ℝ ∞ χ :=
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))
  have hχ0 : ∀ u, 0 ≤ χ u := fun u =>
    mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  have hχ1 : ∀ u ∈ Icc a b, χ u = 1 := fun u hu => by
    rw [hχ]
    simp only
    rw [Real.smoothTransition.one_of_one_le ((one_le_div (sub_pos.2 h1)).2 (by linarith [hu.1])),
      Real.smoothTransition.one_of_one_le ((one_le_div (sub_pos.2 h3)).2 (by linarith [hu.2])),
      one_mul]
  have hχout : ∀ u, u ∉ Icc a' b' → χ u = 0 := fun u hu => by
    rw [mem_Icc, not_and_or, not_le, not_le] at hu
    rw [hχ]
    simp only
    rcases hu with hu | hu
    · rw [Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), zero_mul]
    · rw [Real.smoothTransition.zero_of_nonpos (x := (b' - u) / (b' - b))
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), mul_zero]
  classical
  set w : S → ℝ := fun x => if x ∈ R then χ (f x) else 0 with hw
  have hwK : ∀ x, x ∉ K → w x = 0 := fun x hx => by
    by_cases hxR : x ∈ R
    · rw [hw]
      simp only [if_pos hxR]
      exact hχout _ fun h => hx ⟨hxR, h⟩
    · simp [hw, hxR]
  have hws : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ w := fun x => by
    by_cases hx : x ∈ R
    · refine ((hχs.contMDiff.comp hf) x).congr_of_eventuallyEq ?_
      filter_upwards [hR.mem_nhds hx] with y hy
      simp [hw, hy]
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds fun h => hx h.1] with y hy
      exact hwK y hy
  have hvs : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ).tangent ∞
      (fun x => (⟨x, w x • Y x⟩ : TangentBundle 𝓘(ℝ, ℂ) S)) :=
    ContMDiff.smul_section hws hY
  obtain ⟨Θ, hΘs, hΘ0, hΘc, -, hΘfix, hΘK, -⟩ := Manifold.exists_contMDiff_flow hvs hK
    (fun x _ => BoundarylessManifold.isInteriorPoint)
    fun x hx => by rw [hwK x hx, zero_smul]
  have hΘR : ∀ t, ∀ x ∈ R, Θ t x ∈ R := fun t x hx => by
    by_cases hxK : x ∈ K
    · exact (hΘK t x hxK).1
    · rwa [hΘfix t x hxK]
  have hu : ∀ x ∈ R, ∀ t, HasDerivAt (fun t => f (Θ t x)) (χ (f (Θ t x))) t := fun x hx t => by
    refine (Manifold.hasDerivAt_comp_of_hasMFDerivAt (f := f)
      ((hf _).mdifferentiableAt (by simp)) (hΘc x t)).congr_deriv ?_
    have hwR : w (Θ t x) = χ (f (Θ t x)) := by simp [hw, hΘR t x hx]
    by_cases hm : Θ t x ∈ K
    · rw [map_smul, hY1 _ hm]
      show w (Θ t x) * 1 = _
      rw [mul_one, hwR]
    · rw [← hwR, hwK _ hm]
      show mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) f (Θ t x) (w (Θ t x) • Y (Θ t x)) = _
      rw [hwK _ hm, zero_smul, map_zero]
      rfl
  have hmono : ∀ x ∈ R, Monotone fun t => f (Θ t x) := fun x hx =>
    monotone_of_deriv_nonneg (fun t => (hu x hx t).differentiableAt)
      fun t => by rw [(hu x hx t).deriv]; exact hχ0 _
  set T := b - a + 1
  have hT : 0 < T := by linarith
  refine ⟨fun s x => Θ (T * s) x,
    hΘs.continuous.comp (f := fun p : ℝ × S => (T * p.1, p.2)) (by fun_prop),
    fun x => by simp only [mul_zero, hΘ0], fun s => hΘR _, fun s hs x hx => ?_,
    fun s x hx hb => hΘfix _ x fun h => by linarith [h.2.2], fun x hx hax => ?_⟩
  · simpa only [hΘ0] using hmono x hx (mul_nonneg hT.le hs)
  · simp only [mul_one]
    by_contra hle
    push Not at hle
    have hin : ∀ t ∈ Icc 0 T, f (Θ t x) ∈ Icc a b := fun t ht =>
      ⟨hax.le.trans (by simpa only [hΘ0] using hmono x hx ht.1), (hmono x hx ht.2).trans hle⟩
    obtain ⟨t, ht, hte⟩ := exists_hasDerivAt_eq_slope (fun t => f (Θ t x))
      (fun t => χ (f (Θ t x))) hT
      (fun t _ => (hu x hx t).continuousAt.continuousWithinAt) fun t _ => hu x hx t
    rw [hχ1 _ (hin t (Ioo_subset_Icc_self ht)), hΘ0, sub_zero, eq_div_iff hT.ne'] at hte
    linarith

/-- A band without critical points does not change the superlevel set up to homotopy. -/
theorem nonempty_homotopyEquiv_above {R : Set S} (hR : IsOpen R) {f : S → ℝ}
    (hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ f) {a' a b b' : ℝ} (h1 : a' < a) (h2 : a ≤ b) (h3 : b < b')
    (hK : IsCompact {x | x ∈ R ∧ f x ∈ Icc a' b'})
    (hreg : ∀ x ∈ R, f x ∈ Icc a' b' → mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) f x ≠ 0) :
    Nonempty (ContinuousMap.HomotopyEquiv (above R f b) (above R f a)) := by
  obtain ⟨Φ, hc, h0, hRmem, hle, -, hpush⟩ := exists_push hR hf h1 h2 h3 hK hreg
  exact nonempty_homotopyEquiv_of_push (fun x hx => ⟨hx.1, h2.trans_lt hx.2⟩)
    (uncurry Φ) hc.continuousOn (fun x _ => h0 x)
    (fun s hs x hx => ⟨hRmem s x hx.1, hx.2.trans_le (hle s hs.1 x hx.1)⟩)
    (fun s hs x hx => ⟨hRmem s x hx.1, hx.2.trans_le (hle s hs.1 x hx.1)⟩)
    fun x hx => ⟨hRmem 1 x hx.1, hpush x hx.1 hx.2⟩

omit [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] [T2Space S]
  [SigmaCompactSpace S] in
/-- The first `n` pushes, composed. -/
def pushes (Φ : ℕ → ℝ → S → S) : ℕ → ℝ × S → S
  | 0, p => p.2
  | n + 1, p => pushes Φ n (p.1, Φ n p.1 p.2)

/-- A low superlevel set is homotopy equivalent to the whole region. -/
theorem nonempty_homotopyEquiv_region {R : Set S} (hR : IsOpen R) {f : S → ℝ}
    (hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ f) (hpos : ∀ x ∈ R, 0 < f x)
    (hK : ∀ a, 0 < a → IsCompact {x | x ∈ R ∧ a ≤ f x}) {e : ℝ} (he : 0 < e)
    (hreg : ∀ x ∈ R, f x ≤ 2 * e → mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) f x ≠ 0) :
    Nonempty (ContinuousMap.HomotopyEquiv (above R f e) R) := by
  have hlev : ∀ j : ℕ, 0 < e / 2 ^ j := fun j => by positivity
  have hhalf : ∀ j : ℕ, e / 2 ^ (j + 1) < e / 2 ^ j := fun j => by
    rw [pow_succ, div_mul_eq_div_div]
    linarith [hlev j]
  have hle1 : ∀ j : ℕ, e / 2 ^ j ≤ e := fun j => div_le_self he.le (one_le_pow₀ one_le_two)
  choose Φ hc h0 hRmem hle hfix hpush using fun j : ℕ =>
    exists_push hR hf (hhalf (j + 1)) (hhalf j).le
      (show e / 2 ^ j < 2 * (e / 2 ^ j) by linarith [hlev j])
      (isCompact_band hf.continuous (hK _ (hlev (j + 2))))
      fun x hx hfx => hreg x hx (by linarith [hfx.2, hle1 j])
  set P := pushes Φ
  have hPc : ∀ n, Continuous (P n) := fun n => by
    induction n with
    | zero => exact continuous_snd
    | succ n ih => exact ih.comp (continuous_fst.prodMk (hc n))
  have hP0 : ∀ n x, P n (0, x) = x := fun n x => by
    induction n with
    | zero => rfl
    | succ n ih =>
      show P n (0, Φ n 0 x) = x
      rw [h0, ih]
  have hPle : ∀ n s, 0 ≤ s → ∀ x ∈ R, P n (s, x) ∈ R ∧ f x ≤ f (P n (s, x)) := fun n s hs => by
    induction n with
    | zero => exact fun x hx => ⟨hx, le_rfl⟩
    | succ n ih => exact fun x hx => ⟨(ih _ (hRmem n s x hx)).1,
        (hle n s hs x hx).trans (ih _ (hRmem n s x hx)).2⟩
  have hPpush : ∀ n, ∀ x ∈ R, e / 2 ^ n < f x → e < f (P n (1, x)) := fun n => by
    induction n with
    | zero => exact fun x _ h => by simpa [P, pushes] using h
    | succ n ih => exact fun x hx h => ih _ (hRmem n 1 x hx) (hpush n x hx h)
  have hstat : ∀ n m s x, x ∈ R → e / 2 ^ n < f x → n + 1 ≤ m →
      P m (s, x) = P (n + 1) (s, x) := fun n m s x hx h hm => by
    induction m, hm using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      show P m (s, Φ m s x) = _
      rw [hfix m s x hx (lt_of_le_of_lt ?_ h), ih]
      have h2 : (2 : ℝ) ^ (n + 1) ≤ 2 ^ m := pow_le_pow_right₀ one_le_two hm
      calc 2 * (e / 2 ^ m) ≤ 2 * (e / 2 ^ (n + 1)) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left he.le (by positivity) h2)
              zero_le_two
        _ = e / 2 ^ n := by rw [pow_succ]; field_simp
  have hex : ∀ x ∈ R, ∃ n : ℕ, e / 2 ^ n < f x := fun x hx => by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (e / f x) (one_lt_two (α := ℝ))
    exact ⟨n, by rwa [div_lt_comm₀ (by positivity) (hpos x hx)]⟩
  classical
  set H : ℝ × S → S := fun p => if h : p.2 ∈ R then P (Nat.find (hex p.2 h) + 1) p else p.2
  have hH : ∀ n s x, x ∈ R → e / 2 ^ n < f x → H (s, x) = P (n + 1) (s, x) := fun n s x hx h => by
    simp only [H, dif_pos hx]
    exact (hstat _ (n + 1) s x hx (Nat.find_spec (hex x hx))
      (Nat.succ_le_succ (Nat.find_min' _ h))).symm
  refine nonempty_homotopyEquiv_of_push (A := above R f e) (fun x hx => hx.1) H ?_ ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨n, hn⟩ := hex p.2 hp.2
    refine ((hPc (n + 1)).continuousAt.congr ?_).continuousWithinAt
    have hU : univ ×ˢ above R f (e / 2 ^ n) ∈ 𝓝 p :=
      (isOpen_univ.prod (isOpen_above hR hf.continuous _)).mem_nhds ⟨mem_univ _, hp.2, hn⟩
    filter_upwards [hU] with q hq
    exact (hH n q.1 q.2 hq.2.1 hq.2.2).symm
  · intro x hx
    obtain ⟨n, hn⟩ := hex x hx
    rw [hH n 0 x hx hn, hP0]
  · intro s hs x hx
    obtain ⟨n, hn⟩ := hex x hx
    rw [hH n s x hx hn]
    exact (hPle _ s hs.1 x hx).1
  · intro s hs x hx
    rw [hH 0 s x hx.1 (by simpa using hx.2)]
    exact ⟨(hPle _ s hs.1 x hx.1).1, hx.2.trans_le (hPle _ s hs.1 x hx.1).2⟩
  · intro x hx
    obtain ⟨n, hn⟩ := hex x hx
    rw [hH n 1 x hx hn]
    exact ⟨(hPle _ 1 zero_le_one x hx).1, hPpush _ x hx ((hhalf n).trans hn)⟩

end MorseCount

end FloerAnalysis
