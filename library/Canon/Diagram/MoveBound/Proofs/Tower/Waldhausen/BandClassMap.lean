/-
The lift of a class off the band of a surface with its signed numbers.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.FlatBase
import Canon.Lemmas.NormalSurfaces.Haken.Hierarchy.FoldedNumbers
import Canon.Lemmas.NormalSurfaces.Haken.Hierarchy.MemberLabels
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The class of a band

In every tetrahedron the signed flat discs of numbers add up to a ramp that steps by one across
each band. If the steps between the corners are the values of a cocycle on the labels, then off
the bands the class of the cocycle has a lift, and in a band this lift is less by the height.
Two tetrahedra with a common point agree there, as their ramps differ by an integer along the
segment to a common corner.

## Main results

* `LowDimensionalTopology.Tower.exists_bandClassMap`: the lift.
-/

open Set Function Topology Real NormalSurface NormalSurfaces NormalSurfaces.Retriangulate
  NormalSurfaces.Haken NormalSurfaces.Haken.Hierarchy Manifold3

noncomputable section

namespace LowDimensionalTopology.Tower

variable {τ : Type} {d : ℕ × List (List ℕ)} {V : τ → Fin 4 → Fin (d.1 + 1)}
  {x : τ × Fin 10 → ℕ}

/-- The step from the lower to the upper end of a band of half width one quarter. -/
def bandRamp (r : ℝ) : ℝ :=
  max 0 (min 1 (2 * r + 1 / 2))

/-- The sum of the ramps of the signed discs of one tetrahedron. -/
def signedRamp (x : τ × Fin 10 → ℕ) (s : τ → Fin 7 → ℕ → ℝ) (t : τ) (v : Fin 4 → ℝ) : ℝ :=
  ∑ k : Fin 7, ∑ j ∈ Finset.range (x (t, k.castLE (by norm_num))),
    bandRamp (s t k j * (discLevel x t k v - (j + 1)))

/-- The signed number of discs from one corner to another. -/
def signedDiscs (x : τ × Fin 10 → ℕ) (s : τ → Fin 7 → ℕ → ℝ) (t : τ) (a b : Fin 4) : ℝ :=
  ∑ k : Fin 7, ∑ j ∈ Finset.range (x (t, k.castLE (by norm_num))),
    s t k j * ((if b ∈ separatedCorners k then 0 else 1) -
      if a ∈ separatedCorners k then 0 else 1)

/-- The sum of the ramps is continuous. -/
theorem continuous_signedRamp (s : τ → Fin 7 → ℕ → ℝ) (t : τ) :
    Continuous (signedRamp x s t) := by
  unfold signedRamp bandRamp
  simp only [discLevel_eq_sum]
  fun_prop

variable {s : τ → Fin 7 → ℕ → ℝ} (hx : IsDiscNumbers x) (hs : ∀ t k j, s t k j = 1 ∨ s t k j = -1)
include hx hs

/-- At a corner every ramp is at an end, the upper one on one side of the disc. -/
theorem bandRamp_corner {t : τ} {k : Fin 7} {j : ℕ}
    (hj : j < x (t, k.castLE (by norm_num))) (b : Fin 4) :
    bandRamp (s t k j * (discLevel x t k (Pi.single b 1) - (j + 1))) =
      s t k j * (if b ∈ separatedCorners k then 0 else 1) + (if s t k j = 1 then 0 else 1) := by
  have hlev : discLevel x t k (Pi.single b 1) = discWeight x t k b := by
    simp [discLevel_eq_sum, Pi.single_apply]
  have hsplit := isLevelSplit_discWeight hx t k
  have hj' : (j : ℝ) + 1 ≤ x (t, k.castLE (by norm_num)) := by exact_mod_cast hj
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  rw [hlev, bandRamp]
  by_cases hb : b ∈ separatedCorners k
  · have := hsplit.nonpos b hb
    rcases hs t k j with e | e <;> rw [e, if_pos hb]
    · rw [if_pos rfl, min_eq_right (by linarith), max_eq_left (by linarith)]
      norm_num
    · rw [if_neg (by norm_num), min_eq_left (by linarith), max_eq_right zero_le_one]
      norm_num
  · have := hsplit.le b hb
    rcases hs t k j with e | e <;> rw [e, if_neg hb]
    · rw [if_pos rfl, min_eq_left (by linarith), max_eq_right zero_le_one]
      norm_num
    · rw [if_neg (by norm_num), min_eq_right (by linarith), max_eq_left (by linarith)]
      norm_num

/-- The steps between corners are the signed numbers of discs. -/
theorem signedRamp_single_sub (t : τ) (a b : Fin 4) :
    signedRamp x s t (Pi.single b 1) - signedRamp x s t (Pi.single a 1) =
      signedDiscs x s t a b := by
  simp only [signedRamp, signedDiscs, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j hj => ?_
  rw [bandRamp_corner hx hs (Finset.mem_range.1 hj), bandRamp_corner hx hs (Finset.mem_range.1 hj)]
  ring

/-- The sum of the ramps at a corner is an integer. -/
theorem exists_signedRamp_single_eq (t : τ) (b : Fin 4) :
    ∃ m : ℤ, signedRamp x s t (Pi.single b 1) = m := by
  refine ⟨∑ k : Fin 7, ∑ j ∈ Finset.range (x (t, k.castLE (by norm_num))),
    if s t k j = 1 then (if b ∈ separatedCorners k then 0 else 1)
    else (if b ∈ separatedCorners k then 1 else 0), ?_⟩
  simp only [signedRamp, Int.cast_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j hj => ?_
  rw [bandRamp_corner hx hs (Finset.mem_range.1 hj)]
  rcases hs t k j with e | e <;> rw [e] <;> split_ifs <;> norm_num at *

/-- **The lift of a class off the band of a surface with its signed numbers.** -/
theorem exists_bandClassMap [Finite τ] (hV : ∀ t, Injective (V t))
    (hspace : ∀ p : tetrahedraSpace d, ∃ t, ∃ v : stdSimplex ℝ (Fin 4),
      placeMap V t v = (p : Fin (d.1 + 1) → ℝ))
    (hmem : ∀ t, ∃ l ∈ d.2, ∀ a, (V t a : ℕ) ∈ l)
    {S : Set (tetrahedraSpace d)} {c : S × ℝ → tetrahedraSpace d}
    (hlevel : ∀ R ⊆ Icc (-(1 / 4) : ℝ) (1 / 4), ∀ t (v : stdSimplex ℝ (Fin 4))
      (p : tetrahedraSpace d), placeMap V t v = (p : Fin (d.1 + 1) → ℝ) →
      (p ∈ c '' {q | q.2 / 4 ∈ R} ↔ ∃ k j, j < x (t, k.castLE (by norm_num)) ∧
        s t k j * (discLevel x t k v - (j + 1)) ∈ R))
    {z : Fin (d.1 + 1) → Fin (d.1 + 1) → ℤ}
    (hz : ∀ t a b, (z (V t a) (V t b) : ℝ) = signedDiscs x s t a b)
    {G : tetrahedraSpace d → Circle}
    (hGz : ∀ l ∈ d.2, ∀ o : Fin (d.1 + 1), (o : ℕ) ∈ l → ∀ p : tetrahedraSpace d,
      (∀ i : Fin (d.1 + 1), (i : ℕ) ∉ l → p.1 i = 0) →
        G p = Circle.exp (2 * π * ∑ v, p.1 v * z o v)) :
    ∃ θ : C(tetrahedraSpace d, ℝ),
      (∀ p ∈ (c '' {q | |q.2| < 1})ᶜ, G p = Circle.exp (θ p)) ∧
      ∀ q : S × ℝ, |q.2| ≤ 1 → G (c q) = Circle.exp (θ (c q) + π * (q.2 + 1)) := by
  classical
  let M := signedRamp x s
  have hint : ∀ {r : ℝ}, 1 / 4 ≤ |r| → ∃ m : ℤ, bandRamp r = m := fun {r} hr => by
    rcases le_abs.1 hr with h | h
    · exact ⟨1, by rw [bandRamp, min_eq_left (by linarith), max_eq_right zero_le_one]; norm_num⟩
    · exact ⟨0, by rw [bandRamp, min_eq_right (by linarith), max_eq_left (by linarith)]; norm_num⟩
  have habs : ∀ t k j (r : ℝ), |s t k j * r| = |r| := fun t k j r => by
    rcases hs t k j with e | e <;> simp [e]
  have hoff : ∀ t (v : stdSimplex ℝ (Fin 4)) (p : tetrahedraSpace d), placeMap V t v = p.1 →
      p ∈ (c '' {q | |q.2| < 1})ᶜ → Circle.exp (2 * π * M t v) = 1 := by
    intro t v p hp hout
    have : ∀ k : Fin 7, ∀ j ∈ Finset.range (x (t, k.castLE (by norm_num))),
        ∃ m : ℤ, bandRamp (s t k j * (discLevel x t k v - (j + 1))) = m := fun k j hj => by
      refine hint (not_lt.1 fun hlt => hout ?_)
      have hsub : ({s t k j * (discLevel x t k v - (j + 1))} : Set ℝ) ⊆ Icc (-(1 / 4)) (1 / 4) :=
        singleton_subset_iff.2 ⟨(abs_lt.1 hlt).1.le, (abs_lt.1 hlt).2.le⟩
      obtain ⟨q, hq, e⟩ := (hlevel _ hsub t v p hp).2 ⟨k, j, Finset.mem_range.1 hj, rfl⟩
      refine ⟨q, ?_, e⟩
      have hq' : q.2 / 4 = s t k j * (discLevel x t k v - (j + 1)) := hq
      rw [← hq', abs_div, abs_of_pos (four_pos : (0 : ℝ) < 4)] at hlt
      show |q.2| < 1
      linarith
    choose! m hm using this
    refine Circle.exp_eq_one.2 ⟨∑ k : Fin 7, ∑ j ∈ Finset.range (x (t, k.castLE (by norm_num))),
      m k j, ?_⟩
    rw [show M t v = _ from Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl (hm k)]
    push_cast
    ring
  have hband : ∀ t (v : stdSimplex ℝ (Fin 4)) (q : S × ℝ), placeMap V t v = (c q).1 →
      |q.2| ≤ 1 → Circle.exp (2 * π * M t v) = Circle.exp (π * (q.2 + 1)) := by
    intro t v q hp hq
    have hq4 : |q.2 / 4| ≤ 1 / 4 := by
      rw [abs_div, abs_of_pos (four_pos : (0 : ℝ) < 4)]
      linarith
    have hsub : ({q.2 / 4} : Set ℝ) ⊆ Icc (-(1 / 4)) (1 / 4) :=
      singleton_subset_iff.2 (abs_le.1 hq4)
    obtain ⟨k₀, j₀, hj₀, e₀⟩ := (hlevel _ hsub t v (c q) hp).1 ⟨q, rfl, rfl⟩
    rw [mem_singleton_iff] at e₀
    have hnear : |discLevel x t k₀ v - (j₀ + 1)| < 1 / 2 := by
      rw [← habs t k₀ j₀, e₀]
      linarith
    let T := Finset.univ.sigma fun k : Fin 7 => Finset.range (x (t, k.castLE (by norm_num)))
    have hi : (⟨k₀, j₀⟩ : Σ _ : Fin 7, ℕ) ∈ T := by simp [T, hj₀]
    have : ∀ u ∈ T.erase ⟨k₀, j₀⟩,
        ∃ m : ℤ, bandRamp (s t u.1 u.2 * (discLevel x t u.1 v - (u.2 + 1))) = m := fun u hu => by
      obtain ⟨hne, hu⟩ := Finset.mem_erase.1 hu
      refine hint (not_lt.1 fun hlt => hne ?_)
      rw [habs] at hlt
      obtain ⟨e₁, e₂⟩ := hx.eq_of_near (Finset.mem_range.1 (Finset.mem_sigma.1 hu).2) hj₀
        (hlt.trans (by norm_num)) hnear
      exact Sigma.ext e₁ (heq_of_eq e₂)
    choose! m hm using this
    refine Circle.exp_eq_exp.2 ⟨∑ u ∈ T.erase ⟨k₀, j₀⟩, m u, ?_⟩
    have hM : M t v = bandRamp (q.2 / 4) + ∑ u ∈ T.erase ⟨k₀, j₀⟩, (m u : ℝ) := by
      rw [← e₀, ← Finset.sum_congr rfl hm, Finset.add_sum_erase T
        (fun u => bandRamp (s t u.1 u.2 * (discLevel x t u.1 v - (u.2 + 1)))) hi, Finset.sum_sigma]
      rfl
    have hval : bandRamp (q.2 / 4) = (q.2 + 1) / 2 := by
      rw [bandRamp, min_eq_right (by linarith [(abs_le.1 hq).2]),
        max_eq_right (by linarith [(abs_le.1 hq).1])]
      ring
    rw [hM, hval]
    push_cast
    ring
  let F : τ → (Fin 4 → ℝ) → ℝ := fun t v =>
    ∑ b, v b * signedRamp x s t (Pi.single b 1) - M t v
  have hF : ∀ t, Continuous (F t) := fun t => by
    have := continuous_signedRamp (x := x) s t
    fun_prop
  have hG : ∀ t (v : stdSimplex ℝ (Fin 4)) (p : tetrahedraSpace d), placeMap V t v = p.1 →
      G p = Circle.exp (2 * π * F t v + 2 * π * M t v) := by
    intro t v p hp
    obtain ⟨l, hl, hla⟩ := hmem t
    rw [hGz l hl (V t 0) (hla 0) p fun i hi => by
      rw [← hp]; exact placeMap_apply_of_notMem t v fun b e => hi (e ▸ hla b)]
    obtain ⟨m, hm⟩ := exists_signedRamp_single_eq hx hs t 0
    refine Circle.exp_eq_exp.2 ⟨-m, ?_⟩
    have hsum : ∑ i, p.1 i * (z (V t 0) i : ℝ) = ∑ b, (v : Fin 4 → ℝ) b *
        (signedRamp x s t (Pi.single b 1) - signedRamp x s t (Pi.single 0 1)) := by
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (V t))) fun i _ hi => by
        rw [← hp, placeMap_apply_of_notMem t v fun b e => hi (Finset.mem_image.2
          ⟨b, Finset.mem_univ b, e⟩), zero_mul],
        Finset.sum_image fun a _ b _ e => hV t e]
      exact Finset.sum_congr rfl fun b _ => by
        rw [← hp, placeMap_apply_label hV, hz, signedRamp_single_sub hx hs]
    have hone : ∑ b, (v : Fin 4 → ℝ) b = 1 := v.2.2
    simp only [hsum, F, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hone, hm]
    push_cast
    ring
  have hFM : ∀ t u (v w : stdSimplex ℝ (Fin 4)) (p : tetrahedraSpace d),
      placeMap V t v = p.1 → placeMap V u w = p.1 → ∃ m : ℤ, F t v = F u w + m := by
    intro t u v w p hv hw
    have hMM : Circle.exp (2 * π * M t v) = Circle.exp (2 * π * M u w) := by
      by_cases hp : p ∈ c '' {q | |q.2| < 1}
      · obtain ⟨q, hq, rfl⟩ := hp
        rw [hband t v q hv (le_of_lt hq), hband u w q hw (le_of_lt hq)]
      · rw [hoff t v p hv hp, hoff u w p hw hp]
    have h := (hG t v p hv).symm.trans (hG u w p hw)
    rw [Circle.exp_add, Circle.exp_add, hMM, mul_right_cancel_iff, Circle.exp_eq_exp] at h
    obtain ⟨m, hm⟩ := h
    exact ⟨m, mul_left_cancel₀ two_pi_pos.ne' (hm.trans (by ring))⟩
  have hplace : ∀ t (v : stdSimplex ℝ (Fin 4)),
      placeMap V t v ∈ tetrahedraSpace d := fun t v => by
    obtain ⟨l, hl, hla⟩ := hmem t
    exact mem_space_iff_support.2 ⟨placeMap_mem_stdSimplex t hV v, l, hl, fun i hi =>
      not_not.1 fun hn => hi (placeMap_apply_of_notMem t v fun b e => hn (e ▸ hla b))⟩
  have hwell : ∀ t u (v w : stdSimplex ℝ (Fin 4)) (p : tetrahedraSpace d),
      placeMap V t v = p.1 → placeMap V u w = p.1 → F t v = F u w := by
    intro t u v w p hv hw
    obtain ⟨a, ha⟩ : ∃ a, (v : Fin 4 → ℝ) a ≠ 0 := by
      by_contra! h
      exact one_ne_zero (α := ℝ) (by rw [← v.2.2]; exact Finset.sum_eq_zero fun a _ => h a)
    obtain ⟨b, hb⟩ : ∃ b, V u b = V t a := by
      by_contra! h
      exact ha (by rw [← placeMap_apply_label hV t v a, hv, ← hw,
        placeMap_apply_of_notMem u w h])
    let α : ℝ → Fin 4 → ℝ := fun r => (1 - r) • (v : Fin 4 → ℝ) + r • Pi.single a 1
    let β : ℝ → Fin 4 → ℝ := fun r => (1 - r) • (w : Fin 4 → ℝ) + r • Pi.single b 1
    have hαs : ∀ r ∈ Icc (0 : ℝ) 1, α r ∈ stdSimplex ℝ (Fin 4) ∧ β r ∈ stdSimplex ℝ (Fin 4) :=
      fun r hr => ⟨(convex_stdSimplex ℝ _) v.2 (single_mem_stdSimplex ℝ a) (sub_nonneg.2 hr.2)
        hr.1 (sub_add_cancel _ _), (convex_stdSimplex ℝ _) w.2 (single_mem_stdSimplex ℝ b)
        (sub_nonneg.2 hr.2) hr.1 (sub_add_cancel _ _)⟩
    have hαβ : ∀ r, placeMap V t (α r) = placeMap V u (β r) := fun r => by
      have hab : placeMap V t (Pi.single a 1) = placeMap V u (Pi.single b 1) := by
        simp [placeMap, Pi.single_apply, hb]
      simp only [α, β, map_add, map_smul, hv, hw, hab]
    have hvert : ∀ t a, F t (Pi.single a 1) = 0 := fun t a => by simp [F, M, Pi.single_apply]
    have hcont : ContinuousOn (fun r => F t (α r) - F u (β r)) (Icc (0 : ℝ) 1) := by
      refine Continuous.continuousOn ?_
      have := hF t
      have := hF u
      fun_prop
    have hintdiff : ∀ r ∈ Icc (0 : ℝ) 1, ∃ m : ℤ, F t (α r) - F u (β r) = m := fun r hr => by
      have hmem' : placeMap V t (α r) ∈ tetrahedraSpace d :=
        hplace t ⟨α r, (hαs r hr).1⟩
      obtain ⟨m, hm⟩ :=
        hFM t u ⟨α r, (hαs r hr).1⟩ ⟨β r, (hαs r hr).2⟩ ⟨_, hmem'⟩ rfl (hαβ r).symm
      exact ⟨m, sub_eq_iff_eq_add'.2 hm⟩
    have h1 : F t (α 1) - F u (β 1) = 0 := by simp [α, β, hvert]
    obtain ⟨n, hn⟩ := hintdiff 0 ⟨le_rfl, zero_le_one⟩
    suffices hn0 : n = 0 by
      simpa [α, β, hn0, sub_eq_zero] using hn
    by_contra hn0
    obtain ⟨r, hr, e⟩ := intermediate_value_uIcc (hcont.mono (uIcc_of_le (zero_le_one' ℝ)).subset)
      (show (if 0 < n then (1 / 2 : ℝ) else -(1 / 2)) ∈ uIcc _ _ by
        rw [h1, hn, mem_uIcc]
        rcases lt_or_gt_of_ne hn0 with h | h
        · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
          rw [if_neg h.not_gt]
          exact .inl ⟨by linarith, by norm_num⟩
        · have : (1 : ℝ) ≤ n := by exact_mod_cast h
          rw [if_pos h]
          exact .inr ⟨by norm_num, by linarith⟩)
    rw [uIcc_of_le (zero_le_one' ℝ)] at hr
    obtain ⟨m, hm⟩ := hintdiff r hr
    rw [show F t (α r) - F u (β r) = _ from e] at hm
    have : ∃ k : ℤ, (2 * m : ℤ) = k ∧ (k = 1 ∨ k = -1) := by
      refine ⟨_, rfl, ?_⟩
      split_ifs at hm
      · exact .inl (by exact_mod_cast (show ((2 * m : ℤ) : ℝ) = 1 by push_cast; linarith))
      · exact .inr (by exact_mod_cast (show ((2 * m : ℤ) : ℝ) = -1 by push_cast; linarith))
    omega
  choose τ₀ v₀ hv₀ using hspace
  let θ : tetrahedraSpace d → ℝ := fun p => 2 * π * F (τ₀ p) (v₀ p)
  have hθ : ∀ t (v : stdSimplex ℝ (Fin 4)) (p : tetrahedraSpace d), placeMap V t v = p.1 →
      θ p = 2 * π * F t v := fun t v p h =>
    congrArg _ (hwell _ _ _ _ p (hv₀ p) h)
  have hθc : Continuous θ := by
    let π₀ : (Σ _ : τ, stdSimplex ℝ (Fin 4)) → tetrahedraSpace d := fun u =>
      ⟨placeMap V u.1 u.2, hplace u.1 u.2⟩
    have hπ : Continuous π₀ := continuous_sigma fun t => Continuous.subtype_mk
      ((placeMap V t).continuous_of_finiteDimensional.comp continuous_subtype_val) _
    have hq : IsQuotientMap π₀ := hπ.isClosedMap.isQuotientMap hπ fun p =>
      ⟨⟨τ₀ p, v₀ p⟩, Subtype.ext (hv₀ p)⟩
    rw [hq.continuous_iff, show θ ∘ π₀ = fun u => 2 * π * F u.1 u.2 from
      funext fun u => hθ _ _ _ rfl]
    exact continuous_sigma fun t => continuous_const.mul ((hF t).comp continuous_subtype_val)
  refine ⟨⟨θ, hθc⟩, fun p hp => ?_, fun q hq => ?_⟩
  · rw [hG _ _ p (hv₀ p), Circle.exp_add, hoff _ _ p (hv₀ p) hp, mul_one]
    rfl
  · rw [hG _ _ _ (hv₀ (c q)), Circle.exp_add, hband _ _ q (hv₀ (c q)) hq, Circle.exp_add]
    rfl

end LowDimensionalTopology.Tower
