/-
Isotopies of the plane which translate small discs along a motion of their centres.
-/
import Canon.Lemmas.BordismPresentation.GenusZero.Motion.Translating
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.Order.Compact

/-!
# Disc motions

A disc motion along the continuous paths `c · i` of distinct points in the disc of radius `R` is
an isotopy of the plane from the identity, fixed outside that disc, translating small discs along
the paths.  Every family of paths has a family of disc motions.  Hence, between permutations of
given points `p i`, homotopic paths have ends which are isotopic translating small discs about the
`p i`.

## Main definitions

* `BordismPresentation.GenusZero.IsDiscMotion`: disc motions.

## Main results

* `BordismPresentation.GenusZero.exists_isDiscMotion_family`: existence, with a parameter.
* `BordismPresentation.GenusZero.IsDiscMotion.smallIsotopic_of_homotopy`: homotopy invariance.
* `BordismPresentation.GenusZero.IsDiscMotion.trans`: one motion after the other.
-/

open Set Metric Function unitInterval Homeomorph
open scoped Topology

noncomputable section

namespace BordismPresentation.GenusZero

variable {ι : Type*}

/-- The family `F` starts at the identity, fixes the points of norm at least `R` and translates
the discs of radius `d` about the points `c 0 i` along the paths `c · i`. -/
structure IsDiscMotion (R d : ℝ) (c : I → ι → ℂ) (F : I → ℂ ≃ₜ ℂ) : Prop where
  /-- It is jointly continuous. -/
  continuous : Continuous fun q : I × ℂ => F q.1 q.2
  /-- It starts at the identity. -/
  zero : F 0 = 1
  /-- It fixes the outside. -/
  outside : ∀ t z, R ≤ ‖z‖ → F t z = z
  /-- It translates the discs. -/
  disc : ∀ t i w, ‖w‖ ≤ d → F t (c 0 i + w) = c t i + w

variable {p : ι → ℂ} {R d d' : ℝ} {c c' : I → ι → ℂ} {F F' : I → ℂ ≃ₜ ℂ}

/-- Translating large discs, one translates small ones. -/
theorem IsDiscMotion.mono (h : IsDiscMotion R d c F) (hd : d' ≤ d) : IsDiscMotion R d' c F :=
  ⟨h.continuous, h.zero, h.outside, fun t i w hw => h.disc t i w (hw.trans hd)⟩

/-- Finitely many paths of distinct points in a disc have a safe radius. -/
theorem exists_safe_radius {T : Type*} [TopologicalSpace T] [CompactSpace T] [Finite ι]
    {c : T → ι → ℂ} (hc : Continuous c) (hinj : ∀ t, Injective (c t))
    (hin : ∀ t i, ‖c t i‖ < R) :
    ∃ δ : ℝ, 0 < δ ∧ (∀ t i j, i ≠ j → 4 * δ ≤ ‖c t i - c t j‖) ∧
      ∀ t i, ‖c t i‖ + 2 * δ ≤ R := by
  have hci : ∀ i, Continuous fun t => c t i := fun i => (continuous_apply i).comp hc
  have h1 : ∀ i j, ∀ᶠ δ in 𝓝[>] (0 : ℝ), i ≠ j → ∀ t, 4 * δ ≤ ‖c t i - c t j‖ := by
    intro i j
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall fun δ h => absurd hij h
    · obtain ⟨m, hm, hm'⟩ := isCompact_univ.exists_forall_le'
        (f := fun t => ‖c t i - c t j‖) ((hci i).sub (hci j)).norm.continuousOn (a := 0)
        fun t _ => norm_pos_iff.2 (sub_ne_zero.2 fun h => hij (hinj t h))
      filter_upwards [Ioc_mem_nhdsGT (show 0 < m / 4 by linarith)] with δ hδ _ t
      linarith [hm' t (mem_univ t), hδ.2]
  have h2 : ∀ i, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ t, ‖c t i‖ + 2 * δ ≤ R := by
    intro i
    obtain ⟨m, hm, hm'⟩ := isCompact_univ.exists_forall_le'
      (f := fun t => R - ‖c t i‖) (continuous_const.sub (hci i).norm).continuousOn (a := 0)
      fun t _ => sub_pos.2 (hin t i)
    filter_upwards [Ioc_mem_nhdsGT (show 0 < m / 2 by linarith)] with δ hδ t
    linarith [hm' t (mem_univ t), hδ.2]
  obtain ⟨δ, hδ1, hδ2, hδ0⟩ :=
    ((Filter.eventually_all.2 fun i => Filter.eventually_all.2 (h1 i)).and
    ((Filter.eventually_all.2 h2).and self_mem_nhdsWithin)).exists
  exact ⟨δ, hδ0, fun t i j hij => hδ1 i j hij t, fun t i => hδ2 i t⟩

/-- **Existence.**  A continuous family of paths of distinct points of the disc of radius `R` has
a continuous family of disc motions. -/
theorem exists_isDiscMotion_family [Finite ι] (c : I → I → ι → ℂ)
    (hc : Continuous fun q : I × I => c q.1 q.2) (hinj : ∀ u t, Injective (c u t))
    (hin : ∀ u t i, ‖c u t i‖ < R) :
    ∃ δ, 0 < δ ∧ ∃ F : I → I → ℂ ≃ₜ ℂ,
      Continuous (fun q : (I × I) × ℂ => F q.1.1 q.1.2 q.2) ∧
      ∀ u, IsDiscMotion R δ (c u) (F u) := by
  have := Fintype.ofFinite ι
  obtain ⟨δ, hδ, hsep, hbd⟩ :=
    exists_safe_radius hc (fun q => hinj q.1 q.2) fun q => hin q.1 q.2
  refine ⟨δ, hδ, ?_⟩
  obtain ⟨η, hη, hη'⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous hc) _ (half_pos hδ)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hη
  let s : ℕ → I := fun k => projIcc 0 1 zero_le_one ((k : ℝ) / (N + 1))
  suffices h : ∀ k ≤ N + 1, ∃ F : I × I → ℂ ≃ₜ ℂ,
      Continuous (fun q : (I × I) × ℂ => F q.1 q.2) ∧
      (∀ q z, R ≤ ‖z‖ → F q z = z) ∧ (∀ u, F (u, 0) = 1) ∧
      ∀ q i w, ‖w‖ ≤ δ → F q (c q.1 0 i + w) = c q.1 (min q.2 (s k)) i + w by
    obtain ⟨F, hFc, hFo, hF0, hFd⟩ := h (N + 1) le_rfl
    have hs : s (N + 1) = 1 := by
      simp only [s, Nat.cast_add, Nat.cast_one]
      rw [div_self (by positivity), projIcc_right]
      rfl
    refine ⟨fun u t => F (u, t), hFc, fun u => ⟨?_, hF0 u, fun t z => hFo _ z, fun t i w hw => ?_⟩⟩
    · exact hFc.comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)
    · rw [hFd (u, t) i w hw, hs, min_eq_left (show t ≤ 1 from le_one')]
  intro k hk
  induction k with
  | zero =>
    refine ⟨fun _ => 1, continuous_snd, fun _ _ _ => rfl, fun _ => rfl, fun q i w _ => ?_⟩
    rw [show s 0 = 0 by simp [s], min_eq_right (show (0 : I) ≤ q.2 from nonneg')]
    rfl
  | succ k ih =>
    obtain ⟨F, hFc, hFo, hF0, hFd⟩ := ih (by omega)
    let a : I × I → ι → ℂ := fun q i => c q.1 (min q.2 (s k)) i
    let b : I × I → ι → ℂ := fun q i => c q.1 (min q.2 (s (k + 1))) i
    have hcm : ∀ j (i : ι), Continuous fun q : I × I => c q.1 (min q.2 (s j)) i := fun j i =>
      (continuous_apply i).comp (hc.comp (continuous_fst.prodMk
        (continuous_snd.min continuous_const)))
    have hstep : ∀ q i, ‖b q i - a q i‖ ≤ δ / 2 := fun q i => by
      have h1 : dist ((q.1, min q.2 (s (k + 1))) : I × I) (q.1, min q.2 (s k)) < η := by
        rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
        refine lt_of_le_of_lt ?_ hN
        refine le_trans ?_ (show dist (s (k + 1)) (s k) ≤ 1 / ((N : ℝ) + 1) from ?_)
        · simp only [Subtype.dist_eq, Real.dist_eq]
          have := abs_min_sub_min_le_max (q.2 : ℝ) (s (k + 1)) q.2 (s k)
          rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)] at this
          exact this
        · rw [Subtype.dist_eq, Real.dist_eq]
          refine (abs_projIcc_sub_projIcc zero_le_one).trans_eq ?_
          push_cast
          rw [← sub_div, show (k : ℝ) + 1 - k = 1 by ring, abs_div, abs_one,
            abs_of_pos (by positivity : (0 : ℝ) < (N : ℝ) + 1)]
      have h2 := (dist_pi_lt_iff (half_pos hδ)).1 (hη' h1) i
      rw [dist_eq_norm] at h2
      exact h2.le
    have hφ : ∀ i, ∃ Φ : I × I → ℂ ≃ₜ ℂ, Continuous (fun q : (I × I) × ℂ => Φ q.1 q.2) ∧
        (∀ q x, ‖x - a q i‖ ≤ δ → Φ q x = x + (b q i - a q i)) ∧
        (∀ q x, 2 * δ ≤ ‖x - a q i‖ → Φ q x = x) ∧
        ∀ q, (∀ x ∈ closedBall (a q i) (2 * δ), b q i - a q i = 0) → Φ q = 1 := fun i =>
      exists_cutOff_family (hcm k i) hδ (r := fun q _ => b q i - a q i)
        (((hcm (k + 1) i).sub (hcm k i)).comp continuous_fst) (K := 0) (M := δ / 2) le_rfl
        (by rw [zero_add, div_lt_one hδ]; linarith)
        (fun q x _ y _ => by simp) fun q x _ => hstep q i
    choose Φ hΦc hΦ hΦo hΦ1 using hφ
    obtain ⟨Ψ, hΨc, hΨ, hΨo, hΨ1⟩ := exists_disjoint_family a (2 * δ)
      (fun q i j hij => ball_disjoint_ball (by
        rw [dist_eq_norm]
        linarith [hsep (q.1, min q.2 (s k)) i j hij]))
      Φ hΦc fun i q x hx => hΦo i q x (by simpa [dist_eq_norm] using hx)
    refine ⟨fun q => Ψ q * F q, hΨc.comp (continuous_fst.prodMk hFc), fun q z hz => ?_,
      fun u => ?_, fun q i w hw => ?_⟩
    · rw [Homeomorph.mul_apply, hFo q z hz]
      refine hΨo q z fun i hi => ?_
      rw [mem_ball, dist_eq_norm] at hi
      linarith [norm_le_norm_add_norm_sub' z (a q i), hbd (q.1, min q.2 (s k)) i]
    · show Ψ (u, 0) * F (u, 0) = 1
      rw [hF0 u, mul_one]
      refine hΨ1 _ fun i => hΦ1 i _ fun _ _ => ?_
      simp only [a, b, min_eq_left (show (0 : I) ≤ _ from nonneg'), sub_self]
    · rw [Homeomorph.mul_apply, hFd q i w hw,
        hΨ i q _ (by
          rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
          exact hw.trans_lt (by linarith)),
        hΦ i q _ (by rw [add_sub_cancel_left]; exact hw)]
      simp only [a, b]
      ring

/-- A single path has a disc motion. -/
theorem exists_isDiscMotion [Finite ι] (hc : Continuous c) (hinj : ∀ t, Injective (c t))
    (hin : ∀ t i, ‖c t i‖ < R) : ∃ δ, 0 < δ ∧ ∃ F, IsDiscMotion R δ c F :=
  let ⟨δ, hδ, F, _, hF⟩ := exists_isDiscMotion_family (fun _ => c) (hc.comp continuous_snd)
    (fun _ => hinj) fun _ => hin
  ⟨δ, hδ, F 0, hF 0⟩

variable {α β : Equiv.Perm ι}

/-- A stage at which the centres are a permutation of the `p i` translates the discs. -/
theorem IsDiscMotion.mem_translatingGroup (h : IsDiscMotion R d c F) {t : I}
    (h0 : ∀ i, c 0 i = p (α i)) (ht : ∀ i, c t i = p (β i)) :
    F t ∈ translatingGroup p R d := by
  refine ⟨h.outside t, β * α⁻¹, fun i w hw => ?_⟩
  have := h.disc t (α⁻¹ i) w hw
  rwa [h0, ht, show α (α⁻¹ i) = i from α.apply_symm_apply i] at this

/-- **Uniqueness.**  Two motions along one path between permutations of the `p i` have ends
isotopic translating small discs. -/
theorem IsDiscMotion.smallIsotopic (h : IsDiscMotion R d c F) (h' : IsDiscMotion R d' c F')
    (hd : 0 < d) (hd' : 0 < d') (h0 : ∀ i, c 0 i = p (α i)) (h1 : ∀ i, c 1 i = p (β i)) :
    SmallIsotopic p R (F 1) (F' 1) := by
  set e := min d d'
  have hF := h.mono (min_le_left d d')
  have hF' := h'.mono (min_le_right d d')
  have hi := Teichmuller.continuous_symm_family F' h'.continuous
  refine ⟨e, lt_min hd hd', IsotopicThrough.symm ?_⟩
  refine isotopicThrough_iff.2 ⟨⟨fun x => F' 1 ((F' x.1).symm (F x.1 x.2)),
    (F' 1).continuous.comp (hi.comp (continuous_fst.prodMk h.continuous))⟩, fun z => ?_,
    fun z => ?_, fun t => ⟨F' 1 * ((F' t)⁻¹ * F t), ?_, fun z => rfl⟩⟩
  · show F' 1 ((F' 0).symm (F 0 z)) = _
    rw [h.zero, h'.zero]
    rfl
  · exact (F' 1).apply_symm_apply _
  refine mul_mem (hF'.mem_translatingGroup h0 h1) ⟨fun z hz => ?_, 1, fun i w hw => ?_⟩
  · rw [Homeomorph.mul_apply, h.outside t z hz]
    exact (F' t).symm_apply_eq.2 (h'.outside t z hz).symm
  · have e0 : p i = c 0 (α⁻¹ i) := by rw [h0, show α (α⁻¹ i) = i from α.apply_symm_apply i]
    rw [Homeomorph.mul_apply, Equiv.Perm.one_apply, e0, hF.disc t _ w hw]
    exact (F' t).symm_apply_eq.2 (hF'.disc t _ w hw).symm

/-- **Homotopy invariance.**  Motions along paths homotopic with fixed ends have ends isotopic
translating small discs. -/
theorem IsDiscMotion.smallIsotopic_of_homotopy [Finite ι] (C : I → I → ι → ℂ)
    (hC : Continuous fun q : I × I => C q.1 q.2) (hinj : ∀ u t, Injective (C u t))
    (hin : ∀ u t i, ‖C u t i‖ < R) (h0 : ∀ u i, C u 0 i = p (α i))
    (h1 : ∀ u i, C u 1 i = p (β i)) (h : IsDiscMotion R d (C 0) F)
    (h' : IsDiscMotion R d' (C 1) F') (hd : 0 < d) (hd' : 0 < d') :
    SmallIsotopic p R (F 1) (F' 1) := by
  obtain ⟨δ, hδ, G, hGc, hG⟩ := exists_isDiscMotion_family C hC hinj hin
  refine (h.smallIsotopic (hG 0) hd hδ (h0 0) (h1 0)).trans (SmallIsotopic.trans ⟨δ, hδ, ?_⟩
    ((hG 1).smallIsotopic h' hδ hd' (h0 1) (h1 1)))
  refine isotopicThrough_iff.2 ⟨⟨fun x => G x.1 1 x.2,
    hGc.comp ((continuous_fst.prodMk continuous_const).prodMk continuous_snd)⟩, fun z => rfl,
    fun z => rfl, fun u => ⟨G u 1, (hG u).mem_translatingGroup (h0 u) (h1 u), fun z => rfl⟩⟩

/-- One motion after the other is a motion along one path after the other. -/
theorem IsDiscMotion.trans (h : IsDiscMotion R d c F) (h' : IsDiscMotion R d c' F')
    (hcc : c' 0 = c 1) {c'' : I → ι → ℂ}
    (hl : ∀ t : I, (t : ℝ) ≤ 1 / 2 → c'' t = c (projIcc 0 1 zero_le_one (2 * t)))
    (hr : ∀ t : I, 1 / 2 ≤ (t : ℝ) → c'' t = c' (projIcc 0 1 zero_le_one (2 * t - 1))) :
    ∃ G, IsDiscMotion R d c'' G ∧ G 1 = F' 1 * F 1 := by
  let a : I → I := fun t => projIcc 0 1 zero_le_one (2 * (t : ℝ))
  let b : I → I := fun t => projIcc 0 1 zero_le_one (2 * (t : ℝ) - 1)
  have ha : Continuous a := continuous_projIcc.comp (by fun_prop)
  have hb : Continuous b := continuous_projIcc.comp (by fun_prop)
  have a1 : ∀ t : I, 1 / 2 ≤ (t : ℝ) → a t = 1 := fun t ht =>
    projIcc_of_right_le _ (by linarith)
  have b0 : ∀ t : I, (t : ℝ) ≤ 1 / 2 → b t = 0 := fun t ht =>
    projIcc_of_le_left _ (by linarith)
  have a0 : a 0 = 0 := projIcc_of_le_left _ (by simp)
  have e0 : c'' 0 = c 0 := by rw [hl 0 (by simp)]; exact congrArg c a0
  refine ⟨fun t => F' (b t) * F (a t), ⟨?_, ?_, fun t z hz => ?_, fun t i w hw => ?_⟩, ?_⟩
  · exact h'.continuous.comp ((hb.comp continuous_fst).prodMk
      (h.continuous.comp ((ha.comp continuous_fst).prodMk continuous_snd)))
  · show F' (b 0) * F (a 0) = 1
    rw [a0, b0 0 (by simp), h.zero, h'.zero, mul_one]
  · rw [Homeomorph.mul_apply, h.outside _ z hz, h'.outside _ z hz]
  · rw [Homeomorph.mul_apply, e0, h.disc _ i w hw]
    rcases le_total (t : ℝ) (1 / 2) with ht | ht
    · rw [b0 t ht, h'.zero, hl t ht]
      rfl
    · rw [a1 t ht, hr t ht, ← hcc, h'.disc _ i w hw]
  · show F' (b 1) * F (a 1) = _
    rw [a1 1 (by norm_num), show b 1 = 1 from projIcc_of_right_le _ (by norm_num)]

end BordismPresentation.GenusZero
