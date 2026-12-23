/-
Splitting off a handle region at a quadratic critical point.
-/
import Canon.Lemmas.Bordism.Torus.GraphChart
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Splitting off a handle

Let `M` be a subset of a finite-dimensional real normed space with a graph chart at `p`, in which
the function `t` is `t p` plus a function `Q` homogeneous of degree two.  Let `G` be a function on
the chart space whose region `G ≤ 1`, `|Q| ≤ 1` is compact and for which `(G, Q)` is submersive
along `G = 0`.  Then, scaled down, `G` can be put in the place of a given function `s` near `p`:
on a thin slab of values of `t` round `t p` the part where the new function is at most `c` is the
old part `s ≤ c` together with the scaled region `G ≤ 0`, apart from each other, and the new
function and `t` are jointly submersive along the new piece of the level `c`.

## Main results

* `HigherBord.GraphChart.exists_handleSplit`: this modification.
-/

open Set Filter Metric Function
open scoped ContDiff Topology Manifold

noncomputable section

namespace HigherBord

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ} {M : Set E} {p : E}

/-- **Splitting off a handle.**  With `m₀ < c < m₁ < s p < m₂`, the function `s` is changed only
in a compact subset `Z` of the chart lying in `m₁ < s < m₂`, with values there between `m₀` and
`m₂`; near the scaled region it is `c + κ G`; on the slab `|t - t p| ≤ a²` the new function is
at most `c` only where the old one is, or in the scaled region `G ≤ 0`, and along the part of
the level `c` in `Z` it is jointly submersive with `t`. -/
theorem GraphChart.exists_handleSplit (C : GraphChart n M p) {s t : E → ℝ} (hs : ContDiff ℝ ∞ s)
    (ht : ContDiff ℝ ∞ t) {Q G : EuclideanSpace ℝ (Fin n) → ℝ} (hQ : ContDiff ℝ ∞ Q)
    (hG : ContDiff ℝ ∞ G) (htQ : ∀ u ∈ ball 0 C.radius, t (C.param u) = t p + Q u)
    (hQh : ∀ (a : ℝ) (u : EuclideanSpace ℝ (Fin n)), Q (a • u) = a ^ 2 * Q u)
    (hR : IsCompact {u | |Q u| ≤ 1 ∧ G u ≤ 1})
    (hsub : ∀ u, |Q u| ≤ 1 → G u = 0 →
      Surjective ((fderiv ℝ G u).prod (fderiv ℝ Q u)))
    {m₀ c m₁ m₂ : ℝ} (h₀ : m₀ < c) (h₁ : c < m₁) (hp₁ : m₁ < s p) (hp₂ : s p < m₂)
    {O : Set E} (hO : IsOpen O) (hpO : p ∈ O) :
    ∃ (a κ : ℝ) (s' : E → ℝ) (Z : Set E), 0 < a ∧ 0 < κ ∧ ContDiff ℝ ∞ s' ∧ IsCompact Z ∧
      Z ⊆ C.nhd ∩ O ∧ (∀ x ∉ Z, s' x = s x) ∧
      (∀ x ∈ M ∩ Z, m₁ < s x ∧ s x < m₂ ∧ m₀ < s' x ∧ s' x < m₂) ∧
      (∀ u, |Q u| ≤ 1 → G u ≤ 1 → a • u ∈ ball 0 C.radius ∧ C.param (a • u) ∈ Z ∧
        ∀ᶠ v in 𝓝 u, s' (C.param (a • v)) = c + κ * G v) ∧
      ∀ x ∈ M, |t x - t p| ≤ a ^ 2 →
        (s' x ≤ c → (x ∉ Z ∧ s x ≤ c) ∨ ∃ u, |Q u| ≤ 1 ∧ G u ≤ 0 ∧ C.param (a • u) = x) ∧
        (s' x = c → (x ∉ Z ∧ s x = c) ∨ ∀ w : ℝ × ℝ,
          ∃ v ∈ tangentSpace M x, fderiv ℝ s' x v = w.1 ∧ fderiv ℝ t x v = w.2) := by
  set R := {u | |Q u| ≤ 1 ∧ G u ≤ 1} with hRdef
  obtain ⟨b, hb⟩ := hR.isBounded.exists_norm_le
  set W := C.nhd ∩ O ∩ s ⁻¹' Ioo m₁ m₂ ∩
    (fun x => C.proj (x - p)) ⁻¹' ball 0 C.radius with hW
  have hWo : IsOpen W := ((C.isOpen_nhd.inter hO).inter (isOpen_Ioo.preimage hs.continuous)).inter
    (isOpen_ball.preimage (by fun_prop))
  have hpW : p ∈ W := ⟨⟨⟨C.mem_nhd, hpO⟩, hp₁, hp₂⟩, by simp [C.radius_pos]⟩
  -- the scale
  have hev : ∀ᶠ u in 𝓝 (0 : EuclideanSpace ℝ (Fin n)), u ∈ ball 0 C.radius ∧ C.param u ∈ W :=
    Eventually.and (isOpen_ball.mem_nhds (mem_ball_self C.radius_pos))
      ((C.contDiff_param.continuous.tendsto' 0 p C.param_zero).eventually_mem (hWo.mem_nhds hpW))
  obtain ⟨r, hr, hrball⟩ := eventually_nhds_iff_ball.1 hev
  obtain ⟨a, ha, har⟩ : ∃ a : ℝ, 0 < a ∧ a * max b 0 < r :=
    ⟨r / (max b 0 + 1), by positivity, by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [le_max_right b 0]⟩
  have haR : ∀ u ∈ R, a • u ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r := fun u hu => by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ha.le]
    exact (mul_le_mul_of_nonneg_left ((hb u hu).trans (le_max_left _ _)) ha.le).trans_lt har
  -- the cut-off
  set σ : EuclideanSpace ℝ (Fin n) → E := fun u => C.param (a • u) with hσ
  have hσc : Continuous σ := C.contDiff_param.continuous.comp (continuous_const_smul a)
  have hK : IsCompact (σ '' R) := hR.image hσc
  have hKW : σ '' R ⊆ W := image_subset_iff.2 fun u hu => (hrball _ (haR u hu)).2
  obtain ⟨L₁, hL₁, hKL₁, hL₁W⟩ := exists_compact_between hK hWo hKW
  obtain ⟨Z, hZ, hL₁Z, hZW⟩ := exists_compact_between hL₁ hWo hL₁W
  obtain ⟨φ, hφ', hφr, hφs, hφ1⟩ := exists_contMDiff_support_eq_eq_one_iff (n := ⊤) 𝓘(ℝ, E)
    isOpen_interior hL₁.isClosed hL₁Z
  have hφ : ContDiff ℝ ∞ φ := hφ'.contDiff
  have hφ0 : ∀ x ∉ Z, φ x = 0 := fun x hx => by
    by_contra hne
    exact hx (interior_subset (hφs ▸ (hne : x ∈ support φ)))
  have hφI : ∀ x, φ x ∈ Icc (0 : ℝ) 1 := fun x => hφr (mem_range_self x)
  -- the size of the change
  set coord : E → EuclideanSpace ℝ (Fin n) := fun x => a⁻¹ • C.proj (x - p) with hcoord
  have hcoordsm : ContDiff ℝ ∞ coord :=
    (C.proj.contDiff.comp (contDiff_id.sub contDiff_const)).const_smul a⁻¹
  obtain ⟨B, hB⟩ := hZ.exists_bound_of_continuousOn
    ((hG.comp hcoordsm).continuous.continuousOn (s := Z))
  obtain ⟨κ, hκ, hκB₁, hκB₂⟩ : ∃ κ : ℝ, 0 < κ ∧ κ * max B 0 < c - m₀ ∧ κ * max B 0 < m₁ - c := by
    have hd : 0 < min (c - m₀) (m₁ - c) := lt_min (by linarith) (by linarith)
    refine ⟨min (c - m₀) (m₁ - c) / (max B 0 + 1), by positivity, ?_, ?_⟩ <;>
    · rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [le_max_right B 0, min_le_left (c - m₀) (m₁ - c), min_le_right (c - m₀) (m₁ - c)]
  have hGb : ∀ x ∈ Z, |κ * G (coord x)| ≤ κ * max B 0 := fun x hx => by
    rw [abs_mul, abs_of_pos hκ]
    exact mul_le_mul_of_nonneg_left ((hB x hx).trans (le_max_left _ _)) hκ.le
  -- the function
  let s' : E → ℝ := fun x => s x + φ x * (c + κ * G (coord x) - s x)
  have hs' : ContDiff ℝ ∞ s' :=
    hs.add (hφ.mul ((contDiff_const.add (contDiff_const.mul (hG.comp hcoordsm))).sub hs))
  have hcoordσ : ∀ u, coord (σ u) = u := fun u => by
    simp only [coord, σ, C.proj_param, smul_smul, inv_mul_cancel₀ ha.ne', one_smul]
  have hnear : ∀ u ∈ R, ∀ᶠ v in 𝓝 u, s' (σ v) = c + κ * G v := fun u hu => by
    filter_upwards [hσc.continuousAt.eventually_mem
      (isOpen_interior.mem_nhds (hKL₁ (mem_image_of_mem σ hu)))] with v hv
    simp [s', (hφ1 (σ v)).1 (interior_subset hv), hcoordσ]
  have hout : ∀ x ∉ Z, s' x = s x := fun x hx => by simp [s', hφ0 x hx]
  refine ⟨a, κ, s', Z, ha, hκ, hs', hZ, fun x hx => (hZW hx).1.1, hout, fun x hx => ?_,
    fun u hQu hGu => ?_, fun x hxM hxt => ?_⟩
  · obtain ⟨hs₁, hs₂⟩ := (hZW hx.2).1.2
    have hb' := abs_le.1 (hGb x hx.2)
    have h := hφI x
    refine ⟨hs₁, hs₂, ?_, ?_⟩
    · show m₀ < s x + φ x * (c + κ * G (coord x) - s x)
      rcases h.1.eq_or_lt with h0 | hpos
      · rw [← h0]; simp; linarith
      · nlinarith [mul_pos hpos (show 0 < c + κ * G (coord x) - m₀ by linarith),
          mul_nonneg (sub_nonneg.2 h.2) (show 0 ≤ s x - m₀ by linarith)]
    · show s x + φ x * (c + κ * G (coord x) - s x) < m₂
      rcases h.1.eq_or_lt with h0 | hpos
      · rw [← h0]; simp; linarith
      · nlinarith [mul_pos hpos (show 0 < m₂ - (c + κ * G (coord x)) by linarith),
          mul_nonneg (sub_nonneg.2 h.2) (show 0 ≤ m₂ - s x by linarith)]
  · exact ⟨(hrball _ (haR u ⟨hQu, hGu⟩)).1,
      interior_subset (hL₁Z (interior_subset (hKL₁ (mem_image_of_mem σ ⟨hQu, hGu⟩)))),
      hnear u ⟨hQu, hGu⟩⟩
  · by_cases hxZ : x ∈ Z
    · obtain ⟨⟨⟨hxC, -⟩, hxs₁, -⟩, hxr⟩ := hZW hxZ
      obtain ⟨-, hux⟩ := C.param_proj hxM hxC
      set u := coord x with hu
      have hau : a • u = C.proj (x - p) := by simp [hu, coord, smul_smul, ha.ne']
      have hσu : σ u = x := by simp only [σ, hau, hux]
      have hQu : |Q u| ≤ 1 := by
        rw [← hσu] at hxt
        simp only [σ] at hxt
        rw [htQ (a • u) (hau ▸ hxr), hQh, add_sub_cancel_left, abs_mul,
          abs_of_nonneg (sq_nonneg a)] at hxt
        exact le_of_mul_le_mul_left (by simpa using hxt) (pow_pos ha 2)
      have hkey : s' x ≤ c → G u ≤ 0 ∧ u ∈ R := by
        intro hle
        have hG1 : G u ≤ 1 := by
          by_contra hgt
          have hGpos : 0 < κ * G u := mul_pos hκ (by linarith [not_le.1 hgt])
          have hlt : c < s x + φ x * (c + κ * G u - s x) := by
            rcases (hφI x).1.eq_or_lt with h0 | hpos
            · rw [← h0]; simp; linarith
            · nlinarith [mul_pos hpos hGpos,
                mul_nonneg (sub_nonneg.2 (hφI x).2) (show 0 ≤ s x - c by linarith)]
          exact absurd hle (not_le.2 hlt)
        refine ⟨?_, hQu, hG1⟩
        have h := (hnear u ⟨hQu, hG1⟩).self_of_nhds
        rw [hσu] at h
        rw [h] at hle
        nlinarith
      refine ⟨fun hle => Or.inr ⟨u, hQu, (hkey hle).1, hσu⟩, fun heq => Or.inr fun w => ?_⟩
      obtain ⟨hG0, huR⟩ := hkey heq.le
      have hev' := hnear u huR
      have hG00 : G u = 0 := by
        have h := hev'.self_of_nhds
        rw [hσu, heq] at h
        have h' : κ * G u = 0 := by linarith
        exact (mul_eq_zero.1 h').resolve_left hκ.ne'
      obtain ⟨v, hv⟩ := hsub u hQu hG00 (w.1 / κ, w.2 / a ^ 2)
      have hσd : HasFDerivAt σ ((fderiv ℝ C.param (a • u)).comp
          (a • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))) u :=
        ((C.contDiff_param.differentiable (by simp)) _).hasFDerivAt.comp u
          ((hasFDerivAt_id u).const_smul a)
      have hball : a • u ∈ ball (0 : EuclideanSpace ℝ (Fin n)) C.radius := hau ▸ hxr
      refine ⟨fderiv ℝ C.param (a • u) (a • v), ?_, ?_, ?_⟩
      · have h : C.param (a • u) = x := hσu
        rw [← h, C.tangentSpace_eq_range hball]
        exact ⟨_, rfl⟩
      · have h1 : HasFDerivAt (s' ∘ σ) ((fderiv ℝ s' (σ u)).comp ((fderiv ℝ C.param (a • u)).comp
            (a • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))))) u :=
          ((hs'.differentiable (by simp)) (σ u)).hasFDerivAt.comp u hσd
        have h2 : HasFDerivAt (s' ∘ σ) (κ • fderiv ℝ G u) u :=
          ((((hG.differentiable (by simp)) u).hasFDerivAt.const_mul κ).const_add
            c).congr_of_eventuallyEq hev'
        have h3 := congrArg (fun T => T v) (h1.unique h2)
        simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, smul_apply,
          ContinuousLinearMap.id_apply, smul_eq_mul, hσu] at h3
        rw [h3, show fderiv ℝ G u v = w.1 / κ from (Prod.ext_iff.1 hv).1]
        exact mul_div_cancel₀ _ hκ.ne'
      · have h1 : HasFDerivAt (t ∘ σ) ((fderiv ℝ t (σ u)).comp ((fderiv ℝ C.param (a • u)).comp
            (a • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))))) u :=
          ((ht.differentiable (by simp)) (σ u)).hasFDerivAt.comp u hσd
        have h2 : HasFDerivAt (t ∘ σ) ((a ^ 2) • fderiv ℝ Q u) u := by
          refine (((hQ.differentiable (by simp)) u).hasFDerivAt.const_mul (a ^ 2) |>.const_add
            (t p)).congr_of_eventuallyEq ?_
          filter_upwards [((continuous_const_smul a).continuousAt (x := u)).eventually_mem
            (isOpen_ball.mem_nhds hball)] with v' hv'
          simp [σ, htQ _ hv', hQh]
        have h3 := congrArg (fun T => T v) (h1.unique h2)
        simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, smul_apply,
          ContinuousLinearMap.id_apply, smul_eq_mul, hσu] at h3
        rw [h3, show fderiv ℝ Q u v = w.2 / a ^ 2 from (Prod.ext_iff.1 hv).2]
        exact mul_div_cancel₀ _ (pow_ne_zero 2 ha.ne')
    · rw [hout x hxZ]
      exact ⟨fun h => Or.inl ⟨hxZ, h⟩, fun h => Or.inl ⟨hxZ, h⟩⟩

end HigherBord
