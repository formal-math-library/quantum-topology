import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Other.Proofs.Skein.Curves
import Canon.Skein.FramedLink
import Canon.Surface.Curve
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Curves whose vertical band is a framed link

A simple closed curve of a surface over which the vertical band is a framed link is a smooth
simple closed curve: an edge of a band lies in one of the two levels that bound the vertical band,
by invariance of domain, so it projects to a smooth immersed parametrisation of the curve.

## Main results

* `Skein.FramedLink.exists_simpleClosedCurve_range_eq`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [T2Space F]

/-- An edge of a band that sweeps out part of a vertical band over an embedded circle lies at one
of the two extreme heights. -/
theorem IsBandFamily.snd_edge_eq_or {n : ℕ} {b : Fin n → ℝ × ℝ → F × ℝ}
    (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b) {γ : Circle → F} (hγ : IsEmbedding γ)
    (hset : bandSet b = range γ ×ˢ Icc (-1 : ℝ) 1) (i : Fin n) (s₀ : ℝ) :
    (b i (s₀, 1)).2 = -1 ∨ (b i (s₀, 1)).2 = 1 := by
  obtain ⟨hsm, hper, -, hinj, -⟩ := hb
  have hcont : ∀ j, Continuous (b j) := fun j => (hsm j).continuous
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨⟨z₀, hz₀⟩, hh⟩ : b i (s₀, 1) ∈ range γ ×ˢ Icc (-1 : ℝ) 1 :=
    hset ▸ ⟨i, s₀, 1, by simp, rfl⟩
  have hh' : (b i (s₀, 1)).2 ∈ Ioo (-1 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hh.1 (Ne.symm hcon.1), lt_of_le_of_ne hh.2 hcon.2⟩
  obtain ⟨θ₀, rfl⟩ := Circle.exp_surjective z₀
  let ψ : ℝ × ℝ → F × ℝ := fun x => (γ (Circle.exp x.1), x.2)
  have hψ : Continuous ψ :=
    (hγ.continuous.comp (Circle.exp.continuous.comp continuous_fst)).prodMk continuous_snd
  -- the points of the bands away from the edge point
  let T : Fin n → Set ℝ := fun j => if j = i then Icc (s₀ + 1 / 4) (s₀ + 3 / 4) else Icc 0 1
  let K : Set (F × ℝ) := ⋃ j, b j '' (T j ×ˢ Icc (-1 : ℝ) 1)
  have hK : IsClosed K := isClosed_iUnion_of_finite fun j => by
    have hT : IsCompact (T j) := by
      simp only [T]
      split <;> exact isCompact_Icc
    exact ((hT.prod isCompact_Icc).image (hcont j)).isClosed
  have hnot : b i (s₀, 1) ∉ K := by
    simp only [K, mem_iUnion]
    rintro ⟨j, ⟨s, t⟩, ⟨hs, ht⟩, he⟩
    obtain ⟨rfl, -, k, hk⟩ := hinj j i s t s₀ 1 (abs_le.2 ht) (by simp) he
    simp only [T, if_pos] at hs
    have h1 : (k : ℝ) < 0 := by linarith [hs.1]
    have h2 : (-1 : ℝ) < k := by linarith [hs.2]
    norm_cast at h1 h2
    omega
  -- a window of the band
  let W : Set (ℝ × ℝ) := Icc (s₀ - 1 / 4) (s₀ + 1 / 4) ×ˢ Icc (-1 : ℝ) 1
  have : CompactSpace W := isCompact_iff_compactSpace.1 (isCompact_Icc.prod isCompact_Icc)
  let B : W → F × ℝ := fun q => b i q.1
  have hB : IsEmbedding B := by
    refine (Continuous.isClosedEmbedding ((hcont i).comp continuous_subtype_val)
      fun a a' he => ?_).isEmbedding
    obtain ⟨⟨s, t⟩, hs, ht⟩ := a
    obtain ⟨⟨s', t'⟩, hs', ht'⟩ := a'
    obtain ⟨-, rfl, k, hk⟩ := hinj i i s t s' t' (abs_le.2 ht) (abs_le.2 ht') he
    have hs₁ : s₀ - 1 / 4 ≤ s ∧ s ≤ s₀ + 1 / 4 := hs
    have hs₂ : s₀ - 1 / 4 ≤ s' ∧ s' ≤ s₀ + 1 / 4 := hs'
    have h1 : (k : ℝ) < 1 := by linarith
    have h2 : (-1 : ℝ) < k := by linarith
    norm_cast at h1 h2
    obtain rfl : k = 0 := by omega
    simp [hk]
  let a₀ : W := ⟨(s₀, 1), ⟨by simp only [mem_Icc]; constructor <;> norm_num, by simp⟩⟩
  have : Nonempty W := ⟨a₀⟩
  let U : Set (ℝ × ℝ) := Ioo (θ₀ - 1) (θ₀ + 1) ×ˢ Ioo (-1 : ℝ) 1 ∩ ψ ⁻¹' Kᶜ
  have hU : IsOpen U := (isOpen_Ioo.prod isOpen_Ioo).inter (hK.isOpen_compl.preimage hψ)
  have hrange : ∀ x ∈ U, ψ x ∈ range B := by
    rintro x ⟨⟨-, hx⟩, hxK⟩
    obtain ⟨j, s, t, ht, he⟩ : ψ x ∈ bandSet b :=
      hset ▸ ⟨mem_range_self _, Ioo_subset_Icc_self hx⟩
    have hshift : ∀ m : ℤ, b j (s - m, t) = ψ x := fun m => by
      have hp : Function.Periodic (fun r => b j (r, t)) 1 := fun r => hper j r t
      rw [← he]
      simpa using hp.sub_int_mul_eq (x := s) m
    by_cases hj : j = i
    · subst hj
      set m := ⌊s - (s₀ - 1 / 4)⌋
      have hm1 := Int.floor_le (s - (s₀ - 1 / 4))
      have hm2 := Int.lt_floor_add_one (s - (s₀ - 1 / 4))
      rcases le_or_gt (s - m) (s₀ + 1 / 4) with h | h
      · exact ⟨⟨(s - m, t), ⟨by linarith, h⟩, abs_le.1 ht⟩, hshift m⟩
      · refine absurd (show ψ x ∈ K from
          mem_iUnion.2 ⟨j, (s - m, t), ⟨?_, abs_le.1 ht⟩, hshift m⟩) hxK
        simp only [T, if_pos]
        exact ⟨h.le, by linarith⟩
    · refine absurd (show ψ x ∈ K from
        mem_iUnion.2 ⟨j, (s - ⌊s⌋, t), ⟨?_, abs_le.1 ht⟩, hshift _⟩) hxK
      simp only [T, if_neg hj]
      exact ⟨sub_nonneg.2 (Int.floor_le s), by linarith [Int.lt_floor_add_one s]⟩
  let f : ℝ × ℝ → W := fun x => invFun B (ψ x)
  have hBf : EqOn (B ∘ f) ψ U := fun x hx => invFun_eq (hrange x hx)
  have hf : ContinuousOn f U := hB.isInducing.continuousOn_iff.2 (hψ.continuousOn.congr hBf)
  have hfi : InjOn (fun x => (f x : ℝ × ℝ)) U := fun x hx y hy h => by
    have he : ψ x = ψ y := by rw [← hBf hx, ← hBf hy, comp_apply, comp_apply, Subtype.ext h]
    obtain ⟨he1, he2⟩ := Prod.mk.inj he
    refine Prod.ext ?_ he2
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hγ.injective he1)
    have hx1 : θ₀ - 1 < x.1 ∧ x.1 < θ₀ + 1 := hx.1.1
    have hy1 : θ₀ - 1 < y.1 ∧ y.1 < θ₀ + 1 := hy.1.1
    rcases lt_trichotomy m 0 with h0 | h0 | h0
    · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h0
      nlinarith [Real.pi_gt_three]
    · simpa [h0] using hm
    · have : (1 : ℝ) ≤ m := by exact_mod_cast h0
      nlinarith [Real.pi_gt_three]
  have hopen := Brouwer.isOpen_image_of_injOn_of_finrank_eq rfl hU
    (continuous_subtype_val.comp_continuousOn hf) hfi
  have hx₀ : (θ₀, (b i (s₀, 1)).2) ∈ U := by
    refine ⟨⟨⟨by norm_num, by norm_num⟩, hh'⟩, fun h => hnot ?_⟩
    simpa [ψ, hz₀] using h
  have hfx₀ : f (θ₀, (b i (s₀, 1)).2) = a₀ := hB.injective ((hBf hx₀).trans
      (by simp [ψ, B, a₀, hz₀]))
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen (s₀, 1)
    ⟨_, hx₀, by simp only [comp_apply, hfx₀, a₀]⟩
  obtain ⟨y, -, hy⟩ := hball (show ((s₀, 1 + ε / 2) : ℝ × ℝ) ∈ Metric.ball (s₀, 1) ε by
    rw [Metric.mem_ball, Prod.dist_eq, dist_self, max_lt_iff, Real.dist_eq, add_sub_cancel_left,
      abs_of_pos (half_pos hε)]
    exact ⟨hε, by linarith⟩)
  have : (f y : ℝ × ℝ).2 ≤ 1 := (f y).2.2.2
  have hy2 : (f y : ℝ × ℝ).2 = 1 + ε / 2 := congrArg Prod.snd hy
  linarith

/-- A simple closed curve over which the vertical band is a framed link is the range of a smooth
simple closed curve. -/
theorem FramedLink.exists_simpleClosedCurve_range_eq {C : Set F}
    (hC : Surface.IsSimpleClosedCurve C) (L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ))
    (hL : (L : Set (F × ℝ)) = C ×ˢ Icc (-1 : ℝ) 1) :
    ∃ c : Canon.SimpleClosedCurve I F, c.range = C := by
  obtain ⟨γ, hγ, rfl⟩ := hC
  obtain ⟨n, b, hb, hLb⟩ := L.exists_bands
  have hset : bandSet b = range γ ×ˢ Icc (-1 : ℝ) 1 := hLb.symm.trans hL
  obtain ⟨i, -⟩ : (γ 1, (0 : ℝ)) ∈ bandSet b := hset ▸ ⟨mem_range_self _, by norm_num⟩
  obtain ⟨hsm, hper, himm, hinj, -⟩ := id hb
  have hedge : ContMDiff 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ fun s : ℝ => b i (s, 1) :=
    (hsm i).comp (contMDiff_iff_contDiff.2 (by fun_prop))
  let σ : ℝ → F := fun s => (b i (s, 1)).1
  have hσ : ContMDiff 𝓘(ℝ, ℝ) I ∞ σ := hedge.fst
  -- the height of the edge is constant
  have hconst : ∀ s, (b i (s, 1)).2 = (b i (0, 1)).2 := fun s => by
    by_contra hne
    have hc : Continuous fun r : ℝ => (b i (r, 1)).2 := continuous_snd.comp hedge.continuous
    obtain ⟨r, -, hr⟩ := intermediate_value_uIcc (a := 0) (b := s) hc.continuousOn
      (show (0 : ℝ) ∈ uIcc (b i (0, 1)).2 (b i (s, 1)).2 by
        rw [mem_uIcc]
        rcases hb.snd_edge_eq_or hγ hset i 0 with h | h <;>
          rcases hb.snd_edge_eq_or hγ hset i s with h' | h' <;> simp_all)
    rcases hb.snd_edge_eq_or hγ hset i r with h | h <;> simp only at hr <;> linarith
  let c : Canon.SimpleClosedCurve I F :=
    { toFun := σ
      contMDiff_toFun := hσ
      periodic := fun s => congrArg Prod.fst (hper i s 1)
      injective_mod := fun s t h =>
        (hinj i i s 1 t 1 (by simp) (by simp)
          (Prod.ext h ((hconst s).trans (hconst t).symm))).2.2
      immersion := fun s h => by
        have h1 := (hσ.mdifferentiableAt (x := s) (by simp)).hasMFDerivAt.prodMk
          (hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (b i (0, 1)).2 s)
        have hpair : HasFDerivAt (fun r : ℝ => (r, (1 : ℝ))) (ContinuousLinearMap.inl ℝ ℝ ℝ) s :=
          hasFDerivAt_prodMk_left s (1 : ℝ)
        have h2 := ((hsm i).mdifferentiableAt (x := (s, 1)) (by simp)).hasMFDerivAt.comp s
          hpair.hasMFDerivAt
        have he : (fun r : ℝ => (σ r, (b i (0, 1)).2)) = b i ∘ fun r : ℝ => (r, (1 : ℝ)) :=
          funext fun r => Prod.ext rfl (hconst r).symm
        rw [← he] at h2
        have h12 := congrArg (fun D => D (1 : ℝ)) (hasMFDerivAt_unique h1 h2)
        have hD : mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (b i) (s, 1) ((1 : ℝ), (0 : ℝ)) = 0 :=
          h12.symm.trans (Prod.ext h rfl)
        have h0 : ((1 : ℝ), (0 : ℝ)) = 0 :=
          himm i s 1 (by simp) (hD.trans (map_zero _).symm)
        simp at h0 }
  refine ⟨c, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨s, rfl⟩
    exact (hset.le ⟨i, s, 1, by simp, rfl⟩).1
  -- the curve fills the circle
  have hmem : ∀ s, σ s ∈ range γ := fun s => (hset.le ⟨i, s, 1, by simp, rfl⟩).1
  choose u hu using hmem
  have huc : Continuous u := hγ.continuous_iff.2 (by simpa only [comp_def, hu] using hσ.continuous)
  rintro _ ⟨z, rfl⟩
  by_contra hz
  have hne : ∀ s, u s ≠ z := fun s h => hz ⟨s, ((congrArg γ h).symm.trans (hu s)).symm⟩
  let w : ℝ → Circle := fun s => u s / z * Circle.exp Real.pi
  have hw : ∀ s, (w s : ℂ) ∈ Complex.slitPlane := fun s =>
    Complex.mem_slitPlane_iff_arg.2 ⟨fun h => hne s (div_eq_one.1
      (mul_eq_right.1 (show w s = Circle.exp Real.pi by rw [← h, Circle.exp_arg]))),
      Circle.coe_ne_zero _⟩
  let g : ℝ → ℝ := fun s => Complex.arg (w s)
  have hg : Continuous g := continuous_iff_continuousAt.2 fun s =>
    ContinuousAt.comp (g := Complex.arg) (Complex.continuousAt_arg (hw s))
      (continuous_subtype_val.comp ((huc.div' continuous_const).mul continuous_const)).continuousAt
  have hgi : ∀ s t, g s = g t → ∃ k : ℤ, t = s + k := fun s t h => by
    have he : w s = w t := by
      rw [← Circle.exp_arg (w s), ← Circle.exp_arg (w t)]
      exact congrArg _ h
    refine c.injective_mod s t ?_
    show σ s = σ t
    rw [← hu, ← hu, div_left_injective (mul_right_cancel he)]
  have hgi' : InjOn g (Ico 0 1) := fun s hs t ht h => by
    obtain ⟨k, rfl⟩ := hgi s t h
    have h1 : (k : ℝ) < 1 := by linarith [hs.1, ht.2]
    have h2 : (-1 : ℝ) < k := by linarith [hs.2, ht.1]
    norm_cast at h1 h2
    obtain rfl : k = 0 := by omega
    simp
  have hu1 : u 1 = u 0 := hγ.injective (by rw [hu, hu]; simpa using c.periodic 0)
  have hg1 : g 1 = g 0 := by simp only [g, w, hu1]
  have hm : g 0 ≠ g (1 / 2) := fun h => by
    simpa using hgi' ⟨le_rfl, one_pos⟩ ⟨by norm_num, by norm_num⟩ h
  set y := (g 0 + g (1 / 2)) / 2
  have hy1 : y ∈ uIcc (g 0) (g (1 / 2)) := by
    rw [mem_uIcc]; rcases hm.lt_or_gt with h | h <;> [left; right] <;>
      constructor <;> simp only [y] <;> linarith
  obtain ⟨p, hp, hpy⟩ := intermediate_value_uIcc (a := (0 : ℝ)) (b := 1 / 2) hg.continuousOn hy1
  obtain ⟨q, hq, hqy⟩ := intermediate_value_uIcc (a := (1 : ℝ)) (b := 1 / 2) hg.continuousOn
    (hg1 ▸ hy1)
  rw [uIcc_of_le (by norm_num)] at hp
  rw [uIcc_of_ge (by norm_num)] at hq
  have hy0 : y ≠ g 0 := fun h => hm (by simp only [y] at h; linarith)
  have hyh : y ≠ g (1 / 2) := fun h => hm (by simp only [y] at h; linarith)
  have hq1 : q < 1 := lt_of_le_of_ne hq.2 fun h => hy0 (by rw [← hqy, h, hg1])
  have hpq : p = q := hgi' ⟨hp.1, by linarith [hp.2]⟩ ⟨by linarith [hq.1], hq1⟩ (hpy.trans hqy.symm)
  exact hyh (by rw [← hpy, show p = 1 / 2 by linarith [hp.2, hq.1]])

end Skein

end
