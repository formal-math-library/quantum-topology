/-
Thinner bands, their orientation, and cutting a surface along graphs in bands.
-/
import Canon.Lemmas.FloerAnalysis.SURG.TriangleBands
import Canon.Lemmas.FloerAnalysis.SURG.WindingCurve

/-!
# Changing bands

A band with its height scaled is a band in which radii stay radii, and a change of radii with a
scaling of the height keeps the orientation of a band. Cutting the surface along graphs inside
strips leaves it preconnected when cutting along the cores does.

## Main results

* `FloerAnalysis.Surgery.isBand_scale`, `FloerAnalysis.Surgery.IsRadialFamily.scale`.
* `FloerAnalysis.Surgery.signedArea_pos_of_change`.
* `FloerAnalysis.Surgery.isPreconnected_diff_graphs`.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function

noncomputable section

namespace FloerAnalysis.Surgery

open Isotopy (IsBand bandDeriv)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- A scaled height is at most the height. -/
theorem abs_mul_lt {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) {u : ℝ} (hu : |u| < 1) : |c * u| < 1 := by
  rw [abs_mul, abs_of_pos hc]
  exact (mul_le_of_le_one_left (abs_nonneg u) hc1).trans_lt hu

/-- The thinner band. -/
theorem isBand_scale {G : ℝ × ℝ → S} (hG : IsBand G) {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) :
    IsBand fun p : ℝ × ℝ => G (p.1, c * p.2) where
  contMDiff := hG.contMDiff.comp
    (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)).contMDiff
  periodic s u := hG.periodic s (c * u)
  isLocalDiffeomorphAt p hp := by
    set L : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ := (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
      (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 c hc.ne'))
    have hfun : (fun p : ℝ × ℝ => G (p.1, c * p.2)) = G ∘ L := funext fun q => by
      simp [L, mul_comm]
    rw [hfun]
    refine (L.toDiffeomorph.isLocalDiffeomorph p).comp _ _ (hG.isLocalDiffeomorphAt _ ?_)
    have hq : (L p).2 = c * p.2 := by simp [L, mul_comm]
    exact (congrArg abs hq).trans_lt (abs_mul_lt hc hc1 hp)
  injective p q hp hq h := by
    obtain ⟨h2, hk⟩ := hG.injective (p.1, c * p.2) (q.1, c * q.2) (abs_mul_lt hc hc1 hp)
      (abs_mul_lt hc hc1 hq) h
    exact ⟨mul_left_cancel₀ hc.ne' h2, hk⟩

/-- Radii stay radii in a thinner band. -/
theorem IsRadialFamily.scale {ι : Type*} {G : ℝ × ℝ → S} {a : ι → Circle → S} {L : ι → Set ℝ}
    (h : IsRadialFamily G a L) {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) :
    IsRadialFamily (fun p : ℝ × ℝ => G (p.1, c * p.2)) a L :=
  ⟨h.isSmoothEmbedding, fun i p hp => h.mem_iff i (p.1, c * p.2) (abs_mul_lt hc hc1 hp),
    h.discrete⟩

/-- **A change of radii with a scaling of the height keeps a band positive.** -/
theorem signedArea_pos_of_change [RiemannSurface S] {G G' : ℝ × ℝ → S} (hG : IsBand G)
    (hG' : IsBand G') {σ : ℝ × ℝ → ℝ} {c : ℝ} (hc : 0 < c) (hσ : ContDiff ℝ ∞ σ)
    (h0 : ∀ s, σ (s, 0) = s) (h : ∀ p : ℝ × ℝ, |p.2| < 1 → G' p = G (σ p, c * p.2))
    (hpos : ∀ p : ℝ × ℝ, |p.2| < 1 →
      0 < signedArea (bandDeriv G p ((1 : ℝ), (0 : ℝ))) (bandDeriv G p ((0 : ℝ), (1 : ℝ)))) :
    ∀ p : ℝ × ℝ, |p.2| < 1 →
      0 < signedArea (bandDeriv G' p ((1 : ℝ), (0 : ℝ))) (bandDeriv G' p ((0 : ℝ), (1 : ℝ))) := by
  refine (forall_pos_or_forall_neg hG').resolve_right fun hneg => ?_
  set Ψ : ℝ × ℝ → ℝ × ℝ := fun p => (σ p, c * p.2) with hΨ
  set A : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (fderiv ℝ σ (0, 0)).prod (c • ContinuousLinearMap.snd ℝ ℝ ℝ) with hA'
  have hA : HasFDerivAt Ψ A (0, 0) :=
    ((hσ.differentiable (by simp)) (0, 0)).hasFDerivAt.prodMk
      (hasFDerivAt_snd.const_mul c)
  have hev : G' =ᶠ[𝓝 (0, 0)] G ∘ Ψ := by
    filter_upwards [(isOpen_lt continuous_snd.abs continuous_const).mem_nhds
      (show |((0 : ℝ), (0 : ℝ)).2| < 1 by simp)] with p hp
    exact h p hp
  have hderiv : bandDeriv G' (0, 0) = (bandDeriv G (Ψ (0, 0))).comp A := by
    rw [bandDeriv, hev.mfderiv_eq, mfderiv_comp (0, 0)
      (hG.contMDiff.mdifferentiableAt (by simp)) hA.hasMFDerivAt.mdifferentiableAt,
      hA.hasMFDerivAt.mfderiv]
    rfl
  have hσ1 : fderiv ℝ σ (0, 0) (1, 0) = 1 := by
    have h1 : HasDerivAt (fun s : ℝ => σ (s, 0)) (fderiv ℝ σ (0, 0) (1, 0)) 0 :=
      ((hσ.differentiable (by simp)) (0, 0)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
        ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ))) rfl
    exact h1.unique ((hasDerivAt_id (0 : ℝ)).congr_of_eventuallyEq (Eventually.of_forall h0))
  have hn := hneg (0, 0) (by simp)
  rw [hderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    Isotopy.signedArea_map] at hn
  have hp := hpos (Ψ (0, 0)) (by simp [hΨ])
  have e1 : A (1, 0) = ((1 : ℝ), (0 : ℝ)) := by simp [hA', hσ1]
  have e2 : (A (0, 1)).2 = c := by simp [hA']
  rw [e1, e2] at hn
  simp only [one_mul, zero_mul, sub_zero] at hn
  exact absurd hn (mul_pos hc hp).le.not_gt

/-- **Cutting along graphs in strips.**  If the surface cut along closed strips of disjoint bands
and a set off them is preconnected, so it is when cut along graphs in the strips instead. -/
theorem isPreconnected_diff_graphs {ι : Type*} {G : ι → ℝ × ℝ → S} (hG : ∀ i, IsBand (G i))
    (hd : ∀ i j (p q : ℝ × ℝ), |p.2| < 1 → |q.2| < 1 → G i p = G j q → i = j) {D : Set S}
    (hD : ∀ i (p : ℝ × ℝ), |p.2| < 1 → G i p ∉ D) {a : ℝ} (ha1 : a < 1) {h : ι → ℝ → ℝ}
    (hper : ∀ i, Periodic (h i) (2 * π))
    (hlt : ∀ i s, |h i s| < a) (hconn : IsPreconnected ((⋃ i, G i '' {p | |p.2| < a}) ∪ D)ᶜ) :
    IsPreconnected ((⋃ i, range fun s => G i (s, h i s)) ∪ D)ᶜ := by
  set B : Set S := ((⋃ i, G i '' {p | |p.2| < a}) ∪ D)ᶜ
  set U : Set S := ((⋃ i, range fun s => G i (s, h i s)) ∪ D)ᶜ
  have hBU : B ⊆ U := compl_subset_compl.2 (union_subset_union_left _ (iUnion_mono fun i => by
    rintro _ ⟨s, rfl⟩
    exact ⟨(s, h i s), hlt i s, rfl⟩))
  have hBmem : ∀ i (s u : ℝ), a ≤ |u| → |u| < 1 → G i (s, u) ∈ B := by
    intro i s u hu hu1 hmem
    rcases hmem with hm | hm
    · obtain ⟨j, q, hq, e⟩ := mem_iUnion.1 hm
      obtain rfl := hd j i q (s, u) (lt_trans hq ha1) hu1 e
      have h2 : q.2 = u := ((hG j).injective q (s, u) (lt_trans hq ha1) hu1 e).1
      exact (h2.symm ▸ hu : a ≤ |q.2|).not_gt hq
    · exact hD i (s, u) hu1 hm
  have hU : ∀ i (s u : ℝ), |u| < 1 → u ≠ h i s → G i (s, u) ∈ U := by
    intro i s u hu1 hne hmem
    rcases hmem with hm | hm
    · obtain ⟨j, r, e⟩ := mem_iUnion.1 hm
      simp only at e
      have hr : |h j r| < 1 := (hlt j r).trans ha1
      obtain rfl := hd j i (r, h j r) (s, u) hr hu1 e
      obtain ⟨h2, k, hk⟩ := (hG j).injective (r, h j r) (s, u) hr hu1 e
      simp only at h2 hk
      refine hne (h2.symm.trans ?_)
      rw [show r = s + k * (2 * π) by linarith]
      exact (hper j).int_mul k s
    · exact hD i (s, u) hu1 hm
  refine isPreconnected_of_forall_pair fun x hx y hy => ?_
  -- every point is joined to the outside of the strips inside the complement
  have key : ∀ z ∈ U, ∃ t ⊆ U, z ∈ t ∧ (t ∩ B).Nonempty ∧ IsPreconnected t := by
    intro z hz
    by_cases hzB : z ∈ B
    · exact ⟨{z}, singleton_subset_iff.2 hz, rfl, ⟨z, rfl, hzB⟩, isPreconnected_singleton⟩
    rcases not_not.1 hzB with hzs | hzD
    swap
    · exact absurd (Or.inr hzD) hz
    obtain ⟨i, ⟨s, u⟩, hu, rfl⟩ := mem_iUnion.1 hzs
    replace hu : |u| < a := hu
    have hne : u ≠ h i s := fun e => hz (Or.inl (mem_iUnion.2 ⟨i, s, by rw [e]⟩))
    obtain ⟨hu1, hu2⟩ := abs_lt.1 hu
    have ha : 0 ≤ a := (abs_nonneg u).trans hu.le
    have hseg : ∀ v w : ℝ, IsPreconnected ((fun x : ℝ => G i (s, x)) '' Icc v w) := fun v w =>
      isPreconnected_Icc.image _ ((hG i).contMDiff.continuous.comp (by fun_prop)).continuousOn
    rcases hne.lt_or_gt with hlt' | hgt'
    · refine ⟨(fun x : ℝ => G i (s, x)) '' Icc (-a) u, ?_, ⟨u, ⟨hu1.le, le_rfl⟩, rfl⟩,
        ⟨_, ⟨-a, ⟨le_rfl, hu1.le⟩, rfl⟩, hBmem i s (-a) ?_ ?_⟩, hseg _ _⟩
      · rintro _ ⟨x, hx, rfl⟩
        exact hU i s x (abs_lt.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩)
          (ne_of_lt (hx.2.trans_lt hlt'))
      · rw [abs_neg, abs_of_nonneg ha]
      · rwa [abs_neg, abs_of_nonneg ha]
    · refine ⟨(fun x : ℝ => G i (s, x)) '' Icc u a, ?_, ⟨u, ⟨le_rfl, hu2.le⟩, rfl⟩,
        ⟨_, ⟨a, ⟨hu2.le, le_rfl⟩, rfl⟩, hBmem i s a ?_ ?_⟩, hseg _ _⟩
      · rintro _ ⟨x, hx, rfl⟩
        exact hU i s x (abs_lt.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩)
          (ne_of_gt (hgt'.trans_le hx.1))
      · rw [abs_of_nonneg ha]
      · rwa [abs_of_nonneg ha]
  obtain ⟨t₁, h₁, hx₁, hn₁, hc₁⟩ := key x hx
  obtain ⟨t₂, h₂, hy₂, hn₂, hc₂⟩ := key y hy
  refine ⟨t₁ ∪ B ∪ t₂, union_subset (union_subset h₁ hBU) h₂, Or.inl (Or.inl hx₁), Or.inr hy₂,
    IsPreconnected.union' ?_ (IsPreconnected.union' hn₁ hc₁ hconn) hc₂⟩
  obtain ⟨w, hw1, hw2⟩ := hn₂
  exact ⟨w, Or.inr hw2, hw1⟩

end FloerAnalysis.Surgery

end
