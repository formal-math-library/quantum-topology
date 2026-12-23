/-
The critical points of the height on a cobordism may be made non-degenerate.
-/
import Canon.Lemmas.BarNatan.Generation.NormalForm
import Canon.Lemmas.FloerAnalysis.SS.MorseSard

/-!
# Critical points of the height

On the surface `F = 0` the height is critical where the function at this height has a critical zero.
These points lie inside the cylinder.  By Sard's theorem a small change of `F` near them makes all
of them non-degenerate, and then there are only finitely many.

## Main definitions

* `BarNatan.DiskCob3.criticalSet F`: the critical points.
* `BarNatan.DiskCob3.IsMorse F`: all critical points are non-degenerate.

## Main results

* `BarNatan.DiskCob3.IsDefining.finite_criticalSet`: there are finitely many of them.
* `BarNatan.DiskCob3.IsDefining.exists_isMorse`: the perturbation.
-/

open Set Metric Topology Filter MeasureTheory
open scoped ContDiff Manifold

noncomputable section

namespace BarNatan.DiskCob3

variable {B : Set ℂ} {r ε : ℝ} {F : ℂ × ℝ → ℝ}

/-- The zeros of `F` that are critical for the function at their height. -/
def criticalSet (F : ℂ × ℝ → ℝ) : Set (ℂ × ℝ) :=
  {p | F p = 0 ∧ fderiv ℝ (fun w => F (w, p.2)) p.1 = 0}

/-- At all its critical zeros `F` has a non-degenerate second differential along the level. -/
def IsMorse (F : ℂ × ℝ → ℝ) : Prop :=
  ∀ p ∈ criticalSet F, ∀ v, v ≠ 0 →
    fderiv ℝ (fun w => fderiv ℝ (fun u => F (u, p.2)) w) p.1 v ≠ 0

theorem isClosed_criticalSet (hF : ContDiff ℝ ∞ F) : IsClosed (criticalSet F) := by
  have e : criticalSet F = {p | F p = 0} ∩ {p | (fderiv ℝ F p).comp (.inl ℝ ℂ ℝ) = 0} := by
    ext p
    rw [criticalSet, mem_ofPred_eq, fderiv_level (hF.differentiable (by simp) _)]
    rfl
  rw [e]
  exact (isClosed_eq hF.continuous continuous_const).inter
    (isClosed_eq ((hF.continuous_fderiv (by simp)).clm_comp continuous_const) continuous_const)

/-- Where two functions agree they have the same critical points. -/
theorem mem_criticalSet_congr {G : ℂ × ℝ → ℝ} {p : ℂ × ℝ} (h : G =ᶠ[𝓝 p] F) :
    p ∈ criticalSet G ↔ p ∈ criticalSet F := by
  have h' : (fun w => G (w, p.2)) =ᶠ[𝓝 p.1] fun w => F (w, p.2) :=
    (Continuous.prodMk_left p.2).continuousAt.eventually h
  rw [criticalSet, criticalSet, mem_ofPred_eq, mem_ofPred_eq, h.eq_of_nhds, h'.fderiv_eq]

namespace IsDefining

theorem criticalSet_subset (hF : IsDefining B r ε F) :
    criticalSet F ⊆ closedBall 0 r ×ˢ Icc ε (1 - ε) := by
  rintro ⟨z, t⟩ ⟨h0, h1⟩
  refine ⟨mem_closedBall_zero_iff.2 (not_lt.1 fun hz => ?_), not_lt.1 fun ht => ?_,
    not_lt.1 fun ht => ?_⟩
  · exact hF.fderiv_level_ne_zero
      (.of_forall fun s => (hF.wall z s hz).2 ((hF.wall z t hz).1 h0)) h1
  · exact hF.isRegularLevel_of_lt ht z h0 h1
  · exact hF.isRegularLevel_of_gt ht z h0 h1

theorem criticalSet_subset_openCylinder (hF : IsDefining B r ε F) :
    criticalSet F ⊆ openCylinder := fun p hp => by
  obtain ⟨h1, h2, h3⟩ := hF.criticalSet_subset hp
  exact mem_openCylinder.2 ⟨(mem_closedBall_zero_iff.1 h1).trans_lt hF.lt_one, hF.pos.trans_le h2,
    h3.trans_lt (sub_lt_self 1 hF.pos)⟩

theorem isCompact_criticalSet (hF : IsDefining B r ε F) : IsCompact (criticalSet F) :=
  ((isCompact_closedBall _ _).prod isCompact_Icc).of_isClosed_subset
    (isClosed_criticalSet hF.contDiff) hF.criticalSet_subset

/-- A change inside the cylinder gives a defining function again. -/
theorem of_eq (hF : IsDefining B r ε F) {G : ℂ × ℝ → ℝ} (hG : ContDiff ℝ ∞ G)
    (hreg : ∀ p, G p = 0 → fderiv ℝ G p ≠ 0) {K : Set (ℂ × ℝ)} (hK : IsCompact K)
    (hKO : K ⊆ openCylinder) (h : ∀ p ∉ K, G p = F p) : ∃ r' ε', IsDefining B r' ε' G := by
  obtain ⟨δ, hδ, h1⟩ := hK.exists_forall_le' (f := fun p => min (1 - ‖p.1‖) (min p.2 (1 - p.2)))
    (by fun_prop) (a := 0) fun p hp => by
      obtain ⟨h1, h2, h3⟩ := mem_openCylinder.1 (hKO hp)
      exact lt_min (by linarith) (lt_min h2 (by linarith))
  have hr := le_max_left r (1 - δ)
  have hr' := le_max_right r (1 - δ)
  have hε := min_le_left ε (δ / 2)
  have hε' := min_le_right ε (δ / 2)
  refine ⟨max r (1 - δ), min ε (δ / 2), hF.finite, hF.subset_sphere,
    max_lt hF.lt_one (by linarith), lt_min hF.pos (by linarith), hG, hreg,
    fun z t hz => ?_, fun z t ht => ?_, fun z t ht => ?_⟩
  · rw [h _ fun hp => ?_]
    · exact hF.wall z t (by linarith)
    · linarith [(le_min_iff.1 (h1 _ hp)).1]
  · rw [h _ fun hp => ?_, h _ fun hp => ?_]
    · exact hF.top z t (by linarith)
    · linarith [(le_min_iff.1 (le_min_iff.1 (h1 _ hp)).2).2]
    · linarith [(le_min_iff.1 (le_min_iff.1 (h1 _ hp)).2).2]
  · rw [h _ fun hp => ?_, h _ fun hp => ?_]
    · exact hF.bottom z t (by linarith)
    · linarith [(le_min_iff.1 (le_min_iff.1 (h1 _ hp)).2).1]
    · linarith [(le_min_iff.1 (le_min_iff.1 (h1 _ hp)).2).1]

/-- Non-degenerate critical points are finitely many. -/
theorem finite_criticalSet (hF : IsDefining B r ε F) (h : IsMorse F) : (criticalSet F).Finite := by
  have hd : Differentiable ℝ F := hF.contDiff.differentiable (by simp)
  have hd' : Differentiable ℝ (fderiv ℝ F) :=
    (hF.contDiff.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  refine hF.isCompact_criticalSet.finite (isDiscrete_iff_nhdsNE.2 fun ⟨z, t⟩ hp => ?_)
  have h1 := (hd (z, t)).hasFDerivAt.prodMk
    (((ContinuousLinearMap.compL ℝ ℂ (ℂ × ℝ) ℝ).flip (.inl ℝ ℂ ℝ)).hasFDerivAt.comp (z, t)
      (hd' (z, t)).hasFDerivAt)
  obtain ⟨C, -, hC⟩ := (LinearMap.injective_iff_antilipschitz (ContinuousLinearMap.toLinearMap
    ((fderiv ℝ F (z, t)).prod (((ContinuousLinearMap.compL ℝ ℂ (ℂ × ℝ) ℝ).flip
      (.inl ℝ ℂ ℝ)).comp (fderiv ℝ (fderiv ℝ F) (z, t)))))).1
    ((injective_iff_map_eq_zero _).2 fun ⟨v, s⟩ hvs => by
      obtain ⟨e1, e2⟩ := Prod.mk.inj hvs
      have e3 : ((v, s) : ℂ × ℝ) = (v, 0) + s • (0, 1) := by simp
      have e4 : fderiv ℝ F (z, t) (v, 0) = 0 := by
        have := hp.2
        rw [fderiv_level (hd _)] at this
        exact DFunLike.congr_fun this v
      have hs : s = 0 := by
        have e5 : fderiv ℝ F (z, t) (v, s) = 0 := e1
        rw [e3, map_add, map_smul, e4, zero_add, smul_eq_mul] at e5
        exact (mul_eq_zero.1 e5).resolve_right
          (fderiv_zero_one_ne_zero (hd _) (hF.regular _ hp.1) hp.2)
      subst hs
      by_contra hv
      refine h _ hp v (fun h => hv (by rw [h]; rfl)) ?_
      rw [fderiv_fderiv_level hF.contDiff]
      exact e2)
  rw [inf_principal_eq_bot]
  filter_upwards [h1.eventually_ne ⟨C, hC⟩ (c := 0)] with p hp' hp
  refine hp' (Prod.ext hp.1 ?_)
  have := hp.2
  rwa [fderiv_level (hd _)] at this

/-- **Perturbation to non-degenerate critical points.** -/
theorem exists_isMorse (hF : IsDefining B r ε F) : ∃ (G : ℂ × ℝ → ℝ) (r' ε' : ℝ),
    IsDefining B r' ε' G ∧ Isotopic (zeroSurface F) (zeroSurface G) ∧ IsMorse G := by
  have hd : Differentiable ℝ F := hF.contDiff.differentiable (by simp)
  obtain ⟨K, hK, hAK, hKO⟩ := exists_compact_between hF.isCompact_criticalSet isOpen_openCylinder
    hF.criticalSet_subset_openCylinder
  obtain ⟨χ, hχ1, hχ0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ, ℂ × ℝ) (n := ⊤)
    (isClosed_criticalSet hF.contDiff) hAK
  have hχ : ContDiff ℝ ∞ χ := χ.contMDiff.contDiff
  obtain ⟨N, hN, hAN, hN1⟩ := mem_nhdsSet_iff_exists.1 hχ1
  let P := (ℂ →L[ℝ] ℝ) × ℝ
  let G : P → ℂ × ℝ → ℝ := fun a p => F p + χ p * (a.1 p.1 + a.2)
  have hG : ContDiff ℝ ∞ fun x : P × (ℂ × ℝ) => G x.1 x.2 :=
    (hF.contDiff.comp contDiff_snd).add ((hχ.comp contDiff_snd).mul
      (((contDiff_fst.comp contDiff_fst).clm_apply (contDiff_fst.comp contDiff_snd)).add
        (contDiff_snd.comp contDiff_fst)))
  have hGa : ∀ a, ContDiff ℝ ∞ (G a) := fun a => hG.comp (contDiff_prodMk_right a)
  have hG0 : G 0 = F := funext fun p => by simp [G]
  have hGK : ∀ a, ∀ p ∉ K, G a p = F p := fun a p hp => by simp [G, hχ0 p hp]
  have hG' : Continuous fun x : P × (ℂ × ℝ) => fderiv ℝ (G x.1) x.2 :=
    (ContDiff.fderiv (n := 0) (m := ∞) (f := fun x : P × (ℂ × ℝ) => G x.1) (g := Prod.snd)
      (hG.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)) contDiff_snd
      (by simp)).continuous
  -- small parameters
  have J1 := eventually_forall_mem (x := (0 : P)) (K := K)
    (f := fun a p => (G a p, fderiv ℝ (G a) p)) (U := {0}ᶜ) (hG.continuous.prodMk hG') hK
    isOpen_compl_singleton fun p hp h => by
      rw [hG0] at h
      exact hF.regular p (Prod.mk.inj h).1 (Prod.mk.inj h).2
  have J2 := eventually_forall_mem (x := (0 : P)) (K := K \ N)
    (f := fun a p => (G a p, (fderiv ℝ (G a) p).comp (.inl ℝ ℂ ℝ))) (U := {0}ᶜ)
    (hG.continuous.prodMk (hG'.clm_comp continuous_const)) (hK.diff hN)
    isOpen_compl_singleton fun p hp h => by
      rw [hG0, ← fderiv_level (hd _)] at h
      exact hp.2 (hAN ⟨(Prod.mk.inj h).1, (Prod.mk.inj h).2⟩)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (J1.and J2)
  -- a regular value
  let M : ℂ × ℝ → P := fun p =>
    ((fderiv ℝ F p).comp (.inl ℝ ℂ ℝ), F p - (fderiv ℝ F p).comp (.inl ℝ ℂ ℝ) p.1)
  have hF1 : ContDiff ℝ ∞ fun p => (fderiv ℝ F p).comp (.inl ℝ ℂ ℝ) :=
    (hF.contDiff.fderiv_right (m := ∞) (by simp)).clm_comp contDiff_const
  have hM : ContDiff ℝ ∞ M := hF1.prodMk (hF.contDiff.sub (hF1.clm_apply contDiff_fst))
  have hfin : Module.finrank ℝ (ℂ × ℝ) = Module.finrank ℝ P := by
    rw [Module.finrank_prod, Module.finrank_prod, ← LinearMap.toContinuousLinearMap.finrank_eq]
    exact congrArg (· + _) (Subspace.dual_finrank_eq (K := ℝ) (V := ℂ)).symm
  let _ : MeasurableSpace P := borel P
  have _ : BorelSpace P := ⟨rfl⟩
  have hnull := FloerAnalysis.MorseSard.addHaar_image_not_surjective_fderiv_eq_zero
    (Measure.addHaar : Measure P) le_rfl (by omega) isOpen_univ
    (hM.of_le (m := 1) (by simp)).contDiffOn
  obtain ⟨b, hb, hbδ⟩ := (interior_eq_empty_iff_dense_compl.1
    (Measure.interior_eq_empty_of_null hnull)).exists_mem_open isOpen_ball ⟨0, mem_ball_self hδ⟩
  have hreg : ∀ a ∈ ball (0 : P) δ, ∀ p, G a p = 0 → fderiv ℝ (G a) p ≠ 0 := fun a ha p hp h => by
    by_cases hpK : p ∈ K
    · exact (hball a ha).1 p hpK (Prod.ext hp h)
    · have e : G a =ᶠ[𝓝 p] F := by
        filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hpK] with q hq using hGK a q hq
      exact hF.regular p (e.eq_of_nhds.symm.trans hp) (e.fderiv_eq.symm.trans h)
  have hsmall : ∀ s ∈ Icc (0 : ℝ) 1, s • -b ∈ ball (0 : P) δ := fun s hs => by
    rw [mem_ball_zero_iff, norm_smul, norm_neg, Real.norm_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (norm_nonneg b) hs.2).trans_lt (mem_ball_zero_iff.1 hbδ)
  have hbδ' : -b ∈ ball (0 : P) δ := by simpa using hsmall 1 ⟨zero_le_one, le_rfl⟩
  obtain ⟨r', ε', hG1⟩ := hF.of_eq (hGa (-b)) (hreg _ hbδ') hK hKO (hGK _)
  refine ⟨G (-b), r', ε', hG1, ?_, ?_⟩
  · have := isotopic_zeroSurface (F := fun s => G (s • -b)) (hG.comp
      ((contDiff_fst.smul contDiff_const).prodMk contDiff_snd)) hK hKO
      (fun s _ p hp => by simp only [hGK _ p hp]) fun s hs => hreg _ (hsmall s hs)
    simpa only [zero_smul, one_smul, hG0] using this
  rintro ⟨z, t⟩ hp v hv h
  have hpK : (z, t) ∈ K := by
    by_contra hpK
    refine hpK (interior_subset (hAK ((mem_criticalSet_congr ?_).1 hp)))
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hpK] with q hq using hGK _ q hq
  have hpN : (z, t) ∈ N := by
    by_contra hpN
    refine (hball _ hbδ').2 _ ⟨hpK, hpN⟩ (Prod.ext hp.1 ?_)
    rw [← fderiv_level ((hGa _).differentiable (by simp) _)]
    exact hp.2
  -- near the critical point the change is linear
  let g : ℂ → ℂ →L[ℝ] ℝ := fun w => (fderiv ℝ F (w, t)).comp (.inl ℝ ℂ ℝ)
  have hlin : ∀ p ∈ N, G (-b) p = F p - (b.1 p.1 + b.2) := fun p hp => by
    change F p + χ p * (-b.1 p.1 + -b.2) = _
    rw [show χ p = 1 from hN1 hp]
    ring
  have hGN : ∀ w, (w, t) ∈ N → fderiv ℝ (fun u => G (-b) (u, t)) w = g w - b.1 := fun w hw => by
    have e : (fun u => G (-b) (u, t)) =ᶠ[𝓝 w] fun u => F (u, t) - (b.1 u + b.2) := by
      filter_upwards [(hN.preimage (Continuous.prodMk_left t)).mem_nhds hw] with u hu
        using hlin _ hu
    have h1 := (hd (w, t)).hasFDerivAt.comp w (hasFDerivAt_prodMk_left (𝕜 := ℝ) w t)
    exact e.fderiv_eq.trans (h1.sub (b.1.hasFDerivAt.add_const b.2)).fderiv
  have hg : HasFDerivAt g (fderiv ℝ g z) z :=
    ((hF1.comp (contDiff_prodMk_left t)).differentiable (by simp) z).hasFDerivAt
  have hgv : fderiv ℝ g z v = 0 := by
    have e : (fun w => fderiv ℝ (fun u => G (-b) (u, t)) w) =ᶠ[𝓝 z] fun w => g w - b.1 := by
      filter_upwards [(hN.preimage (Continuous.prodMk_left t)).mem_nhds hpN] with w hw
        using hGN w hw
    rw [e.fderiv_eq, fderiv_sub_const] at h
    exact h
  have hgz : g z = b.1 := by
    have := hp.2
    rwa [hGN z hpN, sub_eq_zero] at this
  have hMb : M (z, t) = b := Prod.ext hgz (by
    have e : F (z, t) - (b.1 z + b.2) = 0 := (hlin _ hpN).symm.trans hp.1
    change F (z, t) - g z z = b.2
    rw [hgz]
    linarith)
  have hsurj : Function.Surjective (fderiv ℝ M (z, t)) := by
    by_contra hs
    exact hb ⟨_, ⟨mem_univ _, hs⟩, hMb⟩
  have hinj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin
    (f := (fderiv ℝ M (z, t)).toLinearMap)).2 hsurj
  have h1 := (hM.differentiable (by simp) (z, t)).hasFDerivAt.comp z
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) z t)
  have h2 := hg.prodMk (((hd (z, t)).hasFDerivAt.comp z
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) z t)).sub (hg.clm_apply (hasFDerivAt_id z)))
  have h3 : fderiv ℝ M (z, t) (v, 0) = 0 := by
    refine (DFunLike.congr_fun (h1.unique h2) v).trans (Prod.ext hgv ?_)
    change fderiv ℝ F (z, t) (v, 0) - (fderiv ℝ F (z, t) (v, 0) + fderiv ℝ g z v z) = 0
    rw [hgv]
    simp
  exact hv (Prod.mk.inj (hinj (h3.trans (map_zero _).symm))).1

end IsDefining

end BarNatan.DiskCob3
