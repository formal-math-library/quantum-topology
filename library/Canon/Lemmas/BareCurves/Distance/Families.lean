/-
Smooth families of maps and of complex structures are Lipschitz in the parameter.
-/
import Canon.Lemmas.BareCurves.Distance.Distortion

/-!
# Smooth families are Lipschitz in the parameter

## Main results

* `BareCurves.exists_forall_norm_sub_le_mul`: for smooth functions.
* `BareCurves.exists_forall_norm_apply_sub_le`: for smooth families of complex structures.
-/

open Filter Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup E]
  [NormedSpace ℝ E] {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

/-- A smooth function of a parameter and a point is Lipschitz in the parameter. -/
theorem exists_forall_norm_sub_le_mul {G : P × S → E} {z₀ : P} {p₀ : S}
    (hG : ContMDiffAt (𝓘(ℝ, P).prod (𝓡∂ 2)) 𝓘(ℝ, E) 1 G (z₀, p₀)) :
    ∃ C ≥ (0 : ℝ), ∃ N ∈ 𝓝 z₀, ∃ D ∈ 𝓝 p₀, ∀ z ∈ N, ∀ z' ∈ N, ∀ p ∈ D,
      ‖G (z, p) - G (z', p)‖ ≤ C * ‖z - z'‖ := by
  set I := 𝓘(ℝ, P).prod (𝓡∂ 2)
  obtain ⟨K, t, ht, hK⟩ := (contMDiffAt_iff.1 hG).2.exists_lipschitzOnWith
    (ModelWithCorners.convex_range (I := I))
  have h1 : {q | q ∈ (extChartAt I (z₀, p₀)).source ∧ extChartAt I (z₀, p₀) q ∈ t} ∈
      𝓝 (z₀, p₀) := by
    rw [← map_extChartAt_nhds] at ht
    exact inter_mem (extChartAt_source_mem_nhds (z₀, p₀)) ht
  obtain ⟨N, hN, D, hD, h2⟩ := mem_nhds_prod_iff.1 h1
  refine ⟨K, K.2, N, hN, D, hD, fun z hz z' hz' p hp => ?_⟩
  have h3 := h2 (mk_mem_prod hz hp)
  have h4 := h2 (mk_mem_prod hz' hp)
  have h5 := hK.dist_le_mul _ h3.2 _ h4.2
  simp only [Function.comp_apply, (extChartAt I (z₀, p₀)).left_inv h3.1,
    (extChartAt I (z₀, p₀)).left_inv h4.1] at h5
  rw [← dist_eq_norm, ← dist_eq_norm]
  refine h5.trans_eq ?_
  congr 1
  simp [I, Prod.dist_eq, chartAt_self_eq]

/-- Complex structures that depend smoothly on a parameter, in the coordinates near a point. -/
theorem exists_forall_norm_apply_sub_le [IsManifold (𝓡∂ 2) ∞ S]
    {j : P → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)} {z₀ : P} {O : Set P}
    (hO : IsOpen O) (hz₀ : z₀ ∈ O)
    (hj : ContMDiffOn (𝓘(ℝ, P).prod (𝓡∂ 2).tangent) (𝓡∂ 2).tangent ∞
      (fun x : P × TangentBundle (𝓡∂ 2) S =>
        (⟨x.2.1, j x.1 x.2.1 x.2.2⟩ : TangentBundle (𝓡∂ 2) S)) (O ×ˢ univ)) (p₀ : S) :
    ∃ C ≥ (0 : ℝ), ∃ N ∈ 𝓝 z₀, ∃ D ∈ 𝓝 p₀, ∀ z ∈ N, ∀ z' ∈ N, ∀ p ∈ D,
      ∀ B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2), Function.Injective B →
        (∀ b, B (j z p b) = turn (B b)) →
          ∀ b, ‖B (j z' p b) - B (j z p b)‖ ≤ C * ‖z - z'‖ * ‖B b‖ := by
  set e := trivializationAt (EuclideanSpace ℝ (Fin 2)) (TangentSpace (𝓡∂ 2)) p₀
  have hp₀ : p₀ ∈ e.baseSet := mem_baseSet_trivializationAt _ _ p₀
  let a (k : Fin 2) : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single k 1
  let G (k : Fin 2) (x : P × S) : EuclideanSpace ℝ (Fin 2) :=
    (e ⟨x.2, j x.1 x.2 (e.symmL ℝ x.2 (a k))⟩).2
  have hG (k : Fin 2) : ContMDiffAt (𝓘(ℝ, P).prod (𝓡∂ 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ (G k)
      (z₀, p₀) := by
    have h1 : ContMDiffAt (𝓘(ℝ, P).prod (𝓡∂ 2)) (𝓡∂ 2).tangent ∞
        (fun x : P × S => (⟨x.2, e.symmL ℝ x.2 (a k)⟩ : TangentBundle (𝓡∂ 2) S)) (z₀, p₀) := by
      refine Bundle.contMDiffAt_totalSpace.2 ⟨contMDiffAt_snd, ?_⟩
      refine contMDiffAt_const (c := a k) |>.congr_of_eventuallyEq ?_
      filter_upwards [continuousAt_snd.preimage_mem_nhds (e.open_baseSet.mem_nhds hp₀)] with x hx
      rw [← e.continuousLinearMapAt_apply_of_mem ℝ hx]
      exact e.continuousLinearMapAt_symmL hx (a k)
    have h2 := (hj.contMDiffAt ((hO.prod isOpen_univ).mem_nhds
      (mk_mem_prod hz₀ (mem_univ (⟨p₀, e.symmL ℝ p₀ (a k)⟩ : TangentBundle (𝓡∂ 2) S))))).comp
        (z₀, p₀) (contMDiffAt_fst.prodMk h1)
    exact (Bundle.contMDiffAt_totalSpace.1 h2).2
  choose C hC N hN D hD hGC using fun k => exists_forall_norm_sub_le_mul
    ((hG k).of_le (by exact_mod_cast le_top))
  have hM (k : Fin 2) : ∀ᶠ x in 𝓝 (z₀, p₀), ‖G k x‖ ≤ ‖G k (z₀, p₀)‖ + 1 :=
    ((hG k).continuousAt.norm.eventually_lt continuousAt_const (lt_add_one _)).mono fun _ h => h.le
  obtain ⟨N', hN', D', hD', hM'⟩ := mem_nhds_prod_iff.1 (eventually_all.2 hM)
  set M := ∑ k, (‖G k (z₀, p₀)‖ + 1)
  have hM0 : 0 ≤ M := by positivity
  refine ⟨(1 + M) * ∑ k, C k, mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => hC k),
    N' ∩ ⋂ k, N k, inter_mem hN' (iInter_mem.2 hN), D' ∩ (⋂ k, D k) ∩ e.baseSet,
    inter_mem (inter_mem hD' (iInter_mem.2 hD)) (e.open_baseSet.mem_nhds hp₀),
    fun z hz z' hz' p hp B hB hBj b => ?_⟩
  let T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := e.continuousLinearMapAt ℝ p
  let T' : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := e.symmL ℝ p
  have hT (x) : T (T' x) = x := e.continuousLinearMapAt_symmL hp.2 x
  have hT' (x) : T' (T x) = x := e.symmL_continuousLinearMapAt hp.2 x
  have hJ (z : P) (x : EuclideanSpace ℝ (Fin 2)) : T (j z p (T' x)) = ∑ k, x k • G k (z, p) := by
    have hx : x = ∑ k, x k • a k := by
      ext k
      fin_cases k <;> simp [a]
    conv_lhs => rw [hx]
    simp only [map_sum, map_smul]
    exact Finset.sum_congr rfl fun k _ => congrArg (x k • ·)
      (e.continuousLinearMapAt_apply_of_mem ℝ hp.2 _)
  have hx (x : EuclideanSpace ℝ (Fin 2)) (k : Fin 2) : |x k| ≤ ‖x‖ := by
    rw [← Real.norm_eq_abs]
    exact PiLp.norm_apply_le x k
  refine (norm_apply_sub_apply_le hB hBj hT hT' hM0 (c := (∑ k, C k) * ‖z - z'‖) (fun x => ?_)
    (fun x => ?_) b).trans_eq (by ring)
  · rw [hJ]
    simp only [M, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_smul, mul_comm]
    exact mul_le_mul (hM' (mk_mem_prod hz.1 hp.1.1) k) (hx x k) (norm_nonneg _) (by positivity)
  · rw [hJ, hJ, ← Finset.sum_sub_distrib, Finset.sum_mul, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [← smul_sub, norm_smul, mul_comm, norm_sub_rev]
    have h3 := hGC k z (mem_iInter.1 hz.2 k) z' (mem_iInter.1 hz'.2 k) p (mem_iInter.1 hp.1.2 k)
    exact mul_le_mul h3 (hx x k) (norm_nonneg _) ((norm_nonneg _).trans h3)

end BareCurves
