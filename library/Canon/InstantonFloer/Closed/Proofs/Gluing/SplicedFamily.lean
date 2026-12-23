/-
The spliced paths of one broken solution as a family in the length.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.SplicedPaths
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.EndPathSpeed
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.GluedPhase
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.HalfLines

/-!
# The spliced paths of a broken solution

The trajectory and the solution of a broken solution, spliced at each length in the time of the
solution, are paths between the outer representatives which are bounded and Lipschitz in the
length, uniformly in time and space, and are continuous functions of time and space.

* `FarTopology.InstantonClosed.exists_splicedFamily_before`,
  `FarTopology.InstantonClosed.exists_splicedFamily_after`: the families.
-/

open scoped Manifold ContDiff Quaternion
open Set InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  [CompactSpace M]

/-- Pieces with ends spliced and read from a moving time are bounded and Lipschitz in the
length, and make continuous functions. -/
theorem exists_splicedFamily {α β γ δ η : Form M} (hα : IsConnection α) (hβ : IsConnection β)
    (hγ : IsConnection γ) (hδ : IsConnection δ) (hη : IsConnection η) {L L' : ℝ → Form M}
    (hL : IsEndPath e α β L) (hL' : IsEndPath e γ δ L') (σ : ℝ) :
    ∃ (P₀ : ℝ → C(ℝ × M, Fin 3 → ℍ[ℝ])) (L₀ : ℝ), 0 ≤ L₀ ∧
      (∀ T t i x, P₀ T (t, x) i = preglue η L L' T (t + σ * T) i x) ∧
      (∀ T t i x, ‖preglue η L L' T (t + σ * T) i x‖ ≤ L₀) ∧
      (∀ T T' t i x, ‖preglue η L L' T (t + σ * T) i x - preglue η L L' T' (t + σ * T') i x‖ ≤
        L₀ * |T - T'|) ∧
      ∀ T Δ z, ‖P₀ (T + Δ) z - P₀ T z‖ ≤ L₀ * |Δ| := by
  have hcont : ∀ T : ℝ, Continuous fun p : ℝ × M => fun i =>
      preglue η L L' T (p.1 + σ * T) i p.2 := fun T => continuous_pi fun i => by
    have hb := (hη i).1.continuous.comp (continuous_snd (X := ℝ) (Y := M))
    have hχ := contDiff_spliceCutOff.continuous.comp
      ((continuous_fst (X := ℝ) (Y := M)).add (continuous_const (y := σ * T)))
    have h1 := (hL.2.1 i).continuous.comp (((continuous_fst (X := ℝ) (Y := M)).add
      (continuous_const (y := σ * T + T))).prodMk continuous_snd)
    have h2 := (hL'.2.1 i).continuous.comp (((continuous_fst (X := ℝ) (Y := M)).add
      (continuous_const (y := σ * T - T))).prodMk continuous_snd)
    refine (hb.add ((hχ.smul (h1.sub hb)).add
      (((continuous_const (y := (1 : ℝ))).sub hχ).smul (h2.sub hb)))).congr fun p => ?_
    simp [preglue, add_assoc, add_sub_assoc]
  obtain ⟨K, hK0, hK⟩ := exists_bound_isEndPath hL hα hβ
  obtain ⟨K', hK0', hK'⟩ := exists_bound_isEndPath hL' hγ hδ
  obtain ⟨R, hR0, hR⟩ := hη.exists_norm_le
  set P₀ : ℝ → C(ℝ × M, Fin 3 → ℍ[ℝ]) := fun T => ⟨_, hcont T⟩
  obtain ⟨L₁, hL₁, hlip⟩ := exists_norm_spliced_sub_le (P := P₀) (A := L) (A' := L') (β := η) σ
    (K := K + K' + R) (fun T t a x => rfl)
    (fun s a x => (norm_sub_le _ _).trans (by linarith [(hK s a x).1, hR a x]))
    (fun s a x => (norm_sub_le _ _).trans (by linarith [(hK' s a x).1, hR a x]))
    (fun s r a x => ((hK s a x).2 r).trans
      (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)))
    (fun s r a x => ((hK' s a x).2 r).trans
      (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)))
  refine ⟨P₀, max L₁ (K + K' + R + (K + K' + R + R)), hL₁.trans (le_max_left _ _),
    fun _ _ _ _ => rfl, fun T t i x => ?_, fun T T' t i x => ?_, fun T Δ z =>
      (hlip T Δ z).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))⟩
  · refine le_trans ?_ (le_max_right _ _)
    obtain ⟨h0, h1⟩ := spliceCutOff_mem (t + σ * T)
    have e1 := (hK (t + σ * T + T) i x).1
    have e2 := (hK' (t + σ * T - T) i x).1
    simp only [preglue, Pi.add_apply, Pi.smul_apply, Pi.sub_apply]
    refine (norm_add_le _ _).trans (add_le_add (le_trans (hR i x) (by linarith)) ?_)
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h0,
      abs_of_nonneg (sub_nonneg.2 h1)]
    have e3 := norm_sub_le (L (t + σ * T + T) i x) (η i x)
    have e4 := norm_sub_le (L' (t + σ * T - T) i x) (η i x)
    nlinarith [hR i x]
  · have h := hlip T' (T - T') (t, x)
    rw [add_sub_cancel] at h
    exact ((norm_le_pi_norm _ i).trans h).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))

variable [MeasurableSpace M] [BorelSpace M] [T2Space M] {e' : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}
  {H : Homotopy P π P' π'} {d : OrientationData P π} {d' : OrientationData P' π'}
  {a : IrreducibleCriticalClass P π} {c : IrreducibleCriticalClass P' π'}

/-- **The spliced paths before.** -/
theorem exists_splicedFamily_before (p : brokenBefore H d d' a c) {A : ℝ → Form M}
    {h : M → ℍ[ℝ]} (hA : (A, h) ∈ indexOneTrajectories d a p.1.1) :
    ∃ (g₀ : M → ℍ[ℝ]) (P₀ : ℝ → C(ℝ × M, Fin 3 → ℍ[ℝ])) (L₀ : ℝ), g₀ ∈ gaugeGroup M ∧ 0 ≤ L₀ ∧
      (∀ T t i x, P₀ T (t, x) i = preglue (gaugeTransform e h (d.rep p.1.1)) A
        (fun s => gaugeTransform (H.frame s) h (p.1.2.2 s)) T (t + T) i x) ∧
      (∀ T, IsEndPath e (d.rep a) (gaugeTransform e' g₀ (d'.rep c))
        fun t => preglue (gaugeTransform e h (d.rep p.1.1)) A
          (fun s => gaugeTransform (H.frame s) h (p.1.2.2 s)) T (t + T)) ∧
      (∀ T t i x, ‖P₀ T (t, x) i‖ ≤ L₀) ∧
      (∀ T T' t i x, ‖P₀ T (t, x) i - P₀ T' (t, x) i‖ ≤ L₀ * |T - T'|) ∧
      ∀ T Δ z, ‖P₀ (T + Δ) z - P₀ T z‖ ≤ L₀ * |Δ| := by
  obtain ⟨-, ⟨⟨A', k₀⟩, hk, hA'⟩⟩ := p.2
  have hb := isConnection_rep d p.1.1
  have hη := isConnection_gaugeTransform e hA.1 hb
  have hc := isConnection_rep d' c
  have hq : H.IsFlowLine (d.rep p.1.1) (gaugeTransform e' k₀ (d'.rep c)) p.1.2.2 := by
    rw [← hA']; exact hk.2.1
  have hL₂ := homotopy_isFlowLine_gaugeTransform H hA.1 hb
    (isConnection_gaugeTransform e' hk.1 hc) hq
  rw [← gaugeTransform_mul e' hk.1 hA.1] at hL₂
  have hg₀ := mul_mem_gaugeGroup hk.1 hA.1
  have hend := isConnection_gaugeTransform e' hg₀ hc
  obtain ⟨P₀, L₀, hL₀, hP, hsz, hlip, hP'⟩ := exists_splicedFamily (e := e)
    (isConnection_rep d a) hη hη hend hη (isEndPath_of_isFlowLine hA.2.1)
    (L' := fun s => gaugeTransform (H.frame s) h (p.1.2.2 s))
    ⟨hL₂.1, hL₂.2.1, hL₂.2.2.2.1, hL₂.2.2.2.2⟩ 1
  simp only [one_mul] at hP hsz hlip
  exact ⟨_, P₀, L₀, hg₀, hL₀, hP, fun T => isEndPath_leftPreglue H hA.2.1 hL₂
    (isConnection_rep d a) hend hη T, fun T t i x => hP T t i x ▸ hsz T t i x,
    fun T T' t i x => hP T t i x ▸ hP T' t i x ▸ hlip T T' t i x, hP'⟩

/-- **The spliced paths after.** -/
theorem exists_splicedFamily_after (p : brokenAfter H d d' a c) {A : ℝ → Form M}
    {h k₀ : M → ℍ[ℝ]} (hA : (A, h) ∈ indexOneTrajectories d' p.1.1 c)
    (hk₀ : (p.1.2.1, k₀) ∈ H.indexZeroSolutions d d' a p.1.1) :
    ∃ (g₀ : M → ℍ[ℝ]) (P₀ : ℝ → C(ℝ × M, Fin 3 → ℍ[ℝ])) (L₀ : ℝ), g₀ ∈ gaugeGroup M ∧ 0 ≤ L₀ ∧
      (∀ T t i x, P₀ T (t, x) i = preglue (gaugeTransform e' k₀ (d'.rep p.1.1)) p.1.2.1
        (fun s => gaugeTransform e' k₀ (A s)) T (t - T) i x) ∧
      (∀ T, IsEndPath e (d.rep a) (gaugeTransform e' g₀ (d'.rep c))
        fun t => preglue (gaugeTransform e' k₀ (d'.rep p.1.1)) p.1.2.1
          (fun s => gaugeTransform e' k₀ (A s)) T (t - T)) ∧
      (∀ T t i x, ‖P₀ T (t, x) i‖ ≤ L₀) ∧
      (∀ T T' t i x, ‖P₀ T (t, x) i - P₀ T' (t, x) i‖ ≤ L₀ * |T - T'|) ∧
      ∀ T Δ z, ‖P₀ (T + Δ) z - P₀ T z‖ ≤ L₀ * |Δ| := by
  have hb := isConnection_rep d' p.1.1
  have hη := isConnection_gaugeTransform e' hk₀.1 hb
  have hc := isConnection_rep d' c
  have hA₂ := isFlowLine_gaugeTransform hk₀.1 hb (isConnection_gaugeTransform e' hA.1 hc) hA.2.1
  rw [← gaugeTransform_mul e' hA.1 hk₀.1] at hA₂
  have hg₀ := mul_mem_gaugeGroup hA.1 hk₀.1
  have hend := isConnection_gaugeTransform e' hg₀ hc
  obtain ⟨P₀, L₀, hL₀, hP, hsz, hlip, hP'⟩ := exists_splicedFamily (e := e)
    (isConnection_rep d a) hη hη hend hη (L := p.1.2.1)
    ⟨hk₀.2.1.1, hk₀.2.1.2.1, hk₀.2.1.2.2.2.1, hk₀.2.1.2.2.2.2⟩
    (L' := fun s => gaugeTransform e' k₀ (A s))
    ⟨hA₂.1, hA₂.2.1, isExpSmall_frame e hA₂.2.1 hη hA₂.2.2.2.1,
      isExpSmall_frame e hA₂.2.1 hend hA₂.2.2.2.2⟩ (-1)
  simp only [neg_one_mul, ← sub_eq_add_neg] at hP hsz hlip
  exact ⟨_, P₀, L₀, hg₀, hL₀, hP, fun T => isEndPath_rightPreglue H hk₀.2.1 hA₂
    (isConnection_rep d a) hend hη T, fun T t i x => hP T t i x ▸ hsz T t i x,
    fun T T' t i x => hP T t i x ▸ hP T' t i x ▸ hlip T T' t i x, hP'⟩

end FarTopology.InstantonClosed

end
