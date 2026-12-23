import Canon.CobordismProgram.CobordismCategory.Proofs.Topological.FibreCalculus
import Canon.CobordismProgram.CobordismCategory.Proofs.Topological.Level

/-!
# Displacements onto a neighbouring level set

In a family of regular level sets the points of one level set are displaced in normal directions
onto the near ones, by the implicit function theorem with a continuous parameter.

## Main results

* `FurtherTheorems.TopologicalCobordism.exists_displacement`
-/

open Set Filter Function Canon.Bordism AngularForm ContinuousLinearMap
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace FurtherTheorems.TopologicalCobordism

variable {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {P : Type*} [TopologicalSpace P] {f : V × P → W} {O : Set (V × P)}

/-- **Displacements.** Near a point of a family of regular level sets the points of one level set
are displaced in normal directions onto the near level sets, in exactly one way and smoothly along
the fibres. -/
theorem exists_displacement (hO : IsOpen O) (hf : IsSmoothAlongFibres f O)
    (hs : ∀ q ∈ O, Surjective (fibreDeriv f q)) {p : V × P} (hp : p ∈ O) (h₀ : f p = 0) :
    ∃ (N : Set (V × P)) (F : V × P → V) (B : Set V), IsOpen N ∧ p ∈ N ∧ IsOpen B ∧ p.1 ∈ B ∧
      F p = p.1 ∧ IsSmoothAlongFibres F N ∧
      (∀ q ∈ N, (q.1, p.2) ∈ O ∧ (F q, q.2) ∈ O ∧ f (F q, q.2) = 0 ∧
        F q - q.1 ∈ (fibreDeriv f (q.1, p.2)).kerᗮ) ∧
      ∀ q ∈ N, ∀ e ∈ B, (e, q.2) ∈ O → f (e, q.2) = 0 →
        e - q.1 ∈ (fibreDeriv f (q.1, p.2)).kerᗮ → e = F q := by
  obtain ⟨w₀, s₀⟩ := p
  let g : V → W := fun e ↦ f (e, s₀)
  let O₀ : Set V := {e | (e, s₀) ∈ O}
  have hO₀ : IsOpen O₀ := hO.preimage (Continuous.prodMk_left s₀)
  have hg : ContDiffOn ℝ ∞ g O₀ := fun e he ↦ (hf.1 (e, s₀) he).contDiffWithinAt
  have hfg : ∀ w, fibreDeriv f (w, s₀) = fderiv ℝ g w := fun _ ↦ rfl
  have hgs : ∀ w ∈ O₀, Surjective (fderiv ℝ g w) := fun w hw ↦ hs (w, s₀) hw
  have hsh := contDiffOn_shift hO₀ hg
  let U₁ : Set ((W × V) × P) := Prod.fst ⁻¹' (Prod.snd ⁻¹' O₀)
  have hU₁ : IsOpen U₁ := (hO₀.preimage continuous_snd).preimage continuous_fst
  have hsh₁ : IsSmoothAlongFibres (fun q : (W × V) × P ↦ shift g q.1) U₁ :=
    isSmoothAlongFibres_of_contDiffOn (hO₀.preimage continuous_snd) hsh
  let U₀ : Set ((W × V) × P) := U₁ ∩ (fun q ↦ (shift g q.1, q.2)) ⁻¹' O
  have hU₀ : IsOpen U₀ := ContinuousOn.isOpen_inter_preimage
    ((hsh.continuousOn.comp continuous_fst.continuousOn fun _ h ↦ h).prodMk
      continuous_snd.continuousOn) hU₁ hO
  let H : (W × V) × P → W := fun q ↦ f (shift g q.1, q.2)
  have hH : IsSmoothAlongFibres H U₀ := isSmoothAlongFibres_comp hf
    (isSmoothAlongFibres_mono hsh₁ inter_subset_left) fun q hq ↦ hq.2
  have hp₀ : w₀ ∈ O₀ := hp
  have hshift₀ : ∀ w, shift g (0, w) = w := fun w ↦ by simp [shift]
  have hq₀ : (((0 : W), w₀), s₀) ∈ U₀ :=
    ⟨hp, show (shift g (0, w₀), s₀) ∈ O by rw [hshift₀]; exact hp⟩
  set A := fderiv ℝ g w₀
  have hA : adjointCLM A ∈ immersive := adjointCLM_mem_immersive (hgs w₀ hp)
  obtain ⟨T, hT⟩ : ∃ T : W ≃L[ℝ] W, (T : W →L[ℝ] W) = A.comp (adjointCLM A) := by
    have hi : Injective (A.comp (adjointCLM A)) := (injective_iff_map_eq_zero _).2 fun c hc ↦ by
      have h : adjointCLM A c = 0 :=
        inner_self_eq_zero (𝕜 := ℝ).1 (adjointCLM_mem_orthogonal c _ hc)
      exact injective_of_mem_immersive hA (h.trans (map_zero _).symm)
    exact ⟨(LinearEquiv.ofInjectiveEndo (A.comp (adjointCLM A)).toLinearMap
      hi).toContinuousLinearEquiv, ContinuousLinearMap.ext fun _ ↦ rfl⟩
  have hTd : (T : W →L[ℝ] W) =
      CobordismGeneral.FramedFunctions.firstDeriv H (((0 : W), w₀), s₀) := by
    have h₁ : HasFDerivAt g A (w₀ + adjointCLM A 0) := by
      rw [map_zero, add_zero]
      exact ((hg.contDiffAt (hO₀.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
    have h₂ := h₁.comp (0 : W) ((adjointCLM A).hasFDerivAt.const_add w₀)
    have h₃ : HasFDerivAt (fun q : W × V ↦ H (q, s₀)) (fibreDeriv H ((0, w₀), s₀)) (0, w₀) :=
      ((hH.1 _ hq₀).differentiableAt (by simp)).hasFDerivAt
    have h₄ := HasFDerivAt.comp (g := fun q : W × V ↦ H (q, s₀)) (f := fun c : W ↦ (c, w₀)) (0 : W)
      h₃ (hasFDerivAt_prodMk_left (𝕜 := ℝ) (0 : W) w₀)
    exact hT.trans (h₂.unique h₄)
  obtain ⟨C, N, η, hC, hN, hC₀, hN₀, hη₀, hη, hηC, hCN, hiff⟩ :=
    CobordismGeneral.FramedFunctions.exists_implicitGraph hU₀ hH (y₀ := 0) (v₀ := (w₀, s₀)) hq₀
      (show f (shift g (0, w₀), s₀) = 0 by rw [hshift₀]; exact h₀) T hTd
  -- the coefficients of near points are small
  have hev : (fun q : V × V ↦ coeff g q.1 q.2) ⁻¹' C ∈ 𝓝 (w₀, w₀) :=
    (continuous_fst.continuousAt.tendsto.comp
      (tendsto_coeff hO₀ hg hp₀ (hgs _ hp₀))) (hC.mem_nhds hC₀)
  obtain ⟨u, v, hu, hwu, hv, hwv, huv⟩ := mem_nhds_prod_iff'.1 hev
  have hNO : ∀ q ∈ N, q.1 ∈ O₀ := fun q hq ↦ (hCN 0 hC₀ q hq).1.1
  refine ⟨N ∩ Prod.fst ⁻¹' u, fun q ↦ shift g (η q, q.1), v, hN.inter (hu.preimage continuous_fst),
    ⟨hN₀, hwu⟩, hv, hwv, ?_, ?_, fun q hq ↦ ?_, fun q hq e he heO hfe hn ↦ ?_⟩
  · show shift g (η (w₀, s₀), w₀) = w₀
    rw [hη₀, hshift₀]
  · exact isSmoothAlongFibres_comp (f := fun q : (W × V) × P ↦ shift g q.1) hsh₁
      (isSmoothAlongFibres_pair (isSmoothAlongFibres_mono hη inter_subset_left)
        (isSmoothAlongFibres_fst _)) fun q hq ↦ hNO q hq.1
  · have h₁ := (hCN (η q) (hηC hq.1) q hq.1).1
    refine ⟨h₁.1, h₁.2, (hiff (η q) (hηC hq.1) q hq.1).2 rfl, ?_⟩
    show q.1 + adjointCLM (fderiv ℝ g q.1) (η q) - q.1 ∈ _
    rw [add_sub_cancel_left]
    exact adjointCLM_mem_orthogonal _
  · have hm : (q.1, e) ∈ u ×ˢ v := ⟨hq.2, he⟩
    rw [hfg] at hn
    have h₁ : shift g (coeff g q.1 e, q.1) = e := shift_coeff (hgs _ (hNO q hq.1)) hn
    have hc : coeff g q.1 e ∈ C := by simpa only [mem_preimage] using huv hm
    have h₂ := (hiff (coeff g q.1 e) hc q hq.1).1 (by
      show f (shift g (coeff g q.1 e, q.1), q.2) = 0
      rw [h₁, hfe])
    show e = shift g (η q, q.1)
    rw [← h₂, h₁]

end FurtherTheorems.TopologicalCobordism
