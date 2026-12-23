/-
Functions and twisted forms on the tube over the disc of a collar.
-/
import Canon.InstantonFloer.Closed.Proofs.Casson.CollarTransport
import Canon.InstantonFloer.Closed.Proofs.Casson.DiscPeriod
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.PrescribedPeriods
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.WallStep
import Canon.Lemmas.Manifold.EmbeddedPushforward

/-!
# The tube over a disc

Real functions of height and disc with compact support are smooth functions on the manifold,
supported in the tube.  A real one-form in coordinates times a parallel function has as curl its
exterior derivative times that function, and a two-form which is a parallel function times a
density of the disc, constant in height, has no divergence.

## Main definitions

* `FarTopology.InstantonClosed.Casson.CollarLayers.tubeFun`: functions of height and disc.

## Main results

* `FarTopology.InstantonClosed.Casson.fderiv_comp_parallel`: parallel functions in coordinates.
* `FarTopology.InstantonClosed.Casson.layerLinearCurvature_parallel`: the curl.
* `FarTopology.InstantonClosed.Casson.covAdjoint_eq_zero_of_parallel`: the divergence.
-/

open InstantonFloer.Closed Set Filter Metric
open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed.Casson

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

section Coordinates

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {φ : P → M}

/-- The derivative along a map is that along the frame against the coefficients. -/
theorem fderiv_comp_eq_sum {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : M → G}
    (hφ : ContMDiff 𝓘(ℝ, P) (𝓡 3) ∞ φ) {t : P}
    (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, G) f (φ t)) (u : P) :
    fderiv ℝ (fun s => f (φ s)) t u =
      ∑ a, layerCoeff e φ t u a • Manifold.frameDeriv e.toFun a f (φ t) := by
  have h1 := mfderiv_comp t hf ((hφ t).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at h1
  refine (congrFun (congrArg DFunLike.coe h1) u).trans ?_
  set w := mfderiv 𝓘(ℝ, P) (𝓡 3) φ t u with hw
  change mfderiv (𝓡 3) 𝓘(ℝ, G) f (φ t) w = _
  conv_lhs =>
    rw [show w = ∑ a, e.isFrame.coeff a (φ t) w • e.toFun a (φ t) from
      (Module.Basis.sum_repr (e.isFrame.toBasisAt (mem_univ (φ t))) w).symm.trans
        (Finset.sum_congr rfl fun a _ => by
          rw [e.isFrame.toBasisAt_coe]
          exact congrArg (· • e.toFun a (φ t))
            (e.isFrame.coeff_apply_of_mem (mem_univ (φ t)) (fun _ => w) a).symm), map_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [map_smul]; rfl

variable {A : Form M} {γ : M → ℍ[ℝ]}

/-- **A parallel function in coordinates** moves by the bracket with the pulled back connection. -/
theorem fderiv_comp_parallel (hφ : ContMDiff 𝓘(ℝ, P) (𝓡 3) ∞ φ) {t : P}
    (hγ : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) γ (φ t))
    (hpar : ∀ a, covDeriv e A γ a (φ t) = 0) (u : P) :
    fderiv ℝ (fun s => γ (φ s)) t u = -⁅layerPullback e φ A t u, γ (φ t)⁆ := by
  rw [fderiv_comp_eq_sum (e := e) hφ hγ]
  simp only [layerPullback, Ring.lie_def, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc,
    mul_smul_comm, ← Finset.sum_sub_distrib, ← smul_sub, ← Finset.sum_neg_distrib, ← smul_neg]
  refine Finset.sum_congr rfl fun a _ => congrArg _ ?_
  have h := hpar a
  simp only [covDeriv, Ring.lie_def] at h
  exact eq_neg_of_add_eq_zero_left h

/-- **The curl of a real form times a parallel function**: the exterior derivative of the form
times the function. -/
theorem layerLinearCurvature_parallel [FiniteDimensional ℝ P] {b : Form M}
    (hφ : ContMDiff 𝓘(ℝ, P) (𝓡 3) ∞ φ) {t : P} {m : P → P → ℝ}
    (hγ : ∀ᶠ x in 𝓝 (φ t), MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) γ x)
    (hpar : ∀ a, covDeriv e A γ a (φ t) = 0)
    (hb : ∀ᶠ s in 𝓝 t, ∀ u, layerPullback e φ b s u = m s u • γ (φ s))
    {v w : P} (hmv : DifferentiableAt ℝ (fun s => m s v) t)
    (hmw : DifferentiableAt ℝ (fun s => m s w) t) :
    layerLinearCurvature e φ A b t v w =
      (fderiv ℝ (fun s => m s w) t v - fderiv ℝ (fun s => m s v) t w) • γ (φ t) := by
  have hγd : DifferentiableAt ℝ (fun s => γ (φ s)) t :=
    mdifferentiableAt_iff_differentiableAt.1
      (hγ.self_of_nhds.comp t ((hφ t).mdifferentiableAt (by simp)))
  have hd : ∀ x, DifferentiableAt ℝ (fun s => m s x) t → ∀ u,
      fderiv ℝ (fun s => layerPullback e φ b s x) t u = fderiv ℝ (fun s => m s x) t u • γ (φ t) +
        m t x • -⁅layerPullback e φ A t u, γ (φ t)⁆ := fun x hx u => by
    have he : (fun s => layerPullback e φ b s x) =ᶠ[𝓝 t] fun s => m s x • γ (φ s) :=
      hb.mono fun s hs => hs x
    rw [he.fderiv_eq, fderiv_fun_smul hx hγd,
      ← fderiv_comp_parallel hφ hγ.self_of_nhds hpar]
    simp [add_comm]
  simp only [layerLinearCurvature, hd w hmw, hd v hmv, hb.self_of_nhds v, hb.self_of_nhds w,
    Ring.lie_def, smul_neg, mul_smul_comm, smul_mul_assoc, smul_sub, sub_smul]
  abel

end Coordinates

section Divergence

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {φ : ℝ × E2 → M} {A b : Form M} {η : M → ℍ[ℝ]}

/-- **A density of the disc times a parallel function has no divergence.** -/
theorem covAdjoint_eq_zero_of_parallel {t : ℝ × E2} (hφ : ContMDiff 𝓘(ℝ, ℝ × E2) (𝓡 3) ∞ φ)
    (hA : IsConnection A) (hb : ∀ a, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (b a))
    (hre : (covAdjoint e A b (φ t)).re = 0) (hJ : layerJacobian e φ t ≠ 0)
    {N : Set M} (hN : IsOpen N) (htN : φ t ∈ N) {k : M → unitary ℍ[ℝ]}
    (hk : IsUnitGauge e A N k) (hη : IsPrimitiveOn e A 0 N η) {χ : E2 → ℝ}
    (hχ : DifferentiableAt ℝ χ t.2)
    (h12 : ∀ᶠ s in 𝓝 t,
      ∑ a, layerMinor e φ s (layerVec 1) (layerVec 2) a • b a (φ s) = χ s.2 • η (φ s))
    (h01 : ∀ᶠ s in 𝓝 t, ∑ a, layerMinor e φ s (layerVec 0) (layerVec 1) a • b a (φ s) = 0)
    (h02 : ∀ᶠ s in 𝓝 t, ∑ a, layerMinor e φ s (layerVec 0) (layerVec 2) a • b a (φ s) = 0) :
    covAdjoint e A b (φ t) = 0 := by
  set δ := covAdjoint e A b (φ t)
  -- a parallel function through the value
  set γ₀ : M → ℍ[ℝ] := fun y => transportVector (k y) (transportVector (k (φ t))⁻¹ δ)
  have hγ₀ := isPrimitiveOn_transportVector hN hk
    (re_transportVector (k (φ t))⁻¹ hre)
  obtain ⟨γ, hγ, -, hev⟩ := exists_imaginary_eventuallyEq hN
    (fun y hy => (hγ₀ y hy).1) (fun y hy => (hγ₀ y hy).2.1) htN
  have hγt : γ (φ t) = δ := by
    rw [hev.self_of_nhds]
    simp only [← transportVector_mul, inv_mul_cancel, transportVector_one]
  have hpar : ∀ a, covDeriv e A γ a (φ t) = 0 := fun a => by
    rw [covDeriv_congr_germ hev, (hγ₀ _ htN).2.2 a]
    rfl
  have h := layerJacobian_mul_inner_covAdjoint (e := e) hφ hA hb hγ t hpar
  have hcongr : ∀ (i j : Fin 3) (F : ℝ × E2 → ℍ[ℝ]),
      (∀ᶠ s in 𝓝 t, ∑ a, layerMinor e φ s (layerVec i) (layerVec j) a • b a (φ s) = F s) →
      (fun s => ⟪γ (φ s), ∑ a, layerMinor e φ s (layerVec i) (layerVec j) a • b a (φ s)⟫)
        =ᶠ[𝓝 t] fun s => ⟪γ (φ s), F s⟫ := fun i j F hF => hF.mono fun s hs => by simp only [hs]
  rw [(hcongr 1 2 _ h12).fderiv_eq, (hcongr 0 1 _ h01).fderiv_eq,
    (hcongr 0 2 _ h02).fderiv_eq] at h
  simp only [inner_zero_right, real_inner_smul_right] at h
  have hηd := ((hη _ htN).1.mdifferentiableAt (show (∞ : ℕ∞ω) ≠ 0 by simp))
  have hγd := (hγ (φ t)).mdifferentiableAt (show (∞ : ℕ∞ω) ≠ 0 by simp)
  have hγ' : DifferentiableAt ℝ (fun s => γ (φ s)) t :=
    mdifferentiableAt_iff_differentiableAt.1 (hγd.comp t ((hφ t).mdifferentiableAt (by simp)))
  have hη' : DifferentiableAt ℝ (fun s => η (φ s)) t :=
    mdifferentiableAt_iff_differentiableAt.1 (hηd.comp t ((hφ t).mdifferentiableAt (by simp)))
  have hχd : HasFDerivAt (fun s : ℝ × E2 => χ s.2)
      ((fderiv ℝ χ t.2).comp (ContinuousLinearMap.snd ℝ ℝ E2)) t :=
    hχ.hasFDerivAt.comp t hasFDerivAt_snd
  rw [fderiv_fun_mul hχd.differentiableAt (hγ'.inner ℝ hη'), hχd.fderiv] at h
  simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_snd', fderiv_inner_apply ℝ hγ' hη',
    fderiv_comp_parallel hφ hγd hpar,
    fderiv_comp_parallel hφ hηd fun a => (hη _ htN).2.2 a] at h
  have hr0 : (layerPullback e φ A t (layerVec 0)).re = 0 := re_layerPullback hA _ _
  have hz : (layerVec 0).2 = (0 : E2) := by simp [layerVec]
  simp only [hz, map_zero, mul_zero, inner_neg_left, inner_neg_right, inner_lie_left hr0] at h
  simp only [fderiv_const_apply, zero_apply, sub_zero, add_zero] at h
  simp only [neg_neg, neg_add_cancel, mul_zero, neg_zero, mul_eq_zero] at h
  have h0 := h.resolve_left hJ
  rw [hγt, inner_self_eq_zero] at h0
  exact h0

end Divergence

namespace CollarLayers

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {g : ℕ} (C : CollarLayers o g)

/-- A function of height and disc as a function on the manifold, zero off the tube. -/
def tubeFun (θ : ℝ → ℝ) (F : E2 → ℝ) : M → ℝ :=
  Function.extend (C.heightMap C.disc) (fun s => θ s.1 * F s.2) 0

/-- The tube is embedded. -/
theorem injective_tube : Function.Injective (C.heightMap C.disc) := fun _ _ h => by
  obtain ⟨h2, h1⟩ := Prod.ext_iff.1 (C.injective h)
  exact Prod.ext h1 (C.injective_disc h2)

/-- The value at a point of the tube. -/
theorem tubeFun_apply (θ : ℝ → ℝ) (F : E2 → ℝ) (s : ℝ × E2) :
    C.tubeFun θ F (C.heightMap C.disc s) = θ s.1 * F s.2 :=
  C.injective_tube.extend_apply _ _ s

variable {θ : ℝ → ℝ} {F : E2 → ℝ} {J : Set ℝ} {D : Set E2}

/-- A function of height and disc vanishes near each point off the image of a compact set which
carries it. -/
theorem tubeFun_eventuallyEq_zero [T2Space M] (hJ : IsCompact J) (hD : IsCompact D)
    (hθ : ∀ t ∉ J, θ t = 0) (hF : ∀ v ∉ D, F v = 0) {x : M}
    (hx : x ∉ C.heightMap C.disc '' (J ×ˢ D)) : C.tubeFun θ F =ᶠ[𝓝 x] fun _ => 0 := by
  have hc : IsClosed (C.heightMap C.disc '' (J ×ˢ D)) := ((hJ.prod hD).image
    (C.contMDiff_heightMap C.isLocalDiffeomorph_disc.contMDiff).continuous).isClosed
  filter_upwards [hc.isOpen_compl.mem_nhds hx] with y hy
  by_cases hr : ∃ s, C.heightMap C.disc s = y
  · obtain ⟨s, rfl⟩ := hr
    rw [tubeFun_apply]
    by_cases h1 : s.1 ∈ J
    · rw [hF s.2 fun h2 => hy ⟨s, ⟨h1, h2⟩, rfl⟩, mul_zero]
    · rw [hθ _ h1, zero_mul]
  · exact Function.extend_apply' _ _ _ hr

/-- It is smooth. -/
theorem contMDiff_tubeFun [T2Space M] (hJ : IsCompact J) (hD : IsCompact D)
    (hθ : ∀ t ∉ J, θ t = 0) (hF : ∀ v ∉ D, F v = 0) (hθs : ContDiff ℝ ∞ θ)
    (hFs : ContDiff ℝ ∞ F) : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (C.tubeFun θ F) := by
  refine Manifold.contMDiff_extend_zero (C.isLocalDiffeomorph_heightMap C.isLocalDiffeomorph_disc)
    C.injective_tube ((hθs.comp contDiff_fst).mul (hFs.comp contDiff_snd)).contMDiff
    (hJ.prod hD) fun s hs => ?_
  by_cases h1 : s.1 ∈ J
  · show θ s.1 * F s.2 = 0
    rw [hF s.2 fun h2 => hs ⟨h1, h2⟩, mul_zero]
  · show θ s.1 * F s.2 = 0
    rw [hθ _ h1, zero_mul]

variable {o' : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o'}

/-- The derivatives along the frame pull back to the derivative in the coordinates. -/
theorem sum_layerCoeff_smul_frameDeriv_tubeFun (hs : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (C.tubeFun θ F))
    (hF : Differentiable ℝ F) {t : ℝ × E2} (hθ : θ =ᶠ[𝓝 t.1] fun _ => 1) (u : ℝ × E2) :
    ∑ a, layerCoeff e (C.heightMap C.disc) t u a *
        Manifold.frameDeriv e.toFun a (C.tubeFun θ F) (C.heightMap C.disc t) =
      fderiv ℝ F t.2 u.2 := by
  have h := fderiv_comp_eq_sum (e := e) (C.contMDiff_heightMap C.isLocalDiffeomorph_disc.contMDiff)
    (f := C.tubeFun θ F) (t := t) ((hs _).mdifferentiableAt (by simp)) u
  simp only [smul_eq_mul] at h
  rw [← h]
  have hev : (fun s => C.tubeFun θ F (C.heightMap C.disc s)) =ᶠ[𝓝 t] fun s => F s.2 := by
    filter_upwards [continuousAt_fst.eventually hθ] with s hs'
    rw [tubeFun_apply, hs', one_mul]
  rw [hev.fderiv_eq]
  exact congrFun (congrArg DFunLike.coe
    (((hF t.2).hasFDerivAt.comp t hasFDerivAt_snd).fderiv)) u

end CollarLayers

end FarTopology.InstantonClosed.Casson

end
