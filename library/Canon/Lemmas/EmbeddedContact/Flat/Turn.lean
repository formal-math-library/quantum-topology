/-
Orthonormal frames of a contact form that are standard on closed orbits.
-/
import Canon.Lemmas.EmbeddedContact.Flat.Gluing
import Canon.Lemmas.EmbeddedContact.Flat.Linearised
import Canon.Lemmas.EmbeddedContact.Flat.NarrowTubes
import Canon.Lemmas.EmbeddedContact.Nearby.Basic
import Canon.Lemmas.Manifold.FormAlongMap
import Canon.Lemmas.Manifold.FrameForm
import Canon.Lemmas.Manifold.FrameIdentification.LocalPullback
import Canon.Lemmas.Manifold.UnitExtension
import Canon.Lemmas.SeibergWitten.FrameRotation.PathLift
import Canon.Lemmas.SeibergWitten.Reduction.PolarFrame
import Canon.Lemmas.SeibergWitten.SpinorConjugation
import Canon.Lemmas.SeibergWitten.VortexSurface.ReebForm
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.EmbeddedContact.Ends.PulledStructure
import Canon.Lemmas.EmbeddedContact.Flat.Turn.Basic

/-!
# Turned frames

A rotation of an orthonormal frame of a contact form is such a frame again.  If the coordinates near
finitely many closed orbits are unitary on the orbits, some rotation that is homotopic to the
identity makes the frame the Reeb field and a basis of the plane there.  The basis may turn, as a
closed path of rotations need not come from a closed path of unit quaternions.

## Main results

* `SeibergWitten.VortexSurface.IsReebFrame.rotate`: rotations of a frame.
* `EmbeddedContact.Flat.isReebFrame_turnedFrame`: frames turned by unit quaternions.
* `EmbeddedContact.Flat.exists_turn`: the frame can be turned.
-/

open Complex Manifold3 Module Set
open SeibergWitten SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {o : Manifold.Orientation (𝓡 3) Y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ} {v : Y → Fin 3 → ℝ}

/-- **Rotations of an orthonormal frame** of a contact form are orthonormal frames of it. -/
theorem IsReebFrame.rotate (h : IsReebFrame o he α v) {A : Y → Matrix (Fin 3) (Fin 3) ℝ}
    (hA : ∀ i j, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun y => A y i j) (h1 : ∀ y, A y * (A y)ᵀ = 1)
    (hdet : ∀ y, (A y).det = 1) :
    ∃ he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (fun i y => ∑ j, A y i j • e j y)
        univ,
      IsReebFrame o he' α (fun y => A y *ᵥ v y) ∧
      leftMul he' (fun y => A y *ᵥ v y) = leftMul he v := by
  have he' := isLocalFrameOn_sum_smul he hA fun y => (hdet y).symm ▸ isUnit_one
  have h2 (y : Y) : (A y)ᵀ * A y = 1 := mul_eq_one_comm.1 (h1 y)
  have hs (y : Y) (c : Fin 3 → ℝ) : ∑ k, c k • ∑ j, A y k j • e j y =
      ∑ j, ((A y)ᵀ *ᵥ c) j • e j y := by
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm]
  have hv (y : Y) (c : Fin 3 → ℝ) : (A y)ᵀ *ᵥ (A y *ᵥ c) = c := by
    rw [Matrix.mulVec_mulVec, h2, Matrix.one_mulVec]
  have hx (y : Y) (a b : Fin 3 → ℝ) : ((A y)ᵀ *ᵥ a) ⨯₃ ((A y)ᵀ *ᵥ b) = (A y)ᵀ *ᵥ (a ⨯₃ b) :=
    mulVec_cross ((congrArg _ (Matrix.transpose_transpose _)).trans (h2 y))
      ((Matrix.det_transpose _).trans (hdet y)) a b
  have hd (y : Y) (a b : Fin 3 → ℝ) : (A y *ᵥ a) ⬝ᵥ b = a ⬝ᵥ ((A y)ᵀ *ᵥ b) := by
    rw [← dotProduct_mulVec_mulVec (h2 y) a, Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]
  refine ⟨he', ⟨fun y => ?_, h.isSmoothForm, ?_, fun y => ?_, fun y => ?_, fun y a b => ?_⟩, ?_⟩
  · refine (Manifold.orientation_eq_of_det_frameMatrix_pos _ he he' ?_).trans (h.orientation y)
    rw [frameMatrix_eq_of_forall_eq_sum_smul he fun i => rfl, hdet]
    exact one_pos
  · refine contMDiff_pi_space.2 fun i => ?_
    simp only [Matrix.mulVec, dotProduct]
    exact contMDiff_finsetSum fun j _ => (hA i j).mul (contMDiff_pi_space.1 h.contMDiff j)
  · rw [dotProduct_mulVec_mulVec (h2 y), h.dotProduct_self]
  · rw [hs, hv, h.form_apply]
  · rw [hs, hs, h.extDeriv_apply, hx, hd]
  · funext y
    refine ContinuousLinearMap.ext fun w => ?_
    rw [leftMul_apply, leftMul_apply]
    have hw := (he'.toBasisAt (mem_univ y)).sum_repr w.2
    set c : Fin 3 → ℝ := ⇑((he'.toBasisAt (mem_univ y)).repr w.2)
    simp only [IsLocalFrameOn.toBasisAt_coe, hs] at hw
    have hc : (he.toBasisAt (mem_univ y)).repr w.2 = (A y)ᵀ *ᵥ c := by
      have h3 := (he.toBasisAt (mem_univ y)).repr_sum_self ((A y)ᵀ *ᵥ c)
      simpa only [IsLocalFrameOn.toBasisAt_coe, hw] using h3
    rw [hc, hd]
    refine Prod.ext rfl ((hs y (w.1 • (A y *ᵥ v y) + (A y *ᵥ v y) ⨯₃ c)).trans ?_)
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, ← hx, hv]
    rfl

end SeibergWitten.VortexSurface

namespace EmbeddedContact.Flat

open Ends (modelDeriv)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {v : M → Fin 3 → ℝ}

/-- **Turned frames** are as good as the old ones. -/
theorem isReebFrame_turnedFrame (h : IsReebFrame o he α v) {g : M → ℍ[ℝ]}
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g) (h1 : ∀ x, ‖g x‖ = 1) :
    ∃ he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (turnedFrame g e) univ,
      IsReebFrame o he' α (fun x => imVec (star (g x) * imQ (v x) * g x)) ∧
      leftMul he' (fun x => imVec (star (g x) * imQ (v x) * g x)) = leftMul he v := by
  have h2 (x : M) : (.of fun k => imVec (g x * imQ (Pi.single k 1) * star (g x)) :
      Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v x = imVec (star (g x) * imQ (v x) * g x) := by
    ext i
    fin_cases i <;> simp [imVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three, imQ_re, imQ_imI,
      imQ_imJ, imQ_imK] <;> ring
  have h3 := h.rotate (A := fun x => .of fun k => imVec (g x * imQ (Pi.single k 1) * star (g x)))
    (fun i j => ?_) (fun x => (mul_transpose_of_norm_eq_one (h1 x)).1)
    fun x => (mul_transpose_of_norm_eq_one (h1 x)).2
  · simp only [h2] at h3
    exact h3
  · exact (contDiff_pi.1 (imVecCLM.contDiff.comp ((contDiff_id.mul contDiff_const).mul
      starQuaternionCLM.contDiff)) j).comp_contMDiff hg

/-- The fields of the coordinates along the axis are smooth. -/
theorem IsContactTube.contDiff_repr {T ρ : ℝ} {Ψ : ℝ × ℂ → M} {H : ℝ × ℂ → ℝ}
    (h : IsContactTube α T ρ Ψ H) (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (w : ℝ × ℂ) : ContDiff ℝ ∞ fun t => ⇑((he.toBasisAt (mem_univ (Ψ (t, 0)))).repr
      (modelDeriv Ψ (t, 0) w)) := by
  have hopen : IsOpen {q : ℝ × ℂ | ‖q.2‖ < ρ} := isOpen_lt (by fun_prop) continuous_const
  have h1 := h.contMDiffOn.contMDiffOn_tangentMapWithin (m := ∞) le_rfl hopen.uniqueMDiffOn
  have h2 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℂ).tangent ∞
      fun t : ℝ => (⟨(t, 0), w⟩ : TangentBundle 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ)) := fun t =>
    Bundle.contMDiffAt_totalSpace.2 ⟨(contDiff_id.prodMk contDiff_const).contMDiff t, by
      simpa using contMDiffAt_const⟩
  have h3 (t : ℝ) : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3).tangent ∞
      (fun t => (⟨Ψ (t, 0), modelDeriv Ψ (t, 0) w⟩ : TangentBundle (𝓡 3) M)) t := by
    refine ((h1.comp_contMDiff h2 fun t => h.norm_axis_lt t).congr fun t => ?_) t
    simp only [Function.comp_apply, tangentMapWithin,
      mfderivWithin_of_isOpen hopen (h.norm_axis_lt t)]
    rfl
  refine contDiff_pi.2 fun j => contMDiff_iff_contDiff.1 fun t => ?_
  have h4 := (Manifold.isSmoothForm_ofFrame he
    (a := fun k _ => if k = j then (1 : ℝ) else 0) fun k => contMDiff_const).contMDiffAt_along
      (Bundle.contMDiffAt_totalSpace.1 (h3 t)).1 fun _ => h3 t
  have h5 (x : M) (u : TangentSpace (𝓡 3) x) : (he.toBasisAt (mem_univ x)).repr u j =
      Manifold.ofFrame he (fun k _ => if k = j then (1 : ℝ) else 0) x fun _ => u := by
    rw [← Matrix.vec_single_eq_const, Manifold.ofFrame_apply, Finset.sum_eq_single j]
    · rw [if_pos rfl, smul_eq_mul, mul_one]
      exact (he.coeff_apply_of_mem (mem_univ x) (fun _ => u) j).symm
    · exact fun k _ hk => by rw [if_neg hk, smul_zero]
    · exact fun hj => absurd (Finset.mem_univ j) hj
  exact h4.congr_of_eventuallyEq (.of_forall fun t => h5 (Ψ (t, 0)) _)

variable {T ρ : ℝ} {Ψ : ℝ × ℂ → M} {H : ℝ × ℂ → ℝ}

/-- The structure of the frame on the axis of a unitary tube. -/
theorem IsContactTube.repr_eq (hΨ : IsContactTube α T ρ Ψ H) (hα : IsContactForm o α) {t : ℝ}
    (h0 : ∀ a b w, tubeStructure (leftMul he v) Ψ (t, 0) (a, b, w) = (-b, a, I * w)) (a b : ℝ)
    (w : ℂ) :
    let c (w : ℝ × ℂ) : Fin 3 → ℝ :=
      ⇑((he.toBasisAt (mem_univ (Ψ (t, 0)))).repr (modelDeriv Ψ (t, 0) w))
    v (Ψ (t, 0)) ⬝ᵥ c (b, w) = b ∧
      c (a, I * w) = a • v (Ψ (t, 0)) + v (Ψ (t, 0)) ⨯₃ c (b, w) := by
  intro c
  have hD (w : ℝ × ℝ × ℂ) : Ends.tubeDeriv 1 Ψ (t, 0) w = (w.1, modelDeriv Ψ (t, 0) w.2) :=
    Prod.ext (one_smul ℝ w.1) rfl
  have h1 : Function.Injective (Ends.tubeDeriv 1 Ψ (t, 0)) := fun w w' h => by
    rw [hD, hD, Prod.ext_iff] at h
    exact Prod.ext h.1 ((hΨ.bijective_modelDeriv hα t).1 h.2)
  have h2 := congrArg (Ends.tubeDeriv 1 Ψ (t, 0)) (h0 a b w)
  rw [show Ends.tubeDeriv 1 Ψ (t, 0) (tubeStructure (leftMul he v) Ψ (t, 0) (a, b, w)) =
    leftMul he v (Ψ (t, 0)) (Ends.tubeDeriv 1 Ψ (t, 0) (a, b, w)) from
      (Ends.isInvertible_tubeDeriv h1).self_apply_inverse _, leftMul_apply, hD, hD] at h2
  refine ⟨neg_injective (congrArg Prod.fst h2), ?_⟩
  have h4 := (he.toBasisAt (mem_univ (Ψ (t, 0)))).repr_sum_self
    (a • v (Ψ (t, 0)) + v (Ψ (t, 0)) ⨯₃ c (b, w))
  simp only [IsLocalFrameOn.toBasisAt_coe] at h4
  rw [← h4]
  exact congrArg (fun u => ⇑((he.toBasisAt (mem_univ (Ψ (t, 0)))).repr u))
    (congrArg Prod.snd h2).symm

/-- On the axis of a unitary tube the coordinate fields are the frame turned by unit quaternions,
after the plane has been turned `n` times. -/
theorem IsContactTube.exists_unit (hΨ : IsContactTube α T ρ Ψ H) (h : IsReebFrame o he α v)
    (hT : T ≠ 0)
    (h0 : ∀ t a b w, tubeStructure (leftMul he v) Ψ (t, 0) (a, b, w) = (-b, a, I * w)) :
    ∃ (g : ℝ → ℍ[ℝ]) (n : ℤ), ContDiff ℝ ∞ g ∧ (∀ t, ‖g t‖ = 1) ∧ (∀ t, g (t + T) = g t) ∧ ∀ t : ℝ,
      let u := exp (2 * Real.pi * n * t / T * I)
      let r (k : Fin 3) : EuclideanSpace ℝ (Fin 3) :=
        ∑ j, imVec (g t * imQ (Pi.single k 1) * star (g t)) j • e j (Ψ (t, 0))
      r 0 = modelDeriv Ψ (t, 0) (1, 0) ∧ r 1 = modelDeriv Ψ (t, 0) (0, u) ∧
        r 2 = modelDeriv Ψ (t, 0) (0, I * u) := by
  have hα := h.isContactForm
  let F (x : M) : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] Fin 3 → ℝ :=
    (he.toBasisAt (mem_univ x)).equivFun.toLinearMap
  have hF (x : M) (u : EuclideanSpace ℝ (Fin 3)) : ∑ j, F x u j • e j x = u := by
    have h1 := (he.toBasisAt (mem_univ x)).sum_repr u
    simp only [IsLocalFrameOn.toBasisAt_coe] at h1
    exact h1
  have hv (t a b : ℝ) (w : ℂ) : v (Ψ (t, 0)) ⬝ᵥ F (Ψ (t, 0)) (modelDeriv Ψ (t, 0) (b, w)) = b ∧
      F (Ψ (t, 0)) (modelDeriv Ψ (t, 0) (a, I * w)) = a • v (Ψ (t, 0)) +
        v (Ψ (t, 0)) ⨯₃ F (Ψ (t, 0)) (modelDeriv Ψ (t, 0) (b, w)) :=
    hΨ.repr_eq hα (h0 t) a b w
  let W : Fin 3 → ℝ × ℂ := ![(1, 0), (0, 1), (0, I)]
  let f (k : Fin 3) (t : ℝ) : Fin 3 → ℝ := F (Ψ (t, 0)) (modelDeriv Ψ (t, 0) (W k))
  have hf0 (t : ℝ) : f 0 t = v (Ψ (t, 0)) := by
    have h1 := (hv t 1 0 0).2
    rwa [mul_zero, ← Prod.zero_eq_mk, map_zero, map_zero, map_zero, add_zero, one_smul] at h1
  have hf2 (t : ℝ) : f 2 t = f 0 t ⨯₃ f 1 t := by
    have h1 := (hv t 0 0 1).2
    rwa [mul_one, zero_smul, zero_add, ← hf0] at h1
  have hf01 (t : ℝ) : f 0 t ⬝ᵥ f 1 t = 0 := by
    rw [hf0]
    exact (hv t 0 0 1).1
  have hf1 (t : ℝ) : f 1 t ⬝ᵥ f 1 t = 1 := by
    have h1 := h.extDeriv_apply (Ψ (t, 0)) (f 1 t) (f 2 t)
    rw [hF, hF] at h1
    have h2 : v (Ψ (t, 0)) ⬝ᵥ (f 1 t ⨯₃ f 2 t) = 1 := by
      refine h1.symm.trans ((hΨ.extDeriv_apply (hΨ.norm_axis_lt t) (hα.1.differentiableWithinAt _)
        (W 1) (W 2)).trans ?_)
      simp [W, hΨ.fderiv_zero]
    have h3 := h.dotProduct_self (Ψ (t, 0))
    have h4 := hf01 t
    rw [hf2, ← hf0] at h2
    rw [← hf0] at h3
    generalize f 0 t = a at h2 h3 h4
    generalize f 1 t = b at h2 h4
    simp only [cross_apply, Matrix.vec3_dotProduct, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at h2 h3 h4 ⊢
    linear_combination h2 - (b 0 * b 0 + b 1 * b 1 + b 2 * b 2) * h3 +
      (a 0 * b 0 + a 1 * b 1 + a 2 * b 2) * h4
  have hp (k : Fin 3) (t : ℝ) : f k (t + T) = f k t := by
    have h1 := hΨ.modelDeriv_add_mul (t := t) (z := 0) (by simpa using hΨ.radius_pos) 1
    have h2 := (hΨ.eq_iff (t, 0) (t + T, 0) (hΨ.norm_axis_lt _) (hΨ.norm_axis_lt _)).2
      ⟨rfl, 1, by simp⟩
    simp only [Int.cast_one, one_mul] at h1
    simp only [f, h1, h2]
  obtain ⟨g, n, hg, hg1, hgp, hgf⟩ := exists_unit_of_periodic (f := f) hT
    (fun k => hΨ.contDiff_repr he (W k)) (fun t => by rw [hf0, h.dotProduct_self]) hf1 hf01 hf2 hp
  refine ⟨g, n, hg, hg1, hgp, fun t => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hgf t
  intro u r
  have hu : u = (Real.cos (2 * Real.pi * n * t / T) : ℂ) +
      (Real.sin (2 * Real.pi * n * t / T) : ℂ) * I := by
    rw [ofReal_cos, ofReal_sin, ← exp_mul_I]
    simp [u]
  have hlin (a b : ℝ) : ∑ j, (a • f 1 t + b • f 2 t) j • e j (Ψ (t, 0)) =
      modelDeriv Ψ (t, 0) (0, a + b * I) := by
    have h4 : (0, a + b * I) = a • W 1 + b • W 2 := by simp [W]
    rw [h4, map_add, map_smul, map_smul]
    simp only [f, ← map_smul, ← map_add]
    exact hF _ _
  simp only [r, h1, h2, h3]
  refine ⟨hF _ _, by rw [hu]; exact hlin _ _, ?_⟩
  have h5 : I * u = ((-Real.sin (2 * Real.pi * n * t / T) : ℝ) : ℂ) +
      (Real.cos (2 * Real.pi * n * t / T) : ℂ) * I := by
    rw [hu, ofReal_neg]
    linear_combination (Real.sin (2 * Real.pi * n * t / T) : ℂ) * I_mul_I
  rw [h5, sub_eq_neg_add, ← neg_smul]
  exact hlin _ _

/-- **The frame can be turned** so that it is standard on closed orbits, in unitary coordinates that
may turn. -/
theorem exists_turn [T2Space M] {ι : Type*} [Finite ι] {T : ι → ℝ} {Ψ : ι → ℝ × ℂ → M}
    (h : IsReebFrame o he α v) {ρ : ι → ℝ}
    {H : ι → ℝ × ℂ → ℝ} (hT : ∀ i, 0 < T i) (hΨ : ∀ i, IsContactTube α (T i) (ρ i) (Ψ i) (H i))
    (hd : Pairwise fun i j => Disjoint (Ψ i '' {p | ‖p.2‖ < ρ i}) (Ψ j '' {p | ‖p.2‖ < ρ j}))
    (h0 : ∀ i t a b w, tubeStructure (leftMul he v) (Ψ i) (t, 0) (a, b, w) = (-b, a, I * w)) :
    ∃ (K : ℝ × M → ℍ[ℝ]) (k : ι → ℤ), ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ K ∧
      (∀ p, ‖K p‖ = 1) ∧ (∀ x, K (0, x) = 1) ∧ ∀ i t,
        turnedFrame (fun x => K (1, x)) e 0 (Ψ i (t, 0)) =
          mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (Ψ i) (t, 0) (1, 0) ∧
        turnedFrame (fun x => K (1, x)) e 1 (Ψ i (t, 0)) =
          mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (Ψ i) (t, 0) (0, exp (2 * Real.pi * k i * t / T i * I)) ∧
        turnedFrame (fun x => K (1, x)) e 2 (Ψ i (t, 0)) =
          mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (Ψ i) (t, 0)
            (0, I * exp (2 * Real.pi * k i * t / T i * I)) := by
  choose g k hg hg1 hgp hgf using fun i => (hΨ i).exists_unit h (hT i).ne' (h0 i)
  choose r hr0 hr using fun i => exists_pos (hT i) (hΨ i).contDiff (hΨ i).periodic (hΨ i).apply_zero
    (hΨ i).fderiv_zero
  have hΨ' (i : ι) := (hΨ i).mono (lt_min (hΨ i).radius_pos (hr0 i)) (min_le_left _ _)
  have hs (i : ι) : {p : ℝ × ℂ | ‖p.2‖ < min (ρ i) (r i)} ⊆ {p | ‖p.2‖ < ρ i} := fun p hp =>
    (mem_ofPred.1 hp).trans_le (min_le_left _ _)
  obtain ⟨K, d, hd0, hK, hK1, hK0, hKg, -⟩ := exists_unit_homotopy hT
    (fun i => (hΨ' i).radius_pos)
    (fun i => (hΨ' i).contMDiffOn) (fun i p hp => (hΨ' i).bijective_mfderiv hp
      (h.isSmoothForm.differentiableWithinAt _) (hr i p (hp.trans_le (min_le_right _ _))).1.ne')
    (fun i => (hΨ' i).eq_iff)
    (fun i j hij => (hd hij).mono (image_mono (hs i)) (image_mono (hs j)))
    (g := fun i p => g i p.1) (fun i => ((hg i).comp contDiff_fst).contDiffOn)
    (fun i t _ => hgp i t) fun i p _ => hg1 i p.1
  refine ⟨K, k, hK, hK1, hK0, fun i t => ?_⟩
  have h1 : K (1, Ψ i (t, 0)) = g i t := hKg i (t, 0) (by simpa using hd0)
  simp only [turnedFrame, h1]
  exact hgf i t

end EmbeddedContact.Flat
