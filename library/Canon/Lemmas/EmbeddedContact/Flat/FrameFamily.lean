/-
Frames that depend on narrow tubes.
-/
import Canon.Lemmas.EmbeddedContact.Flat.DiscFrame
import Canon.Lemmas.EmbeddedContact.Flat.TubeBounds

/-!
# Families of frames on narrow tubes

Consider forms, Reeb vectors and derivatives of discs that are families with bounds on narrow tubes
and that are standard on the axis.  Then so is the frame of these discs, and the data are in general
position as soon as the tube is narrow.

## Main results

* `EmbeddedContact.Flat.IsTubeFamily.newFrame`: the frames of holomorphic discs.
* `EmbeddedContact.Flat.IsTubeFamily.eventually_isGeneral`: the data are in general position.
* `EmbeddedContact.Flat.IsTubeFamily.frameMul`: the structures of a family of frames.
-/

open Complex Matrix Topology
open scoped ContDiff

noncomputable section

namespace EmbeddedContact.Flat

theorem contDiffAt_unitVec {a : Fin 3 → ℝ} (ha : a ≠ 0) : ContDiffAt ℝ ∞ unitVec a := by
  have h1 : 0 < a ⬝ᵥ a := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (a i))
    fun h => ha (dotProduct_self_eq_zero.1 h.symm)
  have h2 : ContDiffAt ℝ ∞ (fun a : Fin 3 → ℝ => a ⬝ᵥ a) a :=
    (contDiff_dotProduct.comp (contDiff_id.prodMk contDiff_id)).contDiffAt
  exact ((h2.sqrt h1.ne').inv (Real.sqrt_pos.2 h1).ne').smul contDiffAt_id

theorem contDiff_sub_dotProduct_smul :
    ContDiff ℝ ∞ fun x : (Fin 3 → ℝ) × (Fin 3 → ℝ) => x.1 - (x.1 ⬝ᵥ x.2) • x.2 :=
  contDiff_fst.sub (contDiff_dotProduct.smul contDiff_snd)

/-- Vectors near the last two coordinate vectors are linearly independent. -/
theorem eventually_ne_zero : ∀ᶠ x : (Fin 3 → ℝ) × (Fin 3 → ℝ) in 𝓝 (![0, 1, 0], ![0, 0, 1]),
    x.1 ≠ 0 ∧ x.2 - (x.2 ⬝ᵥ unitVec x.1) • unitVec x.1 ≠ 0 := by
  have h0 : (![0, 1, 0] : Fin 3 → ℝ) ≠ 0 := fun h => one_ne_zero (congrFun h 1)
  have h1 : ContinuousAt (fun x : (Fin 3 → ℝ) × (Fin 3 → ℝ) => (x.2, unitVec x.1))
      (![0, 1, 0], ![0, 0, 1]) :=
    continuousAt_snd.prodMk (ContinuousAt.comp (x := (![0, 1, 0], ![0, 0, 1])) (f := Prod.fst)
      (contDiffAt_unitVec h0).continuousAt continuousAt_fst)
  refine (continuousAt_fst.eventually_ne h0).and
    ((contDiff_sub_dotProduct_smul.continuous.continuousAt.comp h1).eventually_ne ?_)
  have h2 : unitVec ![0, 1, 0] = ![0, 1, 0] := unitVec_eq_self (by simp)
  change ![0, 0, 1] - (![0, 0, 1] ⬝ᵥ unitVec ![0, 1, 0]) • unitVec ![0, 1, 0] ≠ 0
  rw [h2]
  exact fun h => by simpa using congrFun h 2

theorem inverse_frameSum_stdFrame : (frameSum stdFrame).inverse (0, 1) = ![0, 1, 0] ∧
    (frameSum stdFrame).inverse (0, I) = ![0, 0, 1] :=
  ⟨isInvertible_frameSum_stdFrame.inverse_apply_eq.2 (by simp [frameSum_stdFrame]),
    isInvertible_frameSum_stdFrame.inverse_apply_eq.2 (by simp [frameSum_stdFrame])⟩

namespace IsTubeFamily

variable {c : ℝ} {l : ℝ → ℝ × ℂ → ℝ × ℂ →L[ℝ] ℝ} {R u w : ℝ → ℝ × ℂ → ℝ × ℂ}
  {D : ℝ → ℝ × ℂ → ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ} {f : ℝ → ℝ × ℂ → Fin 3 → ℝ × ℂ}

theorem unitVec {a : ℝ → ℝ × ℂ → Fin 3 → ℝ} {x : Fin 3 → ℝ} (hc : 0 < c) (hx : x ≠ 0)
    (ha : IsTubeFamily c x a) : IsTubeFamily c (Flat.unitVec x) fun δ p => Flat.unitVec (a δ p) :=
  ha.comp hc (by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy using contDiffAt_unitVec hy)

theorem orthonormalised {a b : ℝ → ℝ × ℂ → Fin 3 → ℝ} {x y : Fin 3 → ℝ} (hc : 0 < c)
    (ha : IsTubeFamily c x a) (hb : IsTubeFamily c y b) (hx : x ≠ 0)
    (hy : y - (y ⬝ᵥ Flat.unitVec x) • Flat.unitVec x ≠ 0) :
    IsTubeFamily (V := Fin 3 → Fin 3 → ℝ) c (Flat.orthonormalised x y)
      fun δ p => Flat.orthonormalised (a δ p) (b δ p) := by
  have h1 := ha.unitVec hc hx
  have h2 := ((hb.prodMk hc h1).comp_contDiff hc contDiff_sub_dotProduct_smul).unitVec hc hy
  have h3 : ContDiff ℝ ∞ fun x : (Fin 3 → ℝ) × (Fin 3 → ℝ) =>
      (![x.1 ⨯₃ x.2, x.1, x.2] : Fin 3 → Fin 3 → ℝ) := by
    refine contDiff_pi.2 fun k => ?_
    fin_cases k
    exacts [contDiff_crossProduct, contDiff_fst, contDiff_snd]
  exact (h1.prodMk hc h2).comp_contDiff hc h3

/-- The components of a vector in a frame. -/
theorem inverse_apply (hc : 0 < c) (hf : IsTubeFamily c stdFrame f) {y : ℝ × ℂ}
    (hu : IsTubeFamily c y u) :
    IsTubeFamily c ((frameSum stdFrame).inverse y)
      fun δ p => (frameSum (f δ p)).inverse (u δ p) := by
  have h1 : ∀ᶠ x : (Fin 3 → ℝ × ℂ) × ℝ × ℂ in 𝓝 (stdFrame, y),
      ContDiffAt ℝ ∞ (fun x => (frameSum x.1).inverse x.2) x := by
    filter_upwards [continuousAt_fst.eventually eventually_isInvertible] with x hx
    exact (hx.contDiffAt_map_inverse.comp x (contDiff_frameSum.comp contDiff_fst).contDiffAt)
      |>.clm_apply contDiffAt_snd
  exact (hf.prodMk hc hu).comp hc h1

theorem discFrame (hc : 0 < c) (hl : IsTubeFamily c 0 l) (hR : IsTubeFamily c (1, 0) R)
    (hD : IsTubeFamily c (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℂ)) D) :
    IsTubeFamily c stdFrame fun δ p => Flat.discFrame (l δ p) (R δ p) (D δ p) := by
  have h1 : IsTubeFamily c ((0 : ℝ), (1 : ℂ))
      fun δ p => (D δ p (0, 1)).2 + (D δ p (0, I)).1 • R δ p := by
    simpa using (hD.prodMk hc hR).comp_contDiff hc
      (F := fun x : (ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ) × ℝ × ℂ => (x.1 (0, 1)).2 + (x.1 (0, I)).1 • x.2)
      (by fun_prop)
  have h2 : IsTubeFamily c ((0 : ℝ), I)
      fun δ p => (D δ p (0, I)).2 - (D δ p (0, 1)).1 • R δ p := by
    simpa using (hD.prodMk hc hR).comp_contDiff hc
      (F := fun x : (ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ) × ℝ × ℂ => (x.1 (0, I)).2 - (x.1 (0, 1)).1 • x.2)
      (by fun_prop)
  have h3 := (hl.prodMk hc (h1.prodMk hc h2)).comp_contDiff hc
    (F := fun x : (ℝ × ℂ →L[ℝ] ℝ) × (ℝ × ℂ) × ℝ × ℂ => tubeArea x.1 x.2.1 x.2.2)
    ((contDiff_tubeArea.comp contDiff_fst).clm_apply (contDiff_fst.comp contDiff_snd)
      |>.clm_apply (contDiff_snd.comp contDiff_snd))
  have h4 : tubeArea 0 ((0 : ℝ), (1 : ℂ)) ((0 : ℝ), I) = 1 := by simp [tubeArea_apply]
  have h5 := h3.comp hc (F := fun x => (√x)⁻¹) (by
    filter_upwards [isOpen_lt continuous_const continuous_id |>.mem_nhds (h4 ▸ one_pos)] with x
      (hx : 0 < x)
    exact (contDiffAt_id.sqrt hx.ne').inv (Real.sqrt_pos.2 hx).ne')
  have h6 := (hR.prodMk hc (h5.prodMk hc (h1.prodMk hc h2))).comp_contDiff hc
    (F := fun x : (ℝ × ℂ) × ℝ × (ℝ × ℂ) × ℝ × ℂ =>
      (![x.1, x.2.1 • x.2.2.1, x.2.1 • x.2.2.2] : Fin 3 → ℝ × ℂ)) (by
    refine contDiff_pi.2 fun k => ?_
    fin_cases k <;> simp <;> fun_prop)
  exact of_eq (f := fun δ p => Flat.discFrame (l δ p) (R δ p) (D δ p)) h6 (by simp [h4, stdFrame])

theorem frameTurn (hc : 0 < c) (hf : IsTubeFamily c stdFrame f) (hu : IsTubeFamily c (0, 1) u)
    (hw : IsTubeFamily c (0, I) w) :
    IsTubeFamily (V := Fin 3 → Fin 3 → ℝ) c (1 : Matrix (Fin 3) (Fin 3) ℝ)
      fun δ p => Flat.frameTurn (f δ p) (u δ p) (w δ p) := by
  have h1 := hf.inverse_apply hc hu
  have h2 := hf.inverse_apply hc hw
  rw [inverse_frameSum_stdFrame.1] at h1
  rw [inverse_frameSum_stdFrame.2] at h2
  have h3 : (1 : Matrix (Fin 3) (Fin 3) ℝ) 1 = ![0, 1, 0] := by
    ext i
    fin_cases i <;> rfl
  have h4 : (1 : Matrix (Fin 3) (Fin 3) ℝ) 2 = ![0, 0, 1] := by
    ext i
    fin_cases i <;> rfl
  have h5 := orthonormalised_eq (A := 1) (by simp) det_one
  rw [h3, h4] at h5
  obtain ⟨h6, h7⟩ := eventually_ne_zero.self_of_nhds
  exact (h1.orthonormalised hc h2 h6 h7).of_eq h5

/-- The frames of holomorphic discs. -/
theorem newFrame (hc : 0 < c) (hl : IsTubeFamily c 0 l) (hR : IsTubeFamily c (1, 0) R)
    (hD : IsTubeFamily c (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℂ)) D) (hu : IsTubeFamily c (0, 1) u)
    (hw : IsTubeFamily c (0, I) w) :
    IsTubeFamily c stdFrame
        (fun δ p => Flat.newFrame (l δ p) (R δ p) (D δ p) (u δ p) (w δ p)) ∧
      IsTubeFamily c ![1, 0, 0]
        fun δ p => Flat.newField (l δ p) (R δ p) (D δ p) (u δ p) (w δ p) := by
  have h1 := hl.discFrame hc hR hD
  have h2 := h1.frameTurn hc hu hw
  constructor
  · have h3 : ContDiff ℝ ∞ fun x : (Fin 3 → ℝ × ℂ) × (Fin 3 → Fin 3 → ℝ) =>
        fun k => frameSum x.1 (x.2 k) := contDiff_pi.2 fun k =>
      (contDiff_frameSum.comp contDiff_fst).clm_apply (contDiff_pi.1 contDiff_snd k)
    refine ((h1.prodMk hc h2).comp_contDiff hc h3).of_eq (funext fun k => ?_)
    rw [frameSum_apply, Finset.sum_eq_single k]
    · simp
    · intro j _ hj
      simp [one_apply_ne' hj]
    · simp
  · have h3 : ContDiff ℝ ∞ fun (x : Fin 3 → Fin 3 → ℝ) k => x k 0 :=
      contDiff_pi.2 fun k => contDiff_apply_apply ℝ ℝ k 0
    have h4 (δ : ℝ) (p : ℝ × ℂ) : Flat.newField (l δ p) (R δ p) (D δ p) (u δ p) (w δ p) =
        fun k => Flat.frameTurn (Flat.discFrame (l δ p) (R δ p) (D δ p)) (u δ p) (w δ p) k 0 :=
      mulVec_single_one _ _
    simp only [h4]
    refine (h2.comp_contDiff hc h3).of_eq (funext fun i => ?_)
    fin_cases i <;> rfl

/-- In narrow tubes the data are in general position. -/
theorem eventually_isGeneral (hc : 0 < c) (hl : IsTubeFamily c 0 l) (hR : IsTubeFamily c (1, 0) R)
    (hD : IsTubeFamily c (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℂ)) D) (hu : IsTubeFamily c (0, 1) u)
    (hw : IsTubeFamily c (0, I) w) (h0 : ∀ δ p, tubeArea (l δ p) (R δ p) = 0) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ p : ℝ × ℂ, ‖p.2‖ < c * δ →
      IsGeneral (l δ p) (R δ p) (D δ p) (u δ p) (w δ p) := by
  have h1 := hl.discFrame hc hR hD
  have h2 := (h1.inverse_apply hc hu).prodMk hc (h1.inverse_apply hc hw)
  rw [inverse_frameSum_stdFrame.1, inverse_frameSum_stdFrame.2] at h2
  have h3 : ∀ᶠ x : (ℝ × ℂ →L[ℝ] ℝ) × (ℝ × ℂ) × (ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ) in
      𝓝 (0, (1, 0), ContinuousLinearMap.inr ℝ ℝ (ℝ × ℂ)), 0 < discArea x.1 x.2.1 x.2.2 := by
    have h4 : ContDiff ℝ ∞ fun x : (ℝ × ℂ →L[ℝ] ℝ) × (ℝ × ℂ) × (ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ) =>
        discArea x.1 x.2.1 x.2.2 := by
      unfold discArea
      exact ((contDiff_tubeArea.comp contDiff_fst).clm_apply (by fun_prop)).clm_apply (by fun_prop)
    refine h4.continuous.continuousAt.eventually_const_lt ?_
    simp [discArea, tubeArea_apply]
  filter_upwards [h1.eventually hc eventually_isInvertible, h2.eventually hc eventually_ne_zero,
    (hl.prodMk hc (hR.prodMk hc hD)).eventually hc h3] with δ h4 h5 h6 p hp
  obtain ⟨h7, h8⟩ := orthonormalised_mul_transpose (h5 p hp).1 (h5 p hp).2
  exact ⟨h0 δ p, h6 p hp, h4 p hp, h7, h8⟩

/-- The structures of a family of frames. -/
theorem frameMul {V : ℝ → ℝ × ℂ → Fin 3 → ℝ} {v : Fin 3 → ℝ} (hc : 0 < c)
    (hf : IsTubeFamily c stdFrame f) (hV : IsTubeFamily c v V) :
    IsTubeFamily c (Flat.frameMul stdFrame v) fun δ p => Flat.frameMul (f δ p) (V δ p) := by
  have h1 : ∀ᶠ x : (Fin 3 → ℝ × ℂ) × (Fin 3 → ℝ) in 𝓝 (stdFrame, v),
      ContDiffAt ℝ ∞ (fun x : (Fin 3 → ℝ × ℂ) × (Fin 3 → ℝ) => Flat.frameMul x.1 x.2) x := by
    filter_upwards [continuousAt_fst.eventually eventually_isInvertible] with x hx
    exact contDiffAt_frameMul hx
  exact (hf.prodMk hc hV).comp hc h1

end IsTubeFamily

end EmbeddedContact.Flat
