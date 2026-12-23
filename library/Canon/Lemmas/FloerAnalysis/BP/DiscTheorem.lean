/-
Discs in a surface that agree near their centres up to a diffeomorphism of the surface.
-/
import Canon.Lemmas.Manifold.ImplantOn
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Skein.RogerYang.Quantum.Balls.Germ
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# The disc theorem on a surface

A disc in a surface is a smooth injective map of an open set of the plane with positive Jacobian
determinant in the charts of the surface.  An isotopy of the plane with compact support in the
domain of a disc gives a diffeomorphism of the surface of positive determinant, and two discs
with one centre agree near it up to such a diffeomorphism, supported as close to the centre as
one likes.

## Main results

* `FloerAnalysis.BP.IsDisc`: the discs.
* `FloerAnalysis.BP.exists_diffeomorph_of_supportedFamily`: the implanted diffeomorphism.
* `FloerAnalysis.BP.exists_diffeomorph_eventuallyEq_disc`: the disc theorem.
-/

open Set Function Filter Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerAnalysis.BP

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S]

/-- The map `ψ` is a disc on the open set `O` of the plane: it is smooth and injective there and
its Jacobian determinant, read in the charts of the surface, is positive. -/
structure IsDisc (ψ : ℂ → S) (O : Set ℂ) : Prop where
  isOpen : IsOpen O
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ψ O
  injOn : InjOn ψ O
  det_pos : ∀ z ∈ O, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ z : ℂ →L[ℝ] ℂ).det

/-- An endomorphism of the plane with non-zero determinant is bijective. -/
theorem bijective_of_det_ne_zero {L : ℂ →L[ℝ] ℂ} (h : L.det ≠ 0) : Bijective L :=
  (L.toContinuousLinearEquivOfDetNeZero h).bijective

/-- The determinant of a composite of endomorphisms of the plane is the product. -/
theorem det_comp (L L' : ℂ →L[ℝ] ℂ) : (L.comp L').det = L.det * L'.det :=
  LinearMap.det_comp _ _

namespace IsDisc

variable {ψ : ℂ → S} {O : Set ℂ}

omit [IsManifold 𝓘(ℝ, ℂ) ∞ S] in
/-- A disc restricted to a smaller open set is a disc. -/
theorem mono (h : IsDisc ψ O) {O' : Set ℂ} (hO' : IsOpen O') (hsub : O' ⊆ O) : IsDisc ψ O' :=
  ⟨hO', h.contMDiffOn.mono hsub, h.injOn.mono hsub, fun z hz => h.det_pos z (hsub hz)⟩

/-- A disc is a local diffeomorphism at every point of its domain. -/
theorem isLocalDiffeomorphAt (h : IsDisc ψ O) {z : ℂ} (hz : z ∈ O) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ψ z := by
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint ?_ (bijective_of_det_ne_zero (h.det_pos z hz).ne')
  filter_upwards [h.isOpen.mem_nhds hz] with y hy using
    h.contMDiffOn.contMDiffAt (h.isOpen.mem_nhds hy)

/-- The image of an open subset of the domain of a disc is open. -/
theorem isOpen_image (h : IsDisc ψ O) {U : Set ℂ} (hU : IsOpen U) (hUO : U ⊆ O) :
    IsOpen (ψ '' U) :=
  Manifold.isOpen_image_of_isLocalDiffeomorphAt hU fun _ hz => h.isLocalDiffeomorphAt (hUO hz)

omit [IsManifold 𝓘(ℝ, ℂ) ∞ S] in
/-- The derivative of a disc exists at every point of its domain. -/
theorem mdifferentiableAt (h : IsDisc ψ O) {z : ℂ} (hz : z ∈ O) :
    MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ z :=
  (h.contMDiffOn.contMDiffAt (h.isOpen.mem_nhds hz)).mdifferentiableAt (by simp)

end IsDisc

omit [IsManifold 𝓘(ℝ, ℂ) ∞ S] in
/-- A self-map of the surface that is read between two discs as a plane map `θ` of positive
Jacobian determinant has positive determinant. -/
theorem det_mfderiv_pos_of_comp_disc {ψ ψ' : ℂ → S} {O O' : Set ℂ} (hψ : IsDisc ψ O)
    (hψ' : IsDisc ψ' O') {f : S → S} {θ : ℂ → ℂ} {z : ℂ} (hz : z ∈ O) (hθz : θ z ∈ O')
    (hf : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f (ψ z)) (hθ : DifferentiableAt ℝ θ z)
    (hdet : 0 < (fderiv ℝ θ z).det) (heq : f ∘ ψ =ᶠ[𝓝 z] ψ' ∘ θ) :
    0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f (ψ z) : ℂ →L[ℝ] ℂ).det := by
  let A : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f (ψ z)
  let B : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ z
  let C : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ' (θ z)
  let T : ℂ →L[ℝ] ℂ := fderiv ℝ θ z
  have e : A.comp B = C.comp T := by
    have h1 := mfderiv_comp z hf (hψ.mdifferentiableAt hz)
    have h2 := mfderiv_comp z (hψ'.mdifferentiableAt hθz) hθ.mdifferentiableAt
    rw [mfderiv_eq_fderiv] at h2
    exact h1.symm.trans (heq.mfderiv_eq.trans h2)
  have h3 : A.det * B.det = C.det * T.det := by rw [← det_comp, e, det_comp]
  have h4 : 0 < A.det * B.det := h3 ▸ mul_pos (hψ'.det_pos _ hθz) hdet
  exact pos_of_mul_pos_left h4 (hψ.det_pos z hz).le

variable [T2Space S]

/-- **Implanting an isotopy of the plane.**  The last stage of a family supported in a subset
`U` of the domain of a disc is read through the disc as a diffeomorphism of the surface with
positive determinant, which fixes the points outside the image of `U`. -/
theorem exists_diffeomorph_of_supportedFamily {ψ : ℂ → S} {O : Set ℂ} (hψ : IsDisc ψ O)
    {U : Set ℂ} (hU : U ⊆ O) {Θ : ℝ → ℂ → ℂ} (hΘ : Manifold.IsSupportedFamily U Θ) :
    ∃ Ψ : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S,
      (∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Ψ x : ℂ →L[ℝ] ℂ).det) ∧
      (∀ z ∈ O, Ψ (ψ z) = ψ (Θ 1 z)) ∧ ∀ x ∉ ψ '' U, Ψ x = x := by
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  have hO := hψ.isOpen
  have hloc : ∀ z ∈ O, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ψ z := fun z hz =>
    hψ.isLocalDiffeomorphAt hz
  have hsm : ∀ {T : ℝ → ℂ → ℂ}, Manifold.IsSupportedFamily U T →
      ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (Manifold.implantOn ψ O (T 1)) := by
    intro T hT
    obtain ⟨C, hC, hCU, hid⟩ := hT.2.2.2
    exact (Manifold.contMDiff_implantOn hO hloc hψ.injOn hC (hCU.trans hU)
      (h := fun p : ℝ × ℂ => T p.1 p.2) hT.1 hid
      (fun t z hz => (hT.mono hU).mapsTo t hz)).comp
      ((contMDiff_const (c := (1 : ℝ))).prodMk contMDiff_id)
  have hmaps : ∀ {T : ℝ → ℂ → ℂ}, Manifold.IsSupportedFamily U T → MapsTo (T 1) O O :=
    fun hT => (hT.mono hU).mapsTo 1
  have hcomp : ∀ {T T' : ℝ → ℂ → ℂ}, Manifold.IsSupportedFamily U T →
      (∀ z, T' 1 (T 1 z) = z) → ∀ x,
      Manifold.implantOn ψ O (T' 1) (Manifold.implantOn ψ O (T 1) x) = x := by
    intro T T' hT he x
    by_cases hx : x ∈ ψ '' O
    · obtain ⟨z, hz, rfl⟩ := hx
      rw [Manifold.implantOn_apply hψ.injOn _ hz,
        Manifold.implantOn_apply hψ.injOn _ (hmaps hT hz), he]
    · rw [Manifold.implantOn_of_notMem _ hx, Manifold.implantOn_of_notMem _ hx]
  let Ψ : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S :=
    { toFun := Manifold.implantOn ψ O (Θ 1)
      invFun := Manifold.implantOn ψ O (Θ' 1)
      left_inv := hcomp hΘ fun z => (hinv 1 z).1
      right_inv := hcomp hΘ' fun z => (hinv 1 z).2
      contMDiff_toFun := hsm hΘ
      contMDiff_invFun := hsm hΘ' }
  have happ : ∀ z ∈ O, Ψ (ψ z) = ψ (Θ 1 z) := fun z hz =>
    Manifold.implantOn_apply hψ.injOn _ hz
  obtain ⟨C, hC, hCU, hid⟩ := hΘ.2.2.2
  have hfix : ∀ x ∉ ψ '' C, Ψ x = x := fun x hx =>
    Manifold.implantOn_of_notMem_image hψ.injOn (hid 1) hx
  refine ⟨Ψ, fun x => ?_, happ, fun x hx => hfix x fun h => hx (image_mono hCU h)⟩
  by_cases hx : x ∈ ψ '' O
  · obtain ⟨z, hz, rfl⟩ := hx
    refine det_mfderiv_pos_of_comp_disc hψ hψ hz (hmaps hΘ hz)
      (Ψ.contMDiff.mdifferentiable (by simp) _)
      ((hΘ.contDiff 1).differentiable (by simp) z) (hΘ.det_fderiv_pos 1 z) ?_
    filter_upwards [hO.mem_nhds hz] with y hy using happ y hy
  · have hCc : IsClosed (ψ '' C) :=
      Manifold.isClosed_image_of_isLocalDiffeomorphAt hloc hC (hCU.trans hU)
    have hev : (Ψ : S → S) =ᶠ[𝓝 x] id := by
      filter_upwards [hCc.isOpen_compl.mem_nhds fun h => hx (image_mono (hCU.trans hU) h)]
        with y hy using hfix y hy
    rw [hev.mfderiv_eq, mfderiv_id]
    show 0 < (ContinuousLinearMap.id ℝ ℂ).det
    simp [ContinuousLinearMap.det]

/-- **The disc theorem.**  Two discs with the same centre agree near it up to a diffeomorphism
of the surface with positive determinant that fixes the points outside a given open
neighbourhood of the centre. -/
theorem exists_diffeomorph_eventuallyEq_disc {ψ₀ ψ₁ : ℂ → S} {O₀ O₁ : Set ℂ}
    (h₀ : IsDisc ψ₀ O₀) (h₁ : IsDisc ψ₁ O₁) (hm₀ : (0 : ℂ) ∈ O₀) (hm₁ : (0 : ℂ) ∈ O₁)
    (hc : ψ₀ 0 = ψ₁ 0) {W : Set S} (hW : IsOpen W) (hcW : ψ₁ 0 ∈ W) :
    ∃ Ψ : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S,
      (∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Ψ x : ℂ →L[ℝ] ℂ).det) ∧
      (∀ x ∉ W, Ψ x = x) ∧ ∀ᶠ z in 𝓝 (0 : ℂ), Ψ (ψ₀ z) = ψ₁ z := by
  -- the discs are compared in the coordinates of the first one
  set W₀ : Set ℂ := O₀ ∩ ψ₀ ⁻¹' W
  have hW₀ : IsOpen W₀ :=
    h₀.contMDiffOn.continuousOn.isOpen_inter_preimage h₀.isOpen hW
  obtain ⟨R, hR, hRsub⟩ := Metric.mem_nhds_iff.1 (hW₀.mem_nhds (x := (0 : ℂ))
    ⟨hm₀, show ψ₀ 0 ∈ W from hc ▸ hcW⟩)
  have himg : IsOpen (ψ₀ '' O₀) := h₀.isOpen_image h₀.isOpen subset_rfl
  set U : Set ℂ := O₁ ∩ ψ₁ ⁻¹' (ψ₀ '' O₀)
  have hU : IsOpen U := h₁.contMDiffOn.continuousOn.isOpen_inter_preimage h₁.isOpen himg
  have h0U : (0 : ℂ) ∈ U := ⟨hm₁, 0, hm₀, hc⟩
  set G : ℂ → ℂ := fun z => invFunOn ψ₀ O₀ (ψ₁ z)
  have hGO : ∀ z ∈ U, G z ∈ O₀ := fun z hz => invFunOn_mem hz.2
  have hGeq : ∀ z ∈ U, ψ₀ (G z) = ψ₁ z := fun z hz => invFunOn_eq hz.2
  have hG : ContDiffOn ℝ ∞ G U := by
    refine contMDiffOn_iff_contDiffOn.1 fun z hz => ?_
    obtain ⟨y, hy, hyz⟩ := hz.2
    have h : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (invFunOn ψ₀ O₀) (ψ₁ z) := hyz ▸
      (Manifold.isLocalDiffeomorphAt_invFunOn h₀.isOpen h₀.injOn hy
        (h₀.isLocalDiffeomorphAt hy)).contMDiffAt
    exact (h.comp z (h₁.contMDiffOn.contMDiffAt (h₁.isOpen.mem_nhds hz.1))).contMDiffWithinAt
  have hG0 : G 0 = 0 := by
    show invFunOn ψ₀ O₀ (ψ₁ 0) = 0
    rw [← hc, h₀.injOn.leftInvOn_invFunOn hm₀]
  have hdet : 0 < (fderiv ℝ G 0).det := by
    have hd : DifferentiableAt ℝ G 0 :=
      (hG.contDiffAt (hU.mem_nhds h0U)).differentiableAt (by simp)
    let A : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ₀ (G 0)
    let B : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ₁ 0
    have e : B = A.comp (fderiv ℝ G 0) := by
      have h1 : ψ₀ ∘ G =ᶠ[𝓝 0] ψ₁ := by
        filter_upwards [hU.mem_nhds h0U] with z hz using hGeq z hz
      have h2 := mfderiv_comp (0 : ℂ) (h₀.mdifferentiableAt (hGO 0 h0U)) hd.mdifferentiableAt
      rw [mfderiv_eq_fderiv] at h2
      exact h1.mfderiv_eq.symm.trans h2
    have h3 : 0 < A.det * (fderiv ℝ G 0).det := by
      rw [← det_comp, ← e]
      exact h₁.det_pos 0 hm₁
    exact pos_of_mul_pos_right h3 (h₀.det_pos _ (hGO 0 h0U)).le
  obtain ⟨Θ, hΘ, -, hΘG⟩ := Manifold.exists_supportedFamily_germ hU h0U hG hG0 hdet hR
  obtain ⟨Ψ, hΨd, hΨ, hΨfix⟩ := exists_diffeomorph_of_supportedFamily h₀
    (fun z hz => (hRsub hz).1) hΘ
  refine ⟨Ψ, hΨd, fun x hx => hΨfix x ?_, ?_⟩
  · rintro ⟨z, hz, rfl⟩
    exact hx (hRsub hz).2
  · filter_upwards [hΘG, h₀.isOpen.mem_nhds hm₀, hU.mem_nhds h0U] with z hz hz0 hzU
    rw [hΨ z hz0, hz, hGeq z hzU]

end FloerAnalysis.BP
