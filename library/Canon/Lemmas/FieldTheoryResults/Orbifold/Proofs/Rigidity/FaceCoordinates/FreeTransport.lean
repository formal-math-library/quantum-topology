/-
A change in a collar, and a curve straightened by it.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.FaceCoordinates.FreeShift

/-!
# A change in a collar

A change of the half space with small support, carried by coordinates, is a homeomorphism of the
space that keeps the boundary.  In the changed coordinates a curve that ran over a point of the
surface is straightened at its end.

## Main results

* `FieldTheoryResults.Orbifold.Rigidity.FaceCoordinates.exists_collar_change`
* `FieldTheoryResults.Orbifold.Rigidity.FaceCoordinates.exists_straightened_end`
-/

open Set Filter Metric Function RibbonGraphB
open scoped Topology ContDiff

noncomputable section

namespace FieldTheoryResults.Orbifold.Rigidity.FaceCoordinates

/-- A homeomorphism at rest outside a ball keeps it. -/
theorem norm_le_of_fixed {K : (ℝ × ℝ × ℝ) ≃ₜ ℝ × ℝ × ℝ} {ρ : ℝ}
    (hK : ∀ x, ρ < ‖x‖ → K x = x) {x : ℝ × ℝ × ℝ} (hx : ‖x‖ ≤ ρ) : ‖K x‖ ≤ ρ := by
  by_contra h
  exact h ((K.injective (hK _ (not_le.1 h))).symm ▸ hx)

/-- **A change of the half ball carried into the space.** -/
theorem exists_collar_change {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {B : Set X} {C : ℝ × ℝ × ℝ → X} {coord : X → ℝ × ℝ × ℝ} {R : ℝ}
    (hcoord : ∀ p ∈ ball (0 : ℝ × ℝ × ℝ) R, 0 ≤ p.2.2 → coord (C p) = p)
    (hopen : IsOpen (C '' (ball (0 : ℝ × ℝ × ℝ) R ∩ {p | 0 ≤ p.2.2})))
    (hC : ContinuousOn C (ball (0 : ℝ × ℝ × ℝ) R ∩ {p | 0 ≤ p.2.2}))
    (hcoordc : ContinuousOn coord (C '' (ball (0 : ℝ × ℝ × ℝ) R ∩ {p | 0 ≤ p.2.2})))
    (hB : ∀ p ∈ ball (0 : ℝ × ℝ × ℝ) R, 0 ≤ p.2.2 → (C p ∈ B ↔ p.2.2 = 0))
    {K : (ℝ × ℝ × ℝ) ≃ₜ ℝ × ℝ × ℝ} {ρ : ℝ} (hρ : ρ < R) (hK : ∀ x, ρ < ‖x‖ → K x = x)
    (hpos : ∀ x, 0 < x.2.2 ↔ 0 < (K x).2.2) (hnonneg : ∀ x, 0 ≤ x.2.2 ↔ 0 ≤ (K x).2.2) :
    ∃ e : X ≃ₜ X, e '' B = B ∧
      (∀ p ∈ ball (0 : ℝ × ℝ × ℝ) R, 0 ≤ p.2.2 → e (C p) = C (K.symm p)) ∧
      ∀ x ∉ C '' (closedBall (0 : ℝ × ℝ × ℝ) ρ ∩ {p | 0 ≤ p.2.2}), e x = x := by
  classical
  set H : Set (ℝ × ℝ × ℝ) := {p | 0 ≤ p.2.2}
  have hKb : ∀ p ∈ ball (0 : ℝ × ℝ × ℝ) R, K p ∈ ball (0 : ℝ × ℝ × ℝ) R := fun p hp => by
    rcases le_or_gt ‖p‖ ρ with h | h
    · exact mem_ball_zero_iff.2 ((norm_le_of_fixed hK h).trans_lt hρ)
    · rwa [hK p h]
  have hKfix' : ∀ x, ρ < ‖x‖ → K.symm x = x := fun x hx => by
    conv_lhs => rw [← hK x hx, K.symm_apply_apply]
  have hKb' : ∀ p ∈ ball (0 : ℝ × ℝ × ℝ) R, K.symm p ∈ ball (0 : ℝ × ℝ × ℝ) R := fun p hp => by
    rcases le_or_gt ‖p‖ ρ with h | h
    · exact mem_ball_zero_iff.2 ((norm_le_of_fixed (K := K.symm) hKfix' h).trans_lt hρ)
    · rwa [hKfix' p h]
  have hH : ∀ p, 0 ≤ p.2.2 → 0 ≤ (K.symm p).2.2 := fun p hp =>
    (hnonneg _).2 (by rwa [K.apply_symm_apply])
  set L : Set X := C '' (closedBall (0 : ℝ × ℝ × ℝ) ρ ∩ H)
  have hLb : closedBall (0 : ℝ × ℝ × ℝ) ρ ∩ H ⊆ ball 0 R ∩ H :=
    inter_subset_inter_left _ (closedBall_subset_ball hρ)
  have hL : IsClosed L := (((isCompact_closedBall (0 : ℝ × ℝ × ℝ) ρ).inter_right
    (isClosed_le continuous_const (by fun_prop))).image_of_continuousOn (hC.mono hLb)).isClosed
  set f : X → X := fun x => if x ∈ C '' (ball (0 : ℝ × ℝ × ℝ) R ∩ H) then C (K.symm (coord x))
    else x
  have hf : ∀ p ∈ ball (0 : ℝ × ℝ × ℝ) R, 0 ≤ p.2.2 → f (C p) = C (K.symm p) := fun p hp hp0 => by
    simp only [f, hcoord p hp hp0,
      if_pos (mem_image_of_mem C (show p ∈ ball (0 : ℝ × ℝ × ℝ) R ∩ H from ⟨hp, hp0⟩))]
  have hout : ∀ x ∉ L, f x = x := fun x hx => by
    by_cases h : x ∈ C '' (ball (0 : ℝ × ℝ × ℝ) R ∩ H)
    · obtain ⟨p, ⟨hp, hp0⟩, rfl⟩ := h
      rw [hf p hp hp0, hKfix' p (not_le.1 fun h' =>
        hx ⟨p, ⟨mem_closedBall_zero_iff.2 h', hp0⟩, rfl⟩)]
    · exact if_neg h
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun x => by
    by_cases h : x ∈ C '' (ball (0 : ℝ × ℝ × ℝ) R ∩ H)
    · have hmaps : MapsTo (fun x => K.symm (coord x)) (C '' (ball (0 : ℝ × ℝ × ℝ) R ∩ H))
          (ball (0 : ℝ × ℝ × ℝ) R ∩ H) := by
        rintro _ ⟨p, ⟨hp, hp0⟩, rfl⟩
        simp only [hcoord p hp hp0]
        exact ⟨hKb' p hp, hH p hp0⟩
      exact ((hC.comp (K.symm.continuous.comp_continuousOn hcoordc) hmaps).continuousAt
        (hopen.mem_nhds h)).congr
          (eventually_of_mem (hopen.mem_nhds h) fun y hy => (if_pos hy).symm)
    · exact continuousAt_id.congr (eventually_of_mem
        (hL.isOpen_compl.mem_nhds fun h' => h (image_mono hLb h')) fun y hy => (hout y hy).symm)
  have hbij : Bijective f := by
    refine ⟨fun x y e => ?_, fun x => ?_⟩
    · by_cases hx : x ∈ C '' (ball (0 : ℝ × ℝ × ℝ) R ∩ H) <;>
        by_cases hy : y ∈ C '' (ball (0 : ℝ × ℝ × ℝ) R ∩ H)
      · obtain ⟨p, ⟨hp, hp0⟩, rfl⟩ := hx
        obtain ⟨p', ⟨hp', hp0'⟩, rfl⟩ := hy
        rw [hf p hp hp0, hf p' hp' hp0'] at e
        have := congrArg coord e
        rw [hcoord _ (hKb' p hp) (hH p hp0), hcoord _ (hKb' p' hp') (hH p' hp0')] at this
        rw [K.symm.injective this]
      · obtain ⟨p, ⟨hp, hp0⟩, rfl⟩ := hx
        rw [hf p hp hp0, show f y = y from if_neg hy] at e
        exact absurd (e ▸ mem_image_of_mem C
          (show K.symm p ∈ ball (0 : ℝ × ℝ × ℝ) R ∩ H from ⟨hKb' p hp, hH p hp0⟩)) hy
      · obtain ⟨p, ⟨hp, hp0⟩, rfl⟩ := hy
        rw [hf p hp hp0, show f x = x from if_neg hx] at e
        exact absurd (e.symm ▸ mem_image_of_mem C
          (show K.symm p ∈ ball (0 : ℝ × ℝ × ℝ) R ∩ H from ⟨hKb' p hp, hH p hp0⟩)) hx
      · rwa [show f x = x from if_neg hx, show f y = y from if_neg hy] at e
    · by_cases hx : x ∈ C '' (ball (0 : ℝ × ℝ × ℝ) R ∩ H)
      · obtain ⟨p, ⟨hp, hp0⟩, rfl⟩ := hx
        exact ⟨C (K p), by rw [hf _ (hKb p hp) ((hnonneg p).1 hp0), K.symm_apply_apply]⟩
      · exact ⟨x, if_neg hx⟩
  refine ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hbij) hfc, ?_, hf, hout⟩
  have hmem : ∀ x, f x ∈ B ↔ x ∈ B := fun x => by
    by_cases hx : x ∈ C '' (ball (0 : ℝ × ℝ × ℝ) R ∩ H)
    · obtain ⟨p, ⟨hp, hp0⟩, rfl⟩ := hx
      rw [hf p hp hp0, hB _ (hKb' p hp) (hH p hp0), hB p hp hp0]
      refine ⟨fun h => le_antisymm (not_lt.1 fun h' => ?_) hp0, fun h => ?_⟩
      · have := (hpos (K.symm p)).2 (by rwa [K.apply_symm_apply])
        rw [h] at this
        exact lt_irrefl _ this
      · refine le_antisymm (not_lt.1 fun h' => ?_) (hH p hp0)
        have := (hpos _).1 h'
        rw [K.apply_symm_apply, h] at this
        exact lt_irrefl _ this
    · rw [show f x = x from if_neg hx]
  refine Subset.antisymm ?_ fun x hx => ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact (hmem x).2 hx
  · obtain ⟨y, rfl⟩ := hbij.2 x
    exact ⟨y, (hmem y).1 hx, rfl⟩

/-- **The straightened end of a curve.**  A curve that the coordinates `Φ` show over the origin,
framed by the first direction, is continued in the coordinates changed by `Ψ⁻¹ ∘ K` by a curve
that keeps falling framed by the sheets and ends as the axis. -/
theorem exists_straightened_end {Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {Ψ K : (ℝ × ℝ × ℝ) ≃ₜ ℝ × ℝ × ℝ}
    {R₁ R₂ ρ : ℝ} (hR₁ : 0 < R₁) (hKfix : ∀ x, ρ < ‖x‖ → K x = x)
    (hΨpos : ∀ x, 0 < x.2.2 ↔ 0 < (Ψ x).2.2) (hKpos : ∀ x, 0 < x.2.2 ↔ 0 < (K x).2.2)
    (hΨ : ∀ x ∈ ball (0 : ℝ × ℝ × ℝ) R₁, 0 ≤ x.2.2 → Ψ x = Φ x)
    (hKΦ : ∀ᶠ x in 𝓝 (0 : ℝ × ℝ × ℝ), 0 ≤ x.2.2 → K x = Φ x)
    (hsmall : ∀ p ∈ ball (0 : ℝ × ℝ × ℝ) R₂, Ψ.symm p ∈ ball (0 : ℝ × ℝ × ℝ) R₁)
    (hKb : ρ < R₂)
    (hE : ∀ p ∈ ball (0 : ℝ × ℝ × ℝ) R₂, 0 < p.2.2 → ContDiffAt ℝ 1 (Ψ.symm ∘ K) p ∧
      IsAdvancing (fderiv ℝ (Ψ.symm ∘ K) p (0, 0, 1)) (fderiv ℝ (Ψ.symm ∘ K) p (1, 0, 0)))
    {w N : ℝ → ℝ × ℝ × ℝ} {σ : ℝ → ℝ} {l₀ m : ℝ} (hl₀ : l₀ < m) (hm : m < 1)
    (hw : ∀ u ∈ Icc l₀ m, w u ∈ ball (0 : ℝ × ℝ × ℝ) R₁ ∧ 0 ≤ (w u).2.2 ∧
      Φ (w u) = (0, 0, σ u))
    (hσ : ContDiffOn ℝ 1 σ (Icc l₀ 1)) (hσd : ∀ u ∈ Icc l₀ 1, derivWithin σ (Icc l₀ 1) u < 0)
    (hσR : ∀ u ∈ Icc l₀ 1, σ u < R₂) (hσ1 : σ 1 = 0) (hσ0 : ∀ u ∈ Ico l₀ 1, 0 < σ u)
    (hσρ : ∀ u ∈ Icc l₀ m, ρ < σ u)
    (hN : ∀ u ∈ Icc l₀ m, fderiv ℝ Φ (w u) (N u) = (1, 0, 0))
    (hΦd : ∀ u ∈ Icc l₀ m, DifferentiableAt ℝ Φ (w u)) :
    ∃ w' x' : ℝ → ℝ × ℝ × ℝ, ContDiffOn ℝ 1 w' (Icc l₀ 1) ∧ ContinuousOn x' (Ico l₀ 1) ∧
      (∀ u ∈ Icc l₀ m, w' u = w u ∧ x' u = N u) ∧
      (∀ u ∈ Icc l₀ 1, w' u = Ψ.symm (K (0, 0, σ u)) ∧ w' u ∈ ball (0 : ℝ × ℝ × ℝ) R₁) ∧
      (∀ u ∈ Ico l₀ 1, 0 < (w' u).2.2) ∧ (w' 1).2.2 = 0 ∧
      (∀ u ∈ Icc l₀ 1, (derivWithin w' (Icc l₀ 1) u).2.2 < 0) ∧
      (∀ u ∈ Ico l₀ 1, det3 (derivWithin w' (Icc l₀ 1) u) sheetDir (x' u) < 0 ∧
        x' u = fderiv ℝ (Ψ.symm ∘ K) (0, 0, σ u) (1, 0, 0)) ∧
      ∀ᶠ u in 𝓝[Icc l₀ 1] 1, w' u = (0, 0, σ u) ∧ (u < 1 → x' u = (1, 0, 0)) := by
  set E : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := Ψ.symm ∘ K with hEdef
  set ax : ℝ → ℝ × ℝ × ℝ := fun u => (0, 0, σ u)
  have hlt : l₀ < 1 := hl₀.trans hm
  have hud := uniqueDiffOn_Icc hlt
  have hax : ContDiffOn ℝ 1 ax (Icc l₀ 1) :=
    contDiffOn_const.prodMk (contDiffOn_const.prodMk hσ)
  have hnorm : ∀ u ∈ Icc l₀ 1, ‖ax u‖ = σ u := fun u hu => by
    have h0 : 0 ≤ σ u := by
      rcases hu.2.lt_or_eq with h | h
      · exact (hσ0 u ⟨hu.1, h⟩).le
      · rw [h, hσ1]
    simp [ax, Prod.norm_def, abs_of_nonneg h0, h0]
  have hmem : ∀ u ∈ Icc l₀ 1, ax u ∈ ball (0 : ℝ × ℝ × ℝ) R₂ := fun u hu => by
    rw [mem_ball_zero_iff, hnorm u hu]
    exact hσR u hu
  have hEball : ∀ p ∈ ball (0 : ℝ × ℝ × ℝ) R₂, E p ∈ ball (0 : ℝ × ℝ × ℝ) R₁ := fun p hp => by
    refine hsmall _ ?_
    rcases le_or_gt ‖p‖ ρ with h | h
    · exact mem_ball_zero_iff.2 ((norm_le_of_fixed hKfix h).trans_lt hKb)
    · rwa [hKfix p h]
  -- near the end nothing is left to do
  have hone : ∀ᶠ p in 𝓝 (0 : ℝ × ℝ × ℝ), 0 ≤ p.2.2 → E p = p := by
    filter_upwards [hKΦ, ball_mem_nhds (0 : ℝ × ℝ × ℝ) hR₁] with p hp hp₁ hp0
    show Ψ.symm (K p) = p
    rw [hp hp0, ← hΨ p hp₁ hp0, Ψ.symm_apply_apply]
  have hnear : ∀ᶠ u in 𝓝[Icc l₀ 1] 1, ∀ᶠ p in 𝓝 (ax u), 0 ≤ p.2.2 → E p = p := by
    have ht : Tendsto ax (𝓝[Icc l₀ 1] 1) (𝓝 0) := by
      have h := (hax.continuousOn 1 (right_mem_Icc.2 hlt.le)).tendsto
      rwa [show ax 1 = 0 by simp [ax, hσ1]] at h
    exact ht.eventually hone.eventually_nhds
  have hEw : ∀ u ∈ Icc l₀ m, E (ax u) = w u ∧ fderiv ℝ E (ax u) (1, 0, 0) = N u := fun u hu => by
    have hu1 : u ∈ Icc l₀ 1 := ⟨hu.1, hu.2.trans hm.le⟩
    have hρu : ρ < ‖ax u‖ := hnorm u hu1 ▸ hσρ u hu
    obtain ⟨h1, h2, h3⟩ := hw u hu
    have hΨw : Ψ (w u) = ax u := (hΨ _ h1 h2).trans h3
    have hEe : E (ax u) = w u := by
      show Ψ.symm (K (ax u)) = w u
      rw [hKfix _ hρu, ← hΨw, Ψ.symm_apply_apply]
    refine ⟨hEe, ?_⟩
    have h0 : 0 < σ u := hσ0 u ⟨hu.1, hu.2.trans_lt hm⟩
    have hd := ((hE _ (hmem u hu1) h0).1.differentiableAt one_ne_zero).hasFDerivAt
    have hpos : 0 < (w u).2.2 := (hΨpos _).2 (by rw [hΨw]; exact h0)
    have hid : Φ ∘ E =ᶠ[𝓝 (ax u)] id := by
      filter_upwards [(continuous_norm.tendsto _).eventually (lt_mem_nhds hρu),
        isOpen_ball.mem_nhds (hmem u hu1), halfSpace_mem_nhds (x := ax u) h0,
        (hE _ (hmem u hu1) h0).1.continuousAt.eventually_mem
          (halfSpace_mem_nhds (show 0 < (E (ax u)).2.2 by rw [hEe]; exact hpos))]
          with p hp hpR hp0 hp1
      show Φ (E p) = p
      rw [← hΨ _ (hEball p hpR) hp1]
      show Ψ (Ψ.symm (K p)) = p
      rw [Ψ.apply_symm_apply, hKfix p hp]
    have hcomp := ((hEe.symm ▸ (hΦd u hu).hasFDerivAt :
      HasFDerivAt Φ (fderiv ℝ Φ (w u)) (E (ax u))).comp (ax u) hd).fderiv
    rw [hid.fderiv_eq, fderiv_id] at hcomp
    have hinj : Injective (fderiv ℝ E (ax u)) := fun x y hxy => by
      have hx := congrArg (fun A : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ => A x) hcomp
      have hy := congrArg (fun A : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ => A y) hcomp
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hxy] at hx hy
      exact hx.trans hy.symm
    obtain ⟨y, hy⟩ := (LinearMap.injective_iff_surjective
      (f := (fderiv ℝ E (ax u)).toLinearMap)).1 hinj (N u)
    have hy' := congrArg (fun A : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ => A y) hcomp
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hy'
    change fderiv ℝ E (ax u) y = N u at hy
    rw [hy, hN u hu] at hy'
    rw [← hy', hy]
  have hdax : ∀ u ∈ Icc l₀ 1, HasDerivWithinAt ax (0, 0, derivWithin σ (Icc l₀ 1) u)
      (Icc l₀ 1) u := fun u hu =>
    (hasDerivWithinAt_const u (Icc l₀ 1) (0 : ℝ)).prodMk ((hasDerivWithinAt_const u (Icc l₀ 1)
      (0 : ℝ)).prodMk ((hσ.differentiableOn one_ne_zero) u hu).hasDerivWithinAt)
  have hwd : ∀ u ∈ Ico l₀ 1, HasDerivWithinAt (E ∘ ax)
      (derivWithin σ (Icc l₀ 1) u • fderiv ℝ E (ax u) (0, 0, 1)) (Icc l₀ 1) u := fun u hu => by
    have h := ((hE _ (hmem u (Ico_subset_Icc_self hu)) (hσ0 u hu)).1.differentiableAt
      one_ne_zero).hasFDerivAt.comp_hasDerivWithinAt u (hdax u (Ico_subset_Icc_self hu))
    refine h.congr_deriv ?_
    rw [← map_smul]
    congr 1
    simp
  have hend : (E ∘ ax) =ᶠ[𝓝[Icc l₀ 1] 1] ax := by
    filter_upwards [hnear, self_mem_nhdsWithin] with u hu hu'
    refine hu.self_of_nhds ?_
    show 0 ≤ σ u
    rw [← hnorm u hu']
    exact norm_nonneg _
  have h1 : E (ax 1) = ax 1 := hend.self_of_nhdsWithin (right_mem_Icc.2 hlt.le)
  refine ⟨E ∘ ax, fun u => fderiv ℝ E (ax u) (1, 0, 0), fun u hu => ?_, fun u hu => ?_,
    fun u hu => hEw u hu, fun u hu => ⟨rfl, hEball _ (hmem u hu)⟩,
    fun u hu => (hΨpos _).2 (by
      show 0 < (Ψ (Ψ.symm (K (ax u)))).2.2
      rw [Ψ.apply_symm_apply]
      exact (hKpos _).1 (hσ0 u hu)), ?_, fun u hu => ?_, fun u hu => ?_, ?_⟩
  · rcases hu.2.lt_or_eq with h | rfl
    · exact (hE _ (hmem u hu) (hσ0 u ⟨hu.1, h⟩)).1.comp_contDiffWithinAt u (hax u hu)
    · exact (hax 1 hu).congr_of_eventuallyEq hend h1
  · have hc := ((hE _ (hmem u (Ico_subset_Icc_self hu)) (hσ0 u hu)).1.fderiv_right
      (m := 0) le_rfl).continuousAt
    exact (hc.clm_apply continuousAt_const).comp_continuousWithinAt
      ((hax.continuousOn u (Ico_subset_Icc_self hu)).mono Ico_subset_Icc_self)
  · show (E (ax 1)).2.2 = 0
    rw [h1]
    exact hσ1
  · rcases hu.2.lt_or_eq with h | rfl
    · rw [(hwd u ⟨hu.1, h⟩).derivWithin (hud u hu)]
      simp only [Prod.smul_snd, smul_eq_mul]
      exact mul_neg_of_neg_of_pos (hσd u hu) (hE _ (hmem u hu) (hσ0 u ⟨hu.1, h⟩)).2.1
    · rw [hend.derivWithin_eq h1, (hdax 1 hu).derivWithin (hud 1 hu)]
      exact hσd 1 hu
  · refine ⟨?_, rfl⟩
    rw [(hwd u hu).derivWithin (hud u (Ico_subset_Icc_self hu))]
    have hneg := hσd u (Ico_subset_Icc_self hu)
    obtain ⟨-, hd⟩ := (hE _ (hmem u (Ico_subset_Icc_self hu)) (hσ0 u hu)).2
    have e : ∀ (s : ℝ) (x y z : ℝ × ℝ × ℝ), det3 (s • x) y z = s * det3 x y z := fun s x y z => by
      simp [det3]
      ring
    rw [e]
    exact mul_neg_of_neg_of_pos hneg hd
  · filter_upwards [hend, hnear, self_mem_nhdsWithin] with u hu hu2 hu3
    refine ⟨hu, fun h => ?_⟩
    have h0 : 0 < σ u := hσ0 u ⟨hu3.1, h⟩
    have hid : E =ᶠ[𝓝 (ax u)] id := by
      filter_upwards [hu2, halfSpace_mem_nhds (x := ax u) h0] with p hp hp0 using hp hp0
    show fderiv ℝ E (ax u) (1, 0, 0) = _
    rw [hid.fderiv_eq, fderiv_id]
    rfl

end FieldTheoryResults.Orbifold.Rigidity.FaceCoordinates

end
