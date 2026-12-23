/-
The change of coordinates at one free face.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.FaceCoordinates.FaceSupports
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.FaceCoordinates.FreeDepth
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.FaceCoordinates.FreeGerm
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.FaceCoordinates.FreeTrace
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.FaceCoordinates.FreeTrack
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.FaceCoordinates.FreeTransport
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.FaceCoordinates.FreeWindow

/-!
# One free face

At a face that lies in a collar, where a trace runs into the barycentre along a segment of the
collar, a small change of the space makes the chart the product of the collar and a smooth chart
of the surface.  The trace then ends on the axis of the face, and the change is on the surface
the last map of a smoothing track.

Route: the germ of the face in the collar is cut off in a small half ball; the changed end of the
trace is the image of the axis, run by a depth that ends linearly.

## Main results

* `FieldTheoryResults.Orbifold.Rigidity.FaceCoordinates.exists_collar_straightening`
-/

open Set Filter Metric Function
open DefectTQFT DefectTQFT.TetraSystem DefectTQFT.DualModel DGGPR
open scoped Topology ContDiff Manifold

noncomputable section

universe u

namespace FieldTheoryResults.Orbifold.Rigidity.FaceCoordinates

/-- The closed half space is the closure of the open one. -/
theorem closure_depth_pos :
    closure {x : ℝ × ℝ × ℝ | 0 < x.2.2} = {x | 0 ≤ x.2.2} := by
  have h := (isOpenMap_snd.comp isOpenMap_snd).preimage_closure_eq_closure_preimage
    (f := fun x : ℝ × ℝ × ℝ => x.2.2) (by fun_prop) (Ioi (0 : ℝ))
  rw [closure_Ioi] at h
  exact h.symm

/-- A homeomorphism that keeps the open half space keeps the closed one. -/
theorem depth_nonneg_iff_of_pos_iff (K : (ℝ × ℝ × ℝ) ≃ₜ ℝ × ℝ × ℝ)
    (h : ∀ x, 0 < x.2.2 ↔ 0 < (K x).2.2) (x : ℝ × ℝ × ℝ) : 0 ≤ x.2.2 ↔ 0 ≤ (K x).2.2 := by
  have e : K ⁻¹' {y | 0 < y.2.2} = {y | 0 < y.2.2} := Set.ext fun y => (h y).symm
  have e' := K.preimage_closure {y : ℝ × ℝ × ℝ | 0 < y.2.2}
  rw [e, closure_depth_pos] at e'
  exact (Set.ext_iff.1 e' x).symm

variable {C : Type u} {S₀ : DecoratedSurface C}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (2 + 1)) X]
  [CompactSpace X] [T2Space X] {B : Set X}

/-- **A free face straightened in its collar.** -/
theorem exists_collar_straightening (T : TetraSystem X B)
    {c : EuclideanHalfSpace 1 × S₀.surface.carrier → X}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c) (hinj : Injective c)
    (hbd : ∀ q, c q ∈ B ↔ Manifold.halfLineCoord q.1 = 0)
    (hC1 : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) 1 (T.chart k) closedTetrahedron)
    (hbij : ∀ k, ∀ p ∈ closedTetrahedron, Bijective (mfderivWithin 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1))
      (T.chart k) closedTetrahedron p))
    (a : Fin T.card × Fin 4) {g₀ : ℝ × ℝ → S₀.surface.carrier}
    (hg : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) 1 g₀ 0)
    (hgb : Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g₀ 0))
    (hface : ∀ᶠ y : ℝ × ℝ in 𝓝 0,
      T.chart a.1 (inward a.2 y.1 y.2 0) = c (Manifold.halfLineMk 0, g₀ y))
    {K₀ : Set (ℝ × ℝ × ℝ)} (hK₀ : IsCompact K₀) (hK₀o : K₀ ⊆ openTetrahedron)
    {z n : ℝ → ℝ × ℝ × ℝ} (hz : IsLegTrace K₀ a.2 1 z n) (hend : z 1 = faceDiffeo a.2 0)
    {μ : ℝ → ℝ}
    (hμ : ContinuousOn μ (Icc 0 1) ∧ StrictMonoOn μ (Icc 0 1) ∧ μ 0 = 0 ∧ μ 1 = 1)
    {Γ : ℝ → X} {Θ V : ℝ → EuclideanSpace ℝ (Fin (2 + 1))}
    (hΓ : ∀ l ∈ Ico (0 : ℝ) 1, T.chart a.1 (z l) = Γ (μ l))
    (hΘ : ∀ l ∈ Ico (0 : ℝ) 1,
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T.chart a.1) (z l) (n l) :
        EuclideanSpace ℝ (Fin (2 + 1))) = Θ (μ l))
    (hV : ∀ l ∈ Ico (0 : ℝ) 1, ∃ s > (0 : ℝ),
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T.chart a.1) (z l) (derivWithin z (Icc 0 1) l) :
        EuclideanSpace ℝ (Fin (2 + 1))) = s • V (μ l))
    (hcol : ∀ ε > (0 : ℝ), ∀ᶠ l in 𝓝[<] (1 : ℝ), ∃ s ∈ Ioo 0 ε,
      Γ l = c (Manifold.halfLineMk s, g₀ 0) ∧
      Θ l = mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun y => c (Manifold.halfLineMk s, y)) (g₀ 0)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g₀ 0 ((1 : ℝ), (0 : ℝ))))
    {r : ℝ} (hr : 0 < r) :
    ∃ (e : X ≃ₜ X) (z' n' : ℝ → ℝ × ℝ × ℝ) (μ' : ℝ → ℝ)
      (q : ℝ → S₀.surface.carrier → S₀.surface.carrier) (g : ℝ × ℝ → S₀.surface.carrier) (δ : ℝ),
      ((∀ x ∉ groupSupport T r a, e x = x) ∧ (∀ x ∉ range c, e x = x) ∧ e '' B = B) ∧
      (∀ k, ∀ p ∈ openTetrahedron,
        ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) 1 (e ∘ T.chart k) p ∧
          Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (e ∘ T.chart k) p)) ∧
      (ContinuousOn μ' (Icc 0 1) ∧ StrictMonoOn μ' (Icc 0 1) ∧ μ' 0 = 0 ∧ μ' 1 = 1) ∧
      (IsLegTrace K₀ a.2 1 z' n' ∧
        (∀ l ∈ Ico (0 : ℝ) 1, (e ∘ T.chart a.1) (z' l) = Γ (μ' l)) ∧
        (∀ l ∈ Ico (0 : ℝ) 1, ∃ s > (0 : ℝ),
          (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (e ∘ T.chart a.1) (z' l)
              (derivWithin z' (Icc 0 1) l) : EuclideanSpace ℝ (Fin (2 + 1))) = s • V (μ' l)) ∧
        (∀ l ∈ Ico (0 : ℝ) 1,
          (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (e ∘ T.chart a.1) (z' l) (n' l) :
            EuclideanSpace ℝ (Fin (2 + 1))) = Θ (μ' l)) ∧
        (∀ᶠ l in 𝓝[<] (1 : ℝ), z' l = faceDiffeo a.2 (0, 0, 1 - l) ∧
          ∃ b : ℝ, n' l = faceVector a.2 (1, 0, b)) ∧
        z' 1 = faceDiffeo a.2 0) ∧
      (IsSmoothingTrack S₀ q ∧
        ∀ y, e (c (Manifold.halfLineMk 0, y)) = c (Manifold.halfLineMk 0, q 1 y)) ∧
      0 < δ ∧ IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g 0 ∧ g 0 = g₀ 0 ∧
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g 0 = mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g₀ 0 ∧
      ∀ x y s : ℝ, |x| < δ → |y| < δ → 0 ≤ s → s < δ →
        e (T.chart a.1 (inward a.2 x y s)) = c (Manifold.halfLineMk s, g (x, y)) := by
  classical
  obtain ⟨hμc, hμm, hμ0, hμ1⟩ := hμ
  set j := a.2
  set Tc := T.chart a.1 with hTc
  set H : Set (ℝ × ℝ × ℝ) := {w | 0 ≤ w.2.2}
  obtain ⟨Rn, hRn, hRn12, hnear⟩ := exists_nearFace hK₀ hK₀o
  have hinT : ∀ w ∈ ball (0 : ℝ × ℝ × ℝ) Rn, 0 ≤ w.2.2 → faceDiffeo j w ∈ closedTetrahedron :=
    fun w hw h0 => (faceDiffeo_mem_openStar j (ball_subset_ball hRn12 hw) h0).1
  set M : ℝ × ℝ × ℝ → X := Tc ∘ faceDiffeo j with hM_def
  have h0Rn : (0 : ℝ × ℝ × ℝ) ∈ ball 0 Rn ∩ H := ⟨mem_ball_self hRn, le_refl (0 : ℝ)⟩
  have hsd : ContDiff ℝ ∞ (faceDiffeo j) := (faceDiffeo j).contMDiff.contDiff
  have hMc : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) 1 M (ball 0 Rn ∩ H) :=
    (hC1 a.1).comp ((hsd.of_le (by simp)).contMDiff.contMDiffOn) fun w hw => hinT w hw.1 hw.2
  have hMb : Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) M (ball 0 Rn ∩ H) 0) := by
    have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ × ℝ) (ball (0 : ℝ × ℝ × ℝ) Rn ∩ H) 0 :=
      (uniqueDiffOn_halfBall Rn 0 h0Rn).uniqueMDiffWithinAt
    have hF := hasFDerivAt_faceDiffeo j 0
    erw [mfderivWithin_comp 0 (((hC1 a.1) _ (hinT 0 h0Rn.1 h0Rn.2)).mdifferentiableWithinAt
      one_ne_zero) hF.differentiableAt.mdifferentiableAt.mdifferentiableWithinAt
      (show ball 0 Rn ∩ H ⊆ faceDiffeo j ⁻¹' closedTetrahedron from
        fun w hw => hinT w hw.1 hw.2) hu,
      mfderivWithin_eq_mfderiv hu hF.differentiableAt.mdifferentiableAt]
    rw [mfderiv_eq_fderiv, hF.fderiv]
    exact ((hbij a.1 _ (hinT 0 h0Rn.1 h0Rn.2)).1).comp (bijective_faceVector j).1
  obtain ⟨Φg, g, Rg, R, coord, D, hRg, hR, hRRn, hΦg, hRgsrc, hgg, hdg, hcoord, hopen, hsm, hCc,
      hCi, hΦc, hΦ0', hplane, hback, hD, hfix, hup⟩ :=
    exists_faceGerm hc hinj hRn hMc hMb hg hgb hface
  set C' := collarChart c g with hC'
  set Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := coord ∘ M with hΦ_def
  have hΦ0 : Φ 0 = 0 := hΦ0'
  obtain ⟨Ψ, R₁, R₂, hR₁, hR₁R, hR₂, hΨpos, hΨΦ, hsmall, hchange⟩ :=
    exists_freeEnd_shift hR hΦc hΦ0 hplane hD hfix hup
  have hΨ0 : Ψ 0 = 0 := (hΨΦ 0 (mem_ball_self hR₁) le_rfl).trans hΦ0
  have hΨnn := depth_nonneg_iff_of_pos_iff Ψ hΨpos
  have hCbij : ∀ p ∈ ball (0 : ℝ × ℝ × ℝ) Rg, 0 < p.2.2 →
      MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) C' p ∧
        Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) C' p) := fun p hp h0 =>
    ⟨(hCi p hp h0).mdifferentiableAt (by simp),
      ((hCi p hp h0).mfderivToContinuousLinearEquiv (by simp)).bijective⟩
  have hCinj : InjOn C' (ball (0 : ℝ × ℝ × ℝ) Rg ∩ H) := fun x hx y hy e => by
    rw [← hcoord x hx.1 hx.2, ← hcoord y hy.1 hy.2]
    exact congrArg coord e
  -- the ribbon in the coordinates of the collar
  have hμI : ∀ l ∈ Ico (0 : ℝ) 1, μ l ∈ Ico (0 : ℝ) 1 := fun l hl =>
    ⟨hμ0 ▸ hμm.monotoneOn (left_mem_Icc.2 zero_le_one) (Ico_subset_Icc_self hl) hl.1,
      hμ1 ▸ hμm (Ico_subset_Icc_self hl) (right_mem_Icc.2 zero_le_one) hl.2⟩
  have hμt : Tendsto μ (𝓝[<] (1 : ℝ)) (𝓝[<] (1 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h := (hμc 1 (right_mem_Icc.2 zero_le_one)).tendsto
      rw [hμ1] at h
      exact h.mono_left (nhdsWithin_le_iff.2 (Icc_mem_nhdsLT zero_lt_one))
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with l hl using (hμI l ⟨hl.1.le, hl.2⟩).2
  have hcolC : ∀ ε > (0 : ℝ), ∀ᶠ l in 𝓝[<] (1 : ℝ), ∃ s ∈ Ioo 0 ε,
      (Γ ∘ μ) l = C' (0, 0, s) ∧
      (Θ ∘ μ) l = mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) C' ((0 : ℝ), (0 : ℝ), s)
        ((1 : ℝ), (0 : ℝ), (0 : ℝ)) := by
    intro ε hε
    filter_upwards [hμt.eventually (hcol (min ε Rg) (lt_min hε hRg))] with l
      ⟨s, hs, hs1, hs2⟩
    refine ⟨s, ⟨hs.1, hs.2.trans_le (min_le_left _ _)⟩, ?_, ?_⟩
    · rw [comp_apply, hs1, ← hgg]
      rfl
    rw [comp_apply, hs2, ← hgg, ← hdg]
    set sl : ℝ × ℝ → ℝ × ℝ × ℝ := fun y => (y.1, y.2, s)
    have hsl : HasFDerivAt sl ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (0 : (ℝ × ℝ) →L[ℝ] ℝ))) 0 :=
      hasFDerivAt_fst.prodMk (hasFDerivAt_snd.prodMk (hasFDerivAt_const s (0 : ℝ × ℝ)))
    have hsb : sl 0 ∈ ball (0 : ℝ × ℝ × ℝ) Rg := by
      simpa [sl, mem_ball_zero_iff, Prod.norm_def, abs_of_pos hs.1, max_eq_right hs.1.le]
        using hs.2.trans_le (min_le_right _ _)
    have hgd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g (0 : ℝ × ℝ) :=
      (show IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g 0 from
        ⟨Φg, hRgsrc (mem_closedBall_self hRg.le), hΦg⟩).mdifferentiableAt (by simp)
    have hcd : MDifferentiableAt (𝓡 2) (𝓡∂ (2 + 1)) (fun y => c (Manifold.halfLineMk s, y))
        (g 0) :=
      (hc.mdifferentiable (by simp) _).comp (g 0)
        (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
    have hd := congrArg
      (fun L : (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) => L ((1 : ℝ), (0 : ℝ)))
      (((hCbij (sl 0) hsb hs.1).1.hasMFDerivAt.comp (0 : ℝ × ℝ) hsl.hasMFDerivAt).mfderiv.symm.trans
        ((show C' ∘ sl = (fun y => c (Manifold.halfLineMk s, y)) ∘ g from rfl) ▸
          mfderiv_comp (0 : ℝ × ℝ) hcd hgd))
    exact hd.symm
  obtain ⟨σ, l₀, hl0, hl₀1, hσC, hσ1, hσwin, hσpt⟩ :=
    exists_freeWindow (Tc := Tc) (C := C') hz hend hΦc hΦ0 hback hCinj
      (fun p hp h0 => ⟨(hCbij p hp h0).1, (hCbij p hp h0).2.1⟩) hD hfix hup
      (Γ := Γ ∘ μ) (Θ := Θ ∘ μ) hΓ hΘ hcolC hRg hR₁ hR₁R (lt_min hR₂ hRg)
  set w : ℝ → ℝ × ℝ × ℝ := fun l => (faceDiffeo j).symm (z l) with hw
  have hzw : ∀ l, faceDiffeo j (w l) = z l := fun l => (faceDiffeo j).apply_symm_apply _
  set m := (l₀ + 1) / 2 with hm
  have hl₀m : l₀ < m := by rw [hm]; linarith
  have hm1 : m < 1 := by rw [hm]; linarith
  have hmI : ∀ {l}, l ∈ Icc l₀ m → l ∈ Ico l₀ 1 := fun {l} hl => ⟨hl.1, hl.2.trans_lt hm1⟩
  have hl01 : ∀ {l}, l ∈ Icc l₀ 1 → l ∈ Icc (0 : ℝ) 1 := fun {l} hl => ⟨hl0.le.trans hl.1, hl.2⟩
  obtain ⟨hσm, hwm, -⟩ := hσpt m (hmI ⟨hl₀m.le, le_rfl⟩)
  obtain ⟨τ, hτC, hτd, hτσ, hτ1, hτlin⟩ :=
    exists_depth_join hl₀m hm1 hσC (fun l hl => (hσwin l hl).1) hσm
  have hanti : ∀ {f : ℝ → ℝ}, ContDiffOn ℝ 1 f (Icc l₀ 1) →
      (∀ l ∈ Icc l₀ 1, derivWithin f (Icc l₀ 1) l < 0) → StrictAntiOn f (Icc l₀ 1) :=
    fun {f} hf hd => strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc _ _) hf.continuousOn
      (fun l hl => ((hf.differentiableOn one_ne_zero) l (interior_subset hl)).hasDerivWithinAt.mono
        interior_subset)
      fun l hl => hd l (interior_subset hl)
  have hσanti := hanti hσC fun l hl => (hσwin l hl).1
  have hτanti := hanti hτC hτd
  have hle₀ : (l₀ : ℝ) ∈ Icc l₀ 1 := left_mem_Icc.2 hl₀1.le
  have hle₁ : (1 : ℝ) ∈ Icc l₀ 1 := right_mem_Icc.2 hl₀1.le
  have hτ0 : ∀ l ∈ Icc l₀ 1, 0 ≤ τ l := fun l hl =>
    hτ1 ▸ hτanti.antitoneOn hl hle₁ hl.2
  have hτpos : ∀ l ∈ Ico l₀ 1, 0 < τ l := fun l hl =>
    hτ1 ▸ hτanti (Ico_subset_Icc_self hl) hle₁ hl.2
  have hτle : ∀ l ∈ Icc l₀ 1, τ l ≤ σ l₀ := fun l hl =>
    hτσ (left_mem_Icc.2 hl₀m.le) ▸ hτanti.antitoneOn hle₀ hl hl.1
  have hτR : ∀ l ∈ Icc l₀ 1, τ l < R₂ ∧ τ l < Rg := fun l hl =>
    lt_min_iff.1 ((hτle l hl).trans_lt (hσwin l₀ hle₀).2.1)
  -- a radius
  obtain ⟨ρ, hρ, hρR₂, hρg, hρσ, hρΨ, hρmarks⟩ : ∃ ρ > (0 : ℝ), ρ < R₂ ∧ ρ < Rg ∧ ρ < σ m ∧
      (∀ p : ℝ × ℝ × ℝ, ‖p‖ ≤ ρ →
        Ψ.symm p ∈ ball (0 : ℝ × ℝ × ℝ) (min (min r ((w m).2.2)) R₁)) ∧
      ∀ p ∈ S₀.marks, p.pt = g 0 ∨ p.pt ∉ g '' closedBall 0 ρ := by
    set F : Set S₀.surface.carrier := MarkedPoint.pt '' {p ∈ S₀.marks | p.pt ≠ g 0}
    have hF : IsClosed F := ((S₀.finite_marks.subset (sep_subset _ _)).image _).isClosed
    have h0F : g 0 ∉ F := by
      rintro ⟨p, ⟨-, hp⟩, e⟩
      exact hp e
    have hgc : ContinuousAt g 0 := by
      have h0s : (0 : ℝ × ℝ) ∈ Φg.source := hRgsrc (mem_closedBall_self hRg.le)
      exact (Φg.contMDiffOn.continuousOn.congr hΦg).continuousAt (Φg.open_source.mem_nhds h0s)
    obtain ⟨ρ₁, hρ₁, h₁⟩ := Metric.eventually_nhds_iff_ball.1
      (hgc.eventually_mem (hF.isOpen_compl.mem_nhds h0F))
    obtain ⟨ρ₂, hρ₂, h₂⟩ := Metric.eventually_nhds_iff_ball.1
      ((Ψ.symm.continuous.tendsto' 0 0 (by
        conv_lhs => rw [← hΨ0, Homeomorph.symm_apply_apply])).eventually_mem
          (ball_mem_nhds 0 (lt_min (lt_min hr hwm) hR₁)))
    obtain ⟨ρ, hρ, hlt⟩ := exists_between
      (lt_min (lt_min (lt_min hρ₁ hρ₂) (lt_min hR₂ hRg)) hσm)
    simp only [lt_min_iff] at hlt
    obtain ⟨⟨⟨hl1, hl2⟩, hl3, hl4⟩, hl5⟩ := hlt
    refine ⟨ρ, hρ, hl3, hl4, hl5, fun p hp => h₂ p (mem_ball_zero_iff.2 (hp.trans_lt hl2)),
      fun p hp => ?_⟩
    by_contra h
    obtain ⟨hne, u, hu, e⟩ := not_or.1 h |>.imp id not_not.1
    exact h₁ u (closedBall_subset_ball hl1 hu) ⟨p, ⟨hp, hne⟩, e.symm⟩
  obtain ⟨K, b, hKfix, hKpos, hKplane, hKΦ, hKc, hKE, hb, hb0, hdb, hbs, hbd'⟩ :=
    hchange ρ hρ hρR₂
  have hKnn := depth_nonneg_iff_of_pos_iff K hKpos
  have hBC : ∀ p ∈ ball (0 : ℝ × ℝ × ℝ) Rg, 0 ≤ p.2.2 → (C' p ∈ B ↔ p.2.2 = 0) := fun p _ hp0 => by
    rw [hC', collarChart, hbd, Manifold.halfLineCoord_mk_of_nonneg hp0]
  obtain ⟨e, heB, he, heout⟩ := exists_collar_change hcoord hopen hCc.continuousOn
    (fun x hx => (hsm x hx).continuousAt.continuousWithinAt) hBC hρg hKfix hKpos hKnn
  set L : Set X := C' '' (closedBall (0 : ℝ × ℝ × ℝ) ρ ∩ H)
  have hL : IsClosed L := (((isCompact_closedBall (0 : ℝ × ℝ × ℝ) ρ).inter_right
    (isClosed_le continuous_const (by fun_prop))).image_of_continuousOn (hCc.continuousOn.mono
      (inter_subset_inter_left _ (closedBall_subset_ball hρg)))).isClosed
  -- the support, seen in the tetrahedron
  have hLM : ∀ x ∈ L, ∃ y, y ∈ ball (0 : ℝ × ℝ × ℝ) (min (min r ((w m).2.2)) R₁) ∧ 0 ≤ y.2.2 ∧
      T.faceMap a y = x := by
    rintro _ ⟨p, ⟨hp, hp0⟩, rfl⟩
    have hy := hρΨ p (mem_closedBall_zero_iff.1 hp)
    have hy1 := ball_subset_ball (min_le_right _ _) hy
    have hy0 : 0 ≤ (Ψ.symm p).2.2 := (hΨnn _).2 (by rwa [Ψ.apply_symm_apply])
    refine ⟨_, hy, hy0, ?_⟩
    have hyΦ := hΨΦ _ hy1 hy0
    rw [Ψ.apply_symm_apply] at hyΦ
    have := (hback _ (ball_subset_ball hR₁R hy1) hy0).2.2
    rw [show coord (M (Ψ.symm p)) = p from hyΦ.symm] at this
    exact this.symm
  have hLopen : ∀ k, ∀ p ∈ openTetrahedron, T.chart k p ∈ L →
      k = a.1 ∧ ∃ y ∈ ball (0 : ℝ × ℝ × ℝ) (min (min r ((w m).2.2)) R₁),
        0 < y.2.2 ∧ p = faceDiffeo j y := fun k p hp hpL => by
    obtain ⟨y, hy, hy0, e'⟩ := hLM _ hpL
    have hy' : y ∈ ball (0 : ℝ × ℝ × ℝ) Rn :=
      ball_subset_ball (hR₁R.trans hRRn) (ball_subset_ball (min_le_right _ _) hy)
    rcases T.eq_of_chart_eq_chart (openTetrahedron_subset_openStar hp)
      (faceDiffeo_mem_openStar j (ball_subset_ball hRn12 hy') hy0).1 e'.symm with
      ⟨e1, e2⟩ | ⟨i, -, -, hi, -⟩
    · refine ⟨e1, y, hy, ?_, e2⟩
      have := hp j
      rw [e2, bary_faceDiffeo_self] at this
      linarith
    · exact absurd hi (hp i).ne'
  have hnh : ∀ {p}, p ∈ openTetrahedron → closedTetrahedron ∈ 𝓝 p := fun {p} hp =>
    mem_of_superset (isOpen_openTetrahedron.mem_nhds hp) fun q hq =>
      ⟨fun i => (hq i).le, sum_bary q⟩
  have hfar : ∀ k, ∀ p ∈ openTetrahedron, T.chart k p ∉ L →
      e ∘ T.chart k =ᶠ[𝓝 p] T.chart k := fun k p hp hpL => by
    filter_upwards [(((hC1 k).continuousOn.continuousAt (hnh hp))).eventually_mem
      (hL.isOpen_compl.mem_nhds hpL)] with y hy using heout _ hy
  have hnew : ∀ y ∈ ball (0 : ℝ × ℝ × ℝ) R, 0 ≤ y.2.2 →
      e (M y) = C' (K.symm (Φ y)) := fun y hy h0 => by
    obtain ⟨h1, h2, h3⟩ := hback y hy h0
    rw [← h3]
    exact he _ h1 h2
  have hKball : ∀ p : ℝ × ℝ × ℝ, p ∈ ball (0 : ℝ × ℝ × ℝ) Rg →
      K.symm p ∈ ball (0 : ℝ × ℝ × ℝ) Rg := fun p hp => by
    rcases le_or_gt ‖p‖ ρ with h | h
    · have hK' : ∀ x, ρ < ‖x‖ → K.symm x = x := fun x hx => by
        conv_lhs => rw [← hKfix x hx, K.symm_apply_apply]
      exact mem_ball_zero_iff.2 ((norm_le_of_fixed hK' h).trans_lt hρg)
    · rwa [show K.symm p = p by conv_lhs => rw [← hKfix p h, K.symm_apply_apply]]
  -- the charts inside
  have hchart : ∀ k, ∀ p ∈ openTetrahedron,
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) 1 (e ∘ T.chart k) p ∧
        Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (e ∘ T.chart k) p) := fun k p hp => by
    have hTk := (hC1 k).contMDiffAt (hnh hp)
    have hb₀ := hbij k p ⟨fun i => (hp i).le, sum_bary p⟩
    rw [mfderivWithin_of_mem_nhds (hnh hp)] at hb₀
    by_cases hpL : T.chart k p ∈ L
    swap
    · have hev := hfar k p hp hpL
      exact ⟨hTk.congr_of_eventuallyEq hev, by rw [hev.mfderiv_eq]; exact hb₀⟩
    obtain ⟨rfl, y, hy, hy0, rfl⟩ := hLopen k p hp hpL
    have hyR : y ∈ ball (0 : ℝ × ℝ × ℝ) R :=
      ball_subset_ball hR₁R (ball_subset_ball (min_le_right _ _) hy)
    have hyH : ball (0 : ℝ × ℝ × ℝ) R ∩ H ∈ 𝓝 y :=
      inter_mem (isOpen_ball.mem_nhds hyR) (halfSpace_mem_nhds hy0)
    set A : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := Φ ∘ (faceDiffeo j).symm
    have hsy : (faceDiffeo j).symm (faceDiffeo j y) = y := (faceDiffeo j).symm_apply_apply y
    have hA : ContDiffAt ℝ 1 A (faceDiffeo j y) := by
      refine ContDiffAt.comp (faceDiffeo j y) ?_
        (((faceDiffeo j).symm.contMDiff.contDiff.of_le (by simp)).contDiffAt)
      rw [hsy]
      exact hΦc.contDiffAt hyH
    have hAy : A (faceDiffeo j y) = Φ y := congrArg Φ hsy
    obtain ⟨hΦb, hΦn, hCΦ⟩ := hback y hyR hy0.le
    have hΦpos : 0 < (Φ y).2.2 := by
      rw [← hΨΦ y (ball_subset_ball (min_le_right _ _) hy) hy0.le]
      exact (hΨpos y).1 hy0
    have hev : ∀ᶠ q in 𝓝 (faceDiffeo j y), T.chart a.1 q = C' (A q) ∧
        (e ∘ T.chart a.1) q = C' (K.symm (A q)) := by
      filter_upwards [(((faceDiffeo j).symm.continuous.tendsto' _ _ hsy)).eventually_mem hyH]
        with q hq
      have hq' := congrArg Tc ((faceDiffeo j).apply_symm_apply q)
      exact ⟨((hback _ hq.1 hq.2).2.2.trans hq').symm,
        (congrArg e hq'.symm).trans (hnew _ hq.1 hq.2)⟩
    have hev₁ : T.chart a.1 =ᶠ[𝓝 (faceDiffeo j y)] C' ∘ A := hev.mono fun q hq => hq.1
    have hA' : Bijective (fderiv ℝ A (faceDiffeo j y)) := by
      have hi : Injective (fderiv ℝ A (faceDiffeo j y)) := fun x x' hxx => hb₀.1 (by
        rw [hev₁.mfderiv_eq,
          mfderiv_comp _ (hAy.symm ▸ (hCbij _ hΦb hΦpos).1)
            (hA.differentiableAt one_ne_zero).mdifferentiableAt, mfderiv_eq_fderiv]
        exact congrArg (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) C' (A (faceDiffeo j y))) hxx)
      exact ⟨hi, (LinearMap.injective_iff_surjective
        (f := (fderiv ℝ A (faceDiffeo j y)).toLinearMap)).1 hi⟩
    set v := K.symm (Φ y)
    have hvpos : 0 < v.2.2 := (hKpos v).2 (by rwa [K.apply_symm_apply])
    have hvb : v ∈ ball (0 : ℝ × ℝ × ℝ) Rg := hKball _ hΦb
    obtain ⟨hKs, -, hKsb⟩ := contDiffAt_homeomorph_symm K (hKc v hvpos).1 (hKc v hvpos).2
    rw [K.apply_symm_apply] at hKs hKsb
    rw [← hAy] at hKs hKsb
    have hB : ContDiffAt ℝ 1 (K.symm ∘ A) (faceDiffeo j y) := hKs.comp _ hA
    have hBy : (K.symm ∘ A) (faceDiffeo j y) = v := congrArg K.symm hAy
    have hev' : (e ∘ T.chart a.1) =ᶠ[𝓝 (faceDiffeo j y)] C' ∘ (K.symm ∘ A) :=
      hev.mono fun q hq => hq.2
    have hCv : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) 1 C'
        ((K.symm ∘ A) (faceDiffeo j y)) := by
      rw [hBy]
      exact (hCi v hvb hvpos).contMDiffAt.of_le (by simp)
    refine ⟨(hCv.comp _ hB.contMDiffAt).congr_of_eventuallyEq hev', ?_⟩
    rw [hev'.mfderiv_eq, mfderiv_comp _ (hCv.mdifferentiableAt one_ne_zero)
      (hB.differentiableAt one_ne_zero).mdifferentiableAt, mfderiv_eq_fderiv,
      fderiv_comp _ (hKs.differentiableAt one_ne_zero) (hA.differentiableAt one_ne_zero)]
    exact (hBy.symm ▸ (hCbij v hvb hvpos).2 :
      Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) C' ((K.symm ∘ A) (faceDiffeo j y)))).comp
        (hKsb.comp hA')
  -- the changed end
  have hσ0 : ∀ l ∈ Icc l₀ m, ρ < σ l := fun l hl =>
    hρσ.trans_le (hσanti.antitoneOn ⟨hl.1, hl.2.trans hm1.le⟩ ⟨hl₀m.le, hm1.le⟩ hl.2)
  obtain ⟨w', x', hw'C, hx'C, hw'w, hw'K, hw'pos, hw'end, hw'down, hw'fr, hw'fin⟩ :=
    exists_straightened_end (Φ := Φ) (Ψ := Ψ) (K := K) (w := w)
      (N := fun l => faceInverse j (n l)) (σ := τ) hR₁ hKfix hΨpos hKpos hΨΦ hKΦ hsmall hρR₂ hKE
      hl₀m hm1 (fun l hl => ⟨(hσwin l ⟨hl.1, hl.2.trans hm1.le⟩).2.2.1,
        (hσpt l (hmI hl)).2.1.le, by rw [hτσ hl]; exact (hσpt l (hmI hl)).2.2.1⟩)
      hτC hτd (fun l hl => (hτR l hl).1) hτ1 hτpos (fun l hl => by rw [hτσ hl]; exact hσ0 l hl)
      (fun l hl => (hσpt l (hmI hl)).2.2.2.2.1) fun l hl => (hσpt l (hmI hl)).2.2.2.1
  have heq : ∀ l ∈ Icc l₀ m, faceDiffeo j (w' l) = z l ∧ faceVector j (x' l) = n l := fun l hl => by
    obtain ⟨e1, e2⟩ := hw'w l hl
    rw [e1, e2, hzw, faceVector_faceInverse]
    exact ⟨rfl, rfl⟩
  set z' := followedBy l₀ z fun l => faceDiffeo j (w' l) with hz'_def
  set n' := followedBy l₀ n fun l => faceVector j (x' l) with hn'_def
  have hz' : IsLegTrace K₀ j 1 z' n' :=
    hz.splice hl0.le hl₀m hm1 hRn12 (hnear j) hw'C hx'C heq
      (fun l hl => ball_subset_ball (hR₁R.trans hRRn) (hw'K l hl).2) hw'pos hw'end hw'down
      fun l hl => (hw'fr l hl).1
  have hzl : ∀ l, l < m → z' =ᶠ[𝓝 l] z ∧ n' l = n l := fun l hl =>
    ⟨followedBy_eventuallyEq_left (fun u hu => (heq u hu).1) hl,
      (followedBy_eventuallyEq_left (fun u hu => (heq u hu).2) hl).self_of_nhds⟩
  have hzr : ∀ l ∈ Icc l₀ 1, z' l = faceDiffeo j (w' l) := fun l hl => by
    rcases hl.1.lt_or_eq with h | rfl
    · exact (followedBy_eventuallyEq_right h).self_of_nhds
    · rw [(hzl l₀ hl₀m).1.self_of_nhds]
      exact (heq l₀ (left_mem_Icc.2 hl₀m.le)).1.symm
  have hEball : ∀ p ∈ ball (0 : ℝ × ℝ × ℝ) R₂, Ψ.symm (K p) ∈ ball (0 : ℝ × ℝ × ℝ) R₁ :=
    fun p hp => by
      refine hsmall _ ?_
      rcases le_or_gt ‖p‖ ρ with h | h
      · exact mem_ball_zero_iff.2 ((norm_le_of_fixed hKfix h).trans_lt hρR₂)
      · rwa [hKfix p h]
  have haxis : ∀ p ∈ ball (0 : ℝ × ℝ × ℝ) R₂, 0 ≤ p.2.2 →
      (e ∘ Tc) (faceDiffeo j (Ψ.symm (K p))) = C' p := fun p hp hp0 => by
    have hy0 : 0 ≤ (Ψ.symm (K p)).2.2 := (hΨnn _).2 (by
      rw [Ψ.apply_symm_apply]
      exact (hKnn p).1 hp0)
    refine (hnew _ (ball_subset_ball hR₁R (hEball p hp)) hy0).trans ?_
    rw [← hΨΦ _ (hEball p hp) hy0, Ψ.apply_symm_apply, K.symm_apply_apply]
  have haxball : ∀ l ∈ Icc l₀ 1, ((0 : ℝ), (0 : ℝ), τ l) ∈ ball (0 : ℝ × ℝ × ℝ) R₂ ∧
      ((0 : ℝ), (0 : ℝ), τ l) ∈ ball (0 : ℝ × ℝ × ℝ) Rg := fun l hl => by
    simp [Prod.norm_def, abs_of_nonneg (hτ0 l hl), max_eq_right (hτ0 l hl),
      hτR l hl]
  -- the parameters
  have hud := uniqueDiffOn_Icc hl₀1
  obtain ⟨gi, hgiC, hgi, hgi'⟩ := exists_contDiff_leftInverse (f := fun l => -σ l)
    (f' := fun l => -derivWithin σ (Icc l₀ 1) l) hl₀1
    (fun l hl => ((hσC.differentiableOn one_ne_zero) l hl).hasDerivWithinAt.neg)
    (hσC.continuousOn_derivWithin hud le_rfl).neg fun l hl => neg_pos.2 (hσwin l hl).1
  set ψ : ℝ → ℝ := fun l => gi (-τ l) with hψ
  have hψI : ∀ l ∈ Icc l₀ 1, ψ l ∈ Icc l₀ 1 ∧ σ (ψ l) = τ l := fun l hl => by
    obtain ⟨x, hx, hxl⟩ := intermediate_value_Icc' hl₀1.le hσC.continuousOn
      (show τ l ∈ Icc (σ 1) (σ l₀) from ⟨hσ1.symm ▸ hτ0 l hl, hτle l hl⟩)
    have hψx : ψ l = x := by
      show gi (-τ l) = x
      rw [← hxl]
      exact hgi x hx
    exact ⟨hψx ▸ hx, by rw [hψx, hxl]⟩
  have hψid : ∀ l ∈ Icc l₀ m, ψ l = l := fun l hl => by
    show gi (-τ l) = l
    rw [hτσ hl]
    exact hgi l ⟨hl.1, hl.2.trans hm1.le⟩
  have hψ1 : ψ 1 = 1 := by
    show gi (-τ 1) = 1
    rw [hτ1, ← hσ1]
    exact hgi 1 hle₁
  have hψmono : StrictMonoOn ψ (Icc l₀ 1) := fun x hx y hy hxy =>
    strictMono_of_deriv_pos hgi' (neg_lt_neg (hτanti hx hy hxy))
  set χ : ℝ → ℝ := fun l => l + (ψ (max l l₀) - max l l₀) with hχ
  have hχl : ∀ l ≤ m, χ l = l := fun l hl => by
    rw [hχ]
    simp only
    rw [hψid (max l l₀) ⟨le_max_right _ _, max_le hl hl₀m.le⟩, sub_self, add_zero]
  have hχr : ∀ l, l₀ ≤ l → χ l = ψ l := fun l hl => by simp [hχ, max_eq_left hl]
  have hχm : StrictMonoOn χ (Icc 0 1) := fun x hx y hy hxy => by
    rcases le_total y l₀ with h | h
    · rwa [hχl x ((hxy.le.trans h).trans hl₀m.le), hχl y (h.trans hl₀m.le)]
    rcases lt_or_ge x l₀ with h' | h'
    · rw [hχl x (h'.le.trans hl₀m.le), hχr y h]
      exact h'.trans_le (hψI y ⟨h, hy.2⟩).1.1
    · rw [hχr x h', hχr y h]
      exact hψmono ⟨h', hx.2⟩ ⟨h, hy.2⟩ hxy
  have hχ0 : χ 0 = 0 := hχl 0 (hl0.trans hl₀m).le
  have hχ1 : χ 1 = 1 := (hχr 1 hl₀1.le).trans hψ1
  have hχI : MapsTo χ (Icc 0 1) (Icc 0 1) := fun l hl =>
    ⟨hχ0 ▸ hχm.monotoneOn (left_mem_Icc.2 zero_le_one) hl hl.1,
      hχ1 ▸ hχm.monotoneOn hl (right_mem_Icc.2 zero_le_one) hl.2⟩
  have hχc : ContinuousOn χ (Icc 0 1) := by
    have h1 : ContinuousOn (fun l => ψ (max l l₀)) (Icc 0 1) :=
      hgiC.continuous.comp_continuousOn ((hτC.continuousOn.comp
        (continuous_id.max continuous_const).continuousOn
        fun l hl => ⟨le_max_right _ _, max_le hl.2 hl₀1.le⟩).neg)
    exact continuousOn_id.add (h1.sub (continuous_id.max continuous_const).continuousOn)
  have hχlt : ∀ l ∈ Ico l₀ 1, ψ l ∈ Ico l₀ 1 := fun l hl =>
    ⟨(hψI l (Ico_subset_Icc_self hl)).1.1,
      hψ1 ▸ hψmono (Ico_subset_Icc_self hl) hle₁ hl.2⟩
  -- short of the splice the trace is out of the support
  have hwanti : StrictAntiOn (fun l => (w l).2.2) (Icc 0 1) := by
    refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc _ _)
      (fun l hl => (hz.faceCoord.1 l hl).1.continuousWithinAt.snd.snd)
      (fun l hl => ((hz.faceCoord.1 l (interior_subset hl)).1.mono interior_subset).snd.snd)
      fun l hl => (hz.faceCoord.1 l (interior_subset hl)).2
  have hzI : ∀ l ∈ Ico (0 : ℝ) 1, z' l ∈ openTetrahedron := hz'.mem
  have hold : ∀ l ∈ Ico (0 : ℝ) 1, l ≤ m → e ∘ Tc =ᶠ[𝓝 (z l)] Tc := fun l hl hlm => by
    refine hfar a.1 (z l) (hz.mem l hl) fun hpL => ?_
    obtain ⟨-, y, hy, -, e1⟩ := hLopen a.1 (z l) (hz.mem l hl) hpL
    have e2 : w l = y := by rw [hw]; simp only [e1, Diffeomorph.symm_apply_apply]
    have h1 : ‖y‖ < (w m).2.2 :=
      (mem_ball_zero_iff.1 hy).trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have h2 : (w m).2.2 ≤ y.2.2 :=
      e2 ▸ hwanti.antitoneOn (Ico_subset_Icc_self hl) ⟨(hl0.trans hl₀m).le, hm1.le⟩ hlm
    have h3 : |y.2.2| ≤ ‖y‖ := (norm_snd_le y.2).trans (norm_snd_le y)
    linarith [le_abs_self y.2.2]
  have hμl : ∀ l ≤ m, (μ ∘ χ) l = μ l := fun l hl => congrArg μ (hχl l hl)
  have hμr : ∀ l, l₀ ≤ l → (μ ∘ χ) l = μ (ψ l) := fun l hl => congrArg μ (hχr l hl)
  refine ⟨e, z', n', μ ∘ χ, ?_⟩
  obtain ⟨q, hq, hqg, hqout⟩ := exists_displacement_track (S := S₀) Φg hΦg hρ hρg hRgsrc
    hρmarks hb hb0 hdb hbs hbd'
  obtain ⟨δ, hδ, hδK⟩ := Metric.eventually_nhds_iff_ball.1
    (hKΦ.and (eventually_mem_set.2 (ball_mem_nhds (0 : ℝ × ℝ × ℝ) hR)))
  refine ⟨q, g, δ, ⟨fun x hx => heout x fun hxL => hx (Or.inl ?_),
      fun x hx => heout x fun ⟨p, _, hp⟩ => hx ⟨_, hp⟩, heB⟩, hchart,
    ⟨hμc.comp hχc hχI, hμm.comp hχm hχI, by rw [comp_apply, hχ0, hμ0],
      by rw [comp_apply, hχ1, hμ1]⟩,
    ⟨hz', fun l hl => ?_, fun l hl => ?_, fun l hl => ?_, ?_, ?_⟩, ⟨hq, fun y => ?_⟩, hδ,
    ⟨Φg, hRgsrc (mem_closedBall_self hRg.le), hΦg⟩, hgg, hdg, fun x y s hx hy hs0 hs => ?_⟩
  · obtain ⟨y, hy, hy0, rfl⟩ := hLM x hxL
    exact ⟨y, ⟨ball_subset_closedBall
      (ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hy), hy0⟩, rfl⟩
  · -- the points
    rcases lt_or_ge l m with hlm | hlm
    · rw [hμl l hlm.le, (hzl l hlm).1.self_of_nhds, (hold l hl hlm.le).self_of_nhds]
      exact hΓ l hl
    · have hl' : l ∈ Ico l₀ 1 := ⟨hl₀m.le.trans hlm, hl.2⟩
      have hlc := Ico_subset_Icc_self hl'
      rw [hμr l hl'.1, hzr l hlc, (hw'K l hlc).1, haxis _ (haxball l hlc).1 (hτ0 l hlc),
        ← (hψI l hlc).2]
      exact (hσpt _ (hχlt l hl')).2.2.2.2.2.1.symm
  · -- the velocities
    rcases lt_or_ge l m with hlm | hlm
    · obtain ⟨s, hs, hv⟩ := hV l hl
      refine ⟨s, hs, ?_⟩
      have hev : z' =ᶠ[𝓝[Icc 0 1] l] z := (hzl l hlm).1.filter_mono nhdsWithin_le_nhds
      rw [hμl l hlm.le]
      erw [hev.derivWithin_eq (hzl l hlm).1.self_of_nhds]
      rw [(hzl l hlm).1.self_of_nhds, (hold l hl hlm.le).mfderiv_eq]
      exact hv
    have hl' : l ∈ Ico l₀ 1 := ⟨hl₀m.le.trans hlm, hl.2⟩
    have hlc := Ico_subset_Icc_self hl'
    set v := ψ l
    obtain ⟨hv, hσv⟩ := hψI l hlc
    have hv' : v ∈ Ico l₀ 1 := hχlt l hl'
    have hv0 : v ∈ Ico (0 : ℝ) 1 := ⟨hl0.le.trans hv'.1, hv'.2⟩
    set A : EuclideanSpace ℝ (Fin (2 + 1)) :=
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) C' ((0 : ℝ), (0 : ℝ), τ l)
        ((0 : ℝ), (0 : ℝ), (1 : ℝ))
    have hsmul : ∀ s : ℝ, (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) C' ((0 : ℝ), (0 : ℝ), τ l)
        ((0 : ℝ), (0 : ℝ), s) : EuclideanSpace ℝ (Fin (2 + 1))) = s • A := fun s => by
      let Lc : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) C' ((0 : ℝ), (0 : ℝ), τ l)
      exact (congrArg Lc (show ((0 : ℝ), (0 : ℝ), s) = s • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) by
        simp)).trans (Lc.map_smul s _)
    have hCd := (hCbij _ (haxball l hlc).2 (hτpos l hl')).1
    have hax : ∀ {f : ℝ → ℝ}, ContDiffOn ℝ 1 f (Icc l₀ 1) → ∀ u ∈ Icc l₀ 1,
        HasDerivWithinAt (fun u => ((0 : ℝ), (0 : ℝ), f u))
          ((0 : ℝ), (0 : ℝ), derivWithin f (Icc l₀ 1) u) (Icc l₀ 1) u := fun {f} hf u hu =>
      (hasDerivWithinAt_const u (Icc l₀ 1) (0 : ℝ)).prodMk ((hasDerivWithinAt_const u (Icc l₀ 1)
        (0 : ℝ)).prodMk ((hf.differentiableOn one_ne_zero) u hu).hasDerivWithinAt)
    have h1 := (mfderiv_curve_eq (hud l hlc) hlc
      ((hchart a.1 _ (hzI l hl)).1.mdifferentiableAt one_ne_zero)
      (g := C') hCd
      (((hz'.contDiffOn.differentiableOn one_ne_zero) l (hl01 hlc)).hasDerivWithinAt.mono
        fun u hu => hl01 hu) (hax hτC l hlc)
      (eventually_nhdsWithin_of_forall fun u hu => by
        simp only [comp_apply]
        rw [hzr u hu, (hw'K u hu).1]
        exact haxis _ (haxball u hu).1 (hτ0 u hu))).trans (hsmul _)
    have hTd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) Tc (z v) :=
      ((hC1 a.1).contMDiffAt (hnh (hz.mem v hv0))).mdifferentiableAt one_ne_zero
    have hlt : ∀ᶠ u in 𝓝[Icc l₀ 1] v, u < 1 :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hv'.2)
    have h2 : (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) Tc (z v)
        (derivWithin z (Icc 0 1) v) : EuclideanSpace ℝ (Fin (2 + 1))) =
        derivWithin σ (Icc l₀ 1) v • A := by
      have h := mfderiv_curve_eq (g := C') (hud v hv) hv hTd
        (hσv.symm ▸ hCd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) C'
          ((0 : ℝ), (0 : ℝ), σ v))
        (((hz.contDiffOn.differentiableOn one_ne_zero) v (hl01 hv)).hasDerivWithinAt.mono
          fun u hu => hl01 hu) (hax hσC v hv) (by
          filter_upwards [self_mem_nhdsWithin, hlt] with u hu hu1
          exact (hΓ u ⟨(hl01 hu).1, hu1⟩).trans (hσpt u ⟨hu.1, hu1⟩).2.2.2.2.2.1)
      rw [hσv] at h
      exact h.trans (hsmul _)
    obtain ⟨s, hs, hsV⟩ := hV v hv0
    have hσd := (hσwin v hv).1
    refine ⟨derivWithin τ (Icc l₀ 1) l / derivWithin σ (Icc l₀ 1) v * s,
      mul_pos (div_pos_of_neg_of_neg (hτd l hlc) hσd) hs, ?_⟩
    rw [hμr l hl'.1, mul_smul, ← hsV, h2, smul_smul, div_mul_cancel₀ _ hσd.ne]
    exact h1
  · -- the framings
    rcases lt_or_ge l m with hlm | hlm
    · rw [hμl l hlm.le, (hzl l hlm).2, (hzl l hlm).1.self_of_nhds,
        (hold l hl hlm.le).mfderiv_eq]
      exact hΘ l hl
    have hl' : l ∈ Ico l₀ 1 := ⟨hl₀m.le.trans hlm, hl.2⟩
    have hlc := Ico_subset_Icc_self hl'
    obtain ⟨-, hσv⟩ := hψI l hlc
    rw [hμr l hl'.1, (show Θ (μ (ψ l)) = _ from (hσpt _ (hχlt l hl')).2.2.2.2.2.2), hσv]
    set p : ℝ × ℝ × ℝ := (0, 0, τ l)
    have hp0 : 0 < p.2.2 := hτpos l hl'
    set E : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := Ψ.symm ∘ K
    have hE := ((hKE p (haxball l hlc).1 hp0).1.differentiableAt one_ne_zero).hasFDerivAt
    have hF : HasFDerivAt (faceDiffeo j ∘ E) ((faceVector j).comp (fderiv ℝ E p)) p :=
      (hasFDerivAt_faceDiffeo j (E p)).comp p hE
    have hzp : z' l = (faceDiffeo j ∘ E) p := (hzr l hlc).trans (by rw [(hw'K l hlc).1]; rfl)
    have hnp : n' l = faceVector j (fderiv ℝ E p (1, 0, 0)) := by
      rw [hn'_def, (followedBy_eventuallyEq_right (hl₀m.trans_le hlm)).self_of_nhds,
        (hw'fr l hl').2]
    have hed : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (e ∘ Tc) ((faceDiffeo j ∘ E) p) :=
      hzp ▸ (hchart a.1 _ (hzI l hl)).1.mdifferentiableAt one_ne_zero
    have hev : (e ∘ Tc) ∘ (faceDiffeo j ∘ E) =ᶠ[𝓝 p] C' := by
      filter_upwards [isOpen_ball.mem_nhds (haxball l hlc).1, halfSpace_mem_nhds hp0]
        with u hu hu0 using haxis u hu hu0
    have hd := congrArg (fun L : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) => L (1, 0, 0))
      ((hed.hasMFDerivAt.comp p hF.hasMFDerivAt).mfderiv.symm.trans hev.mfderiv_eq)
    rw [hzp, hnp]
    exact hd
  · -- straight at the end
    have hmono : 𝓝[<] (1 : ℝ) ≤ 𝓝[Icc l₀ 1] (1 : ℝ) :=
      nhdsWithin_le_iff.2 (Icc_mem_nhdsLT hl₀1)
    filter_upwards [(hw'fin.and hτlin).filter_mono hmono, Ioo_mem_nhdsLT hl₀1] with l hl hl'
    obtain ⟨⟨e1, e2⟩, e3⟩ := hl
    refine ⟨?_, 0, ?_⟩
    · rw [hzr l ⟨hl'.1.le, hl'.2.le⟩, e1, e3]
    · rw [hn'_def, (followedBy_eventuallyEq_right hl'.1).self_of_nhds, e2 hl'.2]
  · obtain ⟨e1, -⟩ := hw'fin.self_of_nhdsWithin hle₁
    rw [hzr 1 hle₁, e1, hτ1]
    rfl
  · -- on the surface
    by_cases hy : y ∈ g '' closedBall 0 ρ
    · obtain ⟨u', hu', rfl⟩ := hy
      obtain ⟨hbijb, -⟩ := bijective_add_displacement hb hbd' hbs (right_mem_Icc.2 zero_le_one)
      obtain ⟨u, hu⟩ := hbijb.2 u'
      simp only [one_smul] at hu
      have hu1 : ‖u‖ ≤ ρ := le_of_not_gt fun h => by
        rw [hbs u h, add_zero] at hu
        exact (mem_closedBall_zero_iff.1 hu').not_gt (hu ▸ h)
      rw [← hu, hqg u hu1]
      have hp : ∀ v : ℝ × ℝ, ‖v‖ < Rg → ((v.1, v.2, 0) : ℝ × ℝ × ℝ) ∈ ball (0 : ℝ × ℝ × ℝ) Rg :=
        fun v hv => by simpa [mem_ball_zero_iff, Prod.norm_def] using hv
      have h := he ((u + b u).1, (u + b u).2, 0) (hp _ (hu ▸
        (mem_closedBall_zero_iff.1 hu').trans_lt hρg)) le_rfl
      have hk : K.symm ((u + b u).1, (u + b u).2, 0) = (u.1, u.2, 0) := by
        rw [Homeomorph.symm_apply_eq, hKplane (u.1, u.2, 0) rfl]
        rfl
      rw [hk] at h
      exact h
    · rw [hqout y hy]
      refine heout _ ?_
      rintro ⟨p, ⟨hp, hp0⟩, e'⟩
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (hinj e')
      exact hy ⟨(p.1, p.2.1), mem_closedBall_zero_iff.2
        ((norm_fst_snd_le p).trans (mem_closedBall_zero_iff.1 hp)), e2⟩
  · have hmem : ((x, y, s) : ℝ × ℝ × ℝ) ∈ ball (0 : ℝ × ℝ × ℝ) δ := by
      simp [Prod.norm_def, hx, hy, abs_of_nonneg hs0, hs]
    obtain ⟨h1, h2⟩ := hδK _ hmem
    refine (hnew (x, y, s) h2 hs0).trans ?_
    rw [← h1 hs0, K.symm_apply_apply]
    rfl

end FieldTheoryResults.Orbifold.Rigidity.FaceCoordinates

end
