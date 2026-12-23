import Canon.CobordismLow.DimensionTwo.Proofs.Engine.Simplex
import Canon.CobordismLow.DimensionTwo.Proofs.Generic.CutOff
import Canon.CobordismLow.DimensionTwo.Proofs.SheetStep.Change
import Canon.CobordismLow.DimensionTwo.Proofs.SheetStep.Shift
import Mathlib.Topology.UrysohnsLemma

/-!
# The step on a sheet box over a simplex

A fold family on the squares of an open set of parameters of a simplex, with a label, gets framed
critical points over a smaller square and a compact set of parameters by adding a small shift
along the sheet and changing the label on the first vector.  The shift is supported in the box and
keeps given framed critical points.

## Main results

* `CobordismLow.DimensionTwo.exists_sheetBoxShift`: the shift on a box.
-/

open Set Filter Canon.Bordism Metric
open scoped ContDiff Topology

noncomputable section

namespace CobordismLow.DimensionTwo

/-- The label read along the sheet of a fold family is continuous on its lines. -/
theorem continuousOn_sheetLabel {P : Type} [TopologicalSpace P] {W : Set ((ℝ × ℝ) × P)} {σ : ℝ}
    {G : (ℝ × ℝ) × P → ℝ} (hG : IsFoldFamily G W σ) {lab : (ℝ × ℝ) × P → ℝ × ℝ}
    (hlab : ContinuousOn lab W) :
    ContinuousOn (fun z : ℝ × P ↦
      Framed.sheetLabel G (lab ((z.1, IsFoldFamily.foldPoint G W z), z.2))
        ((z.1, IsFoldFamily.foldPoint G W z), z.2)) (IsFoldFamily.lines W) := by
  let L := IsFoldFamily.lines W
  let pt : ℝ × P → (ℝ × ℝ) × P := fun z ↦ ((z.1, IsFoldFamily.foldPoint G W z), z.2)
  obtain ⟨-, hη⟩ := hG.isSmoothAlongFibres_foldPoint
  have hd₂ := isSmoothAlongFibres_dirDeriv hG.isOpen hG.smooth (0, 1)
  have hpt : ContinuousOn pt L :=
    (continuousOn_fst.prodMk hη.continuousOn).prodMk continuousOn_snd
  have hmap : MapsTo pt L W := fun z hz ↦ (hG.foldPoint_spec hz).1
  exact (hlab.comp hpt hmap).fst.add (((isSmoothAlongFibres_dirDeriv hG.isOpen hd₂
    (1, 0)).continuousOn.comp hpt hmap).div ((isSmoothAlongFibres_dirDeriv hG.isOpen hd₂
      (0, 1)).continuousOn.comp hpt hmap) (fun z hz ↦ hG.dirDeriv_ne_zero (hmap hz))
    |>.neg.mul (hlab.comp hpt hmap).snd)

/-- Where a critical point on the sheet is framed, the slope of the sheet with its label is
valid. -/
theorem isValidAt_foldSlope_of_isFramed {P : Type} [TopologicalSpace P] {W : Set ((ℝ × ℝ) × P)}
    {σ : ℝ} {G : (ℝ × ℝ) × P → ℝ} (hG : IsFoldFamily G W σ) {lab : (ℝ × ℝ) × P → ℝ × ℝ}
    {z : ℝ × P} (hz : z ∈ IsFoldFamily.lines W)
    (hframed : fibreDeriv G ((z.1, IsFoldFamily.foldPoint G W z), z.2) = 0 → ∀ slope,
      (Framed.ofJet (Framed.planeJet G slope (lab ((z.1, IsFoldFamily.foldPoint G W z), z.2))
        ((z.1, IsFoldFamily.foldPoint G W z), z.2))).IsFramed) :
    IsValidAt (fun X ↦ IsFoldFamily.foldSlope G W (X, z.2))
      (fun X ↦ Framed.sheetLabel G (lab ((X, IsFoldFamily.foldPoint G W (X, z.2)), z.2))
        ((X, IsFoldFamily.foldPoint G W (X, z.2)), z.2)) z.1 := by
  let s := IsFoldFamily.foldSlope G W
  let pt : ℝ × P → (ℝ × ℝ) × P := fun z ↦ ((z.1, IsFoldFamily.foldPoint G W z), z.2)
  let e : ℝ × P → ℝ := fun z ↦ Framed.sheetLabel G (lab (pt z)) (pt z)
  by_cases h0 : s z = 0
  · have hcrit : fibreDeriv G (pt z) = 0 := ContinuousLinearMap.ext fun v ↦ by
      rw [fibreDeriv_eq_dirDeriv G _ v.1 v.2, (hG.foldPoint_spec hz).2,
        show dirDeriv G (1, 0) (pt z) = 0 from h0]
      simp
    exact ((Framed.isFramed_planeJet_iff hG hz h0 0 (lab (pt z))
      (e := fun X ↦ e (X, z.2)) rfl).1
        (hframed hcrit 0)).2
  · exact isValidAt_of_ne_zero h0

/-- A function smooth along lines and a continuous one, given on an open set of pairs of a number
and a point, have cut-offs on all pairs which agree with them near the lines of a rectangle. -/
theorem exists_extension_near_rectangle {P : Type} [TopologicalSpace P] [T2Space P]
    [CompactSpace P] {L : Set (ℝ × P)} (hL : IsOpen L) {s e : ℝ × P → ℝ}
    (hs : IsSmoothAlongFibres s L) (he : ContinuousOn e L) {R ρ : ℝ} (hR : 0 < R) (hRρ : R < ρ)
    {P₁ U : Set P} (hP₁ : IsCompact P₁) (hU : IsOpen U) (hPU : P₁ ⊆ U)
    (hsub : ball 0 ρ ×ˢ U ⊆ L) :
    ∃ F₀ e₀ : ℝ × P → ℝ, IsSmoothAlongFibres F₀ univ ∧ Continuous e₀ ∧
      ∀ z ∈ Icc (-R) R ×ˢ P₁,
        (fun X ↦ F₀ (X, z.2)) =ᶠ[𝓝 z.1] (fun X ↦ s (X, z.2)) ∧ e₀ z = e z := by
  obtain ⟨R₁, hRR₁, hR₁ρ⟩ := exists_between hRρ
  obtain ⟨R₂, hR₁₂, hR₂ρ⟩ := exists_between hR₁ρ
  let χ₀ : ContDiffBump (0 : ℝ) := ⟨R₁, R₂, by linarith, hR₁₂⟩
  obtain ⟨ψ, hψs, hψ₁, -⟩ := exists_tsupport_one_of_isOpen_isClosed hU isClosed_closure.isCompact
    hP₁.isClosed hPU
  let w : ℝ × P → ℝ := fun z ↦ χ₀ z.1 * ψ z.2
  let D : Set (ℝ × P) := closedBall 0 R₂ ×ˢ tsupport ψ
  have hD : IsClosed D := isClosed_closedBall.prod (isClosed_tsupport ψ)
  have hDL : D ⊆ L := fun z hz ↦
    hsub ⟨closedBall_subset_ball hR₂ρ hz.1, hψs hz.2⟩
  have hw₀ : ∀ z ∉ D, w z = 0 := fun z hz ↦ by
    rcases not_and_or.1 hz with h | h
    · exact mul_eq_zero_of_left (χ₀.zero_of_le_dist (not_le.1 h).le) _
    · exact mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport h)
  have hw : IsSmoothAlongFibres w univ :=
    IsSmoothAlongFibres.of_contDiff_param (g := fun v : ℝ × ℝ ↦ χ₀ v.1 * v.2)
      ((χ₀.contDiff.comp contDiff_fst).mul contDiff_snd) ψ.continuous univ
  have hw₁ : ∀ z ∈ Icc (-R) R ×ˢ P₁, ∀ᶠ X in 𝓝 z.1, w (X, z.2) = 1 := fun z hz ↦ by
    filter_upwards [closedBall_mem_nhds_of_mem (c := (0 : ℝ)) (ε := R₁)
      (mem_ball_zero_iff.2 (show ‖z.1‖ < _ from (abs_le.2 hz.1).trans_lt hRR₁))] with X hX
    simp [w, χ₀.one_of_mem_closedBall hX, hψ₁ hz.2]
  refine ⟨fun z ↦ w z * s z, fun z ↦ w z * e z, ?_,
    continuous_iff_continuousAt.2 fun z ↦ ?_, fun z hz ↦
      ⟨(hw₁ z hz).mono fun X hX ↦ by simp [hX], by simp [(hw₁ z hz).self_of_nhds]⟩⟩
  · simpa using isSmoothAlongFibres_cutoff hL hD hDL hw hw₀ (a := fun _ ↦ 0)
      (IsSmoothAlongFibres.of_contDiff (g := fun _ : ℝ ↦ (0 : ℝ)) contDiff_const) hs
  · by_cases hz : z ∈ D
    · exact (hw.continuousOn.continuousAt univ_mem).mul
        (he.continuousAt (hL.mem_nhds (hDL hz)))
    · exact (continuousAt_const : ContinuousAt (fun _ ↦ (0 : ℝ)) z).congr
        (eventually_of_mem (hD.isOpen_compl.mem_nhds hz) fun z' hz' ↦ by simp [hw₀ z' hz'])

/-- Framed critical points in a compact set give a compact set of lines on which the slope of the
sheet with its label is valid, one for each point of the set on the sheet. -/
theorem exists_isCompact_validLines {P : Type} [TopologicalSpace P] [T2Space P]
    {W : Set ((ℝ × ℝ) × P)} {σ : ℝ} {G : (ℝ × ℝ) × P → ℝ} (hG : IsFoldFamily G W σ)
    {lab : (ℝ × ℝ) × P → ℝ × ℝ} {V : Set ((ℝ × ℝ) × P)} (hV : IsCompact V) (hVW : V ⊆ W)
    (hframed : ∀ q ∈ V, fibreDeriv G q = 0 →
      ∀ slope, (Framed.ofJet (Framed.planeJet G slope (lab q) q)).IsFramed) :
    ∃ S : Set (ℝ × P), IsCompact S ∧ (∀ z ∈ S, ∃ q ∈ V, (q.1.1, q.2) = z) ∧
      (∀ z ∈ S, IsValidAt (fun X ↦ IsFoldFamily.foldSlope G W (X, z.2))
        (fun X ↦ Framed.sheetLabel G (lab ((X, IsFoldFamily.foldPoint G W (X, z.2)), z.2))
          ((X, IsFoldFamily.foldPoint G W (X, z.2)), z.2)) z.1) ∧
      ∀ q ∈ V, dirDeriv G (0, 1) q = 0 → (q.1.1, q.2) ∈ S := by
  refine ⟨(fun q ↦ (q.1.1, q.2)) '' (V ∩ dirDeriv G (0, 1) ⁻¹' {0}),
    (hV.of_isClosed_subset (((isSmoothAlongFibres_dirDeriv hG.isOpen hG.smooth
      (0, 1)).continuousOn.mono hVW).preimage_isClosed_of_isClosed hV.isClosed
      isClosed_singleton) inter_subset_left).image (by fun_prop),
    fun z ⟨q, hq, hz⟩ ↦ ⟨q, hq.1, hz⟩, ?_, fun q hq hy ↦ ⟨q, ⟨hq, hy⟩, rfl⟩⟩
  rintro z ⟨⟨⟨X, y⟩, p⟩, ⟨hq, hy⟩, rfl⟩
  obtain rfl := hG.eq_foldPoint (hVW hq) hy
  exact isValidAt_foldSlope_of_isFramed hG ⟨_, hVW hq, rfl⟩ (hframed _ hq)

/-- A labelled family on an open set of lines over a simplex is made valid on a smaller interval
over a compact set of parameters by a small change in a rectangle, keeping given valid points. -/
theorem exists_simplexChange {l : ℕ} {L : Set (ℝ × stdSimplex ℝ (Fin (l + 1)))} (hL : IsOpen L)
    {s e : ℝ × stdSimplex ℝ (Fin (l + 1)) → ℝ} (hs : IsSmoothAlongFibres s L)
    (he : ContinuousOn e L) {r R ρ : ℝ} (hr : 0 < r) (hrR : r < R) (hRρ : R < ρ)
    {U K P₁ : Set (stdSimplex ℝ (Fin (l + 1)))} (hU : IsOpen U) (hK : IsCompact K)
    (hP₁ : IsCompact P₁) (hKP : K ⊆ interior P₁) (hPU : P₁ ⊆ U) (hsub : ball 0 ρ ×ˢ U ⊆ L)
    {S : Set (ℝ × stdSimplex ℝ (Fin (l + 1)))} (hS : IsCompact S)
    (hSZ : S ⊆ Icc (-R) R ×ˢ P₁)
    (hSv : ∀ z ∈ S, IsValidAt (fun X ↦ s (X, z.2)) (fun X ↦ e (X, z.2)) z.1) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ δ c : ℝ × stdSimplex ℝ (Fin (l + 1)) → ℝ, IsSmoothAlongFibres δ univ ∧ Continuous c ∧
      (∀ z ∉ Icc (-R) R ×ˢ P₁, δ z = 0 ∧ c z = 0) ∧
      (∀ z, |δ z| ≤ ε ∧ |fibreDeriv δ z 1| ≤ ε) ∧
      ∀ z ∈ S ∪ Icc (-r) r ×ˢ K, IsValidAt (fun X ↦ s (X, z.2) + fibreDeriv δ (X, z.2) 1)
        (fun X ↦ e (X, z.2) + c (X, z.2)) z.1 := by
  obtain ⟨π, hπ⟩ := exists_retraction_stdSimplex l
  obtain ⟨F₀, e₀, hF₀, he₀, hext⟩ :=
    exists_extension_near_rectangle hL hs he (hr.trans hrR) hRρ hP₁ hU hPU hsub
  let up : ℝ × stdSimplex ℝ (Fin (l + 1)) → ℝ × (Fin (l + 1) → ℝ) := fun z ↦ (z.1, z.2.1)
  let F : ℝ × (Fin (l + 1) → ℝ) → ℝ := fun z ↦ F₀ (z.1, π z.2)
  have hloc : ∀ z ∈ Icc (-R) R ×ˢ P₁,
      (fun X ↦ F (X, z.2.1)) =ᶠ[𝓝 z.1] (fun X ↦ s (X, z.2)) ∧ e₀ (z.1, π z.2.1) = e z :=
    fun z hz ↦ by simpa [F, hπ] using hext z hz
  have hKO : Subtype.val '' K ⊆ interior (π ⁻¹' P₁) := by
    rintro _ ⟨p, hp, rfl⟩
    exact preimage_interior_subset_interior_preimage π.continuous
      (show π p.1 ∈ interior P₁ from (hπ p).symm ▸ hKP hp)
  obtain ⟨δ, c, hδ, hc, hzero, hsmall, hnew⟩ := exists_sheetChange
    (e := fun z ↦ e₀ (z.1, π z.2)) (F := F) (hF₀.pullback π.continuous) (he₀.comp (by fun_prop))
    (a := -R) (a₁ := -r) (b₁ := r) (b := R) (by linarith) (by linarith) (by linarith)
    (O := π ⁻¹' P₁) (hK.image continuous_subtype_val) hKO
    (hS.image (f := up) (by fun_prop)) (by
      rintro _ ⟨z, hz, rfl⟩
      exact (hSv z hz).congr (hloc z (hSZ hz)).1 (hloc z (hSZ hz)).2) hε
  have hδd : ∀ z, fibreDeriv (fun z ↦ δ (up z)) z 1 = deriv (fun Y ↦ δ (Y, z.2.1)) z.1 := fun z ↦
    fderiv_apply_one_eq_deriv
  refine ⟨fun z ↦ δ (up z), fun z ↦ c (up z), hδ.pullback continuous_subtype_val,
    hc.comp (by fun_prop), fun z hz ↦ hzero _ _ fun h ↦ hz ⟨h.1, hπ z.2 ▸ h.2⟩,
    fun z ↦ ⟨(hsmall z.1 z.2.1).1, hδd z ▸ (hsmall z.1 z.2.1).2⟩, fun z hz ↦ ?_⟩
  have hzZ : z ∈ Icc (-R) R ×ˢ P₁ := hz.elim (fun h ↦ hSZ h) fun h ↦
    ⟨Icc_subset_Icc (by linarith) hrR.le h.1, interior_subset (hKP h.2)⟩
  refine (hnew (up z) (hz.imp (fun h ↦ ⟨z, h, rfl⟩) fun h ↦ ⟨h.1, z.2, h.2, rfl⟩)).congr ?_ ?_
  · filter_upwards [(hloc z hzZ).1] with X hX
    show s (X, z.2) + _ = F (X, z.2.1) + _
    rw [hX, hδd]
  · show e z + _ = e₀ (z.1, π z.2.1) + _
    rw [(hloc z hzZ).2]

/-- **The shift on a box.** A labelled fold family on the squares over an open set of parameters
gets framed critical points over a smaller square and a compact set of parameters by a small
shift along the sheet with a change of the label, keeping framed critical points in a compact
set. -/
theorem exists_sheetBoxShift {l : ℕ} {ρ σ r R : ℝ} (hr : 0 < r) (hrR : r < R) (hRρ : R < ρ)
    {U : Set (stdSimplex ℝ (Fin (l + 1)))} (hU : IsOpen U)
    {G : (ℝ × ℝ) × stdSimplex ℝ (Fin (l + 1)) → ℝ} (hG : IsFoldFamily G (ball 0 ρ ×ˢ U) σ)
    (hfold : ∀ X ∈ Ioo (-ρ) ρ, ∀ p ∈ U,
      |IsFoldFamily.foldPoint G (ball 0 ρ ×ˢ U) (X, p)| < r)
    {lab : (ℝ × ℝ) × stdSimplex ℝ (Fin (l + 1)) → ℝ × ℝ}
    (hlab : ContinuousOn lab (ball 0 ρ ×ˢ U))
    (hneg : σ = -1 → ∀ q ∈ ball (0 : ℝ × ℝ) ρ ×ˢ U, (lab q).2 ≠ 0)
    {K P₁ : Set (stdSimplex ℝ (Fin (l + 1)))} (hK : IsCompact K) (hP₁ : IsCompact P₁)
    (hKP : K ⊆ interior P₁) (hPU : P₁ ⊆ U)
    {V : Set ((ℝ × ℝ) × stdSimplex ℝ (Fin (l + 1)))} (hV : IsCompact V)
    (hVsub : V ⊆ closedBall 0 R ×ˢ P₁)
    (hframed : ∀ q ∈ V, fibreDeriv G q = 0 →
      ∀ slope, (Framed.ofJet (Framed.planeJet G slope (lab q) q)).IsFramed)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ H c : (ℝ × ℝ) × stdSimplex ℝ (Fin (l + 1)) → ℝ,
      IsSmoothAlongFibres H univ ∧ Continuous c ∧
      (∀ q ∉ closedBall (0 : ℝ × ℝ) R ×ˢ P₁, H q = 0 ∧ c q = 0) ∧
      (∀ q, |H q| ≤ ε ∧ ‖fibreDeriv H q‖ ≤ ε ∧
        |dirDeriv (dirDeriv H (0, 1)) (0, 1) q| ≤ ε) ∧
      ∀ q ∈ V ∪ closedBall 0 r ×ˢ K, fibreDeriv (G + H) q = 0 →
        ∀ slope, (Framed.ofJet (Framed.planeJet (G + H) slope (lab q + (c q, 0)) q)).IsFramed := by
  let W : Set ((ℝ × ℝ) × stdSimplex ℝ (Fin (l + 1))) := ball 0 ρ ×ˢ U
  let η := IsFoldFamily.foldPoint G W
  obtain ⟨hL, hη⟩ := hG.isSmoothAlongFibres_foldPoint
  have hs : IsSmoothAlongFibres (IsFoldFamily.foldSlope G W) (IsFoldFamily.lines W) :=
    (isSmoothAlongFibres_dirDeriv hG.isOpen hG.smooth (1, 0)).comp
      ((IsSmoothAlongFibres.of_contDiff (g := fun X : ℝ ↦ X) contDiff_id).prodMk hη) hL hG.isOpen
      fun z hz ↦ (hG.foldPoint_spec hz).1
  -- the rectangle of lines
  let Z : Set (ℝ × stdSimplex ℝ (Fin (l + 1))) := Icc (-R) R ×ˢ P₁
  have hmemW : ∀ z ∈ Z, ∀ y ∈ Icc (-R) R, ((z.1, y), z.2) ∈ W := fun z hz y hy ↦
    ⟨mem_ball_zero_iff.2 (max_lt ((abs_le.2 hz.1).trans_lt hRρ) ((abs_le.2 hy).trans_lt hRρ)),
      hPU hz.2⟩
  have hZfold : ∀ z ∈ Z, |η z| < r := fun z hz ↦
    hfold z.1 (abs_lt.1 ((abs_le.2 hz.1).trans_lt hRρ)) z.2 (hPU hz.2)
  have hline : ∀ q ∈ closedBall (0 : ℝ × ℝ) R ×ˢ P₁,
      (q.1.1, q.2) ∈ Z ∧ q.1.2 ∈ Icc (-R) R := fun q hq ↦ by
    have := mem_closedBall_zero_iff.1 hq.1
    simp only [Prod.norm_def, max_le_iff, Real.norm_eq_abs, abs_le] at this
    exact ⟨⟨this.1, hq.2⟩, this.2⟩
  have hVW : V ⊆ W := fun q hq ↦ hmemW _ (hline q (hVsub hq)).1 _ (hline q (hVsub hq)).2
  obtain ⟨S, hS, hSV, hSv, hVS⟩ := exists_isCompact_validLines hG hV hVW hframed
  -- the sizes and the change along the sheet
  let χ : ContDiffBump (0 : ℝ) := ⟨r, R, hr, hrR⟩
  obtain ⟨C, hC₀, hC⟩ := exists_sheetShift_bound (P := stdSimplex ℝ (Fin (l + 1))) χ
  obtain ⟨η₀, hη₀, hsheet⟩ := exists_eq_foldPoint_of_sheetShift χ hG
    (isCompact_Icc.prod hP₁ : IsCompact Z) hmemW hZfold
  obtain ⟨ε₁, hε₁, hε₁η, hε₁ε, hCε⟩ : ∃ ε₁ > 0, ε₁ ≤ η₀ ∧ ε₁ ≤ ε ∧ C * ε₁ ≤ ε :=
    ⟨min η₀ (ε / (C + 1)), lt_min hη₀ (by positivity), min_le_left _ _,
      (min_le_right _ _).trans (div_le_self hε.le (by linarith)),
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hC₀).trans (by
        rw [mul_div, div_le_iff₀ (by positivity)]; nlinarith)⟩
  obtain ⟨δ, c, hδ, hc, hzero, hδε, hnew⟩ := exists_simplexChange hL hs
    (continuousOn_sheetLabel hG hlab) hr hrR hRρ hU hK hP₁ hKP hPU
    (fun z hz ↦ ⟨((z.1, 0), z.2), ⟨mem_ball_zero_iff.2 (max_lt (mem_ball_zero_iff.1 hz.1)
      (by simpa using hr.trans (hrR.trans hRρ))), hz.2⟩, rfl⟩) hS
    (fun z hz ↦ by obtain ⟨q, hq, rfl⟩ := hSV z hz; exact (hline q (hVsub hq)).1) hSv hε₁
  refine ⟨sheetShift χ δ, fun q ↦ c (q.1.1, q.2) * χ q.1.2,
    isSmoothAlongFibres_sheetShift χ hδ,
    (hc.comp (by fun_prop)).mul (χ.continuous.comp (by fun_prop)), fun q hq ↦ ?_, fun q ↦ ?_,
    fun q hq hcrit slope ↦ ?_⟩
  · by_cases hy : |q.1.2| ≤ R
    · obtain ⟨h₀, h₁⟩ := hzero (q.1.1, q.2) fun h ↦
        hq ⟨mem_closedBall_zero_iff.2 (max_le (abs_le.2 h.1) hy), h.2⟩
      simp [sheetShift, h₀, h₁]
    · simp [sheetShift, χ.zero_of_le_dist (x := q.1.2) (show R ≤ _ by
        rw [dist_zero_right, Real.norm_eq_abs]; exact (not_le.1 hy).le)]
  · obtain ⟨h₁, h₂, h₃⟩ := hC hδ hδε q
    exact ⟨h₁.trans hε₁ε, h₂.trans hCε, h₃.trans hCε⟩
  · obtain ⟨⟨X, y⟩, p⟩ := q
    have hq' : ((X, y), p) ∈ closedBall (0 : ℝ × ℝ) R ×ˢ P₁ := hq.elim (fun h ↦ hVsub h) fun h ↦
      ⟨closedBall_subset_closedBall (by linarith) h.1, interior_subset (hKP h.2)⟩
    obtain ⟨hz, hy⟩ := hline _ hq'
    obtain rfl : y = η (X, p) := hsheet hδ (fun z ↦ (hδε z).1.trans hε₁η) _ hz y hy (by
      rw [dirDeriv, hcrit]; rfl)
    have hzL : (X, p) ∈ IsFoldFamily.lines W := ⟨_, hmemW _ hz _ hy, rfl⟩
    exact isFramed_sheetShift_of_isValidAt χ hG hδ hneg c hzL (hZfold _ hz) hcrit
      (hnew (X, p) (hq.elim (fun h ↦ .inl (hVS _ h (hG.foldPoint_spec hzL).2)) fun h ↦
        .inr ⟨abs_le.1 ((norm_fst_le _).trans (mem_closedBall_zero_iff.1 h.1) :), h.2⟩)) slope

end CobordismLow.DimensionTwo
