/-
The orientation of discs on the sockets of a first stage.
-/
import Canon.Lemmas.DiscEmbedding.Proofs.Good.CornerCircles.Positive
import Canon.Lemmas.DiscEmbedding.Good.TraceSign
import Canon.Lemmas.DiscEmbedding.Grope.PairTube.Sockets
import Canon.Lemmas.DiscEmbedding.Proofs.Good.CollarOrientation

/-!
# The sign of the sockets of a first stage

Beyond its end a tube is an annulus in the first sheet, run through against the orientation of
that sheet, so everywhere along itself the tube with its normal coordinate reverses the orientation
of the discs. The exchange of the height of a collar with a normal coordinate reverses it once
more: discs on the sockets of a first stage, however turned, have the orientation of the discs.

## Main results

* `DiscEmbedding.PairedDiscs.preservesAt_tubeMap`: the tubes reverse the orientation.
* `DiscEmbedding.PairedDiscs.preservesAt_socket`: sockets read in collar coordinates keep it.
* `DiscEmbedding.PairedDiscs.preservesOrientation_of_turnedSocket`: so do discs on them.
-/

open Set Metric Function Filter Complex Module
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace DiscEmbedding

/-- The polar coordinates of the end of a tube reverse the orientation. -/
private theorem exists_tubeEnd_reverses {ε : ℝ} (hε : 0 < ε) (c : ℂ) :
    ∃ L : ℂ × ℂ →L[ℝ] ℂ × ℂ, LinearMap.det (L : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ) < 0 ∧
      HasFDerivAt (fun p : ℂ × ℂ => (c + p.2, polarPoint (ε * (1 + p.1.im ^ 2), p.1.re))) L
        (I, 0) := by
  set A : ℂ →L[ℝ] ℂ := (2 * ε) • ofRealCLM.comp imCLM +
    (4 * Real.pi * ε) • (ofRealCLM.comp reCLM).smulRight I
  have hA : HasFDerivAt (fun z : ℂ => polarPoint (ε * (1 + z.im ^ 2), z.re)) A I := by
    have h1 : HasFDerivAt (fun z : ℂ => ((ε * (1 + z.im ^ 2) : ℝ) : ℂ))
        (ofRealCLM.comp (ε • ((2 : ℕ) • ((1 : ℝ) • imCLM)))) I := by
      refine ofRealCLM.hasFDerivAt.comp I ?_
      refine ((((imCLM.hasFDerivAt (x := I)).pow 2).const_add 1).const_mul ε).congr_fderiv ?_
      ext
      simp
    have h2 := ((ofRealCLM.hasFDerivAt.comp I
      ((reCLM.hasFDerivAt (x := I)).const_mul (2 * Real.pi))).mul_const I).cexp
    refine ((h1.mul h2).congr_of_eventuallyEq (.of_forall fun z => ?_)).congr_fderiv
      (ContinuousLinearMap.ext fun v => ?_)
    · simp [polarPoint, circlePoint]
    · refine Complex.ext ?_ ?_ <;> simp [A] <;> ring
  refine ⟨((ContinuousLinearMap.snd ℝ ℂ ℂ).prod (A.comp (ContinuousLinearMap.fst ℝ ℂ ℂ))), ?_,
    ((hasFDerivAt_snd (p := ((I : ℂ), (0 : ℂ)))).const_add c).prodMk
      (HasFDerivAt.comp (f := Prod.fst) ((I : ℂ), (0 : ℂ)) hA hasFDerivAt_fst)⟩
  rw [show (((ContinuousLinearMap.snd ℝ ℂ ℂ).prod (A.comp (ContinuousLinearMap.fst ℝ ℂ ℂ))) :
      ℂ × ℂ →ₗ[ℝ] ℂ × ℂ) = (LinearMap.id.prodMap (A : ℂ →ₗ[ℝ] ℂ)) ∘ₗ
        ((LinearMap.snd ℝ ℂ ℂ).prod (LinearMap.fst ℝ ℂ ℂ)) from
      LinearMap.ext fun _ => rfl,
    LinearMap.det_comp, LinearMap.det_prodMap, LinearMap.det_id, Plumbing.det_swap, one_mul,
    mul_one, ← LinearMap.det_toMatrix basisOneI, Matrix.det_fin_two]
  simp [A, LinearMap.toMatrix_apply, coe_basisOneI, coe_basisOneI_repr]
  positivity

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold J 1 M]
  {ι : Type*} {P : PairedDiscs J M ι} {ε δ : ℝ}
  {ν : _root_.Orientation ℝ (ℂ × ℂ) (Fin (finrank ℝ (ℂ × ℂ)))} {o : Manifold.Orientation J M}

namespace PairedDiscs

/-- **Along itself the tube of a couple reverses the orientation of the discs.** -/
theorem preservesAt_tubeMap (hP : P.PreservesOrientation ν o) (hε : 0 < ε)
    (hεr : 16 * ε ≤ P.radius) {k : (ι × ℂ) × (ι × ℂ)} (h : k ∈ P.couples) {z : ℂ}
    (hz : |z.im| ≤ 2) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ × ℂ) ν).PreservesAt (-o) (P.tubeMap ε k) (z, 0) := by
  set S : Set (ℂ × ℂ) := {p | |p.1.im| ≤ 2 ∧ p.2 = 0}
  have hS : ∀ p ∈ S, p ∈ P.tubeDomain ε k := fun p ⟨h1, h2⟩ => by
    rw [show p = (p.1, 0) from Prod.ext rfl h2]
    exact P.mk_zero_mem_tubeDomain hε hεr h h1
  have hconv : Convex ℝ S := by
    rw [show S = (Complex.imLm ⁻¹' Icc (-2) 2) ×ˢ ({0} : Set ℂ) from Set.ext fun p => by
      simp [S, abs_le]]
    exact ((convex_Icc _ _).linear_preimage _).prod (convex_singleton _)
  refine Manifold.Orientation.PreservesAt.of_isPreconnected hconv.isPreconnected
    (fun p hp => (P.contMDiffOn_tubeMap.contMDiffAt (P.isOpen_tubeDomain.mem_nhds (hS p hp))).of_le
      (by simp)) (fun p hp => P.bijective_mfderiv_tubeMap (hS p hp))
    (show ((I : ℂ), (0 : ℂ)) ∈ S by simp [S]) ?_ (show (z, (0 : ℂ)) ∈ S from ⟨hz, rfl⟩)
  set G : ℂ × ℂ → ℂ × ℂ := fun p =>
    (k.2.2 + P.halfLength + p.2, polarPoint (ε * (1 + p.1.im ^ 2), p.1.re))
  obtain ⟨L, hL, hGd⟩ := exists_tubeEnd_reverses hε (k.2.2 + (P.halfLength : ℂ))
  have hev : ∀ᶠ p : ℂ × ℂ in 𝓝 (I, 0),
      (k.2.2, (0 : ℂ)) + PairTube.tubeModel ε P.halfLength p = G p := by
    filter_upwards [((continuous_im.comp continuous_fst).tendsto' ((I : ℂ), (0 : ℂ)) 1
      (by simp)).eventually_const_lt (show (3 / 4 : ℝ) < 1 by norm_num)] with p hp
    rw [PairTube.tubeModel_of_three_quarters_lt ε P.halfLength hp]
    simp [G, add_assoc]
  have hmem : G (I, 0) ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) P.radius :=
    hev.self_of_nhds ▸ (hS (I, 0) (by simp [S])).1
  refine (preservesAt_comp_of_det_neg (o := -o) (ν := ν) (G := P.toFun k.2.1)
    (by
      obtain ⟨B, hB, hBo⟩ := hP k.2.1 _ hmem
      exact ⟨B, hB, hBo.trans (neg_neg (o.toFun (P.toFun k.2.1 (G (I, 0))))).symm⟩)
    (by rwa [hGd.fderiv]) hGd.differentiableAt
    (((P.contMDiffOn k.2.1).contMDiffAt
      ((isOpen_ball.prod isOpen_ball).mem_nhds hmem)).mdifferentiableAt (by simp))
    ).congr_of_eventuallyEq ?_
  filter_upwards [hev] with p hp
  exact (congrArg (P.toFun k.2.1) hp).symm

/-- **Sockets in the coordinates of a collar keep the orientation.** -/
theorem preservesAt_socket (hP : P.PreservesOrientation ν o) (hε : 0 < ε)
    (hεr : 16 * ε ≤ P.radius) (hδ : 0 < δ) (hδr : δ ≤ P.radius) (s : Bool)
    (k : {k // k ∈ P.couples}) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ × ℂ) ν).PreservesAt o
      (P.socket ε δ s k ∘ collarSwap) 0 := by
  set u : ℝ → ℝ := fun x => OpenPartialHomeomorph.univBall (0 : ℝ) δ x
  set v : ℂ → ℂ := fun x => OpenPartialHomeomorph.univBall (0 : ℂ) δ x
  have hu : HasFDerivAt u (δ • ContinuousLinearMap.id ℝ ℝ) 0 := hasFDerivAt_univBall_origin hδ
  have hv : HasFDerivAt v (δ • ContinuousLinearMap.id ℝ ℂ) 0 := hasFDerivAt_univBall_origin hδ
  have hu0 : u 0 = 0 := OpenPartialHomeomorph.univBall_apply_zero _ _
  have hv0 : v 0 = 0 := OpenPartialHomeomorph.univBall_apply_zero _ _
  have hre : HasFDerivAt (fun q : ℂ × ℂ => q.1.re) (reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) 0 :=
    (reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).hasFDerivAt
  have him : HasFDerivAt (fun q : ℂ × ℂ => q.1.im) (imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) 0 :=
    (imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).hasFDerivAt
  have hsnd : HasFDerivAt (fun q : ℂ × ℂ => q.2) (ContinuousLinearMap.snd ℝ ℂ ℂ) 0 :=
    hasFDerivAt_snd
  -- the socket is the tube after a map of positive sign
  obtain ⟨φ, A, B, hφ, hA, hB, hz, heq⟩ : ∃ (φ : ℂ × ℂ → ℂ × ℂ) (A B : ℂ →L[ℝ] ℂ),
      HasFDerivAt φ (A.prodMap B) 0 ∧ 0 < LinearMap.det (A : ℂ →ₗ[ℝ] ℂ) ∧
      0 < LinearMap.det (B : ℂ →ₗ[ℝ] ℂ) ∧ (∃ z : ℂ, |z.im| ≤ 2 ∧ φ 0 = (z, 0)) ∧
      P.socket ε δ s k =ᶠ[𝓝 0] P.tubeMap ε k.1 ∘ φ := by
    cases s
    · refine ⟨fun q => (((1 / 2 + u (-q.1.im) : ℝ) : ℂ) + ((8 * q.1.re : ℝ) : ℂ) * I, v (-q.2)),
        -(δ • ofRealCLM.comp imCLM) + (8 : ℝ) • (ofRealCLM.comp reCLM).smulRight I,
        -(δ • ContinuousLinearMap.id ℝ ℂ), ?_, ?_, ?_, ⟨1 / 2, by simp, ?_⟩, ?_⟩
      · have h1 := (ofRealCLM.hasFDerivAt.comp (0 : ℂ × ℂ) ((HasFDerivAt.comp (g := u)
          (f := fun q : ℂ × ℂ => -q.1.im) 0 (by simpa using hu) him.neg).const_add (1 / 2))).add
          ((ofRealCLM.hasFDerivAt.comp (0 : ℂ × ℂ) (hre.const_mul 8)).mul_const I)
        have h2 := HasFDerivAt.comp (g := v) (f := fun q : ℂ × ℂ => -q.2) 0 (by simpa using hv)
          hsnd.neg
        refine (h1.prodMk h2).congr_fderiv (ContinuousLinearMap.ext fun w => Prod.ext ?_ ?_)
        · refine Complex.ext ?_ ?_ <;> simp
        · simp
      · rw [← LinearMap.det_toMatrix basisOneI, Matrix.det_fin_two]
        simp [LinearMap.toMatrix_apply, coe_basisOneI, coe_basisOneI_repr]
        positivity
      · rw [← LinearMap.det_toMatrix basisOneI, Matrix.det_fin_two]
        simp [LinearMap.toMatrix_apply, coe_basisOneI, coe_basisOneI_repr]
        positivity
      · simp [hu0, hv0]
      · filter_upwards [((continuous_abs.comp (continuous_re.comp continuous_fst)).tendsto'
          (0 : ℂ × ℂ) 0 (by simp)).eventually_lt_const (show (0 : ℝ) < 1 / 4 by norm_num)]
          with q hq
        rw [socket_false]
        show P.longitude ε δ k.1 (conj q.1, -q.2) = _
        rw [P.longitude_eq_tubeMap hε hεr k.2 hδ hδr (by simpa using hq)]
        simp [u, v]
    · refine ⟨fun q => ((q.1.re : ℂ) + (u q.1.im : ℂ) * I, v q.2),
        ofRealCLM.comp reCLM + δ • (ofRealCLM.comp imCLM).smulRight I,
        δ • ContinuousLinearMap.id ℝ ℂ, ?_, ?_, ?_, ⟨0, by simp, by simp [hu0, hv0]⟩, ?_⟩
      · have h1 := (ofRealCLM.hasFDerivAt.comp (0 : ℂ × ℂ) hre).add
          ((ofRealCLM.hasFDerivAt.comp (0 : ℂ × ℂ) (HasFDerivAt.comp (g := u)
            (f := fun q : ℂ × ℂ => q.1.im) 0 (by simpa using hu) him)).mul_const I)
        have h2 := HasFDerivAt.comp (g := v) (f := fun q : ℂ × ℂ => q.2) 0 (by simpa using hv) hsnd
        refine (h1.prodMk h2).congr_fderiv (ContinuousLinearMap.ext fun w => Prod.ext ?_ ?_)
        · refine Complex.ext ?_ ?_ <;> simp
        · simp
      · rw [← LinearMap.det_toMatrix basisOneI, Matrix.det_fin_two]
        simp [LinearMap.toMatrix_apply, coe_basisOneI, coe_basisOneI_repr, hδ]
      · rw [← LinearMap.det_toMatrix basisOneI, Matrix.det_fin_two]
        simp [LinearMap.toMatrix_apply, coe_basisOneI, coe_basisOneI_repr]
        positivity
      · exact .of_forall fun q => by simp [socket, meridian, PairTube.bandCircle, u, v]
  set ψ : ℂ × ℂ → ℂ × ℂ := φ ∘ collarSwap
  have hψ : HasFDerivAt ψ ((A.prodMap B).comp (collarSwap : ℂ × ℂ →L[ℝ] ℂ × ℂ)) 0 :=
    HasFDerivAt.comp 0 (by rw [map_zero]; exact hφ) collarSwap.hasFDerivAt
  have hdet : LinearMap.det (fderiv ℝ ψ 0 : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ) < 0 := by
    rw [hψ.fderiv]
    show LinearMap.det ((LinearMap.prodMap (A : ℂ →ₗ[ℝ] ℂ) (B : ℂ →ₗ[ℝ] ℂ)) ∘ₗ
      (collarSwap : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ)) < 0
    rw [LinearMap.det_comp, det_collarCoord, LinearMap.det_prodMap]
    nlinarith [mul_pos hA hB]
  obtain ⟨z, hz, hz0⟩ := hz
  have hψ0 : ψ 0 = (z, 0) := by simp [ψ, hz0, -collarCoord_apply]
  refine (preservesAt_comp_of_det_neg (G := P.tubeMap ε k.1)
    (hψ0 ▸ preservesAt_tubeMap hP hε hεr k.2 hz) hdet hψ.differentiableAt ?_).congr_of_eventuallyEq
      ((heq.comp_tendsto (collarSwap.continuous.tendsto' 0 0 (map_zero _))).symm)
  rw [hψ0]
  exact (P.contMDiffOn_tubeMap.contMDiffAt (P.isOpen_tubeDomain.mem_nhds
    (P.mk_zero_mem_tubeDomain hε hεr k.2 hz))).mdifferentiableAt (by simp)

/-- **Turned sockets are positive**: near height `0` they are the sockets. -/
theorem preservesAt_turnedSocket (hP : P.PreservesOrientation ν o) (hε : 0 < ε)
    (hεr : 16 * ε ≤ P.radius) (hδ : 0 < δ) (hδr : δ ≤ P.radius) (j : ℤ) (s : Bool)
    (k : {k // k ∈ P.couples}) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ × ℂ) ν).PreservesAt o
      (P.turnedSocket ε δ j s k ∘ collarSwap) 0 := by
  refine (preservesAt_socket hP hε hεr hδ hδr s k).congr_of_eventuallyEq ?_
  filter_upwards [((continuous_abs.comp (continuous_re.comp (continuous_fst.comp
    collarSwap.continuous))).tendsto' (0 : ℂ × ℂ) 0 (by simp)).eventually_le_const
      (show (0 : ℝ) < 1 / 4 by norm_num)] with q hq
  simp only [comp_apply] at hq ⊢
  simp [turnedSocket, bandPhase_eq_one_of_abs_le j hq, -collarCoord_apply]

/-- **Discs on turned sockets have the orientation of the discs.** -/
theorem preservesOrientation_of_turnedSocket [FiniteDimensional ℝ EM] [IsManifold J ∞ M]
    (hdim : finrank ℝ EM = 4) (hP : P.PreservesOrientation ν o) (hε : 0 < ε)
    (hεr : 16 * ε ≤ P.radius) (hδ : 0 < δ) (hδr : δ ≤ P.radius) {s : Bool} {κ : Type*}
    {f : κ → {k // k ∈ P.couples}} {j : κ → ℤ} {D : PlumbedDiscs J M κ}
    (hsock : ∀ i, IsTube J circlePeriods (P.socket ε δ s (f i)))
    (hcol : ∀ i, D.HasCollar i (P.turnedSocket ε δ (j i) s (f i))) :
    D.PreservesOrientation ν o := by
  refine D.preservesOrientation_of_hasCollar hdim (fun i => P.turnedSocket ε δ (j i) s (f i))
    (fun i => (hsock i).bandTurn (j i)) (fun i => ?_)
    fun i => ⟨0, by
      simpa [show turnCircle 0 (P.turnedSocket ε δ (j i) s (f i)) = P.turnedSocket ε δ (j i) s (f i)
        from funext fun p => by simp [turnCircle]] using hcol i⟩
  exact preservesAt_turnedSocket hP hε hεr hδ hδr (j i) s (f i)

end PairedDiscs

end DiscEmbedding
