import Canon.Bridge.Proofs.HigherBord.Smoothing.DefectMap
import Canon.Bridge.Proofs.HigherBord.Smoothing.Idempotent
import Canon.Bridge.Proofs.HigherBord.Smoothing.Jet

/-!
# The zero set of a projected equation

For a map `g` into the fibre space and a retraction `Q` onto the idempotents, the equation
`Q (Dg) g = 0` depends on the second order jet of `g`.  Where the derivative of the equation,
completed by the complementary projection, is invertible, its zeros form a fibrewise submanifold,
whose tangent spaces are the ranges of projections continuous in the jet.

## Main definitions

* `HigherBord.eqMap`, `HigherBord.eqDeriv`, `HigherBord.eqFrame`, `HigherBord.eqProj`

## Main results

* `HigherBord.hasFDerivAt_eqMap`
* `HigherBord.exists_equationChart`, `HigherBord.isFibrewiseSubmanifold_zeroSet`,
  `HigherBord.isSmoothFamilyOn_zeroSet`
-/

open Set Filter Canon.Bordism
open scoped ContDiff Topology

namespace HigherBord

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The projected equation at a jet. -/
noncomputable def eqMap (Q : (E →L[ℝ] E) → E →L[ℝ] E)
    (J : E × (E →L[ℝ] E) × (E →L[ℝ] E →L[ℝ] E)) : E :=
  Q J.2.1 J.1

/-- The derivative of the projected equation along the fibre, at a jet. -/
noncomputable def eqDeriv (Q : (E →L[ℝ] E) → E →L[ℝ] E)
    (J : E × (E →L[ℝ] E) × (E →L[ℝ] E →L[ℝ] E)) : E →L[ℝ] E :=
  (Q J.2.1).comp J.2.1 + ((fderiv ℝ Q J.2.1).comp J.2.2).flip J.1

/-- The derivative of the projected equation completed by the complementary projection. -/
noncomputable def eqFrame (Q : (E →L[ℝ] E) → E →L[ℝ] E)
    (J : E × (E →L[ℝ] E) × (E →L[ℝ] E →L[ℝ] E)) : E →L[ℝ] E :=
  eqDeriv Q J + (1 - Q J.2.1)

/-- The projection onto the kernel of the derivative of the projected equation. -/
noncomputable def eqProj (Q : (E →L[ℝ] E) → E →L[ℝ] E)
    (J : E × (E →L[ℝ] E) × (E →L[ℝ] E →L[ℝ] E)) : E →L[ℝ] E :=
  Ring.inverse (eqFrame Q J) * (1 - Q J.2.1)

variable {O : Set (E →L[ℝ] E)} {Q : (E →L[ℝ] E) → E →L[ℝ] E}

/-- The projected equation is continuous in the jet. -/
theorem continuousOn_eqMap (hQ : ContDiffOn ℝ ∞ Q O) :
    ContinuousOn (eqMap Q) {J | J.2.1 ∈ O} := by
  show ContinuousOn (fun J : E × (E →L[ℝ] E) × (E →L[ℝ] E →L[ℝ] E) ↦ Q J.2.1 J.1) _
  exact (hQ.continuousOn.comp continuous_snd.fst.continuousOn fun J hJ ↦ hJ).clm_apply
    continuous_fst.continuousOn

/-- The completed derivative is smooth in the jet. -/
theorem contDiffOn_eqFrame (hO : IsOpen O) (hQ : ContDiffOn ℝ ∞ Q O) :
    ContDiffOn ℝ ∞ (eqFrame Q) {J | J.2.1 ∈ O} := by
  let A : E × (E →L[ℝ] E) × (E →L[ℝ] E →L[ℝ] E) → E →L[ℝ] E := fun J ↦ J.2.1
  have hA : ContDiff ℝ ∞ A := contDiff_fst.comp contDiff_snd
  have h1 : ContDiffOn ℝ ∞ (fun J ↦ Q (A J)) {J | J.2.1 ∈ O} :=
    hQ.comp hA.contDiffOn fun J hJ ↦ hJ
  have h2 : ContDiffOn ℝ ∞ (fun J ↦ fderiv ℝ Q (A J)) {J | J.2.1 ∈ O} :=
    (hQ.fderiv_of_isOpen hO (by simp)).comp hA.contDiffOn fun J hJ ↦ hJ
  unfold eqFrame eqDeriv
  refine ((h1.clm_comp hA.contDiffOn).add ?_).add (contDiffOn_const.sub h1)
  exact (((ContinuousLinearMap.flipₗᵢ ℝ E E E).toContinuousLinearEquiv.contDiff.comp_contDiffOn
    (h2.clm_comp (contDiff_snd.comp contDiff_snd).contDiffOn))).clm_apply contDiff_fst.contDiffOn

/-- The projection onto the tangent space is smooth in the jet. -/
theorem contDiffOn_eqProj [CompleteSpace E] (hO : IsOpen O) (hQ : ContDiffOn ℝ ∞ Q O) :
    ContDiffOn ℝ ∞ (eqProj Q) {J | J.2.1 ∈ O ∧ IsUnit (eqFrame Q J)} := by
  have hF := (contDiffOn_eqFrame hO hQ).mono
    (show {J | J.2.1 ∈ O ∧ IsUnit (eqFrame Q J)} ⊆ {J | J.2.1 ∈ O} from fun J hJ ↦ hJ.1)
  have h1 : ContDiffOn ℝ ∞ (fun J : E × (E →L[ℝ] E) × (E →L[ℝ] E →L[ℝ] E) ↦ Q J.2.1)
      {J | J.2.1 ∈ O ∧ IsUnit (eqFrame Q J)} :=
    hQ.comp (contDiff_fst.comp contDiff_snd).contDiffOn fun J hJ ↦ hJ.1
  unfold eqProj
  refine ContDiffOn.mul (fun J hJ ↦ ?_) (contDiffOn_const.sub h1)
  obtain ⟨u, hu⟩ := hJ.2
  exact (hu ▸ contDiffAt_ringInverse ℝ u).comp_contDiffWithinAt J (hF J hJ)

/-- The jet of a jointly smooth map is smooth. -/
theorem contDiffOn_fibreJet {F V : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {f : E × V → F} {W : Set (E × V)} (hW : IsOpen W)
    (hf : ContDiffOn ℝ ∞ f W) : ContDiffOn ℝ ∞ (fibreJet f) W := by
  have h : ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E × V → G},
      ContDiffOn ℝ ∞ f W → ContDiffOn ℝ ∞ (fibreDeriv f) W := by
    intro G _ _ f hf
    refine ((hf.fderiv_of_isOpen hW (by simp)).clm_comp
      (contDiffOn_const (c := ContinuousLinearMap.inl ℝ E V))).congr fun q hq ↦ ?_
    exact (((hf.contDiffAt (hW.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt.comp q.1
      (hasFDerivAt_prodMk_left q.1 q.2)).fderiv
  exact hf.prodMk ((h hf).prodMk (h (h hf)))

/-- The projected equation is differentiable along the fibres. -/
theorem hasFDerivAt_eqMap (hO : IsOpen O) (hQ : ContDiffOn ℝ ∞ Q O) {P : Type*}
    [TopologicalSpace P] {g : E × P → E} {U : Set (E × P)} (hU : IsOpen U)
    (hg : IsSmoothAlongFibres g U) {q : E × P} (hq : q ∈ U) (hqO : fibreDeriv g q ∈ O) :
    HasFDerivAt (fun e ↦ eqMap Q (fibreJet g (e, q.2))) (eqDeriv Q (fibreJet g q)) q.1 := by
  have hA : HasFDerivAt (fun e ↦ fibreDeriv g (e, q.2)) (fibreDeriv (fibreDeriv g) q) q.1 :=
    (hg.fibreDeriv hU).hasFDerivAt hq
  have hQA : HasFDerivAt (fun e ↦ Q (fibreDeriv g (e, q.2)))
      ((fderiv ℝ Q (fibreDeriv g q)).comp (fibreDeriv (fibreDeriv g) q)) q.1 :=
    HasFDerivAt.comp (g := Q) q.1
      ((hQ.contDiffAt (hO.mem_nhds hqO)).differentiableAt (by simp)).hasFDerivAt hA
  exact hQA.clm_apply (hg.hasFDerivAt hq)

/-- The projected equation is smooth along fibres. -/
theorem isSmoothAlongFibres_eqMap (hO : IsOpen O) (hQ : ContDiffOn ℝ ∞ Q O) {P : Type*}
    [TopologicalSpace P] {g : E × P → E} {U : Set (E × P)} (hU : IsOpen U)
    (hg : IsSmoothAlongFibres g U) (hUO : ∀ q ∈ U, fibreDeriv g q ∈ O) :
    IsSmoothAlongFibres (fun q ↦ eqMap Q (fibreJet g q)) U := by
  have hQA : IsSmoothAlongFibres (fun q ↦ Q (fibreDeriv g q)) U :=
    (IsSmoothAlongFibres.of_contDiffOn_fst (P := P) (W := O ×ˢ univ) hO hQ fun z hz ↦ hz.1).comp
      (hg.fibreDeriv hU) hU (hO.prod isOpen_univ) fun q hq ↦ ⟨hUO q hq, trivial⟩
  have hp : IsSmoothAlongFibres (fun q ↦ (Q (fibreDeriv g q), g q)) U :=
    isSmoothAlongFibres_iff_forall.2 fun k ↦
      (hQA.contDiffAlongFibres k).prodMk (hg.contDiffAlongFibres k)
  exact (IsSmoothAlongFibres.of_contDiff (P := P) (U := univ)
    (g := fun x : (E →L[ℝ] E) × E ↦ x.1 x.2) (contDiff_fst.clm_apply contDiff_snd)).comp hp hU
      isOpen_univ fun _ _ ↦ trivial

section ZeroSet

variable [FiniteDimensional ℝ E] {n : ℕ} {P : Type*} [TopologicalSpace P]
  {G : E × P → E} {N : Set (E × P)} {Qf : E × P → E →L[ℝ] E}

omit [FiniteDimensional ℝ E] in
/-- The derivative of a projected equation takes values, at a zero, in the range of the
projection. -/
theorem comp_fibreDeriv_of_zero (hN : IsOpen N) (hG : IsSmoothAlongFibres G N)
    {D : E →L[ℝ] E →L[ℝ] E} (hfix : ∀ q ∈ N, Qf q (G q) = G q) {p : E × P} (hp : p ∈ N)
    (hD : HasFDerivAt (fun e ↦ Qf (e, p.2)) D p.1) (hp0 : G p = 0) :
    (Qf p).comp (fibreDeriv G p) = fibreDeriv G p := by
  have h1 : HasFDerivAt (fun e ↦ Qf (e, p.2) (G (e, p.2)))
      ((Qf p).comp (fibreDeriv G p)) p.1 := by
    refine (hD.clm_apply (hG.hasFDerivAt hp)).congr_fderiv ?_
    ext v
    simp [hp0]
  exact (((eventuallyEq_slice_of_eqOn hN hfix hp).hasFDerivAt_iff).1 h1).unique (hG.hasFDerivAt hp)

/-- Near a zero where the completed derivative is invertible the equation is straightened by the
map which keeps the complementary component and replaces the other by the equation. -/
theorem exists_equationChart (hN : IsOpen N) (hG : IsSmoothAlongFibres G N)
    (hQc : ContinuousOn Qf N) (hidem : ∀ q ∈ N, IsIdempotentElem (Qf q))
    (hfix : ∀ q ∈ N, Qf q (G q) = G q) {p : E × P} (hp : p ∈ N)
    (hM : (Qf p).comp (fibreDeriv G p) = fibreDeriv G p)
    (hunit : IsUnit (fibreDeriv G p + (1 - Qf p))) :
    ∃ Φ : OpenPartialHomeomorph (E × P) (E × P), p ∈ Φ.source ∧ Φ.source ⊆ N ∧
      (∀ q ∈ Φ.source, Φ q = ((1 - Qf p) q.1 + Qf p (G q), q.2)) ∧
      IsSmoothAlongFibres (fun q ↦ (Φ q).1) Φ.source ∧
      IsSmoothAlongFibres (fun q ↦ (Φ.symm q).1) Φ.target ∧
      ∀ q ∈ Φ.source, (G q = 0 ↔ (Φ q).1 ∈ LinearMap.ker (Qf p).toLinearMap) := by
  let h : E × P → E := fun q ↦ (1 - Qf p) q.1 + Qf p (G q)
  have hh : IsSmoothAlongFibres h N :=
    (IsSmoothAlongFibres.of_contDiff (g := fun e : E ↦ (1 - Qf p) e)
      (1 - Qf p).contDiff).add (hG.comp_left (Qf p))
  obtain ⟨u, hu⟩ := hunit
  let e := ContinuousLinearEquiv.unitsEquiv ℝ E u
  have hd : (e : E →L[ℝ] E) = fibreDeriv h p := by
    have h1 : HasFDerivAt (fun x ↦ h (x, p.2)) ((1 - Qf p) + (Qf p).comp (fibreDeriv G p)) p.1 :=
      (1 - Qf p).hasFDerivAt.add ((Qf p).hasFDerivAt.comp p.1 (hG.hasFDerivAt hp))
    rw [show fibreDeriv h p = _ from h1.fderiv, hM, add_comm, ← hu]
    rfl
  let N' : Set (E × P) := N ∩ Qf ⁻¹' Metric.ball (Qf p) 1
  have hN' : IsOpen N' := hQc.isOpen_inter_preimage hN Metric.isOpen_ball
  obtain ⟨Φ, hpΦ, hsub, hΦ, hΦs⟩ :=
    (hh.mono (show N' ⊆ N from inter_subset_left)).exists_openPartialHomeomorph hN'
      (q := p) ⟨hp, Metric.mem_ball_self one_pos⟩ e hd
  refine ⟨Φ, hpΦ, hsub.trans inter_subset_left, hΦ, ?_, hΦs, fun q hq ↦ ?_⟩
  · exact (hh.mono (hsub.trans inter_subset_left)).congr Φ.open_source fun q hq ↦ by
      rw [hΦ q hq]
  obtain ⟨hqN, hqQ⟩ := hsub hq
  have hPP : ∀ x, Qf p (Qf p x) = Qf p x := DFunLike.congr_fun (hidem p hp).eq
  have hP : ∀ x, Qf p ((1 - Qf p) x) = 0 := fun x ↦ by
    show Qf p (x - Qf p x) = 0
    rw [map_sub, hPP, sub_self]
  show G q = 0 ↔ Qf p (Φ q).1 = 0
  rw [hΦ q hq, map_add, hP, zero_add, hPP]
  refine ⟨fun h0 ↦ by rw [h0, map_zero], fun h0 ↦ ?_⟩
  have hdist : ‖Qf p - Qf q‖ < 1 := by
    rw [← dist_eq_norm, dist_comm]
    exact hqQ
  exact injOn_range_of_idempotent (hidem q hqN) hdist ⟨G q, hfix q hqN⟩ ⟨0, map_zero _⟩
    (h0.trans (map_zero _).symm)

omit [FiniteDimensional ℝ E] in
/-- The tangent projection at a zero. -/
theorem proj_spec {M Pr : E →L[ℝ] E} (hPr : IsIdempotentElem Pr) (hM : Pr.comp M = M)
    (hunit : IsUnit (M + (1 - Pr))) :
    IsIdempotentElem (Ring.inverse (M + (1 - Pr)) * (1 - Pr)) ∧
      LinearMap.range (Ring.inverse (M + (1 - Pr)) * (1 - Pr)).toLinearMap =
        LinearMap.ker M.toLinearMap := by
  set F := M + (1 - Pr) with hF
  set R := Ring.inverse F * (1 - Pr) with hR
  have hPM : Pr * M = M := hM
  have hPF : Pr * F = M := by
    rw [hF, mul_add, hPM, mul_sub, mul_one, hPr.eq, sub_self, add_zero]
  have hMR : M * R = 0 := by
    rw [hR, ← mul_assoc, ← hPF, mul_assoc Pr F, Ring.mul_inverse_cancel _ hunit, mul_one, mul_sub,
      mul_one, hPr.eq, sub_self]
  have hfix : ∀ x, M x = 0 → R x = x := by
    intro x hx
    have h1 : F x = (1 - Pr) x := by
      show M x + (1 - Pr) x = _
      rw [hx, zero_add]
    show Ring.inverse F ((1 - Pr) x) = x
    rw [← h1]
    exact DFunLike.congr_fun (Ring.inverse_mul_cancel _ hunit) x
  refine ⟨ContinuousLinearMap.ext fun x ↦ hfix _ (DFunLike.congr_fun hMR x), ?_⟩
  refine le_antisymm ?_ fun x hx ↦ ⟨x, hfix x hx⟩
  rintro _ ⟨x, rfl⟩
  exact DFunLike.congr_fun hMR x

/-- The zeros of a projected equation with invertible completed derivative form a fibrewise
submanifold whose tangent spaces are the ranges of the projections. -/
theorem isFibrewiseSubmanifold_zeroSet (hN : IsOpen N) (hG : IsSmoothAlongFibres G N)
    (hQc : ContinuousOn Qf N) (hidem : ∀ q ∈ N, IsIdempotentElem (Qf q))
    (hfix : ∀ q ∈ N, Qf q (G q) = G q)
    (hzero : ∀ q ∈ N, G q = 0 → (Qf q).comp (fibreDeriv G q) = fibreDeriv G q ∧
      IsUnit (fibreDeriv G q + (1 - Qf q)) ∧
      Module.finrank ℝ (LinearMap.ker (Qf q).toLinearMap) = n) :
    IsFibrewiseSubmanifold n {q ∈ N | G q = 0} ∧ ∀ q ∈ N, G q = 0 →
      Submodule.span ℝ (tangentConeAt ℝ {e | (e, q.2) ∈ {q ∈ N | G q = 0}} q.1) =
        LinearMap.range (Ring.inverse (fibreDeriv G q + (1 - Qf q)) * (1 - Qf q)).toLinearMap := by
  have hS : IsFibrewiseSubmanifold n {q ∈ N | G q = 0} := by
    rintro p ⟨hp, hp0⟩
    obtain ⟨hM, hunit, hn⟩ := hzero p hp hp0
    obtain ⟨Φ, hpΦ, hsub, hΦ, hs, hs', hmem⟩ :=
      exists_equationChart hN hG hQc hidem hfix hp hM hunit
    exact ⟨Φ, _, hpΦ, hn, fun q hq ↦ by rw [hΦ q hq], hs, hs',
      fun q hq ↦ ⟨fun h ↦ (hmem q hq).1 h.2, fun h ↦ ⟨hsub hq, (hmem q hq).2 h⟩⟩⟩
  refine ⟨hS, fun q hq hq0 ↦ ?_⟩
  obtain ⟨hM, hunit, hn⟩ := hzero q hq hq0
  obtain ⟨-, hrange⟩ := proj_spec (hidem q hq) hM hunit
  rw [hrange]
  refine span_tangentConeAt_eq_ker hS (q := q) ⟨hq, hq0⟩ (hG.hasFDerivAt hq)
    (Eventually.of_forall fun x hx ↦ hx.2) ?_
  rw [← hrange]
  have hrange' : LinearMap.range (1 - Qf q).toLinearMap = LinearMap.ker (Qf q).toLinearMap := by
    refine le_antisymm ?_ fun x hx ↦ ⟨x, ?_⟩
    · rintro _ ⟨x, rfl⟩
      show Qf q (x - Qf q x) = 0
      rw [map_sub, show Qf q (Qf q x) = Qf q x from DFunLike.congr_fun (hidem q hq).eq x, sub_self]
    · show x - Qf q x = x
      rw [show Qf q x = 0 from hx, sub_zero]
  calc Module.finrank ℝ (LinearMap.range
        (Ring.inverse (fibreDeriv G q + (1 - Qf q)) * (1 - Qf q)).toLinearMap)
      ≤ Module.finrank ℝ (LinearMap.range (1 - Qf q).toLinearMap) := by
        show Module.finrank ℝ (LinearMap.range
          ((Ring.inverse (fibreDeriv G q + (1 - Qf q))).toLinearMap.comp
              (1 - Qf q).toLinearMap)) ≤ _
        rw [LinearMap.range_comp]
        exact Submodule.finrank_map_le _ _
    _ = n := by rw [hrange', hn]

/-- When the equation is jointly smooth its zeros form a smooth family. -/
theorem isSmoothFamilyOn_zeroSet {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {G : E × V → E} {N : Set (E × V)} {Qf : E × V → E →L[ℝ] E} (hN : IsOpen N)
    (hGs : ContDiffOn ℝ ∞ G N) (hQc : ContinuousOn Qf N)
    (hidem : ∀ q ∈ N, IsIdempotentElem (Qf q)) (hfix : ∀ q ∈ N, Qf q (G q) = G q)
    (hzero : ∀ q ∈ N, G q = 0 → (Qf q).comp (fibreDeriv G q) = fibreDeriv G q ∧
      IsUnit (fibreDeriv G q + (1 - Qf q)) ∧
      Module.finrank ℝ (LinearMap.ker (Qf q).toLinearMap) = n) :
    IsSmoothFamilyOn n {q ∈ N | G q = 0} univ := by
  rintro p ⟨hp, hp0⟩ -
  obtain ⟨hM, hunit, hn⟩ := hzero p hp hp0
  have hG := isSmoothAlongFibres_of_contDiffOn hN hGs
  let R := LinearMap.range (Qf p).toLinearMap
  let φ : R ≃L[ℝ] (Fin (Module.finrank ℝ R) → ℝ) :=
    (Module.finBasis ℝ R).equivFun.toContinuousLinearEquiv
  let K : E →L[ℝ] (Fin (Module.finrank ℝ R) → ℝ) :=
    (φ : R →L[ℝ] _).comp ((Qf p).codRestrict R fun x ↦ LinearMap.mem_range_self _ x)
  let F : E × V → E →L[ℝ] E := fun q ↦ (1 - Qf p) + (Qf p).comp (fibreDeriv G q)
  have hF : ContinuousOn F N :=
    continuousOn_const.add (continuousOn_const.clm_comp (hG.fibreDeriv hN).continuousOn)
  let W : Set (E × V) := N ∩ F ⁻¹' {A | IsUnit A} ∩ Qf ⁻¹' Metric.ball (Qf p) 1
  have hW : IsOpen W := (hQc.mono inter_subset_left).isOpen_inter_preimage
    (hF.isOpen_inter_preimage hN Units.isOpen) Metric.isOpen_ball
  refine ⟨_, fun q ↦ K (G q), W, hW, ⟨⟨hp, ?_⟩, Metric.mem_ball_self one_pos⟩, ?_,
    (K.contDiff.comp_contDiffOn hGs).mono fun q hq ↦ hq.1.1, fun q hq y ↦ ?_, fun q hq ↦ ?_⟩
  · show IsUnit (F p)
    rwa [show F p = fibreDeriv G p + (1 - Qf p) by rw [add_comm]; simp only [F, hM]]
  · rw [← hn, LinearMap.finrank_range_add_finrank_ker]
  · have hd : HasFDerivAt (fun e ↦ K (G (e, q.2))) (K.comp (fibreDeriv G q)) q.1 :=
      K.hasFDerivAt.comp q.1 (hG.hasFDerivAt hq.1.1)
    rw [show fibreDeriv (fun x ↦ K (G x)) q = _ from hd.fderiv]
    obtain ⟨x, hx⟩ : ∃ x, F q x = (φ.symm y : E) :=
      (ContinuousLinearMap.isUnit_iff_bijective.1 hq.1.2).2 _
    refine ⟨x, φ.symm.injective (Subtype.ext ?_)⟩
    obtain ⟨z, hz⟩ := (φ.symm y).2
    have hidem' : ∀ a, Qf p (Qf p a) = Qf p a := DFunLike.congr_fun (hidem p hp).eq
    calc ((φ.symm (K (fibreDeriv G q x))) : E) = Qf p (fibreDeriv G q x) := by
          simp [K]
      _ = Qf p (F q x) := by
          show _ = Qf p ((x - Qf p x) + Qf p (fibreDeriv G q x))
          rw [map_add, map_sub, hidem', hidem', sub_self, zero_add]
      _ = (φ.symm y : E) := by
          rw [hx, ← show Qf p z = (φ.symm y : E) from hz, hidem']
  · have hdist : ‖Qf p - Qf q‖ < 1 := by
      rw [← dist_eq_norm, dist_comm]
      exact hq.2
    have hK : K (G q) = 0 ↔ Qf p (G q) = 0 := by
      simp only [K, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        map_eq_zero_iff _ φ.injective]
      exact Subtype.ext_iff
    refine ⟨fun h ↦ hK.2 (by rw [h.2, map_zero]), fun h ↦ ⟨hq.1.1, ?_⟩⟩
    exact injOn_range_of_idempotent (hidem q hq.1.1) hdist ⟨G q, hfix q hq.1.1⟩ ⟨0, map_zero _⟩
      ((hK.1 h).trans (map_zero _).symm)

end ZeroSet

end HigherBord
