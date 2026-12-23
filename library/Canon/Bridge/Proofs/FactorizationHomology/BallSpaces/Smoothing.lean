import Canon.Bridge.Proofs.FactorizationHomology.BallSpaces.ContinuousDisc
import Canon.Bridge.Proofs.FactorizationHomology.BallSpaces.Retraction
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.Linearisation
import Mathlib.Topology.Separation.Hausdorff

/-!
# Smoothing continuous families of framed discs

A continuous family of framed discs over a compact space is joined to one smooth along fibres:
the discs are first shrunk and then moved, through a retraction onto the manifold, to the
retractions of their first order approximations at the centres. The path keeps families smooth
which were smooth to begin with.

## Main definitions

* `Canon.ContinuousDisc.scale`: the discs of a family shrunk;
* `Canon.ContinuousDisc.glue`: two families glued along a seam of the parameters.

## Main results

* `Canon.ContinuousDisc.exists_linearisation`
* `Canon.ContinuousDisc.exists_smoothing`
-/

noncomputable section

open Set Metric Filter
open scoped ContDiff Topology unitInterval

namespace Canon

variable {n : ℕ}

/-- A point of the disc scaled by a number between zero and one. -/
def smulDisc (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) (x : Disc n) : Disc n :=
  ⟨r • x.1, Bordism.smul_mem_unitBall x.2 ⟨r, hr⟩⟩

namespace ContinuousDisc

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : FramedSubmanifold n E} {P P' : Type} [TopologicalSpace P] [TopologicalSpace P']
  (F G : ContinuousDisc M P)

theorem isSmooth_iff_of_eqOn {f : EuclideanSpace ℝ (Fin n) × P → E}
    (h : EqOn F.extend f (ball 0 1 ×ˢ univ)) :
    F.IsSmooth ↔ Bordism.IsSmoothAlongFibres f (ball 0 1 ×ˢ univ) :=
  ⟨fun hF ↦ hF.congr (isOpen_ball.prod isOpen_univ) h.symm,
    fun hf ↦ hf.congr (isOpen_ball.prod isOpen_univ) h⟩

/-! ## Scaling -/

variable (r : C(P, ℝ)) (hr : ∀ s, r s ∈ Ioc (0 : ℝ) 1)

/-- The discs of a family shrunk by factors depending on the parameter. -/
def scale : ContinuousDisc M P where
  toFun := ⟨fun q ↦ F.toFun (smulDisc (r q.2) (Ioc_subset_Icc_self (hr q.2)) q.1, q.2),
    F.toFun.continuous.comp (((r.continuous.comp continuous_snd).smul
      (continuous_subtype_val.comp continuous_fst)).subtype_mk _ |>.prodMk continuous_snd)⟩
  homotopy := ⟨fun q ↦ r q.1.2 ^ (q.2 : ℝ) •
      F.homotopy ((smulDisc (r q.1.2) (Ioc_subset_Icc_self (hr q.1.2)) q.1.1, q.1.2), q.2),
    ((r.continuous.comp (continuous_snd.comp continuous_fst)).rpow
        (continuous_subtype_val.comp continuous_snd) fun q ↦ Or.inl (hr _).1.ne').smul
      (F.homotopy.continuous.comp (((((r.continuous.comp (continuous_snd.comp continuous_fst)).smul
        (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))).subtype_mk _).prodMk
          (continuous_snd.comp continuous_fst)).prodMk continuous_snd))⟩
  smooth s := by
    refine (((F.smooth s).comp ((contDiff_id.const_smul (r s)).contDiffOn)
      fun z hz ↦ (smulDisc (r s) (Ioc_subset_Icc_self (hr s)) ⟨z, hz⟩).2)).congr fun z hz ↦ ?_
    exact (discExtend_coe _ ⟨z, hz⟩ s).trans
      (F.extend_coe (smulDisc (r s) (Ioc_subset_Icc_self (hr s)) ⟨z, hz⟩) s).symm
  injective s x y h := Subtype.ext (smul_right_injective _ (hr s).1.ne'
    (congrArg Subtype.val (F.injective s h)))
  det_ne_zero q := by
    rw [ContinuousMap.coe_mk, Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ (Real.rpow_pos_of_pos (hr _).1 _).ne') (F.det_ne_zero _)
  homotopy_zero p := by simp [F.homotopy_zero]
  homotopy_one x s a := by
    have hx : r s • x.1 ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 :=
      (smulDisc (r s) (Ioc_subset_Icc_self (hr s)) x).2
    have hd : HasFDerivAt (fun z ↦ F.extend (r s • z, s))
        ((Bordism.fibreDeriv F.extend (r s • x.1, s)).comp
          (r s • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))) x.1 :=
      (F.hasFDerivAt_extend hx s).comp x.1 ((hasFDerivAt_id x.1).const_smul (r s))
    rw [Bordism.fibreDeriv, (hd.congr_of_eventuallyEq ?_).fderiv]
    · have h := F.fibreDeriv_single (smulDisc (r s) (Ioc_subset_Icc_self (hr s)) x) s a
      simp only [ContinuousLinearMap.comp_apply, smul_apply,
        ContinuousLinearMap.id_apply, map_smul]
      refine (congrArg (r s • ·) h).trans ?_
      simp [Finset.smul_sum, smul_smul]
    · exact eventually_of_mem (isOpen_ball.mem_nhds x.2) fun z hz ↦
        (discExtend_coe _ ⟨z, hz⟩ s).trans
          (F.extend_coe (smulDisc (r s) (Ioc_subset_Icc_self (hr s)) ⟨z, hz⟩) s).symm

theorem extend_scale : EqOn (F.scale r hr).extend (fun q ↦ F.extend (r q.2 • q.1, q.2))
    (ball 0 1 ×ˢ univ) := fun q hq ↦
  ((F.scale r hr).extend_coe ⟨q.1, hq.1⟩ q.2).trans
    (F.extend_coe (smulDisc (r q.2) (Ioc_subset_Icc_self (hr q.2)) ⟨q.1, hq.1⟩) q.2).symm

variable {F} in
theorem IsSmooth.scale (h : F.IsSmooth) : (F.scale r hr).IsSmooth := by
  refine (isSmooth_iff_of_eqOn _ (F.extend_scale r hr)).2 ?_
  exact Bordism.IsSmoothAlongFibres.comp h
    (.of_contDiff_param (g := fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ p.2 • p.1) (by fun_prop)
      r.continuous _)
    (isOpen_ball.prod isOpen_univ) (isOpen_ball.prod isOpen_univ) fun q hq ↦
      ⟨(smulDisc (r q.2) (Ioc_subset_Icc_self (hr q.2)) ⟨q.1, hq.1⟩).2, mem_univ _⟩

/-! ## Gluing along a seam -/

variable (a b : C(P, ℝ)) (hfun : ∀ x s, a s = b s → F.toFun (x, s) = G.toFun (x, s))
  (hhom : ∀ x s t, a s = b s → F.homotopy ((x, s), t) = G.homotopy ((x, s), t))

/-- The family which is the first one where `a ≤ b` and the second one elsewhere. -/
def glue : ContinuousDisc M P where
  toFun := ⟨fun q ↦ if a q.2 ≤ b q.2 then F.toFun q else G.toFun q,
    Continuous.if_le F.toFun.continuous G.toFun.continuous (a.continuous.comp continuous_snd)
      (b.continuous.comp continuous_snd) fun q h ↦ hfun q.1 q.2 h⟩
  homotopy := ⟨fun q ↦ if a q.1.2 ≤ b q.1.2 then F.homotopy q else G.homotopy q,
    Continuous.if_le F.homotopy.continuous G.homotopy.continuous
      (a.continuous.comp (continuous_snd.comp continuous_fst))
      (b.continuous.comp (continuous_snd.comp continuous_fst))
      fun q h ↦ hhom q.1.1 q.1.2 q.2 h⟩
  smooth s := by
    by_cases h : a s ≤ b s
    · simpa only [ContinuousMap.coe_mk, discExtend, h, if_true] using F.smooth s
    · simpa only [ContinuousMap.coe_mk, discExtend, h, if_false] using G.smooth s
  injective s := by
    by_cases h : a s ≤ b s
    · simpa [h] using F.injective s
    · simpa [h] using G.injective s
  det_ne_zero q := by
    by_cases h : a q.1.2 ≤ b q.1.2
    · simpa [h] using F.det_ne_zero q
    · simpa [h] using G.det_ne_zero q
  homotopy_zero p := by
    by_cases h : a p.2 ≤ b p.2
    · simpa [h] using F.homotopy_zero p
    · simpa [h] using G.homotopy_zero p
  homotopy_one x s c := by
    by_cases h : a s ≤ b s
    · simpa [h, Bordism.fibreDeriv, discExtend] using F.homotopy_one x s c
    · simpa [h, Bordism.fibreDeriv, discExtend] using G.homotopy_one x s c

theorem extend_glue : EqOn (F.glue G a b hfun hhom).extend
    (fun q ↦ if a q.2 ≤ b q.2 then F.extend q else G.extend q) (ball 0 1 ×ˢ univ) := fun q hq ↦ by
  refine ((F.glue G a b hfun hhom).extend_coe ⟨q.1, hq.1⟩ q.2).trans ?_
  simp only [glue, ContinuousMap.coe_mk, apply_ite Subtype.val,
    ← F.extend_coe ⟨q.1, hq.1⟩, ← G.extend_coe ⟨q.1, hq.1⟩]

/-! ## Linearisation at the centres -/

/-- The derivative of a disc at its centre. -/
def centreDeriv (s : P) : EuclideanSpace ℝ (Fin n) →L[ℝ] E :=
  Bordism.fibreDeriv F.extend (0, s)

theorem extend_mem {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ ball 0 1) (s : P) :
    F.extend (z, s) ∈ M.carrier := by
  show F.extend ((⟨z, hz⟩ : Disc n).1, s) ∈ M.carrier
  rw [F.extend_coe]
  exact Subtype.coe_prop _

theorem continuous_centreDeriv : Continuous F.centreDeriv :=
  F.continuousOn_fibreDeriv.comp_continuous (continuous_const.prodMk continuous_id)
    fun _ ↦ ⟨mem_ball_self one_pos, mem_univ _⟩

theorem continuous_extend_zero : Continuous fun s ↦ F.extend (0, s) :=
  F.continuousOn_extend.comp_continuous (continuous_const.prodMk continuous_id)
    fun _ ↦ ⟨mem_ball_self one_pos, mem_univ _⟩

theorem injective_centreDeriv (s : P) : Function.Injective (F.centreDeriv s) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
  have hexp : v = ∑ a, v a • EuclideanSpace.single a (1 : ℝ) := by
    simpa using ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v).symm
  let o : Disc n := ⟨0, mem_ball_self one_pos⟩
  rw [hexp, map_sum] at hv
  simp only [map_smul, centreDeriv] at hv
  have ho : ∀ a, Bordism.fibreDeriv F.extend (0, s) (EuclideanSpace.single a (1 : ℝ)) =
      ∑ b, F.homotopy ((o, s), 1) b a • M.vec (F.toFun (o, s)) b := F.fibreDeriv_single o s
  simp only [ho, Finset.smul_sum, smul_smul] at hv
  rw [Finset.sum_comm] at hv
  simp only [← Finset.sum_smul] at hv
  have h0 : Matrix.mulVec (F.homotopy ((o, s), 1)) v.ofLp = 0 := funext fun b ↦ by
    refine Eq.trans ?_ (Fintype.linearIndependent_iff.1 (M.linearIndependent _) _ hv b)
    exact (Finset.sum_congr rfl fun a _ ↦ mul_comm (F.homotopy ((o, s), 1) b a) (v a) :
      ∑ a, F.homotopy ((o, s), 1) b a * v a = ∑ a, v a * F.homotopy ((o, s), 1) b a)
  ext a
  exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero (F.det_ne_zero _) h0) a

theorem exists_lower_bound [CompactSpace P] :
    ∃ m : ℝ, 0 < m ∧ ∀ s v, m * ‖v‖ ≤ ‖F.centreDeriv s v‖ := by
  obtain ⟨m, hm, hle⟩ := ((isCompact_univ (X := P)).prod
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1)).exists_forall_le'
      (f := fun q ↦ ‖F.centreDeriv q.1 q.2‖) (a := 0)
      (((F.continuous_centreDeriv.comp continuous_fst).clm_apply continuous_snd).norm.continuousOn)
      fun q hq ↦ norm_pos_iff.2 fun h ↦ by
        have h0 := F.injective_centreDeriv q.1 (h.trans (map_zero _).symm)
        simp [h0] at hq
  refine ⟨m, hm, fun s v ↦ ?_⟩
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
  have := hle (s, ‖v‖⁻¹ • v) ⟨mem_univ _, by
    simp [norm_smul, inv_mul_cancel₀ hv'.ne']⟩
  rw [map_smul, norm_smul, norm_inv, norm_norm, inv_mul_eq_div, le_div_iff₀ hv'] at this
  exact this

/-- The family of points between the discs and their first order approximations at the centres. -/
def interp (z : EuclideanSpace ℝ (Fin n)) (p : P × I) : E :=
  (1 - (p.2 : ℝ)) • F.extend (z, p.1) + (p.2 : ℝ) • (F.extend (0, p.1) + F.centreDeriv p.1 z)

/-- The derivative of the interpolation. -/
def interpDeriv (z : EuclideanSpace ℝ (Fin n)) (p : P × I) : EuclideanSpace ℝ (Fin n) →L[ℝ] E :=
  (1 - (p.2 : ℝ)) • Bordism.fibreDeriv F.extend (z, p.1) + (p.2 : ℝ) • F.centreDeriv p.1

theorem hasFDerivAt_interp {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ ball 0 1) (p : P × I) :
    HasFDerivAt (fun z ↦ F.interp z p) (F.interpDeriv z p) z :=
  ((F.hasFDerivAt_extend hz p.1).const_smul _).add
    (((F.centreDeriv p.1).hasFDerivAt.const_add _).const_smul _)

theorem interp_zero (p : P × I) : F.interp 0 p = F.extend (0, p.1) := by
  rw [interp, map_zero, add_zero, ← add_smul, sub_add_cancel, one_smul]

theorem interpDeriv_zero (p : P × I) : F.interpDeriv 0 p = F.centreDeriv p.1 := by
  rw [interpDeriv, centreDeriv, ← add_smul, sub_add_cancel, one_smul]

theorem continuousOn_interp :
    ContinuousOn (fun q : EuclideanSpace ℝ (Fin n) × (P × I) ↦ F.interp q.1 q.2)
      (ball 0 1 ×ˢ univ) := by
  have hA := F.continuous_centreDeriv
  have hc := F.continuous_extend_zero
  refine ((by fun_prop : Continuous fun q : EuclideanSpace ℝ (Fin n) × (P × I) ↦
    1 - (q.2.2 : ℝ)).continuousOn.smul (F.continuousOn_extend.comp
      (by fun_prop : Continuous fun q : EuclideanSpace ℝ (Fin n) × (P × I) ↦
        (q.1, q.2.1)).continuousOn fun q hq ↦ ⟨hq.1, mem_univ _⟩)).add ?_
  exact ((continuous_subtype_val.comp (continuous_snd.comp continuous_snd)).smul
    ((hc.comp (continuous_fst.comp continuous_snd)).add
      ((hA.comp (continuous_fst.comp continuous_snd)).clm_apply continuous_fst))).continuousOn

theorem continuousOn_interpDeriv :
    ContinuousOn (fun q : EuclideanSpace ℝ (Fin n) × (P × I) ↦ F.interpDeriv q.1 q.2)
      (ball 0 1 ×ˢ univ) := by
  have hA := F.continuous_centreDeriv
  refine ((by fun_prop : Continuous fun q : EuclideanSpace ℝ (Fin n) × (P × I) ↦
    1 - (q.2.2 : ℝ)).continuousOn.smul (F.continuousOn_fibreDeriv.comp
      (by fun_prop : Continuous fun q : EuclideanSpace ℝ (Fin n) × (P × I) ↦
        (q.1, q.2.1)).continuousOn fun q hq ↦ ⟨hq.1, mem_univ _⟩)).add ?_
  exact (by fun_prop : Continuous fun q : EuclideanSpace ℝ (Fin n) × (P × I) ↦
    (q.2.2 : ℝ) • F.centreDeriv q.2.1).continuousOn

/-- The first order approximations at the centres are smooth along fibres. -/
theorem smooth_affine (u : C(P', P)) (c : ℝ) :
    Bordism.IsSmoothAlongFibres (fun q : EuclideanSpace ℝ (Fin n) × P' ↦
      F.extend (0, u q.2) + F.centreDeriv (u q.2) (c • q.1)) (ball 0 1 ×ˢ univ) :=
  .of_contDiff_param (g := fun p : EuclideanSpace ℝ (Fin n) ×
      (E × (EuclideanSpace ℝ (Fin n) →L[ℝ] E)) ↦ p.2.1 + p.2.2 (c • p.1))
    (contDiff_snd.fst.add (contDiff_snd.snd.clm_apply (contDiff_fst.const_smul c)))
    (φ := fun s ↦ (F.extend (0, u s), F.centreDeriv (u s)))
    ((F.continuous_extend_zero.comp u.continuous).prodMk
      (F.continuous_centreDeriv.comp u.continuous)) _

/-- A retraction onto the manifold fixes the derivatives of the discs near which it is defined. -/
theorem fderiv_comp_fibreDeriv {U : Set E} (hU : IsOpen U) {ρ : E → E} (hρ : ContDiffOn ℝ ∞ ρ U)
    (hfix : ∀ x ∈ U, x ∈ M.carrier → ρ x = x) {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ ball 0 1)
    (s : P) (hzU : F.extend (z, s) ∈ U) :
    (fderiv ℝ ρ (F.extend (z, s))).comp (Bordism.fibreDeriv F.extend (z, s)) =
      Bordism.fibreDeriv F.extend (z, s) := by
  have hd := F.hasFDerivAt_extend hz s
  refine ((((hρ.contDiffAt (hU.mem_nhds hzU)).differentiableAt (by simp)).hasFDerivAt.comp z
    hd).congr_of_eventuallyEq ?_).unique hd
  filter_upwards [isOpen_ball.mem_nhds hz, hd.continuousAt.preimage_mem_nhds (hU.mem_nhds hzU)]
    with y hy hyU
  exact (hfix _ hyU (F.extend_mem hy s)).symm

/-- Near the centres the retracted interpolation lies in a given neighbourhood of the centres and
its derivative is close to that at the centre. -/
theorem exists_radius [CompactSpace P] {U : Set E} (hU : IsOpen U) {ρ : E → E}
    (hρ : ContDiffOn ℝ ∞ ρ U) (hfix : ∀ x ∈ U, x ∈ M.carrier → ρ x = x)
    (hc : ∀ s, F.extend (0, s) ∈ U) {V : Set (E × P)} (hV : IsOpen V)
    (hF : ∀ s, (F.extend (0, s), s) ∈ V) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ z : EuclideanSpace ℝ (Fin n), ‖z‖ < δ → ∀ p : P × I,
      F.interp z p ∈ U ∧ (ρ (F.interp z p), p.1) ∈ V ∧
        ‖(fderiv ℝ ρ (F.interp z p)).comp (F.interpDeriv z p) - F.centreDeriv p.1‖ < ε := by
  let S : Set (EuclideanSpace ℝ (Fin n) × (P × I)) :=
    {q | F.interp q.1 q.2 ∈ U ∧ (ρ (F.interp q.1 q.2), q.2.1) ∈ V ∧
      ‖(fderiv ℝ ρ (F.interp q.1 q.2)).comp (F.interpDeriv q.1 q.2) -
        F.centreDeriv q.2.1‖ < ε}
  have hS : ∀ p ∈ (univ : Set (P × I)), S ∈ 𝓝 ((0 : EuclideanSpace ℝ (Fin n)), p) := by
    intro p _
    have hmem : ball (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ (univ : Set (P × I)) ∈ 𝓝 (0, p) :=
      (isOpen_ball.prod isOpen_univ).mem_nhds ⟨mem_ball_self one_pos, mem_univ _⟩
    set Y : EuclideanSpace ℝ (Fin n) × (P × I) → E := fun q ↦ F.interp q.1 q.2 with hYdef
    set B : EuclideanSpace ℝ (Fin n) × (P × I) → EuclideanSpace ℝ (Fin n) →L[ℝ] E :=
      fun q ↦ F.interpDeriv q.1 q.2 with hBdef
    set A : EuclideanSpace ℝ (Fin n) × (P × I) → EuclideanSpace ℝ (Fin n) →L[ℝ] E :=
      fun q ↦ F.centreDeriv q.2.1 with hAdef
    have hY : ContinuousAt Y (0, p) := F.continuousOn_interp.continuousAt hmem
    have hB : ContinuousAt B (0, p) := F.continuousOn_interpDeriv.continuousAt hmem
    have hA : ContinuousAt A (0, p) :=
      (F.continuous_centreDeriv.comp (continuous_fst.comp continuous_snd)).continuousAt
    have hY0 : Y (0, p) = F.extend (0, p.1) := F.interp_zero p
    have hU' : U ∈ 𝓝 (Y (0, p)) := hU.mem_nhds (by rw [hY0]; exact hc _)
    have hDρ : ContinuousAt (fderiv ℝ ρ) (Y (0, p)) :=
      (hρ.continuousOn_fderiv_of_isOpen hU (by simp)).continuousAt hU'
    have hb : ContinuousAt (fun q ↦ (ρ (Y q), q.2.1)) (0, p) :=
      (ContinuousAt.comp (g := ρ) (f := Y) (hρ.continuousOn.continuousAt hU') hY).prodMk
        (continuous_fst.comp continuous_snd).continuousAt
    have hbV : (ρ (Y (0, p)), p.1) ∈ V := by
      rw [hY0, hfix _ (hc _) (F.extend_mem (mem_ball_self one_pos) _)]
      exact hF _
    have hd : ContinuousAt (fun q ↦ ‖(fderiv ℝ ρ (Y q)).comp (B q) - A q‖) (0, p) :=
      (((ContinuousAt.comp (g := fderiv ℝ ρ) (f := Y) hDρ hY).clm_comp hB).sub hA).norm
    have hd0 : ‖(fderiv ℝ ρ (Y (0, p))).comp (B (0, p)) - A (0, p)‖ < ε := by
      rw [hY0, hBdef, hAdef]
      simp only [F.interpDeriv_zero, centreDeriv]
      rwa [F.fderiv_comp_fibreDeriv hU hρ hfix (mem_ball_self one_pos) _ (hc _), sub_self,
        norm_zero]
    exact inter_mem (hY.preimage_mem_nhds hU') (inter_mem (hb.preimage_mem_nhds (hV.mem_nhds hbV))
      (hd.eventually (gt_mem_nhds hd0)))
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1
    (isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (0 : EuclideanSpace ℝ (Fin n)))
      (P := fun z p ↦ (z, p) ∈ S) hS)
  exact ⟨min δ (1 / 2), lt_min hδ (by norm_num), (min_le_right _ _).trans_lt (by norm_num),
    fun z hz p ↦ h (by rw [dist_zero_right]; exact hz.trans_le (min_le_left _ _)) p (mem_univ _)⟩

/-- A retracted interpolation defined on discs of some radius: near the centres it is injective,
with values in a given neighbourhood of the centres, is the given family at time zero and is as
smooth as the interpolation. -/
theorem exists_retracted [CompactSpace P] {V : Set (E × P)} (hV : IsOpen V)
    (hF : ∀ s, (F.extend (0, s), s) ∈ V) :
    ∃ (δ : ℝ) (Φ : EuclideanSpace ℝ (Fin n) → P × I → E)
      (DΦ : EuclideanSpace ℝ (Fin n) → P × I → EuclideanSpace ℝ (Fin n) →L[ℝ] E),
      0 < δ ∧ δ < 1 ∧
      ContinuousOn (fun q : EuclideanSpace ℝ (Fin n) × (P × I) ↦ Φ q.1 q.2) (ball 0 δ ×ˢ univ) ∧
      ContinuousOn (fun q : EuclideanSpace ℝ (Fin n) × (P × I) ↦ DΦ q.1 q.2) (ball 0 δ ×ˢ univ) ∧
      (∀ p, ContDiffOn ℝ ∞ (fun z ↦ Φ z p) (ball 0 δ)) ∧
      (∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) δ, ∀ p,
        HasFDerivAt (fun y ↦ Φ y p) (DΦ z p) z ∧ Φ z p ∈ M.carrier ∧ (Φ z p, p.1) ∈ V) ∧
      (∀ p, InjOn (fun y ↦ Φ y p) (ball 0 δ)) ∧
      (∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) δ, ∀ s,
        Φ z (s, 0) = F.extend (z, s) ∧ DΦ z (s, 0) = Bordism.fibreDeriv F.extend (z, s)) ∧
      (∀ p, Φ 0 p = F.extend (0, p.1) ∧ DΦ 0 p = F.centreDeriv p.1) ∧
      ∀ {Q : Type} [TopologicalSpace Q] (u : C(Q, P × I)) (c : ℝ),
        MapsTo (fun z ↦ c • z) (ball (0 : EuclideanSpace ℝ (Fin n)) 1) (ball 0 δ) →
        Bordism.IsSmoothAlongFibres (fun q : EuclideanSpace ℝ (Fin n) × Q ↦
          F.interp (c • q.1) (u q.2)) (ball 0 1 ×ˢ univ) →
        Bordism.IsSmoothAlongFibres (fun q : EuclideanSpace ℝ (Fin n) × Q ↦
          Φ (c • q.1) (u q.2)) (ball 0 1 ×ˢ univ) := by
  obtain ⟨U, ρ, hU, hKU, hρ, hρM, hfix⟩ := M.exists_retraction
    (isCompact_range F.continuous_extend_zero) (by
      rintro _ ⟨s, rfl⟩
      exact F.extend_mem (mem_ball_self one_pos) s)
  have hc : ∀ s, F.extend (0, s) ∈ U := fun s ↦ hKU ⟨s, rfl⟩
  obtain ⟨m, hm, hbound⟩ := F.exists_lower_bound
  obtain ⟨δ, hδ, hδ', hnear⟩ := F.exists_radius hU hρ hfix hc hV hF (half_pos hm)
  have hb : ∀ {z : EuclideanSpace ℝ (Fin n)}, z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) δ →
      z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 := fun hz ↦ ball_subset_ball hδ'.le hz
  have hnear' : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) δ, ∀ p, _ := fun z hz ↦
    hnear z (mem_ball_zero_iff.1 hz)
  have hsub : ball (0 : EuclideanSpace ℝ (Fin n)) δ ×ˢ (univ : Set (P × I)) ⊆ ball 0 1 ×ˢ univ :=
    prod_mono (ball_subset_ball hδ'.le) subset_rfl
  have hY := F.continuousOn_interp.mono hsub
  have hd : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) δ, ∀ p, HasFDerivAt
      (fun y ↦ ρ (F.interp y p)) ((fderiv ℝ ρ (F.interp z p)).comp (F.interpDeriv z p)) z :=
    fun z hz p ↦ ((hρ.contDiffAt (hU.mem_nhds (hnear' z hz p).1)).differentiableAt
      (by simp)).hasFDerivAt.comp z (F.hasFDerivAt_interp (hb hz) p)
  refine ⟨δ, fun z p ↦ ρ (F.interp z p),
    fun z p ↦ (fderiv ℝ ρ (F.interp z p)).comp (F.interpDeriv z p), hδ, hδ',
    hρ.continuousOn.comp hY fun q hq ↦ (hnear' _ hq.1 _).1,
    ((hρ.continuousOn_fderiv_of_isOpen hU (by simp)).comp hY
      fun q hq ↦ (hnear' _ hq.1 _).1).clm_comp (F.continuousOn_interpDeriv.mono hsub),
    fun p z hz ↦ ((hρ.contDiffAt (hU.mem_nhds (hnear' z hz p).1)).comp z
      (((F.contDiffAt_extend (hb hz) p.1).const_smul _).add
        ((contDiffAt_const.add (F.centreDeriv p.1).contDiff.contDiffAt).const_smul
          _))).contDiffWithinAt,
    fun z hz p ↦ ⟨hd z hz p, hρM _ (hnear' z hz p).1, (hnear' z hz p).2.1⟩,
    fun p y hy y' hy' he ↦ ?_, fun z hz s ↦ ?_, fun p ↦ ?_, fun u c hcu h ↦ ?_⟩
  · have hmv := (convex_ball (0 : EuclideanSpace ℝ (Fin n)) δ)
      |>.norm_image_sub_le_of_norm_hasFDerivWithin_le'
        (fun z hz ↦ (hd z hz p).hasFDerivWithinAt) (fun z hz ↦ (hnear' z hz p).2.2.le) hy hy'
    rw [show ρ (F.interp y' p) - ρ (F.interp y p) = 0 from sub_eq_zero.2 he.symm, zero_sub,
      norm_neg] at hmv
    refine (sub_eq_zero.1 (norm_le_zero_iff.1 ?_)).symm
    nlinarith [hbound p.1 (y' - y)]
  · have hi : F.interp z (s, 0) = F.extend (z, s) := by simp [interp]
    have hzU : F.extend (z, s) ∈ U := hi ▸ (hnear' z hz (s, 0)).1
    refine ⟨?_, ?_⟩
    · show ρ (F.interp z (s, 0)) = _
      rw [hi, hfix _ hzU (F.extend_mem (hb hz) s)]
    · show (fderiv ℝ ρ (F.interp z (s, 0))).comp _ = _
      rw [hi,
        show F.interpDeriv z (s, 0) = Bordism.fibreDeriv F.extend (z, s) by simp [interpDeriv],
        F.fderiv_comp_fibreDeriv hU hρ hfix (hb hz) s hzU]
  · refine ⟨?_, ?_⟩
    · show ρ (F.interp 0 p) = _
      rw [F.interp_zero, hfix _ (hc _) (F.extend_mem (mem_ball_self one_pos) _)]
    · show (fderiv ℝ ρ (F.interp 0 p)).comp _ = _
      rw [F.interp_zero, F.interpDeriv_zero]
      exact F.fderiv_comp_fibreDeriv hU hρ hfix (mem_ball_self one_pos) _ (hc _)
  · exact (Bordism.IsSmoothAlongFibres.of_contDiffOn_fst (W := U ×ˢ univ) hU hρ
      fun q hq ↦ hq.1).comp h (isOpen_ball.prod isOpen_univ) (hU.prod isOpen_univ)
        fun q hq ↦ ⟨(hnear' _ (hcu hq.1) _).1, mem_univ _⟩

/-- Matrices near the identity over the centre are joined to it by invertible ones. -/
theorem exists_det_ne_zero {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    (R : C(Disc n × Y, Matrix (Fin n) (Fin n) ℝ))
    (hR : ∀ y, R (⟨0, mem_ball_self one_pos⟩, y) = 1) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ x : Disc n, ‖x.1‖ < η → ∀ (y : Y) (t : I),
      ((1 - (t : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ) + (t : ℝ) • R (x, y)).det ≠ 0 := by
  let f : Disc n × (Y × I) → Matrix (Fin n) (Fin n) ℝ := fun q ↦
    (1 - (q.2.2 : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ) + (q.2.2 : ℝ) • R (q.1, q.2.1)
  have hf : Continuous f :=
    ((continuous_const.sub (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))).smul
      continuous_const).add ((continuous_subtype_val.comp (continuous_snd.comp continuous_snd)).smul
        (R.continuous.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))))
  have hev : ∀ y ∈ (univ : Set (Y × I)), ∀ᶠ q in
      𝓝 ((⟨0, mem_ball_self one_pos⟩ : Disc n), y), (f q).det ≠ 0 := by
    intro y _
    refine (Continuous.matrix_det hf).continuousAt.eventually_ne ?_
    show ((1 - (y.2 : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ) + (y.2 : ℝ) • R (_, y.1)).det ≠ 0
    rw [hR, ← add_smul, sub_add_cancel, one_smul, Matrix.det_one]
    exact one_ne_zero
  obtain ⟨η, hη, h⟩ := Metric.eventually_nhds_iff.1
    (isCompact_univ.eventually_forall_of_forall_eventually
      (x₀ := (⟨0, mem_ball_self one_pos⟩ : Disc n))
      (P := fun x y ↦ (f (x, y)).det ≠ 0) hev)
  refine ⟨min η 1, lt_min hη one_pos, min_le_right _ _, fun x hx y t ↦
    h ?_ (y, t) (mem_univ _)⟩
  rw [Subtype.dist_eq, dist_zero_right]
  exact hx.trans_le (min_le_left _ _)

/-- The homotopy of framings along a retracted interpolation: near the centres it ends with the
derivatives, and at time zero it is the given one, scaled. -/
theorem exists_framing [CompactSpace P] {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) 1)
    (pt : C(Disc n × (P × I), M.carrier)) (v : C(Disc n × (P × I), Fin n → E))
    (hv : ∀ q a, v q a ∈ Submodule.span ℝ (range (M.vec (pt q))))
    (h₀ : ∀ q : Disc n × (P × I), q.1.1 = 0 ∨ q.2.2 = 0 →
      pt q = F.toFun (smulDisc δ (Ioc_subset_Icc_self hδ) q.1, q.2.1) ∧
      ∀ a, v q a = Bordism.fibreDeriv F.extend (δ • q.1.1, q.2.1) (EuclideanSpace.single a 1)) :
    ∃ (η : ℝ) (hη : η ∈ Ioc (0 : ℝ) 1)
      (G : C((Disc n × (P × I)) × I, Matrix (Fin n) (Fin n) ℝ)),
      (∀ q, (G q).det ≠ 0) ∧ (∀ q, G (q, 0) = 1) ∧
      (∀ x p a, v (smulDisc η (Ioc_subset_Icc_self hη) x, p) a =
        ∑ b, G ((x, p), 1) b a • M.vec (pt (smulDisc η (Ioc_subset_Icc_self hη) x, p)) b) ∧
      ∀ x s t, G ((x, (s, 0)), t) = F.homotopy ((smulDisc δ (Ioc_subset_Icc_self hδ)
        (smulDisc η (Ioc_subset_Icc_self hη) x), s), t) := by
  obtain ⟨C, hC⟩ := M.exists_coefficients pt v hv
  let γ : C((Disc n × (P × I)) × I, Matrix (Fin n) (Fin n) ℝ) :=
    ⟨fun q ↦ F.homotopy ((smulDisc δ (Ioc_subset_Icc_self hδ) q.1.1, q.1.2.1), q.2),
      F.homotopy.continuous.comp ((((Continuous.subtype_mk (by fun_prop) _).prodMk
        (continuous_fst.comp (continuous_snd.comp continuous_fst))).prodMk continuous_snd))⟩
  have hunit : ∀ q, IsUnit (γ q).det := fun q ↦ isUnit_iff_ne_zero.2 (F.det_ne_zero _)
  have hg : Continuous fun q ↦ γ (q, 1) := γ.continuous.comp (by fun_prop)
  let R : C(Disc n × (P × I), Matrix (Fin n) (Fin n) ℝ) :=
    ⟨fun q ↦ (γ (q, 1))⁻¹ * C q, by
      refine Continuous.matrix_mul ?_ C.continuous
      simp only [Matrix.inv_def, Ring.inverse_eq_inv']
      exact (hg.matrix_det.inv₀ fun q ↦ (hunit _).ne_zero).smul hg.matrix_adjugate⟩
  have hR1 : ∀ q : Disc n × (P × I), q.1.1 = 0 ∨ q.2.2 = 0 → R q = 1 := fun q hq ↦ by
    have hCγ : C q = γ (q, 1) := M.eq_of_sum_smul_vec (pt q) fun a ↦ by
      rw [← hC q a, (h₀ q hq).2 a, (h₀ q hq).1]
      exact F.fibreDeriv_single (smulDisc δ (Ioc_subset_Icc_self hδ) q.1) q.2.1 a
    show (γ (q, 1))⁻¹ * C q = 1
    rw [hCγ, Matrix.nonsing_inv_mul _ (hunit _)]
  obtain ⟨η, hη, hη', hdet⟩ := exists_det_ne_zero R fun y ↦ hR1 _ (.inl rfl)
  have hηI : η ∈ Icc (0 : ℝ) 1 := ⟨hη.le, hη'⟩
  let q₁ : C(Disc n × (P × I), Disc n × (P × I)) :=
    ⟨fun q ↦ (smulDisc η hηI q.1, q.2),
      (Continuous.subtype_mk (by fun_prop) _).prodMk continuous_snd⟩
  refine ⟨η, ⟨hη, hη'⟩, ⟨fun q ↦ γ (q₁ q.1, q.2) *
      ((1 - (q.2 : ℝ)) • 1 + (q.2 : ℝ) • R (q₁ q.1)),
    (γ.continuous.comp ((q₁.continuous.comp continuous_fst).prodMk continuous_snd)).matrix_mul
      (((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).smul
        continuous_const).add ((continuous_subtype_val.comp continuous_snd).smul
          (R.continuous.comp (q₁.continuous.comp continuous_fst))))⟩,
    fun q ↦ ?_, fun q ↦ ?_, fun x p a ↦ ?_, fun x s t ↦ ?_⟩
  · rw [ContinuousMap.coe_mk, Matrix.det_mul]
    refine mul_ne_zero (hunit _).ne_zero (hdet _ ?_ _ _)
    show ‖η • q.1.1.1‖ < η
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hη]
    exact mul_lt_of_lt_one_right hη (mem_ball_zero_iff.1 q.1.1.2)
  · simp only [ContinuousMap.coe_mk, Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero,
      mul_one]
    exact F.homotopy_zero _
  · simp only [ContinuousMap.coe_mk, Set.Icc.coe_one, sub_self, zero_smul, zero_add, one_smul]
    show _ = ∑ b, (γ (q₁ (x, p), 1) * ((γ (q₁ (x, p), 1))⁻¹ * C (q₁ (x, p)))) b a • _
    rw [Matrix.mul_nonsing_inv_cancel_left _ _ (hunit _)]
    exact hC (q₁ (x, p)) a
  · show γ (q₁ (x, (s, 0)), t) * _ = _
    rw [hR1 (q₁ (x, (s, 0))) (.inr rfl), ← add_smul, sub_add_cancel, one_smul, mul_one]
    rfl

/-- Shrunk discs are joined, through discs in a given neighbourhood of the centres, to discs
smooth along fibres; where the given family is smooth, so is the path. -/
theorem exists_linearisation [CompactSpace P] {V : Set (E × P)} (hV : IsOpen V)
    (hF : ∀ s, (F.extend (0, s), s) ∈ V) :
    ∃ (δ : ℝ) (hδ : δ ∈ Ioc (0 : ℝ) 1) (L : ContinuousDisc M (P × I)),
      (∀ x s, L.toFun (x, (s, 0)) = (F.scale (.const _ δ) fun _ ↦ hδ).toFun (x, s)) ∧
      (∀ x s t, L.homotopy ((x, (s, 0)), t) =
        (F.scale (.const _ δ) fun _ ↦ hδ).homotopy ((x, s), t)) ∧
      (∀ x p, ((L.toFun (x, p) : E), p.1) ∈ V) ∧
      (L.comap ⟨fun s ↦ (s, 1), by fun_prop⟩).IsSmooth ∧
      ∀ {Q : Type} [TopologicalSpace Q] (u : C(Q, P)), (F.comap u).IsSmooth →
        (L.comap (u.prodMap (ContinuousMap.id I))).IsSmooth := by
  obtain ⟨δ₀, Φ, DΦ, hδ₀, hδ₀', hΦc, hDΦc, hΦs, hΦ, hinj, hstart, hcentre, hsmooth⟩ :=
    F.exists_retracted hV hF
  have hδ₀I : δ₀ ∈ Ioc (0 : ℝ) 1 := ⟨hδ₀, hδ₀'.le⟩
  have hlt : ∀ x : Disc n, δ₀ • x.1 ∈ ball (0 : EuclideanSpace ℝ (Fin n)) δ₀ := fun x ↦ by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hδ₀]
    exact mul_lt_of_lt_one_right hδ₀ (mem_ball_zero_iff.1 x.2)
  have hz : Continuous fun q : Disc n × (P × I) ↦ (δ₀ • q.1.1, q.2) := by fun_prop
  let pt : C(Disc n × (P × I), M.carrier) :=
    ⟨fun q ↦ ⟨Φ (δ₀ • q.1.1) q.2, (hΦ _ (hlt q.1) _).2.1⟩,
      (hΦc.comp_continuous hz fun q ↦ ⟨hlt q.1, mem_univ _⟩).subtype_mk _⟩
  let v : C(Disc n × (P × I), Fin n → E) :=
    ⟨fun q a ↦ DΦ (δ₀ • q.1.1) q.2 (EuclideanSpace.single a 1), continuous_pi fun a ↦
      (hDΦc.comp_continuous hz fun q ↦ ⟨hlt q.1, mem_univ _⟩).clm_apply continuous_const⟩
  obtain ⟨η, hη, G, hGdet, hG0, hG1, hGs⟩ := F.exists_framing hδ₀I pt v
    (fun q a ↦ by
      rw [M.span_eq]
      refine Submodule.subset_span (tangentConeAt_mono (image_subset_iff.2
        fun w (hw : w ∈ ball (0 : EuclideanSpace ℝ (Fin n)) δ₀) ↦ (hΦ w hw q.2).2.1) ?_)
      exact (hΦ _ (hlt q.1) q.2).1.hasFDerivWithinAt.mapsTo_tangent_cone
        (s := ball (0 : EuclideanSpace ℝ (Fin n)) δ₀) (by
          rw [tangentConeAt_of_mem_nhds (isOpen_ball.mem_nhds (hlt q.1))]
          exact mem_univ _))
    (fun q hq ↦ by
      have h : Φ (δ₀ • q.1.1) q.2 = F.extend (δ₀ • q.1.1, q.2.1) ∧
          DΦ (δ₀ • q.1.1) q.2 = Bordism.fibreDeriv F.extend (δ₀ • q.1.1, q.2.1) := by
        rcases hq with h | h
        · rw [h, smul_zero]
          exact hcentre q.2
        · have := hstart _ (hlt q.1) q.2.1
          rwa [← h] at this
      exact ⟨Subtype.ext (h.1.trans (F.extend_coe (smulDisc δ₀ (Ioc_subset_Icc_self hδ₀I) q.1) _)),
        fun a ↦ congrArg (· (EuclideanSpace.single a 1)) h.2⟩)
  let δ := δ₀ * η
  have hδ : δ ∈ Ioc (0 : ℝ) 1 := ⟨mul_pos hδ₀ hη.1, mul_le_one₀ hδ₀'.le hη.1.le hη.2⟩
  have hzη : ∀ x : Disc n, δ₀ • (smulDisc η (Ioc_subset_Icc_self hη) x).1 = δ • x.1 :=
    fun x ↦ smul_smul δ₀ η x.1
  have hltδ : ∀ x : Disc n, δ • x.1 ∈ ball (0 : EuclideanSpace ℝ (Fin n)) δ₀ :=
    fun x ↦ hzη x ▸ hlt _
  let q₁ : C(Disc n × (P × I), Disc n × (P × I)) :=
    ⟨fun q ↦ (smulDisc η (Ioc_subset_Icc_self hη) q.1, q.2),
      (Continuous.subtype_mk (by fun_prop) _).prodMk continuous_snd⟩
  have hval : ∀ (x : Disc n) (p : P × I), ((pt (q₁ (x, p)) : M.carrier) : E) = Φ (δ • x.1) p :=
    fun x p ↦ congrArg (Φ · p) (hzη x)
  let L : ContinuousDisc M (P × I) :=
    { toFun := pt.comp q₁
      homotopy := ⟨fun q ↦ δ ^ (q.2 : ℝ) • G q,
        (continuous_const.rpow (continuous_subtype_val.comp continuous_snd)
          fun _ ↦ Or.inl hδ.1.ne').smul G.continuous⟩
      smooth := fun p ↦ ((hΦs p).comp (contDiff_id.const_smul δ).contDiffOn
        fun y hy ↦ hltδ ⟨y, hy⟩).congr fun y hy ↦
          (discExtend_coe _ ⟨y, hy⟩ p).trans (hval ⟨y, hy⟩ p)
      injective := fun p x y h ↦ Subtype.ext (smul_right_injective _ hδ.1.ne'
        (hinj p (hltδ x) (hltδ y)
          ((hval x p).symm.trans ((congrArg Subtype.val h).trans (hval y p)))))
      det_ne_zero := fun q ↦ by
        rw [ContinuousMap.coe_mk, Matrix.det_smul]
        exact mul_ne_zero (pow_ne_zero _ (Real.rpow_pos_of_pos hδ.1 _).ne') (hGdet q)
      homotopy_zero := fun q ↦ by simp [hG0 q]
      homotopy_one := fun x p a ↦ by
        have hd : HasFDerivAt (fun y ↦ Φ (δ • y) p) ((DΦ (δ • x.1) p).comp
            (δ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))) x.1 :=
          ((hΦ _ (hltδ x) p).1).comp x.1 ((hasFDerivAt_id x.1).const_smul δ)
        rw [Bordism.fibreDeriv, (hd.congr_of_eventuallyEq (eventually_of_mem
          (isOpen_ball.mem_nhds x.2) fun y hy ↦
            (discExtend_coe _ ⟨y, hy⟩ p).trans (hval ⟨y, hy⟩ p))).fderiv]
        simp only [ContinuousMap.coe_mk, Set.Icc.coe_one, Real.rpow_one,
          ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply, map_smul,
          Matrix.smul_apply, smul_eq_mul, ← smul_smul, ← Finset.smul_sum]
        refine congrArg (δ • ·) (Eq.trans ?_ (hG1 x p a))
        exact congrArg (fun z ↦ DΦ z p (EuclideanSpace.single a 1)) (hzη x).symm }
  have hsm : ∀ {Q : Type} [TopologicalSpace Q] (u : C(Q, P × I)),
      Bordism.IsSmoothAlongFibres (fun q : EuclideanSpace ℝ (Fin n) × Q ↦
        F.interp (δ • q.1) (u q.2)) (ball 0 1 ×ˢ univ) → (L.comap u).IsSmooth := fun u h ↦
    (isSmooth_iff_of_eqOn _ fun q hq ↦
      ((L.comap u).extend_coe ⟨q.1, hq.1⟩ q.2).trans (by exact hval ⟨q.1, hq.1⟩ (u q.2))).2
        (hsmooth u δ (fun y hy ↦ hltδ ⟨y, hy⟩) h)
  refine ⟨δ, hδ, L, fun x s ↦ ?_, fun x s t ↦ ?_, fun x p ↦ (hΦ _ (hlt _) p).2.2, hsm _ ?_,
    fun u hu ↦ hsm _ ?_⟩
  · refine Subtype.ext ((hval x (s, 0)).trans ((hstart _ (hltδ x) s).1.trans ?_))
    exact F.extend_coe (smulDisc δ (Ioc_subset_Icc_self hδ) x) s
  · show δ ^ (t : ℝ) • G ((x, (s, 0)), t) = δ ^ (t : ℝ) • F.homotopy _
    rw [hGs]
    exact congrArg (fun y ↦ δ ^ (t : ℝ) • F.homotopy ((y, s), t)) (Subtype.ext (hzη x))
  · refine (F.smooth_affine (ContinuousMap.id P) δ).congr (isOpen_ball.prod isOpen_univ)
      fun q _ ↦ ?_
    simp [interp]
  · have hfst := (hu.comap ⟨Prod.fst, continuous_fst (X := _) (Y := I)⟩).scale (.const _ δ)
      fun _ ↦ hδ
    have hpair := (((isSmooth_iff_of_eqOn _ (extend_scale _ _ _)).1 hfst)).prodMk
      (F.smooth_affine (u.comp ⟨Prod.fst, continuous_fst⟩) δ)
    exact (Bordism.IsSmoothAlongFibres.of_contDiff_param
      (g := fun p : (E × E) × ℝ ↦ (1 - p.2) • p.1.1 + p.2 • p.1.2) (by fun_prop)
      (φ := fun s ↦ (s.2 : ℝ)) (by fun_prop) univ).comp hpair
        (isOpen_ball.prod isOpen_univ) isOpen_univ (mapsTo_univ _ _)

/-! ## Smoothing -/

/-- A continuous family of framed discs over a compact space is joined to a family smooth along
fibres by a path which first stays inside the given discs and then in a given neighbourhood of
their centres, and which is smooth wherever the given family is. -/
theorem exists_smoothing [CompactSpace P] {V : Set (E × P)} (hV : IsOpen V)
    (hF : ∀ s, (F.extend (0, s), s) ∈ V) :
    ∃ D : ContinuousDisc M (P × I),
      D.comap ⟨fun s ↦ (s, 0), by fun_prop⟩ = F ∧
      (∀ x s (τ : I), (τ : ℝ) ≤ 1 / 2 → ∃ y, D.toFun (x, (s, τ)) = F.toFun (y, s)) ∧
      (∀ x s (τ : I), 1 / 2 ≤ (τ : ℝ) → ((D.toFun (x, (s, τ)) : E), s) ∈ V) ∧
      (D.comap ⟨fun s ↦ (s, 1), by fun_prop⟩).IsSmooth ∧
      ∀ {Q : Type} [TopologicalSpace Q] (u : C(Q, P)), (F.comap u).IsSmooth →
        (D.comap (u.prodMap (ContinuousMap.id I))).IsSmooth := by
  obtain ⟨δ, hδ, L, hfun, hhom, hLV, hLsmooth, hLnat⟩ := F.exists_linearisation hV hF
  let r : C(P × I, ℝ) := ⟨fun p ↦ max δ (1 - 2 * (p.2 : ℝ) * (1 - δ)), by fun_prop⟩
  have hr : ∀ p, r p ∈ Ioc (0 : ℝ) 1 := fun p ↦
    ⟨hδ.1.trans_le (le_max_left _ _), max_le hδ.2 (by nlinarith [p.2.2.1, hδ.2])⟩
  let A := (F.comap ⟨Prod.fst, continuous_fst⟩).scale r hr
  let w : C(P × I, P × I) :=
    ⟨fun p ↦ (p.1, projIcc 0 1 zero_le_one (2 * (p.2 : ℝ) - 1)),
      continuous_fst.prodMk (continuous_projIcc.comp (by fun_prop))⟩
  let B := L.comap w
  let ta : C(P × I, ℝ) := ⟨fun p ↦ (p.2 : ℝ), by fun_prop⟩
  let tb : C(P × I, ℝ) := .const _ (1 / 2)
  have hseam : ∀ p : P × I, ta p = tb p → r p = δ ∧ w p = (p.1, 0) := fun p h ↦ by
    have h' : (p.2 : ℝ) = 1 / 2 := h
    refine ⟨?_, Prod.ext rfl ?_⟩
    · show max δ (1 - 2 * (p.2 : ℝ) * (1 - δ)) = δ
      rw [h', max_eq_left]
      linarith
    · show projIcc 0 1 zero_le_one (2 * (p.2 : ℝ) - 1) = 0
      rw [h']
      exact (projIcc_of_le_left _ (by norm_num)).trans rfl
  have hf : ∀ x p, ta p = tb p → A.toFun (x, p) = B.toFun (x, p) := fun x p h ↦ by
    refine Eq.trans ?_ ((congrArg (fun q ↦ L.toFun (x, q)) (hseam p h).2).trans (hfun x p.1)).symm
    exact congrArg (fun y ↦ F.toFun (y, p.1))
      (Subtype.ext (congrArg (· • x.1) (hseam p h).1))
  have hh : ∀ x p t, ta p = tb p → A.homotopy ((x, p), t) = B.homotopy ((x, p), t) :=
    fun x p t h ↦ by
    refine Eq.trans ?_ ((congrArg (fun q ↦ L.homotopy ((x, q), t)) (hseam p h).2).trans
      (hhom x p.1 t)).symm
    exact congrArg₂ (fun (c : ℝ) y ↦ c ^ (t : ℝ) • F.homotopy ((y, p.1), t)) (hseam p h).1
      (Subtype.ext (congrArg (· • x.1) (hseam p h).1))
  refine ⟨A.glue B ta tb hf hh, ?_, fun x s τ h ↦ ?_, fun x s τ h ↦ ?_, ?_, fun u hu ↦ ?_⟩
  · have h0 : ∀ s, r (s, 0) = 1 := fun s ↦ by
      show max δ (1 - 2 * ((0 : I) : ℝ) * (1 - δ)) = 1
      simp [hδ.2]
    have hpt : ∀ (x : Disc n) s, smulDisc (r (s, 0)) (Ioc_subset_Icc_self (hr (s, 0))) x = x :=
      fun x s ↦ Subtype.ext (by simp [smulDisc, h0 s])
    refine ContinuousDisc.ext (ContinuousMap.ext fun q ↦ ?_) (ContinuousMap.ext fun q ↦ ?_)
    · refine (if_pos ?_).trans (congrArg (fun y ↦ F.toFun (y, q.2)) (hpt q.1 q.2))
      show ((0 : I) : ℝ) ≤ 1 / 2
      simp
    · refine (if_pos ?_).trans ?_
      · show ((0 : I) : ℝ) ≤ 1 / 2
        simp
      · show r (q.1.2, 0) ^ (q.2 : ℝ) • F.homotopy
          ((smulDisc (r (q.1.2, 0)) (Ioc_subset_Icc_self (hr (q.1.2, 0))) q.1.1, q.1.2), q.2) = _
        rw [hpt, h0, Real.one_rpow, one_smul]
  · exact ⟨_, if_pos h⟩
  · by_cases h' : (τ : ℝ) ≤ 1 / 2
    · have he : ta (s, τ) = tb (s, τ) := le_antisymm h' h
      rw [show (A.glue B ta tb hf hh).toFun (x, (s, τ)) = A.toFun (x, (s, τ)) from if_pos h',
        hf x (s, τ) he]
      exact hLV x (w (s, τ))
    · rw [show (A.glue B ta tb hf hh).toFun (x, (s, τ)) = B.toFun (x, (s, τ)) from if_neg h']
      exact hLV x (w (s, τ))
  · have h1 : w.comp ⟨fun s : P ↦ (s, (1 : I)), by fun_prop⟩ =
        ⟨fun s : P ↦ (s, (1 : I)), by fun_prop⟩ := ContinuousMap.ext fun s ↦ Prod.ext rfl (by
      show projIcc 0 1 zero_le_one (2 * ((1 : I) : ℝ) - 1) = 1
      exact (projIcc_of_right_le _ (by norm_num)).trans rfl)
    refine (isSmooth_iff_of_eqOn _ fun q hq ↦ ?_).2 hLsmooth
    refine (A.extend_glue B ta tb hf hh (x := (q.1, (q.2, (1 : I)))) ⟨hq.1, mem_univ _⟩).trans
      ((if_neg ?_).trans ?_)
    · show ¬((1 : I) : ℝ) ≤ 1 / 2
      norm_num
    · exact congrArg (fun p ↦ L.extend (q.1, p)) (DFunLike.congr_fun h1 q.2)
  · refine (isSmooth_iff_of_eqOn _ fun q hq ↦
      A.extend_glue B ta tb hf hh (x := (q.1, (u q.2.1, q.2.2))) ⟨hq.1, mem_univ _⟩).2 ?_
    refine Bordism.IsSmoothAlongFibres.ite_le (a := fun p : _ × I ↦ (p.2 : ℝ))
      (b := fun _ ↦ 1 / 2) (by fun_prop) (by fun_prop) isOpen_ball
      (f := fun q ↦ A.extend (q.1, (u q.2.1, q.2.2)))
      (g := fun q ↦ B.extend (q.1, (u q.2.1, q.2.2)))
      ?_ ?_ fun p h e he ↦ (A.extend_coe ⟨e, he⟩ _).trans
        ((congrArg Subtype.val (hf _ (u p.1, p.2) h)).trans (B.extend_coe ⟨e, he⟩ _).symm)
    · exact (hu.comap ⟨Prod.fst, continuous_fst⟩).scale (r.comp (u.prodMap (ContinuousMap.id I)))
        fun p ↦ hr _
    · exact (hLnat u hu).comap ⟨fun p : _ × I ↦ (p.1, (w (u p.1, p.2)).2),
        continuous_fst.prodMk (continuous_snd.comp (w.continuous.comp (by fun_prop)))⟩

end ContinuousDisc

end Canon
