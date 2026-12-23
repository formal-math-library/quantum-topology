/-
Zeros of the equation of a deformed source are smooth inside.
-/
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.DeformedLead
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.WeakDiffeo
import Canon.Lemmas.FloerAnalysis.GLUA.InteriorSmooth
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Interior regularity on a deformed source

Let `v` be a smooth map of an open set of the plane that near every point is either regular or
holomorphic, and let `A` be a smooth family of structures of the plane.  A continuous map with
locally `p`-integrable weak partial derivatives that solves
`∂U/∂s + deformedLead (A (re v, U)) (pulledStructure v) ∂U/∂t = 0` almost everywhere is smooth, and
its differential carries the pulled back structure to `A`.  Where `v` is holomorphic this is
interior regularity; where it is regular it is interior regularity read in the coordinate `v`.

## Main results

* `BorderedFloer.Strips.contDiffOn_of_deformed_equation`: the regularity.
-/

open scoped Topology ContDiff ENNReal
open Set Filter MeasureTheory FloerAnalysis StableMappingClass.Moduli BorderedRiemannSurface

noncomputable section

namespace BorderedFloer.Strips

private abbrev toC : (ℝ × ℝ) ≃L[ℝ] ℂ := ContinuousLinearEquiv.symm Complex.equivRealProdCLM
private abbrev ofC : ℂ ≃L[ℝ] ℝ × ℝ := Complex.equivRealProdCLM

private theorem toC_one : toC (1, 0) = 1 := by simp [Complex.ext_iff]

private theorem toC_I : toC (0, 1) = Complex.I := by simp [Complex.ext_iff]

/-- The differential of a plane map, as a map of complex numbers. -/
private theorem fderiv_toC {v : ℂ → ℂ} {x : ℝ × ℝ} (hv : DifferentiableAt ℝ v (toC x))
    (a : ℝ × ℝ) : fderiv ℝ (fun y => ofC (v (toC y))) x a = ofC (fderiv ℝ v (toC x) (toC a)) := by
  have h : HasFDerivAt (fun y => ofC (v (toC y))) _ x :=
    ((ofC : ℂ ≃L[ℝ] (ℝ × ℝ)) : ℂ →L[ℝ] ℝ × ℝ).hasFDerivAt.comp x (hv.hasFDerivAt.comp x
      ((toC : (ℝ × ℝ) ≃L[ℝ] ℂ) : ℝ × ℝ →L[ℝ] ℂ).hasFDerivAt)
  rw [h.fderiv]
  rfl

/-- Where a plane map is regular it preserves the orientation. -/
private theorem det_fderiv_pos {v : ℂ → ℂ} {x : ℝ × ℝ} (hv : DifferentiableAt ℝ v (toC x))
    (h : ‖wirtingerBar v (toC x)‖ < ‖wirtinger v (toC x)‖) :
    0 < (fderiv ℝ (fun y => ofC (v (toC y))) x).det := by
  have h' := pow_lt_pow_left₀ h (norm_nonneg _) two_ne_zero
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq] at h'
  rw [det_plane, fderiv_toC hv, fderiv_toC hv, toC_one, toC_I]
  simp only [wirtinger, wirtingerBar, Complex.normSq_apply, Complex.div_ofNat_re,
    Complex.div_ofNat_im, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im] at h'
  simp only [Complex.equivRealProdCLM_apply]
  nlinarith

variable {σ : Type*} [NormedAddCommGroup σ] [NormedSpace ℝ σ] {p : ℝ≥0∞}
  {A : ℝ × ℂ → ℂ →L[ℝ] ℂ} {W : Set (ℝ × ℂ)} {v : ℂ → ℂ} {O : Set (ℝ × ℝ)} {U gs gt : ℝ × ℝ → ℂ}

/-- The regularity where the map is holomorphic. -/
private theorem regularity_holomorphic (hp : 2 < p) (hp' : p ≠ ⊤) (hW : IsOpen W)
    (hA : ContDiffOn ℝ ∞ A W) (hA2 : ∀ q ∈ W, ∀ w, A q (A q w) = -w) (hO : IsOpen O)
    (hv : ∀ x ∈ O, ContDiffAt ℝ ∞ v (toC x)) (hU : ContinuousOn U O)
    (hmem : ∀ x ∈ O, ((v (toC x)).re, U x) ∈ W)
    (hgs : ∀ K ⊆ O, IsCompact K → MemLp gs p (volume.restrict K))
    (hgt : ∀ K ⊆ O, IsCompact K → MemLp gt p (volume.restrict K))
    (hws : HasWeakPartial O (1, 0) U gs) (hwt : HasWeakPartial O (0, 1) U gt)
    (hhol : ∀ x ∈ O, wirtingerBar v (toC x) = 0)
    (heq : ∀ᵐ x ∂volume.restrict O, gs x +
      deformedLead (A ((v (toC x)).re, U x)) (pulledStructure v (toC x)) (gt x) = 0) :
    ContDiffOn ℝ ∞ U O ∧ ∀ x ∈ O, ∀ w : ℂ,
      fderiv ℝ U x (ofC (pulledStructure v (toC x) w)) =
        A ((v (toC x)).re, U x) (fderiv ℝ U x (ofC w)) := by
  have hlead : ∀ x ∈ O, ∀ B, deformedLead B (pulledStructure v (toC x)) = B := fun x hx B =>
    deformedLead_of_standard B (by simp [pulledStructure_of_wirtingerBar_eq_zero (hhol x hx)])
  set m : (ℝ × ℝ) × ℂ → ℝ × ℂ := fun q => ((v (toC q.1)).re, q.2)
  have hm : ContDiffOn ℝ ∞ m (O ×ˢ univ) := fun q hq =>
    (((Complex.reCLM.contDiff.contDiffAt.comp q
      ((hv q.1 hq.1).comp q (((toC : (ℝ × ℝ) ≃L[ℝ] ℂ) : ℝ × ℝ →L[ℝ] ℂ).contDiff.contDiffAt.comp q
        contDiffAt_fst)))).prodMk contDiffAt_snd).contDiffWithinAt
  set D := (O ×ˢ univ) ∩ m ⁻¹' W
  have hD : IsOpen D := hm.continuousOn.isOpen_inter_preimage (hO.prod isOpen_univ) hW
  have h := contDiffOn_of_weak_quasilinear hp hp' hO hD (A := fun q => A (m q))
    (B := fun _ => (0 : ℂ)) (hA.comp (hm.mono inter_subset_left) fun q hq => hq.2)
    contDiffOn_const (fun q hq w => hA2 _ hq.2 w) hU
    (fun x hx => ⟨⟨hx, mem_univ _⟩, hmem x hx⟩) hgs hgt hws hwt (by
      filter_upwards [heq, ae_restrict_mem hO.measurableSet] with x hx hxO
      rwa [hlead x hxO] at hx)
  refine ⟨h.1, fun x hx => ?_⟩
  obtain ⟨hS, hq⟩ := pulledStructure_facts (.inr (hhol x hx))
  refine (deformed_equation_iff
    (M := (fderiv ℝ U x).comp ((ofC : ℂ ≃L[ℝ] (ℝ × ℝ)) : ℂ →L[ℝ] ℝ × ℝ))
    (hA2 _ (hmem x hx)) hS hq.ne').2 ?_
  rw [hlead x hx]
  simpa using h.2 x hx

/-- The regularity in a coordinate given by the map. -/
private theorem regularity_regular (hp : 2 < p) (hp' : p ≠ ⊤) (hW : IsOpen W)
    (hA : ContDiffOn ℝ ∞ A W) (hA2 : ∀ q ∈ W, ∀ w, A q (A q w) = -w) {U' : Set (ℝ × ℝ)}
    (hO : IsOpen O) (hU' : IsOpen U') {G : ℝ × ℝ → ℝ × ℝ}
    (hv : ∀ x ∈ O, ContDiffAt ℝ ∞ v (toC x))
    (hreg : ∀ x ∈ O, ‖wirtingerBar v (toC x)‖ < ‖wirtinger v (toC x)‖)
    (hG : ContDiffOn ℝ ∞ G U') (hFU : MapsTo (fun y => ofC (v (toC y))) O U')
    (hGU : MapsTo G U' O) (hGF : LeftInvOn G (fun y => ofC (v (toC y))) O)
    (hFG : LeftInvOn (fun y => ofC (v (toC y))) G U') (hU : ContinuousOn U O)
    (hmem : ∀ x ∈ O, ((v (toC x)).re, U x) ∈ W)
    (hgs : ∀ K ⊆ O, IsCompact K → MemLp gs p (volume.restrict K))
    (hgt : ∀ K ⊆ O, IsCompact K → MemLp gt p (volume.restrict K))
    (hws : HasWeakPartial O (1, 0) U gs) (hwt : HasWeakPartial O (0, 1) U gt)
    (heq : ∀ᵐ x ∂volume.restrict O, gs x +
      deformedLead (A ((v (toC x)).re, U x)) (pulledStructure v (toC x)) (gt x) = 0) :
    ContDiffOn ℝ ∞ U O ∧ ∀ x ∈ O, ∀ w : ℂ,
      fderiv ℝ U x (ofC (pulledStructure v (toC x) w)) =
        A ((v (toC x)).re, U x) (fderiv ℝ U x (ofC w)) := by
  set F : ℝ × ℝ → ℝ × ℝ := fun y => ofC (v (toC y))
  have hd : ∀ x ∈ O, DifferentiableAt ℝ v (toC x) := fun x hx =>
    (hv x hx).differentiableAt (by simp)
  have hF : ContDiffOn ℝ ∞ F O := fun x hx =>
    (((ofC : ℂ ≃L[ℝ] (ℝ × ℝ)) : ℂ →L[ℝ] ℝ × ℝ).contDiff.contDiffAt.comp x ((hv x hx).comp x
      ((toC : (ℝ × ℝ) ≃L[ℝ] ℂ) : ℝ × ℝ →L[ℝ] ℂ).contDiff.contDiffAt)).contDiffWithinAt
  have hpos : ∀ x ∈ O, 0 < (fderiv ℝ F x).det := fun x hx => det_fderiv_pos (hd x hx) (hreg x hx)
  have hinv : ∀ y ∈ U', ∀ e, fderiv ℝ v (toC (G y)) (toC (fderiv ℝ G y e)) = toC e :=
    fun y hy e => by
      have h := congrArg (toC : (ℝ × ℝ) ≃L[ℝ] ℂ) (fderiv_comp_inverse hO hU' hF hG hGU hFG hy e)
      rwa [fderiv_toC (hd _ (hGU hy)), ContinuousLinearEquiv.symm_apply_apply] at h
  have hre : ∀ y ∈ U', (v (toC (G y))).re = y.1 := fun y hy => congrArg Prod.fst (hFG hy)
  have hchain := hasWeakPartial_comp_diffeo hU' hO hG hF hGU hFU hFG hGF hpos hws hwt
  have hcoef : ∀ e, ContinuousOn (fun y => fderiv ℝ G y e) U' := fun e =>
    (hG.continuousOn_fderiv_of_isOpen hU' (by simp)).clm_apply continuousOn_const
  have hLp : ∀ e, ∀ K ⊆ U', IsCompact K → MemLp
      (fun y => (fderiv ℝ G y e).1 • gs (G y) + (fderiv ℝ G y e).2 • gt (G y)) p
      (volume.restrict K) := by
    intro e K hKU hK
    have key : ∀ {c : ℝ × ℝ → ℝ} {g : ℝ × ℝ → ℂ}, ContinuousOn c U' →
        (∀ L ⊆ O, IsCompact L → MemLp g p (volume.restrict L)) →
        MemLp (fun y => c y • g (G y)) p (volume.restrict K) := fun {c g} hc hg => by
      have hgG := memLp_comp_diffeo hU' hO hG hF hGU hFG hg hKU hK
      obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hc.mono hKU)
      refine MemLp.of_le_mul (c := C) hgG
        (((hc.mono hKU).aestronglyMeasurable hK.measurableSet).smul hgG.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem hK.measurableSet] with y hy
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hC y hy) (norm_nonneg _)
    exact (key (hcoef e).fst hgs).add (key (hcoef e).snd hgt)
  set D : Set ((ℝ × ℝ) × ℂ) := (fun q => (q.1.1, q.2)) ⁻¹' W
  have hm : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × ℂ => (q.1.1, q.2) :=
    (contDiff_fst.comp contDiff_fst).prodMk contDiff_snd
  have hmem' : ∀ y ∈ U', (y.1, U (G y)) ∈ W := fun y hy => hre y hy ▸ hmem _ (hGU hy)
  have h := contDiffOn_of_weak_quasilinear hp hp' hU' (hW.preimage hm.continuous)
    (u := fun y => U (G y))
    (A := fun q => A (q.1.1, q.2)) (B := fun _ => (0 : ℂ))
    (hA.comp hm.contDiffOn fun q hq => hq) contDiffOn_const (fun q hq w => hA2 _ hq w)
    (hU.comp hG.continuousOn hGU) (fun y hy => hmem' y hy) (hLp (1, 0)) (hLp (0, 1))
    (hchain (1, 0)) (hchain (0, 1)) (by
      filter_upwards [ae_comp_diffeo hU' hO hF hGU hFG heq, ae_restrict_mem hU'.measurableSet]
        with y hy hyU
      rw [hre y hyU] at hy
      have hxO := hGU hyU
      set x := G y
      obtain ⟨hS, hq⟩ := pulledStructure_facts (.inl (hreg x hxO))
      set M : ℝ × ℝ →L[ℝ] ℂ := (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (gs x) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (gt x) with hM
      have hlin := (deformed_equation_iff
        (M := M.comp ((ofC : ℂ ≃L[ℝ] (ℝ × ℝ)) : ℂ →L[ℝ] ℝ × ℝ)) (hA2 _ (hmem' y hyU)) hS hq.ne').2
        (by simpa [hM] using hy) (toC (fderiv ℝ G y (1, 0)))
      have hab : pulledStructure v (toC x) (toC (fderiv ℝ G y (1, 0))) =
          toC (fderiv ℝ G y (0, 1)) := injective_fderiv_of_norm_lt (hreg x hxO) (by
        rw [fderiv_pulledStructure (.inl (hreg x hxO)), hinv y hyU, hinv y hyU, toC_one, toC_I,
          mul_one])
      rw [hab] at hlin
      simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
        ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply] at hlin
      have hMa : ∀ a : ℝ × ℝ, M a = a.1 • gs x + a.2 • gt x := fun a => by simp [hM]
      simp only [← hMa]
      rw [hlin, hA2 _ (hmem' y hyU), add_neg_cancel])
  have hev : ∀ x ∈ O, U =ᶠ[𝓝 x] fun y => U (G (F y)) := fun x hx =>
    eventuallyEq_of_mem (hO.mem_nhds hx) fun y hy => by rw [hGF hy]
  refine ⟨(h.1.comp hF hFU).congr fun y hy => by simp only [Function.comp_apply, hGF hy],
    fun x hx w => ?_⟩
  set L := fderiv ℝ (fun y => U (G y)) (F x)
  have hL : ∀ a, fderiv ℝ U x a = L (fderiv ℝ F x a) := fun a => by
    have hd' : HasFDerivAt (fun y => U (G (F y))) _ x :=
      ((h.1.contDiffAt (hU'.mem_nhds (hFU hx))).differentiableAt (by simp)).hasFDerivAt.comp x
        ((hF.contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
    rw [(hev x hx).fderiv_eq, hd'.fderiv]
    rfl
  have heqn := h.2 (F x) (hFU hx)
  rw [← hre (F x) (hFU hx), hGF hx] at heqn
  have hI := (deformed_equation_iff (S := Complex.I • ContinuousLinearMap.id ℝ ℂ)
    (M := L.comp ((ofC : ℂ ≃L[ℝ] (ℝ × ℝ)) : ℂ →L[ℝ] ℝ × ℝ)) (hA2 _ (hmem x hx))
    (fun u => by simp [← mul_assoc]) (by simp)).2
    (by rw [deformedLead_of_standard _ (by simp)]; simpa using heqn)
    (fderiv ℝ v (toC x) w)
  rw [hL, hL, fderiv_toC (hd x hx), fderiv_toC (hd x hx)]
  simpa only [ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearMap.coe_comp,
    Function.comp_apply, ContinuousLinearEquiv.coe_coe, smul_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul, fderiv_pulledStructure (.inl (hreg x hx))] using hI

/-- **Interior regularity on a deformed source.** -/
theorem contDiffOn_of_deformed_equation (hp : 2 < p) (hp' : p ≠ ⊤) (hW : IsOpen W)
    (hA : ContDiffOn ℝ ∞ A W) (hA2 : ∀ q ∈ W, ∀ w, A q (A q w) = -w) (hO : IsOpen O)
    (hv : ∀ x ∈ O, ContDiffAt ℝ ∞ v (toC x))
    (hreg : ∀ x ∈ O, ‖wirtingerBar v (toC x)‖ < ‖wirtinger v (toC x)‖ ∨
      ∀ᶠ z in 𝓝 (toC x), wirtingerBar v z = 0)
    (hU : ContinuousOn U O) (hmem : ∀ x ∈ O, ((v (toC x)).re, U x) ∈ W)
    (hgs : ∀ K ⊆ O, IsCompact K → MemLp gs p (volume.restrict K))
    (hgt : ∀ K ⊆ O, IsCompact K → MemLp gt p (volume.restrict K))
    (hws : HasWeakPartial O (1, 0) U gs) (hwt : HasWeakPartial O (0, 1) U gt)
    (heq : ∀ᵐ x ∂volume.restrict O, gs x +
      deformedLead (A ((v (toC x)).re, U x)) (pulledStructure v (toC x)) (gt x) = 0) :
    ContDiffOn ℝ ∞ U O ∧ ∀ x ∈ O, ∀ w : ℂ,
      fderiv ℝ U x (Complex.equivRealProdCLM (pulledStructure v (toC x) w)) =
        A ((v (toC x)).re, U x) (fderiv ℝ U x (Complex.equivRealProdCLM w)) := by
  have hloc : ∀ x ∈ O, ∃ N ∈ 𝓝 x, ContDiffOn ℝ ∞ U N ∧ ∀ y ∈ N, ∀ w : ℂ,
      fderiv ℝ U y (ofC (pulledStructure v (toC y) w)) =
        A ((v (toC y)).re, U y) (fderiv ℝ U y (ofC w)) := by
    intro x hx
    rcases hreg x hx with h | h
    · set F : ℝ × ℝ → ℝ × ℝ := fun y => ofC (v (toC y))
      have hFx : ContDiffAt ℝ ∞ F x :=
        ((ofC : ℂ ≃L[ℝ] (ℝ × ℝ)) : ℂ →L[ℝ] ℝ × ℝ).contDiff.contDiffAt.comp x ((hv x hx).comp x
          ((toC : (ℝ × ℝ) ≃L[ℝ] ℂ) : ℝ × ℝ →L[ℝ] ℂ).contDiff.contDiffAt)
      have hdet := det_fderiv_pos ((hv x hx).differentiableAt (by simp)) h
      obtain ⟨f', hf'⟩ : ∃ e : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ, (e : ℝ × ℝ →L[ℝ] ℝ × ℝ) = fderiv ℝ F x :=
        ⟨(fderiv ℝ F x).toContinuousLinearEquivOfDetNeZero hdet.ne', by simp⟩
      have hfd : HasFDerivAt F (f' : ℝ × ℝ →L[ℝ] ℝ × ℝ) x :=
        hf' ▸ (hFx.differentiableAt (by simp)).hasFDerivAt
      set H := hFx.toOpenPartialHomeomorph F hfd (by simp)
      have hxH : x ∈ H.source := hFx.mem_toOpenPartialHomeomorph_source hfd (by simp)
      have hball : ∀ᶠ y in 𝓝 x, y ∈ O ∧ y ∈ H.source ∧
          ‖wirtingerBar v (toC y)‖ < ‖wirtinger v (toC y)‖ := by
        refine (hO.eventually_mem hx).and ((H.open_source.eventually_mem hxH).and ?_)
        have hc : ∀ z, ContDiffAt ℝ ∞ v z → ContinuousAt (fun z => ‖wirtinger v z‖ -
            ‖wirtingerBar v z‖) z := fun z hz => by
          have hf : ∀ u : ℂ, ContinuousAt (fun z => fderiv ℝ v z u) z := fun u =>
            (hz.continuousAt_fderiv (by simp)).clm_apply continuousAt_const
          exact (((hf 1).sub (continuousAt_const.mul (hf _))).div_const 2).norm.sub
            (((hf 1).add (continuousAt_const.mul (hf _))).div_const 2).norm
        exact (((hc _ (hv x hx)).comp (toC).continuous.continuousAt).eventually
          (Ioi_mem_nhds (sub_pos.2 h))).mono fun y hy => sub_pos.1 hy
      obtain ⟨V, hVsub, hV, hxV⟩ := _root_.eventually_nhds_iff.1 hball
      have hVO : V ⊆ O := fun y hy => (hVsub y hy).1
      have hVH : V ⊆ H.source := fun y hy => (hVsub y hy).2.1
      have hHF : ∀ y, H y = F y := fun y => rfl
      have hU' : IsOpen (F '' V) := by
        have := H.isOpen_image_of_subset_source hV hVH
        exact this
      have hGF : LeftInvOn H.symm F V := fun y hy => H.left_inv (hVH hy)
      have hFd : ∀ y ∈ V, ContDiffAt ℝ ∞ F y := fun y hy =>
        ((ofC : ℂ ≃L[ℝ] (ℝ × ℝ)) : ℂ →L[ℝ] ℝ × ℝ).contDiff.contDiffAt.comp y
          ((hv y (hVO hy)).comp y
            ((toC : (ℝ × ℝ) ≃L[ℝ] ℂ) : ℝ × ℝ →L[ℝ] ℂ).contDiff.contDiffAt)
      have hG : ContDiffOn ℝ ∞ H.symm (F '' V) := by
        rintro _ ⟨y, hy, rfl⟩
        have hy' := det_fderiv_pos ((hv y (hVO hy)).differentiableAt (by simp)) (hVsub y hy).2.2
        refine (H.contDiffAt_symm (H.map_source (hVH hy))
          (f₀' := (fderiv ℝ F y).toContinuousLinearEquivOfDetNeZero hy'.ne') ?_ ?_).contDiffWithinAt
        · rw [H.left_inv (hVH hy)]
          show HasFDerivAt F _ y
          simpa using ((hFd y hy).differentiableAt (by simp)).hasFDerivAt
        · rw [H.left_inv (hVH hy)]
          exact hFd y hy
      have hres := regularity_regular (v := v) hp hp' hW hA hA2 hV hU'
        (fun y hy => hv y (hVO hy)) (fun y hy => (hVsub y hy).2.2) hG (mapsTo_image F V)
        (by rintro _ ⟨y, hy, rfl⟩; rwa [hGF hy]) hGF
        (by rintro _ ⟨y, hy, rfl⟩; exact congrArg F (hGF hy)) (hU.mono hVO)
        (fun y hy => hmem y (hVO hy)) (fun K hK => hgs K (hK.trans hVO))
        (fun K hK => hgt K (hK.trans hVO)) (hws.mono hVO) (hwt.mono hVO)
        (ae_restrict_of_ae_restrict_of_subset hVO heq)
      exact ⟨V, hV.mem_nhds hxV, hres⟩
    · obtain ⟨V, hVsub, hV, hxV⟩ := _root_.eventually_nhds_iff.1
        ((hO.eventually_mem hx).and ((toC).continuous.continuousAt.eventually h))
      have hVO : V ⊆ O := fun y hy => (hVsub y hy).1
      exact ⟨V, hV.mem_nhds hxV, regularity_holomorphic hp hp' hW hA hA2 hV
        (fun y hy => hv y (hVO hy)) (hU.mono hVO)
        (fun y hy => hmem y (hVO hy)) (fun K hK => hgs K (hK.trans hVO))
        (fun K hK => hgt K (hK.trans hVO)) (hws.mono hVO) (hwt.mono hVO)
        (fun y hy => (hVsub y hy).2) (ae_restrict_of_ae_restrict_of_subset hVO heq)⟩
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨N, hN, hs, _⟩ := hloc x hx
    exact (hs.contDiffAt hN).contDiffWithinAt
  · obtain ⟨N, hN, _, he⟩ := hloc x hx
    exact he x (mem_of_mem_nhds hN)

end BorderedFloer.Strips
