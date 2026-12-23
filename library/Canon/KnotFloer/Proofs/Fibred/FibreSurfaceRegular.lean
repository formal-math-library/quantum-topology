/-
A period of the product of a sheet, smoothed, makes the sheet a page.
-/
import Canon.KnotFloer.Proofs.Fibred.FibreSurfacePeriod
import Canon.Lemmas.FloerApplications.KnotFibred.CircleMap
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.IsotopicRegular

/-!
# The sheet as a page

A period sweeps the complement of the sheet once.  Compared with the turning of the sheet over a
short arc it is a homeomorphism of open sets of the sphere that is regular near both ends and in
the shell; smoothed in between, its height is a regular map of the knot complement to the circle
that is the meridian angle near the knot.  So the sheet has a page function.

## Main results

* `FarFloer.FibredDetection.exists_vector_of_curve`
* `FarFloer.FibredDetection.IsSheetTurning.exists_isPageFunction_of_period`
-/

open scoped Manifold ContDiff ComplexConjugate Topology Real
open Set Metric Filter Function TopologicalSpace

noncomputable section

namespace FarFloer.FibredDetection

/-- A map to the plane of modulus one at `x` that turns at a speed `k ≠ 0` along a curve through
`x` has a vector at `x` along which its angle moves. -/
theorem exists_vector_of_curve {P : Canon.SphereThree → ℂ} {x : Canon.SphereThree}
    (hP : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) P x) {c : ℝ → Canon.SphereThree}
    (hc : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) c 0) (hc0 : c 0 = x) {k : ℝ} (hk : k ≠ 0)
    (hP1 : ‖P x‖ = 1)
    (hturn : ∀ᶠ s in 𝓝 (0 : ℝ), P (c s) = Complex.exp ((k * s : ℝ) * Complex.I) * P x) :
    ∃ v : TangentSpace (𝓡 3) x, (conj (P x) * mvfderiv (𝓡 3) P x v).im ≠ 0 := by
  subst hc0
  refine ⟨mfderiv 𝓘(ℝ, ℝ) (𝓡 3) c 0 (1 : ℝ), ?_⟩
  have h := hP.hasMFDerivAt.comp (0 : ℝ) hc.hasMFDerivAt
  rw [hasMFDerivAt_iff_hasFDerivAt] at h
  have h' : HasFDerivAt (fun s => P (c s)) ((mvfderiv (𝓡 3) P (c 0)).comp
      (show ℝ →L[ℝ] TangentSpace (𝓡 3) (c 0) from mfderiv 𝓘(ℝ, ℝ) (𝓡 3) c 0)) 0 := h
  have hd : HasDerivAt (fun s => P (c s))
      (mvfderiv (𝓡 3) P (c 0) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) c 0 (1 : ℝ))) 0 := h'.hasDerivAt
  have hd' : HasDerivAt (fun s : ℝ => Complex.exp ((k * s : ℝ) * Complex.I) * P (c 0))
      ((k : ℂ) * Complex.I * P (c 0)) 0 := by
    refine (((((hasDerivAt_id (0 : ℝ)).const_mul k).ofReal_comp).mul_const
      Complex.I).cexp.mul_const _).congr_deriv ?_
    simp
  rw [hd.unique (hd'.congr_of_eventuallyEq hturn),
    show conj (P (c 0)) * ((k : ℂ) * Complex.I * P (c 0)) =
      (k : ℂ) * Complex.I * (conj (P (c 0)) * P (c 0)) by ring, Complex.conj_mul', hP1]
  simpa using hk

/-- A homeomorphism of open sets of the sphere that, with its inverse, is given by smooth formulas
on open sets is regular there. -/
theorem mem_regularSet_of_formula {C O : Opens Canon.SphereThree} (f : C ≃ₜ O)
    {U V : Set Canon.SphereThree} (hU : IsOpen U) (hV : IsOpen V)
    {F G : Canon.SphereThree → Canon.SphereThree} (hF : ContMDiffOn (𝓡 3) (𝓡 3) ∞ F U)
    (hG : ContMDiffOn (𝓡 3) (𝓡 3) ∞ G V)
    (hfU : ∀ x : C, (x : Canon.SphereThree) ∈ U →
      (f x : Canon.SphereThree) = F x ∧ (f x : Canon.SphereThree) ∈ V)
    (hfV : ∀ z : O, (z : Canon.SphereThree) ∈ V → (f.symm z : Canon.SphereThree) = G z)
    (x : C) (hx : (x : Canon.SphereThree) ∈ U) : x ∈ Canon.Smoothing.regularSet f := by
  let Φ : PartialDiffeomorph (𝓡 3) (𝓡 3) Canon.SphereThree Canon.SphereThree ∞ :=
    { toFun := F
      invFun := G
      source := (C : Set Canon.SphereThree) ∩ U
      target := (O : Set Canon.SphereThree) ∩ (V ∩ G ⁻¹' U)
      map_source' := fun y hy => by
        obtain ⟨h1, h2⟩ := hfU ⟨y, hy.1⟩ hy.2
        rw [← h1]
        refine ⟨(f ⟨y, hy.1⟩).2, h2, ?_⟩
        show G _ ∈ U
        rw [← hfV _ h2, f.symm_apply_apply]
        exact hy.2
      map_target' := fun z hz => ⟨by
        rw [← hfV ⟨z, hz.1⟩ hz.2.1]
        exact (f.symm ⟨z, hz.1⟩).2, hz.2.2⟩
      left_inv' := fun y hy => by
        obtain ⟨h1, h2⟩ := hfU ⟨y, hy.1⟩ hy.2
        rw [← h1, ← hfV _ h2, f.symm_apply_apply]
      right_inv' := fun z hz => by
        have h1 := hfV ⟨z, hz.1⟩ hz.2.1
        have h2 := (hfU (f.symm ⟨z, hz.1⟩) (h1 ▸ hz.2.2)).1
        rw [f.apply_symm_apply, h1] at h2
        exact h2.symm
      open_source := C.2.inter hU
      open_target := O.2.inter (hG.continuousOn.isOpen_inter_preimage hV hU)
      contMDiffOn_toFun := hF.mono inter_subset_right
      contMDiffOn_invFun := hG.mono fun z hz => hz.2.1 }
  have hd : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ F (x : Canon.SphereThree) :=
    ⟨Φ, ⟨x.2, hx⟩, fun y _ => rfl⟩
  refine (O.isLocalDiffeomorph_val (f x)).of_comp f.continuous.continuousAt
    (((C.isLocalDiffeomorph_val x).comp (K := 𝓡 3) (P := Canon.SphereThree) hd
      ).congr_of_eventuallyEq ?_)
  filter_upwards [(hU.preimage continuous_subtype_val).mem_nhds hx] with y hy
  exact (hfU y hy).1

namespace IsSheetTurning

variable {K : _root_.Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {σ : Circle × ℂ → Canon.SphereThree} {φ : Canon.SphereThree → ℂ}
  {Θ : ℝ → Canon.SphereThree → Canon.SphereThree} {ε : ℝ}

/-- **A period makes the sheet a page.**  The sheet outside a tube of the knot together with the
rays of one direction inside it has a page function if it has a period with smooth first return. -/
theorem exists_isPageFunction_of_period (h : IsSheetTurning σ φ Θ ε)
    (hcore : range (fun z : Circle => σ (z, 0)) = K.carrier) {δ : ℝ} (hδ : 0 < δ)
    (hδ2 : δ < 1 / 4) (hδε : 2 * π * δ ≤ ε)
    (Γ : C(↥{x | x ∉ σ '' (univ ×ˢ ball (0 : ℂ) (3 / 4)) ∧ φ x = 1} × unitInterval,
      Canon.SphereThree)) (p q : Canon.SphereThree → Canon.SphereThree)
    (hlow : ∀ y (t : unitInterval), (t : ℝ) ≤ δ → Γ (y, t) = Θ (2 * π * t) y)
    (hhigh : ∀ y (t : unitInterval), 1 - δ ≤ (t : ℝ) →
      Γ (y, t) = Θ (2 * π * ((t : ℝ) - 1)) (Γ (y, 1)))
    (hshell : ∀ (y : ↥{x | x ∉ σ '' (univ ×ˢ ball (0 : ℂ) (3 / 4)) ∧ φ x = 1})
      (t : unitInterval), (y : Canon.SphereThree) ∈ σ '' (univ ×ˢ closedBall (0 : ℂ) (15 / 16)) →
        Γ (y, t) = Θ (2 * π * t) y)
    (hbij : BijOn Γ {r | (r.1 : Canon.SphereThree) ∉ σ '' (univ ×ˢ closedBall (0 : ℂ) (3 / 4)) ∧
        0 < (r.2 : ℝ) ∧ (r.2 : ℝ) < 1}
      {x | x ∉ σ '' (univ ×ˢ closedBall (0 : ℂ) (3 / 4)) ∧ φ x ≠ 1})
    (hpre : ∀ r, Γ r ∈ {x | x ∉ σ '' (univ ×ˢ closedBall (0 : ℂ) (3 / 4)) ∧ φ x ≠ 1} →
      (r.1 : Canon.SphereThree) ∉ σ '' (univ ×ˢ closedBall (0 : ℂ) (3 / 4)) ∧
        0 < (r.2 : ℝ) ∧ (r.2 : ℝ) < 1)
    (hp : ContMDiffOn (𝓡 3) (𝓡 3) ∞ p {x | x ∉ σ '' (univ ×ˢ closedBall (0 : ℂ) (3 / 4)) ∧
      0 < (φ x).re ∧ |(φ x).im| < Real.sin ε})
    (hq : ContMDiffOn (𝓡 3) (𝓡 3) ∞ q {x | x ∉ σ '' (univ ×ˢ closedBall (0 : ℂ) (3 / 4)) ∧
      0 < (φ x).re ∧ |(φ x).im| < Real.sin ε})
    (hpq : ∀ (y : ↥{x | x ∉ σ '' (univ ×ˢ ball (0 : ℂ) (3 / 4)) ∧ φ x = 1}) (θ : ℝ),
      (y : Canon.SphereThree) ∉ σ '' (univ ×ˢ closedBall (0 : ℂ) (3 / 4)) → |θ| < ε →
      p (Θ θ y) = Γ (y, 1) ∧ (∀ y', Γ (y', 1) = y → q (Θ θ y) = y') ∧ ∃ y', Γ (y', 1) = y) :
    ∃ G, IsPageFunction K
      (σ '' (univ ×ˢ {w : ℂ | w.im = 0 ∧ 0 ≤ w.re ∧ ‖w‖ < 29 / 32}) ∪
        {x | x ∉ σ '' (univ ×ˢ ball (0 : ℂ) (29 / 32)) ∧ φ x = 1}) G := by
  classical
  have hπ := Real.pi_pos
  have hπ3 := Real.pi_gt_three
  have hε := h.pos
  have hε1 := h.lt_one
  have hσi : ∀ z w (S : Set ℂ), σ (z, w) ∈ σ '' (univ ×ˢ S) ↔ w ∈ S := fun z w S => by
    rw [h.isOpenEmbedding.injective.mem_set_image]
    simp
  have hclosed : ∀ r, IsClosed (σ '' (univ ×ˢ closedBall (0 : ℂ) r)) := fun r =>
    ((isCompact_univ.prod (isCompact_closedBall _ _)).image h.isOpenEmbedding.continuous).isClosed
  have hopen : ∀ r, IsOpen (σ '' (univ ×ˢ ball (0 : ℂ) r)) := fun r =>
    h.isOpenEmbedding.isOpenMap _ (isOpen_univ.prod isOpen_ball)
  have hb34 : ∀ {x}, x ∉ σ '' (univ ×ˢ closedBall (0 : ℂ) (3 / 4)) →
      x ∉ σ '' (univ ×ˢ ball (0 : ℂ) (3 / 4)) :=
    fun hx h' => hx (image_mono (prod_mono subset_rfl ball_subset_closedBall) h')
  have hcl34 : ∀ {x}, x ∉ σ '' (univ ×ˢ ball (0 : ℂ) (29 / 32)) →
      x ∉ σ '' (univ ×ˢ closedBall (0 : ℂ) (3 / 4)) := fun hx h' =>
    hx (image_mono (prod_mono subset_rfl (closedBall_subset_ball (by norm_num))) h')
  have hnorm : ∀ {x}, x ∉ σ '' (univ ×ˢ closedBall (0 : ℂ) (3 / 4)) → ‖φ x‖ = 1 := fun hx =>
    h.norm_eq_one _ fun h' =>
      hx (image_mono (prod_mono subset_rfl (closedBall_subset_closedBall (by norm_num))) h')
  -- the two open sets and their heights
  let C : Opens Canon.SphereThree :=
    ⟨{x | x ∉ σ '' (univ ×ˢ closedBall (0 : ℂ) (3 / 4)) ∧ φ x ≠ 1},
      (hclosed _).isOpen_compl.inter (isOpen_ne.preimage h.contMDiff_map.continuous)⟩
  let O : Opens Canon.SphereThree :=
    ⟨{x | x ∉ σ '' (univ ×ˢ closedBall (0 : ℂ) (3 / 4)) ∧ 0 < (φ x).re ∧
      |(φ x).im| < Real.sin ε}, h.isOpen_swept⟩
  let tC : Canon.SphereThree → ℝ := fun x => (-φ x).arg / (2 * π) + 1 / 2
  let tO : Canon.SphereThree → ℝ := fun z => (Real.arcsin (φ z).im / ε + 1) / 2
  have hslit : ∀ {x}, x ∈ C → -φ x ∈ Complex.slitPlane := fun {x} hx => by
    rw [Complex.mem_slitPlane_iff]
    by_contra! h'
    obtain ⟨h1, h2⟩ := h'
    have h3 := hnorm hx.1
    simp only [Complex.neg_re, Complex.neg_im, neg_eq_zero] at h1 h2
    refine hx.2 (Complex.ext ?_ (by simpa using h2))
    rw [Complex.norm_def, Complex.normSq_apply, h2, mul_zero, add_zero,
      Real.sqrt_mul_self (by linarith)] at h3
    simpa using h3
  have htC : ∀ {x}, x ∈ C → φ x = Complex.exp ((2 * π * tC x : ℝ) * Complex.I) ∧
      0 < tC x ∧ tC x < 1 := fun {x} hx => by
    have h1 := Complex.norm_mul_exp_arg_mul_I (-φ x)
    rw [norm_neg, hnorm hx.1, Complex.ofReal_one, one_mul] at h1
    have hle := Complex.arg_le_pi (-φ x)
    have hlt := Complex.neg_pi_lt_arg (-φ x)
    have hne : (-φ x).arg ≠ π := Complex.slitPlane_arg_ne_pi (hslit hx)
    have htw : 2 * π * tC x = (-φ x).arg + π := by
      simp only [tC]
      field_simp
    refine ⟨?_, ?_, ?_⟩
    · rw [htw, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I, h1]
      ring
    · nlinarith
    · nlinarith [lt_of_le_of_ne hle hne]
  have htC_eq : ∀ {x}, x ∈ C → ∀ {t : ℝ}, 0 < t → t < 1 →
      φ x = Complex.exp ((2 * π * t : ℝ) * Complex.I) → tC x = t := fun {x} hx {t} h0 h1 ht => by
    obtain ⟨a1, a2, a3⟩ := htC hx
    exact eq_of_exp_two_pi_eq (Circle.ext (by rw [Circle.coe_exp, Circle.coe_exp, ← a1, ← ht]))
      (by rw [abs_lt]; constructor <;> linarith)
  have htCs : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ tC C := fun x hx => by
    have hn : (-φ x) ≠ 0 := by
      rw [neg_ne_zero]
      intro h0
      simpa [h0] using hnorm hx.1
    have ha : ContDiffAt ℝ ∞ (fun w : ℂ => (-w).arg / (2 * π) + 1 / 2) (φ x) := by
      have hl : ContDiffAt ℝ ∞ (fun w : ℂ => (Complex.log w).im) (-φ x) :=
        Complex.imCLM.contDiff.contDiffAt.comp (-φ x)
          ((Complex.contDiffAt_log (hslit hx)).restrict_scalars ℝ)
      have hl' : ContDiffAt ℝ ∞ Complex.arg (-φ x) :=
        hl.congr_of_eventuallyEq (Eventually.of_forall fun w => (Complex.log_im w).symm)
      exact ((hl'.comp (φ x) contDiff_neg.contDiffAt).div_const _).add contDiffAt_const
    exact (ha.contMDiffAt.comp x (h.contMDiff_map x)).contMDiffWithinAt
  have harcs : ∀ {z}, z ∈ O →
      ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun y => Real.arcsin (φ y).im) z := fun {z} hz => by
    have ha : ContDiffAt ℝ ∞ Real.arcsin (φ z).im := Real.contDiffAt_arcsin
      (ne_of_gt (by linarith [(abs_lt.1 hz.2.2).1, Real.sin_le_one ε]))
      (ne_of_lt (by linarith [(abs_lt.1 hz.2.2).2, Real.sin_le_one ε]))
    have hi : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun y => (φ y).im) z :=
      (Complex.imCLM.contDiff.contMDiff.comp h.contMDiff_map) z
    exact ContMDiffAt.comp (g := Real.arcsin) z ha.contMDiffAt hi
  have htOs : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ tO O := fun z hz =>
    (((((contDiff_id (𝕜 := ℝ) (E := ℝ)).div_const ε).add contDiff_const).div_const 2
      ).contMDiff.contMDiffAt.comp z (harcs hz)).contMDiffWithinAt
  -- the period and the turning
  let P := ↥{x | x ∉ σ '' (univ ×ˢ ball (0 : ℂ) (3 / 4)) ∧ φ x = 1}
  have : CompactSpace P := isCompact_iff_compactSpace.1
    ((hopen _).isClosed_compl.inter
      (isClosed_singleton.preimage h.contMDiff_map.continuous)).isCompact
  let D := ↥(Γ ⁻¹' (C : Set Canon.SphereThree))
  let Γr : D → C := fun r => ⟨Γ r, r.2⟩
  have hΓr : IsHomeomorph Γr := isHomeomorph_iff_continuous_isClosedMap_bijective.2
    ⟨(Γ.continuous.comp continuous_subtype_val).subtype_mk _,
      Γ.continuous.isClosedMap.restrictPreimage (C : Set Canon.SphereThree),
      fun r r' hr => Subtype.ext (hbij.injOn (hpre _ r.2) (hpre _ r'.2) (congrArg Subtype.val hr)),
      fun x => by
        obtain ⟨r, hr, hrx⟩ := hbij.surjOn x.2
        exact ⟨⟨r, show Γ r ∈ _ from hrx ▸ x.2⟩, Subtype.ext hrx⟩⟩
  let sc : ℝ → ℝ := fun t => ε * (2 * t - 1)
  have hsc : ∀ r : D, |sc (r.1.2 : ℝ)| < ε := fun r => by
    obtain ⟨-, h0, h1⟩ := hpre _ r.2
    rw [abs_lt]
    constructor <;> simp only [sc] <;> nlinarith
  have hΨmem : ∀ r : D, Θ (sc r.1.2) (r.1.1 : Canon.SphereThree) ∈ O ∧
      Real.arcsin (φ (Θ (sc r.1.2) (r.1.1 : Canon.SphereThree))).im = sc r.1.2 := fun r => by
    obtain ⟨a1, a2, a3⟩ := h.arcsin_im_map_flow r.1.1.2.1 r.1.1.2.2 (hsc r)
    exact ⟨⟨fun h' => (hpre _ r.2).1 ((h.flow_mem_closedBall_iff (by norm_num) _ _).1 h'), a1, a2⟩,
      a3⟩
  have hdom : ∀ z : O, Θ (-Real.arcsin (φ z).im) z ∈
      {x | x ∉ σ '' (univ ×ˢ ball (0 : ℂ) (3 / 4)) ∧ φ x = 1} ∧ 0 < tO z ∧ tO z < 1 := fun z => by
    obtain ⟨a1, a2, a3, -⟩ := h.map_flow_neg_arcsin z.2.1 z.2.2.1 z.2.2.2
    obtain ⟨l, r⟩ := abs_lt.1 a1
    have hl : -1 < Real.arcsin (φ z).im / ε := by rw [lt_div_iff₀ hε]; linarith
    have hr : Real.arcsin (φ z).im / ε < 1 := by rw [div_lt_one hε]; exact r
    exact ⟨⟨hb34 a2, a3⟩, by simp only [tO]; linarith, by simp only [tO]; linarith⟩
  let ι : O → D := fun z => ⟨(⟨_, (hdom z).1⟩, ⟨tO z, (hdom z).2.1.le, (hdom z).2.2.le⟩),
    hbij.mapsTo ⟨fun h' => z.2.1 ((h.flow_mem_closedBall_iff (by norm_num) _ _).1 h'),
      (hdom z).2⟩⟩
  have hiota : Continuous ι := by
    have harc : Continuous fun z : O => Real.arcsin (φ z).im :=
      Real.continuous_arcsin.comp (Complex.continuous_im.comp
        (h.contMDiff_map.continuous.comp continuous_subtype_val))
    exact (((h.continuous_flow.comp (harc.neg.prodMk continuous_subtype_val)).subtype_mk
      _).prodMk ((((harc.div_const ε).add continuous_const).div_const 2).subtype_mk _)).subtype_mk _
  let Ψ : D ≃ₜ O :=
    { toFun := fun r => ⟨Θ (sc r.1.2) (r.1.1 : Canon.SphereThree), (hΨmem r).1⟩
      invFun := ι
      left_inv := fun r => Subtype.ext (Prod.ext (Subtype.ext (by
        show Θ (-Real.arcsin _) (Θ _ _) = _
        rw [(hΨmem r).2, h.flow_neg_apply])) (Subtype.ext (by
        show (Real.arcsin _ / ε + 1) / 2 = _
        rw [(hΨmem r).2]
        simp only [sc]
        field_simp
        ring)))
      right_inv := fun z => Subtype.ext (by
        show Θ (sc (tO z)) (Θ (-Real.arcsin (φ z).im) z) = z
        rw [← h.flow_add, show sc (tO z) + -Real.arcsin (φ z).im = 0 by
          simp only [sc, tO]; field_simp; ring, h.flow_zero])
      continuous_toFun := (h.continuous_flow.comp (((continuous_const.mul
        ((continuous_const.mul (continuous_subtype_val.comp (continuous_snd.comp
          continuous_subtype_val))).sub continuous_const))).prodMk (continuous_subtype_val.comp
            (continuous_fst.comp continuous_subtype_val)))).subtype_mk _
      continuous_invFun := hiota }
  let f : C ≃ₜ O := hΓr.homeomorph.symm.trans Ψ
  have hfΓ : ∀ r : D, f (Γr r) = Ψ r := fun r => congrArg Ψ (hΓr.homeomorph.symm_apply_apply r)
  have hfsymm : ∀ z : O, (f.symm z : Canon.SphereThree) = Γ (ι z).1 := fun z => rfl
  have htOΨ : ∀ r : D, tO (Ψ r) = r.1.2 := fun r => by
    show (Real.arcsin (φ (Θ (sc r.1.2) (r.1.1 : Canon.SphereThree))).im / ε + 1) / 2 = _
    rw [(hΨmem r).2]
    simp only [sc]
    field_simp
    ring
  -- the parameters of a point near an end or in the shell
  have hparam : ∀ x : C,
      tC x < δ ∨ (x : Canon.SphereThree) ∈ σ '' (univ ×ˢ ball (0 : ℂ) (15 / 16)) →
      ∃ r : D, Γr r = x ∧ (r.1.2 : ℝ) = tC x ∧
        (r.1.1 : Canon.SphereThree) = Θ (-(2 * π * tC x)) x := by
    intro x hx
    obtain ⟨a1, a2, a3⟩ := htC x.2
    have hy : Θ (-(2 * π * tC x)) x ∈ {x | x ∉ σ '' (univ ×ˢ ball (0 : ℂ) (3 / 4)) ∧ φ x = 1} := by
      refine ⟨fun h' => hb34 x.2.1 ((h.flow_mem_ball_iff (by norm_num) _ _).1 h'), ?_⟩
      rcases hx with hx | hx
      · have hab : |2 * π * tC x| ≤ ε := by
          rw [abs_of_pos (mul_pos (by positivity) a2)]
          exact (mul_le_mul_of_nonneg_left hx.le (by positivity)).trans hδε
        rw [h.map_flow (hb34 x.2.1) a1 hab (by rwa [abs_neg]), neg_add_cancel]
        simp
      · rw [h.map_flow_shell (hb34 x.2.1) (image_mono (prod_mono subset_rfl
          (ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num)))) hx), a1,
          ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, neg_add_cancel]
        simp
    have hΓ : Γ (⟨_, hy⟩, ⟨tC x, a2.le, a3.le⟩) = x := by
      rcases hx with hx | hx
      · rw [hlow ⟨_, hy⟩ ⟨tC x, a2.le, a3.le⟩ hx.le]
        exact h.flow_apply_neg _ _
      · rw [hshell ⟨_, hy⟩ ⟨tC x, a2.le, a3.le⟩ ((h.flow_mem_closedBall_iff (by norm_num) _ _).2
          (image_mono (prod_mono subset_rfl ball_subset_closedBall) hx))]
        exact h.flow_apply_neg _ _
    exact ⟨⟨(⟨_, hy⟩, ⟨tC x, a2.le, a3.le⟩), show Γ _ ∈ _ from hΓ ▸ x.2⟩, Subtype.ext hΓ, rfl, rfl⟩
  have hparamTop : ∀ x : C, 1 - δ < tC x →
      ∃ r : D, Γr r = x ∧ (r.1.2 : ℝ) = tC x ∧ q x = (r.1.1 : Canon.SphereThree) := by
    intro x hx
    obtain ⟨a1, a2, a3⟩ := htC x.2
    have hab : |2 * π * (tC x - 1)| < ε := by
      rw [abs_of_neg (mul_neg_of_pos_of_neg (by positivity) (by linarith))]
      exact lt_of_lt_of_le (by nlinarith) hδε
    have hφ : φ x = Complex.exp ((2 * π * (tC x - 1) : ℝ) * Complex.I) := by
      rw [a1, show 2 * π * tC x = 2 * π * (tC x - 1) + 2 * π by ring]
      push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    have hy : Θ (-(2 * π * (tC x - 1))) x ∈
        {x | x ∉ σ '' (univ ×ˢ ball (0 : ℂ) (3 / 4)) ∧ φ x = 1} :=
      ⟨fun h' => hb34 x.2.1 ((h.flow_mem_ball_iff (by norm_num) _ _).1 h'), by
        rw [h.map_flow (hb34 x.2.1) hφ hab.le (by rw [abs_neg]; exact hab.le), neg_add_cancel]
        simp⟩
    obtain ⟨-, hq', y, hyy⟩ := hpq ⟨_, hy⟩ (2 * π * (tC x - 1))
      (fun h' => x.2.1 ((h.flow_mem_closedBall_iff (by norm_num) _ _).1 h')) hab
    have hΓ : Γ (y, ⟨tC x, a2.le, a3.le⟩) = x := by
      rw [hhigh y ⟨tC x, a2.le, a3.le⟩ hx.le, hyy]
      exact h.flow_apply_neg _ _
    have hqx := hq' y hyy
    rw [h.flow_apply_neg] at hqx
    exact ⟨⟨(y, ⟨tC x, a2.le, a3.le⟩), show Γ _ ∈ _ from hΓ ▸ x.2⟩, Subtype.ext hΓ, rfl, hqx⟩
  -- regular near the ends and in the shell
  have hreg₁ : ∀ x : C,
      tC x < δ ∨ (x : Canon.SphereThree) ∈ σ '' (univ ×ˢ ball (0 : ℂ) (15 / 16)) →
      x ∈ Canon.Smoothing.regularSet f := by
    intro x hx
    refine mem_regularSet_of_formula f
      (U := (C : Set Canon.SphereThree) ∩ (tC ⁻¹' Iio δ ∪ σ '' (univ ×ˢ ball (0 : ℂ) (15 / 16))))
      (V := (O : Set Canon.SphereThree) ∩ (tO ⁻¹' Iio δ ∪ σ '' (univ ×ˢ ball (0 : ℂ) (15 / 16))))
      (F := fun y => Θ (sc (tC y) - 2 * π * tC y) y)
      (G := fun z => Θ (2 * π * tO z - Real.arcsin (φ z).im) z) ?_ ?_ ?_ ?_
      (fun y hy => ?_) (fun z hz => ?_) x ⟨x.2, hx⟩
    · rw [inter_union_distrib_left]
      exact (htCs.continuousOn.isOpen_inter_preimage C.2 isOpen_Iio).union (C.2.inter (hopen _))
    · rw [inter_union_distrib_left]
      exact (htOs.continuousOn.isOpen_inter_preimage O.2 isOpen_Iio).union (O.2.inter (hopen _))
    · refine h.contMDiff_flow.comp_contMDiffOn (ContMDiffOn.prodMk ?_ contMDiffOn_id)
      exact (((contDiff_const.mul ((contDiff_const.mul (contDiff_id (𝕜 := ℝ) (E := ℝ))).sub
        contDiff_const)).sub (contDiff_const.mul contDiff_id)).contMDiff.comp_contMDiffOn
          (htCs.mono inter_subset_left))
    · refine h.contMDiff_flow.comp_contMDiffOn (ContMDiffOn.prodMk ?_ contMDiffOn_id)
      exact ((contDiff_const.mul (contDiff_id (𝕜 := ℝ) (E := ℝ))).contMDiff.comp_contMDiffOn
        (htOs.mono inter_subset_left)).sub fun z hz => (harcs hz.1).contMDiffWithinAt
    · obtain ⟨r, hr, hu, hry⟩ := hparam y hy.2
      have hfy : (f y : Canon.SphereThree) = Θ (sc (tC y) - 2 * π * tC y) y := by
        rw [← hr, hfΓ]
        show Θ (sc r.1.2) (r.1.1 : Canon.SphereThree) = _
        rw [hu, hry, ← h.flow_add, hr, sub_eq_add_neg]
      refine ⟨hfy, (f y).2, ?_⟩
      rcases hy.2 with hlt | hball
      · left
        show tO (f y : Canon.SphereThree) < δ
        rw [← hr, hfΓ, htOΨ, hu]
        exact hlt
      · right
        rw [hfy]
        exact (h.flow_mem_ball_iff (by norm_num) _ _).2 hball
    · rw [hfsymm]
      show Γ (⟨_, (hdom z).1⟩, ⟨tO z, (hdom z).2.1.le, (hdom z).2.2.le⟩) = _
      rcases hz.2 with hlt | hball
      · rw [hlow ⟨_, (hdom z).1⟩ ⟨tO z, (hdom z).2.1.le, (hdom z).2.2.le⟩ (le_of_lt hlt)]
        exact ((h.flow_add _ _ _).symm).trans (by rw [← sub_eq_add_neg])
      · rw [hshell ⟨_, (hdom z).1⟩ ⟨tO z, (hdom z).2.1.le, (hdom z).2.2.le⟩
          ((h.flow_mem_closedBall_iff (by norm_num) _ _).2
            (image_mono (prod_mono subset_rfl ball_subset_closedBall) hball))]
        exact ((h.flow_add _ _ _).symm).trans (by rw [← sub_eq_add_neg])
  have hreg₂ : ∀ x : C, 1 - δ < tC x → x ∈ Canon.Smoothing.regularSet f := by
    intro x hx
    have hsmall : ∀ y ∈ (C : Set Canon.SphereThree) ∩ tC ⁻¹' Ioi (1 - δ),
        y ∈ (O : Set Canon.SphereThree) := fun y hy => by
      obtain ⟨a1, a2, a3⟩ := htC hy.1
      have hy2 : 1 - δ < tC y := hy.2
      have hab : |2 * π * (tC y - 1)| < ε := by
        rw [abs_of_neg (mul_neg_of_pos_of_neg (by positivity) (by linarith))]
        exact lt_of_lt_of_le (by nlinarith) hδε
      obtain ⟨l, u⟩ := abs_lt.1 hab
      refine ⟨hy.1.1, ?_⟩
      rw [a1, show 2 * π * tC y = 2 * π * (tC y - 1) + 2 * π by ring]
      push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one,
        show (2 : ℂ) * π * ((tC y : ℂ) - 1) = ((2 * π * (tC y - 1) : ℝ) : ℂ) by push_cast; rfl,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
      refine ⟨Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩, abs_lt.2 ⟨?_, ?_⟩⟩
      · rw [← Real.sin_neg]
        exact Real.strictMonoOn_sin ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ l
      · exact Real.strictMonoOn_sin ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ u
    refine mem_regularSet_of_formula f (U := (C : Set Canon.SphereThree) ∩ tC ⁻¹' Ioi (1 - δ))
      (V := (O : Set Canon.SphereThree) ∩ tO ⁻¹' Ioi (1 - δ))
      (F := fun y => Θ (sc (tC y)) (q y))
      (G := fun z => Θ (2 * π * (tO z - 1)) (p z)) ?_ ?_ ?_ ?_
      (fun y hy => ?_) (fun z hz => ?_) x ⟨x.2, hx⟩
    · exact htCs.continuousOn.isOpen_inter_preimage C.2 isOpen_Ioi
    · exact htOs.continuousOn.isOpen_inter_preimage O.2 isOpen_Ioi
    · refine h.contMDiff_flow.comp_contMDiffOn (ContMDiffOn.prodMk ?_ (hq.mono hsmall))
      exact (contDiff_const.mul ((contDiff_const.mul (contDiff_id (𝕜 := ℝ) (E := ℝ))).sub
        contDiff_const)).contMDiff.comp_contMDiffOn (htCs.mono inter_subset_left)
    · refine h.contMDiff_flow.comp_contMDiffOn (ContMDiffOn.prodMk ?_ (hp.mono inter_subset_left))
      exact (contDiff_const.mul ((contDiff_id (𝕜 := ℝ) (E := ℝ)).sub
        contDiff_const)).contMDiff.comp_contMDiffOn (htOs.mono inter_subset_left)
    · obtain ⟨r, hr, hu, hq'⟩ := hparamTop y hy.2
      refine ⟨?_, (f y).2, ?_⟩
      · rw [hq', ← hu, ← hr, hfΓ]
        rfl
      · show 1 - δ < tO (f y : Canon.SphereThree)
        rw [← hr, hfΓ, htOΨ, hu]
        exact hy.2
    · rw [hfsymm]
      show Γ (⟨_, (hdom z).1⟩, ⟨tO z, (hdom z).2.1.le, (hdom z).2.2.le⟩) = _
      rw [hhigh ⟨_, (hdom z).1⟩ ⟨tO z, (hdom z).2.1.le, (hdom z).2.2.le⟩ (le_of_lt hz.2)]
      obtain ⟨a1, a2, -, -⟩ := h.map_flow_neg_arcsin z.2.1 z.2.2.1 z.2.2.2
      have hpz := (hpq ⟨_, (hdom z).1⟩ (Real.arcsin (φ z).im) a2 a1).1
      rw [h.flow_apply_neg] at hpz
      show Θ _ _ = Θ _ (p z)
      rw [hpz]
  -- smoothing in between
  let Kc : Set C := (Subtype.val ⁻¹' (σ '' (univ ×ˢ closedBall (0 : ℂ) (29 / 32)))) ∪
    ((fun x : C => tC x) ⁻¹' Iic (δ / 2) ∪ (fun x : C => tC x) ⁻¹' Ici (1 - δ / 2))
  let Cc : Set C := Subtype.val ⁻¹' ((σ '' (univ ×ˢ ball (0 : ℂ) (29 / 32)))ᶜ ∩
    φ ⁻¹' ((fun t : ℝ => Complex.exp ((2 * π * t : ℝ) * Complex.I)) '' Icc (δ / 2) (1 - δ / 2)))
  have htCc : Continuous fun x : C => tC x :=
    continuousOn_iff_continuous_domRestrict.1 htCs.continuousOn
  have hKc : IsClosed Kc := ((hclosed _).preimage continuous_subtype_val).union
    ((isClosed_Iic.preimage htCc).union (isClosed_Ici.preimage htCc))
  have hKreg : Kc ⊆ Canon.Smoothing.regularSet f := by
    rintro x (hx | hx | hx)
    · exact hreg₁ x (.inr (image_mono (prod_mono subset_rfl
        (closedBall_subset_ball (by norm_num))) hx))
    · exact hreg₁ x (.inl (lt_of_le_of_lt hx (by linarith)))
    · exact hreg₂ x (lt_of_lt_of_le (by linarith) hx)
  have hCcK : IsCompact Cc := Topology.IsInducing.subtypeVal.isCompact_preimage'
    (((hopen _).isClosed_compl.inter (((isCompact_Icc.image (by fun_prop)).isClosed).preimage
      h.contMDiff_map.continuous)).isCompact) (by
    rintro x ⟨hx, t, ht, htx⟩
    refine ⟨⟨x, hcl34 hx, fun h1 => ?_⟩, rfl⟩
    have htx' : Complex.exp ((2 * π * t : ℝ) * Complex.I) = 1 := htx.trans h1
    have := eq_of_exp_two_pi_eq (s := t) (t := 0) (Circle.ext (by
      rw [Circle.coe_exp, htx']
      simp))
      (by rw [sub_zero, abs_lt]; constructor <;> linarith [ht.1, ht.2])
    linarith [ht.1])
  obtain ⟨φ', -, ⟨S, -, hSU, hSid⟩, hφ'⟩ := Canon.Smoothing.exists_isIsotopicToIdRel_regular f
    hCcK hKc hKreg isOpen_univ (subset_univ Cc)
  have hfix : ∀ x ∈ Kc, φ' x = x := fun x hx => hSid fun hxS => (hSU hxS).2 hx
  have hall : ∀ x : C, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (φ'.trans f) x := fun x => hφ' (by
    by_cases hball : (x : Canon.SphereThree) ∈ σ '' (univ ×ˢ ball (0 : ℂ) (29 / 32))
    · exact .inr (.inl (image_mono (prod_mono subset_rfl ball_subset_closedBall) hball))
    by_cases hlo : tC x ≤ δ / 2
    · exact .inr (.inr (.inl hlo))
    by_cases hhi : 1 - δ / 2 ≤ tC x
    · exact .inr (.inr (.inr hhi))
    · exact .inl ⟨hball, tC x, ⟨(not_le.1 hlo).le, (not_le.1 hhi).le⟩, (htC x.2).1.symm⟩)
  -- the circle map
  let inv : Canon.SphereThree → Circle × ℂ :=
    have : Nonempty (Circle × ℂ) := ⟨(1, 0)⟩
    Function.invFun σ
  have hinv : ∀ p, inv (σ p) = p := fun p =>
    have : Nonempty (Circle × ℂ) := ⟨(1, 0)⟩
    Function.leftInverse_invFun h.isOpenEmbedding.injective p
  let Pm : Canon.SphereThree → ℂ := fun x =>
    if x ∈ σ '' (univ ×ˢ ball (0 : ℂ) (29 / 32)) then (inv x).2 / (‖(inv x).2‖ : ℂ)
    else if hx : x ∈ C then
      Complex.exp ((2 * π * tO (φ'.trans f ⟨x, hx⟩ : Canon.SphereThree) : ℝ) * Complex.I)
    else 1
  have hPball : ∀ z w, ‖w‖ < 29 / 32 → Pm (σ (z, w)) = w / (‖w‖ : ℂ) := fun z w hw => by
    simp only [Pm, if_pos ((hσi z w _).2 (mem_ball_zero_iff.2 hw)), hinv]
  have hfK : ∀ x : C, x ∈ Kc → tO (f x : Canon.SphereThree) = tC x := fun x hx => by
    rcases hx with hx | hx | hx
    · obtain ⟨r, hr, hu, -⟩ := hparam x (.inr (image_mono (prod_mono subset_rfl
        (closedBall_subset_ball (by norm_num))) hx))
      rw [← hr, hfΓ, htOΨ, hu, hr]
    · obtain ⟨r, hr, hu, -⟩ := hparam x (.inl (lt_of_le_of_lt hx (by linarith)))
      rw [← hr, hfΓ, htOΨ, hu, hr]
    · obtain ⟨r, hr, hu, -⟩ := hparamTop x (lt_of_lt_of_le (by linarith) hx)
      rw [← hr, hfΓ, htOΨ, hu, hr]
  have hPC : ∀ x : C, Pm x =
      Complex.exp ((2 * π * tO (φ'.trans f x : Canon.SphereThree) : ℝ) * Complex.I) := fun x => by
    by_cases hball : (x : Canon.SphereThree) ∈ σ '' (univ ×ˢ ball (0 : ℂ) (29 / 32))
    · have hxK : x ∈ Kc := .inl (image_mono (prod_mono subset_rfl ball_subset_closedBall) hball)
      rw [Homeomorph.trans_apply, hfix x hxK, hfK x hxK, ← (htC x.2).1]
      obtain ⟨⟨z, w⟩, ⟨-, hw⟩, hzw⟩ := hball
      have hw2 : ‖w‖ < 29 / 32 := mem_ball_zero_iff.1 hw
      have hw1 : 3 / 4 < ‖w‖ := not_le.1 fun hle =>
        x.2.1 (hzw ▸ (hσi z w _).2 (mem_closedBall_zero_iff.2 hle))
      rw [← hzw, hPball z w hw2, h.angle z w (by linarith) (by linarith)]
    · simp only [Pm, if_neg hball, dif_pos x.2]
  let N : Set Canon.SphereThree := {x | x ∉ σ '' (univ ×ˢ closedBall (0 : ℂ) (3 / 4)) ∧
    0 < (φ x).re ∧ |(φ x).im| < Real.sin (π * δ)}
  have hπδ : π * δ < π / 2 := by nlinarith
  have hπδε : Real.sin (π * δ) ≤ Real.sin ε :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [mul_pos hπ hδ]) (by linarith)
      (le_trans (by linarith [mul_pos hπ hδ]) hδε)
  have hN : IsOpen N := (hclosed _).isOpen_compl.inter
    ((isOpen_lt continuous_const (Complex.continuous_re.comp h.contMDiff_map.continuous)).inter
      (isOpen_lt (Complex.continuous_im.comp h.contMDiff_map.continuous).abs continuous_const))
  have hPN : ∀ x ∈ N, Pm x = φ x := fun x hx => by
    by_cases hball : x ∈ σ '' (univ ×ˢ ball (0 : ℂ) (29 / 32))
    · obtain ⟨⟨z, w⟩, ⟨-, hw⟩, rfl⟩ := hball
      have hw2 : ‖w‖ < 29 / 32 := mem_ball_zero_iff.1 hw
      have hw1 : 3 / 4 < ‖w‖ := not_le.1 fun hle =>
        hx.1 ((hσi z w _).2 (mem_closedBall_zero_iff.2 hle))
      rw [hPball z w hw2, h.angle z w (by linarith) (by linarith)]
    by_cases hxC : x ∈ C
    · obtain ⟨a1, a2, a3⟩ := htC hxC
      have hxK : (⟨x, hxC⟩ : C) ∈ Kc := by
        by_contra hnK
        simp only [Kc, mem_union, mem_preimage, mem_Iic, mem_Ici, not_or, not_le] at hnK
        have hre : 0 < (φ x).re := hx.2.1
        have him := hx.2.2
        rw [a1, Complex.exp_ofReal_mul_I_re] at hre
        rw [a1, Complex.exp_ofReal_mul_I_im] at him
        rcases lt_or_ge (tC x) (1 / 4) with hq4 | hq4
        · have hs : Real.sin (π * δ) < Real.sin (2 * π * tC x) :=
            Real.strictMonoOn_sin ⟨by linarith [mul_pos hπ hδ], by linarith⟩
              ⟨by linarith [mul_pos hπ a2], by nlinarith⟩ (by nlinarith [hnK.2.1])
          linarith [(abs_lt.1 him).2]
        rcases le_or_gt (tC x) (3 / 4) with hq3 | hq3
        · have := Real.cos_nonpos_of_pi_div_two_le_of_le (x := 2 * π * tC x) (by nlinarith)
            (by nlinarith)
          linarith
        · have hs : Real.sin (2 * π * tC x - 2 * π) < Real.sin (-(π * δ)) :=
            Real.strictMonoOn_sin ⟨by nlinarith, by nlinarith⟩
              ⟨by linarith, by linarith [mul_pos hπ hδ]⟩ (by nlinarith [hnK.2.2])
          rw [Real.sin_sub_two_pi, Real.sin_neg] at hs
          linarith [(abs_lt.1 him).1]
      have e1 := hPC ⟨x, hxC⟩
      rw [Homeomorph.trans_apply, hfix _ hxK, hfK _ hxK] at e1
      exact e1.trans a1.symm
    · simp only [Pm, if_neg hball, dif_neg hxC]
      by_contra hne
      exact hxC ⟨hx.1, fun h1 => hne h1.symm⟩
  have hcases : ∀ x ∉ σ '' (univ ×ˢ ball (0 : ℂ) (29 / 32)), x ∈ C ∨ φ x = 1 ∧ x ∈ N := by
    intro x hx
    by_cases h1 : φ x = 1
    · refine .inr ⟨h1, hcl34 hx, by rw [h1]; simp, ?_⟩
      rw [h1]
      simpa using Real.sin_pos_of_pos_of_lt_pi (mul_pos hπ hδ) (by linarith)
    · exact .inl ⟨hcl34 hx, h1⟩
  have hcore0 : ∀ {z w}, σ (z, w) ∉ K.carrier → w ≠ 0 := fun {z w} hx h0 => hx (by
    rw [← hcore]
    exact ⟨z, by rw [h0]⟩)
  have hKball : ∀ {x}, x ∈ K.carrier → x ∈ σ '' (univ ×ˢ ball (0 : ℂ) (29 / 32)) := fun hx => by
    obtain ⟨z, rfl⟩ := hcore.superset hx
    exact (hσi z 0 _).2 (mem_ball_self (by norm_num))
  -- smooth and regular
  have hPCs : ∀ x : C, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ Pm (x : Canon.SphereThree) := fun x => by
    refine contMDiffAt_subtype_iff.1 (ContMDiffAt.congr_of_eventuallyEq ?_
      (Eventually.of_forall hPC))
    exact ((Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul contDiff_id)).mul contDiff_const).cexp.contMDiff.contMDiffAt.comp x
        (((htOs _ (φ'.trans f x).2).contMDiffAt (O.2.mem_nhds (φ'.trans f x).2)).comp x
          ((O.isLocalDiffeomorph_val _).contMDiffAt.comp x (hall x).contMDiffAt))
  have hPNs : ∀ x ∈ N, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ Pm x := fun x hx =>
    (h.contMDiff_map x).congr_of_eventuallyEq ((hN.eventually_mem hx).mono hPN)
  have hPbs : ∀ x ∈ σ '' (univ ×ˢ ball (0 : ℂ) (29 / 32)), x ∉ K.carrier →
      ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ Pm x := by
    rintro _ ⟨⟨z, w⟩, ⟨-, hw⟩, rfl⟩ hx
    refine IsLocalDiffeomorphAt.contMDiffAt_comp_iff (h.isLocalDiffeomorph (z, w)) |>.1 ?_
    have hd : ContDiffAt ℝ ∞ (fun u : ℂ => u / (‖u‖ : ℂ)) w :=
      (((contDiffAt_norm ℝ (hcore0 hx)).inv (norm_ne_zero_iff.2 (hcore0 hx))).smul
        (contDiffAt_id (x := w))).congr_of_eventuallyEq (Eventually.of_forall fun u => by
          simp [Complex.real_smul, div_eq_inv_mul])
    refine (hd.contMDiffAt.comp (z, w) contMDiffAt_snd).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_snd.norm continuous_const).mem_nhds
      (mem_ball_zero_iff.1 hw)] with p hp
    exact hPball p.1 p.2 hp
  have hPsmooth : ∀ x ∉ K.carrier, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ Pm x := fun x hx => by
    by_cases hball : x ∈ σ '' (univ ×ˢ ball (0 : ℂ) (29 / 32))
    · exact hPbs x hball hx
    rcases hcases x hball with hC | ⟨-, hN'⟩
    exacts [hPCs ⟨x, hC⟩, hPNs x hN']
  have hP1 : ∀ x ∉ K.carrier, ‖Pm x‖ = 1 := fun x hx => by
    by_cases hball : x ∈ σ '' (univ ×ˢ ball (0 : ℂ) (29 / 32))
    · obtain ⟨⟨z, w⟩, ⟨-, hw⟩, rfl⟩ := hball
      rw [hPball z w (mem_ball_zero_iff.1 hw), norm_div, Complex.norm_real, norm_norm,
        div_self (norm_ne_zero_iff.2 (hcore0 hx))]
    rcases hcases x hball with hC | ⟨h1, hN'⟩
    · rw [hPC ⟨x, hC⟩, Complex.norm_exp_ofReal_mul_I]
    · rw [hPN x hN', h1, norm_one]
  have hPregular : ∀ x ∉ K.carrier, ∃ v : TangentSpace (𝓡 3) x,
      (conj (Pm x) * mvfderiv (𝓡 3) Pm x v).im ≠ 0 := fun x hx => by
    have hd := (hPsmooth x hx).mdifferentiableAt (by simp)
    have hflow : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun s => Θ s x :=
      h.contMDiff_flow.comp (contMDiff_id.prodMk contMDiff_const)
    by_cases hball : x ∈ σ '' (univ ×ˢ ball (0 : ℂ) (29 / 32))
    · obtain ⟨⟨z, w⟩, ⟨-, hw⟩, rfl⟩ := hball
      have hw2 : ‖w‖ < 29 / 32 := mem_ball_zero_iff.1 hw
      refine exists_vector_of_curve hd (hflow.mdifferentiableAt (by simp)) (h.flow_zero _)
        (k := 1) one_ne_zero (hP1 _ hx) (Eventually.of_forall fun s => ?_)
      have hn : ‖Complex.exp (s * Complex.I) * w‖ = ‖w‖ := by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      rw [h.rotate s z w (by linarith), hPball z _ (by rwa [hn]), hPball z w hw2, hn, one_mul,
        mul_div_assoc]
    rcases hcases x hball with hC | ⟨h1, hN'⟩
    · obtain ⟨Φ, hxΦ, hΦ⟩ := (hall ⟨x, hC⟩).comp (K := 𝓡 3) (P := Canon.SphereThree)
        (O.isLocalDiffeomorph_val _)
      set z : Canon.SphereThree := (φ'.trans f ⟨x, hC⟩ : Canon.SphereThree) with hz
      have hzO : z ∈ O := (φ'.trans f ⟨x, hC⟩).2
      obtain ⟨a1, a2, a3, a4⟩ := h.map_flow_neg_arcsin hzO.1 hzO.2.1 hzO.2.2
      have hΦx : Φ ⟨x, hC⟩ = z := (hΦ hxΦ).symm
      have hzt : z ∈ Φ.target := hΦx ▸ Φ.map_source hxΦ
      have hsymm : Φ.symm z = ⟨x, hC⟩ := by rw [← hΦx]; exact Φ.left_inv hxΦ
      let c : ℝ → Canon.SphereThree := fun s => (Φ.symm (Θ s z) : Canon.SphereThree)
      have hc : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) c 0 := by
        have h2 : ContMDiffAt (𝓡 3) (𝓡 3) ∞ Φ.symm (Θ 0 z) := by
          rw [h.flow_zero]
          exact Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds hzt)
        exact (((C.isLocalDiffeomorph_val _).contMDiffAt.comp _ h2).comp (0 : ℝ)
          ((h.contMDiff_flow.comp (contMDiff_id.prodMk contMDiff_const)) 0)
          ).mdifferentiableAt (by simp)
      refine exists_vector_of_curve hd hc (by simp only [c, h.flow_zero, hsymm])
        (k := π / ε) (div_ne_zero hπ.ne' hε.ne') (hP1 _ hx) ?_
      filter_upwards [(h.continuous_flow.comp (continuous_id.prodMk continuous_const)
        ).continuousAt.preimage_mem_nhds (Φ.open_target.mem_nhds
          (show Θ (0 : ℝ) z ∈ Φ.target by rwa [h.flow_zero])),
        (continuous_abs.comp (continuous_id.add continuous_const)).continuousAt.preimage_mem_nhds
          (isOpen_Iio.mem_nhds (show |(0 : ℝ) + Real.arcsin (φ z).im| < ε by rwa [zero_add]))]
        with s hs hs'
      have hs'' : |s + Real.arcsin (φ z).im| < ε := hs'
      have hval : (φ'.trans f (Φ.symm (Θ s z)) : Canon.SphereThree) = Θ s z :=
        (hΦ (Φ.map_target hs)).trans (Φ.right_inv hs)
      show Pm (Φ.symm (Θ s z) : Canon.SphereThree) = _
      rw [hPC, hval, hPC ⟨x, hC⟩, ← hz, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add]
      congr 3
      have e1 : Θ s z =
          Θ (s + Real.arcsin (φ z).im) (Θ (-Real.arcsin (φ z).im) z) := by
        rw [h.flow_add, h.flow_apply_neg]
      show 2 * π * ((Real.arcsin (φ (Θ s z)).im / ε + 1) / 2) =
        π / ε * s + 2 * π * ((Real.arcsin (φ z).im / ε + 1) / 2)
      rw [e1, (h.arcsin_im_map_flow (hb34 a2) a3 hs'').2.2]
      field_simp
      ring
    · refine exists_vector_of_curve hd (hflow.mdifferentiableAt (by simp)) (h.flow_zero _)
        (k := 1) one_ne_zero (hP1 _ hx) ?_
      filter_upwards [(hflow.continuous.continuousAt (x := (0 : ℝ))).preimage_mem_nhds
        (hN.mem_nhds (show Θ (0 : ℝ) x ∈ N by rwa [h.flow_zero])),
        Metric.closedBall_mem_nhds (0 : ℝ) hε] with s hs hs'
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at hs'
      rw [hPN _ hs, hPN x hN', one_mul, h.turn x (hb34 hN'.1) (by rw [h1]; simpa using hε.le) s hs']
  have hlevel : K.carrier ∪ {x | Pm x = 1} =
      σ '' (univ ×ˢ {w : ℂ | w.im = 0 ∧ 0 ≤ w.re ∧ ‖w‖ < 29 / 32}) ∪
        {x | x ∉ σ '' (univ ×ˢ ball (0 : ℂ) (29 / 32)) ∧ φ x = 1} := by
    ext x
    by_cases hball : x ∈ σ '' (univ ×ˢ ball (0 : ℂ) (29 / 32))
    · obtain ⟨⟨z, w⟩, ⟨-, hw⟩, rfl⟩ := hball
      have hw2 : ‖w‖ < 29 / 32 := mem_ball_zero_iff.1 hw
      have hin : σ (z, w) ∈ K.carrier ↔ w = 0 := ⟨fun h0 => by
        obtain ⟨z', hz'⟩ := hcore.superset h0
        exact (Prod.ext_iff.1 (h.isOpenEmbedding.injective hz')).2.symm,
        fun h0 => hcore.subset ⟨z, by rw [h0]⟩⟩
      simp only [mem_union, mem_ofPred_eq, hin, hPball z w hw2, hσi, mem_ball_zero_iff, hw2,
        not_true, false_and, or_false, and_true]
      rcases eq_or_ne w 0 with rfl | hw0
      · simp
      have hn : (‖w‖ : ℂ) ≠ 0 := by simpa using hw0
      simp only [hw0, false_or, div_eq_one_iff_eq hn]
      refine ⟨fun he => ⟨by rw [he]; simp, by rw [he]; simp⟩, fun ⟨hi, hr⟩ => ?_⟩
      refine Complex.ext ?_ (by simpa using hi)
      rw [Complex.ofReal_re, Complex.norm_def, Complex.normSq_apply, hi, mul_zero, add_zero,
        Real.sqrt_mul_self hr]
    · have hnray : x ∉ σ '' (univ ×ˢ {w : ℂ | w.im = 0 ∧ 0 ≤ w.re ∧ ‖w‖ < 29 / 32}) :=
        fun h' => hball (image_mono (prod_mono subset_rfl fun w hw =>
          mem_ball_zero_iff.2 hw.2.2) h')
      simp only [mem_union, mem_ofPred_eq, hnray, false_or, hball, not_false_eq_true, true_and]
      refine ⟨fun h' => ?_, fun h1 => .inr ?_⟩
      · rcases h' with hK' | hP'
        · exact absurd (hKball hK') hball
        rcases hcases x hball with hC | ⟨h1, -⟩
        · exfalso
          rw [hPC ⟨x, hC⟩] at hP'
          obtain ⟨-, b2, b3⟩ := hdom (φ'.trans f ⟨x, hC⟩)
          have := eq_of_exp_two_pi_eq (s := tO (φ'.trans f ⟨x, hC⟩ : Canon.SphereThree)) (t := 0)
            (Circle.ext (by rw [Circle.coe_exp, hP']; simp))
            (by rw [sub_zero, abs_of_pos b2]; exact b3)
          linarith
        · exact h1
      · rcases hcases x hball with hC | ⟨-, hN'⟩
        · exact absurd h1 hC.2
        · rw [hPN x hN', h1]
  rw [← hlevel]
  exact exists_isPageFunction_of_circleMap h.isOpenEmbedding h.isLocalDiffeomorph hcore
    (c := 29 / 32) (by norm_num) hPsmooth hP1 hPregular fun z w _ hw => hPball z w hw

end IsSheetTurning

end FarFloer.FibredDetection
