/-
Tests for Legendrian tori in the unit cotangent bundle of three-space and their isotopies.
-/
import Canon.Knot.ConormalTorus.Sanity
import Canon.Knot.Standard
import Canon.KnotContact.Conormal.Sanity
import Canon.KnotContact.LegendrianTorus
import Canon.Lemmas.Knot.ConormalR3.AmbientIsotopy
import Canon.Lemmas.KnotContact.LegendrianTorus.Periodic
import Canon.Lemmas.KnotContact.TorusExamples

/-!
# Tests for Legendrian tori in `U*ℝ³`

The unit conormals of every knot are a Legendrian torus, and isotopic knots have Legendrian isotopic
ones; for the unit circle the torus is given in coordinates.  A constant map, the torus run through
twice, twice the unit covectors, and an embedded torus of unit covectors on which `p dq` does not
vanish are no Legendrian embeddings.  The Reeb flow moves every Legendrian torus by a Legendrian
isotopy, and there is a Legendrian torus that is not isotopic to the conormals of the unit circle.
The inverse stereographic projection carries both notions to those for the three-sphere.
-/

namespace KnotContact.LegendrianTorusSanity

open Manifold Set Real
open Knot.ConormalTorusSanity (stereoLift stereoPoint)
open scoped ContDiff RealInnerProductSpace

noncomputable section

/-! ### The unit cotangent bundle of the three-sphere -/

/-- The inverse of the cotangent lift of the inverse stereographic projection. -/
def stereoDrop (y : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) : Phase :=
  (Knot.stereoProj y.1, (1 - y.1 3) • fderiv ℝ Knot.stereoProj y.1 y.2)

theorem stereoLift_stereoDrop {y : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (hq : ‖y.1‖ = 1) (hp : ⟪y.1, y.2⟫ = 0) (h : y.1 3 ≠ 1) : stereoLift (stereoDrop y) = y := by
  obtain ⟨q, p⟩ := y
  simp only at hq hp h
  set x := Knot.stereoProj q with hx
  have hxq : stereoPoint x = q := Knot.stereoInv_stereoProj hq h
  obtain ⟨a, ha⟩ := Knot.ConormalTorusSanity.exists_fderiv_stereoPoint_eq x (p := p) (by rwa [hxq])
  have hd : fderiv ℝ Knot.stereoProj q p = a := by
    have h1 := (hxq ▸ Knot.differentiableAt_stereoProj h :
      DifferentiableAt ℝ Knot.stereoProj (stereoPoint x)).hasFDerivAt.comp x
        (Knot.ConormalTorusSanity.contDiff_stereoPoint.differentiable (by simp) x).hasFDerivAt
    have h2 := h1.unique ((hasFDerivAt_id x).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z => Knot.stereoProj_stereoInv z))
    have h3 := DFunLike.congr_fun h2 a
    rw [hxq] at h3
    simpa [ha] using h3
  have h3 : (1 - q 3 : ℝ) ≠ 0 := sub_ne_zero.2 (Ne.symm h)
  have hn : (‖x‖ ^ 2 + 1) / 2 * (1 - q 3) = 1 := by
    have h4 := congrArg (fun u : EuclideanSpace ℝ (Fin 4) => u 3) hxq
    simp only [stereoPoint, Knot.stereoInv_apply] at h4
    have h5 : (0 : ℝ) < ‖x‖ ^ 2 + 1 := by positivity
    simp at h4
    rw [← h4]
    field_simp
    ring
  refine Prod.ext hxq ?_
  simp only [stereoLift, stereoDrop, ← hx, hd, map_smul, smul_smul, ha, hn, one_smul]

theorem contDiffAt_stereoDrop {y : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (h : y.1 3 ≠ 1) : ContDiffAt ℝ ∞ stereoDrop y := by
  have hc : ∀ j : Fin 4, ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin 4) => z j :=
    fun j => contDiff_euclidean.1 contDiff_id j
  have hs : ContDiffAt ℝ ∞ Knot.stereoProj y.1 := by
    refine ((contDiff_const.sub (hc 3)).contDiffAt.inv (sub_ne_zero.2 (Ne.symm h))).smul ?_
    refine contDiffAt_euclidean.2 fun i => ?_
    fin_cases i
    · exact (hc 0).contDiffAt
    · exact (hc 1).contDiffAt
    · exact (hc 2).contDiffAt
  exact (hs.comp y contDiffAt_fst).prodMk (((contDiff_const.sub (hc 3)).contDiffAt.comp y
    contDiffAt_fst).smul (((hs.fderiv_right le_rfl).comp y contDiffAt_fst).clm_apply
      contDiffAt_snd))

/-- **The three-sphere.** A smooth map of the torus into `T*ℝ³` is a Legendrian embedding in `U*ℝ³`
exactly when the inverse stereographic projection carries it to one in `U*S³`. -/
theorem isLegendrianEmbedding_iff_stereoLift {φ : Circle × Circle → Phase}
    (hφ : ContMDiff ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, Phase) ∞ φ) :
    IsLegendrianEmbedding φ ↔ Knot.IsLegendrianEmbedding (stereoLift ∘ φ) := by
  rw [Knot.ConormalTorusSanity.isLegendrianEmbedding_stereoLift_iff hφ, isLegendrianEmbedding_iff]
  exact and_iff_right hφ

/-- A Legendrian torus of `U*S³` off the fibre of the pole comes from one of `U*ℝ³`. -/
theorem exists_stereoLift_comp_eq
    {ψ : Circle × Circle → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (hψ : Knot.IsLegendrianEmbedding ψ) (h : ∀ x, (ψ x).1 3 ≠ 1) :
    ∃ φ, IsLegendrianEmbedding φ ∧ stereoLift ∘ φ = ψ := by
  have hc : stereoLift ∘ stereoDrop ∘ ψ = ψ := funext fun x =>
    stereoLift_stereoDrop (hψ.2.1 x).1 (hψ.2.1 x).2.2 (h x)
  have hs : ContMDiff ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, Phase) ∞ (stereoDrop ∘ ψ) := fun x =>
    (contDiffAt_stereoDrop (h x)).contMDiffAt.comp x (hψ.1 x)
  exact ⟨stereoDrop ∘ ψ, (isLegendrianEmbedding_iff_stereoLift hs).2 (by rwa [hc]), hc⟩

/-- **The three-sphere.** The inverse stereographic projection carries Legendrian isotopic tori to
Legendrian isotopic tori. -/
theorem legendrianIsotopic_stereoLift {Λ Λ' : Set Phase} (h : LegendrianIsotopic Λ Λ') :
    Knot.LegendrianIsotopic (stereoLift '' Λ) (stereoLift '' Λ') := by
  obtain ⟨Φ, hs, hL, rfl, rfl⟩ := h
  exact ⟨fun t => stereoLift ∘ Φ t,
    Knot.ConormalTorusSanity.contDiff_stereoLift.contMDiff.comp hs,
    fun t => (isLegendrianEmbedding_iff_stereoLift (hL t).isSmoothEmbedding.contMDiff).1 (hL t),
    range_comp _ _, range_comp _ _⟩

/-! ### Conormal tori -/

/-- **Example.** The unit conormals of every knot of `ℝ³` are an embedded Legendrian torus. -/
theorem exists_isLegendrianEmbedding_range_eq (K : SpaceKnot) :
    ∃ φ, IsLegendrianEmbedding φ ∧ range φ = unitConormal K :=
  KnotContact.exists_isLegendrianEmbedding_range_eq K

open TorusExamples

/-- **Example.** Over the point `z` of the unit circle the conormals `Re w · z + Im w · e₂`: a
Legendrian embedding. -/
theorem isLegendrianEmbedding_roundTorus : IsLegendrianEmbedding roundTorus :=
  ⟨isSmoothEmbedding_roundTorus, norm_roundTorus_snd, inner_mfderiv_roundTorus⟩

/-- **Value.** Its image is the unit conormal torus of the unit circle. -/
theorem range_roundTorus : range roundTorus = unitConormal Knot.unknot :=
  TorusExamples.range_roundTorus

/-- **Non-example.** A constant map is no embedding. -/
theorem not_isLegendrianEmbedding_const :
    ¬ IsLegendrianEmbedding fun _ => (0, EuclideanSpace.single 0 1) := fun h => by
  have h1 : ((-1 : Circle), (1 : Circle)) = (1, 1) := h.isSmoothEmbedding.isEmbedding.injective rfl
  have h2 := congrArg (fun z : Circle × Circle => (z.1 : ℂ)) h1
  norm_num at h2

/-- **Non-example.** The horizontal unit covectors over the unit circle are an embedded torus, but
`p dq` does not vanish on it. -/
theorem not_isLegendrianEmbedding_planeTorus : ¬ IsLegendrianEmbedding planeTorus := fun h => by
  obtain ⟨x, v, hv⟩ := exists_inner_mfderiv_planeTorus_ne_zero
  exact hv (h.inner_mfderiv_fst x v)

/-- **Non-example.** The conormals of the unit circle run through twice are no embedding. -/
theorem not_isLegendrianEmbedding_double :
    ¬ IsLegendrianEmbedding fun x => roundTorus (x.1 ^ 2, x.2) := fun h => by
  have h1 : ((-1 : Circle), (1 : Circle)) = (1, 1) :=
    h.isSmoothEmbedding.isEmbedding.injective (by simp)
  have h2 := congrArg (fun z : Circle × Circle => (z.1 : ℂ)) h1
  norm_num at h2

/-- **Non-example.** Twice the unit conormals of the unit circle do not lie in the unit cotangent
bundle. -/
theorem not_isLegendrianEmbedding_long :
    ¬ IsLegendrianEmbedding fun x => ((roundTorus x).1, (2 : ℝ) • (roundTorus x).2) := fun h => by
  have := h.norm_snd (1, 1)
  rw [norm_smul, norm_roundTorus_snd] at this
  norm_num at this

/-! ### The Reeb flow and translations -/

/-- A linear map of `T*ℝ³` composed with a smooth map of the torus: the differential. -/
theorem mfderiv_linear_comp (L : Phase →L[ℝ] Phase) {φ : Circle × Circle → Phase}
    (hφ : ContMDiff ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, Phase) ∞ φ) (x : Circle × Circle)
    (v : TangentSpace ((𝓡 1).prod (𝓡 1)) x) :
    mfderiv ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, Phase) (L ∘ φ) x v =
      L (mfderiv ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, Phase) φ x v) := by
  have h := mfderiv_comp x (L.contMDiff (n := ∞) |>.mdifferentiableAt (by simp))
    (hφ.mdifferentiableAt (x := x) (by simp))
  rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at h
  exact DFunLike.congr_fun h v

/-- **Property.** The Reeb flow `(q, p) ↦ (q + τ p, p)` keeps Legendrian embeddings. -/
theorem isLegendrianEmbedding_reebFlow {φ : Circle × Circle → Phase} (h : IsLegendrianEmbedding φ)
    (τ : ℝ) : IsLegendrianEmbedding fun x => reebFlow τ (φ x) := by
  obtain ⟨hs, hu, hi, him, hl⟩ := isLegendrianEmbedding_iff.1 h
  let L : Phase →L[ℝ] Phase := (ContinuousLinearMap.fst ℝ Space Space +
    τ • ContinuousLinearMap.snd ℝ Space Space).prod (ContinuousLinearMap.snd ℝ Space Space)
  have hL : Function.Injective L := fun a b hab => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hab
    change a.1 + τ • a.2 = b.1 + τ • b.2 at h1
    change a.2 = b.2 at h2
    rw [h2] at h1
    exact Prod.ext (add_right_cancel h1) h2
  have hp : ∀ x v, ⟪(φ x).2,
      (show Phase from mfderiv ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, Phase) φ x v).2⟫ = 0 := fun x v => by
    have hg : ContDiff ℝ ∞ fun y : Phase => ‖y.2‖ ^ 2 := contDiff_snd.norm_sq ℝ
    have h1 := mfderiv_comp x (hg.contMDiff.mdifferentiableAt (x := φ x) (by simp))
      (hs.mdifferentiableAt (x := x) (by simp))
    rw [show (fun y : Phase => ‖y.2‖ ^ 2) ∘ φ = fun _ => 1 from funext fun x => by simp [hu],
      mfderiv_const, mfderiv_eq_fderiv, (hasFDerivAt_snd.norm_sq).fderiv] at h1
    have h2 : ∀ w : Phase, (2 • (innerSL ℝ (φ x).2).comp
        (ContinuousLinearMap.snd ℝ Space Space)) w = 2 * ⟪(φ x).2, w.2⟫ := fun w => by simp
    have h3 := (DFunLike.congr_fun h1 v).trans (h2 _)
    exact (mul_eq_zero.1 h3.symm).resolve_left two_ne_zero
  refine isLegendrianEmbedding_iff.2 ⟨L.contMDiff.comp hs, hu, hL.comp hi, fun x v w hvw => ?_,
    fun x v => ?_⟩
  · exact him x (hL ((mfderiv_linear_comp L hs x v).symm.trans
      (hvw.trans (mfderiv_linear_comp L hs x w))))
  · refine (congrArg (fun u : Phase => ⟪(φ x).2, u.1⟫) (mfderiv_linear_comp L hs x v)).trans ?_
    have h2 : ∀ w : Phase, ⟪(φ x).2, (L w).1⟫ = ⟪(φ x).2, w.1⟫ + τ * ⟪(φ x).2, w.2⟫ := fun w => by
      simp [L, inner_add_right, real_inner_smul_right]
    exact (h2 _).trans ((congrArg₂ (fun a b : ℝ => a + τ * b) (hl x v) (hp x v)).trans (by simp))

/-- **Example.** The Reeb flow moves every Legendrian torus by a Legendrian isotopy. -/
theorem legendrianIsotopic_reebFlow {φ : Circle × Circle → Phase} (h : IsLegendrianEmbedding φ)
    (τ : ℝ) : LegendrianIsotopic (range φ) (reebFlow τ '' range φ) := by
  refine ⟨fun t x => reebFlow (t * τ) (φ x), ?_, fun t => isLegendrianEmbedding_reebFlow h _, ?_,
    ?_⟩
  · have hf : ContDiff ℝ ∞ fun u : ℝ × Phase => reebFlow (u.1 * τ) u.2 :=
      ((contDiff_fst.comp contDiff_snd).add ((contDiff_fst.mul contDiff_const).smul
        (contDiff_snd.comp contDiff_snd))).prodMk (contDiff_snd.comp contDiff_snd)
    exact hf.contMDiff.comp (contMDiff_fst.prodMk_space
      (h.isSmoothEmbedding.contMDiff.comp contMDiff_snd))
  · simp [reebFlow]
  · simp [range_comp']

/-! ### Legendrian isotopy is an equivalence relation with several classes -/

/-- **Property.** An exchange of the two circles keeps Legendrian embeddings. -/
theorem isLegendrianEmbedding_swap {φ : Circle × Circle → Phase} (h : IsLegendrianEmbedding φ) :
    IsLegendrianEmbedding fun x => φ (x.2, x.1) :=
  h.comp (contMDiff_snd.prodMk contMDiff_fst) (fun _ _ hxy => Prod.swap_injective hxy) fun x => by
    rw [mfderiv_prodMk mdifferentiableAt_snd mdifferentiableAt_fst, mfderiv_snd, mfderiv_fst]
    exact fun v w hvw => Prod.swap_injective hvw

/-- **Property.** Legendrian isotopy is symmetric. -/
theorem legendrianIsotopic_symm {Λ Λ' : Set Phase} (h : LegendrianIsotopic Λ Λ') :
    LegendrianIsotopic Λ' Λ :=
  h.symm

/-- **Property.** Legendrian isotopy is transitive, however the two families parametrise the torus
in the middle. -/
theorem legendrianIsotopic_trans {Λ Λ' Λ'' : Set Phase} (h : LegendrianIsotopic Λ Λ')
    (h' : LegendrianIsotopic Λ' Λ'') : LegendrianIsotopic Λ Λ'' :=
  h.trans h'

/-- **Isotopic knots have Legendrian isotopic conormal tori.** -/
theorem legendrianIsotopic_unitConormal {K K' : SpaceKnot}
    (h : Skein.AmbientIsotopic 𝓘(ℝ, Space) K.carrier K'.carrier) :
    LegendrianIsotopic (unitConormal K) (unitConormal K') :=
  KnotContact.legendrianIsotopic_unitConormal h

/-- **Non-example.** The empty set is Legendrian isotopic to nothing. -/
theorem not_legendrianIsotopic_empty (Λ : Set Phase) : ¬ LegendrianIsotopic ∅ Λ := by
  rintro ⟨Φ, -, -, h, -⟩
  exact h.subset (mem_range_self 1)

open Legendrian.TorusPhase in
/-- **Non-example.** Some Legendrian torus is not Legendrian isotopic to the conormal torus of the
unit circle. -/
theorem exists_not_legendrianIsotopic :
    ∃ φ, IsLegendrianEmbedding φ ∧ ¬ LegendrianIsotopic (unitConormal Knot.unknot) (range φ) := by
  have h : ∀ x, (twistedTorus x).1 3 ≠ 1 := fun x hx => by
    have h1 := (twistedTorus_mem x).1
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_four, Real.sqrt_eq_one, hx] at h1
    simp only [Real.norm_eq_abs, sq_abs] at h1
    have h2 : ((x.1 : ℂ) * xCoord x.2).re ^ 2 + ((x.1 : ℂ) * xCoord x.2).im ^ 2 = 0 := by
      have h3 : (twistedTorus x).1 0 = ((x.1 : ℂ) * xCoord x.2).re := rfl
      have h4 : (twistedTorus x).1 1 = ((x.1 : ℂ) * xCoord x.2).im := rfl
      rw [← h3, ← h4]
      nlinarith [sq_nonneg ((twistedTorus x).1 0), sq_nonneg ((twistedTorus x).1 1),
        sq_nonneg ((twistedTorus x).1 2)]
    have h3 : (x.1 : ℂ) * xCoord x.2 = 0 := Complex.ext
      (by rw [Complex.zero_re]; nlinarith [sq_nonneg ((x.1 : ℂ) * xCoord x.2).re,
        sq_nonneg ((x.1 : ℂ) * xCoord x.2).im])
      (by rw [Complex.zero_im]; nlinarith [sq_nonneg ((x.1 : ℂ) * xCoord x.2).re,
        sq_nonneg ((x.1 : ℂ) * xCoord x.2).im])
    have h4 := (mul_eq_zero.1 h3).resolve_left (Circle.coe_ne_zero _)
    have h5 := congrArg Complex.re h4
    have h6 := congrArg Complex.im h4
    simp only [xCoord, Complex.zero_re, Complex.zero_im] at h5 h6
    have h7 := sq_circle x.2
    have h8 := sq_pow_four x.2
    have h9 : ((x.2 : ℂ) ^ 4).re = -4 * (x.2 : ℂ).re := by linarith
    have h10 : ((x.2 : ℂ) ^ 4).im = -(x.2 : ℂ).im := by linarith
    have h11 : (x.2 : ℂ).re = 0 := by
      rw [h9, h10] at h8
      nlinarith
    have h12 : ((x.2 : ℂ) ^ 4).re = ((x.2 : ℂ).re ^ 2 - (x.2 : ℂ).im ^ 2) ^ 2 -
        4 * ((x.2 : ℂ).re * (x.2 : ℂ).im) ^ 2 := by
      simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im]
      ring
    rw [h9, h11] at h12
    rw [h11] at h7
    nlinarith
  obtain ⟨φ, hφ, hc⟩ := exists_stereoLift_comp_eq
    Knot.ConormalTorusSanity.isLegendrianEmbedding_twistedTorus h
  refine ⟨φ, hφ, fun hi => Knot.ConormalTorusSanity.not_legendrianIsotopic_unknot_twisted ?_⟩
  rw [ConormalSanity.unitConormalTorus_toSphere, ← hc, range_comp]
  exact legendrianIsotopic_stereoLift hi

end

end KnotContact.LegendrianTorusSanity
