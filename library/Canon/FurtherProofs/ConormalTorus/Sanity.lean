/-
Tests for Legendrian tori in the unit cotangent bundle of Euclidean three-space.
-/
import Canon.Knot.ConormalTorus.Sanity
import Canon.KnotContact.Conormal.Sanity
import Canon.Lemmas.Knot.StereographicEquivalence
import Canon.Lemmas.Manifold.TorusIsotopy
import Canon.Lemmas.FurtherProofs.ConormalTorus.FirstHalf
import Canon.Lemmas.FurtherProofs.ConormalTorus.RoundTori

/-!
# Tests for Legendrian tori in `U*ℝ³`

The unit conormals of every knot are the image of a Legendrian embedding; those of the round circle
are given in coordinates.  Four tori fail to be one for one reason each.  Legendrian isotopy is an
equivalence of Legendrian tori, the Reeb flow is one, and two Legendrian tori need not be isotopic.

Inverse stereographic projection links both notions with those of the unit cotangent bundle of the
three-sphere, `Knot.IsLegendrianEmbedding` and `Knot.LegendrianIsotopic`.
-/

namespace FurtherProofs.ConormalTorusSanity

open scoped ContDiff Manifold RealInnerProductSpace

open ConormalTorus KnotContact Real Set

noncomputable section

/-! ### Legendrian embeddings -/

/-- Example. The unit conormals of the round circle. -/
theorem isLegendrianEmbedding_roundTorus : IsLegendrianEmbedding roundTorus := by
  show IsLegendrianEmbedding (turnedTorus id)
  have hf (a : ℝ) : HasDerivAt (fun s : ℝ => s) 1 a := hasDerivAt_id a
  refine ⟨contMDiff_roundTorus, norm_roundTorus_snd, roundTorus_injective, fun ⟨z, w⟩ => ?_,
    inner_mfderiv_turnedTorus contMDiff_id hf fun a => rfl⟩
  obtain ⟨a, rfl⟩ : ∃ a, Circle.exp a = z := ⟨_, Circle.exp_arg z⟩
  exact injective_mfderiv_turnedTorus contMDiff_id hf (fun a => rfl) one_ne_zero w

/-- Value. They are the unit conormals of the round circle. -/
theorem unitConormal_unknot : unitConormal Knot.unknot = range roundTorus := by
  ext ⟨q, p⟩
  constructor
  · rintro ⟨s, hs, hp, h⟩
    obtain ⟨a, b, c, rfl⟩ : ∃ a b c : ℝ, p = !₂[a, b, c] :=
      ⟨p 0, p 1, p 2, by ext i; fin_cases i <;> rfl⟩
    rw [ConormalSanity.deriv_unknot, inner_vec] at h
    have hn : a * a + b * b + c * c = 1 := by
      rw [← inner_vec, real_inner_self_eq_norm_sq, hp, one_pow]
    obtain ⟨w, hw⟩ : ∃ w : Circle, (w : ℂ) = ⟨a * cos s + b * sin s, c⟩ := by
      refine ⟨⟨_, mem_sphere_zero_iff_norm.2 ?_⟩, rfl⟩
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_mk]
      linear_combination hn - (b * cos s - a * sin s) * h + (a * a + b * b) * sin_sq_add_cos_sq s
    refine ⟨(Circle.exp s, w), ?_⟩
    have h0 : (a * cos s + b * sin s) * cos s = a := by
      linear_combination a * sin_sq_add_cos_sq s + sin s * h
    have h1 : (a * cos s + b * sin s) * sin s = b := by
      linear_combination b * sin_sq_add_cos_sq s - cos s * h
    simp only [roundTorus, hw, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, h0, h1]
    exact Prod.ext hs rfl
  · rintro ⟨⟨z, w⟩, h⟩
    obtain ⟨a, rfl⟩ : ∃ a, Circle.exp a = z := ⟨_, Circle.exp_arg z⟩
    rw [← h]
    refine ⟨a, ?_, norm_roundTorus_snd _, ?_⟩
    · simp [ConormalSanity.unknot_apply, roundTorus, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im]
    · simp only [ConormalSanity.deriv_unknot, roundTorus, inner_vec, Circle.coe_exp,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
      ring

/-- Example. The unit conormals of every knot are the image of a Legendrian embedding. -/
theorem exists_isLegendrianEmbedding_range_eq (K : SpaceKnot) :
    ∃ φ, IsLegendrianEmbedding φ ∧ range φ = unitConormal K := by
  obtain ⟨v, hv⟩ := ConifoldTransition.exists_forall_ne_smul
    (contDiff_infty_iff_deriv.1 (K.contDiff 0)).2
  obtain ⟨Φ, -, h, h0, -⟩ := legendrianIsotopic_of_family (K := fun _ => K)
    ((K.contDiff 0).comp contDiff_snd) (V := fun _ _ => v) contDiff_const (fun _ _ => rfl)
    fun _ s r h => hv r s h.symm
  exact ⟨Φ 0, h 0, h0⟩

/-- Non-example. At the points of the circle, all unit covectors of its plane. -/
theorem not_isLegendrianEmbedding_planarTorus : ¬ IsLegendrianEmbedding planarTorus := fun h => by
  obtain ⟨L, -, hL⟩ := Manifold.exists_bijective_mfderiv_torus h.1
    (hasDerivAt_planarTorus_fst 0 (π / 2)) (hasDerivAt_planarTorus_snd 0 (π / 2))
  have h0 := h.2.2.2.2 _ (L (1, 0))
  rw [hL] at h0
  simp [planarTorus] at h0

/-- Non-example. Covectors of length two. -/
theorem not_isLegendrianEmbedding_longTorus : ¬ IsLegendrianEmbedding longTorus := fun h => by
  have h0 := h.2.1 1
  rw [longTorus, norm_smul, norm_roundTorus_snd] at h0
  norm_num at h0

/-- Non-example. The unit conormals of the circle, run through twice. -/
theorem not_isLegendrianEmbedding_square :
    ¬ IsLegendrianEmbedding (turnedTorus fun z => z * z) := fun h => by
  have h0 := h.2.2.1 (a₁ := (Circle.exp π, 1)) (a₂ := 1) (by
    simp [turnedTorus, ← Circle.exp_add, ← two_mul])
  have h1 := congrArg (fun x : Circle × Circle => (x.1 : ℂ).re) h0
  norm_num at h1

/-- Non-example. A smooth homeomorphism onto the unit conormals of the circle that pauses. -/
theorem not_isLegendrianEmbedding_pause : ¬ IsLegendrianEmbedding (turnedTorus pause) := fun h => by
  have hf (a : ℝ) : HasDerivAt (fun s => s - sin s) (1 - cos a) a :=
    (hasDerivAt_id a).sub (hasDerivAt_sin a)
  obtain ⟨L, hL, hL'⟩ := Manifold.exists_bijective_mfderiv_torus h.1
    (hasDerivAt_turnedTorus_fst hf pause_exp 0 0) (hasDerivAt_turnedTorus_snd pause_exp 0 0)
  have h0 : L (1, 0) = L (0, 0) := h.2.2.2.1 _ (by rw [hL', hL']; simp; rfl)
  simpa using hL.1 h0

/-! ### Legendrian isotopy -/

/-- Property. A Legendrian torus is isotopic to itself. -/
theorem legendrianIsotopic_refl {φ : Circle × Circle → Phase} (h : IsLegendrianEmbedding φ) :
    LegendrianIsotopic (range φ) (range φ) :=
  ⟨fun _ => φ, h.1.comp contMDiff_snd, fun _ => h, rfl, rfl⟩

/-- Property. Legendrian isotopy is symmetric. -/
theorem legendrianIsotopic_symm {Λ Λ' : Set Phase} (h : LegendrianIsotopic Λ Λ') :
    LegendrianIsotopic Λ' Λ := by
  obtain ⟨Φ, hΦ, hL, h0, h1⟩ := h
  have h : ContDiff ℝ ∞ fun t : ℝ => 1 - t := contDiff_const.sub contDiff_id
  exact ⟨fun t => Φ (1 - t), hΦ.comp ((h.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd),
    fun t => hL _, by simpa using h1, by simpa using h0⟩

/-- Property. Legendrian isotopy is transitive, however the two families parametrize the torus in
the middle. -/
theorem legendrianIsotopic_trans {Λ Λ' Λ'' : Set Phase} (h : LegendrianIsotopic Λ Λ')
    (h' : LegendrianIsotopic Λ' Λ'') : LegendrianIsotopic Λ Λ'' := by
  obtain ⟨Φ, hΦ, hΦL, rfl, hΦ1⟩ := h
  obtain ⟨Ψ, hΨ, hΨL, hΨ0, rfl⟩ := h'
  refine Manifold.exists_torus_isotopy_trans (P := IsLegendrianEmbedding)
    (fun φ h => ⟨h.1, h.2.2.1, h.2.2.2.1⟩) (fun φ σ h hσ hi hd => ?_) hΦ hΨ hΦL hΨL
    (hΨ0.trans hΦ1.symm)
  have hc := fun x => mfderiv_comp x ((h.1 _).mdifferentiableAt (by simp))
    ((hσ x).mdifferentiableAt (by simp))
  refine ⟨h.1.comp hσ, fun x => h.2.1 (σ x), h.2.2.1.comp hi, fun x => ?_, fun x v => ?_⟩
  · rw [hc]
    exact (h.2.2.2.1 (σ x)).comp (hd x)
  · rw [hc]
    exact h.2.2.2.2 (σ x) _

/-- The Reeb flow at one time, as a linear map. -/
def flowMap (τ : ℝ) : Phase →L[ℝ] Phase :=
  (ContinuousLinearMap.fst ℝ Space Space + τ • ContinuousLinearMap.snd ℝ Space Space).prod
    (ContinuousLinearMap.snd ℝ Space Space)

/-- Property. The Reeb flow keeps Legendrian embeddings. -/
theorem isLegendrianEmbedding_reebFlow {φ : Circle × Circle → Phase} (h : IsLegendrianEmbedding φ)
    (τ : ℝ) : IsLegendrianEmbedding (reebFlow τ ∘ φ) := by
  have hi : Function.Injective (flowMap τ) := fun x y e => by
    have h2 : x.2 = y.2 := (congrArg Prod.snd e :)
    have h1 : x.1 + τ • x.2 = y.1 + τ • y.2 := (congrArg Prod.fst e :)
    exact Prod.ext (by rwa [h2, add_left_inj] at h1) h2
  have hd : ∀ x, mfderiv ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, Phase) (reebFlow τ ∘ φ) x =
      (flowMap τ).comp (mfderiv ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, Phase) φ x) := fun x => by
    have := mfderiv_comp x (I' := 𝓘(ℝ, Phase)) (flowMap τ).differentiableAt.mdifferentiableAt
      (h.1.mdifferentiable (by simp) x)
    rwa [ContinuousLinearMap.mfderiv_eq] at this
  refine ⟨(flowMap τ).contDiff.contMDiff.comp h.1, h.2.1, hi.comp h.2.2.1, fun x => ?_,
    fun x v => ?_⟩
  · rw [hd]
    exact hi.comp (h.2.2.2.1 x)
  · have hN := (hasStrictFDerivAt_norm_sq (φ x).2).hasFDerivAt.comp (φ x)
      (hasFDerivAt_snd (𝕜 := ℝ) (E := Space) (F := Space))
    have hc := hN.hasMFDerivAt.comp x (h.1.mdifferentiable (by simp) x).hasMFDerivAt
    have h1 := hasMFDerivAt_unique hc ((hasMFDerivAt_const (1 : ℝ) x).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y => by simp [h.2.1 y]))
    rw [hd]
    let w : Phase := mfderiv ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, Phase) φ x v
    have h2 : 2 • ⟪(φ x).2, w.2⟫ = 0 := DFunLike.congr_fun h1 v
    have h3 : ⟪(φ x).2, w.1⟫ = 0 := h.2.2.2.2 x v
    show ⟪(φ x).2, w.1 + τ • w.2⟫ = 0
    rw [inner_add_right, real_inner_smul_right, h3, (smul_eq_zero.1 h2).resolve_left two_ne_zero,
      mul_zero, add_zero]

/-- Example. The Reeb flow moves the unit conormals of a knot by a Legendrian isotopy. -/
theorem legendrianIsotopic_reebFlow (K : SpaceKnot) (τ : ℝ) :
    LegendrianIsotopic (unitConormal K) (reebFlow τ '' unitConormal K) := by
  obtain ⟨φ, hφ, hK⟩ := exists_isLegendrianEmbedding_range_eq K
  refine ⟨fun t => reebFlow (t * τ) ∘ φ, ?_, fun t => isLegendrianEmbedding_reebFlow hφ _, ?_, ?_⟩
  · have hs : ContDiff ℝ ∞ fun p : ℝ × Phase => reebFlow (p.1 * τ) p.2 := by
      simp only [reebFlow]
      fun_prop
    exact hs.contMDiff.comp (contMDiff_fst.prodMk_space (hφ.1.comp contMDiff_snd))
  · simp [← hK, reebFlow, Function.comp_def]
  · simp only [one_mul, range_comp, hK]

/-- Example. An isotopy of `ℝ³` that carries one knot onto another gives a Legendrian isotopy of
their unit conormals. -/
theorem legendrianIsotopic_of_isotopic {K K' : SpaceKnot}
    (h : Skein.AmbientIsotopic 𝓘(ℝ, Space) K.carrier K'.carrier) :
    LegendrianIsotopic (unitConormal K) (unitConormal K') :=
  legendrianIsotopic_of_ambientIsotopic h

/-- Example. Two tori that are not equal can be Legendrian isotopic. -/
theorem exists_legendrianIsotopic_ne : ∃ Λ Λ' : Set Phase, Λ ≠ Λ' ∧ LegendrianIsotopic Λ Λ' := by
  refine ⟨_, _, fun h => ?_, legendrianIsotopic_reebFlow Knot.unknot 1⟩
  obtain ⟨s, hs, -⟩ := h.symm.subset (mem_image_of_mem _ ConormalSanity.radial_vertical_mem.1)
  have h0 : cos s = 1 + 1 := by
    simpa [ConormalSanity.unknot_apply, reebFlow] using congrArg (fun v : Space => v 0) hs
  linarith [cos_le_one s]

/-! ### The unit cotangent bundle of the three-sphere -/

section Sphere

open Knot.ConormalTorusSanity

/-- Link. A smooth map of the torus into `U*ℝ³` is a Legendrian embedding exactly when its lift
along the stereographic projection is a Legendrian embedding in `U*S³`. -/
theorem isLegendrianEmbedding_iff {φ : Circle × Circle → Phase} :
    IsLegendrianEmbedding φ ↔ ContMDiff ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, Phase) ∞ φ ∧
      Knot.IsLegendrianEmbedding (stereoLift ∘ φ) :=
  and_congr_right fun h => (isLegendrianEmbedding_stereoLift_iff h).symm

/-- Link. Legendrian isotopic tori of `U*ℝ³` have Legendrian isotopic lifts in `U*S³`. -/
theorem legendrianIsotopic_image {Λ Λ' : Set Phase} (h : LegendrianIsotopic Λ Λ') :
    Knot.LegendrianIsotopic (stereoLift '' Λ) (stereoLift '' Λ') := by
  obtain ⟨Φ, hΦ, hL, rfl, rfl⟩ := h
  exact legendrianIsotopic_stereoLift hΦ (fun t => (hL t).2.1) (fun t => (hL t).2.2.1)
    (fun t => (hL t).2.2.2.1) fun t => (hL t).2.2.2.2

/-- Link. The unit conormals of a knot lift to the conormal torus of its image in the sphere. -/
theorem stereoLift_unitConormal (K : SpaceKnot) :
    stereoLift '' unitConormal K = Knot.unitConormalTorus K.toSphere := by
  rw [unitConormalTorus_toSphere]
  simp only [unitConormal, eq_comm]

/-- Property. A Legendrian torus of `U*S³` that has no point over the pole is the lift of one of
`U*ℝ³`. -/
theorem exists_isLegendrianEmbedding_of_ne {ψ : Circle × Circle → E4 × E4}
    (h : Knot.IsLegendrianEmbedding ψ) (hp : ∀ x, (ψ x).1 3 ≠ 1) :
    ∃ φ : Circle × Circle → Phase, IsLegendrianEmbedding φ ∧ stereoLift ∘ φ = ψ := by
  let U : Set E4 := {y | y 3 ≠ 1}
  have hU : IsOpen U := isOpen_ne_fun (by fun_prop) continuous_const
  let c : Space → ℝ := fun X => ((‖X‖ ^ 2 + 1) / 2)⁻¹
  let d : E4 × E4 → Phase := fun y =>
    (Knot.stereoProj y.1, c (Knot.stereoProj y.1) • fderiv ℝ Knot.stereoProj y.1 y.2)
  have hd : ContDiffOn ℝ ∞ d (U ×ˢ univ) := by
    have h1 : ContDiffOn ℝ ∞ (fun y : E4 × E4 => Knot.stereoProj y.1) (U ×ˢ univ) :=
      Knot.contDiffOn_stereoProj.comp contDiffOn_fst fun y hy => hy.1
    have h2 : ContDiffOn ℝ ∞ (fun y : E4 × E4 => fderiv ℝ Knot.stereoProj y.1) (U ×ˢ univ) :=
      (Knot.contDiffOn_stereoProj.fderiv_of_isOpen hU le_rfl).comp contDiffOn_fst fun y hy => hy.1
    exact h1.prodMk ((((h1.norm_sq ℝ).add contDiffOn_const).div_const 2).inv
      (fun y _ => by positivity) |>.smul (h2.clm_apply contDiffOn_snd))
  have key : ∀ x, stereoLift (d (ψ x)) = ψ x := fun x => by
    obtain ⟨h1, -, h3⟩ := h.2.1 x
    have hq : stereoPoint (Knot.stereoProj (ψ x).1) = (ψ x).1 := Knot.stereoInv_stereoProj h1 (hp x)
    obtain ⟨a, ha⟩ := exists_fderiv_stereoPoint_eq (Knot.stereoProj (ψ x).1) (hq.symm ▸ h3)
    have hD : fderiv ℝ Knot.stereoProj (ψ x).1 (ψ x).2 = a := by
      have e1 : HasFDerivAt Knot.stereoProj (fderiv ℝ Knot.stereoProj (ψ x).1)
          (stereoPoint (Knot.stereoProj (ψ x).1)) := by
        rw [hq]
        exact ((Knot.contDiffOn_stereoProj.contDiffAt (hU.mem_nhds (hp x))).differentiableAt
          (by simp)).hasFDerivAt
      have e2 := e1.comp _ (contDiff_stereoPoint.differentiable (by simp) _).hasFDerivAt
      have e3 : Knot.stereoProj ∘ stereoPoint = id := funext Knot.stereoProj_stereoInv
      rw [e3] at e2
      rw [← ha]
      exact DFunLike.congr_fun (e2.unique (hasFDerivAt_id _)) a
    have hc : ((‖Knot.stereoProj (ψ x).1‖ ^ 2 + 1) / 2 : ℝ) ≠ 0 := by positivity
    refine Prod.ext hq ?_
    simp only [stereoLift, d, c, hD, map_smul, smul_smul, mul_inv_cancel₀ hc, one_smul, ha]
  refine ⟨d ∘ ψ, isLegendrianEmbedding_iff.2 ⟨?_, ?_⟩, funext key⟩
  · exact hd.contMDiffOn.comp_contMDiff h.1 fun x => ⟨hp x, mem_univ _⟩
  · rwa [show stereoLift ∘ d ∘ ψ = ψ from funext key]

open Legendrian.TorusPhase in
/-- The twisted torus has no point over the pole. -/
theorem twistedTorus_ne (x : Circle × Circle) : (twistedTorus x).1 3 ≠ 1 := by
  intro h
  obtain ⟨z, w⟩ := x
  have h1 : z.1.re * (yCoord w).im + z.1.im * (yCoord w).re = 1 := by
    simpa [twistedTorus, twistedPoint, Legendrian.TorusPhase.incl, emb_apply] using h
  have hz := Legendrian.TorusPhase.sq_circle z
  have hw := Legendrian.TorusPhase.sq_circle w
  have h2 := sum_sq_coord w
  -- the other complex coordinate vanishes
  have h3 : (xCoord w).re ^ 2 + (xCoord w).im ^ 2 ≤ 0 := by
    nlinarith [sq_nonneg (z.1.re * (yCoord w).re - z.1.im * (yCoord w).im)]
  have hr : (xCoord w).re = 0 := by nlinarith [sq_nonneg (xCoord w).re, sq_nonneg (xCoord w).im]
  have hi : (xCoord w).im = 0 := by nlinarith [sq_nonneg (xCoord w).re, sq_nonneg (xCoord w).im]
  generalize (w : ℂ) = v at hw hr hi
  obtain ⟨c, s⟩ := v
  simp [xCoord, pow_succ] at hw hr hi
  have hB : 8 * c ^ 4 - 8 * c ^ 2 + 4 * c + 1 = 0 := by
    linear_combination hr + (7 * c ^ 2 - s ^ 2 - 1) * hw
  have hA : s * (8 * c ^ 3 - 4 * c + 1) = 0 := by linear_combination hi + 4 * c * s * hw
  rcases mul_eq_zero.1 hA with h0 | h0
  · have h4 : c ^ 2 = 1 := by linear_combination hw - s * h0
    have h5 : 4 * c + 1 = 0 := by linear_combination hB - 8 * c ^ 2 * h4
    nlinarith
  · have h4 : 4 * c ^ 2 - 3 * c - 1 = 0 := by linear_combination c * h0 - hB
    have h5 : c + 1 = 0 := by linear_combination (2 / 5) * h0 - (4 / 5 * c + 3 / 5) * h4
    nlinarith

/-- Non-example. Two Legendrian tori need not be Legendrian isotopic: not the unit conormals of the
round circle and the torus that lifts to the twisted torus of `U*S³`. -/
theorem exists_not_legendrianIsotopic :
    ∃ φ χ : Circle × Circle → Phase, IsLegendrianEmbedding φ ∧ IsLegendrianEmbedding χ ∧
      ¬ LegendrianIsotopic (range φ) (range χ) := by
  obtain ⟨χ, hχ, h⟩ := exists_isLegendrianEmbedding_of_ne isLegendrianEmbedding_twistedTorus
    twistedTorus_ne
  obtain ⟨φ, hφ, hK⟩ := exists_isLegendrianEmbedding_range_eq Knot.unknot
  refine ⟨φ, χ, hφ, hχ, fun hi => not_legendrianIsotopic_unknot_twisted ?_⟩
  rw [← h, range_comp, ← stereoLift_unitConormal, ← hK]
  exact legendrianIsotopic_image hi

end Sphere

end

end FurtherProofs.ConormalTorusSanity
