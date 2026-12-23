/-
Lemmas only: the boundary links of curves in the tube near a knot.
-/
import Canon.Lemmas.BareCurves.Brane.Embedding
import Canon.Lemmas.BareCurves.Brane.TubeTori
import Canon.Lemmas.BareCurves.PhaseProduct
import Canon.Lemmas.BareCurves.SkeinLift
import Canon.Lemmas.BareCurves.Value.BoundaryPush
import Canon.Lemmas.BareCurves.Value.OpenPart
import Canon.Lemmas.Homfly.EmbeddingFactor
import Canon.Lemmas.Homfly.Satellite.CoreLink
import Canon.Lemmas.Homfly.Satellite.Reparametrised

/-!
# The boundary links of curves in the tube near a knot

A curve in the tube near a knot bounds a satellite of the knot and a closed braid in the shifted
conormal.

## Main result

* `BareCurves.apply_eq_of_hasBraids`: the value of the boundary link.
-/

open Homfly hiding thickening
open Braid (BraidGroup)
open Braid.ClosedBraid (cyl)
open KnotContact Manifold OpenPartialHomeomorph Set SkeinCount
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

private theorem hasDerivAt_univUnitBall :
    HasDerivAt (fun x : ℝ => (univUnitBall x : ℝ)) 1 0 := by
  have h1 : HasDerivAt (fun x : ℝ => √(1 + x ^ 2)) _ 0 :=
    ((hasDerivAt_pow 2 (0 : ℝ)).const_add 1).sqrt (by norm_num)
  exact (((hasDerivAt_id' (0 : ℝ)).div h1 (by norm_num)).congr_deriv
    (by norm_num)).congr_of_eventuallyEq (.of_forall fun x => (div_sqrt_eq x).symm)

/-- The derivative of a map of three-space along the vertical lines over the core circle. -/
private theorem fderiv_vertical {E : R3 → R3} {θ : ℝ} (hE : DifferentiableAt ℝ E (cyl (3 / 2, 0) θ))
    {c : ℝ → R3} {v : R3} (hc : ∀ x, E (cyl (3 / 2, x) θ) = c x) (hv : HasDerivAt c v 0) :
    fderiv ℝ E (cyl (3 / 2, 0) θ) vertical = v := by
  have h : HasDerivAt (fun x : ℝ => cyl (3 / 2, x) θ) vertical 0 := by
    refine hasDerivAt_of_coord fun k => ?_
    fin_cases k <;> simp [cyl, vertical]
    exacts [hasDerivAt_const _ _, hasDerivAt_const _ _, hasDerivAt_id' _]
  exact (hE.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h).unique
    (hv.congr_of_eventuallyEq (.of_forall hc))

/-- The polar coordinates of a point of the thickened annulus. -/
private theorem exists_polar {p : R3} (hp : p ∈ Homfly.thickening Annulus.region) :
    ∃ ρ ∈ Ioo (1 : ℝ) 2, ∃ θ : ℝ, shadow p = ρ * Complex.exp (θ * Complex.I) :=
  ⟨_, Annulus.mem_thickening_region.1 hp, _, (Complex.norm_mul_exp_arg_mul_I _).symm⟩

private theorem mem_of_polar {p : R3} {ρ θ : ℝ} (hρ : ρ ∈ Ioo 1 2)
    (hp : shadow p = ρ * Complex.exp (θ * Complex.I)) :
    p ∈ Homfly.thickening Annulus.region := by
  rw [Annulus.mem_thickening_region, hp, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
    Complex.norm_real, Real.norm_of_nonneg (by linarith [hρ.1])]
  exact hρ

private theorem shadow_cyl (ρ x θ : ℝ) :
    shadow (cyl (ρ, x) θ) = ρ * Complex.exp (θ * Complex.I) := by
  apply Complex.ext <;> simp [shadow, cyl, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

variable {K K₁ : SpaceKnot} {b g φ : ℝ → ℝ} {N N' : ℝ → Space} {β s δ : ℝ}

section Tori

variable (h : IsConormalFrame K b g N N') (hφ : IsParameter K b φ K₁ β) (hs : 0 < s)
  {ψ : thickening tubeRegion → thickening phaseRegion}
  (hψ : ∀ m, tubeMap K₁ (N ∘ φ) (N' ∘ φ) s β δ (tubeBrane m) = phaseBrane K b g N N' (ψ m))
  {p : R3} {ρ θ : ℝ} (hρ : ρ ∈ Ioo 1 2) (hp : shadow p = ρ * Complex.exp (θ * Complex.I))
include h hφ hψ hρ hp

/-- The first torus, from the thickened annulus. -/
private theorem extendMap_tubePart_zero : extendMap ψ (tubePart 0 p) = discInverse (K 0 (φ (-θ)) +
    (δ * univUnitBall (p 2)) • N (φ (-θ)) + (δ * (2 * ρ - 3)) • N' (φ (-θ))) := by
  have h2 : shadow (tubePart 0 p) = (ρ / 4 : ℝ) * Complex.exp (θ * Complex.I) := by
    rw [tubePart_eq]
    simp [shadow_scale, hp]
    ring
  have h1 := eq_discInverse_of_tubeMap h hφ (injective_phaseBrane h) hψ
    (m := ⟨tubePart 0 p, isEmbeddingFamily_tubePart.mapsTo 0 (mem_of_polar hρ hp)⟩) h2
    ⟨by linarith [hρ.1], by linarith [hρ.2]⟩
  rw [← extendMap_apply] at h1
  refine h1.trans ?_
  simp [tubePart]
  ring_nf

include hs in
/-- The second torus, from the thickened annulus. -/
private theorem extendMap_tubePart_one : extendMap ψ (tubePart 1 p) = torusPoint (φ θ,
    ⟨δ * univUnitBall (p 2) / (s * g (φ θ)), δ * (2 * ρ - 3) / (s * g (φ θ))⟩) := by
  have h1 := eq_torusPoint_of_tubeMap h hφ hs (injective_phaseBrane h) hψ
    (m := ⟨tubePart 1 p, isEmbeddingFamily_tubePart.mapsTo 1 (mem_of_polar hρ hp)⟩) hp hρ
  rw [← extendMap_apply] at h1
  exact h1

end Tori

/-- The maps of the thickened annulus to the two parts of the threefold. -/
private def torusMap (ψ : thickening tubeRegion → thickening phaseRegion) (j : Fin 2) (p : R3) :
    R3 :=
  if j = 0 then discPoint (extendMap ψ (tubePart 0 p)) else extendMap ψ (tubePart 1 p)

section Link

variable (h : IsConormalFrame K b g N N') (hφ : IsParameter K b φ K₁ β) (hs : 0 < s) (hδ : 0 < δ)
  {closes' : C(Circle, OrientedFrameBundle (thickeningOrientation tubeRegion)) → Prop}
  {σ' : SymplecticForm 𝓘(ℝ, Fin 3 → ℂ) tube} {J' : EndoField (Fin 3 → ℂ) tube}
  {closes : C(Circle, OrientedFrameBundle (thickeningOrientation phaseRegion)) → Prop}
  {J : EndoField Phase Phase} {ψ : thickening tubeRegion → thickening phaseRegion}
  (hψ : IsOpenPart closes' σ' J' tubeBrane closes phase J (phaseBrane K b g N N')
    (tubeMap K₁ (N ∘ φ) (N' ∘ φ) s β δ) ψ)
include h hφ hψ

/-- The two tori factor through the two parts of the threefold. -/
private theorem eqOn_torusMap (j : Fin 2) : EqOn (extendMap ψ ∘ tubePart j)
    (phaseInclude j ∘ torusMap ψ j) (Homfly.thickening Annulus.region) := fun p hp => by
  obtain ⟨ρ, hρ, θ, hθ⟩ := exists_polar hp
  fin_cases j
  · have h1 := extendMap_tubePart_zero h hφ hψ.comm hρ hθ
    simp [phaseInclude, torusMap, h1, discPoint_discInverse]
  · simp [phaseInclude, torusMap]

include hs in
/-- The two parts of the threefold contain copies of the thickened annulus. -/
private theorem isEmbeddingFamily_torusMap (j : Fin 2) :
    IsEmbeddingFamily (fun _ : Fin 1 => Annulus.region) (![univ, Annulus.region] j)
      fun _ => torusMap ψ j := by
  have hT := (isEmbeddingFamily_extendMap hψ.contMDiff hψ.isEmbedding.injective
    hψ.preserves).comp isEmbeddingFamily_tubePart
  refine isEmbeddingFamily_phaseInclude.of_comp (F := fun _ => Annulus.region) hT
    (eqOn_torusMap h hφ hψ) j (fun p hp => ?_) fun p hp => ?_
  · obtain ⟨ρ, hρ, θ, hθ⟩ := exists_polar hp
    fin_cases j
    · refine (ContDiffAt.comp (g := discPoint) p (contDiffAt_discPoint ?_)
        (hT.contDiffAt 0 hp)).contDiffWithinAt
      rw [Function.comp_apply, extendMap_tubePart_zero h hφ hψ.comm hρ hθ]
      exact norm_shadow_discInverse_lt _
    · exact hT.contDiffOn 1 p hp
  · obtain ⟨ρ, hρ, θ, hθ⟩ := exists_polar hp
    fin_cases j
    · simp [Homfly.thickening]
    · change extendMap ψ (tubePart 1 p) ∈ _
      rw [extendMap_tubePart_one h hφ hs hψ.comm hρ hθ]
      exact (torusPoint _).2

include hs hδ in
/-- The second torus is run along the core of the ring. -/
private theorem mk_push_torusMap_one (D : ClosedLink Annulus.region) :
    Quot.mk (FramedCurves.Isotopic (IsSurfaceTangle Annulus.region ∅ ∅)) D =
      Quot.mk _ ((isEmbeddingFamily_torusMap h hφ hs hψ 1).push fun _ => D) := by
  have hid : IsEmbeddingFamily (fun _ : Fin 1 => Annulus.region) Annulus.region fun _ => id :=
    ⟨fun _ => contDiffOn_id, fun _ _ _ => Orientation.preservesAt_id _ _, fun _ _ _ _ _ _ h =>
      ⟨Subsingleton.elim _ _, h⟩, fun _ _ hp => hp⟩
  have hc : IsTubularFamily (coreLink 1 1 0) fun _ => id :=
    ⟨⟨hid.contDiffOn, hid.preservesAt, hid.eq_imp, fun _ _ _ => by simp [Homfly.thickening]⟩,
      fun i t => ⟨by simp [coreLink_toFun], 1, 0, one_pos, by simp [coreLink_framing]⟩⟩
  refine Eq.trans ?_ (hc.mk_push_eq_of_reparam hφ.contDiff hφ.add_period hφ.deriv_pos hid
    (isEmbeddingFamily_torusMap h hφ hs hψ 1) (fun _ t => ?_) fun _ => D)
  · refine IsSurfaceTangle.mk_eq_of_points_eq _ _ (Eq.symm ?_)
    refine ((hid.points_pushUnion fun _ => D.2).trans (iUnion_const _)).trans ?_
    rw [pushPoints_id, image_id]
  · have hg := (h.shift_pos (φ t)).2
    have h1 (x : ℝ) : torusMap ψ 1 (cyl (3 / 2, x) t) =
        cyl (3 / 2, δ * univUnitBall x / (s * g (φ t))) (φ t) := by
      refine (extendMap_tubePart_one h hφ hs hψ.comm
        (by norm_num) (shadow_cyl (3 / 2) x t)).trans ?_
      change cyl (1 + Real.sigmoid _, _) (φ t) = _
      rw [Braid.ClosedBraid.cyl_apply_two]
      norm_num
    have h2 : HasDerivAt (fun x => cyl (3 / 2, δ * univUnitBall x / (s * g (φ t))) (φ t))
        ((δ / (s * g (φ t))) • vertical) 0 := by
      refine hasDerivAt_of_coord fun k => ?_
      fin_cases k <;> simp [cyl, vertical]
      exacts [hasDerivAt_const _ _, hasDerivAt_const _ _, by
        simpa using (hasDerivAt_univUnitBall.const_mul δ).div_const (s * g (φ t))]
    refine ⟨(h1 0).trans (by simp [coreLink_toFun]), δ / (s * g (φ t)), 0, by positivity, ?_⟩
    rw [fderiv_vertical ((isEmbeddingFamily_torusMap h hφ hs hψ 1).differentiableAt 0
      (mem_thickening_core t)) h1 h2]
    simp [coreLink_framing]

include hs hδ in
/-- The first torus is run along the knot, backwards. -/
private theorem mk_push_torusMap_zero {L : Knot.FramedLink R3 1} (hL : ∀ t, L.toFun 0 t = K 0 (-t) ∧
      ∃ r c : ℝ, 0 < r ∧ L.framing 0 t = r • N (-t) + c • deriv (K 0) (-t))
    {E : Fin 1 → R3 → R3} (hE : IsTubularFamily L E) (D : ClosedLink Annulus.region) :
    Quot.mk (FramedCurves.Isotopic (IsSurfaceTangle univ ∅ ∅)) (hE.1.push fun _ => D) =
      Quot.mk _ ((isEmbeddingFamily_torusMap h hφ hs hψ 0).push fun _ => D) := by
  have hd (t : ℝ) : HasDerivAt (fun t => -φ (-t)) (deriv φ (-t)) t :=
    ((hφ.contDiff.differentiable (by simp) (-t)).hasDerivAt.scomp t
      (hasDerivAt_neg t)).neg.congr_deriv (by simp)
  refine hE.mk_push_eq_of_reparam (χ := fun t => -φ (-t)) (hφ.contDiff.comp contDiff_neg).neg
    (fun t => ?_) (fun t => (hd t).deriv ▸ hφ.deriv_pos (-t)) hE.1
    (isEmbeddingFamily_torusMap h hφ hs hψ 0) (fun i t => ?_) fun _ => D
  · have h1 := hφ.add_period (-t - 2 * Real.pi)
    rw [sub_add_cancel] at h1
    rw [neg_add', h1]
    ring
  · have h1 (x : ℝ) : torusMap ψ 0 (cyl (3 / 2, x) t) =
        K 0 (φ (-t)) + (δ * univUnitBall x) • N (φ (-t)) := by
      refine (congrArg discPoint (extendMap_tubePart_zero h hφ hψ.comm
        (by norm_num) (shadow_cyl (3 / 2) x t))).trans ?_
      rw [discPoint_discInverse, Braid.ClosedBraid.cyl_apply_two]
      norm_num
    have h2 : HasDerivAt (fun x : ℝ => K 0 (φ (-t)) + (δ * univUnitBall x) • N (φ (-t)))
        (δ • N (φ (-t))) 0 := by
      simpa using ((hasDerivAt_univUnitBall.const_mul δ).smul_const (N (φ (-t)))).const_add
        (K 0 (φ (-t)))
    obtain rfl := Subsingleton.elim 0 i
    obtain ⟨h3, r, c, hr, h4⟩ := hL (-φ (-t))
    have h5 : deriv (L.toFun 0) (-φ (-t)) = -deriv (K 0) (φ (-t)) := by
      rw [show L.toFun 0 = fun t => K 0 (-t) from funext fun t => (hL t).1, deriv_comp_neg, neg_neg]
    rw [neg_neg] at h3 h4
    refine ⟨(h1 0).trans (by simp [h3]), δ / r, δ * c / r, by positivity, ?_⟩
    rw [fderiv_vertical ((isEmbeddingFamily_torusMap h hφ hs hψ 0).differentiableAt 0
      (mem_thickening_core t)) h1 h2, h4, h5, smul_add, smul_smul, smul_smul, smul_neg,
      div_mul_cancel₀ _ hr.ne', mul_div_right_comm, add_neg_cancel_right]

include hs hδ in
/-- **The value of the boundary of a curve in the tube.** -/
theorem apply_eq_of_hasBraids {R : Type*} [CommRing R] {a : Fin 2 → Rˣ} {z : R}
    {P : ClosedLink (univ : Set ℂ) → R} (hP : IsSkeinValue (fun _ => ()) (fun _ => a 0) z P)
    (hP0 : P (ClosedLink.empty univ) = 1)
    {Φ : ClosedLink phaseRegion → ClosedSkein Annulus.region 1 (a 1)⁻¹ z}
    (hΦ : ∀ D₀ D₁ (L : ClosedLink phaseRegion),
      L.1.points = (pushUnion phaseInclude ![D₀.1, D₁.1]).points →
        Φ L = P D₀ • ClosedSkein.mk 1 (a 1)⁻¹ z D₁)
    {L₁ : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1} (hL₁ : ∀ t, L₁.toFun 0 t = K 0 (-t) ∧
      ∃ r c : ℝ, 0 < r ∧ L₁.framing 0 t = r • N (-t) + c • deriv (K 0) (-t))
    {E : Fin 1 → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hE : IsTubularFamily L₁ E)
    {k : ℕ} {H : BraidGroup k → R} (hH : ∀ β, ClosedSkein.pushMap hE.isEmbeddingFamily 1 (a 0)⁻¹ z
      (fun _ => Annulus.braidClosure 1 (a 0)⁻¹ z β) =
        H β • ClosedSkein.mk 1 (a 0)⁻¹ z (ClosedLink.empty univ))
    {w : ∀ m : thickening phaseRegion, TangentSpace (𝓡 3) m}
    (hw : ∀ m, w (ψ m) = mfderiv (𝓡 3) (𝓡 3) ψ m vertical) {u : BareMap (range tubeBrane)}
    (hus : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) ∞ u.toFun)
    {β₀ β₁ : BraidGroup k} (hu : HasBraids u β₀ β₁) {L : ClosedLink phaseRegion}
    (hL : IsBoundaryLink (phaseBrane K b g N N') w
      (tubeMap K₁ (N ∘ φ) (N' ∘ φ) s β δ ∘ u.toFun) L) :
    Φ L = H β₀ • Annulus.braidClosure 1 (a 1)⁻¹ z β₁ := by
  obtain ⟨-, -, D, L', h0, h1, h2, h3⟩ := hu
  have hψ' := isEmbeddingFamily_extendMap hψ.contMDiff hψ.isEmbedding.injective hψ.preserves
  have hm := isEmbeddingFamily_torusMap h hφ hs hψ
  have hi := (isLagrangianEmbedding_phaseBrane h).1
  have h4 := points_eq_of_isBoundaryLink (hi.1.contMDiff.mdifferentiable (by simp))
    hi.1.isEmbedding.injective hi.1.injective_mfderiv hψ.contMDiff hψ.isEmbedding.injective
    hψ.preserves hψ.comm hw ((hψ.isLocalDiffeomorph.contMDiff.comp hus).mdifferentiable (by simp))
    h3 hL
  rw [h2, hψ'.image_points_pushUnion isEmbeddingFamily_tubePart] at h4
  have h5 := isEmbeddingFamily_phaseInclude.points_eq_of_comp
    (hψ'.comp isEmbeddingFamily_tubePart) (eqOn_torusMap h hφ hψ) hm D
  have h6 : (fun i => ((hm i).push fun _ => D i).1) =
      ![((hm 0).push fun _ => D 0).1, ((hm 1).push fun _ => D 1).1] :=
    funext fun i => by fin_cases i <;> rfl
  rw [h6] at h5
  rw [hΦ ((hm 0).push fun _ => D 0) ((hm 1).push fun _ => D 1) L (h4.trans h5.symm)]
  obtain ⟨f, hf⟩ := hP.exists_linearMap
  congr 1
  · have h7 := congrArg f (hH β₀)
    rw [map_smul, hf, hP0, smul_eq_mul, mul_one, Annulus.braidClosure, ← h0] at h7
    rw [← h7]
    refine (congrArg (Quot.lift P hP.isotopic)
      (mk_push_torusMap_zero h hφ hs hδ hψ hL₁ hE (D 0))).symm.trans ?_
    exact (hf _).symm.trans (congrArg f (ClosedSkein.pushMap_mk hE.1 1 _ z fun _ => D 0).symm)
  · rw [Annulus.braidClosure, ← h1, mk_push_torusMap_one h hφ hs hδ hψ]
    rfl

end Link

end BareCurves
