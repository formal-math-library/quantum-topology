/-
The surgery gluing of a tube read in space and a directed tube of the result of surgery.
-/
import Canon.Bridge.Proofs.CGP.PresentationGluing
import Canon.Bridge.Proofs.CGP.Torsion.Phase.Reading
import Canon.Bridge.Proofs.Surgery.Sphere
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Manifold3.OrientedSurgeryLink
import Canon.Lemmas.Manifold3.SurgeryMap
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.PositiveGluing

/-!
# Directed tubes as new solid tori of surgery gluings

The tube that parametrizes the new solid tori of a surgery, directed by the positive meridians,
gives with a reading of the old tube in space a surgery gluing in the other part of the library, all tubes
of which respect the orientation of space.

## Main definitions

* `Knot.Tube.SpaceReading.solidTubes`: the new solid tori of period one.

## Main results

* `Knot.Tube.SpaceReading.exists_isSurgeryGluing`
* `Knot.Tube.SpaceReading.tubeSign_eq_one`
-/

noncomputable section

open scoped Manifold ContDiff Real Topology ComplexConjugate
open Set Function Metric Manifold3.IsChargeStructure

namespace Knot.Tube.SpaceReading

variable {n : ℕ} {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {T : Tube L}
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- The change of coordinates on a new solid torus: period one, the discs reflected and turned
`s` times backwards along it. -/
def flipChange (s : ℤ) (p : ℝ × ℂ) : ℝ × ℂ :=
  (2 * π * p.1, Complex.exp (((-(2 * π * s * p.1) : ℝ) : ℂ) * Complex.I) * conj p.2)

/-- Its inverse. -/
private def flipBack (s : ℤ) (p : ℝ × ℂ) : ℝ × ℂ :=
  ((2 * π)⁻¹ * p.1, Complex.exp (((-(s * p.1) : ℝ) : ℂ) * Complex.I) * conj p.2)

private theorem contDiff_flip {c : ℝ → ℝ} {d : ℝ → ℝ} (hc : ContDiff ℝ ∞ c) (hd : ContDiff ℝ ∞ d) :
    ContDiff ℝ ∞ fun p : ℝ × ℂ =>
      (c p.1, Complex.exp ((d p.1 : ℂ) * Complex.I) * conj p.2) :=
  (hc.comp contDiff_fst).prodMk ((((Complex.ofRealCLM.contDiff.comp (hd.comp contDiff_fst)).mul
    contDiff_const).cexp).mul (Complex.conjCLE.contDiff.comp contDiff_snd))

/-- The change of coordinates is a diffeomorphism. -/
theorem isLocalDiffeomorphAt_flipChange (s : ℤ) (p : ℝ × ℂ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ (flipChange s) p := by
  have hπ : (2 * π) ≠ 0 := by positivity
  have hconj : ∀ a : ℝ, conj (Complex.exp ((a : ℂ) * Complex.I)) =
      Complex.exp (((-a : ℝ) : ℂ) * Complex.I) := fun a => by
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring_nf
  have hone : ∀ a b : ℝ, a + b = 0 → Complex.exp ((a : ℂ) * Complex.I) *
      Complex.exp ((b : ℂ) * Complex.I) = 1 := fun a b h => by
    rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, h]
    simp
  have h1 : ∀ q, flipBack s (flipChange s q) = q := fun q => by
    refine Prod.ext ?_ ?_
    · show (2 * π)⁻¹ * (2 * π * q.1) = q.1
      rw [inv_mul_cancel_left₀ hπ]
    · show Complex.exp _ * conj (Complex.exp _ * conj q.2) = q.2
      rw [map_mul, hconj, Complex.conj_conj, ← mul_assoc, hone _ _ (by simp only [flipChange]; ring),
        one_mul]
  have h2 : ∀ q, flipChange s (flipBack s q) = q := fun q => by
    refine Prod.ext ?_ ?_
    · show 2 * π * ((2 * π)⁻¹ * q.1) = q.1
      rw [mul_inv_cancel_left₀ hπ]
    · show Complex.exp _ * conj (Complex.exp _ * conj q.2) = q.2
      rw [map_mul, hconj, Complex.conj_conj, ← mul_assoc,
        hone _ _ (by simp only [flipBack]; field_simp; ring), one_mul]
  have hA : ContDiff ℝ ∞ (flipChange s) :=
    contDiff_flip (c := fun t => 2 * π * t) (d := fun t => -(2 * π * s * t)) (by fun_prop)
      (by fun_prop)
  have hB : ContDiff ℝ ∞ (flipBack s) :=
    contDiff_flip (c := fun t => (2 * π)⁻¹ * t) (d := fun t => -(s * t)) (by fun_prop)
      (by fun_prop)
  let Φ : (ℝ × ℂ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℂ), 𝓘(ℝ, ℝ × ℂ)⟯ (ℝ × ℂ) :=
    { toFun := flipChange s
      invFun := flipBack s
      left_inv := h1
      right_inv := h2
      contMDiff_toFun := hA.contMDiff
      contMDiff_invFun := hB.contMDiff }
  exact Φ.isLocalDiffeomorph p

variable (S : T.SpaceReading) {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
  {K : Link (𝓡 3) M n}

/-- The new solid tori of period one of a directed tube. -/
def solidTubes (T' : Tube K) (s : Fin n → ℤ) (i : Fin S.link.numComponents) (p : ℝ × ℂ) : M :=
  T'.compress (S.index.symm i) (flipChange (s (S.index.symm i)) p)

omit [IsManifold (𝓡 3) ∞ M] in
theorem solidTubes_apply (T' : Tube K) (s : Fin n → ℤ) (j : Fin n) (t : ℝ) (z : ℂ) :
    S.solidTubes T' s (S.index j) (t, z) = T' j (2 * π * t,
      Complex.exp (((-(2 * π * s j * t) : ℝ) : ℂ) * Complex.I) * conj (compressDisc z)) := by
  rw [solidTubes, Equiv.symm_apply_apply, flipChange, compress_apply]
  refine congrArg (fun w => T' j (2 * π * t, w)) ?_
  simp only [compressDisc_apply, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
    Complex.norm_conj, map_mul, Complex.conj_ofReal]
  ring

omit [IsManifold (𝓡 3) ∞ M] in
/-- The gluing in space: the point with the angles exchanged. -/
theorem gluing_eq {T' : Tube K} {s : Fin n → ℤ}
    (hs : ∀ (j : Fin n) (t a θ : ℝ), T' j (t, Complex.exp ((a : ℂ) + (θ : ℂ) * Complex.I)) =
      φ (T j (-θ - (s j : ℝ) * t, Complex.exp ((a : ℂ) + (t : ℂ) * Complex.I))))
    (j : Fin n) (t u : ℝ) {r : ℝ} (hr : 0 < r) :
    S.solidTubes T' s (S.index j) (t, r * Canon.unitPoint u) =
      φ (S.toDiffeo.symm (Canon.toSphereThree (S.tube (S.index j) (u, r * Canon.unitPoint t)))) := by
  have hexp : ∀ v, Canon.unitPoint v = Complex.exp (((2 * π * v : ℝ) : ℂ) * Complex.I) :=
    fun v => Circle.coe_exp _
  have hn : ∀ v, ‖Canon.unitPoint v‖ = 1 := fun v => Circle.norm_coe _
  have hR : 0 < compressRadius r := by
    have h := compressRadius_strictMono (mem_Ici.2 le_rfl) (mem_Ici.2 hr.le) hr
    rwa [show compressRadius 0 = 0 by simp [compressRadius]] at h
  rw [solidTubes_apply, Knot.toSphereThree_eq_stereoInv, S.stereoInv_tube,
    Diffeomorph.symm_apply_apply, compressDisc_mul (hn _) hr.le, compressDisc_mul (hn _) hr.le]
  convert hs j (2 * π * t) (Real.log (compressRadius r)) (-(2 * π * u) - 2 * π * s j * t) using 3
  · rw [map_mul, Complex.conj_ofReal, hexp u, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
      Complex.conj_I, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hR, mul_left_comm,
      ← Complex.exp_add]
    push_cast
    ring_nf
  · refine Prod.ext (by simp only; ring) ?_
    show (compressRadius r : ℂ) * Canon.unitPoint t = _
    rw [hexp t, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hR]

include S in
/-- **A directed tube of the result of surgery gives a surgery gluing in space.** -/
theorem exists_isSurgeryGluing {o : Manifold.Orientation (𝓡 3) M}
    (hφ : Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) T 0 1 o φ) {T' : Tube K}
    (hT' : IsDirectedTube T φ T') :
    ∃ s : Fin n → ℤ,
      (∀ (j : Fin n) (t a θ : ℝ), T' j (t, Complex.exp ((a : ℂ) + (θ : ℂ) * Complex.I)) =
        φ (T j (-θ - (s j : ℝ) * t, Complex.exp ((a : ℂ) + (t : ℂ) * Complex.I)))) ∧
      S.link.toLink.IsSurgeryGluing o.toOther S.tube (φ ∘ S.toDiffeo.symm)
        (S.solidTubes T' s) := by
  obtain ⟨hT2, -, h, r, s₀, hemb, hsm, ⟨oU, hoU, hoU'⟩, hhs, hho, hcov, hdet, hglue, -, hcore⟩ :=
    id hφ
  obtain ⟨s, hs⟩ := id hT'
  have hr : ∀ i, r i = -1 := fun i => by
    have := hdet i
    simp only [Pi.zero_apply, Pi.one_apply, mul_zero, one_mul, zero_sub] at this
    omega
  -- the directed tube is the solid tori of the surgery, reparametrized
  have hT'h : ∀ (j : Fin n) (t : ℝ) (w : ℂ), T' j (t, w) =
      h j (-t, Complex.exp ((((s₀ j - s j) * t : ℝ) : ℂ) * Complex.I) * conj w) := by
    intro j t
    refine congrFun (Continuous.ext_on (dense_compl_singleton (0 : ℂ))
      ((T'.contMDiff_self j).continuous.comp (by fun_prop))
      ((hhs j).continuous.comp (by fun_prop)) fun w (hw : w ≠ 0) => ?_)
    obtain ⟨a, θ, rfl⟩ : ∃ a θ : ℝ, w = Complex.exp ((a : ℂ) + (θ : ℂ) * Complex.I) :=
      ⟨Real.log ‖w‖, Complex.arg w, by
        rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.2 hw),
          Complex.norm_mul_exp_arg_mul_I]⟩
    show T' j (t, _) = h j (-t, _)
    rw [hs]
    have hy : T j (-θ - (s j : ℝ) * t, Complex.exp ((a : ℂ) + (t : ℂ) * Complex.I)) ∈
        L.complement := by
      rw [L.mem_complement]
      intro i b e
      rw [← T.core i b] at e
      exact Complex.exp_ne_zero _ (T.injective e).2.1.symm
    refine (hglue j ⟨_, hy⟩ (-t) a (-θ + (s₀ j - s j) * t) ?_).trans ?_
    · simp only [Pi.zero_apply, Pi.one_apply, hr, Int.cast_one, Int.cast_zero, Int.cast_neg,
        one_mul, zero_mul, zero_add]
      refine congrArg₂ (fun a w => T j (a, w)) (by ring) ?_
      push_cast
      ring_nf
    · refine congrArg (fun w => h j (-t, w)) ?_
      rw [← Complex.exp_conj, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
        Complex.conj_I, ← Complex.exp_add]
      push_cast
      ring_nf
  have hcore' : ∀ (j : Fin n) (t : ℝ), T' j (t, 0) = h j (-t, 0) := fun j t => by
    rw [hT'h, map_zero, mul_zero]
  have : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := ⟨spherePole⟩
  have hbij : ∀ q ∈ L.complement, Bijective (mfderiv (𝓡 3) (𝓡 3) φ q) := fun q hq =>
    Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt
      (Manifold.Orientation.PreservesAt.of_comp_right (j := (Subtype.val : L.complement → _))
        (hoU ⟨q, hq⟩) (hoU' ⟨q, hq⟩)
        (((contMDiffAt_subtype_iff (U := L.complement) (x := ⟨q, hq⟩)).1
          (hsm _)).mdifferentiableAt (by simp))
        ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)))
  have hat : ∀ q ∈ L.complement, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ φ q := fun q hq =>
    Canon.isLocalDiffeomorphAt_of_injOn L.complement.isOpen
      (fun y hy => ((contMDiffAt_subtype_iff (U := L.complement) (x := ⟨y, hy⟩)).1
        (hsm _)).contMDiffWithinAt) hφ.injOn hbij hq
  have hpres : ∀ q ∈ L.complement,
      (Manifold.sphereOrientation 3).PreservesAt o φ q := fun q hq =>
    Manifold.Orientation.PreservesAt.of_comp_right (j := (Subtype.val : L.complement → _))
      (hoU ⟨q, hq⟩) (hoU' ⟨q, hq⟩) ((hat q hq).mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
  -- the link in space is the preimage of the link
  have hcurve : ∀ (j : Fin n) (t : ℝ),
      Canon.toSphereThree (S.link.curve (S.index j) t) = S.toDiffeo (L j (2 * π * t)) := by
    intro j t
    rw [Knot.toSphereThree_eq_stereoInv, ← S.hasTubeFramings.1.core, S.stereoInv_tube,
      compressDisc_zero, T.core]
  have hout : ∀ q, q ∉ S.link.toLink.sphereImage → S.toDiffeo.symm q ∈ L.complement :=
    fun q hq => (L.mem_complement _).2 fun j b e => hq ⟨S.link.curve (S.index j) ((2 * π)⁻¹ * b),
      mem_iUnion.2 ⟨S.index j, (2 * π)⁻¹ * b, rfl⟩, by
        rw [hcurve, mul_inv_cancel_left₀ (by positivity), e, Diffeomorph.apply_symm_apply]⟩
  have hin : ∀ y ∈ L.complement, S.toDiffeo y ∉ S.link.toLink.sphereImage := by
    rintro y hy ⟨x, hx, e⟩
    obtain ⟨i, b, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨j, rfl⟩ := S.index.surjective i
    exact (L.mem_complement _).1 hy j (2 * π * b) (S.toDiffeo.injective ((hcurve j b).symm.trans e))
  refine ⟨s, hs,
    { tubes := S.hasTubeFramings.1
      exterior_localDiffeomorph := fun q hq =>
        (S.toDiffeo.symm.isLocalDiffeomorph q).comp (hg := hat _ (hout q hq))
      exterior_injective := fun q hq q' hq' e => S.toDiffeo.symm.injective
        (hφ.injOn (hout q hq) (hout q' hq') e)
      exterior_oriented := fun x hx => ?_
      solid_localDiffeomorph := fun i p => (isLocalDiffeomorphAt_flipChange _ p).comp
        (hg := T'.compress.isLocalDiffeomorphAt_apply _ _)
      solid_periodic := fun i t z => ?_
      gluing := fun i t u ρ hρ => ?_
      core_eq_imp := fun i i' a b e => ?_
      core_notMem := fun i t => ?_
      cover := fun x => ?_ }⟩
  · have hq : stereoInv x ∉ S.link.toLink.sphereImage := fun hm => hx <| by
      rw [← Knot.toSphereThree_eq_stereoInv] at hm
      exact Canon.toSphereThree_injective.mem_set_image.1 hm
    refine o.isPositiveFrame_of_preservesAt_stereoInv
      (((hat _ (hout _ hq)).mdifferentiableAt (by simp)).comp _
        ((S.toDiffeo.symm.contMDiff).mdifferentiableAt (by simp))) ?_
    refine (hpres _ (hout _ hq)).comp ?_ ((hat _ (hout _ hq)).mdifferentiableAt (by simp))
      ((S.toDiffeo.symm.contMDiff).mdifferentiableAt (by simp))
    have h1 : (Manifold.sphereOrientation 3).PreservesAt (Manifold.sphereOrientation 3)
        (S.toDiffeo.symm ∘ S.toDiffeo) (S.toDiffeo.symm (stereoInv x)) := by
      rw [show S.toDiffeo.symm ∘ S.toDiffeo = id from funext S.toDiffeo.symm_apply_apply]
      exact Manifold.Orientation.preservesAt_id _ _
    have h2 := Manifold.Orientation.PreservesAt.of_comp_right (S.preserves _) h1
      (S.toDiffeo.symm.contMDiff.mdifferentiableAt (by simp))
      (S.toDiffeo.contMDiff.mdifferentiableAt (by simp))
    rwa [Diffeomorph.apply_symm_apply] at h2
  · obtain ⟨j, rfl⟩ := S.index.surjective i
    rw [solidTubes_apply, solidTubes_apply]
    have e : Complex.exp (((-(2 * π * s j * (t + 1)) : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((-(2 * π * s j * t) : ℝ) : ℂ) * Complex.I) :=
      Complex.exp_eq_exp_iff_exists_int.2 ⟨-s j, by push_cast; ring⟩
    rw [e, mul_add, mul_one]
    exact T'.periodic _ _ _
  · obtain ⟨j, rfl⟩ := S.index.surjective i
    exact S.gluing_eq hs j t u hρ
  · obtain ⟨j, rfl⟩ := S.index.surjective i
    obtain ⟨j', rfl⟩ := S.index.surjective i'
    simp only [solidTubes_apply, compressDisc_zero, map_zero, mul_zero] at e
    obtain ⟨rfl, -, m, hm⟩ := T'.injective e
    refine ⟨rfl, -m, mul_left_cancel₀ (show (2 * π) ≠ 0 by positivity) ?_⟩
    push_cast
    linear_combination -hm
  · obtain ⟨j, rfl⟩ := S.index.surjective i
    rw [solidTubes_apply, compressDisc_zero, map_zero, mul_zero, hcore']
    rintro ⟨q, hq, e⟩
    exact hcore j _ ⟨⟨_, hout q hq⟩, e⟩
  · rcases (hcov.symm ▸ mem_univ x : x ∈ _ ∪ _) with ⟨⟨y, hy⟩, rfl⟩ | hx
    · exact Or.inl ⟨S.toDiffeo y, hin y hy, congrArg φ (S.toDiffeo.symm_apply_apply y)⟩
    · obtain ⟨j, ⟨a, z⟩, rfl⟩ := mem_iUnion.1 hx
      by_cases hz : z = 0
      · subst hz
        refine Or.inr ⟨S.index j, -(2 * π)⁻¹ * a, ?_⟩
        rw [solidTubes_apply, compressDisc_zero, map_zero, mul_zero, hcore']
        congr 2
        field_simp
      · obtain ⟨y, -, -, hy, -, -⟩ :=
          Manifold3.SurgeryData.exists_tube_eq hglue j (x := (a, z)) hz
        exact Or.inl ⟨S.toDiffeo y, hin y.1 y.2,
          (congrArg φ (S.toDiffeo.symm_apply_apply _)).trans hy.symm⟩

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- The tubes in space of a tube that respects orientation respect the orientation of space. -/
theorem tubeSign_eq_one (hT : T.PreservesOrientation (Manifold.sphereOrientation 3))
    (i : Fin S.link.numComponents) : Canon.tubeSign (S.tube i) = 1 := by
  obtain ⟨j, rfl⟩ := S.index.surjective i
  let A : ℝ × ℂ → ℝ × ℂ := fun p => (2 * π * p.1, compressDisc p.2)
  let D : ℝ × ℂ →L[ℝ] ℝ × ℂ := ((2 * π) • ContinuousLinearMap.fst ℝ ℝ ℂ).prod
    (compressScale • ContinuousLinearMap.snd ℝ ℝ ℂ)
  have hc : HasFDerivAt compressDisc (compressScale • ContinuousLinearMap.id ℝ ℂ) 0 := by
    rw [show compressDisc = fun z : ℂ =>
      (compressScale / √(1 + 64 / 3 * ‖z‖ ^ 2)) • z from
      funext fun z => by rw [compressDisc_apply, Complex.real_smul]]
    have hd : DifferentiableAt ℝ
        (fun z : ℂ => compressScale / √(1 + 64 / 3 * ‖z‖ ^ 2)) 0 :=
      ((((differentiableAt_id.norm_sq ℝ).const_mul _).const_add 1).sqrt (by simp)).inv (by simp)
        |>.const_mul compressScale
    exact (hd.hasFDerivAt.fun_smul (hasFDerivAt_id (0 : ℂ))).congr_fderiv (by ext z ; simp)
  have hA : HasFDerivAt A D (0 : ℝ × ℂ) :=
    (((hasFDerivAt_fst (p := (0 : ℝ × ℂ))).const_mul (2 * π)).prodMk
      (HasFDerivAt.comp (g := compressDisc) (f := Prod.snd) (0 : ℝ × ℂ) hc hasFDerivAt_snd)).congr_fderiv (by ext p <;> simp [D])
  let w := Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex
  have hAo : w.PreservesAt w A 0 := by
    refine Manifold.Orientation.preservesAt_of_basis_det_pos (n := 3)
      Manifold3.finrank_real_prod_complex Manifold3.finrank_real_prod_complex
      Manifold3.realComplexBasis Manifold3.realComplexBasis Manifold3.stdOrientationRealComplex_eq
      Manifold3.stdOrientationRealComplex_eq ?_
    have hcol : (fun k => mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) A 0 (Manifold3.realComplexBasis k)) =
        fun k => (![2 * π, compressScale, compressScale] k) • Manifold3.realComplexBasis k := by
      funext k
      rw [mfderiv_eq_fderiv, hA.fderiv]
      show ((2 * π) * (Manifold3.realComplexBasis k).1,
        compressScale • (Manifold3.realComplexBasis k).2) = _
      fin_cases k <;> simp [Manifold3.realComplexBasis_zero, Manifold3.realComplexBasis_one,
        Manifold3.realComplexBasis_two, Complex.real_smul]
    refine (congrArg Manifold3.realComplexBasis.det hcol).trans_gt ?_
    rw [AlternatingMap.map_smul_univ, Module.Basis.det_self, Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, smul_eq_mul, mul_one]
    have := compressScale_pos
    positivity
  have h2 : w.PreservesAt (Manifold.sphereOrientation 3) (stereoInv ∘ S.tube (S.index j)) 0 := by
    rw [show stereoInv ∘ S.tube (S.index j) = S.toDiffeo ∘ (T j ∘ A) from
      funext fun p => S.stereoInv_tube j p.1 p.2]
    have hTd : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T j) (A 0) :=
      (T.contMDiff_self j).mdifferentiableAt (by simp)
    exact (S.preserves _).comp ((hT j _).comp hAo hTd hA.differentiableAt.mdifferentiableAt)
      (S.toDiffeo.contMDiff.mdifferentiableAt (by simp))
      (hTd.comp _ hA.differentiableAt.mdifferentiableAt)
  have hτd : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (S.tube (S.index j)) 0 :=
    ((S.hasTubeFramings.1.smooth _).differentiable (by simp) _).mdifferentiableAt
  have h3 : w.PreservesAt (Manifold.Orientation.euclidean 3) (S.tube (S.index j)) 0 := by
    rcases Manifold.Orientation.preservesAt_or_neg w (Manifold.Orientation.euclidean 3)
      (f := S.tube (S.index j)) (x := 0) (by
        rw [mfderiv_eq_fderiv]; exact S.hasTubeFramings.1.deriv_bijective _ _) with h | h
    · exact h
    · exact absurd ((Manifold.Orientation.PreservesAt.neg_neg (preserves_stereoInv _)).comp h
        (contMDiff_stereoInv.mdifferentiableAt (by simp)) hτd) h2.not_neg
  have hstd : Canon.SolidTorus.coverOrientation = Manifold3.stdOrientationRealComplex := by
    rw [Manifold3.stdOrientationRealComplex_eq, Canon.SolidTorus.coverOrientation]
    congr 2
    apply Module.Basis.eq_of_apply_eq
    intro k
    fin_cases k
    · simp [Canon.SolidTorus.coverBasis, Manifold3.realComplexBasis_zero, Complex.ext_iff]
    · simp [Canon.SolidTorus.coverBasis, Manifold3.realComplexBasis_one, Complex.ext_iff]
    · simp [Canon.SolidTorus.coverBasis, Manifold3.realComplexBasis_two, Complex.ext_iff]
  have h4 : Canon.PreservesOrientationAt Canon.SolidTorus.coverManifoldOrientation
      (Canon.standardOrientation 3) (S.tube (S.index j)) 0 := by
    rw [← Manifold.Orientation.toOther_euclidean, Canon.SolidTorus.coverManifoldOrientation, hstd]
    exact (Manifold.Orientation.preservesAt_iff_other _ _ _ _).1 h3
  rcases S.hasTubeFramings.1.preservesOrientationAt_of_tubeSign (S.index j) with h | h
  · exact h.1
  · exact absurd (h.2 0) h4.not_neg

end Knot.Tube.SpaceReading
