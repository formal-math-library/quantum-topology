/-
A tube of a knot of the 3-sphere serves every knot with the same image.
-/
import Canon.Lemmas.Knot.OrientedImage
import Canon.Lemmas.Knot.SphereConcordanceSurface
import Canon.Lemmas.Knot.TubeFlipOrientation

/-!
# Tubes and parametrisations of a knot

Two knots of the 3-sphere with one image differ by a change of parameter of degree `1` or `-1`.
Composing the circle coordinate of a tube with it, and reflecting the disc coordinate when the
degree is `-1`, turns an orientation preserving tube of the one into one of the other.

## Main results

* `FarFloer.LensSpace.exists_preservesOrientation_of_carrier_eq`: the tube of the other knot.
-/

open Set Function Knot
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.LensSpace

variable {L K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {o : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}

/-- A tube composed with an increasing change of the circle parameter is an orientation
preserving tube of the reparametrised knot. -/
theorem exists_preservesOrientation_comp (T : Tube L) (hT : T.PreservesOrientation o) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hpos : ∀ t, 0 < deriv φ t)
    (hper : ∀ t, φ (t + 2 * Real.pi) = φ t + 2 * Real.pi) (h : ∀ t, K 0 t = L 0 (φ t)) :
    ∃ T' : Tube K, T'.PreservesOrientation o ∧ ∀ t w, T' 0 (t, w) = T 0 (φ t, w) := by
  set Φ : ℝ × ℂ → ℝ × ℂ := fun p => (φ p.1, p.2) with hΦ
  have hΦs : ContDiff ℝ ∞ Φ := (hφ.comp contDiff_fst).prodMk contDiff_snd
  have hΦd : ∀ p : ℝ × ℂ, HasFDerivAt Φ
      ((deriv φ p.1 • ContinuousLinearMap.fst ℝ ℝ ℂ).prod (ContinuousLinearMap.snd ℝ ℝ ℂ)) p :=
    fun p => (((hφ.differentiable (by simp)) p.1).hasDerivAt.comp_hasFDerivAt p
      hasFDerivAt_fst).prodMk hasFDerivAt_snd
  have hsm : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (T i ∘ Φ) := fun i =>
    (T.contMDiff_self i).comp hΦs.contMDiff
  have hinj : ∀ i p, Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i ∘ Φ) p) := fun i p => by
    rw [((T.contMDiff_self i _).mdifferentiableAt (by simp) |>.hasMFDerivAt.comp p
      (hΦd p).hasMFDerivAt).mfderiv]
    refine (T.mfderiv_self_injective i _).comp fun v w e => ?_
    have h1 : deriv φ p.1 * v.1 = deriv φ p.1 * w.1 := congrArg Prod.fst e
    exact Prod.ext (mul_left_cancel₀ (hpos p.1).ne' h1) (congrArg Prod.snd e :)
  have hint : ∀ (t : ℝ) (m : ℤ), φ (t + m * (2 * Real.pi)) = φ t + m * (2 * Real.pi) := fun t m =>
    Link.add_int_mul_two_pi_of_add_two_pi hper t m
  let T' : Tube K :=
    { toFun := fun i => T i ∘ Φ
      contMDiff' := fun i => by
        rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
        exact hsm i
      periodic' := fun i t w => by
        show T i (φ (t + 2 * Real.pi), w) = T i (φ t, w)
        rw [hper]
        exact T.periodic i _ _
      mfderiv_injective' := fun i p => by
        rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
        exact hinj i p
      injective' := fun i j s t w w' e => by
        obtain ⟨hij, hw, m, hm⟩ := T.injective (show T i (φ s, w) = T j (φ t, w') from e)
        refine ⟨hij, hw, m, ?_⟩
        have := (strictMono_of_deriv_pos hpos).injective
          (show φ s = φ (t + m * (2 * Real.pi)) by rw [hint]; linarith)
        linarith
      core' := fun i t => by
        obtain rfl := Subsingleton.elim i 0
        rw [h]
        exact T.core 0 _ }
  refine ⟨T', fun i p => ?_, fun t w => rfl⟩
  refine (hT i (Φ p)).comp ?_ ((T.contMDiff_self i _).mdifferentiableAt (by simp))
    (hΦd p).differentiableAt.mdifferentiableAt
  refine (Manifold.exists_linearEquiv_mfderiv_map_eq_iff _ p _ _).2 (Or.inl ⟨?_, rfl⟩)
  rw [(hΦd p).fderiv, Manifold3.det_eq_det_matrix, Matrix.det_fin_three]
  simp [Manifold3.realComplexBasis_zero, Manifold3.realComplexBasis_one,
    Manifold3.realComplexBasis_two, Manifold3.realComplexBasis_repr_zero,
    Manifold3.realComplexBasis_repr_one, Manifold3.realComplexBasis_repr_two, hpos p.1]

/-- **A tube serves every knot with the same image**, after a change of the circle coordinate
and, if the knot runs the other way, a reflection of the disc coordinate. -/
theorem exists_preservesOrientation_of_carrier_eq (T : Tube L) (hT : T.PreservesOrientation o)
    (hc : L.carrier = K.carrier) :
    ∃ T' : Tube K, T'.PreservesOrientation o ∧
      ((∀ t w, ∃ s, T' 0 (t, w) = T 0 (s, w)) ∨
        ∀ t w, ∃ s, T' 0 (t, w) = T 0 (s, (starRingEnd ℂ) w)) := by
  have hrange : ∀ M : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      range (M.coeSphere 0) = Subtype.val '' M.carrier := fun M => by
    rw [← M.carrier_coeSphere]
    simp only [Link.carrier, iUnion, iSup_unique]
    rfl
  have hsm : ∀ M : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      ContDiff ℝ ∞ (M.coeSphere 0) := fun M => contMDiff_iff_contDiff.1 (M.coeSphere.contMDiff 0)
  have hne : ∀ (M : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (t : ℝ),
      deriv (M.coeSphere 0) t ≠ 0 := fun M t h0 => M.coeSphere.mfderiv_ne_zero 0 t <| by
    rw [mfderiv_eq_fderiv]
    exact ContinuousLinearMap.ext_ring (fderiv_apply_one_eq_deriv.trans h0)
  have hinj : ∀ M : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1, ∀ s t,
      M.coeSphere 0 s = M.coeSphere 0 t → ∃ k : ℤ, s - t = k * (2 * Real.pi) :=
    fun M s t e => (M.coeSphere.injective e).2
  -- knots with one direction at one point
  have key : ∀ (L' : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (T₁ : Tube L'),
      T₁.PreservesOrientation o → L'.carrier = K.carrier →
      (∃ t, K 0 0 = L' 0 t ∧ ∃ c : ℝ, 0 < c ∧
        deriv (K.coeSphere 0) 0 = c • deriv (L'.coeSphere 0) t) →
      ∃ T' : Tube K, T'.PreservesOrientation o ∧ ∀ t w, ∃ s, T' 0 (t, w) = T₁ 0 (s, w) := by
    rintro L' T₁ hT₁ hc' ⟨t₁, he, hd⟩
    obtain ⟨φ, hφ, hpos, hper, hφK⟩ := Link.exists_reparam_of_range_subset (hsm L')
      (L'.coeSphere.periodic 0) (hne L') (hinj L') (hsm K) (K.coeSphere.periodic 0) (hne K)
      (hinj K) (by rw [hrange, hrange, hc'])
      ⟨0, t₁, congrArg Subtype.val he, hd⟩
    obtain ⟨T', hT', hT'e⟩ := exists_preservesOrientation_comp T₁ hT₁ hφ hpos hper
      (K := K) fun t => Subtype.ext (hφK t)
    exact ⟨T', hT', fun t w => ⟨φ t, hT'e t w⟩⟩
  obtain ⟨φ, hφ, hφK⟩ := Link.exists_contDiff_lift_of_range_subset (hsm L)
    (L.coeSphere.periodic 0) (hne L) (hinj L) (hsm K) (by rw [hrange, hrange, hc])
  have hd : deriv (K.coeSphere 0) 0 = deriv φ 0 • deriv (L.coeSphere 0) (φ 0) := by
    rw [show K.coeSphere 0 = L.coeSphere 0 ∘ φ from funext hφK]
    exact (((hsm L).differentiable (by simp) _).hasDerivAt.scomp 0
      (hφ.differentiable (by simp) 0).hasDerivAt).deriv
  rcases lt_trichotomy (deriv φ 0) 0 with hlt | h0 | hgt
  · obtain ⟨T', hT', he⟩ := key L.reverse T.rev hT.rev (by rw [Link.carrier_reverse, hc])
      ⟨-φ 0, Subtype.ext (by
        show K.coeSphere 0 0 = L.coeSphere 0 (- -φ 0)
        rw [neg_neg, hφK 0]), -deriv φ 0, neg_pos.2 hlt, by
        rw [Link.deriv_coeSphere_reverse, neg_neg, hd, smul_neg, neg_smul, neg_neg]⟩
    refine ⟨T', hT', Or.inr fun t w => ?_⟩
    obtain ⟨s, hs⟩ := he t w
    exact ⟨-s, hs.trans (T.rev_apply 0 s w)⟩
  · exact absurd (by rw [hd, h0, zero_smul]) (hne K 0)
  · obtain ⟨T', hT', he⟩ := key L T hT hc ⟨φ 0, Subtype.ext (hφK 0), deriv φ 0, hgt, hd⟩
    exact ⟨T', hT', Or.inl he⟩

end FarFloer.LensSpace

end
