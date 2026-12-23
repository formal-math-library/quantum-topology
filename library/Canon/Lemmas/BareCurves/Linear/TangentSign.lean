/-
The sign of the solutions of the linearised equation along a curve that moves in a family.
-/
import Canon.Lemmas.BareCurves.Linear.AdaptedRotation
import Canon.Lemmas.BareCurves.Linear.CurveSign
import Canon.Lemmas.BareCurves.Linear.Rigid
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.SpanningFraming
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.SquareBorder

/-!
# The sign of a basis of solutions

Where a family of holomorphic curves turns back with respect to its parameters, the curve has no
sign.  The solutions of its linearised equation with parameters still have a sign, by a border that
frames the normal operator.  Where the curve has a sign, the two differ by the sign of the
determinant of the parameters of the solutions.

## Main definitions

* `BareCurves.IsTangentFrame`: bases of the solutions of the linearised equation with parameters.
* `BareCurves.HasTangentSign`: their signs.

## Main results

* `BareCurves.IsTangentFrame.exists_hasTangentSign`: **a basis has a sign**.
* `BareCurves.HasTangentSign.unique`: it has only one.
* `BareCurves.HasTangentSign.eq_mul_sign_det`: **the sign of a basis** and the sign of the curve.
-/

open FloerAnalysis.Orientation Manifold Set SingularInstanton SkeinCount
open scoped ContDiff Matrix

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {d : ℕ}

section

variable [IsManifold (𝓡∂ 2) ∞ S]
  (J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (i : M → X) (u : S → X)
  (ψ : Fin d → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E) (ξ : Fin d → S → E)
  (A : Matrix (Fin d) (Fin d) ℝ)

/-- The fields `ξ` along the curve `u` with the coefficients `A` are a basis of the solutions of the
linearised equation with the parameters `ψ`, up to tangent fields of the curve. -/
structure IsTangentFrame : Prop where
  form_mem : ∀ k, ψ k ∈ bundleForms J u fun _ => .id ℝ E
  field_mem : ∀ j, ξ j ∈ bundleSections i u fun _ => .id ℝ E
  equation : ∀ j p b, linearisedEquation J u (ξ j) p b + ∑ k, A k j • ψ k p b ∈
    range (curveDeriv (E := E) u p)
  injective : ∀ a : Fin d → ℝ, A *ᵥ a = 0 →
    (∀ p, ∑ j, a j • ξ j p ∈ range (curveDeriv (E := E) u p)) → a = 0
  surjective : ∀ c : Fin d → ℝ, ∀ w ∈ bundleSections i u fun _ => .id ℝ E,
    (∀ p b, linearisedEquation J u w p b + ∑ k, c k • ψ k p b ∈
      range (curveDeriv (E := E) u p)) →
        ∃ a, A *ᵥ a = c ∧ ∀ p, w p - ∑ j, a j • ξ j p ∈ range (curveDeriv (E := E) u p)

end

variable [BorderedRiemannSurface S]

/-- The sign of a basis of solutions: the sign of the normal operator with a border by the
parameters, times that of the determinant of the border on the basis. -/
def HasTangentSign [IsManifold (𝓡 3) ∞ M]
    (J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (i : M → X) (u : S → X)
    {o : Manifold.Orientation (𝓡 3) M} (closes : C(Circle, OrientedFrameBundle o) → Prop)
    (ψ : Fin d → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E) (ξ : Fin d → S → E)
    (A : Matrix (Fin d) (Fin d) ℝ) (s : ℤˣ) : Prop :=
  ∃ I f, IsNormalRotation J u I ∧ IsFrameFor (E := E) i closes u f ∧ IsAdapted J u i I f ∧
    ∃ Q M, ∃ σ : ℤˣ, HasBorderSign J i u I
      ⟨d, d, fun k p => (-(I p).comp (I p)).comp (ψ k p), Q, M⟩ σ ∧
        (s : ℤ) = σ * SignType.sign
          ((Matrix.of fun k j => Q (fun p => -I p (I p (ξ j p))) k) + M * A).det

private theorem exists_units_eq_sign {x : ℝ} (hx : x ≠ 0) (σ : ℤˣ) :
    ∃ s : ℤˣ, (s : ℤ) = σ * SignType.sign x := by
  rcases lt_or_gt_of_ne hx with h | h
  · exact ⟨-σ, by simp [h]⟩
  · exact ⟨σ, by simp [h]⟩

variable [FiniteDimensional ℝ E] [CompactSpace S]
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {i : M → X} {u : S → X}
  {ψ : Fin d → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E} {ξ : Fin d → S → E}
  {A : Matrix (Fin d) (Fin d) ℝ} {I : S → E →L[ℝ] E}

/-- The normal parts of a basis of solutions are a basis of the solutions of the normal equation. -/
theorem IsTangentFrame.normal (h : IsTangentFrame J i u ψ ξ A) (hu : IsBorderedCurve J i u)
    (hI : IsNormalRotation J u I) :
    let ψ' (k : Fin d) (p : S) := (-(I p).comp (I p)).comp (ψ k p)
    let ν (j : Fin d) (p : S) : E := -I p (I p (ξ j p))
    (∀ k, ψ' k ∈ bundleForms J u fun p => -(I p).comp (I p)) ∧ (∀ j, ν j ∈ normalSections u i I) ∧
      (∀ j, normalOperator J u I 0 (ν j) + ∑ k, A k j • ψ' k = 0) ∧
      (∀ a : Fin d → ℝ, ∑ j, a j • ν j = 0 → A *ᵥ a = 0 → a = 0) ∧
      ∀ w ∈ normalSections u i I, ∀ c : Fin d → ℝ, normalOperator J u I 0 w + ∑ k, c k • ψ' k = 0 →
        ∃ a, ∑ j, a j • ν j = w ∧ A *ᵥ a = c := by
  intro ψ' ν
  obtain ⟨hπ, hsec, -⟩ := isSubbundle_normal hu hI
  have hI3 (p : S) (e : E) : I p (I p (I p e)) = -I p e := (hI.2 p e).2.1
  have hν (j) : IsSmoothAlong u (ν j) := hπ.isSmoothAlong _ (h.field_mem j).1
  have hN {w : S → E} (hw : IsSmoothAlong u w) {w' : S → E} (hw' : IsSmoothAlong u w')
      (hww : ∀ p, I p (w p) = I p (w' p)) (c : Fin d → ℝ) (p : S) (b) :
      (normalOperator J u I 0 w + ∑ k, c k • ψ' k) p b =
        -I p (I p (linearisedEquation J u w' p b + ∑ k, c k • ψ k p b)) := by
    have h1 : normalOperator J u I 0 w p b = -I p (I p (linearisedEquation J u w' p b)) := by
      simp [normalOperator, apply_linearisedEquation_congr hu hI hw hw' hww]
    simp only [Pi.add_apply, add_apply, h1, Finset.sum_apply, sum_apply, Pi.smul_apply, smul_apply,
      map_add, map_sum, map_smul, neg_add, ψ', ContinuousLinearMap.comp_apply, neg_apply, smul_neg,
      Finset.sum_neg_distrib]
  refine ⟨fun k => ⟨?_, fun p b => ⟨hπ.apply_apply p _, ?_⟩⟩, fun j => hsec ▸ ⟨hν j, fun p =>
    hπ.apply_apply p _, fun p hp => ?_⟩, fun j => ?_, fun a h1 h2 => ?_, fun w hw c h1 => ?_⟩
  · exact contMDiff_field_apply hu.contMDiff hπ.isSmoothAlong (Bundle.contMDiff_proj _)
      (h.form_mem k).1
  · simp only [ψ', ContinuousLinearMap.comp_apply, ((h.form_mem k).2 p b).2, map_neg]
    exact congrArg Neg.neg (hπ.map_structure p _)
  · obtain ⟨m, hm, v, hv⟩ := (h.field_mem j).2.2 p hp
    exact ⟨m, hm, v, congrArg (fun e => -I p (I p e)) hv⟩
  · refine funext fun p => ContinuousLinearMap.ext fun b => ?_
    rw [hN (hν j) (h.field_mem j).1 (fun p => by simp [ν, hI3]) _ p b]
    exact (neg_comp_apply_eq_zero_iff hI p _).2 (h.equation j p b)
  · refine h.injective a h2 fun p => (neg_comp_apply_eq_zero_iff hI p _).1 ?_
    have h3 := congrFun h1 p
    simp only [Finset.sum_apply, Pi.smul_apply, ν] at h3
    simpa using h3
  · rw [hsec] at hw
    obtain ⟨w', hw', hwp, hb⟩ := exists_tangent_lift hu hπ hw
    obtain ⟨a, ha, h2⟩ := h.surjective c w' ⟨hw', fun _ => rfl, hb⟩ fun p b =>
      (neg_comp_apply_eq_zero_iff hI p _).1 ((hN hw.1 hw' (fun p => by simp [← hwp, hI3])
        c p b).symm.trans (congrArg (fun f : S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E => f p b) h1))
    refine ⟨a, funext fun p => ?_, ha⟩
    have h3 := (neg_comp_apply_eq_zero_iff hI p _).2 (h2 p)
    rw [map_sub, hwp, sub_eq_zero] at h3
    simp [h3, ν]

variable [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {closes : C(Circle, OrientedFrameBundle o) → Prop} {Ω : S → E [⋀^Fin 3]→L[ℝ] ℂ} {s s' : ℤˣ}

/-- **A basis of solutions has a sign.** -/
theorem IsTangentFrame.exists_hasTangentSign [Nonempty S] (h : IsTangentFrame J i u ψ ξ A)
    (hu : IsBorderedCurve J i u) (hc : IsSpinTest closes) (hΩ : IsRealVolume J i u Ω) :
    ∃ s, HasTangentSign J i u closes ψ ξ A s := by
  obtain ⟨I, f, hI, hf, hf', hA⟩ := exists_isAdapted hu hc
  have hff : IsFrameFor (E := E) i closes u f := ⟨hf, hf'⟩
  obtain ⟨U0, T0, -, W, V, _, _, _, _, _, _, R, L, hU, hT, -, -, -, hR, -⟩ :=
    exists_normalRealisation hu hI
  obtain ⟨h1, h2, h3, h4, h5⟩ := h.normal hu hI
  rw [← hU] at h2 h5
  rw [← hT] at h1
  obtain ⟨Q, M', h6, h7⟩ := R.exists_framing_of_solutions (hR 0).1 (hR 0).2.1 ((hR 0).2.2 Ω hΩ)
    ⟨Classical.arbitrary S, 0, rfl⟩ h1 h2 h4 h5
  rw [hU, hT] at h6
  obtain ⟨σ, hσ⟩ := exists_hasBorderSign hu
    (hff.isBoundaryRotation hu.isSmoothEmbedding.isEmbedding.injective hI hA) h6
  obtain ⟨s, hs⟩ := exists_units_eq_sign h7 σ
  exact ⟨s, I, f, hI, hff, hA, Q, M', σ, hσ, hs⟩

/-- A basis of solutions has at most one sign. -/
theorem HasTangentSign.unique (hs : HasTangentSign J i u closes ψ ξ A s)
    (hs' : HasTangentSign J i u closes ψ ξ A s') (h : IsTangentFrame J i u ψ ξ A)
    (hu : IsBorderedCurve J i u) (hc : IsSpinTest closes) : s = s' := by
  obtain ⟨I, f, hI, hf, hA, Q, M, σ, hσ, hs⟩ := hs
  obtain ⟨I', f', hI', hf', hA', Q', M', σ', hσ', hs'⟩ := hs'
  obtain ⟨Q'', hQ, h1⟩ := hσ.exists_of_isAdapted hu hc hI hf hA hI' hf' hA'
  obtain ⟨-, h2, h3, -⟩ := h.normal hu hI'
  have h4 := h1.relSign_eq hu
    (hf'.isBoundaryRotation hu.isSmoothEmbedding.isEmbedding.injective hI' hA') hσ'
  obtain ⟨_, -, ht⟩ := h1
  obtain ⟨_, -, ht'⟩ := hσ'
  obtain ⟨⟨U0, hU, hl⟩, T0, hT⟩ := ht.1 0 (left_mem_Icc.2 zero_le_one)
  rw [← hU] at h2 h4 ht ht'
  rw [← hT] at h4 ht ht'
  have h0 : (σ' : ℤ) * SignType.sign
      ((Matrix.of fun k j => Q' (fun p => -I' p (I' p (ξ j p))) k) + M' * A).det ≠ 0 :=
    hs' ▸ s'.ne_zero
  have h5 := relSign_mul_sign_det_of_vectors hl (ht.isFraming σ.ne_zero).1
    (ht'.isFraming σ'.ne_zero).1 (ν := fun j p => -I' p (I' p (ξ j p))) (A := A)
    (fun j => ⟨h2 j, h3 j⟩) fun h => h0 (by rw [h]; simp)
  simp only [hQ] at h5
  refine Units.ext ?_
  rw [hs, hs', ← h5, h4, ← mul_assoc, ← mul_assoc, ← Units.val_mul, Int.units_mul_self,
    Units.val_one, one_mul]

/-- **The sign of a basis and the sign of the curve** differ by the sign of the determinant of the
parameters of the solutions. -/
theorem HasTangentSign.eq_mul_sign_det [Nonempty S] (hs' : HasTangentSign J i u closes ψ ξ A s')
    (hs : HasSignFor J i closes u s) (h : IsTangentFrame J i u ψ ξ A) (hu : IsBorderedCurve J i u)
    (hc : IsSpinTest closes) (hΩ : IsRealVolume J i u Ω) : (s' : ℤ) = s * SignType.sign A.det := by
  obtain ⟨-, I, f, hI, hf, hA, hσ⟩ := hasSignFor_iff.1 hs
  have hIb := hf.isBoundaryRotation hu.isSmoothEmbedding.isEmbedding.injective hI hA
  obtain ⟨U0, T0, -, W, V, _, _, _, _, _, _, R, L, hU, hT, -, -, -, hR, -⟩ :=
    exists_normalRealisation hu hI
  obtain ⟨h1, h2, h3, h4, h5⟩ := h.normal hu hI
  have h6 := (hasRotationSign_iff hu hIb).1 hσ
  obtain ⟨_, -, ht⟩ := id h6
  have h7 := (ht.isFraming s.ne_zero).1
  rw [← hU] at h2 h5 h7
  rw [← hT] at h1 h7
  have h8 := isFraming_noBorder_iff.1 h7
  have h9 {w} (hw : w ∈ U0) (h : normalOperator J u I 0 w = 0) : w = 0 :=
    (h8 0 T0.zero_mem).unique ⟨hw, h⟩ ⟨U0.zero_mem, (hR 0).1.isLinearMap.map_zero⟩
  -- a border without functionals on the fields
  let b : Border (S → E) (S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E) :=
    ⟨d, d, fun k p => (-(I p).comp (I p)).comp (ψ k p), fun _ _ => 0, 1⟩
  have h10 : b.IsFraming (normalOperator J u I 0) U0 T0 (pointForms S E) := by
    refine R.isFraming_of_injective (hR 0).1 (hR 0).2.1 h1
      (fun _ => ⟨Classical.arbitrary S, 0, rfl⟩)
      ((congrArg (· + (d : ℤ)) ((hR 0).2.2 Ω hΩ)).trans (zero_add _)) fun w hw c hc => ?_
    obtain rfl : c = 0 := by
      have h11 : (0 : Fin d → ℝ) + (1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ c = 0 := congrArg Prod.snd hc
      simpa using h11
    exact ⟨h9 hw ((add_zero _).symm.trans
      (Eq.trans (congrArg _ (by simp)) (congrArg Prod.fst hc))), rfl⟩
  have h11 : A.det ≠ 0 := by
    refine ((Matrix.isUnit_iff_isUnit_det A).1
      (Matrix.mulVec_surjective_iff_isUnit.1 fun c => ?_)).ne_zero
    obtain ⟨w, ⟨hw, hwc⟩, -⟩ := h8 (-∑ k, c k • fun p => (-(I p).comp (I p)).comp (ψ k p))
      (T0.neg_mem (sum_mem fun k _ => T0.smul_mem _ (h1 k)))
    obtain ⟨a, -, ha⟩ := h5 w hw c (by rw [hwc, neg_add_cancel])
    exact ⟨a, ha⟩
  choose w hw using fun k => (h8 _ (h1 k)).exists
  have h12 := relSign_eq_sign_det (hR 0).1.isLinearMap h10 h7 (fun k => (hw k).1) fun k => (hw k).2
  rw [hU, hT] at h10 h12
  obtain ⟨σ, hσ'⟩ := exists_hasBorderSign hu hIb h10
  have h13 := (hσ'.relSign_eq hu hIb h6).symm.trans h12
  have h14 : (Matrix.of fun _ _ => 0 : Matrix (Fin d) (Fin d) ℝ) = 0 := rfl
  rw [h14, sub_zero, Matrix.det_one, sign_one, ← Units.val_mul] at h13
  obtain rfl : σ = s := by
    have h15 : σ * s = 1 := Units.ext h13
    rw [← mul_one σ, ← Int.units_mul_self s, ← mul_assoc, h15, one_mul]
  obtain ⟨s'', hs''⟩ := exists_units_eq_sign h11 σ
  rw [hs'.unique (s' := s'') ⟨I, f, hI, hf, hA, _, _, σ, hσ', ?_⟩ h hu hc, hs'']
  exact hs''.trans (congrArg (fun B : Matrix (Fin d) (Fin d) ℝ => (σ : ℤ) * SignType.sign B.det)
    (by rw [h14, zero_add, one_mul]))

end BareCurves
