/-
The signs of framings of the normal operator of a holomorphic curve.
-/
import Canon.Lemmas.BareCurves.BorderedCurve
import Canon.Lemmas.BareCurves.Linear.AdaptedRotation
import Canon.Lemmas.BareCurves.Linear.CurveSign
import Canon.Lemmas.BareCurves.Linear.SpinTest
import Canon.Lemmas.BareCurves.Linear.TurnedFrames
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.BorderAlgebra
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Homotopy
import Canon.Lemmas.InstantonFloer.BijectiveFraming

/-!
# Signs of framings

The facts on the signs that a spin structure gives to the framings of the normal operator of an
immersed holomorphic curve, for the notion `Supplements.HasIndexSign`.

## Main results

* `Supplements.eq_of_hasIndexSign`: a framing has at most one sign.
* `Supplements.relSign_of_hasIndexSign`: the relative sign of two framings.
* `Supplements.existsUnique_hasIndexSign`: every framing has exactly one sign.
* `Supplements.exists_isFraming_normalOperator`: framings exist.
* `Supplements.hasIndexSign_one`: complex framings on closed curves.
-/

open BareCurves FloerAnalysis.Orientation Manifold Set SkeinCount SingularInstanton
open scoped ContDiff

noncomputable section

namespace Supplements

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {i : M → X}
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {u : S → X} {P I I' : S → E →L[ℝ] E}

section Planes

variable (h : ∀ p, (I p).comp (I p) = (I' p).comp (I' p))

include h

/-- The normal operator depends on the normal planes alone. -/
theorem normalOperator_zero_eq : normalOperator J u I 0 = normalOperator J u I' 0 := by
  funext w p
  simp only [normalOperator, zero_div, sub_zero, one_smul, zero_smul, add_zero,
    ← ContinuousLinearMap.comp_assoc, h]

/-- The normal fields depend on the normal planes alone. -/
theorem normalSections_eq [IsManifold (𝓡 3) ∞ M] :
    normalSections u i I = normalSections u i I' := by
  have h' (p e) : I p (I p e) = I' p (I' p e) := congrArg (· e) (h p)
  simp only [normalSections, h']

/-- The right-hand sides depend on the normal planes alone. -/
theorem normalForms_eq [BorderedRiemannSurface S] : normalForms J u I = normalForms J u I' := by
  have h' (p e) : I p (I p e) = I' p (I' p e) := congrArg (· e) (h p)
  simp only [normalForms, h']

end Planes

/-- The normal operator and its deformation agree if the operator is linear for the rotation. -/
theorem normalOperator_eq_of_comm (hI : IsNormalRotation J u I) {w : S → E}
    (hw : normalOperator J u I 0 (fun p => I p (w p)) =
      fun p => (I p).comp (normalOperator J u I 0 w p)) (r : ℝ) :
    normalOperator J u I r w = normalOperator J u I 0 w := by
  funext p
  ext1 v
  have h1 := congrArg (· v) (congrFun hw p)
  have h2 (e) := (hI.2 p e).2.1
  simp only [normalOperator, zero_div, sub_zero, one_smul, zero_smul, add_zero, neg_apply,
    ContinuousLinearMap.comp_apply, map_neg, h2, neg_neg] at h1
  have h3 := congrArg (I p) h1
  simp only [map_neg, h2, neg_neg] at h3
  simp only [normalOperator, zero_div, sub_zero, one_smul, zero_smul, add_zero, neg_apply,
    ContinuousLinearMap.comp_apply, add_apply, smul_apply,
    map_add, map_smul, h3]
  module

variable [FiniteDimensional ℝ E] [IsManifold (𝓡 3) ∞ M] [ConnectedSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {p₀ : OrientedFrameBundle o} {s : SpinStructureB o p₀}
  [BorderedRiemannSurface S] {b b' : Border (S → E) (S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E)}
  {σ σ' : ℤˣ}

/-- An immersed curve with a sign is one of the curves along which operators are considered. -/
theorem isBorderedCurve_of_hasIndexSign (hu : HasIndexSign J u i s P b σ)
    (hu' : ∀ p, Function.Injective (curveDeriv (E := E) u p)) : IsBorderedCurve J i u := by
  obtain ⟨hJ, ⟨η, hη, hi⟩, -, hh, -, f, -, -, -, hf, ⟨-, -, e, he, -⟩, -⟩ := hu
  exact {
    isAlmostComplexStructure := hJ
    finrank_eq := by rw [hi.2.1, finrank_euclideanSpace_fin]
    isSmoothEmbedding := FurtherNotions.MathlibLinks.isEmbeddedSubmanifold_iff.1 hi.1
    isTotallyReal := fun _ _ _ h => eq_zero_of_threefoldDeriv_eq hi hη h
    contMDiff := fun p => (contMDiff_field_iff.1 he p).1
    isHolomorphic := hh
    injective := hu'
    mapsTo := fun p hp => ⟨_, (hf.1 ⟨p, hp⟩).1⟩ }

/-- The vectors of a framing with a sign are right-hand sides. -/
theorem mem_normalForms_of_hasIndexSign (h : HasIndexSign J u i s P b σ)
    (hI : ∀ p, (I p).comp (I p) = -P p) (j : Fin b.m) : b.ψ j ∈ normalForms J u I := by
  obtain ⟨-, -, -, -, I', -, _, hI', -, -, -, -, h⟩ := h
  rw [normalForms_eq fun p => (hI p).trans (hI' p).symm]
  exact (h.isFraming σ.ne_zero).1.1 j

omit [FiniteDimensional ℝ E] [BorderedRiemannSurface S] in
/-- Adapted rotations keep the boundary condition. -/
theorem isBoundaryRotation_of_isAdapted (hB : IsBorderedCurve J i u)
    {f : C((𝓡∂ 2).boundary S, OrientedFrameBundle o)} (hI : IsNormalRotation J u I)
    (hf : IsBoundaryFrame (E := E) u i s f) (hA : IsAdapted J u i I f) :
    IsBoundaryRotation J i u I :=
  IsFrameFor.isBoundaryRotation (closes := fun c => ∀ g : FundamentalGroup _ p₀,
    FundamentalGroup.RepresentsLoop g c → s.1 g = 1) hf hB.isSmoothEmbedding.isEmbedding.injective
    hI hA

/-- Every adapted rotation of the normal planes gives the sign of a framing. -/
theorem hasBorderSign_of_hasIndexSign (hu : HasIndexSign J u i s P b σ) (hB : IsBorderedCurve J i u)
    {f : C((𝓡∂ 2).boundary S, OrientedFrameBundle o)} (hP : ∀ p, (I p).comp (I p) = -P p)
    (hI : IsNormalRotation J u I) (hf : IsBoundaryFrame (E := E) u i s f)
    (hA : IsAdapted J u i I f) : HasBorderSign J i u I b σ := by
  have hψ := mem_normalForms_of_hasIndexSign hu hP
  obtain ⟨-, -, hS, -, I', f', c', hP', hI', hf', hA', hc', hb⟩ := hu
  have hII (p) : (I' p).comp (I' p) = (I p).comp (I p) := (hP' p).trans (hP p).symm
  obtain ⟨m, n, ψ, Q, B⟩ := b
  have e : (fun j p => (-(I p).comp (I p)).comp (ψ j p)) = ψ := funext₂ fun j p =>
    ContinuousLinearMap.ext fun v => (congrArg Neg.neg ((hψ j).2.1 p v).1).trans (neg_neg _)
  have hc := hc'
  obtain ⟨-, -, -, -, -, -, -, hc⟩ := hc
  have h0 : HasBorderSign J i u I' ⟨m, n, ψ, Q, B⟩ σ := ⟨c', hc',
    ((transportSign_normalForms_iff hB hI' (hb.isFraming σ.ne_zero).1.1 hc.1).2 σ).1 hb⟩
  obtain ⟨Q', hQ', c, hc, h1⟩ := HasBorderSign.exists_of_isAdapted (ψ := ψ) (Q := Q) (B := B) hB
    (isSpinTest_spinStructure s) hI' hf' hA' hI hf hA (by simpa only [hII, e] using h0)
  rw [e] at h1
  -- the two framings agree on the normal fields
  obtain ⟨_, _, h0⟩ := h0
  have h2 := (h0.isFraming σ.ne_zero).1
  simp only [normalOperator_zero_eq hII, normalSections_eq hII, hII] at h2
  have h3 := (h1.isFraming σ.ne_zero).1
  have h4 (w) (hw : w ∈ normalSections u i I) : Q w = Q' w := by
    have h5 (p) : -I p (I p (w p)) = w p := by rw [hw.2.1 p, neg_neg]
    have h6 (p) : -I' p (I' p (w p)) = w p :=
      (congrArg (fun T : E →L[ℝ] E => -T (w p)) (hII p)).trans (h5 p)
    simpa only [h5, h6] using (hQ' w).symm
  obtain ⟨⟨U0, hU0, hl⟩, T0, hT0⟩ := h1.1 0 (left_mem_Icc.2 zero_le_one)
  rw [← hU0, ← hT0] at h1 h2 h3
  have h7 := transportSign_change_left hl h2 h3 h1
  rw [relSign_eq_one_of_eqOn hl (fun w hw => h4 w (hU0 ▸ hw)) h2 h3, one_mul, hU0, hT0] at h7
  exact ⟨c, hc, h7⟩

variable (hu' : ∀ p, Function.Injective (curveDeriv (E := E) u p))

include hu'

/-- **The relative sign** of two framings is the product of their signs. -/
theorem relSign_of_hasIndexSign (h : HasIndexSign J u i s P b σ) (h' : HasIndexSign J u i s P b' σ')
    (hI : ∀ p, (I p).comp (I p) = -P p) :
    relSign (normalOperator J u I 0) (normalSections u i I) (normalForms J u I) (pointForms S E)
      b b' = σ * σ' := by
  have hB := isBorderedCurve_of_hasIndexSign h hu'
  obtain ⟨-, -, hS, -, I', f, -, hP, hI', hf, hA, -⟩ := id h
  have hII (p) : (I p).comp (I p) = (I' p).comp (I' p) := (hI p).trans (hP p).symm
  have hb := mem_normalForms_of_hasIndexSign h hP
  have hb' := mem_normalForms_of_hasIndexSign h' hP
  have e0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  rw [normalOperator_zero_eq hII, normalSections_eq hII, normalForms_eq hII, relSign,
    (transportSign_normalForms_iff hB hI' hb hb').1 0 e0,
    (transportSign_normalForms_iff hB hI' hb' hb).1 0 e0, ← relSign]
  exact (hasBorderSign_of_hasIndexSign h hB hP hI' hf hA).relSign_eq hB
    (isBoundaryRotation_of_isAdapted hB hI' hf hA)
    (hasBorderSign_of_hasIndexSign h' hB hP hI' hf hA)

/-- **A framing has at most one sign.** -/
theorem eq_of_hasIndexSign (h : HasIndexSign J u i s P b σ) (h' : HasIndexSign J u i s P b σ') :
    σ = σ' := by
  obtain ⟨-, -, -, -, I, -, _, hP, -, -, -, -, hb⟩ := id h
  have h1 := relSign_of_hasIndexSign hu' h h' hP
  have h2 := (hb.isFraming σ.ne_zero).1
  obtain ⟨⟨U0, hU0, hl⟩, T0, hT0⟩ := hb.1 0 (left_mem_Icc.2 zero_le_one)
  rw [← hU0, ← hT0] at h1 h2
  rw [relSign_self h2 U0.zero_mem T0.zero_mem hl.map_zero] at h1
  exact mul_left_cancel (a := σ) ((Int.units_mul_self σ).trans (Units.ext (by simpa using h1)))

omit hu' in
/-- **The index of every curve is oriented**: each framing of the normal operator of an immersed
compact holomorphic curve has exactly one sign. -/
theorem existsUnique_hasIndexSign [CompactSpace S] (hu : IsBorderedCurve J i u)
    (hη : ∃ η : SymplecticForm 𝓘(ℝ, E) X, η.IsTamed J ∧ η.IsLagrangianEmbedding (𝓡 3) i)
    (s : SpinStructureB o p₀) (hI : IsNormalRotation J u I)
    (hb : b.IsFraming (normalOperator J u I 0) (normalSections u i I) (normalForms J u I)
      (pointForms S E)) : ∃! σ : ℤˣ, HasIndexSign J u i s (fun p => -(I p).comp (I p)) b σ := by
  obtain ⟨I₁, f, hI₁, hf1, hf2, hA₁⟩ := exists_isAdapted hu (isSpinTest_spinStructure s)
  obtain ⟨K, hK, hA, hKI, -⟩ := exists_isAdapted_of_planes hu.isAlmostComplexStructure hI₁ hA₁ hI
  have hII (p) : (I p).comp (I p) = (K p).comp (K p) := ContinuousLinearMap.ext fun e =>
    (hKI p e).symm
  rw [normalOperator_zero_eq hII, normalSections_eq hII, normalForms_eq hII] at hb
  obtain ⟨σ, c, hc, h1⟩ := exists_hasBorderSign hu
    (isBoundaryRotation_of_isAdapted (s := s) hu hK ⟨hf1, hf2⟩ hA)
    (((transportSign_normalForms_iff hu hK hb.1 hb.1).1 0 (left_mem_Icc.2 zero_le_one)).1 hb)
  have hc' := hc
  obtain ⟨-, -, -, -, -, -, -, hc'⟩ := hc'
  have h2 : HasIndexSign J u i s (fun p => -(I p).comp (I p)) b σ :=
    ⟨hu.isAlmostComplexStructure, hη, inferInstance, hu.isHolomorphic, K, f, c,
      fun p => (hII p).symm.trans (neg_neg _).symm, hK, ⟨hf1, hf2⟩, hA, hc,
      ((transportSign_normalForms_iff hu hK hb.1 hc'.1).2 σ).2 h1⟩
  exact ⟨σ, h2, fun τ hτ => eq_of_hasIndexSign hu.injective hτ h2⟩

omit hu' [ConnectedSpace M] [IsManifold (𝓡 3) ∞ M] in
/-- The normal operator of an immersed compact holomorphic curve has a framing. -/
theorem exists_isFraming_normalOperator [CompactSpace S] (hu : IsBorderedCurve J i u)
    (hI : IsNormalRotation J u I) : ∃ b : Border (S → E) (S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E),
      b.IsFraming (normalOperator J u I 0) (normalSections u i I) (normalForms J u I)
        (pointForms S E) := by
  obtain ⟨U0, T0, T1, W, V, _, _, _, _, _, _, R, L, hU, hT, hT1, -, hd, hR, -⟩ :=
    exists_normalRealisation hu hI
  obtain ⟨b, hb, hψ, -⟩ := Realisation.exists_isFraming_of_dense (Ψ := T1) (hR 0).1 (hR 0).2.1
    (fun y => Metric.mem_closure_iff.2 fun η hη => by
      obtain ⟨f, hf, hfy⟩ := hd y η hη
      exact ⟨_, ⟨f, hf, rfl⟩, by rwa [dist_comm, dist_eq_norm]⟩) subset_rfl R.forms_separate
  have hψ' (j) : b.ψ j ∈ normalForms J u I := hT1 ▸ hψ j
  exact ⟨b, ((transportSign_normalForms_iff hu hI hψ' hψ').1 0 (left_mem_Icc.2 zero_le_one)).2
    (hU ▸ hT ▸ hb)⟩

omit hu' in
/-- **Complex framings have the sign one** on a closed curve, if the normal operator is complex
linear. -/
theorem hasIndexSign_one (hS : (𝓡∂ 2).boundary S = ∅) (h : HasIndexSign J u i s P b' σ')
    (hI : I = fun p => (P p).comp (structureAt J (u p)))
    (hD : ∀ w ∈ normalSections u i I, normalOperator J u I 0 (fun p => I p (w p)) =
      fun p => (I p).comp (normalOperator J u I 0 w p))
    (hb : b.IsComplexFraming (normalOperator J u I 0) (fun w p => I p (w p))
      (fun h p => (I p).comp (h p)) (normalSections u i I) (normalForms J u I) (pointForms S E)) :
    HasIndexSign J u i s P b 1 := by
  obtain ⟨hJ, hη, hc, hh, I', f, _, hP, hI', hf, hA, -, h⟩ := h
  obtain rfl : I' = I := by
    rw [hI]
    funext p
    ext1 v
    have h1 := hA.1 p (by rw [hS]; exact disjoint_bot_right) v
    have h2 := congrArg (· (structureAt J (u p) v)) (hP p)
    exact h1.trans ((congrArg Neg.neg h2).trans (neg_neg _))
  have h1 (r : ℝ) (w) (hw : w ∈ normalSections u i I') :=
    normalOperator_eq_of_comm hI' (hD w hw) r
  obtain ⟨⟨U0, hU0, hl⟩, T0, hT0⟩ := h.1 0 (left_mem_Icc.2 zero_le_one)
  obtain ⟨k, l, ψ, Q, B, hb, hQ, hfr⟩ := hb
  refine ⟨hJ, hη, hc, hh, I', f, b, hP, hI', hf, hA,
    ⟨k, l, ψ, Q, B, hb, hQ, (isFraming_congr (h1 1) b).2 hfr⟩, ?_⟩
  rw [← hU0, ← hT0] at hfr ⊢
  have h2 := transportSign_constant (g := b) hl hfr
  rw [relSign_self hfr U0.zero_mem T0.zero_mem hl.map_zero] at h2
  exact transportSign_congr (fun r _ w hw => (h1 r w (hU0 ▸ hw)).symm) h2

end Supplements
