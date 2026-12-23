/-
Rigid curves for structures that depend on the curve, and their normal sections.
-/
import Canon.Lemmas.BareCurves.Chain.Basic
import Canon.Lemmas.BareCurves.Freezing.Peaks

/-!
# Rigid curves and their normal sections

Whether a holomorphic curve is rigid for structures that depend on the curve is seen on its normal
sections.  The equation of a curve has further terms when the structures are moved by fields of
endomorphisms.

## Main results

* `BareCurves.isRigidFor_iff`: rigidity is a property of the normal sections.
* `BareCurves.IsTemplate.isSmoothFamily_movedPath`: smooth paths of moved structures.
* `BareCurves.sheetEquation_movedField`: the equation of a curve for moved structures.
-/

open Function Manifold Set SkeinCount
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

section Moved

variable {N : ℕ} {R : Fin N → EndoField E X} {s₀ : Fin N → ℝ}

/-- If the moved field is an almost complex structure, then it is moved by invertible maps. -/
theorem isUnit_of_movedField {J : EndoField E X} (h : IsAlmostComplexStructure (movedField R J s₀))
    (x : X) : IsUnit (1 + ∑ j, s₀ j • structureAt (R j) x : E →L[ℝ] E) := by
  by_contra h1
  have h2 : movedField R J s₀ x = 0 := by
    rw [movedField, conjugateStructure, Ring.inverse_non_unit _ h1, mul_zero]
    rfl
  have h3 (v : E) : v = 0 := by
    have h4 := DFunLike.congr_fun (h.comp_self x) v
    rw [h2] at h4
    exact neg_eq_zero.1 h4.symm
  have : Subsingleton E := ⟨fun v w => (h3 v).trans (h3 w).symm⟩
  exact h1 (isUnit_of_subsingleton _)

variable [FiniteDimensional ℝ E] {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {J' : P → EndoField E X} {e₀ : P}

/-- A smooth path of structures stays smooth when it is moved with smooth coefficients. -/
theorem IsTemplate.isSmoothFamily_movedPath {L : Set X} (hR : IsTemplate L R)
    {J₀ : ℝ → EndoField E X} {t : ℝ} (hJ₀ : IsSmoothFamily J₀ t) {c : ℝ → Fin N → ℝ}
    (hc : ContDiff ℝ ∞ c) (h : IsAlmostComplexStructure (movedField R (J₀ t) (c t))) :
    IsSmoothFamily (fun s => movedField R (J₀ s) (c s)) t :=
  (hR.isSmoothFamily_movedField hJ₀ (isUnit_of_movedField h)).comp
    (g := fun s => (s, c s)) Filter.univ_mem (contDiff_id.prodMk hc).contDiffOn

/-- **The equation of a curve for moved structures**, at coefficients `s₀` for which the structure
does not move at the curve. -/
theorem sheetEquation_movedField {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] {u : S → X} {p : S} (hJ : IsSmoothFamily J' e₀)
    (h0 : ∑ j, s₀ j • structureAt (R j) (u p) = 0) (a : P × (Fin N → ℝ)) (ξ : S → E)
    (b : EuclideanSpace ℝ (Fin 2)) :
    let A : E →L[ℝ] E := ∑ j, a.2 j • structureAt (R j) (u p)
    let v : E := curveDeriv u p (turn b)
    sheetEquation (fun (e : P × (Fin N → ℝ)) _ => movedField R (J' e.1) e.2) (e₀, s₀) u a ξ p b =
      linearisedEquation (movedField R (J' e₀) s₀) u ξ p b +
        (fderiv ℝ (fun e => structureAt (J' e) (u p) v) e₀ a.1 +
          (A (structureAt (J' e₀) (u p) v) - structureAt (J' e₀) (u p) (A v))) := by
  intro A v
  have := FiniteDimensional.complete ℝ E
  obtain ⟨D, hD, hD'⟩ := hasFDerivAt_conjugateStructure (structureAt (J' e₀) (u p))
  let B : P × (Fin N → ℝ) →L[ℝ] E →L[ℝ] E := ∑ j, ((ContinuousLinearMap.proj j).comp
    (ContinuousLinearMap.snd ℝ P (Fin N → ℝ))).smulRight (structureAt (R j) (u p))
  have hB (e : P × (Fin N → ℝ)) : B e = ∑ j, e.2 j • structureAt (R j) (u p) := by simp [B]
  have h1 := (hJ.differentiableAt_structureAt (u p)).hasFDerivAt
  have h2 : HasFDerivAt (fun e : P × (Fin N → ℝ) => structureAt (J' e.1) (u p))
      ((fderiv ℝ (fun e => structureAt (J' e) (u p)) e₀).comp (.fst ℝ P (Fin N → ℝ))) (e₀, s₀) :=
    HasFDerivAt.comp (g := fun e => structureAt (J' e) (u p)) (e₀, s₀) h1 hasFDerivAt_fst
  rw [← (hB (e₀, s₀)).trans h0] at hD
  have h3 := (hD.comp (e₀, s₀) (h2.prodMk B.hasFDerivAt)).clm_apply (hasFDerivAt_const v (e₀, s₀))
  simp only [Function.comp_def, hB] at h3
  refine congrArg (linearisedEquation (movedField R (J' e₀) s₀) u ξ p b + ·) ?_
  refine (congrArg (fun L : P × (Fin N → ℝ) →L[ℝ] E => L a) h3.fderiv).trans ?_
  rw [(h1.clm_apply (hasFDerivAt_const v e₀)).fderiv]
  simp [hD', hB, A]

end Moved

variable [FiniteDimensional ℝ E] {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {J : EndoField E X} {J' : P → EndoField E X} {e : P} {i : M → X} {u : S → X}
  {I : S → E →L[ℝ] E} {B : (S → E) → P} {ξ w : S → E}

/-- The equation of a holomorphic curve does not see tangent fields, up to tangent vectors. -/
theorem sheetEquation_mem_range_iff (hJ : IsAlmostComplexStructure (J' e))
    (hu : ∀ p b, curveDeriv (E := E) u p (turn b) = structureAt (J' e) (u p) (curveDeriv u p b))
    (hi : ∀ p, Injective (curveDeriv (E := E) u p)) (hξ : IsSmoothAlong u ξ)
    (hw : IsSmoothAlong u w) (h : ∀ p, ξ p - w p ∈ range (curveDeriv (E := E) u p)) (c : P) (p : S)
    (b : EuclideanSpace ℝ (Fin 2)) :
    sheetEquation (fun e _ => J' e) e u c ξ p b ∈ range (curveDeriv (E := E) u p) ↔
      sheetEquation (fun e _ => J' e) e u c w p b ∈ range (curveDeriv (E := E) u p) := by
  have hd : IsSmoothAlong u (ξ + (-1 : ℝ) • w) :=
    contMDiff_field_add hξ (contMDiff_field_smul _ hw)
  have h1 : linearisedEquation (J' e) u (ξ + (-1 : ℝ) • w) p b ∈ (curveDeriv (E := E) u p).range :=
    linearisedEquation_mem_range hJ hu hi hd (fun p => by
      have h2 : (ξ + (-1 : ℝ) • w) p = ξ p - w p := by simp [sub_eq_add_neg]
      rw [h2]
      exact h p) p b
  have h2 : ξ = w + (ξ + (-1 : ℝ) • w) := by module
  have h3 : sheetEquation (fun e _ => J' e) e u c ξ p b =
      sheetEquation (fun e _ => J' e) e u c w p b +
        linearisedEquation (J' e) u (ξ + (-1 : ℝ) • w) p b := by
    simp only [sheetEquation]
    conv_lhs => rw [h2, linearisedEquation_add hw hd]
    simp only [add_apply]
    abel
  rw [h3]
  exact Submodule.add_mem_iff_left _ h1

omit [IsManifold 𝓘(ℝ, E) ∞ X] [FiniteDimensional ℝ E] [BorderedRiemannSurface S] in
/-- The derivatives of peaks do not see tangent fields. -/
theorem IsPeak.peakDeriv_eq {ι : Type} {f : ι → X → ℝ} {q : ι → S} (hq : IsPeak (E := E) u f q)
    (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u) (h : ∀ p, ξ p - w p ∈ range (curveDeriv (E := E) u p)) :
    peakDeriv u f q ξ = peakDeriv u f q w := by
  funext j
  have h1 := congrFun (hq.peakDeriv_eq_zero hu (ξ := fun p => ξ p - w p) h) j
  exact sub_eq_zero.1 ((map_sub (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (f j) (u (q j)) : E →L[ℝ] ℝ) _ _
    ).symm.trans h1)

/-- A property of the fields along a curve that does not see tangent fields may be checked on the
normal sections. -/
theorem forall_bundleSections_iff [CompactSpace S] (hu : IsBorderedCurve J i u)
    (hI : IsNormalRotation J u I) {Q : (S → E) → Prop} (hQ : ∀ ξ w, IsSmoothAlong u ξ →
      IsSmoothAlong u w → (∀ p, ξ p - w p ∈ range (curveDeriv (E := E) u p)) → Q ξ → Q w)
    {R : Prop} :
    (∀ ξ ∈ bundleSections i u fun _ => .id ℝ E, Q ξ →
      R ∧ ∀ p, ξ p ∈ range (curveDeriv (E := E) u p)) ↔
      ∀ w ∈ normalSections u i I, Q w → R ∧ w = 0 := by
  obtain ⟨hπ, hsec, -⟩ := isSubbundle_normal hu hI
  have hker := neg_comp_apply_eq_zero_iff hI
  have hneg {ξ w : S → E} (h : ∀ p, ξ p - w p ∈ range (curveDeriv (E := E) u p)) (p : S) :
      w p - ξ p ∈ range (curveDeriv (E := E) u p) := by
    obtain ⟨b, hb⟩ := h p
    exact ⟨-b, by rw [map_neg, hb, neg_sub]⟩
  rw [hsec]
  refine ⟨fun h w hw h1 => ?_, fun h ξ hξ h1 => ?_⟩
  · obtain ⟨w', hw', hwp, hb⟩ := exists_tangent_lift hu hπ hw
    have h2 (p) : w' p - w p ∈ range (curveDeriv (E := E) u p) := by
      rw [← hker, map_sub, hwp, hw.2.1, sub_self]
    exact (h w' ⟨hw', fun _ => rfl, hb⟩ (hQ _ _ hw.1 hw' (hneg h2) h1)).imp_right fun h3 =>
      funext fun p => (hwp p).symm.trans ((hker p _).2 (h3 p))
  · let w (p : S) : E := (-(I p).comp (I p)) (ξ p)
    have h2 (p) : ξ p - w p ∈ range (curveDeriv (E := E) u p) := by
      rw [← hker, map_sub, hπ.apply_apply, sub_self]
    have hw : w ∈ bundleSections i u fun p => -(I p).comp (I p) := by
      refine ⟨hπ.isSmoothAlong _ hξ.1, fun p => hπ.apply_apply p _, fun p hp => ?_⟩
      obtain ⟨m, hm, v, hv⟩ := hξ.2.2 p hp
      exact ⟨m, hm, v, congrArg (fun x : E => (-(I p).comp (I p)) x) hv⟩
    exact (h w hw (hQ _ _ hξ.1 hw.1 h2 h1)).imp_right fun h3 p => (hker p _).1 (congrFun h3 p)

/-- **Rigidity is a property of normal sections**, if the parameter does not see tangent fields. -/
theorem isRigidFor_iff [CompactSpace S] (hu : IsBorderedCurve J i u) (hI : IsNormalRotation J u I)
    (hJ : IsAlmostComplexStructure (J' e)) (hJu : ∀ p, J' e (u p) = J (u p))
    (hB : ∀ ξ w, (∀ p, ξ p - w p ∈ range (curveDeriv (E := E) u p)) → B ξ = B w) :
    IsRigidFor i J' e u B ↔ ∀ w ∈ normalSections u i I, (∀ p b,
      sheetEquation (fun e _ => J' e) e u (B w) w p b ∈ range (curveDeriv (E := E) u p)) →
        w = 0 := by
  have huJ (p b) : curveDeriv (E := E) u p (turn b) =
      structureAt (J' e) (u p) (curveDeriv u p b) := by
    rw [hu.isHolomorphic]
    exact congrArg (fun L : E →L[ℝ] E => L _) (hJu p).symm
  simpa using! forall_bundleSections_iff hu hI (i := i) (R := True) (Q := fun ξ => ∀ p b,
    sheetEquation (fun e _ => J' e) e u (B ξ) ξ p b ∈ range (curveDeriv (E := E) u p))
      fun ξ w hξ hw h h1 p b => hB ξ w h ▸
        (sheetEquation_mem_range_iff hJ huJ hu.injective hξ hw h _ p b).1 (h1 p b)

end BareCurves
