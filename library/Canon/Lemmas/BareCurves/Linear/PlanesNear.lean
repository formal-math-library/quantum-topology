/-
Normal planes of a holomorphic curve that contain given vectors.
-/
import Canon.Lemmas.BareCurves.Linear.NormalPlanes

/-!
# Normal planes that contain given vectors

Two fields along a compact holomorphic curve are independent over the complex numbers modulo the
tangent lines on a closed set.  Then they are in the planes of a normal projection near this set.

## Main results

* `BareCurves.exists_form_nhdsSet`: forms with given values on two fields near a closed set.
* `BareCurves.IsBorderedCurve.isOpen_setOf_independent`: independence is an open condition.
* `BareCurves.IsBorderedCurve.exists_isNormalProjection_nhdsSet`: the projection.
-/

open Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

section Forms

variable {E V H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [SigmaCompactSpace N] [T2Space N]

/-- Forms that are one on a field and vanish on a second field near a closed set. -/
theorem exists_form_nhdsSet {e e' : N → V} (he : ContMDiff I 𝓘(ℝ, V) ∞ e)
    (he' : ContMDiff I 𝓘(ℝ, V) ∞ e') {Z : Set N} (hZ : IsClosed Z)
    (h : ∀ p ∈ Z, LinearIndependent ℂ ![e p, e' p]) :
    ∃ μ : N → V →L[ℂ] ℂ, ContMDiff I 𝓘(ℝ, V →L[ℂ] ℂ) ∞ μ ∧
      ∀ᶠ p in 𝓝ˢ Z, μ p (e p) = 1 ∧ μ p (e' p) = 0 := by
  have hW : IsOpen {p | LinearIndependent ℂ ![e p, e' p]} := by
    refine isOpen_setOfPred_linearIndependent.preimage (continuous_pi fun k => ?_)
    fin_cases k
    exacts [he.continuous, he'.continuous]
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace H N
  obtain ⟨χ, hχ, hχ0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior I (n := ⊤) hZ
    (t := {p | LinearIndependent ℂ ![e p, e' p]}) (hW.interior_eq.symm ▸ h)
  have hχW : ∀ p, χ p = 1 → LinearIndependent ℂ ![e p, e' p] := fun p hp => by
    by_contra h
    exact zero_ne_one ((hχ0 p h).symm.trans hp)
  have h1 : ContMDiff I 𝓘(ℝ, ℂ) ∞ fun p => ((1 - χ p : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.contMDiff.comp (contMDiff_const.sub χ.contMDiff)
  obtain ⟨μ, hμ, hμe, hμe'⟩ := exists_form_apply_eq_one (he.prodMk_space h1)
    (he'.prodMk_space (contMDiff_const (c := (0 : ℂ)))) (fun p hp => by
      obtain ⟨h2, h3⟩ := Prod.ext_iff.1 hp
      exact (hχW p (sub_eq_zero.1 (Complex.ofReal_eq_zero.1 h3)).symm).ne_zero 0 h2)
    (isClosed_singleton.preimage χ.contMDiff.continuous) fun p (hp : χ p = 1) =>
      LinearIndependent.pair_iff.2 fun s t hst =>
        LinearIndependent.pair_iff.1 (hχW p hp) s t (congrArg Prod.fst hst)
  refine ⟨fun p => (μ p).comp (.inl ℂ V ℂ), ?_, hχ.mono fun p hp => ⟨?_, hμe' p hp⟩⟩
  · exact ((ContinuousLinearMap.compL ℂ V (V × ℂ) ℂ).flip (.inl ℂ V ℂ)).contDiff.restrict_scalars ℝ
      |>.contMDiff.comp hμ
  · have h2 := hμe p
    rw [hp, sub_self] at h2
    exact h2

end Forms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type*}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {S : Type*} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S] [CompactSpace S] {M : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {i : M → X} {u : S → X}
  {x y : S → E}

/-- Independence of two fields modulo the tangent lines of the curve is an open condition. -/
theorem IsBorderedCurve.isOpen_setOf_independent (hu : IsBorderedCurve J i u)
    (hx : IsSmoothAlong u x) (hy : IsSmoothAlong u y) :
    IsOpen {p | ∀ a b c d : ℝ, a • x p + b • y p + structureAt J (u p) (c • x p + d • y p) ∈
      range (curveDeriv (E := E) u p) → a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0} := by
  obtain ⟨N, hN⟩ := exists_isNormalProjection hu
  obtain ⟨n, a, b, ha, -, hab, -⟩ := exists_isSummand hu (hN.isSubbundle hu)
  simp only [← fun p => hN.linearIndependent_iff (hab p)]
  refine isOpen_setOfPred_linearIndependent.preimage (continuous_pi fun k => ?_)
  fin_cases k
  exacts [(ha _ hx).continuous, (ha _ hy).continuous]

/-- **Normal planes that contain given vectors** near a closed set. -/
theorem IsBorderedCurve.exists_isNormalProjection_nhdsSet (hu : IsBorderedCurve J i u) {Z : Set S}
    (hZ : IsClosed Z) (hx : IsSmoothAlong u x) (hy : IsSmoothAlong u y)
    (hxy : ∀ p ∈ Z, ∀ a b c d : ℝ, a • x p + b • y p + structureAt J (u p) (c • x p + d • y p) ∈
      range (curveDeriv (E := E) u p) → a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0) :
    ∃ N, IsNormalProjection J u N ∧ ∀ᶠ p in 𝓝ˢ Z, N p (x p) = x p ∧ N p (y p) = y p := by
  have : SecondCountableTopology (EuclideanHalfSpace 2) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  obtain ⟨N, hN⟩ := exists_isNormalProjection hu
  obtain ⟨n, a, b, ha, hb, hab, hbJ, -⟩ := exists_isSummand hu hu.isSubbundle_id
  have hba : ∀ p e, b p (a p e) = e := fun p e => (hab p e).1
  have haN : ∀ v, IsSmoothAlong u v → ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) ∞ fun p => a p (N p (v p)) :=
    fun v hv => ha _ (hN.isSmoothAlong v hv)
  have haJ : ∀ p e, a p (N p (structureAt J (u p) e)) = Complex.I • a p (N p e) := fun p e => by
    rw [hN.map_structure, (hab p _).2.2]
  have hind : ∀ p ∈ Z, LinearIndependent ℂ ![a p (N p (x p)), a p (N p (y p))] := fun p hp =>
    (hN.linearIndependent_iff (a := (a p).comp (N p)) (b := b p) fun e =>
      ⟨hba p _, congrArg (a p) (hN.apply_apply p e), haJ p e⟩).2 (hxy p hp)
  obtain ⟨α, hα, hαZ⟩ := exists_form_nhdsSet (haN x hx) (haN y hy) hZ hind
  obtain ⟨β, hβ, hβZ⟩ := exists_form_nhdsSet (haN y hy) (haN x hx) hZ fun p hp =>
    LinearIndependent.pair_symm_iff.1 (hind p hp)
  have hcs : ∀ p (c : ℂ) e, b p (c • a p e) = c.re • e + c.im • structureAt J (u p) e :=
    fun p c e => by
      conv_lhs => rw [← Complex.re_add_im c, add_smul, mul_smul, ← (hab p e).2.2]
      refine (map_add (b p) _ _).trans (congrArg₂ (· + ·) ?_ ?_)
      · exact ((b p).map_smul c.re _).trans (congrArg (c.re • ·) (hba p e))
      · exact ((b p).map_smul c.im _).trans (congrArg (c.im • ·) (hba p _))
  -- maps of the normal planes to the tangent lines
  have key : ∀ (μ : S → (Fin n → ℂ) →L[ℂ] ℂ) (z : S → E),
      ContMDiff (𝓡∂ 2) 𝓘(ℝ, (Fin n → ℂ) →L[ℂ] ℂ) ∞ μ → IsSmoothAlong u z →
      ∃ D : S → E →L[ℝ] E, (∀ w, IsSmoothAlong u w → IsSmoothAlong u fun p => D p (w p)) ∧
        ∀ p e, D p (N p e) = D p e ∧ N p (D p e) = 0 ∧
          D p (structureAt J (u p) e) = structureAt J (u p) (D p e) ∧
            D p e = b p (μ p (a p (N p e)) • a p (z p - N p (z p))) := fun μ z hμ hz => by
    refine ⟨fun p => (b p).comp ((((μ p).smulRight (a p (z p - N p (z p)))).restrictScalars ℝ).comp
      ((a p).comp (N p))), fun w hw => ?_, fun p e => ⟨?_, ?_, ?_, rfl⟩⟩
    · have h1 : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ fun p => μ p (a p (N p (w p))) :=
        ((isBoundedBilinearMap_apply (𝕜 := ℂ)).contDiff.restrict_scalars ℝ).contMDiff.comp
          (hμ.prodMk_space (haN w hw))
      have h2 : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) ∞ fun p => a p (z p - N p (z p)) := by
        simpa only [map_sub] using (ha z hz).sub (haN z hz)
      exact hb _ ((contDiff_smul (𝕜 := ℝ) (𝕜' := ℂ)).contMDiff.comp (h1.prodMk_space h2))
    · show b p (μ p (a p (N p (N p e))) • _) = _
      rw [hN.apply_apply]
      rfl
    · show N p (b p (μ p (a p (N p e)) • a p (z p - N p (z p)))) = 0
      rw [hcs, map_add, map_smul, map_smul, hN.map_structure, map_sub, hN.apply_apply, sub_self,
        map_zero, smul_zero, smul_zero, add_zero]
    · show b p (μ p (a p (N p (structureAt J (u p) e))) • _) = _
      rw [haJ, ContinuousLinearMap.map_smul (μ p), smul_assoc, (hbJ p _).2]
      rfl
  obtain ⟨A, hA, hA'⟩ := key α x hα hx
  obtain ⟨B, hB, hB'⟩ := key β y hβ hy
  have hNN : ∀ p e, N p (N p e + A p e + B p e) = N p e := fun p e => by
    rw [map_add, map_add, hN.apply_apply, (hA' p e).2.1, (hB' p e).2.1, add_zero, add_zero]
  refine ⟨fun p => N p + A p + B p,
    ⟨fun w hw => ?_, fun p e => ?_, fun p e => ?_, fun p e => ?_⟩, ?_⟩
  · exact contMDiff_field_add (contMDiff_field_add (hN.isSmoothAlong w hw) (hA w hw)) (hB w hw)
  · show N p e + A p e + B p e = 0 ↔ _
    rw [← hN.eq_zero_iff]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [← hNN, h, map_zero]
    · rw [← (hA' p e).1, ← (hB' p e).1, h, map_zero, map_zero, add_zero, add_zero]
  · show N p (N p e + A p e + B p e) + A p (N p e + A p e + B p e) + B p (N p e + A p e + B p e) =
      N p e + A p e + B p e
    rw [← (hA' p (N p e + A p e + B p e)).1, ← (hB' p (N p e + A p e + B p e)).1, hNN, (hA' p e).1,
      (hB' p e).1]
  · show N p (structureAt J (u p) e) + A p (structureAt J (u p) e) + B p (structureAt J (u p) e) =
      structureAt J (u p) (N p e + A p e + B p e)
    rw [hN.map_structure, (hA' p e).2.2.1, (hB' p e).2.2.1, map_add, map_add]
  · filter_upwards [hαZ, hβZ] with p h1 h2
    refine ⟨?_, ?_⟩
    · show N p (x p) + A p (x p) + B p (x p) = x p
      rw [(hA' p _).2.2.2, (hB' p _).2.2.2, h1.1, h2.2, one_smul, zero_smul, map_zero, hba,
        add_zero, add_sub_cancel]
    · show N p (y p) + A p (y p) + B p (y p) = y p
      rw [(hA' p _).2.2.2, (hB' p _).2.2.2, h1.2, h2.1, one_smul, zero_smul, map_zero, hba,
        add_zero, add_sub_cancel]

end BareCurves
