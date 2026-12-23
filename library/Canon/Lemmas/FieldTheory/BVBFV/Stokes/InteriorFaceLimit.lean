/-
The integrand of a face in the interior in straight coordinates.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.BoundaryFaces.CollapseLimit
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.FaceInduction
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.InteriorFaces.FormLimit
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.InteriorSliceChange
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# The integrand of a face in the interior

The face of a cluster in the interior is defined in the chart at the point of collapse, its density
in straight coordinates in the chart at the base.  At small scale the relative positions of the
first are those of the second changed by the differential of the change of charts, up to a scale,
and the velocities differ by a triangular map.  So the limit of the integrand on the part of a
slice carried to a given slice is the density there times the determinant of the change of slices.

* `BVBFV.fderiv_interiorBlowup_apply`: the differential of the blown-up coordinates.
* `BVBFV.tendsto_interiorClusterFace_integrand`: the limit.
-/

open Module Set Filter Function
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n k m j kOut : ℕ} (σ : Fin (j + 2) ⊕ Fin kOut ≃ Fin k)

/-- The differential of the blown-up coordinates at a cluster in the interior. -/
theorem fderiv_interiorBlowup_apply (t r : ℝ) (b o : ConfigurationVector n (kOut + 1) m)
    (s v : Fin (j + 1) → EuclideanSpace ℝ (Fin (n + 1))) :
    fderiv ℝ (interiorBlowup σ) (t, (b, s)) (r, (o, v)) =
      interiorModelMap σ 1 (o, t • v + r • s) := by
  set D := fderiv ℝ (interiorBlowup (n := n) (m := m) σ) (t, (b, s)) with hD
  have h1 : D (1, 0) = interiorModelMap σ 1 (0, s) := by
    have ha := ((contDiff_interiorBlowup (r := 1) σ).differentiable one_ne_zero
      (t, (b, s))).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id t).prodMk (hasDerivAt_const t ((b, s) : InteriorModel n j kOut m)))
    have hb : HasDerivAt (fun a => interiorBlowup σ (a, (b, s)))
        (interiorModelMap σ 1 ((0 : ConfigurationVector n (kOut + 1) m), s)) t := by
      refine HasDerivAt.congr_of_eventuallyEq ?_
        (Eventually.of_forall fun a => interiorModelMap_eq_add σ a b s)
      simpa using ((hasDerivAt_id t).smul_const
        (interiorModelMap σ 1 ((0 : ConfigurationVector n (kOut + 1) m), s))).const_add
          (interiorModelMap σ 0 (b, 0))
    exact ha.unique hb
  have hsplit : ((r, (o, v)) : ℝ × InteriorModel n j kOut m) = (0, (o, v)) + r • (1, 0) := by
    simp
  rw [hsplit, map_add, map_smul, h1, hD, fderiv_interiorBlowup_zero, ← map_smul,
    interiorModelMap_eq_add σ t o v, interiorModelMap_eq_add σ 1 o, one_smul, add_assoc,
    ← map_smul, ← map_add]
  simp

/-- The first coordinates of the scaled configuration with a difference of relative positions. -/
theorem interiorModelMap_one_smul (t : ℝ) (b : ConfigurationVector n (kOut + 1) m)
    (s : Fin (j + 1) → EuclideanSpace ℝ (Fin (n + 1))) :
    interiorModelMap σ 1 (b, t • s) = interiorModelMap σ t (b, s) := by
  rw [interiorModelMap_smul, one_mul]

variable {P : PolarisedManifold n} {x₀ : Fin k → P.M} {y₀ : Fin m → P.N} {z₀ : P.M}
  {G : GaugeData n P.M P.N} {S : List (PointFactor n k m P.M P.N)} {σ}

section Path

variable {b : ConfigurationVector n (kOut + 1) m} {x : P.M} {ε : ℝ}
  {u : ConfigurationVector n j 1}

/-- The change of charts at the point of collapse. -/
private theorem chartChange_inverse (hx : x ∈ (extChartAt (𝓡∂ (n + 1)) z₀).source)
    (v : EuclideanSpace ℝ (Fin (n + 1))) :
    tangentCoordChange (𝓡∂ (n + 1)) x z₀ x (tangentCoordChange (𝓡∂ (n + 1)) z₀ x x v) = v := by
  rw [tangentCoordChange_comp ⟨⟨hx, mem_extChartAt_source x⟩, hx⟩, tangentCoordChange_self hx]

/-- The point of collapse lies in the chart at the base. -/
private theorem collapsePoint_mem_source
    (hb : b ∈ straightInterior P (Fin.cons z₀ (outerBulk P x₀ σ)) y₀)
    (hx : x = straightBulk P (Fin.cons z₀ (outerBulk P x₀ σ)) b 0) :
    x ∈ (extChartAt (𝓡∂ (n + 1)) z₀).source ∧ extChartAt (𝓡∂ (n + 1)) z₀ x = b.1 0 := by
  have hb0 : b.1 0 ∈ (extChartAt (𝓡∂ (n + 1)) z₀).target := hb.1.1.1 0
  have hxe : x = (extChartAt (𝓡∂ (n + 1)) z₀).symm (b.1 0) := hx
  rw [hxe]
  exact ⟨(extChartAt (𝓡∂ (n + 1)) z₀).map_target hb0,
    (extChartAt (𝓡∂ (n + 1)) z₀).right_inv hb0⟩

/-- The inverse change of charts. -/
private theorem chartChange_leftInverse (hx : x ∈ (extChartAt (𝓡∂ (n + 1)) z₀).source)
    (v : EuclideanSpace ℝ (Fin (n + 1))) :
    tangentCoordChange (𝓡∂ (n + 1)) z₀ x x (tangentCoordChange (𝓡∂ (n + 1)) x z₀ x v) = v := by
  rw [tangentCoordChange_comp ⟨⟨mem_extChartAt_source x, hx⟩, mem_extChartAt_source x⟩,
    tangentCoordChange_self (mem_extChartAt_source x)]

/-- In straight coordinates the points of a collapse are given by relative positions tending to
the changed ones, and their velocities by linear maps with limits. -/
private theorem exists_interiorPath (hbase : (x₀, y₀) ∈ interiorLocus P σ)
    (hz₀ : z₀ = x₀ (σ (Sum.inl 0)))
    (hb : b ∈ straightInterior P (Fin.cons z₀ (outerBulk P x₀ σ)) y₀)
    (hcol : interiorModelMap σ 0 (b, 0) ∈ straightRegion P x₀ y₀)
    (hx : x = straightBulk P (Fin.cons z₀ (outerBulk P x₀ σ)) b 0)
    (hu : u ∈ interiorDomain ε) :
    let A : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
      tangentCoordChange (𝓡∂ (n + 1)) x z₀ x
    let slice : ConfigurationVector n j 1 →L[ℝ] (Fin (j + 1) → EuclideanSpace ℝ (Fin (n + 1))) :=
      (interiorSliceCone 0).comp (ContinuousLinearMap.inr ℝ ℝ _)
    ∃ (s : ℝ → Fin (j + 1) → EuclideanSpace ℝ (Fin (n + 1)))
      (Y : ℝ → ConfigurationVector n j 1 →L[ℝ] (Fin (j + 1) → EuclideanSpace ℝ (Fin (n + 1))))
      (Z : ℝ → ConfigurationVector n (kOut + 1) m →L[ℝ]
        (Fin (j + 1) → EuclideanSpace ℝ (Fin (n + 1)))),
      Tendsto s (𝓝[>] 0) (𝓝 (relativePositionsMap A (interiorSlice ε u))) ∧
      Tendsto Y (𝓝[>] 0) (𝓝 ((relativePositionsMap A).comp slice)) ∧
      Tendsto Z (𝓝[>] 0) (𝓝 0) ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ),
        interiorModelMap σ t (b, s t) ∈ straightInterior P x₀ y₀ ∧
        interiorClusterPoints σ (straightBulk P (Fin.cons z₀ (outerBulk P x₀ σ)) b) ε t u =
          straightBulk P x₀ (interiorModelMap σ t (b, s t)) ∧
        ∀ o η, interiorClusterDeriv σ x ε t u
            (straightTangent P (Fin.cons z₀ (outerBulk P x₀ σ)) y₀ b o, η) =
          straightTangent P x₀ y₀ (interiorModelMap σ t (b, s t))
            (interiorModelMap σ 1 (o, Z t o + t • Y t η)) := by
  intro A slice
  -- the chart at the base and the chart at the point of collapse
  set c := extChartAt (𝓡∂ (n + 1)) x x
  set e := extChartAt (𝓡∂ (n + 1)) z₀
  set φ : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) :=
    e ∘ (extChartAt (𝓡∂ (n + 1)) x).symm
  obtain ⟨hsrc, hex⟩ := collapsePoint_mem_source hb hx
  have hint : (𝓡∂ (n + 1)).IsInteriorPoint x := by
    rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint,
      Manifold.HalfSpace.isBoundaryPoint_iff_extChartAt_apply_zero
        (by rwa [extChartAt_source] at hsrc)]
    show ¬e x 0 = 0
    rw [hex]
    exact (hb.2 0).ne'
  set r : Fin (j + 2) → EuclideanSpace ℝ (Fin (n + 1)) := interiorRelative ε u
  set p : ℝ → Fin (j + 2) → P.M := fun t i => interiorPoints x ε t (0, u) i
  have hp : ∀ i, Tendsto (fun t => p t i) (𝓝[>] 0) (𝓝 x) := fun i =>
    tendsto_interiorPoints hint ε u i
  have hp0 : ∀ t, p t 0 = x := fun t => by
    show (extChartAt (𝓡∂ (n + 1)) x).symm (c + 0 + t • interiorRelative ε u 0) = x
    rw [show interiorRelative ε u 0 = 0 from rfl, smul_zero, add_zero, add_zero]
    exact extChartAt_to_inv x
  have hφ : HasFDerivAt φ A c :=
    (hasFDerivWithinAt_tangentCoordChange ⟨mem_extChartAt_source x, hsrc⟩).hasFDerivAt
      (mem_interior_iff_mem_nhds.1 hint)
  have hφc : φ c = b.1 0 := by
    show e ((extChartAt (𝓡∂ (n + 1)) x).symm (extChartAt (𝓡∂ (n + 1)) x x)) = b.1 0
    rw [extChartAt_to_inv]
    exact hex
  have hline : ∀ i, HasDerivAt (fun t : ℝ => φ (c + t • r i)) (A (r i)) 0 := fun i => by
    have h : HasDerivAt (fun t : ℝ => c + t • r i) (r i) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (r i)).const_add c
    exact (show HasFDerivAt φ A (c + (0 : ℝ) • r i) by simpa using hφ).comp_hasDerivAt 0 h
  set Q : ℝ → Fin (j + 1) → EuclideanSpace ℝ (Fin (n + 1)) := fun t i =>
    φ (c + t • r i.succ) - b.1 0
  set T : ℝ → Fin (j + 1) → EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    fun t i => tangentCoordChange (𝓡∂ (n + 1)) x z₀ (p t i.succ)
  set B : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    tangentCoordChange (𝓡∂ (n + 1)) z₀ x x
  have hT : ∀ i, Tendsto (fun t => T t i) (𝓝[>] 0) (𝓝 A) := fun i =>
    ((continuousOn_tangentCoordChange x z₀).continuousAt
      (((isOpen_extChartAt_source x).inter (isOpen_extChartAt_source z₀)).mem_nhds
        ⟨mem_extChartAt_source x, hsrc⟩)).tendsto.comp (hp i.succ)
  refine ⟨fun t => t⁻¹ • Q t,
    fun t => (ContinuousLinearMap.pi fun i => (T t i).comp (ContinuousLinearMap.proj i)).comp slice,
    fun t => ContinuousLinearMap.pi fun i =>
      ((T t i).comp B - ContinuousLinearMap.id ℝ _).comp
        ((ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.fst ℝ _ _)), ?_, ?_, ?_, ?_⟩
  · -- the relative positions
    refine tendsto_pi_nhds.2 fun i => ?_
    have h := (hasDerivAt_iff_tendsto_slope_zero.1 (hline i.succ)).mono_left
      (nhdsWithin_mono 0 fun t (ht : 0 < t) => ht.ne')
    have e1 : relativePositionsMap A (interiorSlice ε u) i = A (r i.succ) := by
      simp [relativePositionsMap, interiorSlice, r, Fin.tail]
    rw [e1]
    refine h.congr fun t => ?_
    simp [Q, hφc]
  · refine tendsto_clm_of_apply fun η => tendsto_pi_nhds.2 fun i => ?_
    exact ((ContinuousLinearMap.apply ℝ _ (slice η i)).continuous.tendsto A).comp (hT i)
  · refine tendsto_clm_of_apply fun o => tendsto_pi_nhds.2 fun i => ?_
    have h := (((ContinuousLinearMap.apply ℝ _ (B (o.1 0))).continuous.tendsto A).comp
      (hT i)).sub (tendsto_const_nhds (x := o.1 0))
    have h0 : A (B (o.1 0)) - o.1 0 = 0 := sub_eq_zero.2 (chartChange_inverse hsrc _)
    have h' : Tendsto (fun t => T t i (B (o.1 0)) - o.1 0) (𝓝[>] 0)
        (𝓝 (A (B (o.1 0)) - o.1 0)) := h
    rw [h0] at h'
    exact h'
  -- the configurations at small scale
  set γ : ℝ → ConfigurationVector n k m := fun t => interiorModelMap σ 1 (b, Q t)
  have hγt : ∀ t, 0 < t → interiorModelMap σ t (b, t⁻¹ • Q t) = γ t := fun t ht => by
    rw [← interiorModelMap_one_smul, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
  have hQ0 : Q 0 = 0 := funext fun i => by simp [Q, hφc]
  have hγ0 : γ 0 = interiorModelMap σ 0 (b, 0) := by
    simp only [γ, hQ0]
    rw [← interiorModelMap_one_smul σ 0 b 0, smul_zero]
  have hγ : ContinuousAt γ 0 :=
    (interiorModelMap σ 1).continuous.continuousAt.comp (continuousAt_const.prodMk
      (continuousAt_pi.2 fun i => (hline i.succ).continuousAt.sub continuousAt_const))
  have hAinj : Injective A := fun v v' h =>
    (chartChange_leftInverse hsrc v).symm.trans ((congrArg B h).trans
      (chartChange_leftInverse hsrc v'))
  set s₀ := relativePositionsMap A (interiorSlice ε u)
  have hs₀ : ((0 : ℝ), b, s₀) ∈ interiorBlowupRegion σ P x₀ y₀ z₀ := by
    refine ⟨le_rfl, ?_, hb, ?_, fun h => absurd h (lt_irrefl _)⟩
    · have he : (Fin.cons 0 s₀ : Fin (j + 2) → _) = A ∘ r := funext fun i => by
        obtain rfl | ⟨i, rfl⟩ := i.eq_zero_or_eq_succ <;>
          simp [s₀, r, relativePositionsMap, interiorSlice, interiorRelative]
      show Injective (Fin.cons 0 s₀ : Fin (j + 2) → _)
      rw [he]
      exact hAinj.comp hu
    · rwa [interiorBlowup, interiorModelMap_eq_add, zero_smul, add_zero]
  have hblow0 : interiorBlowup σ ((0 : ℝ), b, s₀) = γ 0 := by
    rw [hγ0, interiorBlowup, interiorModelMap_eq_add, zero_smul, add_zero]
  have hinterior : ∀ᶠ t in 𝓝[>] (0 : ℝ), γ t ∈ straightInterior P x₀ y₀ := by
    refine eventually_mem_straightInterior hγ (hγ0 ▸ hcol) (fun c => hb.1.2.1 c) (fun i => ?_)
      fun q q' hne => ?_
    · have hcont : ContinuousAt (fun t => (γ t).1 i 0) 0 :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).continuous.comp
          ((continuous_apply i).comp continuous_fst :
            Continuous fun v : ConfigurationVector n k m => v.1 i)).continuousAt.comp hγ
      refine nhdsWithin_le_nhds (hcont.eventually_const_lt ?_)
      show 0 < (γ 0).1 i 0
      rw [hγ0]
      obtain ⟨v | v, rfl⟩ := σ.surjective i
      · simpa [interiorModelMap_fst_inl] using hb.2 0
      · simpa [interiorModelMap_fst_inr] using hb.2 v.succ
    by_cases h : ∃ a a' : Fin (j + 2),
        Sum.inl (σ (Sum.inl a)) = q ∧ Sum.inl (σ (Sum.inl a')) = q'
    · obtain ⟨a, a', rfl, rfl⟩ := h
      refine Or.inr ⟨(hbase a).trans (hbase a').symm, ?_⟩
      have hne' : a ≠ a' := fun h => hne (h ▸ rfl)
      have hs : Tendsto (fun t => t⁻¹ • Q t) (𝓝[>] 0) (𝓝 s₀) := by
        refine tendsto_pi_nhds.2 fun i => ?_
        have h := (hasDerivAt_iff_tendsto_slope_zero.1 (hline i.succ)).mono_left
          (nhdsWithin_mono 0 fun t (ht : 0 < t) => ht.ne')
        refine ((?_ : s₀ i = A (r i.succ)) ▸ h).congr fun t => by simp [Q, hφc]
        simp [s₀, relativePositionsMap, interiorSlice, r, Fin.tail]
      have hcons : Tendsto (fun t => (Fin.cons 0 (t⁻¹ • Q t) : Fin (j + 2) → _)) (𝓝[>] 0)
          (𝓝 (Fin.cons 0 s₀)) :=
        ((continuous_pi fun i => by
          obtain rfl | ⟨i, rfl⟩ := i.eq_zero_or_eq_succ
          · simpa using continuous_const
          · simpa using continuous_apply i :
          Continuous fun s : Fin (j + 1) → EuclideanSpace ℝ (Fin (n + 1)) =>
            (Fin.cons 0 s : Fin (j + 2) → EuclideanSpace ℝ (Fin (n + 1)))).tendsto s₀).comp hs
      filter_upwards [self_mem_nhdsWithin, (((continuous_apply a).tendsto _).comp hcons
        |>.prodMk_nhds (((continuous_apply a').tendsto _).comp hcons)).eventually
          ((isOpen_ne_fun continuous_fst continuous_snd).eventually_mem (hs₀.2.1.ne hne'))]
        with t (ht : 0 < t) hd he
      simp only [configurationPosition_inl, ← hγt t ht, interiorModelMap_fst_inl,
        interiorModelBulk_apply] at he
      exact hd (smul_right_injective _ ht.ne' (add_left_cancel he))
    · push Not at h
      exact Or.inl (hblow0 ▸ configurationPoint_interiorBlowup_ne hbase hz₀ hs₀ hne
        fun a a' haa => h a a' haa.1 haa.2)
  have hpsrc : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i,
      p t i ∈ e.source ∧ p t i ∈ (extChartAt (𝓡∂ (n + 1)) x).source :=
    eventually_all.2 fun i => (hp i).eventually
      (((isOpen_extChartAt_source z₀).inter (isOpen_extChartAt_source x)).eventually_mem
        ⟨hsrc, mem_extChartAt_source x⟩)
  filter_upwards [self_mem_nhdsWithin, hinterior, hpsrc,
    eventually_mfderiv_interiorPoints hint ε u] with t (ht : 0 < t) hmem hsrct hderiv
  rw [hγt t ht]
  have hcentre : ∀ i, x₀ (σ (Sum.inl i)) = z₀ := fun i => (hbase i).trans hz₀.symm
  have hpt : ∀ i, straightBulk P x₀ (γ t) (σ (Sum.inl i)) = p t i := fun i => by
    have hpos : (γ t).1 (σ (Sum.inl i)) = e (p t i) := by
      simp only [γ, interiorModelMap_fst_inl, one_smul, interiorModelBulk_apply]
      obtain rfl | ⟨i, rfl⟩ := i.eq_zero_or_eq_succ
      · simp [hp0]
        exact hex.symm
      · simp [Q, φ, p, interiorPoints, r, c]
    rw [show straightBulk P x₀ (γ t) (σ (Sum.inl i)) =
      (extChartAt (𝓡∂ (n + 1)) (x₀ (σ (Sum.inl i)))).symm ((γ t).1 (σ (Sum.inl i))) from rfl,
      hpos, hcentre]
    exact e.left_inv (hsrct i).1
  have houter : ∀ i, straightBulk P x₀ (γ t) (σ (Sum.inr i)) =
      straightBulk P (Fin.cons z₀ (outerBulk P x₀ σ)) b i.succ := fun i => by
    simp [straightBulk, configurationBulkPoint, γ, interiorModelMap_fst_inr]
  refine ⟨hmem, funext fun v => ?_, fun o η => Prod.ext (funext fun v => ?_) rfl⟩
  · obtain ⟨i | i, rfl⟩ := σ.surjective v
    · rw [hpt]
      simp [interiorClusterPoints, p, hx]
    · rw [houter]
      simp [interiorClusterPoints, Fin.tail]
  · obtain ⟨i | i, rfl⟩ := σ.surjective v
    · simp only [interiorClusterDeriv, straightTangent, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.pi_apply, Equiv.symm_apply_apply, Sum.elim_inl, hderiv i, hpt,
        ContinuousLinearMap.comp_apply, hcentre, interiorModelMap_fst_inl,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.proj_apply, interiorPointDeriv,
        add_apply, smul_apply, ContinuousLinearMap.coe_snd', one_smul, interiorModelBulk_apply,
        ← hx]
      obtain rfl | ⟨i, rfl⟩ := i.eq_zero_or_eq_succ
      · simp only [interiorRelativeDeriv, Fin.cons_zero, smul_zero, add_zero, zero_apply]
        rw [show interiorPoints x ε t (0, u) 0 = x from hp0 t,
          tangentCoordChange_self (mem_extChartAt_source x), hp0 t]
      · have hcomp : ∀ w, tangentCoordChange (𝓡∂ (n + 1)) z₀ (p t i.succ) (p t i.succ)
            (T t i w) = tangentCoordChange (𝓡∂ (n + 1)) x (p t i.succ) (p t i.succ) w := fun w =>
          tangentCoordChange_comp
            ⟨⟨(hsrct i.succ).2, (hsrct i.succ).1⟩, mem_extChartAt_source _⟩
        have hR : interiorRelativeDeriv i.succ η = slice η i := by
          refine Fin.cases ?_ (fun v => ?_) i
          · ext l
            refine Fin.cases ?_ (fun l => ?_) l <;>
              simp [slice, interiorRelativeDeriv, interiorSliceCone_apply, interiorSlice,
                interiorRelative]
          · simp [slice, interiorRelativeDeriv, interiorSliceCone_apply, interiorSlice,
              interiorRelative]
        simp only [Fin.cons_succ, Pi.add_apply, Pi.smul_apply, ContinuousLinearMap.pi_apply,
          ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.id_apply,
          ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_fst', hR]
        rw [← add_assoc, add_sub_cancel, ← map_smul, ← map_add]
        exact (hcomp _).symm
    · simp only [interiorClusterDeriv, straightTangent, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.pi_apply, Equiv.symm_apply_apply, Sum.elim_inr, houter,
        ContinuousLinearMap.comp_apply, interiorModelMap_fst_inr, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.proj_apply]
      rfl

end Path

/-- A form of top degree at the images of a frame changed by a linear map. -/
private theorem alternatingMap_frame_det {ι E F : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F] (e : Basis ι ℝ E)
    (Ω : F [⋀^ι]→ₗ[ℝ] ℝ) (J : E →ₗ[ℝ] F) (K : E →ₗ[ℝ] E) :
    Ω (fun i => J (K (e i))) = LinearMap.det K * Ω (fun i => J (e i)) := by
  have h := congrArg (fun f => f (K ∘ e)) (Ω.compLinearMap J |>.eq_smul_basis_det e)
  simp only [AlternatingMap.smul_apply, Basis.det_comp, Basis.det_self, mul_one,
    AlternatingMap.compLinearMap_apply, smul_eq_mul] at h
  rw [mul_comm]
  exact h

/-- A triangular map of a product has the determinant of its diagonal. -/
private theorem det_triangular {U V : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup V]
    [Module ℝ V] [FiniteDimensional ℝ U] [FiniteDimensional ℝ V]
    (L : U →ₗ[ℝ] U) (β : U →ₗ[ℝ] V) (C : V →ₗ[ℝ] V) :
    LinearMap.det ((L.comp (LinearMap.fst ℝ U V)).prod
        (β.comp (LinearMap.fst ℝ U V) + C.comp (LinearMap.snd ℝ U V))) =
      LinearMap.det L * LinearMap.det C := by
  let N : (U × V) →ₗ[ℝ] (U × V) := (LinearMap.inr ℝ U V).comp (β.comp (LinearMap.fst ℝ U V))
  have h : (L.comp (LinearMap.fst ℝ U V)).prod
      (β.comp (LinearMap.fst ℝ U V) + C.comp (LinearMap.snd ℝ U V)) =
      (L.prodMap C) + N := by
    ext x <;> simp [N]
  let b₁ := Module.finBasis ℝ U
  let b₂ := Module.finBasis ℝ V
  rw [h, ← LinearMap.det_toMatrix (b₁.prod b₂)]
  have hM : LinearMap.toMatrix (b₁.prod b₂) (b₁.prod b₂) (L.prodMap C + N) =
      Matrix.fromBlocks (LinearMap.toMatrix b₁ b₁ L) 0 (LinearMap.toMatrix b₁ b₂ β)
        (LinearMap.toMatrix b₂ b₂ C) := by
    ext (i | i) (l | l) <;> simp [LinearMap.toMatrix_apply, N]
  rw [hM, Matrix.det_fromBlocks_zero₁₂, LinearMap.det_toMatrix, LinearMap.det_toMatrix]

/-- The velocities of relative positions of the slice `ε'` at a scale. -/
private theorem fderiv_interiorBlowup_slice {ε' t : ℝ} (hε' : ε' * ε' = 1) (ht : t ≠ 0)
    (Ψ : ConfigurationVector n j 1) (b o : ConfigurationVector n (kOut + 1) m)
    (δ : Fin (j + 1) → EuclideanSpace ℝ (Fin (n + 1))) :
    fderiv ℝ (interiorBlowup σ) (t, b, interiorSlice ε' Ψ) (ε' * sliceHeight δ, (o,
        interiorSliceCone 0 ((0 : ℝ), t⁻¹ • (sliceCoordinates δ - (ε' * sliceHeight δ) • Ψ)))) =
      interiorModelMap σ 1 (o, δ) := by
  rw [fderiv_interiorBlowup_apply, ← interiorSliceCone_inr ε', ← interiorSliceCone_one,
    ← map_smul, ← map_smul, ← map_add]
  refine congrArg (interiorModelMap σ 1) (Prod.ext rfl ?_)
  conv_rhs => rw [← interiorSliceCone_coordinates hε' δ]
  refine congrArg _ ?_
  simp [smul_smul, mul_inv_cancel₀ ht]

/-- The velocity on the slice `ε'` of positions moving by `Z` with an outer configuration, times
the scale. -/
private def sliceShift (ε' ρ : ℝ) (Ψ : ConfigurationVector n j 1)
    (Z : ConfigurationVector n (kOut + 1) m →L[ℝ] (Fin (j + 1) → EuclideanSpace ℝ (Fin (n + 1)))) :
    ConfigurationVector n (kOut + 1) m →L[ℝ] ConfigurationVector n j 1 :=
  ρ⁻¹ • (sliceCoordinates.comp Z - (ε' • sliceHeight.comp Z).smulRight Ψ)

/-- The blown-up velocities at scale `t` of positions moving by `Z` and by `t` times `Y`, in terms
of the velocities on the slice `ε'`. -/
private def sliceVelocity (ε' t ρ : ℝ) (Ψ : ConfigurationVector n j 1)
    (Y : ConfigurationVector n j 1 →L[ℝ] (Fin (j + 1) → EuclideanSpace ℝ (Fin (n + 1))))
    (Z : ConfigurationVector n (kOut + 1) m →L[ℝ] (Fin (j + 1) → EuclideanSpace ℝ (Fin (n + 1)))) :
    (ConfigurationVector n (kOut + 1) m × ConfigurationVector n j 1) →L[ℝ]
      ℝ × InteriorModel n j kOut m :=
  (ε' • (sliceHeight.comp Z).comp (ContinuousLinearMap.fst ℝ _ _) +
    ε' • (sliceHeight.comp Y).comp ((projectiveDeriv ε' ρ Ψ Y).inverse.comp
      (t • ContinuousLinearMap.snd ℝ _ _ -
        (sliceShift ε' ρ Ψ Z).comp (ContinuousLinearMap.fst ℝ _ _)))).prod
    ((ContinuousLinearMap.fst ℝ _ _).prod
      (((interiorSliceCone 0).comp (ContinuousLinearMap.inr ℝ ℝ _)).comp
        (ContinuousLinearMap.snd ℝ _ _)))

/-- The velocities of positions at a scale are the blown-up ones of a triangular map. -/
private theorem fderiv_interiorBlowup_sliceVelocity {ε' t ρ : ℝ} (hε' : ε' * ε' = 1) (ht : t ≠ 0)
    (hρ : ρ ≠ 0) (Ψ : ConfigurationVector n j 1) (b o : ConfigurationVector n (kOut + 1) m)
    (η : ConfigurationVector n j 1)
    (Y : ConfigurationVector n j 1 →L[ℝ] (Fin (j + 1) → EuclideanSpace ℝ (Fin (n + 1))))
    (Z : ConfigurationVector n (kOut + 1) m →L[ℝ] (Fin (j + 1) → EuclideanSpace ℝ (Fin (n + 1))))
    (hinv : (projectiveDeriv ε' ρ Ψ Y).IsInvertible) :
    fderiv ℝ (interiorBlowup σ) (t * ρ, b, interiorSlice ε' Ψ)
        (sliceVelocity ε' t ρ Ψ Y Z
          (o, t⁻¹ • sliceShift ε' ρ Ψ Z o + projectiveDeriv ε' ρ Ψ Y η)) =
      interiorModelMap σ 1 (o, Z o + t • Y η) := by
  set γ := sliceShift ε' ρ Ψ Z o with hγ
  set v := t⁻¹ • γ + projectiveDeriv ε' ρ Ψ Y η with hvdef
  have hv : v = (t * ρ)⁻¹ • (sliceCoordinates (Z o + t • Y η) -
      (ε' * sliceHeight (Z o + t • Y η)) • Ψ) := by
    simp only [hvdef, hγ, sliceShift, projectiveDeriv, smul_apply, sub_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply, map_add, map_smul,
      smul_eq_mul]
    match_scalars <;> field_simp
    ring
  have hh : sliceHeight (Z o) + sliceHeight (Y ((projectiveDeriv ε' ρ Ψ Y).inverse (t • v - γ))) =
      sliceHeight (Z o + t • Y η) := by
    rw [hvdef, smul_add, smul_smul, mul_inv_cancel₀ ht, one_smul, add_sub_cancel_left, map_smul,
      hinv.inverse_apply_self, map_smul, map_add]
  have hJ : sliceVelocity ε' t ρ Ψ Y Z (o, v) =
      (ε' * sliceHeight (Z o) +
        ε' * sliceHeight (Y ((projectiveDeriv ε' ρ Ψ Y).inverse (t • v - γ))),
        (o, interiorSliceCone 0 ((0 : ℝ), v))) := rfl
  rw [hJ, ← mul_add, hh, hv]
  exact fderiv_interiorBlowup_slice hε' (mul_ne_zero ht hρ) Ψ b o _

/-- The product of the extended factors on variable vectors. -/
private theorem exists_extendedValue (heta : IsSmoothOnTwoPoints P G.eta)
    (hbase : (x₀, y₀) ∈ interiorLocus P σ) (hz₀ : z₀ = x₀ (σ (Sum.inl 0)))
    (hS : ∀ f ∈ S, f.IsRegular) :
    ∃ g : (ℝ × InteriorModel n j kOut m) ×
        (Fin (((kOut + 1) * (n + 1) + m * n) + (j * (n + 1) + 1 * n)) →
          ℝ × InteriorModel n j kOut m) → ℝ,
      ContinuousOn g (interiorBlowupRegion σ P x₀ y₀ z₀ ×ˢ univ) ∧
      (∀ z, ∃ Ω : (ℝ × InteriorModel n j kOut m)
          [⋀^Fin (((kOut + 1) * (n + 1) + m * n) + (j * (n + 1) + 1 * n))]→ₗ[ℝ] ℝ,
        ∀ fr, g (z, fr) = Ω fr) ∧
      (∀ z ∈ interiorBlowupRegion σ P x₀ y₀ z₀, 0 < z.1 → ∀ fr,
        wedgeValue (S.map fun f => (⟨f.degree,
            straightValue P x₀ y₀ G (interiorBlowup σ z) f⟩ : HomForm (ConfigurationVector n k m)))
          (fderiv ℝ (interiorBlowup σ) z ∘ fr) = g (z, fr)) ∧
      ∀ (ε : ℝ) (b : ConfigurationVector n (kOut + 1) m) (u : ConfigurationVector n j 1),
        ((0 : ℝ), b, interiorSlice ε u) ∈ interiorBlowupRegion σ P x₀ y₀ z₀ →
          interiorDensity σ P x₀ y₀ G S ε (b, u) =
            g ((0, b, interiorSlice ε u), interiorDensityFrame) := by
  obtain ⟨g, hg, hval⟩ := exists_extendedForm (G := G) heta hbase hz₀ hS
    (((kOut + 1) * (n + 1) + m * n) + (j * (n + 1) + 1 * n))
  set R := interiorBlowupRegion σ P x₀ y₀ z₀
  have hg' : ContinuousOn (fun z : (ℝ × InteriorModel n j kOut m) ×
      (Fin _ → ℝ × InteriorModel n j kOut m) => g z.1 z.2) (R ×ˢ univ) :=
    continuous_eval.comp_continuousOn
      ((hg.comp continuous_fst.continuousOn fun z hz => hz.1).prodMk continuous_snd.continuousOn)
  refine ⟨fun z => g z.1 z.2, hg', fun z => ⟨(g z).toAlternatingMap, fun _ => rfl⟩, hval,
    fun ε b u hz => ?_⟩
  refine tendsto_nhds_unique
    ((exists_interiorDensity_limit (G := G) heta hbase hz₀ hS ε).2 (b, u) hz) ?_
  have hev := eventually_mem_interiorBlowupRegion hbase hz₀ hz
  have ht : Tendsto (fun t : ℝ => (((t, b, interiorSlice ε u) : ℝ × InteriorModel n j kOut m),
      interiorDensityFrame (n := n) (j := j) (kOut := kOut) (m := m))) (𝓝[>] 0)
      (𝓝[R ×ˢ univ] ((0, b, interiorSlice ε u), interiorDensityFrame)) :=
    tendsto_nhdsWithin_iff.2 ⟨((continuous_id.prodMk continuous_const).prodMk
      continuous_const).tendsto' 0 _ rfl |>.mono_left nhdsWithin_le_nhds,
      hev.mono fun t h => ⟨h, mem_univ _⟩⟩
  refine ((hg' (_, _) ⟨hz, mem_univ _⟩).tendsto.comp ht).congr' ?_
  filter_upwards [hev, self_mem_nhdsWithin] with t hR (ht : 0 < t)
  exact (hval _ hR ht _).symm

/-- **The integrand of a face in the interior at scale zero**, on the part of the slice `ε` which
the change of charts carries to the slice `ε'`. -/
theorem tendsto_interiorClusterFace_integrand (hincl : G.incl = P.incl)
    (heta : IsSmoothOnTwoPoints P G.eta) (hbase : (x₀, y₀) ∈ interiorLocus P σ)
    (hz₀ : z₀ = x₀ (σ (Sum.inl 0))) (hS : ∀ f ∈ S, f.IsRegular)
    {b : ConfigurationVector n (kOut + 1) m}
    (hb : b ∈ straightInterior P (Fin.cons z₀ (outerBulk P x₀ σ)) y₀)
    (hcol : interiorModelMap σ 0 (b, 0) ∈ straightRegion P x₀ y₀) {x : P.M}
    (hx : x = straightBulk P (Fin.cons z₀ (outerBulk P x₀ σ)) b 0) {ε ε' : ℝ}
    (hε : ε * ε = 1) (hε' : ε' * ε' = 1) {u : ConfigurationVector n j 1}
    (hu : u ∈ sliceChangeDomain (show EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ]
      EuclideanSpace ℝ (Fin (n + 1)) from tangentCoordChange (𝓡∂ (n + 1)) x z₀ x) ε ε')
    (w : Fin ((kOut + 1) * (n + 1) + m * n) → ConfigurationVector n (kOut + 1) m) :
    Tendsto (fun t =>
      wedgeValue (valueList G S
          (interiorClusterPoints σ (straightBulk P (Fin.cons z₀ (outerBulk P x₀ σ)) b) ε t u)
          (straightBoundary P y₀ b))
        (interiorClusterDeriv σ x ε t u ∘ Fin.append
          (fun i => (straightTangent P (Fin.cons z₀ (outerBulk P x₀ σ)) y₀ b (w i), 0))
          fun i => (0, configurationBasis n j 1 i))) (𝓝[>] 0)
      (𝓝 ((sliceChangeDeriv (show EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ]
          EuclideanSpace ℝ (Fin (n + 1)) from tangentCoordChange (𝓡∂ (n + 1)) x z₀ x) ε ε' u).det *
        ((configurationBasis n (kOut + 1) m).det w * interiorDensity σ P x₀ y₀ G S ε'
          (b, sliceChange (show EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))
            from tangentCoordChange (𝓡∂ (n + 1)) x z₀ x) ε ε' u)))) := by
  classical
  set A : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    show EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) from
      tangentCoordChange (𝓡∂ (n + 1)) x z₀ x
  obtain ⟨s, Y, Z, hs, hY, hZ, hev⟩ := exists_interiorPath hbase hz₀ hb hcol hx hu.1
  set ρ₀ := sliceChangeScale A ε ε' u
  have hρ₀ : 0 < ρ₀ := hu.2
  set Ψ₀ := sliceChange A ε ε' u
  -- scale and coordinates on the slice
  set ρ : ℝ → ℝ := fun t => ε' * sliceHeight (s t)
  have hρ : Tendsto ρ (𝓝[>] 0) (𝓝 ρ₀) :=
    ((sliceHeight.continuous.tendsto _).comp hs).const_mul ε'
  set Ψ : ℝ → ConfigurationVector n j 1 := fun t => (ρ t)⁻¹ • sliceCoordinates (s t)
  have hΨ : Tendsto Ψ (𝓝[>] 0) (𝓝 Ψ₀) :=
    (hρ.inv₀ hρ₀.ne').smul ((sliceCoordinates.continuous.tendsto _).comp hs)
  set C : ℝ → ConfigurationVector n j 1 →L[ℝ] ConfigurationVector n j 1 := fun t =>
    projectiveDeriv ε' (ρ t) (Ψ t) (Y t)
  set DΨ := sliceChangeDeriv A ε ε' u
  have hC : Tendsto C (𝓝[>] 0) (𝓝 DΨ) := by
    refine tendsto_clm_of_apply fun η => ?_
    simp only [C, DΨ, sliceChangeDeriv, projectiveDeriv, smul_apply, sub_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply]
    have hYη := ((ContinuousLinearMap.apply ℝ _ η).continuous.tendsto _).comp hY
    exact (hρ.inv₀ hρ₀.ne').smul (((sliceCoordinates.continuous.tendsto _).comp hYη).sub
      ((tendsto_const_nhds.smul ((sliceHeight.continuous.tendsto _).comp hYη)).smul hΨ))
  have hsrc := (collapsePoint_mem_source hb hx).1
  set B : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    tangentCoordChange (𝓡∂ (n + 1)) z₀ x x
  have hBA : ∀ v, B (A v) = v := chartChange_leftInverse hsrc
  have hA0 : LinearMap.det A.toLinearMap ≠ 0 := by
    refine right_ne_zero_of_mul_eq_one (a := LinearMap.det B.toLinearMap) ?_
    rw [← LinearMap.det_comp, show B.toLinearMap ∘ₗ A.toLinearMap = LinearMap.id from
      LinearMap.ext hBA, LinearMap.det_id]
  have hD0 : DΨ.det ≠ 0 := fun h => by
    have hd := det_sliceChangeDeriv (A := A) hε hε' (u := u) hρ₀.ne'
    rw [h, zero_mul] at hd
    exact mul_ne_zero (mul_ne_zero (left_ne_zero_of_mul_eq_one hε)
      (left_ne_zero_of_mul_eq_one hε')) (pow_ne_zero _ hA0) hd.symm
  set e' := DΨ.toContinuousLinearEquivOfDetNeZero hD0
  have he' : (e' : ConfigurationVector n j 1 →L[ℝ] ConfigurationVector n j 1) = DΨ :=
    ContinuousLinearMap.ext fun η => DΨ.toContinuousLinearEquivOfDetNeZero_apply hD0 η
  have hCinv : Tendsto (fun t => (C t).inverse) (𝓝[>] 0)
      (𝓝 (e'.symm : ConfigurationVector n j 1 →L[ℝ] ConfigurationVector n j 1)) := by
    have h := (contDiffAt_map_inverse (n := 0) e').continuousAt.tendsto
    rw [ContinuousLinearMap.inverse_equiv, he'] at h
    exact h.comp hC
  have hinv : ∀ᶠ t in 𝓝[>] (0 : ℝ), (C t).IsInvertible := by
    filter_upwards [(ContinuousLinearMap.continuous_det.tendsto _).comp hC |>.eventually_ne hD0]
      with t ht
    exact ⟨(C t).toContinuousLinearEquivOfDetNeZero ht, ContinuousLinearMap.ext fun η =>
      (C t).toContinuousLinearEquivOfDetNeZero_apply ht η⟩
  -- velocities of the outer configuration carried by the slice
  set γ : ℝ → ConfigurationVector n (kOut + 1) m →L[ℝ] ConfigurationVector n j 1 := fun t =>
    sliceShift ε' (ρ t) (Ψ t) (Z t)
  have hγ : ∀ o, Tendsto (fun t => γ t o) (𝓝[>] 0) (𝓝 0) := fun o => by
    have hZo := ((ContinuousLinearMap.apply ℝ _ o).continuous.tendsto _).comp hZ
    have h := (hρ.inv₀ hρ₀.ne').smul (((sliceCoordinates.continuous.tendsto _).comp hZo).sub
      ((tendsto_const_nhds (x := ε')).smul ((sliceHeight.continuous.tendsto _).comp hZo) |>.smul
        hΨ))
    simpa [γ, sliceShift] using h
  let U := ConfigurationVector n (kOut + 1) m × ConfigurationVector n j 1
  let e : Basis _ ℝ U := ((configurationBasis n (kOut + 1) m).prod
    (configurationBasis n j 1)).reindex finSumFinEquiv
  let slice0 : ConfigurationVector n j 1 →L[ℝ] (Fin (j + 1) → EuclideanSpace ℝ (Fin (n + 1))) :=
    (interiorSliceCone 0).comp (ContinuousLinearMap.inr ℝ ℝ _)
  let J : ℝ → U →L[ℝ] ℝ × InteriorModel n j kOut m := fun t =>
    sliceVelocity ε' t (ρ t) (Ψ t) (Y t) (Z t)
  let K : ℝ → U →ₗ[ℝ] U := fun t =>
    (((configurationBasis n (kOut + 1) m).constr ℝ w).comp (LinearMap.fst ℝ _ _)).prod
      ((t⁻¹ • (γ t).toLinearMap ∘ₗ (configurationBasis n (kOut + 1) m).constr ℝ w).comp
        (LinearMap.fst ℝ _ _) + (C t).toLinearMap.comp (LinearMap.snd ℝ _ _))
  have hJ : ∀ i, Tendsto (fun t => J t (e i)) (𝓝[>] 0)
      (𝓝 (interiorDensityFrame (n := n) (j := j) (kOut := kOut) (m := m) i)) := fun i => by
    have hfr : interiorDensityFrame (n := n) (j := j) (kOut := kOut) (m := m) i =
        (0, ((e i).1, slice0 (e i).2)) := by
      have h0 : interiorSlice (n := n) (j := j) 0 0 = 0 := by
        have h := map_zero (interiorSliceCone (n := n) (j := j) 0)
        rwa [← Prod.mk_zero_zero, interiorSliceCone_apply, zero_mul] at h
      refine Fin.addCases (fun l => ?_) (fun l => ?_) i <;>
        simp [interiorDensityFrame, e, slice0, Basis.prod_apply, interiorSliceCone_apply, h0]
    rw [hfr]
    refine Tendsto.prodMk_nhds ?_ tendsto_const_nhds
    have h1 := ((ContinuousLinearMap.apply ℝ _ (e i).1).continuous.tendsto _).comp hZ
    have h2 : Tendsto (fun t => (C t).inverse (t • (e i).2 - γ t (e i).1)) (𝓝[>] 0) (𝓝 0) := by
      have h0 : Tendsto (fun t : ℝ => t • (e i).2 - γ t (e i).1) (𝓝[>] 0) (𝓝 0) := by
        simpa using (((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id :
          Tendsto (id : ℝ → ℝ) (𝓝[>] 0) (𝓝 0))).smul_const (e i).2).sub (hγ (e i).1)
      have h := (isBoundedBilinearMap_apply.continuous.tendsto _).comp (hCinv.prodMk_nhds h0)
      simp only [map_zero] at h
      exact h
    have h3 := (isBoundedBilinearMap_apply.continuous.tendsto _).comp (hY.prodMk_nhds h2)
    have h4 := ((sliceHeight.continuous.tendsto _).comp h1).const_mul ε' |>.add
      (((sliceHeight.continuous.tendsto _).comp h3).const_mul ε')
    simp only [map_zero, mul_zero, add_zero] at h4
    exact h4
  -- the extended factors
  obtain ⟨g, hg, halt, hgval, hgden⟩ := exists_extendedValue (G := G) heta hbase hz₀ hS
  set R := interiorBlowupRegion σ P x₀ y₀ z₀
  set pt : ℝ → ℝ × InteriorModel n j kOut m := fun t => (t * ρ t, b, interiorSlice ε' (Ψ t))
  set pt₀ : ℝ × InteriorModel n j kOut m := (0, b, interiorSlice ε' Ψ₀)
  have hΨ₀ : Ψ₀ ∈ interiorDomain ε' :=
    (mem_interiorDomain_sliceChange (Function.LeftInverse.injective hBA) hε' hρ₀.ne').2 hu.1
  have hcons : ∀ Θ : ConfigurationVector n j 1, Θ ∈ interiorDomain ε' →
      Injective (Fin.cons 0 (interiorSlice ε' Θ) : Fin (j + 2) → _) := fun Θ hΘ => by
    rwa [show (Fin.cons 0 (interiorSlice ε' Θ) : Fin (j + 2) → _) = interiorRelative ε' Θ from
      funext fun i => by
        obtain rfl | ⟨i, rfl⟩ := i.eq_zero_or_eq_succ <;> simp [interiorSlice, interiorRelative]]
  have hpt₀ : pt₀ ∈ R := ⟨le_rfl, hcons _ hΨ₀, hb,
    by rwa [interiorBlowup, interiorModelMap_eq_add, zero_smul, add_zero],
    fun h => absurd h (lt_irrefl _)⟩
  have hslice : Continuous (interiorSlice (n := n) (j := j) ε') :=
    continuous_iff_continuousAt.2 fun v => (hasFDerivAt_interiorSlice ε' v).continuousAt
  -- the value at small scale
  have hkey : ∀ᶠ t in 𝓝[>] (0 : ℝ), pt t ∈ R ∧
      wedgeValue (valueList G S
          (interiorClusterPoints σ (straightBulk P (Fin.cons z₀ (outerBulk P x₀ σ)) b) ε t u)
          (straightBoundary P y₀ b))
        (interiorClusterDeriv σ x ε t u ∘ Fin.append
          (fun i => (straightTangent P (Fin.cons z₀ (outerBulk P x₀ σ)) y₀ b (w i), 0))
          fun i => (0, configurationBasis n j 1 i)) =
      LinearMap.det (K t) * g (pt t, fun i => J t (e i)) := by
    filter_upwards [hev, hinv, hρ.eventually_const_lt hρ₀, self_mem_nhdsWithin,
      hΨ.eventually ((isOpen_interiorSliceDomain ε').eventually_mem hΨ₀)]
      with t ⟨hmem, hpts, hderiv⟩ hinv hρt (ht : 0 < t) hΨt
    have hsplit : interiorSlice ε' (Ψ t) = (ρ t)⁻¹ • s t := by
      rw [eq_inv_smul_iff₀ hρt.ne']
      exact smul_interiorSlice_coordinates hε' hρt.ne'
    have hblow : interiorBlowup σ (pt t) = interiorModelMap σ t (b, s t) := by
      show interiorModelMap σ (t * ρ t) (b, interiorSlice ε' (Ψ t)) = _
      rw [hsplit, ← interiorModelMap_smul, smul_smul, mul_inv_cancel₀ hρt.ne', one_smul]
    have hR : pt t ∈ R := ⟨(mul_pos ht hρt).le, hcons _ hΨt, hb, hblow ▸ hmem.1.1,
      fun _ => hblow ▸ hmem⟩
    refine ⟨hR, ?_⟩
    set v := interiorModelMap σ t (b, s t)
    set fr : Fin (((kOut + 1) * (n + 1) + m * n) + (j * (n + 1) + 1 * n)) → U :=
      Fin.append (fun i => (w i, 0)) fun i => (0, configurationBasis n j 1 i)
    have hKt : ∀ z : U, K t z = ((configurationBasis n (kOut + 1) m).constr ℝ w z.1,
        t⁻¹ • γ t ((configurationBasis n (kOut + 1) m).constr ℝ w z.1) + C t z.2) := fun z => rfl
    have hKfr : ∀ i, K t (e i) = ((fr i).1, t⁻¹ • γ t (fr i).1 + C t (fr i).2) := fun i => by
      rw [hKt]
      refine Fin.addCases (fun l => ?_) (fun l => ?_) i <;>
        simp [fr, e, Basis.prod_apply]
    set X : Fin (((kOut + 1) * (n + 1) + m * n) + (j * (n + 1) + 1 * n)) →
        ConfigurationVector n k m := fun i =>
      interiorModelMap σ 1 ((fr i).1, Z t (fr i).1 + t • Y t (fr i).2)
    have hface : interiorClusterDeriv σ x ε t u ∘ Fin.append
          (fun i => (straightTangent P (Fin.cons z₀ (outerBulk P x₀ σ)) y₀ b (w i), 0))
          (fun i => (0, configurationBasis n j 1 i)) =
        straightTangent P x₀ y₀ v ∘ X := funext fun i => by
      refine Fin.addCases (fun l => ?_) (fun l => ?_) i
      · simp only [comp_apply, Fin.append_left, X, fr]
        exact hderiv _ _
      · simp only [comp_apply, Fin.append_right, X, fr]
        rw [← hderiv, map_zero]
    have hX : ∀ i, X i = fderiv ℝ (interiorBlowup σ) (pt t) (J t (K t (e i))) := fun i => by
      rw [hKfr]
      exact (fderiv_interiorBlowup_sliceVelocity hε' ht.ne' hρt.ne' (Ψ t) b _ _ (Y t) (Z t)
        hinv).symm
    rw [hface, hpts]
    show wedgeValue (valueList G S (straightBulk P x₀ v) (straightBoundary P y₀ v)) _ = _
    have h1 := wedgeValue_map_congr S (fun f => f.degree)
      (fun f => f.value G (straightBulk P x₀ v) (straightBoundary P y₀ v))
      (fun f => straightValue P x₀ y₀ G v f) (straightTangent P x₀ y₀ v) id
      (fun f _ a => DFunLike.congr_fun (straightValue_eq hincl hmem.1.1 f) a) X
    rw [h1, Function.id_comp, show X = fderiv ℝ (interiorBlowup σ) (pt t) ∘
      fun i => J t (K t (e i)) from funext hX, ← hblow, hgval _ hR (mul_pos ht hρt)]
    obtain ⟨Ω, hΩ⟩ := halt (pt t)
    rw [hΩ, hΩ]
    exact alternatingMap_frame_det e Ω (J t).toLinearMap (K t)
  rw [hgden ε' b Ψ₀ hpt₀]
  have hdet : ∀ t, LinearMap.det (K t) =
      (configurationBasis n (kOut + 1) m).det w * (C t).det := fun t => by
    rw [det_triangular, ContinuousLinearMap.det]
    congr 1
    rw [← LinearMap.det_toMatrix (configurationBasis n (kOut + 1) m), Basis.det_apply]
    congr 1
    ext i l
    simp [LinearMap.toMatrix_apply, Basis.toMatrix_apply]
  have htpt : Tendsto (fun t => (pt t, fun i => J t (e i))) (𝓝[>] 0)
      (𝓝[R ×ˢ univ] (pt₀, interiorDensityFrame)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨Tendsto.prodMk_nhds ?_ (tendsto_pi_nhds.2 hJ),
      hkey.mono fun t h => ⟨h.1, mem_univ _⟩⟩
    refine Tendsto.prodMk_nhds ?_ (tendsto_const_nhds.prodMk_nhds
      ((hslice.tendsto _).comp hΨ))
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id :
      Tendsto (id : ℝ → ℝ) (𝓝[>] 0) (𝓝 0)).mul hρ
  have hlim : Tendsto (fun t => LinearMap.det (K t) * g (pt t, fun i => J t (e i))) (𝓝[>] 0)
      (𝓝 ((configurationBasis n (kOut + 1) m).det w * DΨ.det *
        g (pt₀, interiorDensityFrame))) := by
    refine Tendsto.mul ?_ ((hg (pt₀, _) ⟨hpt₀, mem_univ _⟩).tendsto.comp htpt)
    simpa only [hdet, comp_def] using
      ((ContinuousLinearMap.continuous_det.tendsto _).comp hC).const_mul _
  rw [mul_left_comm, ← mul_assoc]
  exact hlim.congr' (hkey.mono fun t h => h.2.symm)

end BVBFV
