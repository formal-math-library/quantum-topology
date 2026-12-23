/-
Velocities of families of holomorphic curves.
-/
import Canon.Lemmas.BareCurves.ChartDimension
import Canon.Lemmas.BareCurves.Jets
import Canon.Lemmas.BareCurves.Linear.PointFields
import Canon.Lemmas.BareCurves.Position

/-!
# Velocities of families of curves

The velocities of a family of holomorphic curves, parametrised as surfaces with complex tangent
planes, solve the linearised equation up to tangent vectors.  If the curves are rigid, all solutions
arise in this way, and the family moves freely at a point if the solutions have all jets there.

## Main results

* `BareCurves.familyVelocity_mem_bundleSections`
* `BareCurves.sheetEquation_familyVelocity_mem_range`
* `BareCurves.IsRigid.hasVelocities`
-/

open Filter Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {P : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {i : M → X}
  {J : P → EndoField E X} {e₀ : P} {O : Set P} {w : P → S → X}

section Line

variable (hO : O ∈ 𝓝 e₀)
  (hw : ContMDiffOn (𝓘(ℝ, P).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞ (fun q : P × S => w q.1 q.2) (O ×ˢ univ))

include hO hw

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X] [BorderedRiemannSurface S] in
/-- A family of maps along a line of parameters. -/
theorem contMDiffAt_line (c : P) (p : S) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞ (fun q : ℝ × S => w (e₀ + q.1 • c) q.2) (0, p) :=
  ContMDiffAt.comp_of_eq (hw.contMDiffAt (x := (e₀, p)) (prod_mem_nhds hO univ_mem))
    ((ContDiff.contMDiff (by fun_prop : ContDiff ℝ ∞ fun s : ℝ => e₀ + s • c)).contMDiffAt.comp
      (0, p) contMDiffAt_fst |>.prodMk contMDiffAt_snd) (by simp)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X] [BorderedRiemannSurface S] in
/-- The velocity of a family of maps along a line of parameters. -/
theorem velocity_line (c : P) (p : S) :
    velocity E (fun s : ℝ => w (e₀ + s • c) p) 0 = familyVelocity E w e₀ c p := by
  let D : P →L[ℝ] E := mfderiv 𝓘(ℝ, P) 𝓘(ℝ, E) (fun e => w e p) e₀
  have h1 : HasMFDerivAt 𝓘(ℝ, P) 𝓘(ℝ, E) (fun e => w e p) (e₀ + (0 : ℝ) • c) D := by
    rw [zero_smul, add_zero]
    exact ((ContMDiffAt.comp (f := fun e => (e, p)) e₀
      (hw.contMDiffAt (x := (e₀, p)) (prod_mem_nhds hO univ_mem))
        (contMDiffAt_id.prodMk contMDiffAt_const)).mdifferentiableAt (by simp)).hasMFDerivAt
  have h2 : HasDerivAt (fun s : ℝ => e₀ + s • c) c 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const c).const_add e₀
  exact (congrArg (fun L : ℝ →L[ℝ] E => L 1) (h1.comp (0 : ℝ) h2.hasFDerivAt.hasMFDerivAt).mfderiv
    ).trans (congrArg D (one_smul ℝ c))

/-- **The velocities of a family of maps** are smooth and tangent to the threefold at the
boundary. -/
theorem familyVelocity_mem_bundleSections (hi : IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i)
    (hb : ∀ e ∈ O, MapsTo (w e) ((𝓡∂ 2).boundary S) (range i)) (c : P) :
    familyVelocity E w e₀ c ∈ bundleSections i (w e₀) fun _ => .id ℝ E := by
  have hW := contMDiffAt_line hO hw c
  have h0 : e₀ + (0 : ℝ) • c = e₀ := by simp
  refine ⟨fun p => ?_, fun _ => rfl, fun p hp => ?_⟩
  · have h1 := contMDiffAt_velocity (w := fun s : ℝ => w (e₀ + s • c)) (hW p)
    simp only [velocity_line hO hw] at h1
    exact h1.congr_of_eventuallyEq (.of_forall fun q => congrArg (fun e : P =>
      (⟨w e q, familyVelocity E w e₀ c q⟩ : TangentBundle 𝓘(ℝ, E) X)) h0.symm)
  · obtain ⟨m, hm⟩ := hb e₀ (mem_of_mem_nhds hO) hp
    have h1 : ∀ᶠ s : ℝ in 𝓝 0, e₀ + s • c ∈ O :=
      (by fun_prop : Continuous fun s : ℝ => e₀ + s • c).continuousAt.preimage_mem_nhds
        (by rwa [h0])
    obtain ⟨b, hb⟩ := exists_velocity_eq_threefoldDeriv hi (ContMDiffAt.comp
      (f := fun s => (s, p)) 0 (hW p) (contMDiffAt_id.prodMk contMDiffAt_const))
        (nhdsWithin_le_nhds (h1.mono fun s hs => hb _ hs hp))
          (hm.trans (congrArg (fun e => w e p) h0.symm))
    exact ⟨m, hm, b, (velocity_line hO hw c p).symm.trans hb⟩

end Line

omit [IsManifold (𝓡 3) ∞ M] in
/-- **The velocities of a family of surfaces** with complex tangent planes solve the linearised
equation up to tangent vectors. -/
theorem sheetEquation_familyVelocity_mem_range (hJ : IsSmoothFamily J e₀) (hO : O ∈ 𝓝 e₀)
    (hw : ContMDiffOn (𝓘(ℝ, P).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞ (fun q : P × S => w q.1 q.2) (O ×ˢ univ))
    (hu : IsBorderedCurve (J e₀) i (w e₀))
    (hr : ∀ e ∈ O, ∀ p v, structureAt (J e) (w e p) (curveDeriv (w e) p v) ∈
      range (curveDeriv (E := E) (w e) p)) (c : P) (p b) :
    sheetEquation (fun e _ => J e) e₀ (w e₀) c (familyVelocity E w e₀ c) p b ∈
      range (curveDeriv (E := E) (w e₀) p) := by
  have h0 : e₀ + (0 : ℝ) • c = e₀ := by simp
  have hγ : ContDiff ℝ ∞ fun s : ℝ => e₀ + s • c := by fun_prop
  have hγ' : HasDerivAt (fun s : ℝ => e₀ + s • c) c 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const c).const_add e₀
  have hγO : ∀ᶠ s : ℝ in 𝓝 0, e₀ + s • c ∈ O :=
    hγ.continuous.continuousAt.preimage_mem_nhds (h0.symm ▸ hO)
  have hW0 : w (e₀ + (0 : ℝ) • c) = w e₀ := congrArg w h0
  have h1 := linearisedEquation_velocity_mem_range (w := fun s => w (e₀ + s • c))
    (contMDiffAt_line hO hw c p) (J' := fun s => J (e₀ + s • c))
    (τ := id) (IsSmoothFamily.comp (g := fun s : ℝ => e₀ + s • c) (h0.symm ▸ hJ) univ_mem
      hγ.contDiffOn) (hasDerivAt_id 0) (hW0 ▸ hu.injective p) (fun v => by
        rw [hW0, id, h0, hu.isHolomorphic])
    (nhdsWithin_le_nhds (hγO.mono fun s hs => hr _ hs p)) b
  have h2 := (hJ.differentiableAt_structureAt (w e₀ p)).hasFDerivAt
  have h3 := h2.comp_hasDerivAt_of_eq 0 hγ' h0.symm
  have h4 := h2.clm_apply
    (hasFDerivAt_const (curveDeriv (E := E) (w e₀) p (turn b)) e₀)
  simp only [id, velocity_line hO hw, h0, one_smul] at h1
  refine Eq.mp (congrArg (· ∈ _) (congrArg (_ + ·) ?_)) h1
  rw [h4.fderiv]
  refine (congrArg (fun L : E →L[ℝ] E => L _) h3.deriv).trans ?_
  simp

/-- **Families of rigid curves move freely** where the solutions of the linearised equation do. -/
theorem IsRigid.hasVelocities (hR : IsRigid (J e₀) i (w e₀)) (hJ : IsSmoothFamily J e₀)
    (hO : O ∈ 𝓝 e₀)
    (hw : ContMDiffOn (𝓘(ℝ, P).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞ (fun q : P × S => w q.1 q.2) (O ×ˢ univ))
    (hu : IsBorderedCurve (J e₀) i (w e₀))
    (hb : ∀ e ∈ O, MapsTo (w e) ((𝓡∂ 2).boundary S) (range i))
    (hr : ∀ e ∈ O, ∀ p v, structureAt (J e) (w e p) (curveDeriv (w e) p v) ∈
      range (curveDeriv (E := E) (w e) p)) {p : S}
    (hj : HasJets i (fun e _ => J e) e₀ (w e₀) {p}) : HasVelocities (E := E) i w e₀ {p} := by
  intro ξ c hξ hξb
  obtain ⟨ξ', hξ', hp⟩ := exists_field_linearisedEquation_eq_zero (J := fun _ => J e₀)
    (fun _ => hu.isAlmostComplexStructure) hu.contMDiff hu.isHolomorphic (finite_singleton p)
      (fun q hq => (hξb q hq).1) ⟨hξ, fun _ => rfl, fun q hq => (hξb q hq).2⟩
  obtain ⟨h1, h2, h3⟩ := hp p rfl
  obtain ⟨a, ζ, hζ, h4, h5⟩ := hj ξ' hξ' fun q hq => hq ▸ h1
  have hν := familyVelocity_mem_bundleSections hO hw hu.isSmoothEmbedding hb a
  have h6 := sheetEquation_familyVelocity_mem_range hJ hO hw hu hr a
  set ν := familyVelocity E w e₀ a
  have h7 : IsSmoothAlong (w e₀) ((-1 : ℝ) • ν) := contMDiff_field_smul (-1) hν.1
  have h8 : IsSmoothAlong (w e₀) (ζ + (-1 : ℝ) • ν) := contMDiff_field_add hζ.1 h7
  have h9 : ∀ q ∈ (𝓡∂ 2).boundary S, ∃ m, i m = w e₀ q ∧
      ∃ v, (ζ + (-1 : ℝ) • ν) q = threefoldDeriv i m v := fun q hq => by
    obtain ⟨m, hm, v, hv⟩ := hζ.2.2 q hq
    obtain ⟨m', hm', v', hv'⟩ := hν.2.2 q hq
    obtain rfl := hu.isSmoothEmbedding.isEmbedding.injective (hm'.trans hm.symm)
    exact ⟨m', hm, v - v', by simp [hv, hv', sub_eq_add_neg]⟩
  choose η hη using hR _ h8 h9 fun q b => by
    obtain ⟨b', hb'⟩ := h6 q b
    refine ⟨-b', ?_⟩
    have h10 := h4 q b
    rw [sheetEquation] at h10 hb'
    rw [linearisedEquation_add hζ.1 h7, linearisedEquation_smul hν.1, map_neg, hb']
    simp
    linear_combination (norm := module) -h10
  have h10 (q : S) : familyVelocity E w e₀ a q + curveDeriv (w e₀) q (η q) = ζ q := by
    rw [hη]
    simp [ν]
  refine ⟨a, η, fun q => contMDiffAt_of_curveDeriv (y := fun _ : ℝ => w e₀) (e := fun _ => 0)
    (p := id) (hu.contMDiff.contMDiffAt.comp _ contMDiffAt_snd) (hu.injective q) contMDiffAt_const
      contMDiffAt_id ?_, fun q hq => ?_, ?_⟩
  · exact h8.contMDiffAt.congr_of_eventuallyEq (.of_forall fun q => congrArg
      (fun w' : E => (⟨w e₀ q, w'⟩ : TangentBundle 𝓘(ℝ, E) X)) (hη q))
  · obtain ⟨m, hm, v, hv⟩ := h9 q hq
    exact apply_zero_of_threefoldDeriv_eq hu hq hm ((hη q).trans hv)
  · rintro ξ'' q rfl
    have h11 : ξ'' = ζ := funext h10
    obtain ⟨h12, h13⟩ := h5 q rfl
    rw [h11, h12, h13, h2, h3]
    exact ⟨rfl, rfl⟩

end BareCurves
