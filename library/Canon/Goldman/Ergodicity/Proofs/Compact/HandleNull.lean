/-
Almost nowhere does a handle fix more than the centre.
-/
import Canon.Goldman.Ergodicity.Proofs.Compact.AdjointSurfaceRep
import Canon.Goldman.Ergodicity.Proofs.Compact.HandleFixed
import Canon.Goldman.Ergodicity.Proofs.Compact.RankNull
import Canon.Lemmas.Goldman.LieGroup.CycleForm
import Canon.Lemmas.Goldman.Symplectic.HomChart

/-!
# A handle that fixes more than the centre is a null condition

In a smooth family of representations of a surface group of genus at least two whose velocities
span first cohomology, the parameters at which the two letters of one handle fix a vector outside
the centre form a null set.  Where both of two handles fix only rigid vectors there is none, and
where one fixes a vector that is not rigid, the dimension of what it fixes is locally exceptional.

## Main results

* `Goldman.CompactErgodicity.fderiv_chartAd_apply`: the derivative of the adjoint action.
* `Goldman.CompactErgodicity.exists_cocycle_two_handles`: cocycles supported on two handles.
* `Goldman.CompactErgodicity.measure_setOf_handle_fixed_eq_zero`: the null set.
-/

open Filter Function MeasureTheory Module Set LieGroup.ChartCalculus
open scoped Manifold ContDiff Topology commutatorElement

noncomputable section

namespace Goldman.CompactErgodicity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]

/-- **The derivative of the adjoint action** along a smooth map, in its right logarithmic
derivative. -/
theorem fderiv_chartAd_apply {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {y : P → G}
    {p : P} (hy : ∀ᶠ q in 𝓝 p, ContMDiffAt 𝓘(ℝ, P) 𝓘(ℝ, E) ∞ y q) (u : P) (w : E) :
    fderiv ℝ (fun q => chartAd 𝓘(ℝ, E) (y q)) p u w =
      -structureForm 𝓘(ℝ, E) G (rightLogDeriv 𝓘(ℝ, E) y p u) (chartAd 𝓘(ℝ, E) (y p) w) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have h := fderiv_chartAd_inv 𝓘(ℝ, E) (y := fun q => (y q)⁻¹) (hy.mono fun q hq => hq.inv) u w
  simp only [inv_inv] at h
  rw [h, rightLogDeriv_eq_neg 𝓘(ℝ, E) hy.self_of_nhds]
  simp

variable {π : Type*} [Group π] {g : ℕ} (e : π ≃* SurfaceGroup g)

omit [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G] [NormedSpace ℝ E]
  [NormedAddCommGroup E] [FiniteDimensional ℝ E] in
/-- The value at the product of the commutators of a cocycle supported on one handle. -/
theorem relatorDifferential_single {V : Type*} [AddCommGroup V] [Module ℝ V]
    (ρ : Representation ℝ (SurfaceGroup g) V) (j : Fin g) (p : V × V) :
    relatorDifferential ρ (surfaceA g) (surfaceB g) (Pi.single j p.1, Pi.single j p.2) =
      ρ (commutatorPrefix (surfaceA g) (surfaceB g) j)
        (handleMap ρ (surfaceA g j) (surfaceB g j) p) := by
  rw [relatorDifferential, LinearMap.sum_apply, Finset.sum_eq_single j
    (fun i _ hi => by simp [Pi.single_eq_of_ne hi]) fun h => absurd (Finset.mem_univ j) h]
  simp [handleMap]

variable (φ : π →* G)

omit [FiniteDimensional ℝ E] in
/-- **Cocycles supported on two handles**: a variation of one handle extends as soon as another
handle can compensate its first order term. -/
theorem exists_cocycle_two_handles {j l : Fin g} (hjl : j ≠ l) {p : E × E}
    (hp : handleMap (adjointSurfaceRep φ e) (surfaceA g j) (surfaceB g j) p ∈
      (LinearMap.range (handleMap (adjointSurfaceRep φ e) (surfaceA g l) (surfaceB g l))).map
        (adjointSurfaceRep φ e ((commutatorPrefix (surfaceA g) (surfaceB g) j)⁻¹ *
          commutatorPrefix (surfaceA g) (surfaceB g) l))) :
    ∃ u : π → E, (∀ a b, u (a * b) = u a + chartAd 𝓘(ℝ, E) (φ a) (u b)) ∧
      u (e.symm (surfaceA g j)) = p.1 ∧ u (e.symm (surfaceB g j)) = p.2 := by
  obtain ⟨_, ⟨p', rfl⟩, hp'⟩ := hp
  set ρ := adjointSurfaceRep φ e (E := E)
  set ξ : (Fin g → E) × (Fin g → E) :=
    (Pi.single j p.1, Pi.single j p.2) + (Pi.single l (-p').1, Pi.single l (-p').2) with hξ
  obtain ⟨u, hu, huv⟩ := exists_surfaceCocycle (ρ := ρ) ξ (by
    rw [hξ, map_add, relatorDifferential_single, relatorDifferential_single, map_neg, map_neg,
      ← hp', ← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left, add_neg_cancel])
  refine ⟨fun γ => u (e γ), fun a b => ?_, ?_, ?_⟩
  · simp [hu, ρ, adjointSurfaceRep]
  · simp [(huv j).1, hξ, Pi.single_eq_of_ne hjl]
  · simp [(huv j).2, hξ, Pi.single_eq_of_ne hjl]

variable {B : E →L[ℝ] E →L[ℝ] ℝ}
  (hB : ∀ (k : G) (a b : E), B (chartAd 𝓘(ℝ, E) k a) (chartAd 𝓘(ℝ, E) k b) = B a b)
  (hsym : ∀ a b : E, B a b = B b a) (hpos : ∀ a : E, a ≠ 0 → 0 < B a a)
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [MeasurableSpace P]
  [BorelSpace P] {ρ : P → (π →* G)}

/-- The displacements of the two letters of a handle, as a continuous linear map. -/
def handleDisplacement (j : Fin g) : E →L[ℝ] E × E :=
  (chartAd 𝓘(ℝ, E) (φ (e.symm (surfaceA g j))) - ContinuousLinearMap.id ℝ E).prod
    (chartAd 𝓘(ℝ, E) (φ (e.symm (surfaceB g j))) - ContinuousLinearMap.id ℝ E)

omit [FiniteDimensional ℝ E] [LieGroup 𝓘(ℝ, E) ∞ G] in
/-- The values of the displacement. -/
theorem handleDisplacement_apply (j : Fin g) (w : E) :
    (handleDisplacement e φ j w : E × E) =
      (chartAd 𝓘(ℝ, E) (φ (e.symm (surfaceA g j))) w - w,
        chartAd 𝓘(ℝ, E) (φ (e.symm (surfaceB g j))) w - w) :=
  rfl

omit [MeasurableSpace P] [BorelSpace P] [FiniteDimensional ℝ P] in
/-- The displacements of a handle depend smoothly on the representation, with derivative made of
those of the adjoint actions of the two letters. -/
theorem fderiv_handleDisplacement {x : P}
    (hρ : ∀ γ, ContMDiffAt 𝓘(ℝ, P) 𝓘(ℝ, E) ∞ (fun q => ρ q γ) x) (j : Fin g) :
    ContDiffAt ℝ ∞ (fun y => (handleDisplacement e (ρ y) j : E →L[ℝ] E × E)) x ∧
    ∀ v w, fderiv ℝ (fun y => (handleDisplacement e (ρ y) j : E →L[ℝ] E × E)) x v w =
      (fderiv ℝ (fun y => chartAd 𝓘(ℝ, E) (ρ y (e.symm (surfaceA g j)))) x v w,
        fderiv ℝ (fun y => chartAd 𝓘(ℝ, E) (ρ y (e.symm (surfaceB g j)))) x v w) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have h1 := contDiffAt_chartAd 𝓘(ℝ, E) (hρ (e.symm (surfaceA g j)))
  have h2 := contDiffAt_chartAd 𝓘(ℝ, E) (hρ (e.symm (surfaceB g j)))
  let L := (ContinuousLinearMap.prodₗᵢ ℝ : ((E →L[ℝ] E) × (E →L[ℝ] E)) ≃ₗᵢ[ℝ]
    (E →L[ℝ] E × E)).toContinuousLinearEquiv
  have hd := L.toContinuousLinearMap.hasFDerivAt.comp x
    ((((h1.differentiableAt (by simp)).hasFDerivAt).sub_const
      (ContinuousLinearMap.id ℝ E)).prodMk (((h2.differentiableAt (by simp)).hasFDerivAt).sub_const
        (ContinuousLinearMap.id ℝ E)))
  refine ⟨L.contDiff.contDiffAt.comp x
    ((h1.sub contDiffAt_const).prodMk (h2.sub contDiffAt_const)), fun v w => ?_⟩
  rw [show (fun y => (handleDisplacement e (ρ y) j : E →L[ℝ] E × E)) = _ from rfl,
    HasFDerivAt.fderiv (f := fun y => (handleDisplacement e (ρ y) j : E →L[ℝ] E × E)) hd]
  rfl

/-- A vector of a handle that is not rigid makes the dimension of what the handle fixes locally
exceptional. -/
theorem exists_nhds_measure_handle_le {x : P}
    (hρ : ∀ γ, ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ, P) 𝓘(ℝ, E) ∞ (fun q => ρ q γ) y)
    (hspan : ∀ u : π → E, (∀ a b, u (a * b) = u a + chartAd 𝓘(ℝ, E) (ρ x a) (u b)) →
      ∃ v z, ∀ γ, u γ = rightLogDeriv 𝓘(ℝ, E) (fun q => ρ q γ) x v +
        (z - chartAd 𝓘(ℝ, E) (ρ x γ) z))
    {j l : Fin g} (hjl : j ≠ l) {η : E}
    (hη : η ∈ LinearMap.ker
      (handleDefect (adjointSurfaceRep (ρ x) e) (surfaceA g j) (surfaceB g j)))
    (hnr : ¬IsRigid (adjointSurfaceRep (ρ x) e) (surfaceA g j) (surfaceB g j)
      (structureForm 𝓘(ℝ, E) G).toLinearMap₁₂
      ((LinearMap.range (handleMap (adjointSurfaceRep (ρ x) e) (surfaceA g l) (surfaceB g l))).map
        (adjointSurfaceRep (ρ x) e ((commutatorPrefix (surfaceA g) (surfaceB g) j)⁻¹ *
          commutatorPrefix (surfaceA g) (surfaceB g) l))) η) :
    ∃ N ∈ 𝓝 x, ∀ μ : Measure P, μ.IsAddHaarMeasure → μ {y ∈ N |
      finrank ℝ (LinearMap.ker (handleDisplacement e (ρ x) j : E →L[ℝ] E × E).toLinearMap) ≤
        finrank ℝ (LinearMap.ker
          (handleDisplacement e (ρ y) j : E →L[ℝ] E × E).toLinearMap)} = 0 := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  simp only [IsRigid, not_forall] at hnr
  obtain ⟨p, hp, hne⟩ := hnr
  obtain ⟨u, hu, hua, hub⟩ := exists_cocycle_two_handles e (ρ x) hjl hp
  obtain ⟨v, z, hvz⟩ := hspan u hu
  obtain ⟨hηa', hηb'⟩ := mem_ker_handleDefect.1 hη
  have hηa : chartAd 𝓘(ℝ, E) (ρ x (e.symm (surfaceA g j))) η = η := hηa'
  have hηb : chartAd 𝓘(ℝ, E) (ρ x (e.symm (surfaceB g j))) η = η := hηb'
  obtain ⟨hM, hM'⟩ := fderiv_handleDisplacement e (fun γ => (hρ γ).self_of_nhds) j
  have h0 : (handleDisplacement e (ρ x) j η : E × E) = 0 := by
    rw [handleDisplacement_apply, hηa, hηb, sub_self]
    rfl
  suffices hout : fderiv ℝ (fun y => (handleDisplacement e (ρ y) j : E →L[ℝ] E × E)) x v η ∉
      LinearMap.range (handleDisplacement e (ρ x) j : E →L[ℝ] E × E).toLinearMap from
    exists_nhds_measure_finrank_ker_le
      (M := fun y => (handleDisplacement e (ρ y) j : E →L[ℝ] E × E))
      hM h0 hout
  rintro ⟨w, hw⟩
  refine hne ⟨w - structureForm 𝓘(ℝ, E) G η z, ?_⟩
  -- one component
  have key : ∀ γ : π, chartAd 𝓘(ℝ, E) (ρ x γ) η = η →
      structureForm 𝓘(ℝ, E) G η (u γ) =
        fderiv ℝ (fun y => chartAd 𝓘(ℝ, E) (ρ y γ)) x v η +
          (structureForm 𝓘(ℝ, E) G η z -
            chartAd 𝓘(ℝ, E) (ρ x γ) (structureForm 𝓘(ℝ, E) G η z)) := fun γ hγ => by
    rw [fderiv_chartAd_apply (hρ γ), hγ, hvz γ, map_add, map_sub, chartAd_structureForm,
      hγ, ← structureForm_swap]
  have hw' : (handleDisplacement e (ρ x) j w : E × E) = _ := hw.trans (hM' v η)
  rw [handleDisplacement_apply] at hw'
  obtain ⟨hwa, hwb⟩ := Prod.mk_inj.1 hw'
  refine Prod.ext ?_ ?_
  · show chartAd 𝓘(ℝ, E) (ρ x (e.symm (surfaceA g j))) (w - structureForm 𝓘(ℝ, E) G η z) -
      (w - structureForm 𝓘(ℝ, E) G η z) = structureForm 𝓘(ℝ, E) G η p.1
    rw [← hua, key _ hηa, ← hwa]
    simp
    abel
  · show chartAd 𝓘(ℝ, E) (ρ x (e.symm (surfaceB g j))) (w - structureForm 𝓘(ℝ, E) G η z) -
      (w - structureForm 𝓘(ℝ, E) G η z) = structureForm 𝓘(ℝ, E) G η p.2
    rw [← hub, key _ hηb, ← hwb]
    simp
    abel

include e hB hsym hpos in
/-- **A handle that fixes more than the centre is a null condition.**  In a smooth family of
representations of genus at least two, the parameters at which the velocities span first
cohomology and the letters of the handle `j` fix a vector outside the centre form a null set. -/
theorem measure_setOf_handle_fixed_eq_zero (hg : 2 ≤ g) (μ : Measure P) [μ.IsAddHaarMeasure]
    {V : Set P} (hV : IsOpen V) (hρ : ∀ y ∈ V, ∀ γ, ContMDiffAt 𝓘(ℝ, P) 𝓘(ℝ, E) ∞
      (fun q => ρ q γ) y) (j : Fin g) :
    μ {y ∈ V | (∀ u : π → E, (∀ a b, u (a * b) = u a + chartAd 𝓘(ℝ, E) (ρ y a) (u b)) →
        ∃ v z, ∀ γ, u γ = rightLogDeriv 𝓘(ℝ, E) (fun q => ρ q γ) y v +
          (z - chartAd 𝓘(ℝ, E) (ρ y γ) z)) ∧
      ∃ η ∉ centerSubmodule 𝓘(ℝ, E) G, chartAd 𝓘(ℝ, E) (ρ y (e.symm (surfaceA g j))) η = η ∧
        chartAd 𝓘(ℝ, E) (ρ y (e.symm (surfaceB g j))) η = η} = 0 := by
  have : ProperSpace P := FiniteDimensional.proper_real P
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have : Nontrivial (Fin g) := Fin.nontrivial_iff_two_le.2 hg
  obtain ⟨l, hlj⟩ := exists_ne j
  let m : Fin g → P → ℕ := fun i y =>
    finrank ℝ (LinearMap.ker (handleDisplacement e (ρ y) i : E →L[ℝ] E × E).toLinearMap)
  set S := {y ∈ V | (∀ u : π → E, (∀ a b, u (a * b) = u a + chartAd 𝓘(ℝ, E) (ρ y a) (u b)) →
        ∃ v z, ∀ γ, u γ = rightLogDeriv 𝓘(ℝ, E) (fun q => ρ q γ) y v +
          (z - chartAd 𝓘(ℝ, E) (ρ y γ) z)) ∧
      ∃ η ∉ centerSubmodule 𝓘(ℝ, E) G, chartAd 𝓘(ℝ, E) (ρ y (e.symm (surfaceA g j))) η = η ∧
        chartAd 𝓘(ℝ, E) (ρ y (e.symm (surfaceB g j))) η = η}
  refine measure_mono_null (t := ⋃ k : ℕ × ℕ, {y ∈ S | m j y = k.1 ∧ m l y = k.2})
    (fun y hy => mem_iUnion.2 ⟨(m j y, m l y), hy, rfl, rfl⟩) (measure_iUnion_null fun k => ?_)
  refine measure_null_of_locally_null _ fun x ⟨⟨hxV, hspan, η, hη, hηa, hηb⟩, hmj, hml⟩ => ?_
  have hρ' : ∀ γ, ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ, P) 𝓘(ℝ, E) ∞ (fun q => ρ q γ) y := fun γ =>
    Eventually.mono (hV.mem_nhds hxV) fun y hy => hρ y hy γ
  obtain ⟨N, hN, hnull⟩ : ∃ N ∈ 𝓝 x, μ {y ∈ N | m j x ≤ m j y ∧ m l x ≤ m l y} = 0 := by
    set σ := adjointSurfaceRep (ρ x) e (E := E) with hσ
    set C := commutatorPrefix (surfaceA g) (surfaceB g)
    by_cases hr : ∀ ζ ∈ LinearMap.ker (handleDefect σ (surfaceA g j) (surfaceB g j)),
        IsRigid σ (surfaceA g j) (surfaceB g j) (structureForm 𝓘(ℝ, E) G).toLinearMap₁₂
          ((LinearMap.range (handleMap σ (surfaceA g l) (surfaceB g l))).map
            (σ ((C j)⁻¹ * C l))) ζ
    · obtain ⟨ζ, hζ, hnr⟩ : ∃ ζ ∈ LinearMap.ker (handleDefect σ (surfaceA g l) (surfaceB g l)),
          ¬IsRigid σ (surfaceA g l) (surfaceB g l) (structureForm 𝓘(ℝ, E) G).toLinearMap₁₂
            ((LinearMap.range (handleMap σ (surfaceA g j) (surfaceB g j))).map
              (σ ((C l)⁻¹ * C j))) ζ := by
        by_contra hr'
        push Not at hr'
        refine hη ((mem_centerSubmodule _).2 fun a => ?_)
        rw [structureForm_swap]
        refine neg_eq_zero.2 (bracket_eq_zero_of_rigid_pair (ρ := σ)
          (a := surfaceA g j) (b := surfaceB g j) (a' := surfaceA g l) (b' := surfaceB g l)
          (k := (C j)⁻¹ * C l) (B := B.toBilinForm) (fun w a b => hB _ a b)
          (LinearMap.BilinForm.isSymm_def.2 hsym) hpos (structureForm 𝓘(ℝ, E) G).toLinearMap₁₂
          (fun a b => structureForm_swap _ _ a b)
          (fun d a b => structureForm_invariant 𝓘(ℝ, E) B hB d a b)
          (fun w a b => chartAd_structureForm _ _ a b) hr
          (by simpa [mul_inv_rev] using hr') (mem_ker_handleDefect.2 ⟨hηa, hηb⟩) a)
      obtain ⟨N, hN, h⟩ := exists_nhds_measure_handle_le e hρ' hspan hlj hζ hnr
      exact ⟨N, hN, measure_mono_null (fun y hy => (⟨hy.1, hy.2.2⟩ : y ∈ {y ∈ N | _}))
        (h μ inferInstance)⟩
    · push Not at hr
      obtain ⟨ζ, hζ, hnr⟩ := hr
      obtain ⟨N, hN, h⟩ := exists_nhds_measure_handle_le e hρ' hspan hlj.symm hζ hnr
      exact ⟨N, hN, measure_mono_null (fun y hy => (⟨hy.1, hy.2.1⟩ : y ∈ {y ∈ N | _}))
        (h μ inferInstance)⟩
  refine ⟨_, inter_mem_nhdsWithin _ hN, measure_mono_null ?_ hnull⟩
  rintro y ⟨⟨-, hyj, hyl⟩, hyN⟩
  exact ⟨hyN, (hmj.trans hyj.symm).le, (hml.trans hyl.symm).le⟩

end Goldman.CompactErgodicity
