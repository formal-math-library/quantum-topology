/-
Classes, orientation data and counts along a diffeomorphism of framed manifolds.
-/
import Canon.InstantonFloer.Closed.Proofs.Naturality.Signs
import Canon.Lemmas.FurtherNotions.InstantonFloer.TrajectoryOrbits

/-!
# Naturality under diffeomorphisms: the generators and the counts

* `Carries.classEquiv`: composition with the diffeomorphism on irreducible critical classes.
* `Carries.dataPull`: orientation data carried to the source.
* `Carries.count_pull`: the counts agree.
-/

open scoped Manifold ContDiff Quaternion
open Set MeasureTheory
open SingularInstanton (Border)
open FurtherNotions.InstantonFloer (trajectoryOrbits_eq_image)

noncomputable section

namespace FarTopology.InstantonClosed

open InstantonFloer.Closed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {N : Type*} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {o : Manifold.Orientation (𝓡 3) M} {o' : Manifold.Orientation (𝓡 3) N}
  {f : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ N} {e : OrientedFrame o} {e' : OrientedFrame o'}
  [MeasurableSpace M] [BorelSpace M] [MeasurableSpace N] [BorelSpace N]
  {P' : PerturbationFamily e'} {π : P'.Element}

namespace Carries

/-- Composition with the diffeomorphism on critical points. -/
def criticalEquiv (hf : Carries f e e') (P' : PerturbationFamily e') (π : P'.Element) :
    {A // A ∈ criticalSet P' π} ≃
      {A // A ∈ criticalSet (hf.familyPull P') (hf.elementPull π)} :=
  (Equiv.ofBijective _ (formPull_bijective f)).subtypeEquiv fun A =>
    (hf.formPull_mem_criticalSet_iff π A).symm

/-- Composition with the diffeomorphism on gauge classes of critical points. -/
def criticalClassEquiv (hf : Carries f e e') (P' : PerturbationFamily e') (π : P'.Element) :
    CriticalClass P' π ≃ CriticalClass (hf.familyPull P') (hf.elementPull π) :=
  Quot.congr (hf.criticalEquiv P' π) fun A B => by
    constructor
    · rintro ⟨g, hg, hB⟩
      exact ⟨g ∘ f, (mem_gaugeGroup_comp_iff f).2 hg,
        ((congrArg (formPull f) hB).trans (hf.gaugeTransform_pull g A.1).symm)⟩
    · rintro ⟨g, hg, hB⟩
      have hg' : (g ∘ f.symm) ∘ f = g := by funext x; simp
      refine ⟨g ∘ f.symm, (mem_gaugeGroup_comp_iff f).1 (by rwa [hg']),
        (formPull_bijective f).1 (hB.trans ?_)⟩
      rw [← hf.gaugeTransform_pull, hg']
      rfl

/-- **Composition with the diffeomorphism on irreducible critical classes.** -/
def classEquiv (hf : Carries f e e') (P' : PerturbationFamily e') (π : P'.Element) :
    IrreducibleCriticalClass P' π ≃
      IrreducibleCriticalClass (hf.familyPull P') (hf.elementPull π) :=
  (hf.criticalClassEquiv P' π).subtypeEquiv fun c => by
    constructor
    · rintro ⟨B, hB⟩
      exact ⟨⟨formPull f B.1, (hf.formPull_mem_criticalSet_iff π _).2 B.2.1,
        (hf.isIrreducible_pull_iff _).2 B.2.2⟩, (congrArg (hf.criticalClassEquiv P' π) hB :)⟩
    · rintro ⟨⟨B, hBc, hBi⟩, hB⟩
      obtain ⟨B, rfl⟩ := (formPull_bijective f).2 B
      exact ⟨⟨B, (hf.formPull_mem_criticalSet_iff π _).1 hBc, (hf.isIrreducible_pull_iff _).1 hBi⟩,
        (hf.criticalClassEquiv P' π).injective hB⟩

/-- **Orientation data carried to the source**: the representatives composed with the
diffeomorphism, the framings pushed along it. -/
def dataPull (hf : Carries f e e') (d : OrientationData P' π) :
    OrientationData (hf.familyPull P') (hf.elementPull π) where
  representative a := ⟨formPull f (d.rep ((hf.classEquiv P' π).symm a)), by
    obtain ⟨B, hB, hBa⟩ := (d.representative ((hf.classEquiv P' π).symm a)).2
    refine ⟨⟨formPull f B.1, (hf.formPull_mem_criticalSet_iff π _).2 B.2.1,
      (hf.isIrreducible_pull_iff _).2 B.2.2⟩, congrArg (formPull f) hB, ?_⟩
    exact (congrArg (hf.classEquiv P' π) hBa).trans (Equiv.apply_symm_apply _ a)⟩
  orientation a := ⟨hf.borderEquiv.push (d.framing ((hf.classEquiv P' π).symm a)),
    (hf.isFraming_endOperator_pull π _ _).2 (d.orientation ((hf.classEquiv P' π).symm a)).2⟩

variable (d : OrientationData P' π)

/-- The representative of a carried class. -/
theorem rep_dataPull (hf : Carries f e e') (a : IrreducibleCriticalClass P' π) :
    (hf.dataPull d).rep (hf.classEquiv P' π a) = formPull f (d.rep a) := by
  show formPull f (d.rep ((hf.classEquiv P' π).symm (hf.classEquiv P' π a))) = _
  rw [Equiv.symm_apply_apply]

/-- The framing of a carried class. -/
theorem framing_dataPull (hf : Carries f e e') (a : IrreducibleCriticalClass P' π) :
    (hf.dataPull d).framing (hf.classEquiv P' π a) = hf.borderEquiv.push (d.framing a) := by
  show hf.borderEquiv.push (d.framing ((hf.classEquiv P' π).symm (hf.classEquiv P' π a))) = _
  rw [Equiv.symm_apply_apply]

/-- The index one is seen on both sides. -/
theorem hasIndexOne_pull_iff (hf : Carries f e e') (A : ℝ → Form N) :
    HasIndexOne (hf.familyPull P') (hf.elementPull π) (fun t => formPull f (A t)) ↔
      HasIndexOne P' π A := by
  have hL : ∀ u, linearizedOperator (hf.familyPull P') (hf.elementPull π)
      (fun t => formPull f (A t)) (pathPullEquiv f u) =
        pathPullEquiv f (linearizedOperator P' π A u) := hf.linearizedOperator_pull π A
  have hS : ∀ u, pathPullEquiv f u ∈ sections e ↔ u ∈ sections e' := hf.pathPull_mem_sections_iff
  set Φ := pathPullEquiv f
  constructor
  · rintro ⟨m, v, z, hv, hker, hspan, hz, hun⟩
    refine ⟨m, Φ.symm ∘ v, Φ.symm ∘ z, hv.map' Φ.symm.toLinearMap (LinearEquiv.ker _),
      fun j => ⟨(hS _).1 (by simpa using (hker j).1), Φ.injective ?_⟩, fun u hu h0 => ?_,
      fun j => (hS _).1 (by simpa using hz j), fun w hw => ?_⟩
    · rw [← hL, map_zero]
      simpa using (hker j).2
    · have := Submodule.mem_map_of_mem (f := Φ.symm.toLinearMap)
        (hspan (Φ u) ((hS u).2 hu) (by rw [hL, h0, map_zero]))
      rwa [Submodule.map_span, ← range_comp, LinearEquiv.coe_coe, Φ.symm_apply_apply] at this
    · refine (existsUnique_congr fun c => ⟨?_, ?_⟩).1 (hun (Φ w) ((hS w).2 hw))
      · rintro ⟨u, hu, h⟩
        refine ⟨Φ.symm u, (hS _).1 (by simpa using hu), Φ.injective ?_⟩
        simp only [map_add, map_sum, map_smul, ← hL, Function.comp_apply, Φ.apply_symm_apply, h]
      · rintro ⟨u, hu, h⟩
        refine ⟨Φ u, (hS u).2 hu, ?_⟩
        rw [← h, map_add, ← hL]
        simp [map_sum]
  · rintro ⟨m, v, z, hv, hker, hspan, hz, hun⟩
    refine ⟨m, Φ ∘ v, Φ ∘ z, hv.map' Φ.toLinearMap (LinearEquiv.ker _),
      fun j => ⟨(hS _).2 (hker j).1, by rw [Function.comp_apply, hL, (hker j).2, map_zero]⟩,
      fun u hu h0 => ?_, fun j => (hS _).2 (hz j), fun w hw => ?_⟩
    · obtain ⟨u, rfl⟩ := Φ.surjective u
      rw [hL] at h0
      have := Submodule.mem_map_of_mem (f := Φ.toLinearMap)
        (hspan u ((hS u).1 hu) (Φ.injective (h0.trans (map_zero Φ).symm)))
      rwa [Submodule.map_span, ← range_comp] at this
    · obtain ⟨w, rfl⟩ := Φ.surjective w
      refine (existsUnique_congr fun c => ⟨?_, ?_⟩).1 (hun w ((hS w).1 hw))
      · rintro ⟨u, hu, h⟩
        refine ⟨Φ u, (hS u).2 hu, ?_⟩
        rw [← h, map_add, hL]
        simp [map_sum]
      · rintro ⟨u, hu, h⟩
        obtain ⟨u, rfl⟩ := Φ.surjective u
        refine ⟨u, (hS u).1 hu, Φ.injective ?_⟩
        simp only [map_add, map_sum, map_smul, ← hL]
        exact h

/-- The trajectories of index one correspond. -/
theorem mem_indexOneTrajectories_pull_iff (hf : Carries f e e')
    (a b : IrreducibleCriticalClass P' π) (A : ℝ → Form N) (g : N → ℍ[ℝ]) :
    ((fun t => formPull f (A t)), g ∘ f) ∈ indexOneTrajectories (hf.dataPull d)
        (hf.classEquiv P' π a) (hf.classEquiv P' π b) ↔
      (A, g) ∈ indexOneTrajectories d a b := by
  refine and_congr (mem_gaugeGroup_comp_iff f) (and_congr ?_ (hf.hasIndexOne_pull_iff A))
  rw [hf.rep_dataPull, hf.rep_dataPull, hf.gaugeTransform_pull]
  exact hf.isFlowLine_pull_iff π _ _ A

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] [MeasurableSpace M] [BorelSpace M]
  [MeasurableSpace N] [BorelSpace N] in
/-- Composition of paths of forms with the diffeomorphism is injective on sets of paths. -/
theorem image_pathForm_injective (f : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) :
    Function.Injective fun O : Set (ℝ → Form N) => (fun A t => formPull f (A t)) '' O :=
  Function.Injective.image_injective fun _ _ h =>
    funext fun t => (formPull_bijective f).1 (congrFun h t)

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] [MeasurableSpace M] [BorelSpace M]
  [MeasurableSpace N] [BorelSpace N] in
/-- Translation orbits correspond. -/
theorem translationOrbit_pull (f : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) (A : ℝ → Form N) :
    translationOrbit (fun t => formPull f (A t)) =
      (fun A t => formPull f (A t)) '' translationOrbit A :=
  Set.ext fun _ => ⟨fun ⟨c, hc⟩ => ⟨_, ⟨c, rfl⟩, hc.symm⟩,
    fun ⟨_, ⟨c, hc⟩, hB⟩ => ⟨c, hB.symm.trans (hc ▸ rfl)⟩⟩

/-- Parametrised trajectories of index one on the source come from those on the target. -/
theorem exists_of_mem_indexOneTrajectories_pull (hf : Carries f e e')
    {a b : IrreducibleCriticalClass P' π} {p : (ℝ → Form M) × (M → ℍ[ℝ])}
    (hp : p ∈ indexOneTrajectories (hf.dataPull d) (hf.classEquiv P' π a) (hf.classEquiv P' π b)) :
    ∃ A g, (A, g) ∈ indexOneTrajectories d a b ∧
      p = ((fun t => formPull f (A t)), g ∘ f) := by
  have hp' : p = ((fun t => formPull f (formPull f.symm (p.1 t))), (p.2 ∘ f.symm) ∘ f) :=
    Prod.ext (funext fun t => (formPull_symm f _).symm) (funext fun x => by simp)
  rw [hp'] at hp
  exact ⟨_, _, (hf.mem_indexOneTrajectories_pull_iff d a b _ _).1 hp, hp'⟩

/-- The orbits correspond. -/
theorem trajectoryOrbits_pull (hf : Carries f e e') (a b : IrreducibleCriticalClass P' π) :
    trajectoryOrbits (hf.dataPull d) (hf.classEquiv P' π a) (hf.classEquiv P' π b) =
      (fun O => (fun A t => formPull f (A t)) '' O) '' trajectoryOrbits d a b := by
  rw [trajectoryOrbits_eq_image, trajectoryOrbits_eq_image]
  ext O
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨A, g, hA, rfl⟩ := hf.exists_of_mem_indexOneTrajectories_pull d hp
    exact ⟨_, ⟨(A, g), hA, rfl⟩, (translationOrbit_pull f A).symm⟩
  · rintro ⟨_, ⟨⟨A, g⟩, hA, rfl⟩, rfl⟩
    exact ⟨_, (hf.mem_indexOneTrajectories_pull_iff d a b A g).2 hA, translationOrbit_pull f A⟩

/-- The signs of the orbits agree. -/
theorem isOrbitSign_pull_iff (hf : Carries f e e') (a b : IrreducibleCriticalClass P' π)
    (O : Set (ℝ → Form N)) (σ : ℤ) :
    IsOrbitSign (hf.dataPull d) (hf.classEquiv P' π a) (hf.classEquiv P' π b)
        ((fun A t => formPull f (A t)) '' O) σ ↔
      IsOrbitSign d a b O σ := by
  have hconj : ∀ g : N → ℍ[ℝ],
      ((hf.dataPull d).framing (hf.classEquiv P' π b)).transport (gaugeConj (g ∘ f))
          (gaugeConj (g ∘ f)⁻¹) =
        hf.borderEquiv.push ((d.framing b).transport (gaugeConj g) (gaugeConj g⁻¹)) := fun g => by
    rw [hf.framing_dataPull]
    exact hf.transport_push (fun _ => rfl) (fun _ => rfl) _
  constructor
  · rintro ⟨⟨p, hp, hpO⟩, h⟩
    obtain ⟨A, g, hA, rfl⟩ := hf.exists_of_mem_indexOneTrajectories_pull d hp
    refine ⟨⟨(A, g), hA, image_pathForm_injective f ((translationOrbit_pull f A).symm.trans hpO)⟩,
      fun q hq hqO => ?_⟩
    have h' := h _ ((hf.mem_indexOneTrajectories_pull_iff d a b q.1 q.2).2 hq)
      ((translationOrbit_pull f q.1).trans (by rw [hqO]))
    rw [hconj, hf.framing_dataPull] at h'
    exact (hf.isTrajectorySign_pull_iff π _ _ _ σ).1 h'
  · rintro ⟨⟨⟨A, g⟩, hA, hAO⟩, h⟩
    refine ⟨⟨_, (hf.mem_indexOneTrajectories_pull_iff d a b A g).2 hA,
      (translationOrbit_pull f A).trans (by rw [hAO])⟩, fun q hq hqO => ?_⟩
    obtain ⟨B, k, hB, rfl⟩ := hf.exists_of_mem_indexOneTrajectories_pull d hq
    rw [hconj, hf.framing_dataPull]
    exact (hf.isTrajectorySign_pull_iff π _ _ _ σ).2
      (h (B, k) hB (image_pathForm_injective f ((translationOrbit_pull f B).symm.trans hqO)))

/-- **The counts agree.** -/
theorem count_pull (hf : Carries f e e') (a b : IrreducibleCriticalClass P' π) :
    count (hf.dataPull d) (hf.classEquiv P' π a) (hf.classEquiv P' π b) = count d a b := by
  unfold count signedSum
  rw [hf.trajectoryOrbits_pull, finsum_mem_image (image_pathForm_injective f).injOn]
  refine finsum_congr fun O => finsum_congr fun _ => ?_
  have h : IsOrbitSign (hf.dataPull d) (hf.classEquiv P' π a) (hf.classEquiv P' π b)
      ((fun A t => formPull f (A t)) '' O) = IsOrbitSign d a b O :=
    funext fun σ => propext (hf.isOrbitSign_pull_iff d a b O σ)
  rw [h]

end Carries

end FarTopology.InstantonClosed
