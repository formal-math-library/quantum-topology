/-
Orientation data, trajectories and counts in a rotated frame.
-/
import Canon.InstantonFloer.Closed.Proofs.Naturality.GradedSigns
import Canon.InstantonFloer.Closed.Proofs.Naturality.RotatedGrade
import Canon.Lemmas.FurtherNotions.InstantonFloer.TrajectoryOrbits

/-!
# The complex in a rotated frame

The rotation of the components of forms carries the trajectories of index one of a perturbed
functional to those of the rotated one.  So if the signs of the orbits agree up to signs of
generators and of degrees, the homology is the same in every degree.

## Main definitions

* `FarTopology.InstantonClosed.IsRotation.pathEquiv`: rotation of paths of pairs.

## Main results

* `FarTopology.InstantonClosed.IsRotation.exists_rotatedData`: data with rotated representatives.
* `FarTopology.InstantonClosed.IsRotation.trajectoryOrbits_rotated`: the orbits.
* `FarTopology.InstantonClosed.IsRotation.nonempty_gradedHomology_equiv_of_orbitSigns`: homology.
-/

open scoped Manifold ContDiff Quaternion
open Set
open SingularInstanton (Border)
open FurtherNotions.InstantonFloer (trajectoryOrbits_eq_image)

noncomputable section

namespace FarTopology.InstantonClosed

open InstantonFloer.Closed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- The rotation of a path of forms on every orbit of translations. -/
theorem translationOrbit_matForm (T : M → Matrix (Fin 3) (Fin 3) ℝ) (A : ℝ → Form M) :
    translationOrbit (fun t => matForm T (A t)) =
      (fun A t => matForm T (A t)) '' translationOrbit A :=
  Set.ext fun _ => ⟨fun ⟨c, hc⟩ => ⟨_, ⟨c, rfl⟩, hc.symm⟩,
    fun ⟨_, ⟨c, hc⟩, hB⟩ => ⟨c, hB.symm.trans (hc ▸ rfl)⟩⟩

/-- A representative is a critical point. -/
theorem mem_criticalSet_rep [MeasurableSpace M] [BorelSpace M] {P : PerturbationFamily e}
    {π : P.Element} (d : OrientationData P π) (a : IrreducibleCriticalClass P π) :
    d.rep a ∈ criticalSet P π := by
  obtain ⟨B, hB, -⟩ := (d.representative a).2
  have hB' : B.1 = d.rep a := hB
  exact hB' ▸ B.2.1

namespace IsRotation

variable (h : IsRotation e e')
include h

/-- The rotation of paths of pairs as a linear equivalence. -/
def pathEquiv : PairPath M ≃ₗ[ℝ] PairPath M :=
  LinearEquiv.piCongrRight fun _ => h.pairEquiv

/-- The equivalence rotates. -/
theorem pathEquiv_apply (u : PairPath M) (t : ℝ) :
    h.pathEquiv u t = turnPair (e.transition e') (u t) :=
  rfl

/-- The decaying sections correspond. -/
theorem pathEquiv_mem_sections_iff [CompactSpace M] (u : PairPath M) :
    h.pathEquiv u ∈ sections e' ↔ u ∈ sections e := by
  refine ⟨fun hu => ?_, turnPair_mem_sections e e'⟩
  have h' := turnPair_mem_sections e' e hu
  simpa [pathEquiv_apply, h.turnPair_symm] using h'

variable [MeasurableSpace M] [BorelSpace M] [T2Space M] {P : PerturbationFamily e}
  (π : P.Element)

/-- The linearised operators correspond on decaying sections. -/
theorem linearizedOperator_pathEquiv {A : ℝ → Form M} (hA : ∀ t, IsConnection (A t))
    {u : PairPath M} (hu : u ∈ sections e) :
    linearizedOperator (h.rotatedFamily P) (h.rotatedElement π)
        (fun t => matForm (e.transition e') (A t)) (h.pathEquiv u) =
      h.pathEquiv (linearizedOperator P π A u) :=
  h.linearizedOperator_rotated π hA ⟨hu.1, hu.2.1⟩ fun t =>
    ⟨contMDiff_slice (F := fun t => (u t).1) hu.1 t, fun x => (hu.2.2.1 t x).1, fun a =>
      ⟨contMDiff_slice (F := fun t => (u t).2 a) (hu.2.1 a) t, fun x => (hu.2.2.1 t x).2 a⟩⟩

/-- The index one is seen in both frames. -/
theorem hasIndexOne_rotated_iff {A : ℝ → Form M} (hA : ∀ t, IsConnection (A t)) :
    HasIndexOne (h.rotatedFamily P) (h.rotatedElement π)
        (fun t => matForm (e.transition e') (A t)) ↔ HasIndexOne P π A := by
  have := P.compactSpace
  have hS := h.pathEquiv_mem_sections_iff
  have hL := fun u (hu : u ∈ sections e) => h.linearizedOperator_pathEquiv π hA hu
  set Φ := h.pathEquiv
  constructor
  · rintro ⟨m, v, z, hv, hker, hspan, hz, hun⟩
    have hv' : ∀ j, Φ.symm (v j) ∈ sections e := fun j => (hS _).1 (by simpa using (hker j).1)
    refine ⟨m, Φ.symm ∘ v, Φ.symm ∘ z, hv.map' Φ.symm.toLinearMap (LinearEquiv.ker _),
      fun j => ⟨hv' j, Φ.injective ?_⟩, fun u hu h0 => ?_,
      fun j => (hS _).1 (by simpa using hz j), fun w hw => ?_⟩
    · rw [Function.comp_apply, ← hL _ (hv' j), map_zero, Φ.apply_symm_apply]
      exact (hker j).2
    · have := Submodule.mem_map_of_mem (f := Φ.symm.toLinearMap)
        (hspan (Φ u) ((hS u).2 hu) (by rw [hL u hu, h0, map_zero]))
      rwa [Submodule.map_span, ← range_comp, LinearEquiv.coe_coe, Φ.symm_apply_apply] at this
    · refine (existsUnique_congr fun c => ⟨?_, ?_⟩).1 (hun (Φ w) ((hS w).2 hw))
      · rintro ⟨u, hu, h'⟩
        have hu' : Φ.symm u ∈ sections e := (hS _).1 (by simpa using hu)
        refine ⟨Φ.symm u, hu', Φ.injective ?_⟩
        simp only [map_add, map_sum, map_smul, ← hL _ hu', Function.comp_apply,
          Φ.apply_symm_apply, h']
      · rintro ⟨u, hu, h'⟩
        refine ⟨Φ u, (hS u).2 hu, ?_⟩
        rw [← h', map_add, hL u hu]
        simp [map_sum]
  · rintro ⟨m, v, z, hv, hker, hspan, hz, hun⟩
    refine ⟨m, Φ ∘ v, Φ ∘ z, hv.map' Φ.toLinearMap (LinearEquiv.ker _),
      fun j => ⟨(hS _).2 (hker j).1, by
        rw [Function.comp_apply, hL _ (hker j).1, (hker j).2, map_zero]⟩,
      fun u hu h0 => ?_, fun j => (hS _).2 (hz j), fun w hw => ?_⟩
    · obtain ⟨u, rfl⟩ := Φ.surjective u
      rw [hL u ((hS u).1 hu)] at h0
      have := Submodule.mem_map_of_mem (f := Φ.toLinearMap)
        (hspan u ((hS u).1 hu) (Φ.injective (h0.trans (map_zero Φ).symm)))
      rwa [Submodule.map_span, ← range_comp] at this
    · obtain ⟨w, rfl⟩ := Φ.surjective w
      refine (existsUnique_congr fun c => ⟨?_, ?_⟩).1 (hun w ((hS w).1 hw))
      · rintro ⟨u, hu, h'⟩
        refine ⟨Φ u, (hS u).2 hu, ?_⟩
        rw [← h', map_add, hL u hu]
        simp [map_sum]
      · rintro ⟨u, hu, h'⟩
        obtain ⟨u, rfl⟩ := Φ.surjective u
        refine ⟨u, (hS u).1 hu, Φ.injective ?_⟩
        simp only [map_add, map_sum, map_smul, ← hL u ((hS u).1 hu)]
        exact h'

variable (d : OrientationData P π) (d' : OrientationData (h.rotatedFamily P) (h.rotatedElement π))

/-- The representatives of `d'` are the rotated ones of `d`. -/
def IsRotatedData : Prop :=
  ∀ a, d'.rep (h.classEquiv π a) = matForm (e.transition e') (d.rep a)

/-- **Orientation data with the rotated representatives exist** where the rotated end operators
have framings. -/
theorem exists_rotatedData
    (hframe : ∀ a, ∃ b : Border (PairPath M) (PairPath M),
      b.IsFraming (endOperator (h.rotatedFamily P) (h.rotatedElement π)
        (matForm (e.transition e') (d.rep a))) (orientationSections e') (orientationSections e')
        (evalForms M)) :
    ∃ d', h.IsRotatedData π d d' := by
  choose b hb using hframe
  let Φ := h.classEquiv π
  have hrep : ∀ c, ∃ B : IrreducibleCriticalPoint (h.rotatedFamily P) (h.rotatedElement π),
      B.1 = matForm (e.transition e') (d.rep (Φ.symm c)) ∧ IrreducibleCriticalClass.mk B = c := by
    intro c
    obtain ⟨B, hB, hBa⟩ := (d.representative (Φ.symm c)).2
    refine ⟨⟨matForm (e.transition e') B.1, (h.mem_criticalSet_rotated_iff π _).2 B.2.1,
      (h.isIrreducible_matForm _).2 B.2.2⟩, congrArg (matForm (e.transition e')) hB, ?_⟩
    rw [← h.classEquiv_mk π B, hBa]
    exact Φ.apply_symm_apply c
  exact ⟨{ representative := fun c => ⟨_, hrep c⟩
           orientation := fun c => ⟨b (Φ.symm c), hb (Φ.symm c)⟩ },
    fun a => congrArg (fun a' => matForm (e.transition e') (d.rep a')) (Φ.symm_apply_apply a)⟩

variable {d d'} (hrep : h.IsRotatedData π d d')
include hrep

/-- The trajectories of index one correspond. -/
theorem mem_indexOneTrajectories_rotated_iff (a b : IrreducibleCriticalClass P π)
    (A : ℝ → Form M) (g : M → ℍ[ℝ]) :
    ((fun t => matForm (e.transition e') (A t)), g) ∈
        indexOneTrajectories d' (h.classEquiv π a) (h.classEquiv π b) ↔
      (A, g) ∈ indexOneTrajectories d a b := by
  have := P.compactSpace
  refine and_congr_right fun hg => ?_
  rw [hrep a, hrep b, gaugeTransform_matForm e e']
  have hf := h.isFlowLine_rotated_iff π (A := A) (mem_criticalSet_rep d a).1
    (isConnection_gaugeTransform e hg (mem_criticalSet_rep d b).1)
  exact ⟨fun ⟨h1, h2⟩ => ⟨hf.1 h1, (h.hasIndexOne_rotated_iff π (hf.1 h1).1).1 h2⟩,
    fun ⟨h1, h2⟩ => ⟨hf.2 h1, (h.hasIndexOne_rotated_iff π h1.1).2 h2⟩⟩

/-- **The orbits correspond.** -/
theorem trajectoryOrbits_rotated (a b : IrreducibleCriticalClass P π) :
    trajectoryOrbits d' (h.classEquiv π a) (h.classEquiv π b) =
      (fun O => (fun A t => matForm (e.transition e') (A t)) '' O) '' trajectoryOrbits d a b := by
  rw [trajectoryOrbits_eq_image, trajectoryOrbits_eq_image]
  ext O
  constructor
  · rintro ⟨⟨A, g⟩, hA, rfl⟩
    obtain ⟨A, rfl⟩ : ∃ A' : ℝ → Form M, (fun t => matForm (e.transition e') (A' t)) = A :=
      ⟨_, funext fun t => h.symm.matForm_symm (A t)⟩
    exact ⟨_, ⟨(A, g), (h.mem_indexOneTrajectories_rotated_iff π hrep a b A g).1 hA, rfl⟩,
      (translationOrbit_matForm _ A).symm⟩
  · rintro ⟨_, ⟨⟨A, g⟩, hA, rfl⟩, rfl⟩
    exact ⟨_, (h.mem_indexOneTrajectories_rotated_iff π hrep a b A g).2 hA,
      translationOrbit_matForm _ A⟩

/-- The counts differ by the sign by which the signs of all orbits differ. -/
theorem count_rotated (a b : IrreducibleCriticalClass P π) (u : ℤˣ)
    (hsign : ∀ O ∈ trajectoryOrbits d a b, ∀ σ, IsOrbitSign d' (h.classEquiv π a)
      (h.classEquiv π b) ((fun A t => matForm (e.transition e') (A t)) '' O) ((u : ℤ) * σ) ↔
        IsOrbitSign d a b O σ) :
    count d' (h.classEquiv π a) (h.classEquiv π b) = (u : ℤ) * count d a b := by
  classical
  unfold count signedSum
  rw [h.trajectoryOrbits_rotated π hrep, finsum_mem_image
    (Function.Injective.image_injective fun _ _ hAB =>
      funext fun t => h.matForm_injective (congrFun hAB t)).injOn, mul_finsum]
  refine finsum_congr fun O => ?_
  simp only [finsum_eq_if]
  have hiff : ∀ τ, O ∈ trajectoryOrbits d a b →
      (IsOrbitSign d' (h.classEquiv π a) (h.classEquiv π b)
      ((fun A t => matForm (e.transition e') (A t)) '' O) τ ↔
        IsOrbitSign d a b O ((u : ℤ) * τ)) := fun τ hO => by
    rw [← hsign O hO, ← mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_mul]
  split_ifs with hO hex hex' hex'
  · exact hex.unique hex.choose_spec.1 ((hsign O hO _).2 hex'.choose_spec.1)
  · obtain ⟨τ, hτ, huniq⟩ := hex
    refine absurd ⟨_, (hiff τ hO).1 hτ, fun σ hσ => ?_⟩ hex'
    rw [← huniq _ ((hsign O hO σ).2 hσ), ← mul_assoc, ← Units.val_mul, Int.units_mul_self,
      Units.val_one, one_mul]
  · obtain ⟨σ, hσ, huniq⟩ := hex'
    refine absurd ⟨(u : ℤ) * σ, (hsign O hO σ).2 hσ, fun τ hτ => ?_⟩ hex
    rw [← huniq _ ((hiff τ hO).1 hτ), ← mul_assoc, ← Units.val_mul, Int.units_mul_self,
      Units.val_one, one_mul]
  · exact (mul_zero _).symm
  · exact (mul_zero _).symm

/-- **Orbit signs which agree up to signs of generators and degrees give the same homology in
every degree.** -/
theorem nonempty_gradedHomology_equiv_of_orbitSigns (η : IrreducibleCriticalClass P π → ℤˣ)
    (θ : ZMod 8 → ℤˣ)
    (hsign : ∀ j a, HasDegree a j → ∀ b, ∀ O ∈ trajectoryOrbits d a b, ∀ σ,
      IsOrbitSign d' (h.classEquiv π a) (h.classEquiv π b)
          ((fun A t => matForm (e.transition e') (A t)) '' O)
          (((θ j * η a * η b : ℤˣ) : ℤ) * σ) ↔ IsOrbitSign d a b O σ)
    (j : ZMod 8) : Nonempty (gradedHomology d' j ≃+ gradedHomology d j) :=
  nonempty_degreeHomology_equiv_of_signs (h.classEquiv π) (fun i => {a | HasDegree a i})
    (fun i => {a | HasDegree a i}) (fun i a => h.hasDegree_rotated_iff π a i) η θ
    (fun i a ha b => by
      rw [h.count_rotated π hrep a b (θ i * η a * η b) (hsign i a ha b), Units.val_mul,
        Units.val_mul]) j

end IsRotation

end FarTopology.InstantonClosed
