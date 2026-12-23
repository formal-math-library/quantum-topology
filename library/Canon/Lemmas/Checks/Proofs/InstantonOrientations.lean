/-
The signs of the solutions of index zero, and the complexes of two orientation data.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.AdmissibleSwitchTheory
import Canon.InstantonFloer.Closed.Proofs.Gluing.ContinuationCommutes
import Canon.InstantonFloer.Closed.Proofs.Grading.ContinuationHomotopic

/-!
# Counts of continuation and changes of orientation

Over an integral homology sphere regular interpolating data between admissible perturbations have
finitely many solutions of index zero between two classes, each with exactly one sign, which is `1`
or `-1`: no count of a continuation map is a default.  For the constant data of one perturbation
and two orientation data these solutions are the constant lines, so the continuation map multiplies
each generator by a sign.  As it is a chain map, the two complexes differ by the signs of their
generators and are isomorphic.

## Main results

* `Checks.InstantonOrientations.finite_and_sign`: the solutions of index zero and their signs.
* `Checks.InstantonOrientations.fst_indexZeroSolutions`: those of constant data.
* `Checks.InstantonOrientations.not_isOrbitSign_neg`: a trajectory does not have both signs.
* `Checks.InstantonOrientations.exists_equiv_differential`: the complexes of two orientation data.
-/

open scoped Manifold ContDiff Quaternion
open Set InstantonFloer.Closed FarTopology.InstantonClosed

noncomputable section

namespace Checks.InstantonOrientations

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {e e' : OrientedFrame o} {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'}
  {π' : P'.Element}

/-- **The counts of a continuation map are finite sums of signs**: for regular data between
admissible perturbations there are finitely many solutions of index zero between two classes, and
each has exactly one sign, which is `1` or `-1`. -/
theorem finite_and_sign (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) (hπ : IsAdmissible P π)
    (hπ' : IsAdmissible P' π') {H : Homotopy P π P' π'} (hH : H.IsRegular)
    (d : OrientationData P π) (d' : OrientationData P' π') (a : IrreducibleCriticalClass P π)
    (b : IrreducibleCriticalClass P' π') :
    (Prod.fst '' H.indexZeroSolutions d d' a b).Finite ∧
      ∀ A ∈ Prod.fst '' H.indexZeroSolutions d d' a b,
        ∃ σ : ℤ, IsUnit σ ∧ ∀ τ, H.IsSolutionSign d d' a b A τ ↔ τ = σ := by
  obtain ⟨_, _, _, _, _, _⟩ := id hM
  have := finite_irreducibleCriticalClass_of_isGeneric P π hπ.2
  have := finite_irreducibleCriticalClass_of_isGeneric P' π' hπ'.2
  constructor
  · obtain ⟨f, f', hf⟩ := exists_isFlowPotentialPair_of_isAdmissible H hM hH hπ hπ'
    refine finite_fst_indexZeroSolutions_of_isAdmissible hπ hπ' H d d' a b hf.invariant
      hf.invariant' hf.one_le hf.one_le' hf.nonneg
      (fun _ hp => (hf.indexZeroSolutions_value d d' hp).le) ?_
    intro g hg₁ L hL A hA hdec huni
    obtain ⟨K₂, hK₂, hD⟩ := exists_isSliceData_homotopy H
    exact eventually_eq_of_indexZero H d d' hf.invariant' hf.nonneg hf.kernel_eq_zero hK₂ hD
      (fun hα hαi hβ hβi hL' hk =>
        exists_hasTestAdjoint_of_isRegular H hM hπ hπ' hH hD hα hαi hβ hβi hL' hk) a b
      (fun _ hp => (hf.indexZeroSolutions_value d d' hp).le) g hg₁ L hL A hA hdec huni
  · intro A hA
    have hS := hasMovingSwitchTheory_homotopy H hπ hπ'
    obtain ⟨σ, hσ, hu⟩ := hS.existsUnique_isSolutionSign hM hπ hπ' hH d d' hA
    refine ⟨σ, ?_, fun τ => ⟨fun h => hu τ h, fun h => h ▸ hσ⟩⟩
    obtain ⟨⟨A, g⟩, hA, rfl⟩ := hA
    have hnd := fun c hc (_ : IsIrreducible e c) => hπ.2.1 c hc
    have hnd' := fun c hc (_ : IsIrreducible e' c) => hπ'.2.1 c hc
    obtain ⟨δ, hδ⟩ := exists_isShift P π hnd
    obtain ⟨δ', hδ'⟩ := exists_isShift P' π' hnd'
    have hα := isEndFraming_pointFraming d (mem_criticalSet_rep d a) (isIrreducible_rep d a)
    have hβ := isEndFraming_pointFraming d'
      (gaugeTransform_mem_criticalSet P' π' hA.1 (mem_criticalSet_rep d' b))
      (isIrreducible_gaugeTransform (isIrreducible_rep d' b) hA.1)
    rw [pointFraming_rep] at hα
    rw [pointFraming_rep_gauge d' b hA.1] at hβ
    have hsw := hS.switchable () _ _ A _ _ hα hβ (isEndPath_of_homotopy_isFlowLine hA.2.1)
    obtain ⟨bA, c, hp⟩ :=
      exists_isSolutionPair_of_mem_indexZeroSolutions H hM hδ hδ' hH hnd hnd' d d' hA
    obtain ⟨s, hs, hsign⟩ := hsw.exists_isPathSign hp.isPathFraming.1
    rwa [← hu s (isSolutionSign_of_isPathSign hA hp.1 hp.2.1 hp.isPathFraming.1 hsign)]

/-- **The solutions of index zero of constant data** between two orientation data of one
perturbation are the constant lines at the representatives of the first. -/
theorem fst_indexZeroSolutions [T2Space M] [CompactSpace M] {H : Homotopy P π P π}
    (hf : ∀ t, H.frame t = e) (hc : ∀ t, H.coeff t = 0) (d d' : OrientationData P π)
    (a b : IrreducibleCriticalClass P π) :
    Prod.fst '' H.indexZeroSolutions d d' a b = {A | a = b ∧ A = fun _ => d.rep a} := by
  have hmk : ∀ (d : OrientationData P π) (a : IrreducibleCriticalClass P π),
      ∃ B : IrreducibleCriticalPoint P π, B.1 = d.rep a ∧ IrreducibleCriticalClass.mk B = a :=
    fun d a => (d.representative a).2
  obtain ⟨B, hB, hBa⟩ := hmk d a
  obtain ⟨C, hC, hCb⟩ := hmk d' b
  ext A
  constructor
  · rintro ⟨⟨A, g⟩, ⟨hg, hA, hker⟩, rfl⟩
    obtain ⟨hconst, hend⟩ := eq_const_of_isFlowLine ((isFlowLine_constantData_iff hf hc _ _ A).1 hA)
      fun u hu h0 => hker u hu (by rw [linearizedOperator_constantData hf hc, h0])
    refine ⟨?_, hconst⟩
    rw [← hBa, ← hCb]
    exact (Subtype.ext (Quot.sound ⟨g, hg, by
      show B.1 = gaugeTransform e g C.1
      rw [hB, hC, hend]⟩)).symm
  · rintro ⟨rfl, rfl⟩
    obtain ⟨g, hg, hgB⟩ := exists_gauge_of_mk_eq P π (hCb.trans hBa.symm)
    refine ⟨(fun _ => d.rep a, g), ⟨hg, ?_, fun u hu h0 => ?_⟩, rfl⟩
    · rw [← hC, ← hgB, hB, isFlowLine_constantData_iff hf hc]
      exact isFlowLine_const P π (hB ▸ B.2.1)
    · exact eq_zero_of_linearizedOperator_const (hB ▸ B.2.1).1 hu
        (by rw [← linearizedOperator_constantData hf hc]; exact h0)

/-- The opposite of the sign of an unparametrised trajectory is no sign of it. -/
theorem not_isOrbitSign_neg {d : OrientationData P π} {a b : IrreducibleCriticalClass P π}
    {O : Set (ℝ → Form M)} {σ : ℤ} (h : IsOrbitSign d a b O σ) : ¬ IsOrbitSign d a b O (-σ) := by
  intro h'
  obtain ⟨p, hp, hO⟩ := h.1
  obtain ⟨hu, ⟨bA, c, hpair, hglue⟩, -⟩ := h.2 p hp hO
  have hσ : σ = -σ := (h'.2 p hp hO).2.2 bA c hpair σ hu hglue
  exact hu.ne_zero (by omega)

/-- **Another orientation of the generators changes the counts by their signs**: for two
orientation data of an admissible perturbation each generator has a sign `ε`, and the number of
trajectories from `a` to `b` changes by the factor `ε a * ε b`.  The map which multiplies each
generator by its sign is an isomorphism of the two complexes. -/
theorem exists_equiv_differential (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    (hπ : IsAdmissible P π) (d d' : OrientationData P π) :
    ∃ (ε : IrreducibleCriticalClass P π → ℤˣ)
      (φ : (IrreducibleCriticalClass P π →₀ ℤ) ≃ₗ[ℤ] (IrreducibleCriticalClass P π →₀ ℤ)),
      (∀ a b, count d' a b = ε a * ε b * count d a b) ∧ (∀ x a, φ x a = ε a * x a) ∧
        ∀ x, φ (differential d x) = differential d' (φ x) := by
  classical
  obtain ⟨_, _, _, _, _, _⟩ := id hM
  have := finite_irreducibleCriticalClass_of_isGeneric P π hπ.2
  obtain ⟨H, hf, hc⟩ := exists_constantData P π
  have hH := isRegular_constantData hπ hf hc
  have hset := fst_indexZeroSolutions hf hc d d'
  have hsign : ∀ a, ∃ ε : ℤˣ, ∀ τ, H.IsSolutionSign d d' a a (fun _ => d.rep a) τ ↔ τ = ε := by
    intro a
    obtain ⟨σ, ⟨ε, rfl⟩, h⟩ := (finite_and_sign hM hπ hπ hH d d' a a).2 (fun _ => d.rep a)
      (by rw [hset]; exact ⟨rfl, rfl⟩)
    exact ⟨ε, h⟩
  choose ε hε using hsign
  have hmap : H.continuationMap d d' = matrixMap fun a b => if a = b then (ε a : ℤ) else 0 := by
    rw [Homotopy.continuationMap]
    congr 1
    funext a b
    rw [hset]
    by_cases hab : a = b
    · subst hab
      rw [if_pos rfl, signedSum_eq_finsum (s := fun _ => (ε a : ℤ)) fun A hA => ?_]
      · simp
      · obtain ⟨-, rfl⟩ := hA
        exact ⟨(hε a _).2 rfl, fun σ hσ => (hε a σ).1 hσ⟩
    · rw [if_neg hab, show {A : ℝ → Form M | a = b ∧ A = fun _ => d.rep a} = ∅ by simp [hab]]
      simp [signedSum]
  have hval : ∀ x a, H.continuationMap d d' x a = ε a * x a := fun x a => by
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add, Finsupp.add_apply, hx, hy, Finsupp.add_apply, mul_add]
    | single b r =>
      rw [hmap, matrixMap_single_apply, Finsupp.single_apply]
      split_ifs with h
      · rw [h, mul_comm]
      · simp
  have hcomm := continuationMap_comm_of_switchTheory hM hπ hπ H hH d d'
    (hasSwitchTheory_of_isAdmissible hπ) (hasSwitchTheory_of_isAdmissible hπ)
  have hsq : ∀ a, (ε a : ℤ) * ε a = 1 := fun a => by
    rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  refine ⟨ε, LinearEquiv.ofInvolutive (H.continuationMap d d') fun x => Finsupp.ext fun a => ?_,
    fun a b => ?_, hval, LinearMap.congr_fun hcomm⟩
  · rw [hval, hval, ← mul_assoc, hsq, one_mul]
  · have h := DFunLike.congr_fun (LinearMap.congr_fun hcomm (Finsupp.single a 1)) b
    have h1 : H.continuationMap d d' (Finsupp.single a 1) = Finsupp.single a (ε a : ℤ) :=
      Finsupp.ext fun c => by
        rw [hval, Finsupp.single_apply, Finsupp.single_apply]
        split_ifs with h
        · rw [h, mul_one]
        · rw [mul_zero]
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hval, h1, differential, differential,
      matrixMap_single_apply, matrixMap_single_apply, one_mul] at h
    calc count d' a b = ε a * (ε a * count d' a b) := by rw [← mul_assoc, hsq, one_mul]
      _ = ε a * ε b * count d a b := by rw [← h, mul_assoc]

end Checks.InstantonOrientations
