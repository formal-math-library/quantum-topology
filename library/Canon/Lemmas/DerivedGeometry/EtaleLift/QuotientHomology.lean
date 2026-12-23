import Canon.Lemmas.DerivedGeometry.EtaleLift.BaseChangeCriterion
import Canon.Lemmas.DerivedGeometry.EtaleLift.VariableHomology

/-!
# The homology of a quotient of `A[x]`

Let `h : A[x] → E` identify the homology of `E` with that of `A[x]` modulo some polynomials over
the cycles of `A`.  Then `H₀(E)` is `H₀(A)[x]` modulo their classes and the homology of `E` is the
base change of the homology of `A`, in every degree.

## Main definitions

* `CommDGAlgCat.polynomialPresentation h`: the map `H₀(A)[x] → H₀(E)`.

## Main results

* `CommDGAlgCat.ker_polynomialPresentation`: its kernel.
* `CommDGAlgCat.isHomologyBaseChange_of_isHomologyQuotient`: base change in every degree.
-/

universe u

open CategoryTheory TensorProduct

namespace CommDGAlgCat

variable {k : Type u} [CommRing k] {A E : CommDGAlgCat.{u} k} {σ : Type}
  (h : adjoinVariables A σ ⟶ E) {J : Ideal (MvPolynomial σ (zeroCycles A))}

/-- An additive map on the cycles of `A[x]` is known on monomials. -/
theorem addHom_ext_cycles {q : ℤ} {G : Type*} [AddCommGroup G]
    {f f' : homogeneousCycles (adjoinVariables A σ) q →+ G}
    (h : ∀ e a (ha : a ∈ homogeneousCycles A q),
      f ⟨_, single_mem_cycles ha e⟩ = f' ⟨_, single_mem_cycles ha e⟩) : f = f' := by
  ext ⟨z, hz⟩
  suffices hz' : ∃ h' : z ∈ homogeneousCycles (adjoinVariables A σ) q, f ⟨z, h'⟩ = f' ⟨z, h'⟩
    from hz'.2
  refine cycles_induction (P := fun z : VariableExtension A σ =>
    ∃ h' : z ∈ homogeneousCycles (adjoinVariables A σ) q, f ⟨z, h'⟩ = f' ⟨z, h'⟩) hz
    ⟨zero_mem (homogeneousCycles (adjoinVariables A σ) q), ?_⟩ ?_
    fun e a ha => ⟨single_mem_cycles ha e, h e a ha⟩
  · exact (map_zero f).trans (map_zero f').symm
  · rintro w w' ⟨h, e⟩ ⟨h', e'⟩
    exact ⟨add_mem (S := Submodule k (adjoinVariables A σ).obj.carrier) h h',
      (map_add f ⟨w, h⟩ ⟨w', h'⟩).trans ((congrArg₂ (· + ·) e e').trans (map_add f' _ _).symm)⟩

/-- Every cycle of degree zero of `A[x]` is a polynomial over the cycles of `A`. -/
theorem polynomialCycle_surjective :
    Function.Surjective (polynomialCycle A σ) := by
  intro z
  suffices h : ∃ p, ((polynomialCycle A σ p).1 : VariableExtension A σ) = z.1 by
    obtain ⟨p, hp⟩ := h
    exact ⟨p, Subtype.ext hp⟩
  refine cycles_induction (q := 0) (P := fun w : VariableExtension A σ =>
      ∃ p, ((polynomialCycle A σ p).1 : VariableExtension A σ) = w) ⟨z.2.1, z.2.2⟩
    ⟨0, by rw [map_zero]; rfl⟩ ?_ fun e a ha => ⟨MvPolynomial.monomial e ⟨a, ha⟩,
      polynomialCycle_monomial A σ e _⟩
  rintro w w' ⟨p, rfl⟩ ⟨p', rfl⟩
  exact ⟨p + p', by rw [map_add]; rfl⟩

/-- The class of a cycle of degree zero vanishes exactly when it bounds. -/
theorem zeroCycleClass_eq_zero_iff {B : CommDGAlgCat.{u} k} (c : zeroCycles B) :
    zeroCycleClass B c = 0 ↔ c.1 ∈ homogeneousBoundaries B 0 :=
  Subtype.ext_iff.trans (homologyClass_eq_zero_iff (homogeneousOfZero c))

variable (A) in
/-- The classes in degree zero, in the ring `H₀(A)`. -/
noncomputable def zeroClasses : CycleClasses A 0 A.homologyZero A.homologyZero where
  scalar := zeroCycleClass A
  scalar_surjective := zeroCycleClass_surjective
  cls := (zeroCycleClass A).toAddMonoidHom.comp
    { toFun := fun z => ⟨z.1, z.2⟩, map_zero' := rfl, map_add' := fun _ _ => rfl }
  cls_surjective c := by
    obtain ⟨z, rfl⟩ := zeroCycleClass_surjective c
    exact ⟨⟨z.1, z.2⟩, rfl⟩
  cls_eq_zero_iff z := zeroCycleClass_eq_zero_iff _
  cls_mul z c := by
    show zeroCycleClass A ⟨z.1 * c.1, _⟩ = zeroCycleClass A c * zeroCycleClass A ⟨z.1, z.2⟩
    rw [← map_mul, mul_comm c]
    rfl

/-- The degree-zero class of a polynomial cycle. -/
theorem variableClass_polynomialCycle (p : MvPolynomial σ (zeroCycles A)) :
    (zeroClasses A).variableClass ⟨(polynomialCycle A σ p).1, (polynomialCycle A σ p).2⟩ =
      MvPolynomial.map (zeroCycleClass A) p ⊗ₜ 1 := by
  have h1 : (1 : A.obj.carrier) ∈ homogeneousCycles A 0 := (homogeneousOfZero (1 : zeroCycles A)).2
  have hv : (zeroClasses A).variableClass (σ := σ) ⟨_, single_mem_cycles h1 0⟩ =
      (1 : MvPolynomial σ A.homologyZero) ⊗ₜ[A.homologyZero] (1 : A.homologyZero) := by
    rw [CycleClasses.variableClass_single _ h1]
    exact congrArg _ (map_one (zeroCycleClass A))
  have h := (zeroClasses A).variableClass_mul (single_mem_cycles h1 0) p
  rw [hv, TensorProduct.smul_tmul', smul_eq_mul, mul_one] at h
  refine Eq.trans (congrArg _ (Subtype.ext ?_)) h
  exact (one_mul (M := VariableExtension A σ) _).symm

/-- The presentation `H₀(A)[x] → H₀(E)`. -/
noncomputable def polynomialPresentation :
    MvPolynomial σ A.homologyZero →+* E.homologyZero :=
  MvPolynomial.eval₂Hom (homologyZeroMap (toAdjoinVariables A σ ≫ h)) fun o =>
    zeroCycleClass E (zeroCyclesMap h (adjoinedVariable A σ o))

/-- The presentation on a polynomial over the cycles. -/
theorem polynomialPresentation_map (p : MvPolynomial σ (zeroCycles A)) :
    polynomialPresentation h (MvPolynomial.map (zeroCycleClass A) p) =
      zeroCycleClass E (zeroCyclesMap h (polynomialCycle A σ p)) := by
  suffices h' : (polynomialPresentation h).comp (MvPolynomial.map (zeroCycleClass A)) =
      ((zeroCycleClass E).comp (zeroCyclesMap h).toRingHom).comp (polynomialCycle A σ) from
    RingHom.congr_fun h' p
  refine MvPolynomial.ringHom_ext (fun c => ?_) fun o => ?_
  · simp only [RingHom.comp_apply, MvPolynomial.map_C, polynomialPresentation,
      MvPolynomial.eval₂Hom_C, polynomialCycle, homologyZeroMap_zeroCycleClass]
    rfl
  · simp only [RingHom.comp_apply, MvPolynomial.map_X, polynomialPresentation,
      MvPolynomial.eval₂Hom_X', polynomialCycle]
    rfl

variable {h} (hq : IsHomologyQuotient h (J.map (polynomialCycle A σ)))
include hq

/-- The presentation is onto. -/
theorem polynomialPresentation_surjective : Function.Surjective (polynomialPresentation h) := by
  intro e
  obtain ⟨x, rfl⟩ := zeroCycleClass_surjective e
  obtain ⟨z, hz, hxz⟩ := hq.surjective 0 x.1 ⟨x.2.1, x.2.2⟩
  obtain ⟨p, hp⟩ := polynomialCycle_surjective (σ := σ) (A := A) ⟨z, hz⟩
  refine ⟨MvPolynomial.map (zeroCycleClass A) p, ?_⟩
  rw [polynomialPresentation_map, eq_comm, ← sub_eq_zero, ← map_sub, zeroCycleClass_eq_zero_iff, hp]
  exact hxz

/-- **The kernel of the presentation.** -/
theorem ker_polynomialPresentation :
    RingHom.ker (polynomialPresentation h) = J.map (MvPolynomial.map (zeroCycleClass A)) := by
  refine le_antisymm (fun p hp => ?_) ?_
  · obtain ⟨p, rfl⟩ := MvPolynomial.map_surjective _ (zeroCycleClass_surjective (A := A)) p
    rw [RingHom.mem_ker, polynomialPresentation_map, zeroCycleClass_eq_zero_iff] at hp
    have h' := (hq.mem_boundaries_iff 0 _ (polynomialCycle A σ p).2).1 hp
    rw [(zeroClasses A).mem_relationCycles_iff ⟨_, (polynomialCycle A σ p).2⟩,
      variableClass_polynomialCycle] at h'
    exact MvPolynomial.mem_of_tmul_one_mem h'
  · refine Ideal.map_le_iff_le_comap.2 fun p hp => ?_
    rw [Ideal.mem_comap, RingHom.mem_ker, polynomialPresentation_map, zeroCycleClass_eq_zero_iff]
    refine (hq.mem_boundaries_iff 0 _ (polynomialCycle A σ p).2).2 ?_
    have h' := mul_mem_relationCycles (homogeneousOfZero (1 : zeroCycles _)).2
      (Ideal.mem_map_of_mem (polynomialCycle A σ) hp)
    simpa [homogeneousOfZero] using h'

omit hq in
set_option synthInstance.maxHeartbeats 100000 in
/-- The presentation times a class of `A` is the class of a monomial. -/
theorem polynomialPresentation_smul {q : ℤ} (e : σ →₀ ℕ) {a : A.obj.carrier}
    (ha : a ∈ homogeneousCycles A q) :
    polynomialPresentation h (MvPolynomial.monomial e 1) •
        homologyModuleMap (toAdjoinVariables A σ ≫ h) q (toHomologyModule A q ⟨a, ha⟩) =
      toHomologyModule E q ⟨_, map_mem_cycles h (single_mem_cycles ha e)⟩ := by
  have h' : polynomialPresentation h (MvPolynomial.monomial e 1) =
      zeroCycleClass E (zeroCyclesMap h (polynomialCycle A σ (MvPolynomial.monomial e 1))) :=
    (congrArg _ ((MvPolynomial.map_monomial _ _ _).trans
      (congrArg _ (map_one (zeroCycleClass A)))).symm).trans (polynomialPresentation_map h _)
  rw [h', homologyModuleMap_toHomologyModule]
  refine (toHomologyModule_mul q ⟨_, map_mem_cycles (toAdjoinVariables A σ ≫ h) ha⟩
    (zeroCyclesMap h (polynomialCycle A σ (MvPolynomial.monomial e 1)))).symm.trans ?_
  refine congrArg (fun z => toHomologyModule E q z) (Subtype.ext ?_)
  refine (map_mul h.hom.toAlgHom _ _).symm.trans (congrArg _ ?_)
  show @HMul.hMul (VariableExtension A σ) (VariableExtension A σ) (VariableExtension A σ) _
    (AddMonoidAlgebra.single 0 a) (polynomialCycle A σ (MvPolynomial.monomial e 1)).1 = _
  refine Eq.trans (congrArg (fun t : VariableExtension A σ => AddMonoidAlgebra.single 0 a * t)
    (polynomialCycle_monomial A σ e 1)) ?_
  rw [AddMonoidAlgebra.single_mul_single, zero_add,
    show ((1 : zeroCycles A).1) = 1 from rfl, mul_one]

set_option synthInstance.maxHeartbeats 100000 in
/-- **Base change in every degree.** -/
theorem isHomologyBaseChange_of_isHomologyQuotient :
    IsHomologyBaseChange (toAdjoinVariables A σ ≫ h) := by
  intro q
  have hC : ∀ c, polynomialPresentation h (MvPolynomial.C c) =
      homologyZeroMap (toAdjoinVariables A σ ≫ h) c := fun c => MvPolynomial.eval₂Hom_C _ _ c
  let Q := homologyClasses A q
  let L := MvPolynomial.presentationMap (C := A.homologyZero) (S := E.homologyZero)
    (M := A.homologyModule q) (N := E.homologyModule q) (polynomialPresentation h) hC
    (homologyModuleMap (toAdjoinVariables A σ ≫ h) q)
  let cl : homogeneousCycles (adjoinVariables A σ) q →+ E.homologyModule q :=
    (toHomologyModule E q).comp (h.hom.toAlgHom.toLinearMap.restrict
      fun _ hz => map_mem_cycles h hz).toAddMonoidHom
  have hcl : ∀ z, L (Q.variableClass z) = cl z := by
    suffices h' : L.comp Q.variableClass = cl from DFunLike.congr_fun h'
    refine addHom_ext_cycles fun e a ha => ?_
    rw [AddMonoidHom.comp_apply, Q.variableClass_single ha]
    exact (MvPolynomial.presentationMap_tmul _ hC _ _ _).trans (polynomialPresentation_smul e ha)
  refine MvPolynomial.isBaseChangeAlong_of_comparison (C := A.homologyZero) (S := E.homologyZero)
    (M := A.homologyModule q) (N := E.homologyModule q) _ (polynomialPresentation_surjective hq)
    hC Q.variableClass Q.variableClass_surjective cl (fun y => ?_) hcl
    (ker_polynomialPresentation hq).ge fun w hw => ?_
  · obtain ⟨x, rfl⟩ := toHomologyModule_surjective q y
    obtain ⟨z, hz, hxz⟩ := hq.surjective q x.1 x.2
    refine ⟨⟨z, hz⟩, Eq.symm (sub_eq_zero.1 ?_)⟩
    exact (map_sub (toHomologyModule E q) _ _).symm.trans ((toHomologyModule_eq_zero_iff _).2 hxz)
  · exact (Q.mem_relationCycles_iff w).1
      ((hq.mem_boundaries_iff q w.1 w.2).1 ((toHomologyModule_eq_zero_iff _).1 hw))

end CommDGAlgCat
