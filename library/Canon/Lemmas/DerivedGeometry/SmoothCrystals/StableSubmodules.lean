import Canon.Lemmas.DerivedGeometry.SmoothCrystals.CharacteristicPrimes
import Canon.Lemmas.RingTheory.StableSubmodules

/-!
# Operators on inverse images, and stable finite submodules

The units and the coefficients of an inverse image of a module over differential operators carry
the operators which extend one of the source, and those which are linear over the source.  If a
module is an inverse image along two maps of algebras, operators of both kinds preserve a finitely
generated submodule around every element.

## Main results

* `DerivedGeometry.SmoothCrystals.smul_inverseImageUnit`
* `DerivedGeometry.SmoothCrystals.exists_generators`
* `DerivedGeometry.SmoothCrystals.exists_fg_forall_smul_mem`
-/

noncomputable section

universe u

open CategoryTheory TensorProduct

namespace DerivedGeometry.SmoothCrystals

attribute [local instance] functionsModule

variable {k R S : Type u} [Field k] [CommRing R] [CommRing S] [Algebra k R]
  [Algebra k S] [Algebra R S] [IsScalarTower k R S] [Algebra.Smooth k R]

/-- An operator that extends one of the source acts on the unit of an inverse image through it. -/
theorem smul_inverseImageUnit (M : ModuleCat.{u} (differentialOperators k R))
    {P : differentialOperators k S} {D : differentialOperators k R}
    (h : ∀ r, P.1 (algebraMap R S r) = algebraMap R S (D.1 r)) (x : M) :
    P • inverseImageUnit S M x = inverseImageUnit S M (D • x) := by
  let D' : operators k R R := ⟨D.1, (mem_operators k R R).2 D.2⟩
  refine (inducedAction_tmul M (mulOperator_smul M) P 1 x).trans ?_
  rw [show postcompose k R S P ((1 : S) ⊗ₜ[R] oneOperator k R) = (1 : S) ⊗ₜ[R] D' from
    transfer_ext fun r => by
      rw [contract_postcompose]
      refine Eq.trans ?_ ((h r).trans (Algebra.algebraMap_eq_smul_one _))
      exact congrArg P.1 (Algebra.algebraMap_eq_smul_one r).symm]
  rfl

/-- An operator that is linear over the source acts on an inverse image through the coefficients. -/
theorem smul_smul_inverseImageUnit (M : ModuleCat.{u} (differentialOperators k R))
    {P : differentialOperators k S}
    (h : ∀ s r, P.1 (s * algebraMap R S r) = P.1 s * algebraMap R S r) (s : S) (x : M) :
    P • (mulOperator s : differentialOperators k S) • inverseImageUnit S M x =
      (mulOperator (P.1 s) : differentialOperators k S) • inverseImageUnit S M x := by
  have h1 (s : S) : (mulOperator s : differentialOperators k S) • inverseImageUnit S M x =
      toTensor M (s ⊗ₜ[R] x) := by
    refine (inducedAction_mulOperator M (mulOperator_smul M) s ((1 : S) ⊗ₜ[R] x)).trans ?_
    rw [smul_tmul', smul_eq_mul, mul_one]
    rfl
  rw [h1, h1]
  refine (inducedAction_tmul M (mulOperator_smul M) P s x).trans ?_
  rw [show postcompose k R S P (s ⊗ₜ[R] oneOperator k R) = P.1 s ⊗ₜ[R] oneOperator k R from
    transfer_ext fun r => by
      rw [contract_postcompose]
      have h2 (s : S) : contract k R S (s ⊗ₜ[R] oneOperator k R) r = s * algebraMap R S r := by
        simp [oneOperator, Algebra.smul_def, mul_comm]
      rw [h2, h2, h], LinearMap.lTensor_tmul, actionMap_apply,
    show toDifferentialOperator k R (oneOperator k R) = 1 from rfl, one_smul]
  rfl

/-- A pure tensor is a multiple of a unit. -/
theorem mulOperator_smul_inverseImageUnit (M : ModuleCat.{u} (differentialOperators k R)) (s : S)
    (x : M) : (mulOperator s : differentialOperators k S) • inverseImageUnit S M x =
      toTensor M (s ⊗ₜ[R] x) := by
  refine (inducedAction_mulOperator M (mulOperator_smul M) s ((1 : S) ⊗ₜ[R] x)).trans ?_
  rw [smul_tmul', smul_eq_mul, mul_one]
  rfl

/-- A module that is an inverse image has generators on which operators that are linear over the
source act through the coefficients. -/
theorem exists_generators {M : ModuleCat.{u} (differentialOperators k R)}
    {N : ModuleCat.{u} (differentialOperators k S)} (e : (inverseImage k R S).obj M ≅ N) :
    ∃ g : M → N, Submodule.span S (Set.range g) = ⊤ ∧ ∀ P : differentialOperators k S,
      (∀ s r, P.1 (s * algebraMap R S r) = P.1 s * algebraMap R S r) → ∀ (s : S) (x : M),
        P • s • g x = P.1 s • g x := by
  refine ⟨fun x => e.hom.hom (inverseImageUnit S M x), ?_, fun P hP s x => ?_⟩
  · have h (t : S ⊗[R] M) : e.hom.hom (toTensor M t) ∈
        Submodule.span S (Set.range fun x => e.hom.hom (inverseImageUnit S M x)) := by
      induction t using TensorProduct.induction_on with
      | zero => exact (map_zero e.hom.hom) ▸ Submodule.zero_mem _
      | add x y hx hy => exact (map_add e.hom.hom (toTensor M x) (toTensor M y)) ▸ add_mem hx hy
      | tmul s x =>
        rw [← mulOperator_smul_inverseImageUnit, map_smul]
        exact Submodule.smul_mem _ s (Submodule.subset_span ⟨x, rfl⟩)
    refine eq_top_iff.2 fun y _ => ?_
    have h2 := h (e.inv.hom y)
    rwa [show e.hom.hom (toTensor M (e.inv.hom y)) = y from
      ConcreteCategory.congr_hom e.inv_hom_id y] at h2
  · have := congrArg e.hom.hom (smul_smul_inverseImageUnit M hP s x)
    rwa [map_smul, map_smul, map_smul] at this

/-- **Stable finite submodules**: for two presentations of a module as an inverse image along maps
of algebras, the operators of the source that extend to operators which are linear over the second
map preserve a finitely generated submodule around every element. -/
theorem exists_fg_forall_smul_mem [IsNoetherianRing S] [Module.FaithfullyFlat R S]
    {M : ModuleCat.{u} (differentialOperators k R)} {M' : ModuleCat.{u} (differentialOperators k S)}
    (e : (inverseImage k R S).obj M ≅ M') (j : R →ₐ[k] S) {g : M → M'}
    (hg : Submodule.span S (Set.range g) = ⊤) (hgP : ∀ P : differentialOperators k S,
      (∀ s r, P.1 (s * j r) = P.1 s * j r) → ∀ (s : S) (x : M), P • s • g x = P.1 s • g x) (x : M) :
    ∃ N : Submodule R M, N.FG ∧ x ∈ N ∧
      ∀ (D : differentialOperators k R) (P : differentialOperators k S),
        (∀ r, P.1 (algebraMap R S r) = algebraMap R S (D.1 r)) →
          (∀ s r, P.1 (s * j r) = P.1 s * j r) → ∀ y ∈ N, D • y ∈ N := by
  let _ : Module R M' := Module.compHom M' (algebraMap R S)
  have : IsScalarTower R S M' := ⟨fun r s y => by
    rw [Algebra.smul_def, mul_smul]
    rfl⟩
  let e' : (inverseImage k R S).obj M ≃ₗ[S] M' :=
    { e.toLinearEquiv with map_smul' := fun s y => e.hom.hom.map_smul (mulOperator s) y }
  have hu (r : R) (x : M) : inverseImageUnit S M (r • x) =
      (mulOperator (algebraMap R S r) : differentialOperators k S) • inverseImageUnit S M x :=
    Eq.trans (TensorProduct.tmul_smul r (1 : S) x) <| Eq.trans
      (algebraMap_smul S r ((1 : S) ⊗ₜ[R] x)).symm
      (inducedAction_mulOperator M (mulOperator_smul M) _ ((1 : S) ⊗ₜ[R] x)).symm
  let ℓ : M →ₗ[R] M' :=
    { e.hom.hom.toAddMonoidHom.comp (inverseImageUnit S M) with
      map_smul' := fun r x => (congrArg e.hom.hom (hu r x)).trans (e.hom.hom.map_smul _ _) }
  have hℓ : IsBaseChange S ℓ := .of_equiv ((inverseImageFunctions M).symm.trans e') fun x => rfl
  obtain ⟨N, hN, hxN, h⟩ := hℓ.exists_fg_forall_mem hg x
  refine ⟨N, hN, hxN, fun D P hPD hP => h (D • ·) (DistribSMul.toAddMonoidHom M' P) (fun y => ?_)
    fun s y => ?_⟩
  · exact (e.hom.hom.map_smul P (inverseImageUnit S M y)).symm.trans
      (congrArg e.hom.hom (smul_inverseImageUnit M hPD y))
  · change P • s • g y ∈ _
    rw [hgP P hP]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

end DerivedGeometry.SmoothCrystals

end
