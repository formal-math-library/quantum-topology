/-
Integrals of ψ and Hodge classes over the moduli spaces of stable curves are rational.
-/
import Canon.Lemmas.Algebra.ComplexAutomorphism
import Canon.Lemmas.AlgebraicGeometry.Moduli.HodgeIntegral.HodgeClasses
import Canon.Lemmas.FurtherTheory.DeligneMumford.Data
import Canon.Lemmas.GromovWitten.Hodge.Family
import Canon.Lemmas.SingularCohomology.CoefficientMap
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.Discharge.SectionSheets
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Hodge integrals are rational

A field automorphism of `ℂ` acts on the cohomology with complex coefficients.  It keeps what is
determined by conditions on integral values: the integral over `M̄_{g,n}`, the classes `ψ_i` and the
Chern classes of the Hodge bundle.  So the integral of a product of these classes is a complex
number that every automorphism fixes, a rational number.

## Main results

* `GromovWitten.integral_conjugate`: the integral of the image of a class.
* `GromovWitten.existsUnique_rat_eq_integral`: the integrals of products of `λ_j` and `ψ_i`.
-/

open AlgebraicTopology CategoryTheory FurtherTheory FurtherTheory.DeligneMumford
  ModuliIntersectionData Opposite Simplicial StableMappingClass.Moduli StableMappingClass.Recon
  StableNodalCurve

universe u

noncomputable section

namespace GromovWitten

section Conjugate

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (σ : ℂ ≃+* ℂ)

/-- The action of a field automorphism of `ℂ` on the cohomology with complex coefficients. -/
abbrev conjugate : ComplexCohomology X →+* ComplexCohomology X :=
  coefficientMap (σ : ℂ →+* ℂ)

/-- The class of a cocycle goes to that of the cocycle with the conjugate values. -/
theorem conjugate_of_mk {k : ℕ} (u : singularCocyclesB ℂ X ℂ k) :
    conjugate σ (ComplexCohomology.of k (Submodule.Quotient.mk u)) =
      ComplexCohomology.of k (Submodule.Quotient.mk (coefficientCocycleMap (σ : ℂ →+* ℂ) k u)) :=
  coefficientMap_of _ _ _

/-- The conjugate of a cochain that vanishes on a subspace vanishes there. -/
theorem coefficientCocycleMap_mem_relativeCochains {S : Set X} {k : ℕ}
    {u : singularCocyclesB ℂ X ℂ k} (hu : u.1 ∈ relativeCochains ℂ X ℂ S k) :
    (coefficientCocycleMap (σ : ℂ →+* ℂ) k u).1 ∈ relativeCochains ℂ X ℂ S k :=
  funext fun s => (congrArg σ (congrFun hu s)).trans (map_zero σ)

/-- Chern classes do not change: their conditions speak of integral values alone. -/
theorem isChernClasses_conjugate {V B : Type u} [MulAction ℂ V] [TopologicalSpace V]
    [TopologicalSpace B] {p : C(V, B)} {r : ℕ} {c : ℕ → ComplexCohomology B}
    (h : IsChernClasses p r c) : IsChernClasses p r fun j => conjugate σ (c j) := by
  obtain ⟨hp, h0, hr, hd, π, ζ, hπ, ⟨u, rfl, hu, hv⟩, hsum⟩ := h
  refine ⟨hp, (congrArg _ h0).trans (map_one _),
    fun j hj => (congrArg _ (hr j hj)).trans (map_zero _), fun j => ?_, π, _, hπ,
    ⟨coefficientCocycleMap (σ : ℂ →+* ℂ) _ u, (conjugate_of_mk σ u).symm,
      coefficientCocycleMap_mem_relativeCochains σ hu, fun x hx q s hq hs =>
        (congrArg σ (hv x hx q s hq hs)).trans (map_one σ)⟩, ?_⟩
  · obtain ⟨a, ha⟩ := hd j
    exact ⟨_, (congrArg _ ha).trans (coefficientMap_of _ _ a)⟩
  have := congrArg (conjugate σ) hsum
  simpa only [map_sum, map_mul, map_pow, map_zero,
    coefficientMap_singularCohomologyRingMap] using this

end Conjugate

variable {g n : ℕ} (σ : ℂ ≃+* ℂ)

/-- The integral of the image of a class under a field automorphism. -/
theorem integral_conjugate (x : ComplexCohomology (Moduli g n)) :
    integral g n (conjugate σ x) = σ (integral g n x) := by
  let J : ComplexCohomology (Moduli g n) →ₗ[ℂ] ℂ :=
    { toFun := fun x => σ.symm (integral g n (conjugate σ x))
      map_add' := fun x y => by simp only [map_add]
      map_smul' := fun r x => by
        rw [coefficientMap_smul, map_smul, smul_eq_mul, map_mul]
        exact congrArg (· * _) (σ.symm_apply_apply r) }
  have hI := (existsUnique_integral g n).choose_spec.1
  refine (σ.apply_symm_apply _).symm.trans (congrArg σ (DFunLike.congr_fun
    ((existsUnique_integral g n).unique (y₁ := J) ⟨fun k a hk => ?_,
      fun φ C hφ p hp s hs u hu => ?_⟩ hI) x))
  · obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    exact (congrArg σ.symm ((congrArg _ (conjugate_of_mk σ u)).trans (hI.1 k _ hk))).trans
      (map_zero σ.symm)
  · have h := hI.2 φ C hφ p hp s hs _ (coefficientCocycleMap_mem_relativeCochains σ hu)
    rw [← conjugate_of_mk] at h
    refine Eq.trans ?_ ((congrArg σ.symm h).trans (σ.symm_apply_apply _))
    rw [map_mul, map_natCast]
    rfl

/-- The push-forward along a map, for integrations that are equivariant. -/
theorem pushforward_conjugate {X : Type 1} [TopologicalSpace X] (f : C(X, Moduli g n))
    {I : ComplexCohomology X →ₗ[ℂ] ℂ} (hI : ∀ x, I (conjugate σ x) = σ (I x))
    (α : ComplexCohomology X) :
    pushforward f I (conjugate σ α) = conjugate σ (pushforward f I α) := by
  refine (isPushforward_iff.1 fun γ => ?_).symm
  have h : ∀ {Z : Type 1} [TopologicalSpace Z] (z : ComplexCohomology Z),
      conjugate σ (conjugate σ.symm z) = z := fun z => coefficientMap_symm_apply σ.symm z
  rw [← h γ, ← map_mul, integral_conjugate, isPushforward_iff.2 rfl, ← hI, map_mul,
    coefficientMap_singularCohomologyRingMap]

/-- The classes `ψ_i` do not change. -/
theorem conjugate_psi (i : Fin n) : conjugate σ (DeligneMumford.psi (g := g) i) = DeligneMumford.psi i := by
  rw [DeligneMumford.psi, map_neg, coefficientMap_singularCohomologyRingMap, ← pushforward_conjugate σ _
    (integral_conjugate σ), map_one]

/-- The Hodge classes do not change. -/
theorem conjugate_hodgeClass (j : ℕ) :
    conjugate σ (hodgeClass g n j : ComplexCohomology (Moduli g n)) = hodgeClass g n j :=
  eq_hodgeClass_of_isHodgeClasses (isChernClasses_conjugate σ (isHodgeClasses_hodgeClass g n)) j

/-- Two families with the same values, counted with multiplicity, differ by a permutation. -/
theorem exists_perm_of_map_univ_eq {k k' : Fin n → ℕ}
    (h : Finset.univ.val.map k = Finset.univ.val.map k') :
    ∃ τ : Equiv.Perm (Fin n), k' = k ∘ τ := by
  rw [Fin.univ_val_map, Fin.univ_val_map, Multiset.coe_eq_coe] at h
  have hs : k ∘ Tuple.sort k = k' ∘ Tuple.sort k' := List.ofFn_injective <|
    (((Tuple.sort k).ofFn_comp_perm k).trans
      (h.trans ((Tuple.sort k').ofFn_comp_perm k').symm)).eq_of_pairwise'
      (Tuple.monotone_sort k).sortedLE_ofFn.pairwise (Tuple.monotone_sort k').sortedLE_ofFn.pairwise
  refine ⟨Tuple.sort k * (Tuple.sort k')⁻¹, funext fun i => ?_⟩
  have := congrFun hs ((Tuple.sort k')⁻¹ i)
  simpa using this.symm

/-- The product of powers of the classes `ψ_i` after a change of the labels. -/
theorem pullback_relabel_prod_psi (hg : 2 < 2 * g + n) (τ : Equiv.Perm (Fin n)) (k : Fin n → ℕ) :
    ComplexCohomology.pullback (relabel (g := g) τ)
        (List.ofFn fun i => DeligneMumford.psi i ^ k i).prod =
      (List.ofFn fun i => DeligneMumford.psi i ^ k (τ i)).prod := by
  have hψ : ∀ i, ComplexCohomology.pullback (relabel (g := g) τ) (DeligneMumford.psi i) =
      DeligneMumford.psi (τ.symm i) := fun i => by
    rw [← psiClass_data, ← psiClass_data]
    exact (psiGluingFacts_of_isDeligneMumford isDeligneMumford_data).relabel g n hg τ i
  rw [map_list_prod, List.map_ofFn]
  refine Eq.trans (congrArg _ (congrArg _ (funext fun i => ?_))) (List.Perm.prod_eq'
    (Equiv.Perm.ofFn_comp_perm τ.symm fun i => DeligneMumford.psi i ^ k (τ i))
    (List.pairwise_of_forall_mem_list fun x hx y _ => ?_))
  · rw [Function.comp_apply, Function.comp_apply, map_pow, hψ, τ.apply_symm_apply]
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
    exact (commute_psi _ y).pow_left _

/-- The integral of a product of classes `λ_j` and `ψ_i` does not depend on the labels. -/
theorem integral_prod_comp_perm (l : List ℕ) (k : Fin n → ℕ) (τ : Equiv.Perm (Fin n)) :
    integral g n ((l.map fun j => (hodgeClass g n j : ComplexCohomology (Moduli g n))).prod *
        (List.ofFn fun i => DeligneMumford.psi i ^ k (τ i)).prod) =
      integral g n ((l.map fun j => (hodgeClass g n j : ComplexCohomology (Moduli g n))).prod *
        (List.ofFn fun i => DeligneMumford.psi i ^ k i).prod) := by
  by_cases hg : 2 < 2 * g + n
  swap
  · have := isEmpty_moduli_of_le_two (g := g) (n := n) (not_lt.1 hg)
    exact congrArg _ ((subsingleton_cohomology_of_isEmpty (X := Moduli g n)).elim _ _)
  have hR := (relabelFacts_of_isDeligneMumford isDeligneMumford_data).integral_relabel g n hg τ
  refine Eq.trans (congrArg _ ?_) (hR _)
  refine (congrArg₂ _ ?_ (pullback_relabel_prod_psi hg τ k).symm).trans (map_mul _ _ _).symm
  rw [map_list_prod, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun j _ =>
    (congrArg Subtype.val (isHodgeFamily_hodgeClass.relabel g n hg τ j)).symm)

/-- **The Hodge integrals are rational numbers**: for classes `λ_j` with indices `s` and classes
`ψ_i` with exponents `d`, one rational number is the integral of their product over `M̄_{g,n}`,
whatever the order of the factors. -/
theorem existsUnique_rat_eq_integral (g : ℕ) (s d : Multiset ℕ) :
    ∃! q : ℚ, ∀ c : ℕ → ComplexCohomology (Moduli g d.card), IsHodgeClasses c →
      ∀ (l : List ℕ) (k : Fin d.card → ℕ), l = s → Finset.univ.val.map k = d →
        q = integral g d.card
          ((l.map c).prod * (List.ofFn fun i => DeligneMumford.psi i ^ k i).prod) := by
  obtain ⟨s, rfl⟩ := Quot.exists_rep s
  obtain ⟨d, rfl⟩ := Quot.exists_rep d
  have hd : Finset.univ.val.map d.get = (d : Multiset ℕ) := by
    rw [Fin.univ_val_map, List.ofFn_get]
  set z := integral g d.length ((s.map fun j =>
      (hodgeClass g d.length j : ComplexCohomology (Moduli g d.length))).prod *
    (List.ofFn fun i => DeligneMumford.psi i ^ d.get i).prod) with hz
  obtain ⟨q, hq⟩ := Complex.mem_range_algebraMap_rat_of_forall_ringEquiv (z := z) fun σ => by
    rw [hz, ← integral_conjugate, map_mul, map_list_prod, map_list_prod, List.map_map, List.map_ofFn]
    congr 3
    · exact List.map_congr_left fun j _ => conjugate_hodgeClass σ j
    · exact congrArg _ (funext fun i => (map_pow _ _ _).trans (congrArg (· ^ _) (conjugate_psi σ i)))
  refine ⟨q, fun c hc l k hl hk => ?_, fun q' hq' => ?_⟩
  · obtain ⟨τ, rfl⟩ := exists_perm_of_map_univ_eq (hd.trans hk.symm)
    have hl' := (Multiset.coe_eq_coe.1 hl).map (hodgeClass g d.length)
    have hs : ∀ l : List ℕ, (l.map fun j =>
        (hodgeClass g d.length j : ComplexCohomology (Moduli g d.length))).prod =
          (l.map (hodgeClass g d.length)).prod := fun l => by
      rw [← (evenRing _).coe_val, map_list_prod, List.map_map]
      rfl
    refine hq.trans ((Eq.trans ?_ (integral_prod_comp_perm (g := g) l d.get τ).symm).trans ?_)
    · rw [hz, hs, hs, hl'.prod_eq]
    · rw [List.map_congr_left fun j _ => eq_hodgeClass_of_isHodgeClasses hc j]
      rfl
  · exact Rat.cast_injective ((hq' _ (isHodgeClasses_hodgeClass _ _) s d.get rfl hd).trans hq.symm)

end GromovWitten
