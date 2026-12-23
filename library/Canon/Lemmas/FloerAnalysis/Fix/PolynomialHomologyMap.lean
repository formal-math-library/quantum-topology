/-
Isomorphic complexes with an endomorphism have isomorphic homology over the polynomials.
-/
import Canon.HeegaardFloer.Holomorphic.Flavour

/-!
# Isomorphisms of polynomial homology

An isomorphism of two modules that carries the pair `(U, δ)` to the pair `(U', δ')` gives an
isomorphism of their homologies over the polynomials.  A rescaling of the generators by units is
the main example.

## Main results

* `FloerAnalysis.nonempty_polynomialHomology_equiv`: the isomorphism of homologies.
* `FloerAnalysis.levelDifferential_single_of_forall`: a differential with a single term.
* `FloerAnalysis.levelDifferential_single_apply_eq_zero`: a coefficient that vanishes.
-/

open scoped Polynomial
open Polynomial HeegaardFloer

namespace FloerAnalysis

variable {R : Type*} [CommRing R]

/-- A linear isomorphism carrying `U` to `U'` and `δ` to `δ'` induces an isomorphism over `R[X]`
of the homologies. -/
theorem nonempty_polynomialHomology_equiv {M M' : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup M'] [Module R M'] {U δ : Module.End R M} {U' δ' : Module.End R M'}
    (e : M ≃ₗ[R] M') (hU : ∀ v, e (U v) = U' (e v)) (hδ : ∀ v, e (δ v) = δ' (e v)) :
    Nonempty (polynomialHomology U δ ≃ₗ[R[X]] polynomialHomology U' δ') := by
  let F : Module.AEval' U →ₗ[R[X]] Module.AEval' U' :=
    LinearMap.ofAEval U ((Module.AEval'.of U').toLinearMap ∘ₗ e.toLinearMap) fun m => by
      simp [hU, Module.AEval'.X_smul_of]
  have hF : ∀ m, F (Module.AEval'.of U m) = Module.AEval'.of U' (e m) := fun m => rfl
  have hb : Function.Bijective F := by
    constructor
    · intro a b h
      obtain ⟨a, rfl⟩ := (Module.AEval'.of U).surjective a
      obtain ⟨b, rfl⟩ := (Module.AEval'.of U).surjective b
      rw [hF, hF] at h
      rw [e.injective ((Module.AEval'.of U').injective h)]
    · intro a
      obtain ⟨a, rfl⟩ := (Module.AEval'.of U').surjective a
      exact ⟨Module.AEval'.of U (e.symm a), by rw [hF, e.apply_symm_apply]⟩
  let E : Module.AEval' U ≃ₗ[R[X]] Module.AEval' U' := LinearEquiv.ofBijective F hb
  have hE : ∀ m, E (Module.AEval'.of U m) = Module.AEval'.of U' (e m) := fun m => hF m
  have hcyc : Submodule.map E.toLinearMap (stableCycles U δ) = stableCycles U' δ' := by
    ext a
    obtain ⟨a, rfl⟩ := E.surjective a
    rw [Submodule.mem_map_equiv, E.symm_apply_apply]
    have key : ∀ P : R[X], δ' ((Module.AEval'.of U').symm (P • E a)) =
        e (δ ((Module.AEval'.of U).symm (P • a))) := by
      intro P
      obtain ⟨m, hm⟩ := (Module.AEval'.of U).surjective (P • a)
      rw [← map_smul, ← hm, hE, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, hδ]
    refine ⟨fun h P => ?_, fun h P => e.injective ?_⟩
    · rw [key, h P, map_zero]
    · rw [← key, map_zero]
      exact h P
  have hbd : Submodule.map E.toLinearMap
      (Submodule.span R[X] (Module.AEval'.of U '' (LinearMap.range δ : Set M))) =
        Submodule.span R[X] (Module.AEval'.of U' '' (LinearMap.range δ' : Set M')) := by
    rw [Submodule.map_span]
    congr 1
    ext a
    constructor
    · rintro ⟨_, ⟨_, ⟨u, rfl⟩, rfl⟩, rfl⟩
      exact ⟨δ' (e u), ⟨e u, rfl⟩, by rw [← hδ]; exact (hE _).symm⟩
    · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
      refine ⟨Module.AEval'.of U (δ (e.symm u)), ⟨_, ⟨e.symm u, rfl⟩, rfl⟩, ?_⟩
      change E (Module.AEval'.of U _) = _
      rw [hE, hδ, e.apply_symm_apply]
  let T : ↥(stableCycles U δ) ≃ₗ[R[X]] ↥(stableCycles U' δ') :=
    (E.submoduleMap (stableCycles U δ)).trans (LinearEquiv.ofEq _ _ hcyc)
  refine ⟨Submodule.Quotient.equiv _ _ T ?_⟩
  ext ⟨a, ha⟩
  rw [Submodule.mem_map_equiv, Submodule.submoduleOf, Submodule.submoduleOf, Submodule.mem_comap,
    Submodule.mem_comap, ← hbd, Submodule.mem_map_equiv]
  rfl

variable {G : Type*} {L : Set ℤ}

/-- If at most the term at `[y, j]` of the differential of `[x, i]` is not zero, it is the whole
differential. -/
theorem levelDifferential_single_of_forall (c : G → G → ℤ → R) (x y : G) (i j : L) (r : R)
    (h : ∀ p : G × L, p ≠ (y, j) → c x p.1 ((i : ℤ) - p.2) = 0) :
    levelDifferential c L (Finsupp.single (x, i) r) =
      Finsupp.single (y, j) (r * c x y ((i : ℤ) - j)) := by
  simp only [levelDifferential, Finsupp.linearCombination_single]
  rw [finsum_eq_single _ (y, j) fun p hp => by rw [h p hp, Finsupp.single_zero],
    Finsupp.smul_single, smul_eq_mul]

/-- If no term of the differential of `[x, i]` is left, it vanishes. -/
theorem levelDifferential_single_of_forall_eq_zero (c : G → G → ℤ → R) (x : G) (i : L) (r : R)
    (h : ∀ p : G × L, c x p.1 ((i : ℤ) - p.2) = 0) :
    levelDifferential c L (Finsupp.single (x, i) r) = 0 := by
  simp only [levelDifferential, Finsupp.linearCombination_single]
  rw [finsum_eq_zero_of_forall_eq_zero fun p => by rw [h p, Finsupp.single_zero], smul_zero]

/-- The coefficient at `[y, k]` of the differential of `[x, i]` vanishes with the count there. -/
theorem levelDifferential_single_apply_eq_zero (c : G → G → ℤ → R) (x y : G) (i k : L) (r : R)
    (h : c x y ((i : ℤ) - k) = 0) :
    levelDifferential c L (Finsupp.single (x, i) r) (y, k) = 0 := by
  classical
  simp only [levelDifferential, Finsupp.linearCombination_single, Finsupp.smul_apply]
  refine smul_eq_zero_of_right _ ?_
  refine finsum_induction (fun v : G × L →₀ R => v (y, k) = 0) rfl
    (fun a b ha hb => by rw [Finsupp.add_apply, ha, hb, add_zero]) fun p => ?_
  rw [Finsupp.single_apply]
  split_ifs with e
  · rw [e]
    exact h
  · rfl

end FloerAnalysis
