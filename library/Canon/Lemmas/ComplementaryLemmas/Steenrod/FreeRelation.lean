/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.RingQuot
import Mathlib.LinearAlgebra.FreeAlgebra

/-!
# Functionals on an algebra with homogeneous relations

A functional on a free algebra that respects the relations of a quotient vanishes on the kernel.
For homogeneous relations this is a statement in each degree.

## Main results

* `ComplementaryLemmas.FreeRelation.apply_eq_of_mkAlgHom_eq`: functionals that respect the relations.
* `ComplementaryLemmas.FreeRelation.apply_eq_zero`: crossed homomorphisms and homogeneous relations.
-/

open FreeAlgebra

namespace ComplementaryLemmas.FreeRelation

variable {k X : Type*} [CommRing k]

/-- A functional that respects the relations descends to the quotient. -/
theorem apply_eq_of_mkAlgHom_eq {F N : Type*} [Ring F] [Algebra k F] [AddCommGroup N] [Module k N]
    {r : F → F → Prop} {Φ : F →ₗ[k] N} (h : ∀ x y a b, r a b → Φ (x * a * y) = Φ (x * b * y))
    {f g : F} (hfg : RingQuot.mkAlgHom k r f = RingQuot.mkAlgHom k r g) : Φ f = Φ g := by
  have h₁ (a b : F) (hab : RingQuot.Rel r a b) : ∀ x y, Φ (x * a * y) = Φ (x * b * y) := by
    induction hab with
    | of hab => exact fun x y => h x y _ _ hab
    | add_left _ ih => intro x y; simp only [mul_add, add_mul, map_add, ih]
    | mul_left _ ih => intro x y; simpa only [mul_assoc] using ih x _
    | mul_right _ ih => intro x y; simpa only [mul_assoc] using ih (x * _) y
  let Ψ (q : RingQuot r) : N := Quot.lift Φ (fun a b hab => by simpa using h₁ a b hab 1 1) q.toQuot
  have h₂ (f : F) : Ψ (RingQuot.mkAlgHom k r f) = Φ f := by
    have e : RingQuot.mkAlgHom k r f = RingQuot.mkRingHom r f := by
      rw [← RingQuot.mkAlgHom_coe k r]
      rfl
    rw [e, RingQuot.mkRingHom_def]
    rfl
  rw [← h₂, hfg, h₂]

/-- The product of the letters of a word. -/
def word (k : Type*) [CommRing k] (l : List X) : FreeAlgebra k X := (l.map (ι k)).prod

theorem word_append (l l' : List X) : word k (l ++ l') = word k l * word k l' := by
  rw [word, List.map_append, List.prod_append]
  rfl

theorem word_eq (l : List X) : word k l = basisFreeMonoid k X (FreeMonoid.ofList l) := by
  simp [basisFreeMonoid, equivMonoidAlgebraFreeMonoid, word, FreeMonoid.lift_ofList]

/-- A functional can be prescribed on the words. -/
theorem exists_apply_word {N : Type*} [AddCommGroup N] [Module k N] (φ : List X → N) :
    ∃ Φ : FreeAlgebra k X →ₗ[k] N, ∀ l, Φ (word k l) = φ l := by
  refine ⟨(basisFreeMonoid k X).constr k fun l => φ (FreeMonoid.toList l), fun l => ?_⟩
  rw [word_eq, Module.Basis.constr_basis, FreeMonoid.toList_ofList]

theorem mem_span_word (f : FreeAlgebra k X) : f ∈ Submodule.span k (Set.range (word k)) := by
  have h : Set.range (word k) = Set.range (basisFreeMonoid k X) := by
    ext f
    exact ⟨fun ⟨l, hl⟩ => ⟨FreeMonoid.ofList l, (word_eq l).symm.trans hl⟩,
      fun ⟨l, hl⟩ => ⟨FreeMonoid.toList l, (word_eq _).trans hl⟩⟩
  rw [h, Module.Basis.span_eq]
  trivial

/-- The elements of the free algebra of degree `n`. -/
def homogeneousPart (k : Type*) [CommRing k] (deg : X → ℕ) (n : ℕ) :
    Submodule k (FreeAlgebra k X) :=
  Submodule.span k {f | ∃ l : List X, (l.map deg).sum = n ∧ word k l = f}

theorem mul_mem_homogeneousPart {deg : X → ℕ} {m n : ℕ} {f g : FreeAlgebra k X}
    (hf : f ∈ homogeneousPart k deg m) (hg : g ∈ homogeneousPart k deg n) :
    f * g ∈ homogeneousPart k deg (m + n) := by
  refine Submodule.span_induction (fun f hf => ?_) (by simp) (fun f f' _ _ hf hf' => ?_)
    (fun s f _ hf => ?_) hf
  · obtain ⟨l, rfl, rfl⟩ := hf
    refine Submodule.span_induction (fun g hg => ?_) (by simp) (fun g g' _ _ hg hg' => ?_)
      (fun s g _ hg => ?_) hg
    · obtain ⟨l', rfl, rfl⟩ := hg
      exact Submodule.subset_span ⟨l ++ l', by simp, word_append l l'⟩
    · rw [mul_add]
      exact add_mem hg hg'
    · rw [mul_smul_comm]
      exact Submodule.smul_mem _ s hg
  · rw [add_mul]
    exact add_mem hf hf'
  · rw [smul_mul_assoc]
    exact Submodule.smul_mem _ s hf

theorem ι_mem_homogeneousPart (deg : X → ℕ) (x : X) : ι k x ∈ homogeneousPart k deg (deg x) :=
  Submodule.subset_span ⟨[x], by simp, by simp [word]⟩

theorem one_mem_homogeneousPart (deg : X → ℕ) :
    (1 : FreeAlgebra k X) ∈ homogeneousPart k deg 0 :=
  Submodule.subset_span ⟨[], by simp, by simp [word]⟩

section Crossed

variable {R M : Type*} [Ring R] [Algebra k R] [AddCommGroup M] [Module R M] [Module k M]
  [IsScalarTower k R M] (π : FreeAlgebra k X →ₐ[k] R) (ε : R →ₐ[k] k)

/-- A crossed homomorphism can be prescribed on the letters. -/
theorem exists_crossed (U : X → M) : ∃ u : FreeAlgebra k X →ₗ[k] M, (∀ x, u (ι k x) = U x) ∧
    ∀ f g, u (f * g) = π f • u g + ε (π g) • u f := by
  let L : FreeAlgebra k X →ₐ[k] Module.End k (M × k) := FreeAlgebra.lift k fun x =>
    { toFun := fun c => (π (ι k x) • c.1 + c.2 • U x, ε (π (ι k x)) * c.2)
      map_add' := fun c c' => by
        ext
        · simp only [Prod.fst_add, Prod.snd_add, smul_add, add_smul]
          abel
        · simp [mul_add]
      map_smul' := fun r c => by
        ext
        · simp [smul_comm _ r, mul_smul]
        · simp [mul_left_comm] }
  have hL (f : FreeAlgebra k X) : ∀ c : M × k,
      L f c = (π f • c.1 + c.2 • (L f (0, 1)).1, ε (π f) * c.2) := by
    induction f using FreeAlgebra.induction with
    | grade0 r =>
      intro c
      ext <;> simp [Algebra.algebraMap_eq_smul_one]
    | grade1 x => intro c; simp [L]
    | mul a b ha hb =>
      intro c
      rw [map_mul, Module.End.mul_apply, Module.End.mul_apply, ha (L b c), ha (L b (0, 1)), hb c,
        hb (0, 1)]
      ext
      · simp [mul_smul, smul_add, smul_comm _ c.2, add_assoc]
      · simp [mul_assoc]
    | add a b ha hb =>
      intro c
      rw [map_add, LinearMap.add_apply, LinearMap.add_apply, ha c, hb c]
      ext
      · simp [add_smul, smul_add]
        abel
      · simp [add_mul]
  refine ⟨LinearMap.fst k M k ∘ₗ LinearMap.applyₗ (0, 1) ∘ₗ L.toLinearMap, fun x => ?_,
    fun f g => ?_⟩
  · simp [L]
  · simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul,
      LinearMap.applyₗ_apply_apply, Module.End.mul_apply, LinearMap.fst_apply]
    have h : (L g (0, 1)).2 = ε (π g) := by
      rw [hL]
      exact mul_one _
    rw [hL f, h]

variable {π ε}

omit [IsScalarTower k R M] in
/-- **Crossed homomorphisms and homogeneous relations.** A functional on the values of a crossed
homomorphism vanishes on the relations of degree `t` once it does so on the defining relations. -/
theorem apply_eq_zero {deg : X → ℕ} {r : FreeAlgebra k X → FreeAlgebra k X → Prop} {t : ℕ}
    {ω : M →ₗ[k] k} {u : FreeAlgebra k X →ₗ[k] M}
    (hker : ∀ f, π f = 0 → ∀ Φ : FreeAlgebra k X →ₗ[k] k,
      (∀ x y a b, r a b → Φ (x * a * y) = Φ (x * b * y)) → Φ f = 0)
    (hu : ∀ f g, u (f * g) = π f • u g + ε (π g) • u f)
    (hdeg : ∀ x, deg x ≠ 0 → ε (π (ι k x)) = 0)
    (hr : ∀ a b, r a b → π a = π b ∧ (∀ s, ω (s • (u a - u b)) = ε s * ω (u a - u b)) ∧
      ∃ n, a ∈ homogeneousPart k deg n ∧ b ∈ homogeneousPart k deg n ∧
        (n = t → ω (u a - u b) = 0))
    {f : FreeAlgebra k X} (hf : f ∈ homogeneousPart k deg t) (hf' : π f = 0) : ω (u f) = 0 := by
  obtain ⟨pr, hpr⟩ := exists_apply_word (k := k)
    fun l : List X => if (l.map deg).sum = t then word k l else 0
  have h₁ : pr f = f := by
    refine Submodule.span_induction (fun x hx => ?_) (map_zero _)
      (fun x y _ _ hx hy => by rw [map_add, hx, hy]) (fun c x _ hx => by rw [map_smul, hx]) hf
    obtain ⟨l, hl, rfl⟩ := hx
    rw [hpr, if_pos hl]
  rw [← h₁]
  refine hker f hf' (ω ∘ₗ u ∘ₗ pr) fun x y a b hab => ?_
  obtain ⟨h₂, h₃, n, ha, hb, h₄⟩ := hr a b hab
  have h₅ (l : List X) (hl : (l.map deg).sum ≠ 0) : ε (π (word k l)) = 0 := by
    induction l with
    | nil => exact absurd rfl hl
    | cons x l ih =>
      rw [List.map_cons, List.sum_cons] at hl
      rw [word, List.map_cons, List.prod_cons, map_mul, map_mul]
      by_cases hx : deg x = 0
      · exact mul_eq_zero_of_right _ (ih (by omega))
      · rw [hdeg x hx, zero_mul]
  have h₆ (l l' : List X) {c : FreeAlgebra k X} (hc : c ∈ homogeneousPart k deg n) :
      pr (word k l * c * word k l') =
        if (l.map deg).sum + n + (l'.map deg).sum = t then word k l * c * word k l' else 0 := by
    refine Submodule.span_induction (fun c hc => ?_) (by simp) (fun c d _ _ hc hd => ?_)
      (fun s c _ hc => ?_) hc
    · obtain ⟨m, rfl, rfl⟩ := hc
      rw [← word_append, ← word_append, hpr]
      simp [add_assoc]
    · rw [mul_add, add_mul, map_add, hc, hd]
      split_ifs
      · rfl
      · exact add_zero 0
    · rw [mul_smul_comm, smul_mul_assoc, map_smul, hc, smul_ite, smul_zero]
  have h₇ (l l' : List X) : (ω ∘ₗ u ∘ₗ pr) (word k l * a * word k l') =
      (ω ∘ₗ u ∘ₗ pr) (word k l * b * word k l') := by
    simp only [LinearMap.comp_apply]
    rw [h₆ l l' ha, h₆ l l' hb]
    split_ifs with h
    · rw [← sub_eq_zero, ← map_sub, hu, hu, hu, hu (word k l), map_mul, map_mul, h₂,
        add_sub_add_left_eq_sub, ← smul_sub, add_sub_add_right_eq_sub, ← smul_sub, map_smul, h₃,
        smul_eq_mul]
      by_cases hl : (l.map deg).sum = 0
      · by_cases hl' : (l'.map deg).sum = 0
        · rw [h₄ (by omega), mul_zero, mul_zero]
        · rw [h₅ l' hl', zero_mul]
      · rw [h₅ l hl, zero_mul, mul_zero]
    · rfl
  refine Submodule.span_induction (fun x hx => ?_) (by simp) (fun x x' _ _ hx hx' => ?_)
    (fun s x _ hx => ?_) (mem_span_word x)
  · obtain ⟨l, rfl⟩ := hx
    refine Submodule.span_induction (fun y hy => ?_) (by simp) (fun y y' _ _ hy hy' => ?_)
      (fun s y _ hy => ?_) (mem_span_word y)
    · obtain ⟨l', rfl⟩ := hy
      exact h₇ l l'
    · rw [mul_add, mul_add, map_add, map_add, hy, hy']
    · rw [mul_smul_comm, mul_smul_comm, map_smul, map_smul, hy]
  · rw [add_mul, add_mul, add_mul, add_mul, map_add, map_add, hx, hx']
  · rw [smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, map_smul, map_smul, hx]

end Crossed

end ComplementaryLemmas.FreeRelation
