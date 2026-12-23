/-
Simplicity of base changes of central simple algebras, and modules over them.
-/
import Canon.Lemmas.Unicity.PrimeSimple
import Mathlib.RingTheory.SimpleModule.WedderburnArtin
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.RingTheory.TensorProduct.Free

/-!
# Central simple algebras and commuting endomorphisms

Let `B` be a finite-dimensional central simple algebra over a field `L`.

* `ComplementaryLemmas.CentralSimple.isSimpleRing_tensorProduct`: its base change to a field over `L` is a
  simple ring.
* `ComplementaryLemmas.CentralSimple.nonempty_linearEquiv_of_isSimpleRing`: simple modules over a simple
  Artinian ring are isomorphic.
* `ComplementaryLemmas.CentralSimple.exists_linearEquiv`: spaces with an action of `B` and a commuting
  endomorphism that have no proper nonzero stable subspace are isomorphic once one irreducible
  polynomial kills both endomorphisms.
-/

open TensorProduct Polynomial

namespace ComplementaryLemmas.CentralSimple

/-- **The base change of a central simple algebra is simple.** For a finite-dimensional central
simple algebra `B` over a field `L` and a field `F` over `L`, the ring `F ⊗[L] B` is simple. -/
theorem isSimpleRing_tensorProduct (L F B : Type*) [Field L] [Field F] [Algebra L F] [Ring B]
    [Algebra L B] [IsSimpleRing B] [Algebra.IsCentral L B] [FiniteDimensional L B] :
    IsSimpleRing (F ⊗[L] B) := by
  have : Nontrivial (F ⊗[L] B) :=
    (Algebra.TensorProduct.includeRight_injective (A := F) (B := B) (R := L)
      (algebraMap L F).injective).nontrivial
  refine IsSimpleRing.of_eq_bot_or_eq_top fun I => ?_
  by_cases hI : I = ⊥
  · exact Or.inl hI
  right
  obtain ⟨x, hxI, hx0⟩ : ∃ x ∈ I, x ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hI (eq_bot_iff.2 fun x hx => by simpa using hcon x hx)
  -- a linear form on `B` whose value at `x` is not zero
  let b := Module.finBasis L B
  let bF := b.baseChange F
  obtain ⟨i, hi⟩ : ∃ i, bF.repr x i ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hx0 (bF.repr.map_eq_zero_iff.1 (Finsupp.ext hcon))
  obtain ⟨S, hS⟩ := Unicity.exists_finset_sum_mul_mul_eq L B
    ((LinearMap.toSpanSingleton L B 1).comp (b.coord i))
  have key : ∀ x, ∑ p ∈ S, (1 ⊗ₜ[L] p.1) * x * (1 ⊗ₜ[L] p.2) = (bF.repr x i) ⊗ₜ[L] (1 : B) := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul f y =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, ← tmul_sum, ← hS,
        LinearMap.comp_apply, Module.Basis.coord_apply, LinearMap.toSpanSingleton_apply, bF,
        Module.Basis.baseChange_repr_tmul]
      rw [tmul_smul, smul_tmul']
    | add x y hx hy => simp only [mul_add, add_mul, Finset.sum_add_distrib, hx, hy, map_add,
        Finsupp.add_apply, add_tmul]
  have hmem : (bF.repr x i) ⊗ₜ[L] (1 : B) ∈ I := by
    rw [← key]
    exact sum_mem fun p _ => I.mul_mem_right _ _ (I.mul_mem_left _ _ hxI)
  have h1 : (1 : F ⊗[L] B) ∈ I := by
    have := I.mul_mem_left ((bF.repr x i)⁻¹ ⊗ₜ[L] (1 : B)) _ hmem
    rwa [Algebra.TensorProduct.tmul_mul_tmul, inv_mul_cancel₀ hi, one_mul,
      ← Algebra.TensorProduct.one_def] at this
  exact (TwoSidedIdeal.one_mem_iff I).1 h1

/-- **Simple modules over a simple Artinian ring are isomorphic.** -/
theorem nonempty_linearEquiv_of_isSimpleRing (R M N : Type*) [Ring R] [IsSimpleRing R]
    [IsArtinianRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [IsSimpleModule R M] [IsSimpleModule R N] : Nonempty (M ≃ₗ[R] N) := by
  obtain ⟨_, h, _⟩ := isSimpleRing_isArtinianRing_iff.1 ⟨‹IsSimpleRing R›, ‹IsArtinianRing R›⟩
  have h' : IsIsotypic R (M × N) := .of_self (M × N) h
  let eM := LinearEquiv.ofInjective (LinearMap.inl R M N) LinearMap.inl_injective
  let eN := LinearEquiv.ofInjective (LinearMap.inr R M N) LinearMap.inr_injective
  have : IsSimpleModule R (LinearMap.range (LinearMap.inl R M N)) := .congr eM.symm
  have : IsSimpleModule R (LinearMap.range (LinearMap.inr R M N)) := .congr eN.symm
  obtain ⟨e⟩ := h' (LinearMap.range (LinearMap.inr R M N)) (LinearMap.range (LinearMap.inl R M N))
  exact ⟨eM.trans (e.trans eN.symm)⟩

section Pair

variable {L B : Type*} [Field L] [Ring B] [Algebra L B]

/-- A polynomial in an element commutes with what the element commutes with. -/
theorem commute_aeval {E : Type*} [Ring E] [Algebra L E] {γ c : E} (h : Commute γ c) (g : L[X]) :
    Commute (aeval γ g) c := by
  rw [aeval_eq_sum_range]
  exact .sum_left _ _ _ fun i _ => (h.pow_left i).smul_left _

/-- An action of `B` and an element that commutes with it and is killed by `f` make up an action
of `L[T]/(f) ⊗ B`. -/
theorem exists_algHom_tensorProduct {E : Type*} [Ring E] [Algebra L E] {f : L[X]} (β : B →ₐ[L] E)
    {γ : E} (hγ : aeval γ f = 0) (hc : ∀ b, Commute γ (β b)) :
    ∃ φ : AdjoinRoot f ⊗[L] B →ₐ[L] E, φ (AdjoinRoot.root f ⊗ₜ 1) = γ ∧ ∀ b, φ (1 ⊗ₜ b) = β b := by
  let ψ : AdjoinRoot f →ₐ[L] E := Ideal.Quotient.liftₐ (Ideal.span {f}) (aeval γ) fun g hg => by
    obtain ⟨h, rfl⟩ := Ideal.mem_span_singleton'.1 hg
    rw [map_mul, hγ, mul_zero]
  have hψ (g : L[X]) : ψ (AdjoinRoot.mk f g) = aeval γ g := rfl
  refine ⟨Algebra.TensorProduct.lift ψ β fun x b => ?_, ?_, fun b => ?_⟩
  · obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective x
    exact commute_aeval (hc b) g
  · rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one, ← AdjoinRoot.mk_X, hψ, aeval_X]
  · rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]

omit [Ring B] [Algebra L B] in
/-- A nonzero space on which an algebra acts without proper nonzero stable subspaces is a simple
module. -/
theorem isSimpleModule_of_algHom {A V : Type*} [Ring A] [Algebra L A] [AddCommGroup V] [Module L V]
    [Nontrivial V] [Module A V] (φ : A →ₐ[L] Module.End L V) (hs : ∀ (a : A) (x : V), a • x = φ a x)
    (h : ∀ N : Submodule L V, (∀ a, ∀ x ∈ N, φ a x ∈ N) → N = ⊥ ∨ N = ⊤) : IsSimpleModule A V where
  eq_bot_or_eq_top N := by
    let N' : Submodule L V :=
      { N.toAddSubmonoid with
        smul_mem' := fun l x hx => by
          have := N.smul_mem (algebraMap L A l) hx
          rwa [hs, AlgHom.commutes] at this }
    refine (h N' fun a x hx => hs a x ▸ N.smul_mem a hx).imp (fun h => ?_) fun h => ?_
    · exact SetLike.ext fun x => SetLike.ext_iff.1 h x
    · exact SetLike.ext fun x => SetLike.ext_iff.1 h x

variable [IsSimpleRing B] [Algebra.IsCentral L B] [FiniteDimensional L B] {f : L[X]}

/-- **An irreducible pair over a central simple algebra is determined by its minimal polynomial.**
Let `B` be a central simple algebra over `L` and `f` an irreducible polynomial. Two nonzero spaces
with an action of `B` and a commuting endomorphism killed by `f`, neither of which has a proper
nonzero subspace stable under both, are isomorphic. -/
theorem exists_linearEquiv (hf : Irreducible f) {V V' : Type*} [AddCommGroup V] [Module L V]
    [AddCommGroup V'] [Module L V'] [Nontrivial V] [Nontrivial V'] (β : B →ₐ[L] Module.End L V)
    (β' : B →ₐ[L] Module.End L V') {γ : Module.End L V} {γ' : Module.End L V'}
    (hγ : aeval γ f = 0) (hγ' : aeval γ' f = 0) (hc : ∀ b, Commute γ (β b))
    (hc' : ∀ b, Commute γ' (β' b))
    (hV : ∀ N : Submodule L V, (∀ x ∈ N, γ x ∈ N) → (∀ b, ∀ x ∈ N, β b x ∈ N) → N = ⊥ ∨ N = ⊤)
    (hV' : ∀ N : Submodule L V', (∀ x ∈ N, γ' x ∈ N) → (∀ b, ∀ x ∈ N, β' b x ∈ N) →
      N = ⊥ ∨ N = ⊤) :
    ∃ e : V ≃ₗ[L] V', (∀ x, e (γ x) = γ' (e x)) ∧ ∀ b x, e (β b x) = β' b (e x) := by
  have : Fact (Irreducible f) := ⟨hf⟩
  obtain ⟨φ, hφγ, hφβ⟩ := exists_algHom_tensorProduct β hγ hc
  obtain ⟨φ', hφγ', hφβ'⟩ := exists_algHom_tensorProduct β' hγ' hc'
  have := isSimpleRing_tensorProduct L (AdjoinRoot f) B
  have : FiniteDimensional L (AdjoinRoot f) := (AdjoinRoot.powerBasis hf.ne_zero).finite
  have : IsArtinianRing (AdjoinRoot f ⊗[L] B) := .of_finite L _
  let _ : Module (AdjoinRoot f ⊗[L] B) V := Module.compHom V φ.toRingHom
  let _ : Module (AdjoinRoot f ⊗[L] B) V' := Module.compHom V' φ'.toRingHom
  have hs : ∀ (a : AdjoinRoot f ⊗[L] B) (x : V), a • x = φ a x := fun _ _ => rfl
  have hs' : ∀ (a : AdjoinRoot f ⊗[L] B) (x : V'), a • x = φ' a x := fun _ _ => rfl
  have : IsSimpleModule (AdjoinRoot f ⊗[L] B) V := isSimpleModule_of_algHom φ hs fun N h =>
    hV N (fun x hx => hφγ ▸ h _ x hx) fun b x hx => hφβ b ▸ h _ x hx
  have : IsSimpleModule (AdjoinRoot f ⊗[L] B) V' := isSimpleModule_of_algHom φ' hs' fun N h =>
    hV' N (fun x hx => hφγ' ▸ h _ x hx) fun b x hx => hφβ' b ▸ h _ x hx
  obtain ⟨e⟩ := nonempty_linearEquiv_of_isSimpleRing (AdjoinRoot f ⊗[L] B) V V'
  refine ⟨{ e with map_smul' := fun l x => ?_ }, fun x => ?_, fun b x => ?_⟩
  · have := e.map_smul (algebraMap L _ l) x
    rwa [hs, hs', AlgHom.commutes, AlgHom.commutes] at this
  · have := e.map_smul (AdjoinRoot.root f ⊗ₜ 1) x
    rwa [hs, hs', hφγ, hφγ'] at this
  · have := e.map_smul (1 ⊗ₜ b) x
    rwa [hs, hs', hφβ, hφβ'] at this

end Pair

end ComplementaryLemmas.CentralSimple
