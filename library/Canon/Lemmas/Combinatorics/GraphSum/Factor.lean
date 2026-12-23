/-
Factorisation of sums over gatherings, and their dependence on multiplicities.
-/
import Canon.Lemmas.Combinatorics.GraphSum.Exponential
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Factorisation of sums over gatherings

A sum over gatherings depends only on the multiset of the values of the flags.  When the weight of
a vertex vanishes unless its flags have the same colour, it is the product over the colours; for
the localisation at fixed points the colour is the fixed point.  Sequences of edge data count by
their multiplicities.

## Main results

* `GraphSum.setPartitionSum_eq_of_map_eq`: dependence on the multiset of values only.
* `GraphSum.setPartitionSum_eq_prod`: the factorisation over the colours.
* `GraphSum.invFactorial_mul_sum_eq_sum_piAntidiag`: sequences as multiplicities.
* `GraphSum.allEdges_eq_sum`: all graphs with given edges as a product over the colours.
-/

noncomputable section

open Finset

namespace GraphSum

variable {R : Type*} [CommRing R] [Algebra ℚ R] {A : Type*} {φ : Multiset A → R}

/-- Families with the same multiset of values have the same sums over gatherings. -/
theorem setPartitionSum_eq_of_map_eq {H H' : Type*} [Fintype H] [Fintype H']
    (w : H → A) (w' : H' → A) (h : univ.val.map w = univ.val.map w') :
    setPartitionSum φ w = setPartitionSum φ w' := by
  classical
  have hcard : ∀ a, Fintype.card {x // w x = a} = Fintype.card {x // w' x = a} := fun a => by
    have h' := congrArg (Multiset.count a) h
    simp only [Multiset.count_map] at h'
    rw [Fintype.card_subtype, Fintype.card_subtype]
    simp only [eq_comm (a := a)] at h'
    exact h'
  let x : H ≃ H' := Equiv.ofFiberEquiv fun a => Fintype.equivOfCardEq (hcard a)
  rw [setPartitionSum_congr φ x w']
  exact congrArg (setPartitionSum φ) (funext fun a => (Equiv.ofFiberEquiv_map _ a).symm)

/-- Restrictions of a family to the same set of flags have the same sums. -/
theorem setPartitionSum_comp_eq {H K K' : Type*} [Fintype H] [Fintype K] [Fintype K']
    (w : H → A) (f : K ↪ H) (g : K' ↪ H) (h : ∀ x, x ∈ Set.range f ↔ x ∈ Set.range g) :
    setPartitionSum φ (fun k => w (f k)) = setPartitionSum φ fun k => w (g k) := by
  refine setPartitionSum_eq_of_map_eq _ _ ?_
  rw [show (fun k => w (f k)) = w ∘ f from rfl, show (fun k => w (g k)) = w ∘ g from rfl,
    ← Multiset.map_map, ← Multiset.map_map, ← map_val, ← map_val]
  exact congrArg _ (congrArg _ (Finset.ext fun x => by simpa using h x))

/-- A weight that vanishes on flags of mixed kinds splits the gatherings in two. -/
theorem setPartitionSum_eq_mul (hφ : φ 0 = 0) (p : A → Prop) [DecidablePred p]
    (hmix : ∀ M : Multiset A, (∃ a ∈ M, p a) → (∃ a ∈ M, ¬p a) → φ M = 0)
    {H : Type*} [Fintype H] (w : H → A) :
    setPartitionSum φ w =
      setPartitionSum φ (fun h : {h // p (w h)} => w h) *
        setPartitionSum φ (fun h : {h // ¬p (w h)} => w h) := by
  classical
  induction hn : Fintype.card H using Nat.strong_induction_on generalizing H with
  | _ n ih =>
    by_cases hi : ∃ i, p (w i)
    swap
    · simp only [not_exists] at hi
      have : IsEmpty {h // p (w h)} := ⟨fun h => hi h.1 h.2⟩
      rw [setPartitionSum_empty φ fun h : {h // p (w h)} => w h, one_mul]
      exact setPartitionSum_comp_eq w (.refl H) (Function.Embedding.subtype _) fun x =>
        ⟨fun _ => ⟨⟨x, hi x⟩, rfl⟩, fun _ => ⟨x, rfl⟩⟩
    obtain ⟨i, hi⟩ := hi
    rw [setPartitionSum_eq_sum hφ i w,
      setPartitionSum_eq_sum hφ (⟨i, hi⟩ : {h // p (w h)}) (fun h => w h.1), sum_mul]
    refine (sum_subset (subset_univ (univ.filter fun U : Finset H => ∀ x ∈ U, p (w x)))
      fun U _ hU => ?_).symm.trans ?_
    · simp only [mem_filter, mem_univ, true_and, not_forall] at hU
      obtain ⟨x, hx, hpx⟩ := hU
      split_ifs with hiU
      · rw [hmix (U.val.map w) ⟨w i, Multiset.mem_map_of_mem w hiU, hi⟩
          ⟨w x, Multiset.mem_map_of_mem w hx, hpx⟩, zero_mul]
      · rfl
    refine sum_bij' (fun U _ => U.subtype fun h => p (w h))
      (fun U _ => U.map (Function.Embedding.subtype _)) (fun U _ => mem_univ _)
      (fun U _ => mem_filter.2 ⟨mem_univ _, fun x hx => ?_⟩)
      (fun U hU => Finset.subtype_map_of_mem fun x hx => (mem_filter.1 hU).2 x hx)
      (fun U _ => Finset.ext fun x => by simp [x.2]) fun U hU => ?_
    · obtain ⟨y, -, rfl⟩ := Finset.mem_map.1 hx
      exact y.2
    simp only [mem_subtype, ite_mul, zero_mul]
    split_ifs with hiU
    swap
    · rfl
    have hU' : ∀ x ∈ U, p (w x) := (mem_filter.1 hU).2
    have hlt : Fintype.card ↥Uᶜ < n := by
      rw [← hn, Fintype.card_coe, card_compl]
      have : 0 < U.card := card_pos.2 ⟨i, hiU⟩
      have := U.card_le_univ
      omega
    rw [ih _ hlt (fun h : ↥Uᶜ => w h) rfl, mul_assoc]
    refine congrArg₂ (· * ·) (congrArg φ ?_) (congrArg₂ (· * ·) ?_ ?_)
    · conv_lhs => rw [← Finset.subtype_map_of_mem hU', Finset.map_val, Multiset.map_map]
      rfl
    · refine setPartitionSum_comp_eq w
        ((Function.Embedding.subtype _).trans (Function.Embedding.subtype _))
        ((Function.Embedding.subtype _).trans (Function.Embedding.subtype _)) fun x => ⟨?_, ?_⟩
      · rintro ⟨⟨⟨y, hy⟩, hp⟩, rfl⟩
        exact ⟨⟨⟨y, hp⟩, by simpa using hy⟩, rfl⟩
      · rintro ⟨⟨⟨y, hp⟩, hy⟩, rfl⟩
        exact ⟨⟨⟨y, by simpa using hy⟩, hp⟩, rfl⟩
    · refine setPartitionSum_comp_eq w
        ((Function.Embedding.subtype _).trans (Function.Embedding.subtype _))
        (Function.Embedding.subtype _) fun x => ⟨?_, ?_⟩
      · rintro ⟨⟨⟨y, hy⟩, hp⟩, rfl⟩
        exact ⟨⟨y, hp⟩, rfl⟩
      · rintro ⟨⟨y, hp⟩, rfl⟩
        exact ⟨⟨⟨y, mem_compl.2 fun h => hp (hU' y h)⟩, hp⟩, rfl⟩

/-- **Factorisation over the colours**: a weight that vanishes on mixed colours makes the sum
over gatherings the product of those of the flags of each colour. -/
theorem setPartitionSum_eq_prod {S : Type*} [Fintype S] [DecidableEq S] (hφ : φ 0 = 0)
    (τ : A → S) (hmix : ∀ M : Multiset A, ∀ a ∈ M, ∀ b ∈ M, τ a ≠ τ b → φ M = 0)
    {H : Type*} [Fintype H] (w : H → A) :
    setPartitionSum φ w = ∏ s, setPartitionSum φ fun h : {h // τ (w h) = s} => w h := by
  classical
  suffices key : ∀ T : Finset S,
      setPartitionSum φ (fun h : {h // τ (w h) ∈ T} => w h) =
        ∏ s ∈ T, setPartitionSum φ fun h : {h // τ (w h) = s} => w h by
    rw [← key univ]
    exact setPartitionSum_comp_eq w (.refl H) (Function.Embedding.subtype _) fun x =>
      ⟨fun _ => ⟨⟨x, mem_univ _⟩, rfl⟩, fun _ => ⟨x, rfl⟩⟩
  intro T
  induction T using Finset.induction_on with
  | empty =>
    have : IsEmpty {h : H // τ (w h) ∈ (∅ : Finset S)} :=
      ⟨fun h => Finset.notMem_empty _ h.2⟩
    simp [setPartitionSum_empty]
  | insert s T hs ih =>
    rw [prod_insert hs, ← ih, setPartitionSum_eq_mul hφ (fun a => τ a = s)
      (fun M ⟨a, ha, h1⟩ ⟨b, hb, h2⟩ => hmix M a ha b hb fun e => h2 (e.symm.trans h1))]
    refine congrArg₂ (· * ·)
      (setPartitionSum_comp_eq w
        ((Function.Embedding.subtype _).trans (Function.Embedding.subtype _))
        (Function.Embedding.subtype _) fun x => ⟨?_, ?_⟩)
      (setPartitionSum_comp_eq w
        ((Function.Embedding.subtype _).trans (Function.Embedding.subtype _))
        (Function.Embedding.subtype _) fun x => ⟨?_, ?_⟩)
    · rintro ⟨⟨⟨y, hy⟩, hp⟩, rfl⟩
      exact ⟨⟨y, hp⟩, rfl⟩
    · rintro ⟨⟨y, hp⟩, rfl⟩
      exact ⟨⟨⟨y, hp ▸ mem_insert_self _ _⟩, hp⟩, rfl⟩
    · rintro ⟨⟨⟨y, hy⟩, hp⟩, rfl⟩
      exact ⟨⟨y, (mem_insert.1 hy).resolve_left hp⟩, rfl⟩
    · rintro ⟨⟨y, hp⟩, rfl⟩
      exact ⟨⟨⟨y, mem_insert_of_mem hp⟩, fun e => hs (e ▸ hp)⟩, rfl⟩

section Multiplicities

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- The multiplicities of a sequence. -/
def multiplicity {E : Type*} [Fintype E] (d : E → D) (x : D) : ℕ :=
  (univ.filter fun i => d i = x).card

omit [Algebra ℚ R] in
/-- The generating polynomial of the sequences by their multiplicities. -/
theorem sum_monomial_multiplicity (e : ℕ) :
    ∑ d : Fin e → D, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (multiplicity d))
        (1 : R) =
      ∑ m ∈ piAntidiag (univ : Finset D) e, MvPolynomial.monomial
        (Finsupp.equivFunOnFinite.symm m) (Nat.multinomial univ m : R) := by
  have hmon : ∀ m : D → ℕ, (∏ x, (MvPolynomial.X x : MvPolynomial D R) ^ m x) =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm m) 1 := fun m => by
    rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ fun _ => pow_zero _]
    simp
  have h := Finset.sum_pow_eq_sum_piAntidiag (univ : Finset D)
    (MvPolynomial.X (R := R)) e
  rw [Fintype.sum_pow] at h
  refine Eq.trans ?_ (h.trans (sum_congr rfl fun m _ => ?_))
  · refine Fintype.sum_congr _ _ fun d => ?_
    rw [← hmon, ← prod_fiberwise univ d fun i => (MvPolynomial.X (d i) : MvPolynomial D R)]
    refine prod_congr rfl fun x _ => (prod_eq_pow_card fun i hi => ?_).symm
    rw [(mem_filter.1 hi).2]
  · rw [hmon, ← map_natCast (MvPolynomial.C : R →+* MvPolynomial D R),
      MvPolynomial.C_mul_monomial, mul_one]

/-- **Sequences as multiplicities**: a function of the multiplicities summed over the sequences of
length `e` and divided by `e!` is its sum over the multiplicities divided by their factorials. -/
theorem invFactorial_mul_sum_eq_sum_piAntidiag (e : ℕ) (G : (D → ℕ) → R) :
    invFactorial e * ∑ d : Fin e → D, G (multiplicity d) =
      ∑ m ∈ piAntidiag (univ : Finset D) e, (∏ x, invFactorial (m x)) * G m := by
  let L : MvPolynomial D R →ₗ[R] R :=
    (MvPolynomial.basisMonomials D R).constr R fun μ => G ⇑μ
  have hL : ∀ (μ : D → ℕ) (r : R),
      L (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm μ) r) = r * G μ := fun μ r => by
    have h1 : MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm μ) r =
        r • MvPolynomial.basisMonomials D R (Finsupp.equivFunOnFinite.symm μ) := by
      simp [MvPolynomial.smul_monomial]
    rw [h1, map_smul, Module.Basis.constr_basis, smul_eq_mul, Finsupp.coe_equivFunOnFinite_symm]
  have h := congrArg L (sum_monomial_multiplicity (R := R) (D := D) e)
  simp only [map_sum, hL, one_mul] at h
  rw [h, mul_sum]
  refine sum_congr rfl fun m hm => ?_
  rw [← mul_assoc]
  refine congrArg (· * _) ?_
  simp only [invFactorial, ← map_prod, ← map_natCast (algebraMap ℚ R), ← map_mul]
  refine congrArg _ ?_
  have hspec : (∏ x, ((m x).factorial : ℚ)) * (Nat.multinomial univ m : ℚ) = (e.factorial : ℚ) := by
    exact_mod_cast (mem_piAntidiag.1 hm).1 ▸ Nat.multinomial_spec univ m
  have he : (e.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hp : (∏ x, ((m x).factorial : ℚ)) ≠ 0 := fun h0 => he (by rw [← hspec, h0, zero_mul])
  rw [prod_inv_distrib]
  field_simp
  linear_combination hspec

variable {B S : Type*} [Fintype B] [Fintype S] [DecidableEq S]

open Classical in
/-- **All graphs with given edges**: a sum over the multiplicities of the edge data of the products
over the colours. -/
theorem allEdges_eq_sum (hφ : φ 0 = 0) (τ : A → S)
    (hmix : ∀ M : Multiset A, ∀ a ∈ M, ∀ b ∈ M, τ a ≠ τ b → φ M = 0) (val : D → B → A)
    (ε : D → R) (e : ℕ) :
    allEdges φ val ε e = ∑ m ∈ piAntidiag (univ : Finset D) e,
      (∏ x, invFactorial (m x) * ε x ^ m x) * ∏ s, setPartitionSum φ
        fun h : {h : (Σ x : D, Fin (m x)) × B // τ (val h.1.1 h.2) = s} => val h.1.1.1 h.1.2 := by
  let Φ : (D → ℕ) → R := fun m => (∏ x, ε x ^ m x) *
    setPartitionSum φ fun h : (Σ x : D, Fin (m x)) × B => val h.1.1 h.2
  have hd : ∀ d : Fin e → D,
      (∏ i, ε (d i)) * setPartitionSum φ (fun h : Fin e × B => val (d h.1) h.2) =
        Φ (multiplicity d) := fun d => by
    let x : Fin e ≃ Σ x : D, Fin (multiplicity d x) :=
      (Equiv.sigmaFiberEquiv d).symm.trans <| Equiv.sigmaCongrRight fun a =>
        Fintype.equivFinOfCardEq (Fintype.card_subtype _)
    refine congrArg₂ (· * ·) ?_ ?_
    · rw [← prod_fiberwise univ d fun i => ε (d i)]
      refine prod_congr rfl fun a _ => prod_eq_pow_card fun i hi => ?_
      rw [(mem_filter.1 hi).2]
    · rw [setPartitionSum_congr φ (x.prodCongr (Equiv.refl B))
        fun h : (Σ a : D, Fin (multiplicity d a)) × B => val h.1.1 h.2]
      rfl
  rw [allEdges, dataSum, sum_congr rfl fun d _ => hd d, invFactorial_mul_sum_eq_sum_piAntidiag]
  refine sum_congr rfl fun m _ => ?_
  simp only [Φ]
  rw [← mul_assoc, ← prod_mul_distrib, setPartitionSum_eq_prod hφ τ hmix]

end Multiplicities

end GraphSum
