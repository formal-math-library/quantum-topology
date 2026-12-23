import Mathlib.Data.Multiset.Sort
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Ordered products of primitive elements

Let `A` be an algebra over a field of characteristic zero with a comultiplication and a counit that
are maps of algebras.  For linearly independent primitive elements `x_i`, with `i` in an ordered
set, the products of the `x_i` in increasing order are linearly independent.

* `Checks.OrderedProducts.linearIndependent_orderedProd`
-/

namespace Checks.OrderedProducts

open scoped TensorProduct

variable {k A I : Type*} [Field k] [Ring A] [Algebra k A] [LinearOrder I]

/-- The product of the members of a family over a multiset of indices, in increasing order. -/
def orderedProd (x : I → A) (s : Multiset I) : A := (s.sort.map x).prod

/-- The empty product. -/
theorem orderedProd_zero (x : I → A) : orderedProd x 0 = 1 := by
  simp [orderedProd]

/-- The product over one index. -/
theorem orderedProd_singleton (x : I → A) (i : I) : orderedProd x {i} = x i := by
  simp [orderedProd]

/-- A smallest index comes first. -/
theorem orderedProd_cons (x : I → A) {i : I} {s : Multiset I} (h : ∀ j ∈ s, i ≤ j) :
    orderedProd x (i ::ₘ s) = x i * orderedProd x s := by
  rw [orderedProd, Multiset.sort_cons _ _ _ h, List.map_cons, List.prod_cons, orderedProd]

/-- The comultiplication of an ordered product of primitive elements. -/
theorem map_orderedProd {x : I → A} {Δ : A →ₐ[k] A ⊗[k] A}
    (hΔ : ∀ i, Δ (x i) = x i ⊗ₜ 1 + 1 ⊗ₜ x i) (s : Multiset I) :
    Δ (orderedProd x s) =
      (s.antidiagonal.map fun p => orderedProd x p.1 ⊗ₜ orderedProd x p.2).sum := by
  suffices h : ∀ l : List I, l.Pairwise (· ≤ ·) → Δ (orderedProd x l) =
      ((l : Multiset I).antidiagonal.map fun p => orderedProd x p.1 ⊗ₜ orderedProd x p.2).sum by
    have := h s.sort (s.pairwise_sort _)
    rwa [Multiset.sort_eq] at this
  intro l hl
  induction l with
  | nil => simp [orderedProd_zero, Algebra.TensorProduct.one_def]
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.pairwise_cons.mp hl
    have hi' : ∀ j ∈ (l : Multiset I), i ≤ j := hi
    rw [← Multiset.cons_coe, orderedProd_cons x hi', map_mul, hΔ, ih hl,
      Multiset.antidiagonal_cons, Multiset.map_add, Multiset.sum_add, Multiset.map_map,
      Multiset.map_map, add_mul, add_comm, ← Multiset.sum_map_mul_left, ← Multiset.sum_map_mul_left]
    congr 2 <;> refine Multiset.map_congr rfl fun p hp => ?_
    · have hp' : ∀ j ∈ p.2, i ≤ j := fun j hj => hi' j
        (Multiset.mem_antidiagonal.mp hp ▸ Multiset.mem_add.mpr (.inr hj))
      simp [orderedProd_cons x hp']
    · have hp' : ∀ j ∈ p.1, i ≤ j := fun j hj => hi' j
        (Multiset.mem_antidiagonal.mp hp ▸ Multiset.mem_add.mpr (.inl hj))
      simp [orderedProd_cons x hp']

/-- A linear form with given values on linearly independent vectors. -/
theorem exists_linearForm {V ι : Type*} [AddCommGroup V] [Module k V] {v : ι → V}
    (hv : LinearIndependent k v) (f : ι → k) : ∃ g : V →ₗ[k] k, ∀ i, g (v i) = f i := by
  obtain ⟨g, hg⟩ := (Finsupp.linearCombination k f ∘ₗ hv.repr).exists_extend
  refine ⟨g, fun i => ?_⟩
  have h := LinearMap.congr_fun hg ⟨v i, Submodule.subset_span (Set.mem_range_self i)⟩
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hv.repr_eq_single i _ rfl] at h
  simpa using h

/-- A multiset contains an element as often as a sum of values says. -/
theorem sum_map_ite_eq {β : Type*} [DecidableEq β] (m : Multiset β) (a : β) :
    (m.map fun b => if b = a then (1 : k) else 0).sum = m.count a := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons b m ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.count_cons, add_comm, Nat.cast_add,
      Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    simp only [eq_comm]

variable [CharZero k]

/-- **The ordered products of linearly independent primitive elements are linearly independent.** -/
theorem linearIndependent_orderedProd {x : I → A} (hx : LinearIndependent k x)
    {Δ : A →ₐ[k] A ⊗[k] A} (hΔ : ∀ i, Δ (x i) = x i ⊗ₜ 1 + 1 ⊗ₜ x i) {ε : A →ₐ[k] k}
    (hε : ∀ i, ε (x i) = 0) : LinearIndependent k (orderedProd x) := by
  have key : ∀ n : ℕ, LinearIndepOn k (orderedProd x) {s | s.card ≤ n} := by
    intro n
    induction n with
    | zero =>
      rw [linearIndepOn_iff]
      intro c hc h
      have hc' : c = Finsupp.single 0 (c 0) := by
        refine Finsupp.eq_single_iff.mpr ⟨fun s hs => ?_, rfl⟩
        have := hc hs
        simpa using this
      rw [hc'] at h ⊢
      have := congrArg ε h
      simpa [orderedProd_zero] using this
    | succ n ih =>
      rw [linearIndepOn_iff]
      intro c hc h
      have htop : ∀ s, s.card = n + 1 → c s = 0 := by
        intro s₀ hs₀
        obtain ⟨i, q, rfl, hq⟩ := Multiset.card_eq_succ_iff.mp hs₀
        obtain ⟨φ, hφ⟩ := exists_linearForm hx fun j => if j = i then 1 else 0
        obtain ⟨ψ, hψ⟩ := exists_linearForm ih.linearIndependent fun s => if s.1 = q then 1 else 0
        let φ' : A →ₗ[k] k := φ - φ 1 • ε.toLinearMap
        have hφ1 : φ' 1 = 0 := by simp [φ']
        have hφ' : ∀ j, φ' (x j) = if j = i then 1 else 0 := fun j => by simp [φ', hφ, hε]
        let L : A →ₗ[k] k := LinearMap.mul' k k ∘ₗ TensorProduct.map φ' ψ ∘ₗ Δ.toLinearMap
        have hL : ∀ s : Multiset I, s.card ≤ n + 1 →
            L (orderedProd x s) = s.antidiagonal.count ({i}, q) := by
          intro s hs
          rw [← sum_map_ite_eq]
          change LinearMap.mul' k k (TensorProduct.map φ' ψ (Δ (orderedProd x s))) = _
          rw [map_orderedProd hΔ, map_multiset_sum, map_multiset_sum, Multiset.map_map,
            Multiset.map_map]
          refine congrArg _ (Multiset.map_congr rfl fun p hp => ?_)
          have hp' := congrArg Multiset.card (Multiset.mem_antidiagonal.mp hp)
          rw [Multiset.card_add] at hp'
          simp only [Function.comp_apply, TensorProduct.map_tmul, LinearMap.mul'_apply]
          rcases eq_or_ne p.1 0 with h0 | h0
          · rw [h0, orderedProd_zero, hφ1, zero_mul, if_neg fun h => ?_]
            simpa [h0] using congrArg Prod.fst h
          · have h1 := Multiset.card_pos.mpr h0
            have h2 := hψ ⟨p.2, by rw [Set.mem_ofPred_eq]; omega⟩
            simp only at h2
            rw [h2]
            by_cases h3 : p.2 = q
            · obtain ⟨j, hj⟩ : ∃ j, p.1 = {j} := Multiset.card_eq_one.mp (by
                rw [h3, hq] at hp'; omega)
              simp [h3, hj, orderedProd_singleton, hφ', Prod.ext_iff]
            · rw [if_neg h3, mul_zero, if_neg fun h => h3 (congrArg Prod.snd h)]
        have h1 := congrArg L h
        rw [Finsupp.linearCombination_apply, map_finsuppSum, map_zero, Finsupp.sum,
          Finset.sum_eq_single (i ::ₘ q), map_smul, hL _ hs₀.le, smul_eq_mul, mul_eq_zero,
          Nat.cast_eq_zero, Multiset.count_eq_zero] at h1
        · exact h1.resolve_right fun h2 => h2 (Multiset.mem_antidiagonal.mpr rfl)
        · intro s hs hne
          rw [map_smul, hL s (hc hs), Multiset.count_eq_zero_of_notMem, Nat.cast_zero, smul_zero]
          exact fun h2 => hne (Multiset.mem_antidiagonal.mp h2).symm
        · intro h2
          rw [Finsupp.notMem_support_iff.mp h2, zero_smul, map_zero]
      refine linearIndepOn_iff.mp ih c (fun s hs => ?_) h
      exact Nat.le_of_lt_succ (lt_of_le_of_ne (hc hs) fun h2 => Finsupp.mem_support_iff.mp hs
        (htop s h2))
  rw [linearIndependent_iff]
  exact fun c h => linearIndepOn_iff.mp (key (c.support.sup Multiset.card)) c
    (fun s hs => Finset.le_sup (f := Multiset.card) hs) h

section Span

variable {k A I : Type*} [CommRing k] [Ring A] [Algebra k A] {x : I → A} {deg : I → ℕ}

/-- The combinations of products of fewer than `m` factors whose degrees add up to `d`. -/
def shorterProducts (k : Type*) [CommRing k] [Algebra k A] (x : I → A) (deg : I → ℕ) (m d : ℕ) :
    Submodule k A :=
  Submodule.span k {a | ∃ l : List I, l.length < m ∧ (l.map deg).sum = d ∧ (l.map x).prod = a}

/-- A further factor in front. -/
theorem mul_mem_shorterProducts (i : I) {m d : ℕ} {a : A} (ha : a ∈ shorterProducts k x deg m d) :
    x i * a ∈ shorterProducts k x deg (m + 1) (deg i + d) := by
  refine Submodule.span_induction (p := fun a _ => x i * a ∈ shorterProducts k x deg _ _)
    ?_ ?_ ?_ ?_ ha
  · rintro _ ⟨l, hl, hd, rfl⟩
    exact Submodule.subset_span ⟨i :: l, Nat.succ_lt_succ hl, by simp [hd], by simp⟩
  · simp
  · intro a b _ _ ha hb
    rw [mul_add]
    exact add_mem ha hb
  · intro c a _ ha
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ c ha

/-- When commutators are combinations of members of the right degree, the order of the factors of a
product matters only up to products of fewer factors. -/
theorem prod_sub_prod_mem (h : ∀ i j, x i * x j - x j * x i ∈
    Submodule.span k (x '' {l | deg l = deg i + deg j})) {l l' : List I} (hl : l.Perm l') :
    (l.map x).prod - (l'.map x).prod ∈ shorterProducts k x deg l.length (l.map deg).sum := by
  induction hl with
  | nil => simp
  | cons i hl ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, ← mul_sub]
    exact mul_mem_shorterProducts i ih
  | swap i j l =>
    have h1 : ((j :: i :: l).map x).prod - ((i :: j :: l).map x).prod =
        (x j * x i - x i * x j) * (l.map x).prod := by
      simp only [List.map_cons, List.prod_cons, sub_mul, mul_assoc]
    rw [h1]
    refine Submodule.span_induction
      (p := fun a _ => a * (l.map x).prod ∈ shorterProducts k x deg _ _) ?_ ?_ ?_ ?_ (h j i)
    · rintro _ ⟨r, hr, rfl⟩
      refine Submodule.subset_span ⟨r :: l, by simp, ?_, by simp⟩
      simp [show deg r = deg j + deg i from hr, add_assoc]
    · simp
    · intro a b _ _ ha hb
      rw [add_mul]
      exact add_mem ha hb
    · intro c a _ ha
      rw [smul_mul_assoc]
      exact Submodule.smul_mem _ c ha
  | trans hl hl' ih ih' =>
    rw [← hl.length_eq, ← (hl.map deg).sum_eq] at ih'
    simpa using add_mem ih ih'

/-- **The ordered products of a given degree span all products of this degree.** -/
theorem prod_mem_span_orderedProd [LinearOrder I] (h : ∀ i j, x i * x j - x j * x i ∈
    Submodule.span k (x '' {l | deg l = deg i + deg j})) (l : List I) :
    (l.map x).prod ∈
      Submodule.span k (orderedProd x '' {s | (s.map deg).sum = (l.map deg).sum}) := by
  obtain ⟨m, hm⟩ : ∃ m, l.length < m := ⟨_, Nat.lt_succ_self _⟩
  induction m generalizing l with
  | zero => exact absurd hm (Nat.not_lt_zero _)
  | succ m ih =>
    have h1 := prod_sub_prod_mem h (l := l) (l' := (l : Multiset I).sort)
      (Multiset.coe_eq_coe.mp (Multiset.sort_eq _ _).symm)
    have h2 : shorterProducts k x deg l.length (l.map deg).sum ≤
        Submodule.span k (orderedProd x '' {s | (s.map deg).sum = (l.map deg).sum}) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨l', hl', hd, rfl⟩
      rw [← hd]
      exact ih l' (by omega)
    have h3 := add_mem (h2 h1) (Submodule.subset_span ⟨(l : Multiset I), by simp, rfl⟩)
    rwa [orderedProd, sub_add_cancel] at h3

end Span

end Checks.OrderedProducts
