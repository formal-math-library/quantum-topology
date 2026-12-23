/-
Positivity for components with exponent vectors when two pieces share one seam component.
-/
import Canon.Lemmas.FieldTheoryResults.UniversalPairing.SumsOfSquares
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# One seam component and unique decomposition

A piece is recorded by the multiset of exponent vectors of its closed components and by the
exponent vector of the component that meets the seam. Two pieces glue to the closed components of
both, the second transported by an involution, together with one component whose vector is the
sum of the two seam vectors. This is the shape of gluing along a sphere, the exponent vectors
counting prime summands, and the sesquilinear square for this gluing is positive.

The components are sent to products of sums over labelled copies of the variables, so that the
square becomes a sum of Hermitian squares, one for the label of the seam.

## Main results

* `FieldTheoryResults.UniversalPairing.seamSum_ne_zero`: positivity.
-/

open scoped ComplexConjugate
open MvPolynomial

noncomputable section

namespace FieldTheoryResults.UniversalPairing

variable {π α : Type*}

/-- The exponents of one seam half with label `l`. -/
def seamExponent (l : ℕ) (c : π →₀ ℕ) : ℕ × Option π →₀ ℕ :=
  c.mapDomain (fun p => (l, some p)) + Finsupp.single (l, none) 1

/-- The exponents of a closed component with label `l`. -/
def componentExponent (l : ℕ) (c : π →₀ ℕ) : ℕ × Option π →₀ ℕ :=
  seamExponent l c + Finsupp.single (l, none) 1

/-- A closed component as the sum over its possible labels below `N`. -/
def componentPolynomial (N : ℕ) (c : π →₀ ℕ) : MvPolynomial (ℕ × Option π) ℂ :=
  ∑ l ∈ Finset.range N, monomial (componentExponent l c) 1

/-- A multiset of components as the product of their polynomials. -/
def componentsPolynomial (N : ℕ) (D : Multiset (π →₀ ℕ)) : MvPolynomial (ℕ × Option π) ℂ :=
  (D.map (componentPolynomial N)).prod

/-- The involution of the labelled variables induced by one of the unlabelled ones. -/
def labelMap (r : π → π) : ℕ × Option π → ℕ × Option π := Prod.map id (Option.map r)

/-- The induced map of the labelled variables is an involution. -/
theorem labelMap_involutive {r : π → π} (hr : Function.Involutive r) :
    Function.Involutive (labelMap r) := by
  rintro ⟨l, _ | p⟩
  · rfl
  · exact congrArg (fun q => (l, some q)) (hr p)

/-- Relabelling the variables carries seam exponents to those of the transported vector. -/
theorem mapDomain_seamExponent (r : π → π) (l : ℕ) (c : π →₀ ℕ) :
    (seamExponent l c).mapDomain (labelMap r) = seamExponent l (c.mapDomain r) := by
  rw [seamExponent, seamExponent, Finsupp.mapDomain_add, Finsupp.mapDomain_single,
    ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
  rfl

/-- Relabelling the variables carries component exponents to those of the transported vector. -/
theorem mapDomain_componentExponent (r : π → π) (l : ℕ) (c : π →₀ ℕ) :
    (componentExponent l c).mapDomain (labelMap r) = componentExponent l (c.mapDomain r) := by
  rw [componentExponent, componentExponent, Finsupp.mapDomain_add, mapDomain_seamExponent,
    Finsupp.mapDomain_single]
  rfl

/-- The component exponent of a sum of two vectors is the sum of two seam exponents. -/
theorem componentExponent_add (l : ℕ) (c e : π →₀ ℕ) :
    componentExponent l (c + e) = seamExponent l c + seamExponent l e := by
  simp only [componentExponent, seamExponent, Finsupp.mapDomain_add]
  abel

/-- The degree in a label of a seam exponent. -/
theorem seamExponent_apply_none (l k : ℕ) (c : π →₀ ℕ) :
    seamExponent l c (k, none) = if l = k then 1 else 0 := by
  classical
  rw [seamExponent, Finsupp.add_apply, Finsupp.mapDomain_of_notMem_range _ _ (by simp)]
  simp [Finsupp.single_apply]

/-- The vector carried by a label in a seam exponent. -/
theorem seamExponent_apply_some (l k : ℕ) (c : π →₀ ℕ) (p : π) :
    seamExponent l c (k, some p) = if l = k then c p else 0 := by
  classical
  rw [seamExponent, Finsupp.add_apply, Finsupp.single_eq_of_ne (by simp), add_zero]
  split_ifs with h
  · subst h
    exact Finsupp.mapDomain_apply (fun a b hab => by simpa using hab) c p
  · exact Finsupp.mapDomain_of_notMem_range _ _ (by simp [h])

/-- The degree in a label of a component exponent. -/
theorem componentExponent_apply_none (l k : ℕ) (c : π →₀ ℕ) :
    componentExponent l c (k, none) = if l = k then 2 else 0 := by
  classical
  rw [componentExponent, Finsupp.add_apply, seamExponent_apply_none, Finsupp.single_apply]
  by_cases h : l = k <;> simp [h]

/-- The vector carried by a label in a component exponent. -/
theorem componentExponent_apply_some (l k : ℕ) (c : π →₀ ℕ) (p : π) :
    componentExponent l c (k, some p) = if l = k then c p else 0 := by
  classical
  simp [componentExponent, seamExponent_apply_some]

/-- A multiset listed by a finite index has as polynomial the sum over all labellings. -/
theorem componentsPolynomial_univ_map {n : ℕ} (N : ℕ) (c : Fin n → π →₀ ℕ) :
    componentsPolynomial N (Finset.univ.val.map c) =
      ∑ f ∈ Fintype.piFinset fun _ : Fin n => Finset.range N,
        monomial (∑ j, componentExponent (f j) (c j)) 1 := by
  rw [componentsPolynomial, Multiset.map_map]
  change ∏ j, componentPolynomial N (c j) = _
  simp only [componentPolynomial, Finset.prod_univ_sum, monomial_sum_one]

/-- The exponent of the seam label zero and of a labelling of the closed components. -/
def markedExponent {n : ℕ} (d : π →₀ ℕ) (f : Fin n → ℕ) (c : Fin n → π →₀ ℕ) :
    ℕ × Option π →₀ ℕ :=
  seamExponent 0 d + ∑ j, componentExponent (f j) (c j)

/-- Equality with a bijectively labelled exponent recovers the seam vector and the multiset. -/
theorem eq_of_markedExponent_eq {n n₀ : ℕ} {d d₀ : π →₀ ℕ} {f : Fin n → ℕ}
    {c : Fin n → π →₀ ℕ} {c₀ : Fin n₀ → π →₀ ℕ}
    (h : markedExponent d f c = markedExponent d₀ (fun j => j + 1) c₀) :
    d = d₀ ∧ Finset.univ.val.map c = Finset.univ.val.map c₀ := by
  classical
  have hdeg : ∀ k, (if 0 = k then 1 else 0) + ∑ j, (if f j = k then 2 else 0) =
      (if 0 = k then 1 else 0) + ∑ j : Fin n₀, (if (j : ℕ) + 1 = k then 2 else 0) := by
    intro k
    simpa [markedExponent, Finsupp.finsetSum_apply, seamExponent_apply_none,
      componentExponent_apply_none] using DFunLike.congr_fun h (k, none)
  have hfib : ∀ k, (Finset.univ.filter fun j => f j = k).card =
      (Finset.univ.filter fun j : Fin n₀ => (j : ℕ) + 1 = k).card := fun k => by
    have := hdeg k
    simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      smul_eq_mul] at this
    omega
  have h0 : ∀ j, f j ≠ 0 := fun j hj => by
    have hz := hfib 0
    rw [Finset.filter_eq_empty_iff.2 fun i _ => Nat.succ_ne_zero _, Finset.card_empty,
      Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hz
    exact hz (Finset.mem_univ j) hj
  have hinj₀ : Function.Injective fun j : Fin n₀ => (j : ℕ) + 1 := fun i j hij =>
    Fin.val_injective (Nat.succ_injective hij)
  have hinj : Function.Injective f := fun i j hij => by
    refine Finset.card_le_one.1 (((hfib (f j)).le).trans ?_) i (by simp [hij]) j (by simp)
    exact Finset.card_le_one.2 fun a ha b hb => hinj₀ <|
      ((Finset.mem_filter.1 ha).2).trans (Finset.mem_filter.1 hb).2.symm
  have himg : Finset.univ.image f = Finset.univ.image fun j : Fin n₀ => (j : ℕ) + 1 := by
    ext k
    have hk : ∀ {m : ℕ} (g : Fin m → ℕ), k ∈ Finset.univ.image g ↔
        0 < (Finset.univ.filter fun j => g j = k).card := fun g => by
      simp [Finset.card_pos, Finset.Nonempty]
    rw [hk, hk, hfib]
  have hval : ∀ (k : ℕ) (p : π), (if 0 = k then d p else 0) +
      ∑ j, (if f j = k then c j p else 0) = (if 0 = k then d₀ p else 0) +
      ∑ j : Fin n₀, (if (j : ℕ) + 1 = k then c₀ j p else 0) := by
    intro k p
    simpa [markedExponent, Finsupp.finsetSum_apply, seamExponent_apply_some,
      componentExponent_apply_some] using DFunLike.congr_fun h (k, some p)
  refine ⟨Finsupp.ext fun p => ?_, ?_⟩
  · simpa [Finset.sum_eq_zero fun j (_ : j ∈ Finset.univ) => if_neg (h0 j),
      Finset.sum_eq_zero fun (j : Fin n₀) (_ : j ∈ Finset.univ) =>
        if_neg (Nat.succ_ne_zero (j : ℕ))] using hval 0 p
  let g : ℕ → π →₀ ℕ := fun k => ∑ j : Fin n₀, if (j : ℕ) + 1 = k then c₀ j else 0
  have hgc : ∀ j, c j = g (f j) := fun j => Finsupp.ext fun p => by
    have h1 := hval (f j) p
    rw [if_neg (Ne.symm (h0 j)), if_neg (Ne.symm (h0 j)), zero_add, zero_add,
      Finset.sum_eq_single j (fun i _ hij => if_neg (hinj.ne hij)) (by simp), if_pos rfl] at h1
    rw [h1, Finsupp.finsetSum_apply]
    exact Finset.sum_congr rfl fun i _ => by split_ifs <;> rfl
  have hgc₀ : ∀ j : Fin n₀, c₀ j = g ((j : ℕ) + 1) := fun j => by
    simp only [g]
    rw [Finset.sum_eq_single j (fun i _ hij => if_neg (hinj₀.ne hij)) (by simp), if_pos rfl]
  rw [show c = g ∘ f from funext hgc,
    show c₀ = g ∘ fun j : Fin n₀ => (j : ℕ) + 1 from funext hgc₀, ← Multiset.map_map,
    ← Finset.image_val_of_injOn hinj.injOn, himg, Finset.image_val_of_injOn hinj₀.injOn,
    Multiset.map_map]

/-- Relabelling the variables carries the polynomial of a multiset of components to that of the
transported multiset. -/
theorem rename_componentsPolynomial (r : π → π) (N : ℕ) (D : Multiset (π →₀ ℕ)) :
    rename (labelMap r) (componentsPolynomial N D) =
      componentsPolynomial N (D.map (Finsupp.mapDomain r)) := by
  simp [componentsPolynomial, componentPolynomial, map_multiset_prod, Multiset.map_map,
    Function.comp_def, map_sum, rename_monomial, mapDomain_componentExponent]

/-- The polynomial of a multiset of components has real coefficients. -/
theorem map_componentsPolynomial (N : ℕ) (D : Multiset (π →₀ ℕ)) :
    MvPolynomial.map (starRingEnd ℂ) (componentsPolynomial N D) = componentsPolynomial N D := by
  rw [componentsPolynomial, map_multiset_prod, Multiset.map_map]
  exact congrArg Multiset.prod (Multiset.map_congr rfl fun c _ => by
    simp [componentPolynomial, map_sum, map_monomial])

/-- **Positivity with one seam component.** Let an involution `r` act on the indices of exponent
vectors and let every `a` carry a multiset `D a` of vectors and a vector `d a`, different ones
carrying different pairs. If `g` has as value on the product of `a` and `b` the multiset made of
`D a`, of `D b` transported by `r`, and of the vector `d a + r (d b)`, then the sesquilinear
square of a non-zero combination is non-zero. -/
theorem seamSum_ne_zero {γ : Type*} {r : π → π} (hr : Function.Involutive r)
    {D : α → Multiset (π →₀ ℕ)} {d : α → π →₀ ℕ}
    (hinj : Function.Injective fun a => (D a, d a)) (u : α → α → γ)
    (g : γ → Multiset (π →₀ ℕ))
    (hg : ∀ a b, g (u a b) =
      (d a + (d b).mapDomain r) ::ₘ (D a + (D b).map (Finsupp.mapDomain r)))
    {x : α →₀ ℂ} (hx : x ≠ 0) :
    (x.sum fun a p => x.sum fun b q => Finsupp.single (u a b) (p * conj q)) ≠ 0 := by
  classical
  intro h0
  obtain ⟨a₀, ha₀⟩ := Finsupp.ne_iff.1 hx
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (D a₀).card < N := ⟨_, Nat.lt_succ_self _⟩
  let Q : ℕ → MvPolynomial (ℕ × Option π) ℂ := fun l =>
    ∑ a ∈ x.support, monomial (seamExponent l (d a)) (x a) * componentsPolynomial N (D a)
  have hQ : ∀ l ∈ Finset.range N, Q l = 0 := by
    refine eq_zero_of_sum_mul_conjRename_eq_zero (labelMap_involutive hr) Q ?_
    have hL := congrArg
      (Finsupp.linearCombination ℂ fun z : γ => componentsPolynomial N (g z)) h0
    simp only [Finsupp.sum, map_sum, Finsupp.linearCombination_single, map_zero, hg] at hL
    refine Eq.trans ?_ hL
    simp only [Q, map_sum, map_mul, map_monomial, rename_monomial, map_componentsPolynomial,
      rename_componentsPolynomial, mapDomain_seamExponent, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [componentsPolynomial, Multiset.map_cons, Multiset.prod_cons, Multiset.map_add,
      Multiset.prod_add, componentPolynomial, Finset.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hm : ∀ (e : ℕ × Option π →₀ ℕ) (z : ℂ), monomial e z = C z * monomial e 1 :=
      fun e z => by rw [C_mul_monomial, mul_one]
    rw [componentExponent_add, smul_eq_C_mul, hm _ (x a), hm _ (conj (x b)),
      ← one_mul (1 : ℂ), ← monomial_mul, one_mul, C_mul]
    ring
  -- list the components of `a₀` and read off one coefficient of `Q 0`
  have hlist : ∀ a, ∃ (n : ℕ) (c : Fin n → π →₀ ℕ), D a = Finset.univ.val.map c := fun a =>
    ⟨(D a).toList.length, (D a).toList.get, by
      rw [Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList]⟩
  choose n c hc using hlist
  let m₀ := markedExponent (d a₀) (fun j : Fin (n a₀) => j + 1) (c a₀)
  have hcoef : ∀ a, coeff m₀
      (monomial (seamExponent 0 (d a)) (x a) * componentsPolynomial N (D a)) =
      x a * ((Fintype.piFinset fun _ : Fin (n a) => Finset.range N).filter
        fun f => markedExponent (d a) f (c a) = m₀).card := fun a => by
    rw [hc a, componentsPolynomial_univ_map, Finset.mul_sum, coeff_sum]
    simp only [monomial_mul, mul_one, coeff_monomial]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      mul_comm]
    rfl
  have h1 := congrArg (coeff m₀) (hQ 0 (Finset.mem_range.2 (Nat.zero_lt_of_lt hN)))
  simp only [Q, coeff_sum, coeff_zero, hcoef] at h1
  rw [Finset.sum_eq_single_of_mem a₀ (Finsupp.mem_support_iff.2 ha₀) fun a _ ha => ?_] at h1
  · rcases mul_eq_zero.1 h1 with h2 | h2
    · exact ha₀ h2
    rw [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h2
    refine h2 (x := fun j : Fin (n a₀) => (j : ℕ) + 1) ?_ rfl
    rw [hc a₀, Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin] at hN
    exact Fintype.mem_piFinset.2 fun j => Finset.mem_range.2 (lt_of_le_of_lt j.isLt hN)
  · rw [Finset.filter_false_of_mem fun f _ hf => ha (hinj ?_), Finset.card_empty, Nat.cast_zero,
      mul_zero]
    obtain ⟨hd, hD⟩ := eq_of_markedExponent_eq hf
    exact Prod.ext ((hc a).trans (hD.trans (hc a₀).symm)) hd

end FieldTheoryResults.UniversalPairing
