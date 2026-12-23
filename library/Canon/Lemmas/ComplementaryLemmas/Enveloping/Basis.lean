/-
The ordered products of the members of a basis are a basis of the enveloping algebra.
-/
import Canon.Lemmas.FurtherTheorems.Enveloping.PBW
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis

/-!
# The basis of Poincaré, Birkhoff and Witt

Let `L` be a Lie algebra with a basis over a commutative ring that contains the rational numbers.
Choose for every monomial in the members of the basis an order of its factors.  Then the products in
these orders are a basis of the enveloping algebra: they differ from the symmetrised products, which
are a basis, by products with fewer factors.

## Main results

* `ComplementaryLemmas.bijective_of_sub_mem_span`: a linear map that differs from the identity by terms of
  smaller degree is bijective.
* `ComplementaryLemmas.exists_basis_prod`: the products in the chosen orders are a basis.
-/

namespace ComplementaryLemmas

open Module Submodule UniversalEnvelopingAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Let the members of a basis have degrees.  A linear map that changes every member of the basis by
a combination of members of smaller degree is bijective. -/
theorem bijective_of_sub_mem_span {R M σ : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (b : Basis σ R M) (d : σ → ℕ) (A : M →ₗ[R] M)
    (hA : ∀ s, A (b s) - b s ∈ span R (b '' {t | d t < d s})) : Function.Bijective A := by
  have h (n : ℕ) : span R (b '' {t | d t < n + 1}) ≤ (span R (b '' {t | d t < n})).comap (A - 1) :=
    span_le.mpr <| Set.image_subset_iff.mpr fun s hs =>
      span_mono (Set.image_mono fun t ht => ht.trans_le (Nat.lt_succ_iff.mp hs)) (hA s)
  have hex (x : M) : ∃ n, x ∈ span R (b '' {t | d t < n}) :=
    ⟨(b.repr x).support.sup d + 1, span_mono (Set.image_mono fun t ht =>
      Nat.lt_succ_of_le (Finset.le_sup ht)) (b.mem_span_repr_support x)⟩
  refine ⟨(injective_iff_map_eq_zero A).mpr fun x hx => ?_, fun x => ?_⟩
  · obtain ⟨n, hn⟩ := hex x
    induction n with
    | zero => simpa using hn
    | succ n ih =>
      have := h n hn
      simp only [mem_comap, LinearMap.sub_apply, hx, Module.End.one_apply, zero_sub,
        neg_mem_iff] at this
      exact ih this
  · obtain ⟨n, hn⟩ := hex x
    change x ∈ LinearMap.range A
    induction n generalizing x with
    | zero => simp_all
    | succ n ih =>
      have := sub_mem (LinearMap.mem_range_self A x) (ih _ (h n hn))
      simpa using this

variable {R L κ : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

variable (R L) in
/-- The span of the products of fewer than `n` elements of the Lie algebra. -/
def shortProducts (n : ℕ) : Submodule R (UniversalEnvelopingAlgebra R L) :=
  span R {u | ∃ l : List L, l.length < n ∧ (l.map (ι R)).prod = u}

/-- A product of fewer than `n` elements. -/
theorem prod_mem_shortProducts {l : List L} {n : ℕ} (h : l.length < n) :
    (l.map (ι R)).prod ∈ shortProducts R L n :=
  subset_span ⟨l, h, rfl⟩

/-- A further factor on the left. -/
theorem ι_mul_mem_shortProducts (x : L) {n : ℕ} {u : UniversalEnvelopingAlgebra R L}
    (hu : u ∈ shortProducts R L n) : ι R x * u ∈ shortProducts R L (n + 1) := by
  have h : shortProducts R L n ≤
      (shortProducts R L (n + 1)).comap (LinearMap.mulLeft R (ι R x)) := span_le.mpr <| by
    rintro _ ⟨l, hl, rfl⟩
    simpa using prod_mem_shortProducts (R := R) (l := x :: l) (by simpa using hl)
  exact h hu

/-- Another order of the factors changes a product by products with fewer factors. -/
theorem prod_sub_prod_mem {l l' : List L} (h : l.Perm l') :
    (l.map (ι R)).prod - (l'.map (ι R)).prod ∈ shortProducts R L l.length := by
  induction h with
  | nil => simp
  | cons x _ ih => simpa [mul_sub] using ι_mul_mem_shortProducts x ih
  | swap x y l =>
    have h : (((y :: x :: l).map (ι R)).prod - ((x :: y :: l).map (ι R)).prod :
        UniversalEnvelopingAlgebra R L) = ((⁅y, x⁆ :: l).map (ι R)).prod := by
      simp [LieRing.of_associative_ring_bracket, sub_mul, mul_assoc]
    rw [h]
    exact prod_mem_shortProducts (by simp)
  | trans h _ ih ih' =>
    rw [← sub_add_sub_cancel]
    exact add_mem ih (h.length_eq ▸ ih')

/-- A further factor in a member of the basis of the symmetric algebra. -/
theorem symmetricAlgebra_single_add (b : Basis κ R L) (i : κ) (s : κ →₀ ℕ) :
    b.symmetricAlgebra (Finsupp.single i 1 + s) =
      SymmetricAlgebra.ι R L (b i) * b.symmetricAlgebra s := by
  simp [Basis.symmetricAlgebra, MvPolynomial.monomial_single_add]

/-- The members of the basis of the symmetric algebra are the products of members of the basis of
the Lie algebra. -/
theorem symmetricAlgebra_apply (b : Basis κ R L) {l : List κ} {s : κ →₀ ℕ}
    (h : (l : Multiset κ) = Finsupp.toMultiset s) :
    b.symmetricAlgebra s = ((l.map b).map (SymmetricAlgebra.ι R L)).prod := by
  classical
  obtain rfl : s = Multiset.toFinsupp (l : Multiset κ) := by rw [h, Finsupp.toMultiset_toFinsupp]
  clear h
  induction l with
  | nil => simp [Basis.symmetricAlgebra]
  | cons i l ih =>
    rw [← Multiset.cons_coe, ← Multiset.singleton_add, map_add, Multiset.toFinsupp_singleton,
      symmetricAlgebra_single_add, ih]
    simp

/-- The products of few factors in the symmetric algebra are combinations of members of small degree
of its basis. -/
theorem prod_mem_span_symmetricAlgebra (b : Basis κ R L) (l : List L) :
    (l.map (SymmetricAlgebra.ι R L)).prod ∈
      span R (b.symmetricAlgebra '' {s | (Finsupp.toMultiset s).card < l.length + 1}) := by
  induction l with
  | nil => exact subset_span ⟨0, by simp, by simp [Basis.symmetricAlgebra]⟩
  | cons x l ih =>
    let N := span R (b.symmetricAlgebra '' {s | (Finsupp.toMultiset s).card < (x :: l).length + 1})
    have h (s : κ →₀ ℕ) (hs : (Finsupp.toMultiset s).card < l.length + 1) :
        span R (Set.range b) ≤ N.comap
          (LinearMap.mulRight R (b.symmetricAlgebra s) ∘ₗ SymmetricAlgebra.ι R L) :=
      span_le.mpr <| Set.range_subset_iff.mpr fun i => subset_span
        ⟨Finsupp.single i 1 + s, by
          rw [Set.mem_ofPred_eq, map_add, Multiset.card_add, Finsupp.toMultiset_single, one_smul,
            Multiset.card_singleton, List.length_cons]
          lia, symmetricAlgebra_single_add b i s⟩
    have h' : span R (b.symmetricAlgebra '' {s | (Finsupp.toMultiset s).card < l.length + 1}) ≤
        N.comap (LinearMap.mulLeft R (SymmetricAlgebra.ι R L x)) :=
      span_le.mpr <| Set.image_subset_iff.mpr fun s hs => h s hs (b.mem_span x)
    rw [List.map_cons, List.prod_cons]
    exact h' ih

variable [Algebra ℚ R]

/-- The symmetrisation of a product differs from the product in the enveloping algebra by products
with fewer factors. -/
theorem symmetrization_sub_prod_mem (l : List L) :
    symmetrization R L (l.map (SymmetricAlgebra.ι R L)).prod - (l.map (ι R)).prod ∈
      shortProducts R L l.length := by
  have h : (l.map (SymmetricAlgebra.ι R L)).prod =
      SymmetricAlgebra.algHom R L (TensorAlgebra.tprod R L l.length l.get) := by
    rw [TensorAlgebra.tprod_apply, map_list_prod, List.map_ofFn]
    conv_lhs => rw [← List.ofFn_get l, List.map_ofFn]
    rfl
  have h1 : (l.map (ι R)).prod = algebraMap ℚ R (l.length.factorial : ℚ)⁻¹ •
      ∑ _σ : Equiv.Perm (Fin l.length), (l.map (ι R)).prod := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul R, smul_smul, ← map_natCast (algebraMap ℚ R), ← map_mul,
      inv_mul_cancel₀ (by positivity), map_one, one_smul]
  rw [h, FurtherTheorems.Enveloping.symmetrization_algHom_tprod, h1, symmetrizedProduct,
    _root_.smul_apply, ← smul_sub, _root_.sum_apply, ← Finset.sum_sub_distrib]
  refine smul_mem _ _ (sum_mem fun σ _ => ?_)
  have h2 := prod_sub_prod_mem (R := R) (Equiv.Perm.ofFn_comp_perm σ l.get)
  rw [List.map_ofFn, List.ofFn_get, List.length_ofFn] at h2
  exact h2

/-- **The theorem of Poincaré, Birkhoff and Witt** for Lie algebras with a basis over a commutative
ring that contains the rational numbers.  Let `w s`, for every monomial `s` in the members of the
basis, be a word with the factors of `s` in any order.  Then the products of the words `w s` are a
basis of the enveloping algebra. -/
theorem exists_basis_prod (b : Basis κ R L) (w : (κ →₀ ℕ) → List κ)
    (hw : ∀ s, (w s : Multiset κ) = Finsupp.toMultiset s) :
    ∃ B : Basis (κ →₀ ℕ) R (UniversalEnvelopingAlgebra R L),
      ∀ s, B s = ((w s).map fun i => ι R (b i)).prod := by
  let e := LinearEquiv.ofBijective (symmetrization R L)
    (FurtherTheorems.Enveloping.symmetrization_bijective R L)
  let D (n : ℕ) := span R (b.symmetricAlgebra '' {s | (Finsupp.toMultiset s).card < n})
  have hD {m n : ℕ} (h : m ≤ n) : D m ≤ D n :=
    span_mono (Set.image_mono fun _ hs => lt_of_lt_of_le hs h)
  have h1 (n : ℕ) : shortProducts R L n ≤ (D n).map e.toLinearMap := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      refine span_le.mpr ?_
      rintro _ ⟨l, hl, rfl⟩
      have h2 := mem_map_of_mem (f := e.toLinearMap) (hD hl (prod_mem_span_symmetricAlgebra b l))
      have h3 := map_mono (hD hl.le) (ih _ hl (symmetrization_sub_prod_mem l))
      have h4 := sub_mem h2 h3
      rwa [show e.toLinearMap = symmetrization R L from rfl, sub_sub_self] at h4
  let T := b.symmetricAlgebra.constr R fun s => ((w s).map fun i => ι R (b i)).prod
  have hT (s : κ →₀ ℕ) : T (b.symmetricAlgebra s) = (((w s).map b).map (ι R)).prod := by
    simp [T, Function.comp_def]
  have h4 : Function.Bijective (e.symm.toLinearMap ∘ₗ T) :=
    bijective_of_sub_mem_span b.symmetricAlgebra (fun s => (Finsupp.toMultiset s).card) _
      fun s => by
        obtain ⟨q, hq, hq'⟩ := h1 _ (symmetrization_sub_prod_mem (R := R) ((w s).map b))
        rw [← symmetricAlgebra_apply b (hw s), ← hT] at hq'
        rw [List.length_map, ← Multiset.coe_card, hw] at hq
        have h5 : (e.symm.toLinearMap ∘ₗ T) (b.symmetricAlgebra s) - b.symmetricAlgebra s = -q :=
          e.injective <| by
            rw [map_sub, map_neg, ← neg_sub, neg_inj]
            refine Eq.trans ?_ hq'.symm
            exact congrArg _ (e.apply_symm_apply _)
        rw [h5]
        exact neg_mem hq
  have h6 : Function.Bijective T := by
    have := e.bijective.comp h4
    simpa [Function.comp_def] using this
  exact ⟨b.symmetricAlgebra.map (LinearEquiv.ofBijective T h6), fun s => by simp [T]⟩

end ComplementaryLemmas
