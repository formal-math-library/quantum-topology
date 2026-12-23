/-
The central elements of the Chekhov–Fock algebras as ordered products of the generators.
-/
import Canon.QuantumTeichmuller.CuspElements
import Canon.Lemmas.QuantumTeichmuller.Polygon

/-!
# The elements of the surface and of its punctures as ordered products

bonahon-liu-quantum-teichmuller-representations p. 12 defines the elements `H` and `P` of a
Chekhov–Fock algebra by an order `X₁, …, Xₙ` of its generators, with a power of `q` in front.  These
are the Weyl ordered monomials of the library, for every order, and Lemma 13 of the source gives
their powers.

## Main results

* `Checks.CuspElements.surfaceElement_eq_smul_prod`, `Checks.CuspElements.surfaceElement_pow_eq`
* `Checks.CuspElements.cuspElement_eq_smul_prod`, `Checks.CuspElements.cuspElement_pow_eq`
* `Checks.CuspElements.surfaceFraction_eq_smul_prod`
* `Checks.CuspElements.cuspFraction_eq_smul_prod`
-/

namespace Checks.CuspElements

open Skein.QuantumTorus FareySet IdealTriangulation Finset

section Torus

variable {R : Type*} [CommRing R] {q : Rˣ} {Λ : Type*} [AddCommGroup Λ] {ω : Λ →+ Λ →+ ℤ}

/-- The ordered product of generators of a quantum torus. -/
theorem prod_ofFn_e : ∀ {n : ℕ} (v : Fin n → Λ), (List.ofFn fun a => e q ω (v a)).prod =
    ((q ^ (∑ a, ∑ b ∈ Ioi a, ω (v a) (v b)) : Rˣ) : R) • e q ω (∑ a, v a) := by
  intro n
  induction n with
  | zero => intro v; simp [e_zero]
  | succ n ih =>
    intro v
    rw [List.ofFn_succ, List.prod_cons, ih fun a => v a.succ, mul_smul_comm, e_mul_e, smul_smul,
      ← Units.val_mul, ← zpow_add, Fin.sum_univ_succ (f := v), Fin.sum_univ_succ,
      Fin.sum_Ioi_zero, map_sum, add_comm]
    simp only [Fin.sum_Ioi_succ]

/-- The powers of a generator of a quantum torus. -/
theorem e_pow {v : Λ} (h : ω v v = 0) (N : ℕ) : e q ω v ^ N = e q ω (N • v) := by
  have := congrArg Units.val (eUnit_zpow (q := q) v h N)
  rwa [zpow_natCast, Units.val_pow_eq_pow_val, coe_eUnit, coe_eUnit, natCast_zsmul] at this

end Torus

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} [Fintype ι]

/-- The edge form on the inner edges is alternating. -/
theorem edgeFormInner_self (T : IdealTriangulation G p cusp ι)
    (v : {i : ι // T.IsInnerEdge i} → ℤ) : T.edgeFormInner v v = 0 := by
  have h : T.edgeFormInner v v = -T.edgeFormInner v v := by
    change ∑ i, ∑ j, T.adjacency i j * (Function.extend Subtype.val v 0 i *
        Function.extend Subtype.val v 0 j) = -∑ i, ∑ j, T.adjacency i j *
          (Function.extend Subtype.val v 0 i * Function.extend Subtype.val v 0 j)
    refine sum_comm.trans ?_
    simp only [← sum_neg_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [adjacency, adjacency]
    ring
  omega

variable [DecidableEq ι] {R : Type*} [CommRing R]

/-- The edge form of two multiples of basis weights. -/
theorem edgeFormInner_nsmul_single (T : IdealTriangulation G p cusp ι)
    (i j : {i : ι // T.IsInnerEdge i}) (m n : ℕ) :
    T.edgeFormInner (m • Pi.single i 1) (n • Pi.single j 1) = m * n * T.adjacency i j := by
  have h := sum_sum_mul_extend_single_mul_extend_single T.adjacency i j 1 1
  rw [mul_one, mul_one] at h
  rw [map_nsmul, map_nsmul, AddMonoidHom.nsmul_apply, nsmul_eq_mul, nsmul_eq_mul, ← mul_assoc,
    mul_comm (n : ℤ)]
  exact congrArg _ h

/-- The Weyl ordered monomial with exponents `K` is, for every order of the inner edges, the
ordered product of the powers of the generators times a power of the parameter. -/
theorem e_eq_smul_prod (κ : Rˣ) (T : IdealTriangulation G p cusp ι) {n : ℕ}
    (x : Fin n ≃ {i : ι // T.IsInnerEdge i}) (K : {i : ι // T.IsInnerEdge i} → ℕ) :
    e κ T.edgeFormInner (fun i => (K i : ℤ)) =
      ((κ ^ (-∑ a, ∑ b ∈ Ioi a, (K (x a) * K (x b) * T.adjacency (x a) (x b) : ℤ)) : Rˣ) : R) •
        (List.ofFn fun a => InnerChekhovFock.gen κ T (x a) (x a).2 ^ K (x a)).prod := by
  have h : (List.ofFn fun a => InnerChekhovFock.gen κ T (x a) (x a).2 ^ K (x a)) =
      List.ofFn fun a => e (R := R) κ T.edgeFormInner (K (x a) • Pi.single (x a) 1) :=
    congrArg _ (funext fun a => e_pow (edgeFormInner_self T _) _)
  rw [h, prod_ofFn_e, smul_smul, ← Units.val_mul, ← zpow_add]
  simp only [edgeFormInner_nsmul_single, neg_add_cancel, zpow_zero, Units.val_one, one_smul]
  congr 1
  funext i
  rw [Finset.sum_apply, sum_eq_single (x.symm i)]
  · rw [Pi.smul_apply, x.apply_symm_apply, Pi.single_eq_same, nsmul_one]
  · intro a _ ha
    rw [Pi.smul_apply, Pi.single_eq_of_ne fun h => ha (by rw [h, x.symm_apply_apply]), smul_zero]
  · exact fun h => absurd (mem_univ _) h

/-- The element of a puncture is `q ^ (-∑ a < b, k a * k b * σ a b)` times the ordered product of
the powers `X a ^ k a` of the generators, where `k a` is the number of ends of the edge at the
puncture. -/
theorem cuspElement_eq_smul_prod (κ : Rˣ) (T : IdealTriangulation G p cusp ι) (c : C) {n : ℕ}
    (x : Fin n ≃ {i : ι // T.IsInnerEdge i}) :
    T.cuspElement κ c = ((κ ^ (-∑ a, ∑ b ∈ Ioi a, (T.cuspEndCount c (x a) *
        T.cuspEndCount c (x b) * T.adjacency (x a) (x b) : ℤ)) : Rˣ) : R) •
      (List.ofFn fun a =>
        InnerChekhovFock.gen κ T (x a) (x a).2 ^ T.cuspEndCount c (x a)).prod :=
  e_eq_smul_prod κ T x fun i => T.cuspEndCount c i

/-- The element of the surface is `q ^ (-∑ a < b, σ a b)` times the ordered product of the
generators. -/
theorem surfaceElement_eq_smul_prod (κ : Rˣ) (T : IdealTriangulation G p cusp ι) {n : ℕ}
    (x : Fin n ≃ {i : ι // T.IsInnerEdge i}) :
    T.surfaceElement κ = ((κ ^ (-∑ a, ∑ b ∈ Ioi a, T.adjacency (x a) (x b)) : Rˣ) : R) •
      (List.ofFn fun a => InnerChekhovFock.gen κ T (x a) (x a).2).prod := by
  have h := e_eq_smul_prod (R := R) κ T x fun _ => 1
  simp only [Nat.cast_one, one_mul, pow_one] at h
  exact h

/-- The powers of the Weyl ordered monomials. -/
theorem e_pow_eq_smul_prod (κ : Rˣ) (T : IdealTriangulation G p cusp ι) {n : ℕ}
    (x : Fin n ≃ {i : ι // T.IsInnerEdge i}) (K : {i : ι // T.IsInnerEdge i} → ℕ) (N : ℕ) :
    e κ T.edgeFormInner (fun i => (K i : ℤ)) ^ N = ((κ ^ (-(N ^ 2 *
        ∑ a, ∑ b ∈ Ioi a, (K (x a) * K (x b) * T.adjacency (x a) (x b) : ℤ))) : Rˣ) : R) •
      (List.ofFn fun a => InnerChekhovFock.gen κ T (x a) (x a).2 ^ (N * K (x a))).prod := by
  have h := e_eq_smul_prod (R := R) κ T x fun i => N * K i
  rw [e_pow (edgeFormInner_self T _) N, mul_sum]
  convert h using 5
  · simp
  · refine sum_congr rfl fun a _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun b _ => by push_cast; ring

/-- The powers of the element of a puncture, Lemma 13 of the source. -/
theorem cuspElement_pow_eq (κ : Rˣ) (T : IdealTriangulation G p cusp ι) (c : C) {n : ℕ}
    (x : Fin n ≃ {i : ι // T.IsInnerEdge i}) (N : ℕ) :
    T.cuspElement κ c ^ N = ((κ ^ (-(N ^ 2 * ∑ a, ∑ b ∈ Ioi a, (T.cuspEndCount c (x a) *
        T.cuspEndCount c (x b) * T.adjacency (x a) (x b) : ℤ))) : Rˣ) : R) •
      (List.ofFn fun a =>
        InnerChekhovFock.gen κ T (x a) (x a).2 ^ (N * T.cuspEndCount c (x a))).prod :=
  e_pow_eq_smul_prod κ T x (fun i => T.cuspEndCount c i) N

/-- The powers of the element of the surface, Lemma 13 of the source. -/
theorem surfaceElement_pow_eq (κ : Rˣ) (T : IdealTriangulation G p cusp ι) {n : ℕ}
    (x : Fin n ≃ {i : ι // T.IsInnerEdge i}) (N : ℕ) :
    T.surfaceElement κ ^ N =
      ((κ ^ (-(N ^ 2 * ∑ a, ∑ b ∈ Ioi a, T.adjacency (x a) (x b))) : Rˣ) : R) •
        (List.ofFn fun a => InnerChekhovFock.gen κ T (x a) (x a).2 ^ N).prod := by
  have h := e_pow_eq_smul_prod (R := R) κ T x (fun _ => 1) N
  simp only [Nat.cast_one, one_mul, mul_one] at h
  exact h

variable [IsDomain R]

/-- The embedding of the Chekhov–Fock algebra in its fraction algebra, on a multiple of an ordered
product. -/
theorem toFractionField_smul_prod (κ : Rˣ) (T : IdealTriangulation G p cusp ι) {n : ℕ}
    (x : Fin n ≃ {i : ι // T.IsInnerEdge i}) (k : Fin n → ℕ) (r : R) :
    (toFractionField κ T.edgeFormInner
        (r • (List.ofFn fun a => InnerChekhovFock.gen κ T (x a) (x a).2 ^ k a).prod) :
      T.InnerFractionAlgebra R κ) =
      r • (List.ofFn fun a => T.innerFractionGen κ (x a) (x a).2 ^ k a).prod := by
  refine (map_smul (toFractionField κ T.edgeFormInner) _ _).trans (congrArg _ ?_)
  refine (map_list_prod (toFractionField κ T.edgeFormInner) _).trans ?_
  rw [List.map_ofFn]
  refine congrArg (fun l : List (T.InnerFractionAlgebra R κ) => l.prod) (congrArg _ ?_)
  exact funext fun a => map_pow (toFractionField κ T.edgeFormInner) _ _

/-- The element of a puncture in the fraction algebra, as an ordered product. -/
theorem cuspFraction_eq_smul_prod (κ : Rˣ) (T : IdealTriangulation G p cusp ι) (c : C) {n : ℕ}
    (x : Fin n ≃ {i : ι // T.IsInnerEdge i}) :
    T.cuspFraction κ c = ((κ ^ (-∑ a, ∑ b ∈ Ioi a, (T.cuspEndCount c (x a) *
        T.cuspEndCount c (x b) * T.adjacency (x a) (x b) : ℤ)) : Rˣ) : R) •
      (List.ofFn fun a => T.innerFractionGen κ (x a) (x a).2 ^ T.cuspEndCount c (x a)).prod := by
  rw [cuspFraction, cuspElement_eq_smul_prod κ T c x]
  exact toFractionField_smul_prod κ T x _ _

/-- The element of the surface in the fraction algebra, as an ordered product. -/
theorem surfaceFraction_eq_smul_prod (κ : Rˣ) (T : IdealTriangulation G p cusp ι) {n : ℕ}
    (x : Fin n ≃ {i : ι // T.IsInnerEdge i}) :
    T.surfaceFraction κ = ((κ ^ (-∑ a, ∑ b ∈ Ioi a, T.adjacency (x a) (x b)) : Rˣ) : R) •
      (List.ofFn fun a => T.innerFractionGen κ (x a) (x a).2).prod := by
  have h := toFractionField_smul_prod (R := R) κ T x (fun _ => 1)
    ((κ ^ (-∑ a, ∑ b ∈ Ioi a, T.adjacency (x a) (x b)) : Rˣ) : R)
  simp only [pow_one] at h
  rw [surfaceFraction, surfaceElement_eq_smul_prod κ T x]
  exact h

end Checks.CuspElements
