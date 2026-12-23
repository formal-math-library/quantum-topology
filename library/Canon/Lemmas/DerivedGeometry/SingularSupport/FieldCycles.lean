import Canon.Lemmas.DerivedGeometry.QuasiSmooth.LinearFibre
import Mathlib.Algebra.Polynomial.Identities
import Mathlib.FieldTheory.PrimitiveElement

/-!
# The linear complex in degrees zero and one when `H₀` is a finite field extension

Over a field of characteristic zero let `A` be semifree with `H₀` a finite field extension. As
the classes of the generators of degree zero are separable over the ground field, the linear
complex has no homology in degree zero.  A primitive element lifts to a root of its minimal
polynomial modulo products of two boundaries, so a boundary with vanishing linear part is a
combination of such products, and the cycles of degree one map onto those of the linear complex.

## Main results

* `DerivedGeometry.FreeGenerators.exists_linearD_eq_of_isField`: degree zero;
* `DerivedGeometry.FreeGenerators.exists_cycle_linearPart_eq`: degree one.
-/

universe u

open CategoryTheory CommDGAlgCat Polynomial

namespace DerivedGeometry.FreeGenerators

variable {k : Type u} [CommRing k] {A : CommDGAlgCat.{u} k} (G : FreeGenerators A)

theorem classZero_coe (z : A.zeroCycles) : G.classZero z.1 = A.toZeroHomology z :=
  congrArg A.toZeroHomology (Subtype.ext (DirectSum.decompose_of_mem_same _ z.2.1))

theorem classZero_aeval_coe (t : A.zeroCycles) (p : k[X]) :
    G.classZero (aeval t p).1 = aeval (A.toZeroHomology t) p := by
  rw [G.classZero_coe, Polynomial.aeval_algHom_apply]

variable [Algebra ℚ k]

/-- The chain rule for the linear part of a polynomial in an element of degree zero. -/
theorem linearPart_aeval (a : A.obj.carrier) (p : k[X]) :
    G.linearPart (aeval a p) =
      aeval (G.classZero a) (derivative p) • G.linearPart a := by
  induction p using Polynomial.induction_on with
  | C c =>
    rw [aeval_C, Algebra.algebraMap_eq_smul_one, map_smul, G.linearPart_one, smul_zero,
      derivative_C, map_zero, zero_smul]
  | add p q hp hq => simp [hp, hq, add_smul]
  | monomial n c hp =>
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X, G.linearPart_mul, hp, smul_smul, ← add_smul,
      ← Polynomial.aeval_algHom_apply]
    simp only [derivative_mul, derivative_X, map_add, map_mul, aeval_X, map_one]
    congr 1
    ring

end DerivedGeometry.FreeGenerators

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {A : CommDGAlgCat.{u} k}

/-- The square of the ideal of boundaries consists of combinations of products of two
boundaries. -/
theorem coe_mem_boundarySquare {z : A.zeroCycles} (hz : z ∈ A.zeroBoundaries * A.zeroBoundaries) :
    z.1 ∈ boundarySquare A := by
  refine Submodule.mul_induction_on hz (fun a ha b hb => ?_) fun a b ha hb => add_mem ha hb
  obtain ⟨c, hc, hca⟩ := ha
  obtain ⟨e, he, heb⟩ := hb
  exact Submodule.subset_span ⟨c, hc, e, he, by rw [hca, heb]; rfl⟩

/-- A root modulo the boundaries of a polynomial with invertible derivative moves to a root
modulo products of two boundaries. -/
theorem exists_root_mod_square (p : k[X]) {t : A.zeroCycles}
    (h : aeval t p ∈ A.zeroBoundaries) {s : A.zeroCycles}
    (hs : aeval t (derivative p) * s - 1 ∈ A.zeroBoundaries) :
    ∃ t' : A.zeroCycles, t' - t ∈ A.zeroBoundaries ∧
      aeval t' p ∈ A.zeroBoundaries * A.zeroBoundaries := by
  obtain ⟨r, hr⟩ := binomExpansion (p.map (algebraMap k A.zeroCycles)) t (-(aeval t p * s))
  refine ⟨t + -(aeval t p * s), ?_, ?_⟩
  · rw [add_sub_cancel_left]
    exact neg_mem (Ideal.mul_mem_right s _ h)
  · rw [derivative_map, eval_map, eval_map, eval_map, ← aeval_def, ← aeval_def, ← aeval_def] at hr
    rw [hr, show aeval t p + aeval t (derivative p) * -(aeval t p * s) +
        r * (-(aeval t p * s)) ^ 2 = (r * s ^ 2) * (aeval t p * aeval t p) -
        aeval t p * (aeval t (derivative p) * s - 1) by ring]
    exact sub_mem (Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul h h)) (Ideal.mul_mem_mul h hs)

end DerivedGeometry

namespace DerivedGeometry.FreeGenerators

variable {k : Type u} [Field k] [Algebra ℚ k] {A : CommDGAlgCat.{u} k} (G : FreeGenerators A)

/-- **Degree zero**: the linear complex has no homology in degree zero. -/
theorem exists_linearD_eq_of_isField (hF : IsField A.zeroHomology)
    [Module.Finite k A.zeroHomology] {x : G.LinearModule}
    (hx : ∀ i, G.degree i ≠ 0 → x i = 0) :
    ∃ y : G.LinearModule, (∀ i, G.degree i ≠ 1 → y i = 0) ∧ G.linearD y = x := by
  let _ : Field A.zeroHomology := hF.toField
  have : CharZero k := charZero_of_injective_ringHom (algebraMap ℚ k).injective
  let N : Submodule A.zeroHomology G.LinearModule :=
    (Finsupp.supported A.zeroHomology A.zeroHomology {i | G.degree i = 1}).map G.linearD
  suffices key : ∀ i, G.degree i = 0 → Finsupp.single i (1 : A.zeroHomology) ∈ N by
    have hxN : x ∈ N := by
      rw [← x.sum_single]
      refine Submodule.sum_mem _ fun i hi => ?_
      have hi0 : G.degree i = 0 := by_contra fun h => Finsupp.mem_support_iff.1 hi (hx i h)
      simpa using N.smul_mem (x i) (key i hi0)
    obtain ⟨y, hy, hyx⟩ := hxN
    exact ⟨y, fun i hi => (Finsupp.mem_supported' _ _).1 hy i hi, hyx⟩
  intro i hi
  set θ := G.classZero (G.gen i)
  have hint : IsIntegral k θ := IsIntegral.of_finite k θ
  have hne : aeval θ (derivative (minpoly k θ)) ≠ 0 :=
    (minpoly.irreducible hint).separable.aeval_derivative_ne_zero (minpoly.aeval k θ)
  obtain ⟨t, ht⟩ : ∃ t : A.zeroCycles, t.1 = G.gen i :=
    ⟨⟨G.gen i, by simpa [hi] using G.gen_mem i,
      G.eq_zero_of_neg (by omega : (0 : ℤ) - 1 < 0)
        (A.obj.d_mem (by simpa [hi] using G.gen_mem i))⟩, rfl⟩
  have htθ : A.toZeroHomology t = θ := by rw [← G.classZero_coe, ht]
  obtain ⟨c, hc, hdc⟩ : (aeval t (minpoly k θ)).1 ∈ boundaryZero A :=
    (G.classZero_eq_zero_iff (aeval t (minpoly k θ)).2.1).1
      (by rw [G.classZero_aeval_coe, htθ, minpoly.aeval])
  have hlin : G.linearD (G.linearPart c) =
      aeval θ (derivative (minpoly k θ)) • Finsupp.single i 1 := by
    rw [← G.linearPart_d, hdc, ← Subalgebra.coe_val, ← Polynomial.aeval_algHom_apply,
      Subalgebra.coe_val, ht, G.linearPart_aeval, G.linearPart_gen]
  refine (Submodule.smul_mem_iff N hne).1 (hlin ▸ Submodule.mem_map_of_mem
    ((Finsupp.mem_supported' _ _).2 fun j hj => G.linearPart_apply_eq_zero hc ?_))
  simpa using hj

/-- In characteristic zero a boundary of degree zero with vanishing linear part is a combination
of products of two boundaries, if `H₀` is a finite field extension. -/
theorem mem_boundarySquare_of_linearPart_eq_zero (hF : IsField A.zeroHomology)
    [Module.Finite k A.zeroHomology] {f : A.obj.carrier} (hf : f ∈ boundaryZero A)
    (h : G.linearPart f = 0) : f ∈ boundarySquare A := by
  classical
  let _ : Field A.zeroHomology := hF.toField
  have : CharZero k := charZero_of_injective_ringHom (algebraMap ℚ k).injective
  obtain ⟨θ, hθ⟩ := Field.exists_primitive_element k A.zeroHomology
  have hint : IsIntegral k θ := IsIntegral.of_finite k θ
  have hne : aeval θ (derivative (minpoly k θ)) ≠ 0 :=
    (minpoly.irreducible hint).separable.aeval_derivative_ne_zero (minpoly.aeval k θ)
  have hgen : ∀ a : A.zeroHomology, ∃ q : k[X], aeval θ q = a := fun a => by
    have htop : Algebra.adjoin k {θ} = ⊤ := by
      rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic, hθ,
        IntermediateField.top_toSubalgebra]
    show a ∈ (aeval (R := k) θ).range
    rw [← Algebra.adjoin_singleton_eq_range_aeval, htop]
    trivial
  have hmk : ∀ z : A.zeroCycles, A.toZeroHomology z = 0 ↔ z ∈ A.zeroBoundaries := fun z =>
    Ideal.Quotient.eq_zero_iff_mem
  obtain ⟨t₀, ht₀⟩ : ∃ t, A.toZeroHomology t = θ := Ideal.Quotient.mk_surjective θ
  obtain ⟨s, hs⟩ : ∃ s, A.toZeroHomology s = (aeval θ (derivative (minpoly k θ)))⁻¹ :=
    Ideal.Quotient.mk_surjective _
  obtain ⟨t, htt, htsq⟩ := exists_root_mod_square (minpoly k θ) (t := t₀) (s := s)
    ((hmk _).1 (by rw [← Polynomial.aeval_algHom_apply, ht₀, minpoly.aeval]))
    ((hmk _).1 (by
      rw [map_sub, map_mul, map_one, ← Polynomial.aeval_algHom_apply, ht₀, hs,
        mul_inv_cancel₀ hne, sub_self]))
  have htθ : A.toZeroHomology t = θ := by
    rw [← ht₀, ← sub_eq_zero, ← map_sub]
    exact (hmk _).2 htt
  -- coordinates congruent to the generators that are polynomials in the root
  choose q hq using fun i => hgen (G.classZero (G.gen i))
  let y : G.Index → A.obj.carrier :=
    fun i => if G.degree i = 0 then (aeval t (q i)).1 else G.gen i
  have hy : ∀ i, y i ∈ A.obj.deg (G.degree i : ℤ) := fun i => by
    by_cases hi : G.degree i = 0
    · simpa [y, hi] using (aeval t (q i)).2.1
    · simpa [y, hi] using G.gen_mem i
  have hyg : ∀ i, G.degree i = 0 → y i - G.gen i ∈ boundaryZero A := fun i hi => by
    refine (G.classZero_eq_zero_iff (sub_mem (by simpa [hi] using hy i)
      (by simpa [hi] using G.gen_mem i))).1 ?_
    rw [map_sub, show y i = (aeval t (q i)).1 from if_pos hi, G.classZero_aeval_coe, htθ, hq,
      sub_self]
  have hf0 := boundaryZero_le_deg hf
  obtain ⟨Q, hQ, hQθ⟩ : ∃ Q : k[X], G.extend y f = (aeval t Q).1 ∧
      aeval θ Q = G.classZero f := by
    refine G.deg_induction
      (C := fun r => ∃ Q : k[X], G.extend y r = (aeval t Q).1 ∧ aeval θ Q = G.classZero r)
      ⟨1, by simp [G.extend_one], by simp⟩ ⟨0, by simp, by simp⟩ ?_ ?_ ?_ hf0
    · rintro r r' ⟨P, hP, hP'⟩ ⟨Q, hQ, hQ'⟩
      exact ⟨P + Q, by simp [hP, hQ], by simp [hP', hQ']⟩
    · rintro c r ⟨P, hP, hP'⟩
      exact ⟨c • P, by simp [hP], by simp [hP']⟩
    · rintro i hi r ⟨P, hP, hP'⟩
      have hi0 : G.degree i = 0 := by omega
      refine ⟨q i * P, ?_, by simp [hq, hP']⟩
      rw [G.extend_gen_mul hy, hP, show y i = (aeval t (q i)).1 from if_pos hi0, map_mul]
      rfl
  rw [(G.classZero_eq_zero_iff hf0).2 hf] at hQθ
  obtain ⟨R, rfl⟩ := minpoly.dvd k θ hQθ
  have hext : G.extend y f ∈ boundarySquare A := by
    rw [hQ, map_mul]
    exact coe_mem_boundarySquare (Ideal.mul_mem_right _ _ htsq)
  simpa using sub_mem hext (isFlatBoundary_of_linearPart_eq_zero hf0 h y hy hyg)

/-- **Degree one**: every cycle of degree one of the linear complex is the linear part of a
cycle. -/
theorem exists_cycle_linearPart_eq (hF : IsField A.zeroHomology) [Module.Finite k A.zeroHomology]
    {x : G.LinearModule} (hx : ∀ i, G.degree i ≠ 1 → x i = 0) (hdx : G.linearD x = 0) :
    ∃ e ∈ A.obj.deg 1, A.obj.d e = 0 ∧ G.linearPart e = x := by
  obtain ⟨r, hr, hrx⟩ := G.exists_linearPart_eq le_rfl x hx
  rw [Nat.cast_one] at hr
  obtain ⟨q, hq, hdq⟩ := exists_primitive_of_mem_boundarySquare
    (G.mem_boundarySquare_of_linearPart_eq_zero hF ⟨r, hr, rfl⟩
      (by rw [G.linearPart_d, hrx, hdx]))
  refine ⟨r - q, sub_mem hr (indecomposableKernel_le_deg _ hq), by rw [map_sub, hdq, sub_self], ?_⟩
  rw [map_sub, hrx, G.linearPart_eq_zero_of_mem le_rfl hq, sub_zero]

end DerivedGeometry.FreeGenerators
