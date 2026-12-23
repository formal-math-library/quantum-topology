/-
Power series of signed points with exponents.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Degeneration.Series
import Mathlib.Algebra.BigOperators.Finprod

/-!
# Signed counting series

As in the parity of degenerations, points with exponents are counted by power series, now with an
integer sign at each point.  A sum of products of such series is the series of the composable
pairs with the products of the signs, and fibres whose signs cancel give the series zero.

## Main definitions

* `FarFloer.Signs.Degeneration.signedSeries e s`: the series of signed points.

## Main results

* `FarFloer.Signs.Degeneration.sum_signedSeries_mul_signedSeries`: a sum of products.
* `FarFloer.Signs.Degeneration.signedSeries_eq_zero_of_fibres`: cancelling fibres.
* `FarFloer.Signs.Degeneration.signedSeries_eq_monomial_of_fibres`: cancelling fibres outside a set.
-/

noncomputable section

open FloerAnalysis.Degeneration (pairEquiv sigmaEquiv)

namespace FarFloer.Signs.Degeneration

variable {σ : Type*}

/-- The series whose coefficient at `k` is the sum of the signs of the points of exponent `k`. -/
def signedSeries {T : Type*} (e : T → σ →₀ ℕ) (s : T → ℤ) : MvPowerSeries σ ℤ :=
  fun k => ∑ᶠ t : {t // e t = k}, s t.1

/-- The coefficients of a signed series. -/
theorem coeff_signedSeries {T : Type*} (e : T → σ →₀ ℕ) (s : T → ℤ) (k : σ →₀ ℕ) :
    MvPowerSeries.coeff k (signedSeries e s) = ∑ᶠ t : {t // e t = k}, s t.1 :=
  rfl

/-- A constant factor of the signs is one of the series. -/
theorem signedSeries_smul {T : Type*} {e : T → σ →₀ ℕ} (h : ∀ k, Finite {t // e t = k})
    (a : ℤ) (s : T → ℤ) : signedSeries e (fun t => a * s t) = a • signedSeries e s := by
  ext k
  have := h k
  rw [map_zsmul, smul_eq_mul, coeff_signedSeries, coeff_signedSeries, mul_finsum]

/-- A sum over finitely many pairs of points is the product of the sums. -/
theorem finsum_prod_mul {A B : Type*} [Finite A] [Finite B] (f : A → ℤ) (g : B → ℤ) :
    ∑ᶠ t : A × B, f t.1 * g t.2 = (∑ᶠ a, f a) * ∑ᶠ b, g b := by
  have := Fintype.ofFinite A
  have := Fintype.ofFinite B
  simp only [finsum_eq_sum_of_fintype, Finset.sum_mul_sum, Fintype.sum_prod_type]

/-- A sum over a disjoint union is the sum of the two sums. -/
theorem finsum_sum_elim {A B : Type*} [Finite A] [Finite B] (f : A → ℤ) (g : B → ℤ) :
    ∑ᶠ t : A ⊕ B, Sum.elim f g t = (∑ᶠ a, f a) + ∑ᶠ b, g b := by
  have := Fintype.ofFinite A
  have := Fintype.ofFinite B
  simp only [finsum_eq_sum_of_fintype, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]

/-- A sum over a finite family of finite types is the sum of the sums. -/
theorem finsum_sigma_eq_sum {A : Type*} [Fintype A] {B : A → Type*} [∀ a, Finite (B a)]
    (f : (Σ a, B a) → ℤ) : ∑ᶠ t, f t = ∑ a, ∑ᶠ b, f ⟨a, b⟩ := by
  have := fun a => Fintype.ofFinite (B a)
  simp only [finsum_eq_sum_of_fintype, Fintype.sum_sigma]

/-- A sum over finitely many points is the sum over the fibres of a map, so it is zero when these
sums are. -/
theorem finsum_eq_zero_of_fibres {T C : Type*} [Finite T] (f : T → ℤ) (g : T → C)
    (h : ∀ c, ∑ᶠ t : {t // g t = c}, f t.1 = 0) : ∑ᶠ t, f t = 0 := by
  classical
  have := Fintype.ofFinite T
  rw [finsum_eq_sum_of_fintype, ← Finset.sum_fiberwise_of_maps_to
    (t := Finset.univ.image g) (g := g) fun t ht => Finset.mem_image_of_mem g ht]
  refine Finset.sum_eq_zero fun c _ => ?_
  rw [← h c, finsum_eq_sum_of_fintype]
  exact Finset.sum_subtype _ (fun t => by simp) _

/-- A product of two signed series counts the pairs with the products of their signs. -/
theorem coeff_signedSeries_mul {T T' : Type*} {e : T → σ →₀ ℕ} {e' : T' → σ →₀ ℕ}
    (s : T → ℤ) (s' : T' → ℤ) (h : ∀ k, Finite {t // e t = k}) (h' : ∀ k, Finite {t // e' t = k})
    (k : σ →₀ ℕ) : MvPowerSeries.coeff k (signedSeries e s * signedSeries e' s') =
      ∑ᶠ t : {t : T × T' // e t.1 + e' t.2 = k}, s t.1.1 * s' t.1.2 := by
  classical
  rw [MvPowerSeries.coeff_mul, finsum_eq_of_bijective (pairEquiv e e' k)
      (pairEquiv e e' k).bijective (f := fun t => s t.1.1 * s' t.1.2)
      (g := fun q => s q.2.1.1 * s' q.2.2.1) (fun t => rfl), finsum_sigma_eq_sum,
    ← Finset.sum_coe_sort (Finset.HasAntidiagonal.antidiagonal k)]
  exact Finset.sum_congr rfl fun p _ => by
    rw [coeff_signedSeries, coeff_signedSeries, ← finsum_prod_mul]

variable {G : Type*} [Fintype G]

/-- **A sum of products counts the composable pairs.** -/
theorem sum_signedSeries_mul_signedSeries {T T' : G → Type*} {e : ∀ y, T y → σ →₀ ℕ}
    {e' : ∀ y, T' y → σ →₀ ℕ} (s : ∀ y, T y → ℤ) (s' : ∀ y, T' y → ℤ)
    (h : ∀ y k, Finite {t // e y t = k}) (h' : ∀ y k, Finite {t // e' y t = k}) :
    ∑ y, signedSeries (e y) (s y) * signedSeries (e' y) (s' y) =
      signedSeries (fun t : Σ y, T y × T' y => e t.1 t.2.1 + e' t.1 t.2.2)
        fun t => s t.1 t.2.1 * s' t.1 t.2.2 := by
  ext k
  have := fun y => FloerAnalysis.Degeneration.finite_pairs (h y) (h' y) k
  rw [map_sum, coeff_signedSeries,
    finsum_eq_of_bijective (sigmaEquiv (fun y (t : T y × T' y) => e y t.1 + e' y t.2) k)
      (Equiv.bijective _) (f := fun t => s t.1.1 t.1.2.1 * s' t.1.1 t.1.2.2)
      (g := fun q => s q.1 q.2.1.1 * s' q.1 q.2.1.2) (fun t => rfl),
    finsum_sigma_eq_sum]
  exact Finset.sum_congr rfl fun y _ => coeff_signedSeries_mul (s y) (s' y) (h y) (h' y) k

omit [Fintype G] in
/-- The series of a disjoint union is the sum of the series. -/
theorem signedSeries_add {T T' : Type*} {e : T → σ →₀ ℕ} {e' : T' → σ →₀ ℕ} (s : T → ℤ)
    (s' : T' → ℤ) (h : ∀ k, Finite {t // e t = k}) (h' : ∀ k, Finite {t // e' t = k}) :
    signedSeries e s + signedSeries e' s' = signedSeries (Sum.elim e e') (Sum.elim s s') := by
  classical
  ext k
  have : Finite {t // Sum.elim e e' (Sum.inl t) = k} := h k
  have : Finite {t // Sum.elim e e' (Sum.inr t) = k} := h' k
  rw [map_add, coeff_signedSeries, coeff_signedSeries, coeff_signedSeries,
    finsum_eq_of_bijective (Equiv.subtypeSum (p := fun t => Sum.elim e e' t = k))
      (Equiv.bijective _) (g := Sum.elim (fun t => s t.1) fun t => s' t.1)
      (fun ⟨t, ht⟩ => by cases t <;> rfl)]
  rw [finsum_sum_elim]
  rfl

omit [Fintype G] in
/-- **Cancelling fibres.**  When the exponent of a point is that of its image under a map on whose
fibres the signs add up to zero, the series is zero. -/
theorem signedSeries_eq_zero_of_fibres {T C : Type*} {e : T → σ →₀ ℕ} {s : T → ℤ} (g : T → C)
    (E : C → σ →₀ ℕ) (hE : ∀ t, e t = E (g t)) (hfin : ∀ k, Finite {t // e t = k})
    (hzero : ∀ c, ∑ᶠ t : {t // g t = c}, s t.1 = 0) : signedSeries e s = 0 := by
  ext k
  have := hfin k
  rw [coeff_signedSeries, map_zero]
  refine finsum_eq_zero_of_fibres _ (fun t : {t // e t = k} => g t.1) fun c => ?_
  by_cases hc : E c = k
  · rw [← hzero c]
    exact finsum_eq_of_bijective (fun t => ⟨t.1.1, t.2⟩)
      ⟨fun t t' h => Subtype.ext (Subtype.ext (congrArg Subtype.val h :)),
        fun t => ⟨⟨⟨t.1, by rw [hE, t.2, hc]⟩, t.2⟩, rfl⟩⟩ fun t => rfl
  · have : IsEmpty {t : {t // e t = k} // g t.1 = c} :=
      ⟨fun t => hc (by rw [← t.2, ← hE, t.1.2])⟩
    exact finsum_of_isEmpty _

omit [Fintype G] in
/-- When the signs cancel on the fibres outside a set of values and the values in the set have one
exponent, the series is the monomial of the sum of the signs over the set. -/
theorem signedSeries_eq_monomial_of_fibres {T C : Type*} {e : T → σ →₀ ℕ} {s : T → ℤ} (g : T → C)
    (E : C → σ →₀ ℕ) (P : C → Prop) {k₀ : σ →₀ ℕ} (hE : ∀ t, e t = E (g t))
    (hP : ∀ c, P c → E c = k₀) (hfin : ∀ k, Finite {t // e t = k})
    (hzero : ∀ c, ¬ P c → ∑ᶠ t : {t // g t = c}, s t.1 = 0) :
    signedSeries e s = MvPowerSeries.monomial k₀ (∑ᶠ t : {t // P (g t)}, s t.1) := by
  classical
  ext k
  have := hfin k
  have := Fintype.ofFinite {t // e t = k}
  rw [coeff_signedSeries, MvPowerSeries.coeff_monomial, finsum_eq_sum_of_fintype,
    ← Fintype.sum_subtype_add_sum_subtype (fun t : {t // e t = k} => P (g t.1)) fun t => s t.1,
    ← finsum_eq_sum_of_fintype, ← finsum_eq_sum_of_fintype]
  have h₂ : ∑ᶠ t : {t : {t // e t = k} // ¬ P (g t.1)}, s t.1.1 = 0 := by
    refine finsum_eq_zero_of_fibres _
      (fun t : {t : {t // e t = k} // ¬ P (g t.1)} => g t.1.1) fun c => ?_
    by_cases hc : ¬ P c ∧ E c = k
    · rw [← hzero c hc.1]
      exact finsum_eq_of_bijective (fun t => ⟨t.1.1.1, t.2⟩)
        ⟨fun t t' h => Subtype.ext (Subtype.ext (Subtype.ext (congrArg Subtype.val h :))),
          fun t => ⟨⟨⟨⟨t.1, (hE t.1).trans (t.2.symm ▸ hc.2)⟩, t.2.symm ▸ hc.1⟩, t.2⟩, rfl⟩⟩
        fun t => rfl
    · have : IsEmpty {t : {t : {t // e t = k} // ¬ P (g t.1)} // g t.1.1 = c} :=
        ⟨fun t => hc ⟨t.2 ▸ t.1.2, (congrArg E t.2).symm.trans ((hE t.1.1.1).symm.trans t.1.1.2)⟩⟩
      exact finsum_of_isEmpty _
  rw [h₂, add_zero]
  split_ifs with hk
  · exact finsum_eq_of_bijective (fun t => ⟨t.1.1, t.2⟩)
      ⟨fun t t' h => Subtype.ext (Subtype.ext (congrArg Subtype.val h :)),
        fun t => ⟨⟨⟨t.1, (hE t.1).trans ((hP _ t.2).trans hk.symm)⟩, t.2⟩, rfl⟩⟩ fun t => rfl
  · have : IsEmpty {t : {t // e t = k} // P (g t.1)} :=
      ⟨fun t => hk ((t.1.2.symm.trans (hE t.1.1)).trans (hP _ t.2))⟩
    exact finsum_of_isEmpty _

end FarFloer.Signs.Degeneration
