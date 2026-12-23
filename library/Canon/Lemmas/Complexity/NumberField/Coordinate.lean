import Canon.Lemmas.Complexity.NumberField.Computable
import Canon.Lemmas.JonesCounting.Coordinates
import Canon.Lemmas.JonesCounting.Decode
import Canon.Lemmas.JonesCounting.Post

/-!
# Reading coordinates and natural numbers in a number field, in polynomial time

Let `K` be a field with a finite basis `b` over `ℚ`. The word `Complexity.coordinateCode b v`
writes an element `v` of `K` by the numerators and denominators of its coordinates. This file
turns such a word into a fraction of coordinate vectors with integer entries
(`Complexity.coordFrac`, after the parser `Complexity.intPairs`), and turns a fraction whose
value is a natural number into that number (`Complexity.Frac.toNat`), both in polynomial time.

* `Complexity.valid_coordFrac`, `Complexity.val_coordFrac`: the fraction read from the
  coordinates of `v` is valid and has the value `v`.
* `Complexity.Frac.toNat_eq`: the number read from a valid fraction whose value is a natural
  number.
* `Complexity.exists_polyTime_post_of_linear`: a natural number that is a combination of the
  answers to a list of questions, with coefficients computed in polynomial time, is computed in
  polynomial time from the words that write the answers.
-/

namespace Complexity

open PCode Computability JonesCounting

attribute [local instance] Complexity.instPCodeMachineLetter

variable {n : ℕ} {K : Type*} [Field K] [Algebra ℚ K]

/-! ### From coordinates to a fraction -/

/-- The family of integers read from the list of the numerators and denominators of `n`
coordinates: the numerator of each coordinate times the denominators of the others. -/
def coordIntVec (n : ℕ) (l : List (ℕ × Bool)) : IntVec n :=
  fun i => bif coordNeg l i then (0, coordNum l i * ∏ j ∈ Finset.univ.erase i, coordDen l j)
    else (coordNum l i * ∏ j ∈ Finset.univ.erase i, coordDen l j, 0)

/-- The product of the denominators of `n` coordinates. -/
def coordDenProd (n : ℕ) (l : List (ℕ × Bool)) : ℕ :=
  ∏ j : Fin n, coordDen l j

/-- The fraction read from the list of the numerators and denominators of `n` coordinates. -/
def coordFrac (T : MulTable n) (i₀ : Fin n) (l : List (ℕ × Bool)) : Frac n :=
  Frac.mul T (Frac.ofIntVec T i₀ (coordIntVec n l))
    (Frac.inv i₀ (Frac.ofNat i₀ (coordDenProd n l)))

/-- The numerator of a coordinate at a fixed place is computed in polynomial time. -/
theorem polyTime_coordNum (i : ℕ) : PolyTime fun l : List (ℕ × Bool) => coordNum l i := by
  unfold coordNum
  have : PolyTime fun _ : List (ℕ × Bool) => List.replicate (2 * i) () := polyTime_const _
  fun_prop

/-- The sign of a coordinate at a fixed place is computed in polynomial time. -/
theorem polyTime_coordNeg (i : ℕ) : PolyTime fun l : List (ℕ × Bool) => coordNeg l i := by
  unfold coordNeg
  have : PolyTime fun _ : List (ℕ × Bool) => List.replicate (2 * i) () := polyTime_const _
  fun_prop

/-- The denominator of a coordinate at a fixed place is computed in polynomial time. -/
theorem polyTime_coordDen (i : ℕ) : PolyTime fun l : List (ℕ × Bool) => coordDen l i := by
  unfold coordDen
  have : PolyTime fun _ : List (ℕ × Bool) => List.replicate (2 * i + 1) () := polyTime_const _
  fun_prop

/-- The fraction read from a list of coordinates is computed in polynomial time. -/
theorem polyTime_coordFrac (T : MulTable n) (i₀ : Fin n) : PolyTime (coordFrac T i₀) := by
  have h₁ := fun i : Fin n => polyTime_coordNum (i : ℕ)
  have h₂ := fun i : Fin n => polyTime_coordNeg (i : ℕ)
  have h₃ := fun i : Fin n => polyTime_coordDen (i : ℕ)
  have h₄ : PolyTime (coordIntVec n) := by
    unfold coordIntVec
    fun_prop
  have h₅ : PolyTime (coordDenProd n) := by
    unfold coordDenProd
    fun_prop
  unfold coordFrac
  fun_prop

variable {b : Module.Basis (Fin n) ℚ K} {T : MulTable n}

/-- The value of the family of integers read from the coordinates of `v`: the product of the
denominators times `v`. -/
theorem val_coordIntVec (v : K) :
    IntVec.val b (coordIntVec n (coordList fun i => b.repr v i)) =
      (coordDenProd n (coordList fun i => b.repr v i) : K) * v := by
  have hchar : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  set c : Fin n → ℚ := fun i => b.repr v i with hc
  conv_rhs => rw [← b.sum_repr v, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hden : coordDenProd n (coordList c) = (c i).den * ∏ j ∈ Finset.univ.erase i, (c j).den := by
    rw [coordDenProd, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    simp only [coordDen_coordList]
  have hq : algebraMap ℚ K (c i) = ((c i).num : K) / ((c i).den : K) := by
    conv_lhs => rw [← Rat.num_div_den (c i)]
    rw [map_div₀, map_intCast, map_natCast]
  have hd0 : ((c i).den : K) ≠ 0 := Nat.cast_ne_zero.2 (c i).den_ne_zero
  have hnum : (((coordIntVec n (coordList c) i).1 : K) - ((coordIntVec n (coordList c) i).2 : K)) =
      ((c i).num : K) * ((∏ j ∈ Finset.univ.erase i, (c j).den : ℕ) : K) := by
    simp only [coordIntVec, coordNeg_coordList, coordNum_coordList, coordDen_coordList]
    by_cases hneg : (c i).num < 0
    · have e : (((c i).num.natAbs : ℕ) : K) = -((c i).num : K) := by
        rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos hneg.le, Int.cast_neg]
      simp only [hneg, decide_true, cond_true, Nat.cast_zero, Nat.cast_mul, e]
      ring
    · have e : (((c i).num.natAbs : ℕ) : K) = ((c i).num : K) := by
        rw [← Int.cast_natCast, Int.natAbs_of_nonneg (not_lt.1 hneg)]
      simp only [hneg, decide_false, cond_false, Nat.cast_zero, Nat.cast_mul, e]
      ring
  rw [hnum, hden, Algebra.smul_def, hq]
  push_cast
  field_simp

/-- The product of the denominators of the coordinates of an element is not zero. -/
theorem coordDenProd_ne_zero (v : K) : coordDenProd n (coordList fun i => b.repr v i) ≠ 0 := by
  rw [coordDenProd]
  simp only [coordDen_coordList]
  exact Finset.prod_ne_zero_iff.2 fun i _ => (b.repr v i).den_ne_zero

/-- The fraction read from the coordinates of an element is valid. -/
theorem valid_coordFrac (hT : T.IsTableOf b) (i₀ : Fin n) (v : K) :
    (coordFrac T i₀ (coordList fun i => b.repr v i)).Valid b := by
  exact Frac.valid_mul hT (Frac.valid_ofIntVec hT i₀ _) (Frac.valid_inv i₀ _)

/-- **The fraction read from the coordinates of an element has that element as value.** -/
theorem val_coordFrac (hT : T.IsTableOf b) (i₀ : Fin n) (v : K) :
    (coordFrac T i₀ (coordList fun i => b.repr v i)).val b = v := by
  have hchar : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  have h0 : (coordDenProd n (coordList fun i => b.repr v i) : K) ≠ 0 :=
    Nat.cast_ne_zero.2 (coordDenProd_ne_zero v)
  rw [coordFrac, Frac.val_mul hT, Frac.val_inv, Frac.val_ofIntVec hT, Frac.val_ofNat,
    val_coordIntVec, mul_comm, ← mul_assoc, inv_mul_cancel₀ h0, one_mul]

/-- The parser of lists of integers, on the word that writes an element by its coordinates. -/
theorem intPairs_coordinateCode (v : K) :
    intPairs (coordinateCode b v) = coordList fun i => b.repr v i := by
  rw [coordinateCode, intPairs_intListCode, map_coordinateList]
  rfl

/-! ### From a fraction to a natural number -/

/-- The natural number read from a fraction: the quotient of the sums of the absolute values of
the numerator and of the denominator. -/
def Frac.toNat (x : Frac n) : ℕ :=
  IntVec.absSum x.1 / IntVec.absSum x.2

/-- The natural number read from a fraction is computed in polynomial time. -/
theorem polyTime_fracToNat : PolyTime (Frac.toNat : Frac n → ℕ) := by
  unfold Frac.toNat
  fun_prop

/-- **The natural number read from a fraction.** A valid fraction whose value is the natural
number `g` gives `g`. -/
theorem Frac.toNat_eq {x : Frac n} (hx : x.Valid b) (g : ℕ) (h : x.val b = g) :
    x.toNat = g := by
  have hv : IntVec.val b x.1 = (g : ℚ) • IntVec.val b x.2 := by
    rw [Algebra.smul_def, map_natCast, ← h, Frac.val, div_mul_cancel₀ _ hx]
  have hcoord : ∀ i, ((x.1 i).1 : ℤ) - (x.1 i).2 = g * (((x.2 i).1 : ℤ) - (x.2 i).2) := by
    intro i
    have e : b.repr (IntVec.val b x.1) i = b.repr ((g : ℚ) • IntVec.val b x.2) i := by rw [hv]
    rw [map_smul, Finsupp.smul_apply, IntVec.repr_val, IntVec.repr_val, smul_eq_mul] at e
    exact_mod_cast e
  have habs : ∀ i, ((x.1 i).1 - (x.1 i).2) + ((x.1 i).2 - (x.1 i).1) =
      g * (((x.2 i).1 - (x.2 i).2) + ((x.2 i).2 - (x.2 i).1)) := by
    intro i
    have e₁ : ∀ p m : ℕ, (p - m) + (m - p) = Int.natAbs ((p : ℤ) - m) := fun p m => by omega
    rw [e₁, e₁, hcoord i, Int.natAbs_mul, Int.natAbs_natCast]
  have hsum : IntVec.absSum x.1 = g * IntVec.absSum x.2 := by
    rw [IntVec.absSum, IntVec.absSum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => habs i
  have hpos : 0 < IntVec.absSum x.2 :=
    Nat.pos_of_ne_zero fun h0 => hx ((IntVec.val_eq_zero_iff b x.2).2 h0)
  rw [Frac.toNat, hsum, Nat.mul_div_cancel _ hpos]

/-! ### The computation on the answers -/

/-- **A combination of the answers.** Let `coef` be a function into lists of elements of `K`
that is computed in polynomial time. Some function `P` of the parameter and a list of words is
computed in polynomial time and has this property: whenever the combination of elements
`vs` of `K` with the coefficients `coef a` is a natural number `g`, the function `P` gives `g`
on the words that write the elements `vs` by their coordinates. -/
theorem exists_polyTime_post_of_linear {α : Type} [PCode α] (b : Module.Basis (Fin n) ℚ K)
    {coef : α → List K} (hcoef : FieldListPolyTime b coef) :
    ∃ P : α × List (List Γ') → ℕ, PolyTime P ∧
      ∀ (a : α) (vs : List K) (g : ℕ), (List.zipWith (· * ·) (coef a) vs).sum = g →
        P (a, vs.map (coordinateCode b)) = g := by
  obtain ⟨T, hT⟩ := MulTable.exists_isTableOf b
  obtain ⟨i₀⟩ := Frac.nonempty_fin b
  obtain ⟨c, hc, hc'⟩ := hcoef
  have hparse : PolyTime fun w : List Γ' => coordFrac T i₀ (intPairs w) :=
    (polyTime_coordFrac T i₀).comp polyTime_intPairs
  refine ⟨fun p => Frac.toNat (Frac.sum T i₀ (List.zipWith (Frac.mul T) (c p.1)
    (p.2.map fun w => coordFrac T i₀ (intPairs w)))), ?_, ?_⟩
  · have h₁ : PolyTime fun p : α × List (List Γ') => p.2.map fun w => coordFrac T i₀ (intPairs w) :=
      PolyTime.map (g := fun _ w => coordFrac T i₀ (intPairs w)) (hparse.comp PolyTime.snd')
        PolyTime.snd'
    have h₂ : PolyTime fun p : α × List (List Γ') => List.zipWith (Frac.mul T) (c p.1)
        (p.2.map fun w => coordFrac T i₀ (intPairs w)) :=
      PolyTime.zipWith (g := fun _ => Frac.mul T) (by fun_prop) (hc.comp PolyTime.fst') h₁
    exact polyTime_fracToNat.comp (PolyTime.fracSum T i₀ h₂)
  · intro a vs g hg
    have hl : (vs.map (coordinateCode b)).map (fun w => coordFrac T i₀ (intPairs w)) =
        vs.map fun v => coordFrac T i₀ (coordList fun i => b.repr v i) := by
      rw [List.map_map]
      exact List.map_congr_left fun v _ => by
        rw [Function.comp_apply, intPairs_coordinateCode]
    have key : ∀ (l₁ : List (Frac n)) (vs : List K), (∀ x ∈ l₁, x.Valid b) →
        (∀ x ∈ List.zipWith (Frac.mul T) l₁
          (vs.map fun v => coordFrac T i₀ (coordList fun i => b.repr v i)), x.Valid b) ∧
        (List.zipWith (Frac.mul T) l₁
          (vs.map fun v => coordFrac T i₀ (coordList fun i => b.repr v i))).map (Frac.val b) =
          List.zipWith (· * ·) (l₁.map (Frac.val b)) vs := by
      intro l₁
      induction l₁ with
      | nil => intro vs _; simp
      | cons y l₁ ih =>
        intro vs h₁
        cases vs with
        | nil => simp
        | cons v vs =>
          obtain ⟨ih₁, ih₂⟩ := ih vs fun x hx => h₁ x (List.mem_cons_of_mem _ hx)
          rw [List.map_cons, List.zipWith_cons_cons, List.map_cons, List.map_cons,
            List.zipWith_cons_cons, ih₂, Frac.val_mul hT, val_coordFrac hT]
          refine ⟨fun x hx => ?_, rfl⟩
          rcases List.mem_cons.1 hx with rfl | hx
          · exact Frac.valid_mul hT (h₁ y List.mem_cons_self) (valid_coordFrac hT i₀ v)
          · exact ih₁ x hx
    obtain ⟨k₁, k₂⟩ := key (c a) vs (hc' a).1
    change Frac.toNat (Frac.sum T i₀ (List.zipWith (Frac.mul T) (c a)
      ((vs.map (coordinateCode b)).map fun w => coordFrac T i₀ (intPairs w)))) = g
    rw [hl]
    refine Frac.toNat_eq (Frac.valid_sum hT i₀ k₁) g ?_
    rw [Frac.val_sum hT i₀ k₁, k₂, (hc' a).2, hg]

end Complexity
