/-
Transport with values in an arbitrary algebra of a form with coefficients in it.
-/
import Canon.Lemmas.Analysis.FlatTransport.Sum
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Transport with values in an algebra

Scalar one-forms `η p` and elements `T p` of a complex algebra `A`, for `p` in a finite type, give
the form `∑ η p T p`.  The series of its iterated integrals along a curve has in degree `k` the
sum over the words of length `k` of the scalar iterated integral times the product of the word,
and the transport along a path is the product of these series over a fine subdivision, so that
neither needs a norm on `A`.

The products of at most `m` of the elements act on a space of finite dimension by shifting the
degree, so in each degree the series is read off from the transport of a form with values in a
Banach algebra.  When the scalar forms are closed and the values of `∑ η p T p` at each point
commute this makes the transport independent of the subdivision, invariant under homotopy and
multiplicative.

## Main definitions

* `FlatTransport.wordInt`, `FlatTransport.algSeries`, `FlatTransport.algTransport`.
* `FlatTransport.IsAlgFlat`: the flatness condition.
-/

open Set MeasureTheory

noncomputable section

namespace FlatTransport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {P : Type*} [Fintype P]
  {A : Type*} [Ring A] [Algebra ℂ A]

/-- The scalar iterated integral of the word `w` of forms along the curve `c` from `a` to `t`,
the last letter at the latest time. -/
def wordInt (η : P → E → E →L[ℂ] ℂ) (c : ℝ → E) (a : ℝ) : (k : ℕ) → (Fin k → P) → ℝ → ℂ
  | 0, _, _ => 1
  | k + 1, w, t =>
    ∫ s in a..t, wordInt η c a k (Fin.init w) s * η (w (Fin.last k)) (c s) (deriv c s)

omit [Fintype P] in
/-- The scalar iterated integral of the empty word is one. -/
@[simp]
lemma wordInt_zero (η : P → E → E →L[ℂ] ℂ) (c : ℝ → E) (a t : ℝ) (w : Fin 0 → P) :
    wordInt η c a 0 w t = 1 := by
  rw [wordInt]

omit [Fintype P] in
/-- The recursion for the scalar iterated integrals. -/
lemma wordInt_succ (η : P → E → E →L[ℂ] ℂ) (c : ℝ → E) (a t : ℝ) (k : ℕ)
    (w : Fin (k + 1) → P) :
    wordInt η c a (k + 1) w t =
      ∫ s in a..t, wordInt η c a k (Fin.init w) s * η (w (Fin.last k)) (c s) (deriv c s) := by
  rw [wordInt]

/-- The product of the elements of a word. -/
def wordProd (T : P → A) {k : ℕ} (w : Fin k → P) : A :=
  (List.ofFn fun i => T (w i)).prod

omit [Fintype P] [Algebra ℂ A] in
/-- The product of a word is the product of its beginning with its last element. -/
lemma wordProd_succ (T : P → A) {k : ℕ} (w : Fin (k + 1) → P) :
    wordProd T w = wordProd T (Fin.init w) * T (w (Fin.last k)) := by
  simp only [wordProd, List.ofFn_succ', List.concat_eq_append, List.prod_append,
    List.prod_singleton, Fin.init]

/-- The form `∑ η p T p` with values in a Banach algebra. -/
def formOf {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] (η : P → E → E →L[ℂ] ℂ) (T : P → B)
    (z : E) : E →L[ℂ] B :=
  ∑ p, (η p z).smulRight (T p)

/-- The value of the form on a vector. -/
lemma formOf_apply {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] (η : P → E → E →L[ℂ] ℂ)
    (T : P → B) (z u : E) : formOf η T z u = ∑ p, η p z u • T p := by
  simp [formOf]

/-- The series of the iterated integrals of `∑ η p T p` along a curve. -/
def algSeries (η : P → E → E →L[ℂ] ℂ) (T : P → A) (c : ℝ → E) (a t : ℝ) : PowerSeries A :=
  PowerSeries.mk fun k => ∑ w : Fin k → P, wordInt η c a k w t • wordProd T w

/-- The product of the series of the first `m` sides of a polygon. -/
def algPolyProd (η : P → E → E →L[ℂ] ℂ) (T : P → A) (z : ℕ → E) : ℕ → PowerSeries A
  | 0 => 1
  | m + 1 => algPolyProd η T z m *
      algSeries η T (fun t : ℝ => AffineMap.lineMap (z m) (z (m + 1)) t) 0 1

open Classical in
/-- The transport of `∑ η p T p` along a path in `X`: the product of the series of the segments
of a fine subdivision. -/
def algTransport (η : P → E → E →L[ℂ] ℂ) (T : P → A) (X : Set E) (f : ℝ → E) : PowerSeries A :=
  if h : ∃ N, IsFine X f N then algPolyProd η T (sample f h.choose) h.choose else 1

omit [Fintype P] in
/-- The scalar iterated integrals are continuous in the upper limit. -/
lemma continuousOn_wordInt {η : P → E → E →L[ℂ] ℂ} {X : Set E} (hη : ∀ p, ContinuousOn (η p) X)
    {c : ℝ → E} {a b : ℝ} (h : IsCurve c a b) (hcX : MapsTo c (Icc a b) X) (k : ℕ) :
    ∀ w : Fin k → P, ContinuousOn (wordInt η c a k w) (Icc a b) := by
  induction k with
  | zero => exact fun w => continuousOn_const.congr fun t _ => wordInt_zero η c a t w
  | succ k ih =>
    intro w
    have hg := (intervalIntegrable_iff_integrableOn_Icc_of_le h.le).1
      (h.intervalIntegrable_mul (hη (w (Fin.last k))) hcX (ih (Fin.init w)))
    rw [← uIcc_of_le h.le] at hg ⊢
    exact (intervalIntegral.continuousOn_primitive_interval hg).congr
      fun t _ => wordInt_succ η c a t k w

/-- The iterated integrals in a Banach algebra are the sums over words. -/
theorem coef_eq_coeff_algSeries {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
    {η : P → E → E →L[ℂ] ℂ} {X : Set E} (hη : ∀ p, ContinuousOn (η p) X) (T : P → B)
    {c : ℝ → E} {a b : ℝ} (h : IsCurve c a b) (hcX : MapsTo c (Icc a b) X) (k : ℕ) :
    ∀ t ∈ Icc a b, coef (formOf η T) c a k t = PowerSeries.coeff k (algSeries η T c a t) := by
  induction k with
  | zero => exact fun t _ => by simp [algSeries, wordProd]
  | succ k ih =>
    intro t ht
    have ht' := h.mono le_rfl ht.1 ht.2
    have hX := hcX.mono_left (Icc_subset_Icc le_rfl ht.2)
    have hint : ∀ (w : Fin k → P) (p : P), IntervalIntegrable
        (fun s => wordInt η c a k w s * η p (c s) (deriv c s)) volume a t := fun w p =>
      ht'.intervalIntegrable_mul (hη p) hX ((continuousOn_wordInt hη h hcX k w).mono
        (Icc_subset_Icc le_rfl ht.2))
    have hcongr : ∀ s ∈ uIcc a t, coef (formOf η T) c a k s * formOf η T (c s) (deriv c s) =
        ∑ x : P × (Fin k → P), (wordInt η c a k x.2 s * η x.1 (c s) (deriv c s)) •
          (wordProd T x.2 * T x.1) := by
      intro s hs
      rw [uIcc_of_le ht.1] at hs
      rw [ih s ⟨hs.1, hs.2.trans ht.2⟩, algSeries, PowerSeries.coeff_mk, formOf_apply,
        Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun w _ => smul_mul_smul_comm _ _ _ _
    rw [coef_succ, intervalIntegral.integral_congr hcongr, intervalIntegral.integral_finsetSum,
      algSeries, PowerSeries.coeff_mk,
      ← (Fin.snocEquiv fun _ : Fin (k + 1) => P).sum_comp]
    · refine Finset.sum_congr rfl fun x _ => ?_
      rw [intervalIntegral.integral_smul_const, wordInt_succ, wordProd_succ]
      simp [Fin.snocEquiv, Fin.init_snoc]
    · exact fun x _ => ⟨(hint x.2 x.1).1.smul_const _, (hint x.2 x.1).2.smul_const _⟩

section Shift

/-- The span of the products of `k` of the elements `T p`. -/
def wordSpan (T : P → A) (k : ℕ) : Submodule ℂ A :=
  Submodule.span ℂ (range fun w : Fin k → P => wordProd T w)

/-- The space on which the products of at most `m` elements act by shifting the degree. -/
def shiftSpace (T : P → A) (m : ℕ) : Submodule ℂ (Fin (m + 1) → A) :=
  Submodule.pi univ fun k => wordSpan T k

instance (T : P → A) (m : ℕ) : FiniteDimensional ℂ (shiftSpace T m) := by
  have : ∀ k : Fin (m + 1), FiniteDimensional ℂ (wordSpan T k) := fun k =>
    FiniteDimensional.span_of_finite ℂ (finite_range _)
  let f : shiftSpace T m →ₗ[ℂ] ((k : Fin (m + 1)) → wordSpan T k) :=
    LinearMap.pi fun k => ((LinearMap.proj k).comp (shiftSpace T m).subtype).codRestrict _
      fun v => (Submodule.mem_pi.1 v.2) k (mem_univ k)
  exact FiniteDimensional.of_injective f fun v w h => Subtype.ext (funext fun k =>
    congrArg Subtype.val (congrFun h k))

/-- An element of degree `i` multiplies the term of degree `k - i` into degree `k`. -/
def shift (m i : ℕ) (a : A) : (Fin (m + 1) → A) →ₗ[ℂ] (Fin (m + 1) → A) :=
  LinearMap.pi fun k => if i ≤ k.val then
    (LinearMap.mulLeft ℂ a).comp (LinearMap.proj ⟨k.val - i, by omega⟩) else 0

/-- The value of a shift in one degree. -/
lemma shift_apply (m i : ℕ) (a : A) (v : Fin (m + 1) → A) (k : Fin (m + 1)) :
    shift m i a v k = if i ≤ k.val then a * v ⟨k.val - i, by omega⟩ else 0 := by
  simp only [shift, LinearMap.pi_apply]
  split_ifs <;> simp

/-- The degrees of composed shifts add. -/
lemma shift_shift (m i j : ℕ) (a b : A) (v : Fin (m + 1) → A) :
    shift m i a (shift m j b v) = shift m (i + j) (a * b) v := by
  funext k
  simp only [shift_apply]
  split_ifs with h1 h2 h3 <;> try first | omega | simp
  · rw [mul_assoc]
    congr 3
    exact Fin.ext (by simp only; omega)

omit [Fintype P] in
/-- The elements preserve the shift space. -/
lemma shift_mem (T : P → A) (m : ℕ) (p : P) {v : Fin (m + 1) → A} (hv : v ∈ shiftSpace T m) :
    shift m 1 (T p) v ∈ shiftSpace T m := by
  refine Submodule.mem_pi.2 fun k _ => ?_
  rw [shift_apply]
  split_ifs with h
  · obtain ⟨⟨j, hj⟩, rfl⟩ : ∃ k' : Fin m, k'.succ = k := Fin.exists_succ_eq.2 (by
      intro e; simp [e] at h)
    have hv' := (Submodule.mem_pi.1 hv) ⟨j, by omega⟩ (mem_univ _)
    simp only [Fin.val_succ, Nat.add_sub_cancel]
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv'
    · rintro _ ⟨w, rfl⟩
      refine Submodule.subset_span ⟨Fin.cons p w, ?_⟩
      simp [wordProd, List.ofFn_succ]
    · simp
    · intro x y _ _ hx hy
      rw [mul_add]
      exact add_mem hx hy
    · intro r x _ hx
      rw [mul_smul_comm]
      exact Submodule.smul_mem _ r hx
  · exact zero_mem _

/-- The dimension of the shift space. -/
abbrev shiftDim (T : P → A) (m : ℕ) : ℕ :=
  Module.finrank ℂ (shiftSpace T m)

/-- The Banach algebra of operators on the shift space in coordinates. -/
abbrev ShiftOp (T : P → A) (m : ℕ) : Type :=
  (Fin (shiftDim T m) → ℂ) →L[ℂ] (Fin (shiftDim T m) → ℂ)

/-- The coordinates of the shift space. -/
def shiftEquiv (T : P → A) (m : ℕ) : shiftSpace T m ≃ₗ[ℂ] (Fin (shiftDim T m) → ℂ) :=
  (Module.finBasis ℂ (shiftSpace T m)).equivFun

/-- The element `T p` as an operator on the shift space. -/
def shiftGen (T : P → A) (m : ℕ) (p : P) : ShiftOp T m :=
  LinearMap.toContinuousLinearMap ((shiftEquiv T m).conj
    ((shift m 1 (T p)).restrict fun _ hv => shift_mem T m p hv))

/-- The operator `y` acts as the element `a` of degree `i`. -/
def Acts (T : P → A) (m : ℕ) (y : ShiftOp T m) (i : ℕ) (a : A) : Prop :=
  ∀ v : shiftSpace T m,
    ((shiftEquiv T m).symm (y (shiftEquiv T m v)) : Fin (m + 1) → A) = shift m i a v

variable {T : P → A} {m : ℕ}

/-- The generators act as the elements. -/
lemma acts_shiftGen (p : P) : Acts T m (shiftGen T m p) 1 (T p) := fun v => by
  simp [shiftGen, LinearEquiv.conj_apply]

/-- The identity acts as one. -/
lemma acts_one : Acts T m 1 0 1 := fun v => by
  funext k
  simp [shift_apply]

/-- The zero operator acts as zero in every degree. -/
lemma acts_zero (i : ℕ) : Acts T m 0 i 0 := fun v => by
  funext k
  simp [shift_apply]

/-- Composition of operators multiplies the elements. -/
lemma Acts.mul {y y' : ShiftOp T m} {i j : ℕ} {a b : A} (h : Acts T m y i a)
    (h' : Acts T m y' j b) : Acts T m (y * y') (i + j) (a * b) := fun v => by
  have := h ((shiftEquiv T m).symm (y' (shiftEquiv T m v)))
  rw [LinearEquiv.apply_symm_apply, h' v, shift_shift] at this
  exact this

/-- Sums of operators act as sums. -/
lemma Acts.add {y y' : ShiftOp T m} {i : ℕ} {a b : A} (h : Acts T m y i a)
    (h' : Acts T m y' i b) : Acts T m (y + y') i (a + b) := fun v => by
  funext k
  have h1 := congrFun (h v) k
  have h2 := congrFun (h' v) k
  simp only [shift_apply] at h1 h2 ⊢
  simp only [FunLike.coe_add, Pi.add_apply, map_add, Submodule.coe_add, h1, h2, add_mul]
  split_ifs <;> simp

/-- Multiples of operators act as multiples. -/
lemma Acts.smul {y : ShiftOp T m} {i : ℕ} {a : A} (h : Acts T m y i a) (r : ℂ) :
    Acts T m (r • y) i (r • a) := fun v => by
  funext k
  have h1 := congrFun (h v) k
  simp only [shift_apply] at h1 ⊢
  simp only [FunLike.coe_smul, Pi.smul_apply, map_smul, SetLike.val_smul, h1]
  split_ifs <;> simp

/-- Finite sums of operators act as finite sums. -/
lemma Acts.sum {α : Type*} {s : Finset α} {y : α → ShiftOp T m} {i : ℕ} {a : α → A}
    (h : ∀ x ∈ s, Acts T m (y x) i (a x)) : Acts T m (∑ x ∈ s, y x) i (∑ x ∈ s, a x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using acts_zero i
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    exact (h x (Finset.mem_insert_self x s)).add
      (ih fun z hz => h z (Finset.mem_insert_of_mem hz))

/-- Products of operators that act as elements of degree one act as the products. -/
lemma acts_wordProd {Q : Type*} {S : Q → ShiftOp T m} {U : Q → A}
    (hS : ∀ q, Acts T m (S q) 1 (U q)) {k : ℕ} (w : Fin k → Q) :
    Acts T m (wordProd S w) k (wordProd U w) := by
  induction k with
  | zero => simpa [wordProd] using acts_one
  | succ k ih =>
    rw [wordProd_succ, wordProd_succ]
    exact (ih (Fin.init w)).mul (hS _)

/-- An operator that acts as an element of degree at most `m` determines the element. -/
lemma Acts.unique {y : ShiftOp T m} {i : ℕ} (hi : i ≤ m) {a b : A} (h : Acts T m y i a)
    (h' : Acts T m y i b) : a = b := by
  have he : Pi.single (0 : Fin (m + 1)) (1 : A) ∈ shiftSpace T m := by
    refine Submodule.mem_pi.2 fun k _ => ?_
    rcases eq_or_ne k 0 with rfl | hk
    · rw [Pi.single_eq_same]
      exact Submodule.subset_span ⟨Fin.elim0, by simp [wordProd]⟩
    · rw [Pi.single_eq_of_ne hk]
      exact zero_mem _
  have := congrFun ((h ⟨_, he⟩).symm.trans (h' ⟨_, he⟩)) ⟨i, by omega⟩
  simpa [shift_apply, Pi.single_apply, Fin.ext_iff] using this

/-- The series `y` of operators acts as the series `x` up to degree `m`. -/
def ActsSeries (T : P → A) (m : ℕ) (y : PowerSeries (ShiftOp T m)) (x : PowerSeries A) : Prop :=
  ∀ i ≤ m, Acts T m (PowerSeries.coeff i y) i (PowerSeries.coeff i x)

/-- The product of series that act acts as the product. -/
lemma ActsSeries.mul {y y' : PowerSeries (ShiftOp T m)} {x x' : PowerSeries A}
    (h : ActsSeries T m y x) (h' : ActsSeries T m y' x') : ActsSeries T m (y * y') (x * x') := by
  intro i hi
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Acts.sum fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  exact hp ▸ (h p.1 (by omega)).mul (h' p.2 (by omega))

/-- The series one acts as one. -/
lemma actsSeries_one : ActsSeries T m (1 : PowerSeries (ShiftOp T m)) 1 := fun i _ => by
  rw [PowerSeries.coeff_one, PowerSeries.coeff_one]
  split_ifs with h
  · exact h ▸ acts_one
  · exact acts_zero i

/-- A series is determined by the series of operators, up to degree `m`. -/
lemma ActsSeries.unique {y : PowerSeries (ShiftOp T m)} {x x' : PowerSeries A}
    (h : ActsSeries T m y x) (h' : ActsSeries T m y x') {i : ℕ} (hi : i ≤ m) :
    PowerSeries.coeff i x = PowerSeries.coeff i x' :=
  (h i hi).unique hi (h' i hi)

variable {Q : Type*} [Fintype Q] {η : Q → E → E →L[ℂ] ℂ} {X : Set E} {S : Q → ShiftOp T m}
  {U : Q → A}

/-- The series of operators along a curve acts as the series with values in `A`. -/
theorem actsSeries_series (hη : ∀ q, ContinuousOn (η q) X) (hS : ∀ q, Acts T m (S q) 1 (U q))
    {c : ℝ → E} {a b : ℝ} (h : IsCurve c a b) (hcX : MapsTo c (Icc a b) X) :
    ActsSeries T m (series (formOf η S) c a b) (algSeries η U c a b) := by
  intro i _
  rw [coeff_series, coef_eq_coeff_algSeries hη S h hcX i b (right_mem_Icc.2 h.le),
    algSeries, algSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  exact Acts.sum fun w _ => (acts_wordProd hS w).smul _

/-- The product over a fine subdivision acts as the product with values in `A`. -/
theorem actsSeries_polyProd (hη : ∀ q, ContinuousOn (η q) X)
    (hS : ∀ q, Acts T m (S q) 1 (U q)) {f : ℝ → E} {N : ℕ} (hN : IsFine X f N) :
    ∀ i ≤ N, ActsSeries T m (polyProd (formOf η S) (sample f N) i)
      (algPolyProd η U (sample f N) i) := by
  intro i
  induction i with
  | zero => intro; exact actsSeries_one
  | succ i ih =>
    intro hi
    obtain ⟨V, _, hc, hX', hV⟩ := hN.2 i hi
    have hle : (i : ℝ) / N ≤ ((i + 1 : ℕ) : ℝ) / N := by gcongr; simp
    exact (ih (Nat.le_of_succ_le hi)).mul (actsSeries_series hη hS (isCurve_lineMap _ _)
      fun t ht => hX' (hc.lineMap_mem (hV (left_mem_Icc.2 hle)) (hV (right_mem_Icc.2 hle)) ht))

end Shift

section

variable {η : P → E → E →L[ℂ] ℂ} {T : P → A} {X : Set E}

/-- The scalar forms are differentiable and closed on `X` and the values of `∑ η p T p` at each
point commute. -/
structure IsAlgFlat (η : P → E → E →L[ℂ] ℂ) (T : P → A) (X : Set E) : Prop where
  differentiableOn : ∀ p, DifferentiableOn ℝ (η p) X
  closed : ∀ p, ∀ x ∈ X, ∀ u v, fderiv ℝ (η p) x u v = fderiv ℝ (η p) x v u
  comm : ∀ x ∈ X, ∀ u v, Commute (∑ p, η p x u • T p) (∑ p, η p x v • T p)

/-- The forms are continuous. -/
lemma IsAlgFlat.continuousOn (h : IsAlgFlat η T X) (p : P) : ContinuousOn (η p) X :=
  (h.differentiableOn p).continuousOn

/-- A form `∑ η p T p` in a Banach algebra is flat if the scalar forms are differentiable and
closed and its values at each point commute. -/
theorem isFlat_formOf {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] {S : P → B}
    (hX : IsOpen X) (hd : ∀ p, DifferentiableOn ℝ (η p) X)
    (hc : ∀ p, ∀ x ∈ X, ∀ u v, fderiv ℝ (η p) x u v = fderiv ℝ (η p) x v u)
    (hm : ∀ x ∈ X, ∀ u v, Commute (formOf η S x u) (formOf η S x v)) :
    IsFlat (formOf η S) X := by
  let L : P → (E →L[ℂ] ℂ) →L[ℝ] (E →L[ℂ] B) := fun p =>
    ((ContinuousLinearMap.smulRightL ℂ E B).flip (S p)).restrictScalars ℝ
  have hL : ∀ x ∈ X, HasFDerivAt (formOf η S) (∑ p, (L p) ∘L fderiv ℝ (η p) x) x := by
    intro x hx
    have h1 : ∀ p ∈ (Finset.univ : Finset P),
        HasFDerivAt (fun z => L p (η p z)) ((L p) ∘L fderiv ℝ (η p) x) x := fun p _ =>
      HasFDerivAt.comp (g := L p) x (L p).hasFDerivAt
        ((hd p x hx).differentiableAt (hX.mem_nhds hx)).hasFDerivAt
    exact HasFDerivAt.fun_sum h1
  refine ⟨fun x hx => (hL x hx).differentiableAt.differentiableWithinAt, fun x hx u v => ?_,
    fun x hx u v => (hm x hx u v).eq⟩
  rw [(hL x hx).fderiv]
  simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply]
  exact Finset.sum_congr rfl fun p _ => congrArg (· • S p) (hc p x hx u v)

/-- The form with values in the operators on a shift space is flat. -/
theorem IsAlgFlat.isFlat (h : IsAlgFlat η T X) (hX : IsOpen X) (m : ℕ) :
    IsFlat (formOf η (shiftGen T m)) X := by
  refine isFlat_formOf hX h.differentiableOn h.closed fun x hx u v => ?_
  have hu : ∀ w, Acts T m (formOf η (shiftGen T m) x w) 1 (∑ p, η p x w • T p) := fun w => by
    rw [formOf_apply]
    exact Acts.sum fun p _ => (acts_shiftGen p).smul _
  refine ContinuousLinearMap.ext fun z => (shiftEquiv T m).symm.injective (Subtype.ext ?_)
  obtain ⟨z, rfl⟩ := (shiftEquiv T m).surjective z
  rw [(hu u).mul (hu v) z, (hu v).mul (hu u) z, (h.comm x hx u v).eq]

/-- Products over fine subdivisions agree if the transports of operators agree. -/
lemma IsAlgFlat.coeff_algPolyProd_eq (h : IsAlgFlat η T X) (hX : IsOpen X) {f g : ℝ → E}
    {N M : ℕ} (hf : IsFine X f N) (hg : IsFine X g M) (k : ℕ)
    (he : transport (formOf η (shiftGen T k)) X f = transport (formOf η (shiftGen T k)) X g) :
    PowerSeries.coeff k (algPolyProd η T (sample f N) N) =
      PowerSeries.coeff k (algPolyProd η T (sample g M) M) := by
  have hf' := actsSeries_polyProd (T := T) (m := k) h.continuousOn acts_shiftGen hf N le_rfl
  have hg' := actsSeries_polyProd (T := T) (m := k) h.continuousOn acts_shiftGen hg M le_rfl
  rw [transport_eq_polyProd (h.isFlat hX k) hf, transport_eq_polyProd (h.isFlat hX k) hg] at he
  exact hf'.unique (he ▸ hg') le_rfl

/-- The transport is the product over any fine subdivision. -/
theorem IsAlgFlat.algTransport_eq_algPolyProd (h : IsAlgFlat η T X) (hX : IsOpen X) {f : ℝ → E}
    {N : ℕ} (hN : IsFine X f N) :
    algTransport η T X f = algPolyProd η T (sample f N) N := by
  have hex : ∃ N, IsFine X f N := ⟨N, hN⟩
  rw [algTransport, dif_pos hex]
  exact PowerSeries.ext fun k => h.coeff_algPolyProd_eq hX hex.choose_spec hN k rfl

/-- The transport of operators acts as the transport with values in `A`. -/
theorem IsAlgFlat.actsSeries_transport (h : IsAlgFlat η T X) (hX : IsOpen X) {f : ℝ → E}
    (hf : ContinuousOn f (Icc 0 1)) (hfX : MapsTo f (Icc 0 1) X) (m : ℕ) :
    ActsSeries T m (transport (formOf η (shiftGen T m)) X f) (algTransport η T X f) := by
  obtain ⟨N, hN⟩ := exists_isFine hX hf hfX
  rw [transport_eq_polyProd (h.isFlat hX m) hN, h.algTransport_eq_algPolyProd hX hN]
  exact actsSeries_polyProd h.continuousOn acts_shiftGen hN N le_rfl

/-- **Homotopy invariance** of the transport with values in an algebra. -/
theorem IsAlgFlat.algTransport_eq_of_homotopy (h : IsAlgFlat η T X) (hX : IsOpen X)
    {H : ℝ × ℝ → E} (hH : ContinuousOn H (Icc 0 1 ×ˢ Icc 0 1))
    (hHX : MapsTo H (Icc 0 1 ×ˢ Icc 0 1) X) (h0 : ∀ s ∈ Icc (0 : ℝ) 1, H (s, 0) = H (0, 0))
    (h1 : ∀ s ∈ Icc (0 : ℝ) 1, H (s, 1) = H (0, 1)) :
    algTransport η T X (fun t => H (0, t)) = algTransport η T X fun t => H (1, t) := by
  have hrow : ∀ s ∈ Icc (0 : ℝ) 1, ∃ N, IsFine X (fun t => H (s, t)) N := fun s hs =>
    exists_isFine hX (hH.comp (by fun_prop) fun t ht => ⟨hs, ht⟩) fun t ht => hHX ⟨hs, ht⟩
  obtain ⟨N, hN⟩ := hrow 0 (left_mem_Icc.2 zero_le_one)
  obtain ⟨M, hM⟩ := hrow 1 (right_mem_Icc.2 zero_le_one)
  rw [h.algTransport_eq_algPolyProd hX hN, h.algTransport_eq_algPolyProd hX hM]
  exact PowerSeries.ext fun k => h.coeff_algPolyProd_eq hX hN hM k
    (transport_eq_of_homotopy (h.isFlat hX k) hX hH hHX h0 h1)

/-- The transport along a path followed by a path is the product. -/
theorem IsAlgFlat.algTransport_eq_mul (h : IsAlgFlat η T X) (hX : IsOpen X) {f g k : ℝ → E}
    (hf : ContinuousOn f (Icc 0 1)) (hfX : MapsTo f (Icc 0 1) X)
    (hg : ContinuousOn g (Icc 0 1)) (hgX : MapsTo g (Icc 0 1) X)
    (hk : ContinuousOn k (Icc 0 1)) (hkX : MapsTo k (Icc 0 1) X)
    (hkf : ∀ t ∈ Icc (0 : ℝ) 1, k (t / 2) = f t)
    (hkg : ∀ t ∈ Icc (0 : ℝ) 1, k ((1 + t) / 2) = g t) :
    algTransport η T X k = algTransport η T X f * algTransport η T X g := by
  refine PowerSeries.ext fun m => ActsSeries.unique (m := m) (h.actsSeries_transport hX hk hkX m)
    ?_ le_rfl
  rw [transport_eq_mul (h.isFlat hX m) hX hf hfX hg hgX hkf hkg]
  exact (h.actsSeries_transport hX hf hfX m).mul (h.actsSeries_transport hX hg hgX m)

/-- A constant path has transport one. -/
theorem IsAlgFlat.algTransport_const (h : IsAlgFlat η T X) (hX : IsOpen X) {x : E} (hx : x ∈ X) :
    algTransport η T X (fun _ : ℝ => x) = 1 := by
  refine PowerSeries.ext fun m => ActsSeries.unique (m := m)
    (h.actsSeries_transport hX (continuousOn_const (c := x)) (fun _ _ => hx) m) ?_ le_rfl
  rw [transport_const (h.isFlat hX m) hX hx]
  exact actsSeries_one

/-- Along a piecewise smooth path the transport is the series of the iterated integrals. -/
theorem IsAlgFlat.algTransport_eq_algSeries (h : IsAlgFlat η T X) (hX : IsOpen X) {c : ℝ → E}
    (hc : IsCurve c 0 1) (hcX : MapsTo c (Icc 0 1) X) :
    algTransport η T X c = algSeries η T c 0 1 := by
  refine PowerSeries.ext fun m => ActsSeries.unique (m := m)
    (h.actsSeries_transport hX hc.continuousOn hcX m) ?_ le_rfl
  rw [hc.transport_eq_series (h.isFlat hX m) hX hcX]
  exact actsSeries_series h.continuousOn acts_shiftGen hc hcX

/-- The constant term of the transport is one. -/
theorem constantCoeff_algTransport (η : P → E → E →L[ℂ] ℂ) (T : P → A) (X : Set E)
    (f : ℝ → E) : PowerSeries.coeff 0 (algTransport η T X f) = 1 := by
  have key : ∀ (z : ℕ → E) (i : ℕ), PowerSeries.coeff 0 (algPolyProd η T z i) = 1 := by
    intro z i
    induction i with
    | zero => simp [algPolyProd]
    | succ i ih =>
      rw [algPolyProd, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
        ih, algSeries, PowerSeries.coeff_mk]
      simp [wordProd]
  rw [algTransport]
  split_ifs
  · exact key _ _
  · simp

end

end FlatTransport

end
