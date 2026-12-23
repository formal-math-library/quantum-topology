/-
Gaussian averages over two orthogonal families of lines.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ConstantCoefficient
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Composition

/-!
# Iterated Gaussian averages

For a quadratic form on two orthogonal families of lines the Gaussian average over both is the
average over the second family of the average over the first, with `ħ` formal: the two contractions
commute, and the exponential of their sum is the product of the exponentials.

## Main definitions

* `QuantisationTheory.BVBFV.joinLines`: both families of lines in one.
* `QuantisationTheory.BVBFV.matrixContraction`: the contraction of a family of vectors.

## Main results

* `QuantisationTheory.BVBFV.isSeriesExpectation_of_joinLines`: **iterated averages.**

This file contains lemmas and auxiliary definitions only.
-/

open BVBFV Matrix

noncomputable section

namespace QuantisationTheory.BVBFV

variable {m m' k K N : ℕ} {de : Fin m → ℤ} {de' : Fin m' → ℤ} {G H W : GradedSpace.{0}}

section Contractions

/-- Two vectors in front of the list. -/
def prependPair (x y : W.Point) : Module.End StateRing (formalFunctionals W StateRing) where
  toFun X := ⟨insertion y (insertion x X.1), insertion_mem (insertion_mem X.2 _) _⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The contraction of a family of vectors with a matrix. -/
def matrixContraction (a : Fin k → W.Point) (c : Matrix (Fin k) (Fin k) ℝ) :
    Module.End StateRing (formalFunctionals W StateRing) :=
  ∑ r, ∑ s, algebraMap ℝ StateRing (c r s) • prependPair (a r) (a s)

theorem matrixContraction_apply (a : Fin k → W.Point) (c : Matrix (Fin k) (Fin k) ℝ)
    (X : formalFunctionals W StateRing) (l : List W.Point) :
    (matrixContraction a c X).1 l =
      ∑ r, ∑ s, algebraMap ℝ StateRing (c r s) * X.1 (a r :: a s :: l) := by
  simp only [matrixContraction, LinearMap.sum_apply, AddSubmonoidClass.coe_finsetSum,
    Finset.sum_apply]
  rfl

/-- Two vectors of total degree zero in front commute with one more. -/
theorem insertion_insertion_insertion {X : List W.Point → StateRing}
    (hX : X ∈ formalFunctionals W StateRing) {x y : W.Point}
    (h : W.degree x.1 + W.degree y.1 = 0) (z : W.Point) :
    insertion y (insertion x (insertion z X)) = insertion z (insertion y (insertion x X)) := by
  funext l
  show X (z :: x :: y :: l) = X (x :: y :: z :: l)
  rw [show X (z :: x :: y :: l) = koszulSign StateRing (W.degree z.1) (W.degree x.1) *
      X (x :: z :: y :: l) from hX.2.2 [] (y :: l) z x,
    show X (x :: z :: y :: l) = koszulSign StateRing (W.degree z.1) (W.degree y.1) *
      X (x :: y :: z :: l) from hX.2.2 [x] l z y,
    ← mul_assoc, ← koszulSign_add_right, h, koszulSign_zero_right, one_mul]

/-- A contraction of degree zero commutes with every contraction. -/
theorem commute_matrixContraction {a : Fin k → W.Point} {c : Matrix (Fin k) (Fin k) ℝ}
    (h : ∀ r s, c r s ≠ 0 → W.degree (a r).1 + W.degree (a s).1 = 0) {k' : ℕ}
    (a' : Fin k' → W.Point) (c' : Matrix (Fin k') (Fin k') ℝ) :
    Commute (matrixContraction a c) (matrixContraction a' c') := by
  refine Commute.sum_left _ _ _ fun r _ => Commute.sum_left _ _ _ fun s _ =>
    Commute.sum_right _ _ _ fun r' _ => Commute.sum_right _ _ _ fun s' _ => ?_
  by_cases hc : c r s = 0
  · rw [hc, map_zero, zero_smul]
    exact Commute.zero_left _
  refine (Commute.smul_right ?_ _).smul_left _
  refine LinearMap.ext fun X => Subtype.ext ?_
  show insertion (a s) (insertion (a r) (insertion (a' s') (insertion (a' r') X.1))) =
    insertion (a' s') (insertion (a' r') (insertion (a s) (insertion (a r) X.1)))
  rw [insertion_insertion_insertion (insertion_mem X.2 _) (h r s hc),
    insertion_insertion_insertion X.2 (h r s hc)]

/-- The contractions of a functional on parameters and lines that comes from a larger space. -/
theorem iterate_seriesContraction_map {q : Matrix (Fin m) (Fin m) ℝ}
    (J : (H.prod (lineSpace de)).Point → W.Point) (X : formalFunctionals W StateRing) (i : ℕ) :
    (seriesContraction de q H)^[i] (fun l => X.1 (l.map J)) =
      fun l => ((matrixContraction (fun r => J (unitLine de H r)) q⁻¹ ^ i) X).1 (l.map J) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih]
    funext l
    rw [pow_succ', Module.End.mul_apply, matrixContraction_apply]
    simp only [seriesContraction, Algebra.smul_def, List.map_cons]

/-- Coefficients of an exponential. -/
theorem choose_mul_wickCoefficient (i j : ℕ) :
    ((i + j).choose i : StateRing) * wickCoefficient (i + j) =
      wickCoefficient i * wickCoefficient j := by
  have h : ((i + j).choose i : StateRing) = constantCoefficient ((i + j).choose i : ℂ) 0 := by
    simp [constantCoefficient, hbarMonomial]
  rw [h, wickCoefficient, wickCoefficient, wickCoefficient, constantCoefficient_mul,
    constantCoefficient_mul, zero_add, Nat.cast_add]
  refine congrArg (constantCoefficient · _) ?_
  have hc := congrArg (Nat.cast (R := ℂ)) (Nat.add_choose_mul_factorial_mul_factorial i j)
  push_cast at hc
  have hi := Nat.cast_ne_zero (R := ℂ).2 i.factorial_ne_zero
  have hj := Nat.cast_ne_zero (R := ℂ).2 j.factorial_ne_zero
  have hij := Nat.cast_ne_zero (R := ℂ).2 (i + j).factorial_ne_zero
  rw [← Nat.choose_symm_add] at hc
  field_simp
  rw [← hc, pow_add]
  ring

/-- The truncated exponentials of commuting elements: that of the sum, and terms of high order. -/
theorem sum_wickCoefficient_mul {A : Type*} [Ring A] [Algebra StateRing A] {S T : A}
    (h : Commute S T) (N : ℕ) : (∑ i ∈ Finset.range N, wickCoefficient i • S ^ i) *
      (∑ i ∈ Finset.range N, wickCoefficient i • T ^ i) =
      ∑ i ∈ Finset.range N, wickCoefficient i • (S + T) ^ i +
        ∑ x ∈ (Finset.range N ×ˢ Finset.range N).filter fun x => ¬x.1 + x.2 < N,
          (wickCoefficient x.1 * wickCoefficient x.2) • (S ^ x.1 * T ^ x.2) := by
  have hexp : ∑ p ∈ Finset.range N, wickCoefficient p • (S + T) ^ p =
      ∑ x ∈ (Finset.range N ×ˢ Finset.range N).filter fun x => x.1 + x.2 < N,
        (wickCoefficient x.1 * wickCoefficient x.2) • (S ^ x.1 * T ^ x.2) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : ℕ × ℕ => x.1 + x.2)
      (t := Finset.range N) fun x hx => Finset.mem_range.2 (Finset.mem_filter.1 hx).2]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp' := Finset.mem_range.1 hp
    rw [h.add_pow', Finset.smul_sum]
    refine Finset.sum_congr (Finset.ext fun x => ?_) fun x hx => ?_
    · simp only [Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_filter, Finset.mem_product,
        Finset.mem_range]
      omega
    · obtain rfl := (Finset.mem_filter.1 hx).2
      rw [← Nat.cast_smul_eq_nsmul StateRing, smul_smul, mul_comm, choose_mul_wickCoefficient]
  rw [hexp, Finset.sum_filter_add_sum_filter_not, Finset.sum_mul_sum, Finset.sum_product]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => smul_mul_smul_comm _ _ _ _

/-- The truncated exponentials of two commuting endomorphisms, one after the other. -/
theorem coeff_sum_wickCoefficient_add {S T : Module.End StateRing (formalFunctionals W StateRing)}
    (h : Commute S T) {X : formalFunctionals W StateRing} {p : List W.Point}
    (hN : ∀ i j, N ≤ i + j → PowerSeries.coeff K (((S ^ i) ((T ^ j) X)).1 p) = 0) :
    PowerSeries.coeff K (((∑ i ∈ Finset.range N, wickCoefficient i • S ^ i)
        ((∑ i ∈ Finset.range N, wickCoefficient i • T ^ i) X)).1 p) =
      PowerSeries.coeff K (((∑ i ∈ Finset.range N, wickCoefficient i • (S + T) ^ i) X).1 p) := by
  refine (congrArg (fun Y : formalFunctionals W StateRing => PowerSeries.coeff K (Y.1 p))
    (LinearMap.congr_fun (sum_wickCoefficient_mul
      (A := Module.End StateRing (formalFunctionals W StateRing)) h N) X)).trans ?_
  rw [LinearMap.add_apply, Submodule.coe_add, Pi.add_apply, map_add, add_eq_left,
    LinearMap.sum_apply, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, map_sum]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [wickCoefficient, wickCoefficient, constantCoefficient_mul]
  exact (PowerSeries.coeff_C_mul _ _ _).trans
    (mul_eq_zero_of_right _ (hN x.1 x.2 (not_lt.1 (Finset.mem_filter.1 hx).2)))

/-- The first terms of the average of a functional that comes from a larger space. -/
theorem truncatedExpectation_map {q : Matrix (Fin m) (Fin m) ℝ}
    (J : (H.prod (lineSpace de)).Point → W.Point) (X : formalFunctionals W StateRing) (N : ℕ)
    (l : List H.Point) : truncatedExpectation de q H N (fun l => X.1 (l.map J)) l =
      ((∑ j ∈ Finset.range N, wickCoefficient j •
        matrixContraction (fun r => J (unitLine de H r)) q⁻¹ ^ j) X).1
        (l.map fun x => J (parameter de H x)) := by
  simp only [truncatedExpectation, iterate_seriesContraction_map, LinearMap.sum_apply,
    AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, List.map_map]
  rfl

/-- A contraction takes away two lines. -/
theorem coeff_matrixContraction_pow_eq_zero {b : Fin k → W.Point}
    {X : formalFunctionals W StateRing} {l : List W.Point}
    (h : ∀ t : List (Fin k), N ≤ t.length → PowerSeries.coeff K (X.1 (t.map b ++ l)) = 0)
    {k' : ℕ} (a : Fin k' → Fin k) (c : Matrix (Fin k') (Fin k') ℝ) (i : ℕ) {t : List (Fin k)}
    (ht : N ≤ t.length + 2 * i) :
    PowerSeries.coeff K
      (((matrixContraction (fun r => b (a r)) c ^ i) X).1 (t.map b ++ l)) = 0 := by
  induction i generalizing t with
  | zero => exact h t ht
  | succ i ih =>
    rw [pow_succ', Module.End.mul_apply, matrixContraction_apply]
    simp only [map_sum, PowerSeries.algebraMap_apply, PowerSeries.coeff_C_mul]
    exact Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ =>
      mul_eq_zero_of_right _ (ih (t := a r :: a s :: t) (by simp only [List.length_cons]; omega))

/-- Contractions at one order use the functional at this order, with lines in front. -/
theorem coeff_iterate_seriesContraction_congr {q : Matrix (Fin m) (Fin m) ℝ}
    {X Y : List (H.prod (lineSpace de)).Point → StateRing} {l : List (H.prod (lineSpace de)).Point}
    (h : ∀ t : List (Fin m), PowerSeries.coeff K (X (t.map (unitLine de H) ++ l)) =
      PowerSeries.coeff K (Y (t.map (unitLine de H) ++ l))) (j : ℕ) (t : List (Fin m)) :
    PowerSeries.coeff K ((seriesContraction de q H)^[j] X (t.map (unitLine de H) ++ l)) =
      PowerSeries.coeff K ((seriesContraction de q H)^[j] Y (t.map (unitLine de H) ++ l)) := by
  induction j generalizing t with
  | zero => exact h t
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    simp only [seriesContraction, map_sum, Algebra.smul_def, PowerSeries.algebraMap_apply,
      PowerSeries.coeff_C_mul]
    exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ =>
      congrArg _ (ih (r :: s :: t))

/-- A Gaussian average at one order, when only the first contractions count. -/
theorem finsum_wick_eq_truncatedExpectation {q : Matrix (Fin m) (Fin m) ℝ}
    {X : List (H.prod (lineSpace de)).Point → StateRing} {l : List H.Point}
    (h : ∀ i, N ≤ i → PowerSeries.coeff K
      ((seriesContraction de q H)^[i] X (l.map (parameter de H))) = 0) :
    ∑ᶠ j : ℕ, hbarMonomial ((Complex.I / 2) ^ j / (j.factorial : ℂ)) j * PowerSeries.coeff K
        ((seriesContraction de q H)^[j] X (l.map fun x => ⟨Sum.inl x.1, x.2⟩)) =
      PowerSeries.coeff K (truncatedExpectation de q H N X l) := by
  rw [finsum_eq_finsetSum_of_support_subset _ (s := Finset.range N) fun j hj => ?_,
    truncatedExpectation, map_sum]
  · exact Finset.sum_congr rfl fun j _ => (PowerSeries.coeff_C_mul _ _ _).symm
  · exact Finset.mem_coe.2 (Finset.mem_range.2 (lt_of_not_ge fun hN =>
      hj (mul_eq_zero_of_right _ (h j hN))))

/-- The first terms of an average at one order use the functional at this order. -/
theorem coeff_truncatedExpectation_congr {q : Matrix (Fin m) (Fin m) ℝ}
    {X Y : List (H.prod (lineSpace de)).Point → StateRing} {l : List H.Point}
    (h : ∀ t : List (Fin m),
      PowerSeries.coeff K (X (t.map (unitLine de H) ++ l.map (parameter de H))) =
        PowerSeries.coeff K (Y (t.map (unitLine de H) ++ l.map (parameter de H)))) (N : ℕ) :
    PowerSeries.coeff K (truncatedExpectation de q H N X l) =
      PowerSeries.coeff K (truncatedExpectation de q H N Y l) := by
  simp only [truncatedExpectation, map_sum, wickCoefficient, constantCoefficient,
    PowerSeries.coeff_C_mul]
  exact Finset.sum_congr rfl fun j _ =>
    congrArg _ (coeff_iterate_seriesContraction_congr h j [])

/-- A Gaussian average at one order, of a functional that at this order comes from a larger
space. -/
theorem coeff_eq_sum_matrixContraction {q : Matrix (Fin m) (Fin m) ℝ}
    {Φ : List (H.prod (lineSpace de)).Point → StateRing} {Ψ : List H.Point → StateRing}
    (h : IsSeriesExpectation de q H Φ Ψ) (J : (H.prod (lineSpace de)).Point → W.Point)
    (Y : formalFunctionals W StateRing) {l : List H.Point}
    (hΦ : ∀ t : List (Fin m),
      PowerSeries.coeff K (Φ (t.map (unitLine de H) ++ l.map (parameter de H))) =
        PowerSeries.coeff K (Y.1 ((t.map (unitLine de H) ++ l.map (parameter de H)).map J)))
    (hN : ∀ i, N ≤ i → PowerSeries.coeff K
      (((matrixContraction (fun r => J (unitLine de H r)) q⁻¹ ^ i) Y).1
        (l.map fun x => J (parameter de H x))) = 0) :
    PowerSeries.coeff K (Ψ l) = PowerSeries.coeff K
      (((∑ i ∈ Finset.range N, wickCoefficient i •
        matrixContraction (fun r => J (unitLine de H r)) q⁻¹ ^ i) Y).1
        (l.map fun x => J (parameter de H x))) := by
  rw [(h l K).2, finsum_wick_eq_truncatedExpectation (N := N) fun i hi => ?_,
    coeff_truncatedExpectation_congr (Y := fun k => Y.1 (k.map J)) hΦ,
    truncatedExpectation_map J Y]
  refine (coeff_iterate_seriesContraction_congr (Y := fun k => Y.1 (k.map J)) hΦ i []).trans ?_
  rw [iterate_seriesContraction_map J Y i]
  refine Eq.trans ?_ (hN i hi)
  exact congrArg (fun k => PowerSeries.coeff K
    (((matrixContraction (fun r => J (unitLine de H r)) q⁻¹ ^ i) Y).1 k)) List.map_map

end Contractions

/-- A point of the parameters and two families of lines, with both families in one. -/
def joinLines (de : Fin m → ℤ) (de' : Fin m' → ℤ) :
    ((G.prod (lineSpace de')).prod (lineSpace de)).Point →
      (G.prod (lineSpace (compositeDegree de de'))).Point
  | ⟨Sum.inl (Sum.inl i), x⟩ => ⟨Sum.inl i, x⟩
  | ⟨Sum.inl (Sum.inr s), t⟩ => ⟨Sum.inr (finSumFinEquiv (Sum.inr s)), t⟩
  | ⟨Sum.inr r, t⟩ => ⟨Sum.inr (finSumFinEquiv (Sum.inl r)), t⟩

variable {q : Matrix (Fin m) (Fin m) ℝ} {q' : Matrix (Fin m') (Fin m') ℝ}
  {Q : Matrix (Fin (m + m')) (Fin (m + m')) ℝ}

/-- The contraction of two orthogonal families of vectors. -/
theorem matrixContraction_fromBlocks
    (hQ : Q.submatrix finSumFinEquiv finSumFinEquiv = fromBlocks q 0 0 q') (hdet : q.det ≠ 0)
    (hdet' : q'.det ≠ 0) (a : Fin (m + m') → W.Point) :
    matrixContraction a Q⁻¹ = matrixContraction (fun r => a (finSumFinEquiv (Sum.inr r))) q'⁻¹ +
      matrixContraction (fun r => a (finSumFinEquiv (Sum.inl r))) q⁻¹ := by
  have hinv : Q⁻¹.submatrix finSumFinEquiv finSumFinEquiv = fromBlocks q⁻¹ 0 0 q'⁻¹ := by
    rw [← Matrix.inv_submatrix_equiv, hQ, Matrix.inv_fromBlocks_zero₂₁_of_isUnit_iff _ _ _
      (iff_of_true ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hdet))
        ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hdet')))]
    simp
  have hval : ∀ r s, Q⁻¹ (finSumFinEquiv r) (finSumFinEquiv s) = fromBlocks q⁻¹ 0 0 q'⁻¹ r s :=
    fun r s => congrFun (congrFun hinv r) s
  simp only [matrixContraction]
  rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type, add_comm]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun r _ => ?_) (Finset.sum_congr rfl fun r _ => ?_)
  all_goals
    rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
    simp only [hval, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, Matrix.zero_apply, map_zero, zero_smul, Finset.sum_const_zero, zero_add,
      add_zero]

/-- **Iterated averages.** The Gaussian average over two orthogonal families of lines is the average
over the second of the average over the first. -/
theorem isSeriesExpectation_of_joinLines
    {g : List (G.prod (lineSpace (compositeDegree de de'))).Point → StateRing}
    {Φ : List (G.prod (lineSpace de')).Point → StateRing} {Ψ : List G.Point → StateRing}
    (hQ : Q.submatrix finSumFinEquiv finSumFinEquiv = fromBlocks q 0 0 q') (hdet : q.det ≠ 0)
    (hdet' : q'.det ≠ 0) (hq : ∀ r s, de r + de s ≠ 0 → q r s = 0)
    (hg : g ∈ formalFunctionals (G.prod (lineSpace (compositeDegree de de'))) StateRing)
    (hb : ∀ (l : List G.Point) (K : ℕ), ∃ B, ∀ t : List (Fin (m + m')), B < t.length →
      PowerSeries.coeff K (g (t.map (unitLine _ G) ++ l.map (parameter _ G))) = 0)
    (h : IsSeriesExpectation de q (G.prod (lineSpace de'))
      (fun l => g (l.map (joinLines de de'))) Φ)
    (h' : IsSeriesExpectation de' q' G Φ Ψ) :
    IsSeriesExpectation (compositeDegree de de') Q G g Ψ := by
  intro l K
  obtain ⟨B, hB⟩ := hb l K
  let b := unitLine (compositeDegree de de') G
  let p := l.map (parameter (compositeDegree de de') G)
  let X : formalFunctionals (G.prod (lineSpace (compositeDegree de de'))) StateRing := ⟨g, hg⟩
  let J : (G.prod (lineSpace de')).Point → (G.prod (lineSpace (compositeDegree de de'))).Point :=
    fun x => joinLines de de' (parameter de _ x)
  let C := matrixContraction (fun r => b (finSumFinEquiv (Sum.inl r))) q⁻¹
  let C' := matrixContraction (fun r => b (finSumFinEquiv (Sum.inr r))) q'⁻¹
  have hC : ∀ i (t : List (Fin (m + m'))), B + 1 ≤ t.length + 2 * i →
      PowerSeries.coeff K (((C ^ i) X).1 (t.map b ++ p)) = 0 := fun i t =>
    coeff_matrixContraction_pow_eq_zero (X := X) hB _ _ i
  have hC' : ∀ i j, B + 1 ≤ i + j →
      PowerSeries.coeff K (((C' ^ i) ((C ^ j) X)).1 p) = 0 := fun i j hij =>
    coeff_matrixContraction_pow_eq_zero (N := B + 1 - 2 * j) (X := (C ^ j) X) (b := b)
      (fun t ht => hC j t (by omega)) _ _ i (t := []) (by simp only [List.length_nil]; omega)
  have hk : ∀ t : List (Fin m'), (t.map (unitLine de' G) ++ l.map (parameter de' G)).map J =
      (t.map fun s => finSumFinEquiv (Sum.inr s)).map b ++ p := fun t => by
    simp only [List.map_append, List.map_map]
    rfl
  have hΦ : ∀ t : List (Fin m'),
      PowerSeries.coeff K (Φ (t.map (unitLine de' G) ++ l.map (parameter de' G))) =
        PowerSeries.coeff K (((∑ i ∈ Finset.range (B + 1), wickCoefficient i • C ^ i) X).1
          ((t.map (unitLine de' G) ++ l.map (parameter de' G)).map J)) := fun t =>
    coeff_eq_sum_matrixContraction h (joinLines de de') X (fun _ => rfl) fun i hi =>
      (congrArg (fun k => PowerSeries.coeff K (((C ^ i) X).1 k)) (hk t)).trans (hC i _ (by omega))
  have hE : ∀ i, B + 1 ≤ i → PowerSeries.coeff K
      (((C' ^ i) ((∑ j ∈ Finset.range (B + 1), wickCoefficient j • C ^ j) X)).1 p) = 0 :=
    fun i hi => by
      simp only [LinearMap.sum_apply, map_sum, LinearMap.smul_apply, map_smul,
        AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
      exact Finset.sum_eq_zero fun j _ =>
        (PowerSeries.coeff_C_mul _ _ _).trans (mul_eq_zero_of_right _ (hC' i j (by omega)))
  have hΨ := coeff_eq_sum_matrixContraction h' J _ hΦ hE
  have hdeg : ∀ r s, q⁻¹ r s ≠ 0 → de r + de s = 0 := fun r s =>
    degree_add_eq_zero_of_inv_ne_zero hdet fun a b hab => by_contra fun h' => hab (hq a b h')
  have hcomm : Commute C' C := (commute_matrixContraction (fun r s hrs => by
    have := hdeg r s hrs
    simpa [b, unitLine, compositeDegree, GradedSpace.prod, lineSpace] using this) _ _).symm
  have hQ' : matrixContraction b Q⁻¹ = C' + C := matrixContraction_fromBlocks hQ hdet hdet' b
  have hD : ∀ i, (seriesContraction (compositeDegree de de') Q G)^[i] g p =
      ((matrixContraction b Q⁻¹ ^ i) X).1 p := fun i => by
    simpa using congrFun (iterate_seriesContraction_map (q := Q) id X i) p
  have hN : ∀ i, B + 1 ≤ i →
      PowerSeries.coeff K ((seriesContraction (compositeDegree de de') Q G)^[i] g p) = 0 :=
    fun i hi => (congrArg _ (hD i)).trans (coeff_matrixContraction_pow_eq_zero (X := X) hB id _ i
      (t := []) (by simp only [List.length_nil]; omega))
  refine ⟨(Set.finite_lt_nat (B + 1)).subset fun i hi => lt_of_not_ge fun h => hi (hN i h), ?_⟩
  rw [finsum_wick_eq_truncatedExpectation hN]
  refine hΨ.trans ((coeff_sum_wickCoefficient_add hcomm hC').trans (congrArg _ ?_))
  rw [← hQ', truncatedExpectation, LinearMap.sum_apply, AddSubmonoidClass.coe_finsetSum,
    Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.smul_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, ← hD i]

end QuantisationTheory.BVBFV
