import Canon.Algebra.Lie.BakerCampbellHausdorff
import Canon.Lemmas.KashiwaraVergne.AssExtend
import Canon.Lemmas.KashiwaraVergne.FreeLie
import Canon.Lemmas.RingTheory.GradedCompletion
import Canon.Lemmas.RingTheory.GradedCompletionLogExp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for noncommutative formal series

A series in `KV.Ass K X` is the same thing as its family of coefficients on words, any family
being allowed when there are finitely many letters, and the product is the concatenation
product of such families. In two variables the generators do not commute, and in one variable
`1 - x` has the geometric series as its inverse and the exponential of `x` is the series
`∑ x ^ k / k!`; in two variables `log (e ^ x e ^ y)` begins with `x + y + [x, y] / 2`. Every
series decomposes uniquely as a constant plus series times the generators, and the generators
generate freely: a continuous algebra map is determined by arbitrary values without constant
term on them. The algebra is the completion of the free algebra in which the
Baker–Campbell–Hausdorff formula holds.
-/

namespace KV.Ass.Sanity

open Finset

/-! ### Coefficients of the generators and of their products -/

/-- The generator `x` is the one-letter word `x`: its coefficient on that word is `1`. -/
theorem coeff_gen_self (x : Fin 2) : coeff [x] (gen x : Ass ℚ (Fin 2)) = 1 := by
  rw [coeff_gen, if_pos rfl]

/-- The generator `x` is exactly the one-letter word `x`: its coefficient on a word `w` is `1`
if `w` is that word and `0` on every other word. -/
theorem coeff_gen_eq (x : Fin 2) (w : List (Fin 2)) :
    coeff w (gen x : Ass ℚ (Fin 2)) = if w = [x] then 1 else 0 :=
  coeff_gen x w

/-- The generator `x_0` has coefficient `0` on the other one-letter word, on the empty word and
on the word `x_0 x_0`. -/
theorem coeff_gen_other :
    coeff [1] (gen 0 : Ass ℚ (Fin 2)) = 0 ∧ coeff [] (gen 0 : Ass ℚ (Fin 2)) = 0 ∧
      coeff [0, 0] (gen 0 : Ass ℚ (Fin 2)) = 0 := by
  simp [coeff_gen]

/-- The product `x_0 x_1` is the word `x_0 x_1` and not the word `x_1 x_0`. -/
theorem coeff_gen_mul_gen :
    coeff [0, 1] (gen 0 * gen 1 : Ass ℚ (Fin 2)) = 1 ∧
      coeff [1, 0] (gen 0 * gen 1 : Ass ℚ (Fin 2)) = 0 := by
  simp [coeff_gen_mul, coeff_gen]

/-- The algebra `Ass_2` is not commutative: `x_0 x_1 ≠ x_1 x_0`. -/
theorem gen_mul_gen_ne : (gen 0 * gen 1 : Ass ℚ (Fin 2)) ≠ gen 1 * gen 0 := by
  intro h
  have h1 := congrArg (coeff [0, 1]) h
  simp [coeff_gen_mul, coeff_gen] at h1

/-- The square of a generator is the two-letter word: `x_0 x_0` has coefficient `1` in
`x_0 ^ 2`, and `(x_0 + x_1) ^ 2` has coefficient `1` on each of the four words of length
two. -/
theorem coeff_gen_add_gen_sq (w : List (Fin 2)) (hw : w.length = 2) :
    coeff w ((gen 0 + gen 1 : Ass ℚ (Fin 2)) ^ 2) = 1 := by
  match w, hw with
  | [a, b], _ =>
    fin_cases a <;> fin_cases b <;> simp [pow_two, mul_add, add_mul, coeff_gen_mul, coeff_gen]

/-! ### A series is its family of coefficients -/

/-- A noncommutative formal series is determined by its coefficients on words. -/
theorem eq_of_coeff_eq (f g : Ass ℚ (Fin 2)) (h : ∀ w, coeff w f = coeff w g) : f = g :=
  ext h

/-- The unit series has coefficient `1` on the empty word and `0` on all other words. -/
theorem coeff_one_eq (w : List (Fin 2)) :
    coeff w (1 : Ass ℚ (Fin 2)) = if w = [] then 1 else 0 :=
  coeff_one w

/-- The coefficients of a product are given by the concatenation product: the coefficient of a
word `w` in `f * g` is the sum over the ways of cutting `w` in two of the products of the
coefficients of the two pieces. -/
theorem coeff_mul_eq (f g : Ass ℚ (Fin 2)) (w : List (Fin 2)) :
    coeff w (f * g) = ∑ i ∈ range (w.length + 1), coeff (w.take i) f * coeff (w.drop i) g :=
  coeff_mul f g w

/-! ### Series are infinite sums -/

/-- Every family of coefficients on the words in two letters is the family of coefficients of
a noncommutative formal series: no finiteness is imposed. -/
theorem exists_coeff_eq (c : List (Fin 2) → ℚ) :
    ∃ f : Ass ℚ (Fin 2), ∀ w, coeff w f = c w := by
  classical
  refine ⟨⟨PowerSeries.mk fun e => ∑ v : Fin e → Fin 2,
      c (List.ofFn v) • FreeAlgebra.basisFreeMonoid ℚ (Fin 2) (FreeMonoid.ofList (List.ofFn v)),
    fun e => ?_⟩, fun w => ?_⟩
  · rw [PowerSeries.coeff_mk]
    refine Submodule.sum_mem _ fun v _ => Submodule.smul_mem _ _ ?_
    have h := FreeAlgebra.basisFreeMonoid_mem_gradedPart (K := ℚ)
      (FreeMonoid.ofList (List.ofFn v))
    have hl : (FreeMonoid.ofList (List.ofFn v)).length = e := by
      simp [FreeMonoid.length]
    rwa [hl] at h
  · rw [coeff_apply]
    change (FreeAlgebra.basisFreeMonoid ℚ (Fin 2)).repr
      (PowerSeries.coeff w.length (PowerSeries.mk fun e => ∑ v : Fin e → Fin 2,
        c (List.ofFn v) •
          FreeAlgebra.basisFreeMonoid ℚ (Fin 2) (FreeMonoid.ofList (List.ofFn v))))
      (FreeMonoid.ofList w) = c w
    rw [PowerSeries.coeff_mk, map_sum, Finsupp.finsetSum_apply,
      Finset.sum_eq_single (fun i => w.get i)]
    · rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, List.ofFn_get,
        Finsupp.single_eq_same, smul_eq_mul, mul_one]
    · intro v _ hv
      rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply, if_neg,
        smul_zero]
      intro h
      have h' : List.ofFn v = w := h
      exact hv (List.ofFn_injective (h'.trans (List.ofFn_get w).symm))
    · intro h
      exact absurd (Finset.mem_univ _) h

/-- The series `1 - x` is invertible: its inverse is the geometric series
`1 + x + x ^ 2 + ⋯`, which is not a polynomial. -/
theorem exists_mul_eq_one :
    ∃ f : Ass ℚ (Fin 1), (1 - gen 0) * f = 1 ∧ ∀ k, coeff (List.replicate k 0) f = 1 := by
  classical
  have hex : ∃ f : Ass ℚ (Fin 1), ∀ w, coeff w f = 1 := by
    refine ⟨⟨PowerSeries.mk fun e => FreeAlgebra.basisFreeMonoid ℚ (Fin 1)
      (FreeMonoid.ofList (List.replicate e 0)), fun e => ?_⟩, fun w => ?_⟩
    · rw [PowerSeries.coeff_mk]
      have h := FreeAlgebra.basisFreeMonoid_mem_gradedPart (K := ℚ)
        (FreeMonoid.ofList (List.replicate e (0 : Fin 1)))
      have hl : (FreeMonoid.ofList (List.replicate e (0 : Fin 1))).length = e := by
        simp [FreeMonoid.length]
      rwa [hl] at h
    · rw [coeff_apply]
      change (FreeAlgebra.basisFreeMonoid ℚ (Fin 1)).repr
        (PowerSeries.coeff w.length (PowerSeries.mk fun e =>
          FreeAlgebra.basisFreeMonoid ℚ (Fin 1) (FreeMonoid.ofList (List.replicate e 0))))
        (FreeMonoid.ofList w) = 1
      have hw : List.replicate w.length (0 : Fin 1) = w :=
        (List.eq_replicate_iff.mpr ⟨rfl, fun y _ => Subsingleton.elim y 0⟩).symm
      rw [PowerSeries.coeff_mk, hw, Module.Basis.repr_self, Finsupp.single_eq_same]
  obtain ⟨f, hf⟩ := hex
  refine ⟨f, ?_, fun k => hf _⟩
  apply ext
  intro w
  rw [sub_mul, one_mul, map_sub, coeff_gen_mul, hf, coeff_one]
  cases w with
  | nil => simp
  | cons y w =>
    have hy : y = 0 := Subsingleton.elim y 0
    simp [hy, hf]

/-- The exponential series of the source in one variable, `e ^ x = ∑ x ^ k / k!`: the word
`x ^ k` has coefficient `1 / k!` in the exponential of the generator. -/
theorem coeff_exp_gen (k : ℕ) :
    coeff (List.replicate k 0) (GradedCompletion.exp (gen 0 : Ass ℚ (Fin 1))) =
      (k.factorial : ℚ)⁻¹ := by
  have hι : FreeAlgebra.ι ℚ (0 : Fin 1) ∈ FreeAlgebra.gradedPart ℚ (Fin 1) 1 := by
    simpa [FreeAlgebra.gradedPart] using Submodule.subset_span (Set.mem_range_self (0 : Fin 1))
  have hgen : (gen 0 : Ass ℚ (Fin 1)) =
      GradedCompletion.ofHomogeneous (FreeAlgebra.gradedPart ℚ (Fin 1)) 1
        ⟨FreeAlgebra.ι ℚ 0, hι⟩ := rfl
  have hpow : ∀ k : ℕ, FreeAlgebra.ι ℚ (0 : Fin 1) ^ k =
      FreeAlgebra.basisFreeMonoid ℚ (Fin 1) (FreeMonoid.ofList (List.replicate k 0)) := by
    intro k
    induction k with
    | zero => simp [FreeAlgebra.basisFreeMonoid_apply]
    | succ k ih =>
      have h : FreeMonoid.ofList (List.replicate (k + 1) (0 : Fin 1)) =
          FreeMonoid.of 0 * FreeMonoid.ofList (List.replicate k 0) := rfl
      rw [pow_succ', ih, h, ← FreeAlgebra.basisFreeMonoid_mul]
      congr 1
      simp [FreeAlgebra.basisFreeMonoid_apply]
  rw [coeff_apply, List.length_replicate, ← GradedCompletion.component_apply, hgen,
    GradedCompletion.component_exp_ofHomogeneous_one, hpow, map_smul, Module.Basis.repr_self,
    Finsupp.smul_apply, Finsupp.single_eq_same]
  simp

/-- The Campbell–Hausdorff series of the source, `log (e ^ x e ^ y) = x + y + [x, y] / 2 + ⋯`,
is a series of `Ass_2`: its coefficients on the words of length at most two. -/
theorem coeff_log_exp_gen_mul_exp_gen :
    coeff [0] (GradedCompletion.log (GradedCompletion.exp (gen 0) *
      GradedCompletion.exp (gen 1)) : Ass ℚ (Fin 2)) = 1 ∧
    coeff [1] (GradedCompletion.log (GradedCompletion.exp (gen 0) *
      GradedCompletion.exp (gen 1)) : Ass ℚ (Fin 2)) = 1 ∧
    coeff [0, 1] (GradedCompletion.log (GradedCompletion.exp (gen 0) *
      GradedCompletion.exp (gen 1)) : Ass ℚ (Fin 2)) = 1 / 2 ∧
    coeff [1, 0] (GradedCompletion.log (GradedCompletion.exp (gen 0) *
      GradedCompletion.exp (gen 1)) : Ass ℚ (Fin 2)) = -1 / 2 ∧
    coeff [0, 0] (GradedCompletion.log (GradedCompletion.exp (gen 0) *
      GradedCompletion.exp (gen 1)) : Ass ℚ (Fin 2)) = 0 ∧
    coeff [] (GradedCompletion.log (GradedCompletion.exp (gen 0) *
      GradedCompletion.exp (gen 1)) : Ass ℚ (Fin 2)) = 0 := by
  have h0 : coeff [] (gen 0 : Ass ℚ (Fin 2)) = 0 := by simp [coeff_gen]
  have h1 : coeff [] (gen 1 : Ass ℚ (Fin 2)) = 0 := by simp [coeff_gen]
  have key : ∀ w : List (Fin 2), w.length < 3 →
      coeff w (GradedCompletion.log (GradedCompletion.exp (gen 0) *
        GradedCompletion.exp (gen 1)) : Ass ℚ (Fin 2)) =
      coeff w (gen 0 : Ass ℚ (Fin 2)) + coeff w (gen 1 : Ass ℚ (Fin 2)) +
        2⁻¹ * (coeff w (gen 0 * gen 1 : Ass ℚ (Fin 2)) -
          coeff w (gen 1 * gen 0 : Ass ℚ (Fin 2))) :=
    fun w hw => KV.coeff_ch_of_length_lt_three h0 h1 hw
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · rw [key _ (by simp)]
    simp [coeff_gen_mul, coeff_gen]
    try norm_num

/-! ### The decomposition by last letters -/

/-- Equation (5) of the source: every series in two variables decomposes in exactly one way
as `a = a₀ + b_0 x_0 + b_1 x_1` with a constant `a₀` and series `b_0`, `b_1`. -/
theorem existsUnique_decomposition (a : Ass ℚ (Fin 2)) :
    ∃! p : ℚ × (Fin 2 → Ass ℚ (Fin 2)),
      a = algebraMap ℚ (Ass ℚ (Fin 2)) p.1 + ∑ k, p.2 k * gen k := by
  classical
  choose b hb using fun k : Fin 2 => exists_coeff_eq fun w => coeff (w ++ [k]) a
  have key : ∀ (c : ℚ) (b' : Fin 2 → Ass ℚ (Fin 2)) (l : List (Fin 2)) (y : Fin 2),
      coeff (l ++ [y]) (algebraMap ℚ (Ass ℚ (Fin 2)) c + ∑ k, b' k * gen k) = coeff l (b' y) := by
    intro c b' l y
    rw [map_add, map_sum, Algebra.algebraMap_eq_smul_one, map_smul, coeff_one,
      if_neg (by simp), smul_zero, zero_add, Finset.sum_eq_single y]
    · rw [coeff_mul_gen]
      simp
    · intro k _ hk
      rw [coeff_mul_gen, if_neg]
      simp only [List.getLast?_append, List.getLast?_singleton]
      intro h'
      simp at h'
      exact hk h'.symm
    · intro h'
      exact absurd (Finset.mem_univ y) h'
  have key0 : ∀ (c : ℚ) (b' : Fin 2 → Ass ℚ (Fin 2)),
      coeff [] (algebraMap ℚ (Ass ℚ (Fin 2)) c + ∑ k, b' k * gen k) = c := by
    intro c b'
    rw [map_add, map_sum, coeff_nil_algebraMap]
    simp [coeff_mul_gen]
  refine ⟨(coeff [] a, b), ?_, ?_⟩
  · apply ext
    intro w
    rcases List.eq_nil_or_concat w with rfl | ⟨l, y, rfl⟩
    · rw [key0]
    · rw [List.concat_eq_append, key, hb]
  · rintro ⟨c, b'⟩ h
    simp only at h
    refine Prod.ext ?_ (funext fun k => ext fun w => ?_)
    · change c = coeff [] a
      rw [h, key0]
    · change coeff w (b' k) = coeff w (b k)
      rw [hb, h, key]

/-! ### The generators generate freely -/

/-- The universal property of the completed free algebra on the generators: for series `b 0`,
`b 1` without constant term, exactly one algebra map of `Ass_2` into itself sends each
generator `x_k` to `b k` and keeps starting degrees (that is, is continuous). -/
theorem existsUnique_algHom_gen (b : Fin 2 → Ass ℚ (Fin 2)) (hb : ∀ k, coeff [] (b k) = 0) :
    ∃! φ : Ass ℚ (Fin 2) →ₐ[ℚ] Ass ℚ (Fin 2), (∀ k, φ (gen k) = b k) ∧
      ∀ n, ∀ f ∈ GradedCompletion.degreeGE (FreeAlgebra.gradedPart ℚ (Fin 2)) n,
        φ f ∈ GradedCompletion.degreeGE (FreeAlgebra.gradedPart ℚ (Fin 2)) n := by
  refine ⟨AlgHom.ofLinearMap (subst b) (subst_one b) (subst_mul b),
    ⟨fun k => subst_gen_of_coeff_nil (hb k), fun n f hf => subst_mem_degreeGE b hf⟩, ?_⟩
  rintro ψ ⟨hψ, hψc⟩
  apply AlgHom.toLinearMap_injective
  refine linearMap_ext_of_lift_gen hψc (fun n f hf => subst_mem_degreeGE b hf) fun a => ?_
  have h : ψ.comp (FreeAlgebra.lift ℚ (gen : Fin 2 → Ass ℚ (Fin 2))) =
      (AlgHom.ofLinearMap (subst b) (subst_one b) (subst_mul b)).comp
        (FreeAlgebra.lift ℚ (gen : Fin 2 → Ass ℚ (Fin 2))) := by
    apply FreeAlgebra.hom_ext
    funext k
    simp only [Function.comp_apply, AlgHom.comp_apply, FreeAlgebra.lift_ι_apply, hψ,
      AlgHom.ofLinearMap_apply, subst_gen_of_coeff_nil (hb k)]
  exact AlgHom.congr_fun h a

/-! ### The completion of the Baker–Campbell–Hausdorff formula -/

/-- The completion `FreeAlgebra.powerSeriesCompletion` of the free algebra, whose elements are the
series `∑ p_d T ^ d` with `p_d` in the `d`-th power of the span of the letters, is `Ass_2`, and
its generators are the generators here. -/
theorem powerSeriesCompletion_eq :
    FreeAlgebra.powerSeriesCompletion ℚ (Fin 2) = Ass ℚ (Fin 2) ∧
      ∀ x, (FreeAlgebra.toCompletion ℚ (Fin 2) (FreeAlgebra.ι ℚ x) :
        PowerSeries (FreeAlgebra ℚ (Fin 2))) = (gen x : Ass ℚ (Fin 2)) :=
  ⟨rfl, FreeAlgebra.toCompletion_ι ℚ (Fin 2)⟩

end KV.Ass.Sanity
