import Canon.Lemmas.BMW.ClosureTrace
import Canon.Lemmas.BMW.Generic
import Canon.Lemmas.LinkPoly.KauffmanClosure

/-!
# The Markov trace of Kauffman's invariant

Over a field in which the loop value `δ = (a + a⁻¹) / z - 1` is not zero, every function `Λ` on
link diagrams with the properties of Kauffman's invariant of regular isotopy defines a Markov
family on the tower of the Birman–Murakami–Wenzl algebras: the value of the trace on `n + 1`
strands at the image of a braid is `δ⁻ⁿ` times the value of `Λ` on the closure diagram of the
braid.  As a Markov family is unique, every Markov family computes `Λ` on closed braids.

## Main results

* `BMWAlgebraB.exists_isMarkovFamily_of_isKauffmanLambda`: the Markov family of `Λ`.
* `BMWAlgebraB.IsMarkovFamily.apply_closureDiagram`: the value of `Λ` on the closure diagram of a
  braid word on `n + 1` strands is `δⁿ` times the value of a Markov family at the braid.
* `BMWAlgebraB.existsUnique_markovTrace_of_exists_isKauffmanLambda`: existence and uniqueness of
  the Markov trace over the field of rational functions in `a` and `z`, and its relation to the
  Kauffman polynomial, once Kauffman's invariant is known to exist.
-/

namespace BMWAlgebraB

open Braid Diagram LinkPoly

variable {K : Type*} [Field K] {a z : Kˣ}

/-- The relation between the loop value and the parameters. -/
theorem mul_delta (a z : Kˣ) : (z : K) * delta a z = (a : K) + ((a⁻¹ : Kˣ) : K) - (z : K) := by
  unfold delta
  rw [mul_sub, mul_one, mul_comm, mul_assoc, Units.inv_mul, mul_one]

/-- **The Markov family of Kauffman's invariant.** If the loop value is not zero, a function `Λ`
with the properties of Kauffman's invariant of regular isotopy gives a Markov family whose value
at the image of a braid on `n + 1` strands is `δ⁻ⁿ` times the value of `Λ` on the closure diagram
of a word of the braid. -/
theorem exists_isMarkovFamily_of_isKauffmanLambda (hδ0 : delta a z ≠ 0) {Λ : PD → K}
    (hΛ : IsKauffmanLambda a (z : K) Λ) :
    ∃ τ : ∀ n, BMWAlgebraB K a z n →ₗ[K] K, IsMarkovFamily a z τ ∧
      ∀ (n : ℕ) (w : List (Fin (n + 1 - 1) × Bool)),
        τ (n + 1) ((ofBraid a z (n + 1) (BraidGroup.mk (n + 1) (FreeGroup.mk w)) :
          (BMWAlgebraB K a z (n + 1))ˣ) : BMWAlgebraB K a z (n + 1)) =
            (delta a z)⁻¹ ^ n * Λ (closureDiagram w) := by
  have hs := hΛ.isKauffmanSkein
  have hκ : (-1 : K) * (-1) = 1 := by ring
  have hzδ : (a : K) - (-1) * ((a⁻¹ : Kˣ) : K) + (-1) * (z : K) = (z : K) * delta a z := by
    rw [mul_delta]
    ring
  have hreg : IsLeftRegular ((a : K) - (-1) * ((a⁻¹ : Kˣ) : K) + (-1) * (z : K)) := by
    rw [hzδ]
    exact (IsUnit.mk0 _ (mul_ne_zero z.ne_zero hδ0)).isRegular.left
  refine exists_isMarkovFamily_of_wordFunctions a z hδ0 (fun n w => Λ (closureDiagram w))
    (fun n i v => Λ (cupCapClosure v i))
    (fun n u v => apply_closureDiagram_append_comm hΛ.planarForm.1 u v)
    (fun n v i b => apply_closureDiagram_cancel hΛ.planarForm.1 v i b)
    (fun n v i j hij => apply_closureDiagram_swap hΛ.planarForm.1 v i j hij)
    (fun n v i j hij => apply_closureDiagram_braid hΛ.planarForm.1 v i j hij.symm)
    (fun n v i => ?_)
    (fun n v i => hs.cupCapClosure_append_self hκ v i)
    (fun n v i j c hij => ?_)
    (hΛ.2.1 _ rfl (by decide))
    (fun n w => ?_) (fun n w b => ?_)
  · have h := hs.closureDiagram_skein v i
    linear_combination h
  · have h := hs.cupCapClosure_skein hκ hreg v i j c hij
    linear_combination h
  · have h := hs.closureDiagram_succWord w (Fin.last n) rfl
    rw [hzδ, mul_assoc] at h
    exact mul_left_cancel₀ z.ne_zero h
  · exact hs.closureDiagram_succWord_append w (Fin.last n) rfl b

/-- **Markov families compute Kauffman's invariant.** If the loop value `δ` is not zero, then for
every Markov family `τ` and every function `Λ` with the properties of Kauffman's invariant of
regular isotopy, the value of `Λ` on the closure diagram of a braid word on `n + 1` strands is
`δⁿ` times the value of `τ` at the image of the braid. -/
theorem IsMarkovFamily.apply_closureDiagram (hδ0 : delta a z ≠ 0)
    {τ : ∀ n, BMWAlgebraB K a z n →ₗ[K] K} (hτ : IsMarkovFamily a z τ) {Λ : PD → K}
    (hΛ : IsKauffmanLambda a (z : K) Λ) (n : ℕ) (w : List (Fin (n + 1 - 1) × Bool)) :
    Λ (closureDiagram w) = delta a z ^ n *
      τ (n + 1) ((ofBraid a z (n + 1) (BraidGroup.mk (n + 1) (FreeGroup.mk w)) :
        (BMWAlgebraB K a z (n + 1))ˣ) : BMWAlgebraB K a z (n + 1)) := by
  obtain ⟨τ', hτ', h⟩ := exists_isMarkovFamily_of_isKauffmanLambda hδ0 hΛ
  rw [hτ.ext_of_isUnit (IsUnit.mk0 _ hδ0) hτ', h, ← mul_assoc, ← mul_pow,
    mul_inv_cancel₀ hδ0, one_pow, one_mul]

/-- **The Markov trace on the Birman–Murakami–Wenzl algebras, given Kauffman's invariant.** Over
a field of fractions of the polynomial ring in two variables over `ℚ`, with `a` and `z` the
images of the variables, suppose that some function on link diagrams has the properties of
Kauffman's invariant of regular isotopy.  Then the tower of algebras has exactly one Markov
trace, the writhe of a closed braid is its exponent sum, and the trace computes, on the closures
of braids, every function with the properties of Kauffman's invariant and every function with
those of the Kauffman polynomial. -/
theorem existsUnique_markovTrace_of_exists_isKauffmanLambda (K : Type*) [Field K]
    [Algebra (MvPolynomial (Fin 2) ℚ) K] [IsFractionRing (MvPolynomial (Fin 2) ℚ) K]
    (a z : Kˣ) (ha : (a : K) = algebraMap (MvPolynomial (Fin 2) ℚ) K (MvPolynomial.X 0))
    (hz : (z : K) = algebraMap (MvPolynomial (Fin 2) ℚ) K (MvPolynomial.X 1))
    (δ : K) (hδ : δ = ((a : K) + (a : K)⁻¹) / (z : K) - 1)
    (hex : ∃ Λ : PD → K, IsKauffmanLambda a (z : K) Λ) :
    ∃ tr : ∀ n : ℕ, BMWAlgebraB K a z (n + 1) →ₗ[K] K,
      (∀ tr' : ∀ n : ℕ, BMWAlgebraB K a z (n + 1) →ₗ[K] K,
        (tr' 0 1 = 1 ∧
          (∀ (n : ℕ) (x : BMWAlgebraB K a z (n + 1)),
            tr' (n + 1) (incl a z (Nat.le_succ (n + 1)) x) = tr' n x) ∧
          (∀ (n : ℕ) (x y : BMWAlgebraB K a z (n + 1)), tr' n (x * y) = tr' n (y * x)) ∧
          (∀ (n : ℕ) (x : BMWAlgebraB K a z (n + 1)),
            tr' (n + 1) (incl a z (Nat.le_succ (n + 1)) x *
                (g a z (Fin.last n) : (BMWAlgebraB K a z (n + 1 + 1))ˣ)) =
              (a : K) * δ⁻¹ * tr' n x ∧
            tr' (n + 1) (incl a z (Nat.le_succ (n + 1)) x *
                ((g a z (Fin.last n))⁻¹ : (BMWAlgebraB K a z (n + 1 + 1))ˣ)) =
              (a : K)⁻¹ * δ⁻¹ * tr' n x) ∧
          (∀ (n : ℕ) (x : BMWAlgebraB K a z (n + 1)),
            tr' (n + 1) (incl a z (Nat.le_succ (n + 1)) x *
                (e a z (Fin.last n) : BMWAlgebraB K a z (n + 1 + 1))) =
              δ⁻¹ * tr' n x)) ↔ tr' = tr) ∧
      (∀ (n : ℕ) (w : List (Fin (n + 1 - 1) × Bool)),
        (closureDiagram w).writhe (closureOrientation w) =
          Multiplicative.toAdd (BraidGroup.exponentSum (n + 1)
            (BraidGroup.mk (n + 1) (FreeGroup.mk w)))) ∧
      (∃ Λ : PD → K, IsKauffmanLambda a (z : K) Λ) ∧
      (∀ Λ : PD → K, IsKauffmanLambda a (z : K) Λ →
        ∀ (n : ℕ) (w : List (Fin (n + 1 - 1) × Bool)),
          Λ (closureDiagram w) =
            δ ^ n * tr n (ofBraid a z (n + 1)
              (BraidGroup.mk (n + 1) (FreeGroup.mk w)) : (BMWAlgebraB K a z (n + 1))ˣ)) ∧
      (∃ F : (Σ D : PD, D.Orientation) → K, IsKauffmanF a (z : K) F) ∧
      ∀ F : (Σ D : PD, D.Orientation) → K, IsKauffmanF a (z : K) F →
        ∀ (n : ℕ) (w : List (Fin (n + 1 - 1) × Bool)),
          F ⟨closureDiagram w, closureOrientation w⟩ =
            (a : K) ^ (-Multiplicative.toAdd (BraidGroup.exponentSum (n + 1)
              (BraidGroup.mk (n + 1) (FreeGroup.mk w)))) * (δ ^ n *
              tr n (ofBraid a z (n + 1)
                (BraidGroup.mk (n + 1) (FreeGroup.mk w)) : (BMWAlgebraB K a z (n + 1))ˣ)) := by
  obtain ⟨Λ₀, hΛ₀⟩ := hex
  obtain ⟨τ, hτ⟩ := exists_isMarkovFamily_fractionRing K a z ha hz
  have hδ0' : delta a z ≠ 0 := delta_ne_zero_of_fractionRing ha hz
  have hd : delta a z = δ := by rw [hδ, delta_eq_div]
  have hδ0 : δ ≠ 0 := hd ▸ hδ0'
  have hval : ∀ Λ : PD → K, IsKauffmanLambda a (z : K) Λ →
      ∀ (n : ℕ) (w : List (Fin (n + 1 - 1) × Bool)), Λ (closureDiagram w) =
        δ ^ n * τ (n + 1) (ofBraid a z (n + 1)
          (BraidGroup.mk (n + 1) (FreeGroup.mk w)) : (BMWAlgebraB K a z (n + 1))ˣ) := by
    intro Λ hΛ n w
    rw [← hd]
    exact hτ.apply_closureDiagram hδ0' hΛ n w
  refine ⟨fun n => τ (n + 1), fun tr' => ⟨fun h => ?_, fun h => ?_⟩,
    fun n w => writhe_closureOrientation w, ⟨Λ₀, hΛ₀⟩, hval,
    ⟨fun X => ((a ^ (-X.1.writhe X.2) : Kˣ) : K) * Λ₀ X.1, Λ₀, hΛ₀, fun D o _ => rfl⟩,
    fun F hF n w => ?_⟩
  · have e := (isMarkovFamily_unshift hδ hδ0 h).ext_of_isUnit (IsUnit.mk0 _ hδ0') hτ
    funext n
    exact congrFun e (n + 1)
  · subst h
    exact hτ.shifted hδ hδ0
  · obtain ⟨Λ, hΛ, hF⟩ := LinkPoly.isKauffmanF_iff.1 hF
    rw [hF _ _, writhe_closureOrientation, hval Λ hΛ n w,
      Units.val_zpow_eq_zpow_val]

end BMWAlgebraB
