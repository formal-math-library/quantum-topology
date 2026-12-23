import Canon.BMW.MarkovTrace.Statements
import Canon.Lemmas.BMW.RingTrace
import Canon.Lemmas.BMW.TowerExpectation
import Canon.Lemmas.LinkPoly.KauffmanExistence

/-!
# The Markov trace on the Birman–Murakami–Wenzl algebras: proof

The proof of `BMWAlgebraB.existsUnique_markovTrace`.
-/

/-- The conditional expectations and the Markov trace on the tower of Birman–Murakami–Wenzl
algebras, and the relation of the trace to the Kauffman polynomial.

Route: the source obtains the inclusions, the expectations and the trace from the isomorphism of the
algebra with the algebra of Kauffman tangles (its Theorem 5.41) and from the maps that close strands
of tangles (its Proposition 2.14 and Remark 2.15). Departures: neither is used here. The place of
the isomorphism is taken by the basis of normal words, `BMWAlgebraB.linearIndependent_normalWord`.
The inclusions are injective because they carry normal words to normal words
(`BMWAlgebraB.incl_succ_injective`), and so is multiplication by the last cup–cap generator
(`BMWAlgebraB.eLast_mul_incl_injective`), which gives the expectations
(`BMWAlgebraB.exists_conditionalExpectation`). Kauffman's invariant exists by
`LinkPoly.exists_isKauffmanLambda`, and its values on closed braids define the trace and give its
Markov properties (`BMWAlgebraB.exists_isMarkovFamily_of_isKauffmanLambda_of_unit`); the trace is
compatible with the expectations by `BMWAlgebraB.IsMarkovFamily.apply_conditionalExpectation`.
Uniqueness is `BMWAlgebraB.IsMarkovFamily.ext_of_isUnit`, with the products that span the algebra
(its Proposition 3.16) from `BMWAlgebraB.mem_lastSpan`; hence every such invariant is computed by
the trace (`BMWAlgebraB.IsMarkovFamily.apply_closureDiagram_of_isUnit`). The writhe is
`Braid.writhe_closureOrientation`. -/
theorem BMWAlgebraB.existsUnique_markovTrace_proved {R : Type*} [CommRing R] (a z δ : Rˣ)
    (hδ : (δ : R) = ((a : R) + (a⁻¹ : Rˣ)) * (z⁻¹ : Rˣ) - 1) :
    (∀ n : ℕ, Function.Injective (BMWAlgebraB.incl (R := R) a z (Nat.le_succ n))) ∧
    ∃ (ε : ∀ n : ℕ, BMWAlgebraB R a z (n + 1) →ₗ[R] BMWAlgebraB R a z n)
      (tr : ∀ n : ℕ, BMWAlgebraB R a z (n + 1) →ₗ[R] R),
      (∀ (n : ℕ) (x : BMWAlgebraB R a z (n + 1)),
        (BMWAlgebraB.e a z (Fin.last n) : BMWAlgebraB R a z (n + 1 + 1)) *
            BMWAlgebraB.incl a z (Nat.le_succ (n + 1)) x * BMWAlgebraB.e a z (Fin.last n) =
          (δ : R) • (BMWAlgebraB.incl a z (Nat.le_add_right n 2) (ε n x) *
            BMWAlgebraB.e a z (Fin.last n))) ∧
      (∀ (n : ℕ) (u v : BMWAlgebraB R a z n) (x : BMWAlgebraB R a z (n + 1)),
        ε n (BMWAlgebraB.incl a z (Nat.le_succ n) u * x *
          BMWAlgebraB.incl a z (Nat.le_succ n) v) = u * ε n x * v) ∧
      (∀ (n : ℕ) (u : BMWAlgebraB R a z n), ε n (BMWAlgebraB.incl a z (Nat.le_succ n) u) = u) ∧
      (∀ (n : ℕ) (x : BMWAlgebraB R a z (n + 1 + 1)), tr n (ε (n + 1) x) = tr (n + 1) x) ∧
      (∀ tr' : ∀ n : ℕ, BMWAlgebraB R a z (n + 1) →ₗ[R] R,
        (tr' 0 1 = 1 ∧
          (∀ (n : ℕ) (x : BMWAlgebraB R a z (n + 1)),
            tr' (n + 1) (BMWAlgebraB.incl a z (Nat.le_succ (n + 1)) x) = tr' n x) ∧
          (∀ (n : ℕ) (x y : BMWAlgebraB R a z (n + 1)), tr' n (x * y) = tr' n (y * x)) ∧
          (∀ (n : ℕ) (x : BMWAlgebraB R a z (n + 1)),
            tr' (n + 1) (BMWAlgebraB.incl a z (Nat.le_succ (n + 1)) x *
                (BMWAlgebraB.g a z (Fin.last n) : (BMWAlgebraB R a z (n + 1 + 1))ˣ)) =
              (a : R) * (δ⁻¹ : Rˣ) * tr' n x ∧
            tr' (n + 1) (BMWAlgebraB.incl a z (Nat.le_succ (n + 1)) x *
                ((BMWAlgebraB.g a z (Fin.last n))⁻¹ : (BMWAlgebraB R a z (n + 1 + 1))ˣ)) =
              (a⁻¹ : Rˣ) * (δ⁻¹ : Rˣ) * tr' n x) ∧
          (∀ (n : ℕ) (x : BMWAlgebraB R a z (n + 1)),
            tr' (n + 1) (BMWAlgebraB.incl a z (Nat.le_succ (n + 1)) x *
                (BMWAlgebraB.e a z (Fin.last n) : BMWAlgebraB R a z (n + 1 + 1))) =
              (δ⁻¹ : Rˣ) * tr' n x)) ↔ tr' = tr) ∧
      (∀ (n : ℕ) (w : List (Fin (n + 1 - 1) × Bool)),
        (Braid.closureDiagram w).writhe (Braid.closureOrientation w) =
          Multiplicative.toAdd (Braid.BraidGroup.exponentSum (n + 1)
            (Braid.BraidGroup.mk (n + 1) (FreeGroup.mk w)))) ∧
      (∃ Λ : Diagram.PD → R, LinkPoly.IsKauffmanLambda a (z : R) Λ) ∧
      (∀ Λ : Diagram.PD → R, LinkPoly.IsKauffmanLambda a (z : R) Λ →
        ∀ (n : ℕ) (w : List (Fin (n + 1 - 1) × Bool)),
          Λ (Braid.closureDiagram w) =
            (δ : R) ^ n * tr n (BMWAlgebraB.ofBraid a z (n + 1)
              (Braid.BraidGroup.mk (n + 1) (FreeGroup.mk w)) : (BMWAlgebraB R a z (n + 1))ˣ)) ∧
      (∃ F : (Σ D : Diagram.PD, D.Orientation) → R, LinkPoly.IsKauffmanF a (z : R) F) ∧
      ∀ F : (Σ D : Diagram.PD, D.Orientation) → R, LinkPoly.IsKauffmanF a (z : R) F →
        ∀ (n : ℕ) (w : List (Fin (n + 1 - 1) × Bool)),
          F ⟨Braid.closureDiagram w, Braid.closureOrientation w⟩ =
            (a ^ (-Multiplicative.toAdd (Braid.BraidGroup.exponentSum (n + 1)
              (Braid.BraidGroup.mk (n + 1) (FreeGroup.mk w)))) : Rˣ) * ((δ : R) ^ n *
              tr n (BMWAlgebraB.ofBraid a z (n + 1) (Braid.BraidGroup.mk (n + 1)
                (FreeGroup.mk w)) : (BMWAlgebraB R a z (n + 1))ˣ)) := by
  have hd : (δ : R) = BMWAlgebraB.delta a z := hδ
  have hu : IsUnit (BMWAlgebraB.delta a z) := hd ▸ δ.isUnit
  obtain ⟨Λ₀, hΛ₀⟩ := LinkPoly.exists_isKauffmanLambda a (z : R) (BMWAlgebraB.delta a z)
    (by rw [mul_add, mul_one, BMWAlgebraB.val_mul_delta, sub_add_cancel])
  obtain ⟨τ, hτ, -⟩ := BMWAlgebraB.exists_isMarkovFamily_of_isKauffmanLambda_of_unit hd hΛ₀
  choose ε hε hεmul hεincl using BMWAlgebraB.exists_conditionalExpectation hd
  have hval : ∀ Λ : Diagram.PD → R, LinkPoly.IsKauffmanLambda a (z : R) Λ →
      ∀ (n : ℕ) (w : List (Fin (n + 1 - 1) × Bool)), Λ (Braid.closureDiagram w) =
        (δ : R) ^ n * τ (n + 1) (BMWAlgebraB.ofBraid a z (n + 1)
          (Braid.BraidGroup.mk (n + 1) (FreeGroup.mk w)) : (BMWAlgebraB R a z (n + 1))ˣ) := by
    intro Λ hΛ n w
    rw [hd]
    exact hτ.apply_closureDiagram_of_isUnit hu hΛ n w
  refine ⟨fun n => BMWAlgebraB.incl_succ_injective a z n, ε, fun n => τ (n + 1), hε, hεmul, hεincl,
    fun n x => hτ.apply_conditionalExpectation hd (hε (n + 1) x), fun tr' => ⟨fun h => ?_, ?_⟩,
    fun n w => Braid.writhe_closureOrientation w, ⟨Λ₀, hΛ₀⟩, hval,
    ⟨fun X => ((a ^ (-X.1.writhe X.2) : Rˣ) : R) * Λ₀ X.1, Λ₀, hΛ₀, fun D o _ => rfl⟩,
    fun F hF n w => ?_⟩
  · have e := (BMWAlgebraB.isMarkovFamily_extendDown hd h).ext_of_isUnit hu hτ
    funext n
    exact congrFun e (n + 1)
  · rintro rfl
    exact hτ.shifted_of_unit hd
  · obtain ⟨Λ, hΛ, hF⟩ := LinkPoly.isKauffmanF_iff.1 hF
    rw [hF _ _, Braid.writhe_closureOrientation, hval Λ hΛ n w]

/-- The Markov trace on the Birman–Murakami–Wenzl algebras over the field of rational functions in
two indeterminates `a` and `z` over `ℚ`, where the loop value is not zero. -/
theorem BMWAlgebraB.existsUnique_markovTrace_fractionRing (K : Type*) [Field K]
    [Algebra (MvPolynomial (Fin 2) ℚ) K] [IsFractionRing (MvPolynomial (Fin 2) ℚ) K]
    (a z : Kˣ) (ha : (a : K) = algebraMap (MvPolynomial (Fin 2) ℚ) K (MvPolynomial.X 0))
    (hz : (z : K) = algebraMap (MvPolynomial (Fin 2) ℚ) K (MvPolynomial.X 1))
    (δ : K) (hδ : δ = ((a : K) + (a : K)⁻¹) / (z : K) - 1) :
    ∃ tr : ∀ n : ℕ, BMWAlgebraB K a z (n + 1) →ₗ[K] K,
      (∀ tr' : ∀ n : ℕ, BMWAlgebraB K a z (n + 1) →ₗ[K] K,
        (tr' 0 1 = 1 ∧
          (∀ (n : ℕ) (x : BMWAlgebraB K a z (n + 1)),
            tr' (n + 1) (BMWAlgebraB.incl a z (Nat.le_succ (n + 1)) x) = tr' n x) ∧
          (∀ (n : ℕ) (x y : BMWAlgebraB K a z (n + 1)), tr' n (x * y) = tr' n (y * x)) ∧
          (∀ (n : ℕ) (x : BMWAlgebraB K a z (n + 1)),
            tr' (n + 1) (BMWAlgebraB.incl a z (Nat.le_succ (n + 1)) x *
                (BMWAlgebraB.g a z (Fin.last n) : (BMWAlgebraB K a z (n + 1 + 1))ˣ)) =
              (a : K) * δ⁻¹ * tr' n x ∧
            tr' (n + 1) (BMWAlgebraB.incl a z (Nat.le_succ (n + 1)) x *
                ((BMWAlgebraB.g a z (Fin.last n))⁻¹ : (BMWAlgebraB K a z (n + 1 + 1))ˣ)) =
              (a : K)⁻¹ * δ⁻¹ * tr' n x) ∧
          (∀ (n : ℕ) (x : BMWAlgebraB K a z (n + 1)),
            tr' (n + 1) (BMWAlgebraB.incl a z (Nat.le_succ (n + 1)) x *
                (BMWAlgebraB.e a z (Fin.last n) : BMWAlgebraB K a z (n + 1 + 1))) =
              δ⁻¹ * tr' n x)) ↔ tr' = tr) ∧
      (∀ (n : ℕ) (w : List (Fin (n + 1 - 1) × Bool)),
        (Braid.closureDiagram w).writhe (Braid.closureOrientation w) =
          Multiplicative.toAdd (Braid.BraidGroup.exponentSum (n + 1)
            (Braid.BraidGroup.mk (n + 1) (FreeGroup.mk w)))) ∧
      (∃ Λ : Diagram.PD → K, LinkPoly.IsKauffmanLambda a (z : K) Λ) ∧
      (∀ Λ : Diagram.PD → K, LinkPoly.IsKauffmanLambda a (z : K) Λ →
        ∀ (n : ℕ) (w : List (Fin (n + 1 - 1) × Bool)),
          Λ (Braid.closureDiagram w) =
            δ ^ n * tr n (BMWAlgebraB.ofBraid a z (n + 1)
              (Braid.BraidGroup.mk (n + 1) (FreeGroup.mk w)) : (BMWAlgebraB K a z (n + 1))ˣ)) ∧
      (∃ F : (Σ D : Diagram.PD, D.Orientation) → K, LinkPoly.IsKauffmanF a (z : K) F) ∧
      ∀ F : (Σ D : Diagram.PD, D.Orientation) → K, LinkPoly.IsKauffmanF a (z : K) F →
        ∀ (n : ℕ) (w : List (Fin (n + 1 - 1) × Bool)),
          F ⟨Braid.closureDiagram w, Braid.closureOrientation w⟩ =
            (a : K) ^ (-Multiplicative.toAdd (Braid.BraidGroup.exponentSum (n + 1)
              (Braid.BraidGroup.mk (n + 1) (FreeGroup.mk w)))) * (δ ^ n *
              tr n (BMWAlgebraB.ofBraid a z (n + 1) (Braid.BraidGroup.mk (n + 1)
                (FreeGroup.mk w)) : (BMWAlgebraB K a z (n + 1))ˣ)) := by
  have hd : δ = BMWAlgebraB.delta a z := by rw [hδ, BMWAlgebraB.delta_eq_div]
  have h0 : δ ≠ 0 := hd ▸ BMWAlgebraB.delta_ne_zero_of_fractionRing ha hz
  obtain ⟨-, -, tr, -, -, -, -, h⟩ :=
    BMWAlgebraB.existsUnique_markovTrace_proved a z (Units.mk0 δ h0) hd
  simp only [Units.val_inv_eq_inv_val, Units.val_mk0, Units.val_zpow_eq_zpow_val] at h
  exact ⟨tr, h⟩
