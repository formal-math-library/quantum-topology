import Canon.Homfly.MarkovTrace.Statements
import Canon.Lemmas.Hecke.PositiveMarkovLimit
import Canon.Lemmas.Hecke.TowerInjective
import Canon.Lemmas.MixedLemmas.HomflyTangle.TangleAlgebra

/-!
# The positive definite Markov trace on the HOMFLY skein algebra: proof

The skein algebras of oriented tangles are the skein algebras of braids, by the theorem of Morton
and Traczyk, and these are carried to the Hecke algebras by the standard isomorphisms.  All of these
isomorphisms commute with the towers and so induce an isomorphism of the inductive limits.  The
dimensions come from the rank of the Hecke algebra, and the positive definite Markov traces and the
star structure are pulled back from the limit of the Hecke tower.
-/

open MixedLemmas MixedLemmas.Homfly

namespace Homfly

/-- Proof of `Homfly.exists_positive_markovTrace_skeinLimit`.

Route: the source gives no proof and attributes the theorem to Ocneanu and Wenzl. The skein algebra
of oriented tangles on `k` strands is the skein algebra of braids, a theorem of Morton and Traczyk,
`MixedLemmas.tangleAlgebraEquiv`: every tangle is a combination of braids modulo the skein relations,
and the classes of braids satisfy no further relations, because the Hecke algebra acts faithfully on
tensor powers of the vector representations of quantum `sl`, which carry the skein relations
(`ComparisonTheorems.TangleSkein.heckeHom_injective`). The dimension `k !` is
`Homfly.SkeinAlgebra.finrank_eq_factorial`, which transports the rank of the Hecke algebra,
`HeckeAlgebraB.finrank_eq_factorial` (the basis theorem for Hecke algebras of type A, Jones (Ann. of
Math. 126, 1987), section 4), along `Homfly.SkeinAlgebra.heckeEquiv`; the radius is
`Homfly.radius_ofScalars_factorial` (ratio test). The standard isomorphisms are the composites of
the inverse of `MixedLemmas.tangleAlgebraEquiv` with `Homfly.SkeinAlgebra.stdEquiv`, and they induce
the isomorphism of the limits. The star structures of the Hecke algebras are
`HeckeAlgebraB.conjAnti` (`HeckeAlgebraB.isStarStructure_conjAnti`), and the map they induce on the
limit is `HeckeAlgebraB.limitConjAnti`. The positive definite Markov traces on the limit of the
Hecke tower are `HeckeAlgebraB.exists_positive_markovTrace_limit`, which rests on
`HeckeAlgebraB.exists_positive_markov_family`. Departure: Wenzl (Invent. Math. 92, 1988) obtains
the positive traces from the semisimple quotients of the Hecke algebras indexed by Young diagrams
and the weights of Ocneanu's trace; here they are weighted traces of the tensor-space
representations of the Hecke algebra on words in a countable alphabet with two blocks of letters
and geometric weights, positivity is read off the matrix coefficients, and definiteness comes from
the faithfulness of these representations on words with distinct letters. -/
theorem exists_positive_markovTrace_skeinLimit_proved (t : ℂˣ) (x : ℝ) (hx : x ≠ 0)
    (q : ℝ) (hq : 0 < q) (hqx : Real.sqrt q - (Real.sqrt q)⁻¹ = x) :
    (∀ (m n : ℕ) (h : m ≤ n), Function.Injective (TangleAlgebra.incl t⁻¹ t⁻¹ (x : ℂ) h)) ∧
    ((∀ k : ℕ, Module.finrank ℂ (TangleAlgebra ℂ t⁻¹ t⁻¹ x k) = k.factorial) ∧
      (FormalMultilinearSeries.ofScalars ℂ
        (fun k : ℕ => (Module.finrank ℂ (TangleAlgebra ℂ t⁻¹ t⁻¹ x k) : ℂ))).radius = 0) ∧
    ∃ φ : ∀ k : ℕ, TangleAlgebra ℂ t⁻¹ t⁻¹ x k ≃ₐ[ℂ] HeckeAlgebraB ℂ ((q : ℂ) - 1) (q : ℂ) k,
      (∀ k : ℕ, MixedLemmas.Homfly.IsStandardIso ((Real.sqrt q : ℝ) : ℂ) (φ k)) ∧
      ∃ Φ : DirectLimit (TangleAlgebra ℂ t⁻¹ t⁻¹ x)
            (fun _ _ h => TangleAlgebra.incl t⁻¹ t⁻¹ (x : ℂ) h) ≃ₐ[ℂ]
          DirectLimit (HeckeAlgebraB ℂ ((q : ℂ) - 1) (q : ℂ))
            (fun _ _ h => HeckeAlgebraB.incl ((q : ℂ) - 1) (q : ℂ) h),
        (∀ (k : ℕ) (a : TangleAlgebra ℂ t⁻¹ t⁻¹ x k),
          Φ (DirectLimit.Algebra.of (TangleAlgebra ℂ t⁻¹ t⁻¹ x)
              (fun _ _ h => TangleAlgebra.incl t⁻¹ t⁻¹ (x : ℂ) h) k a) =
            DirectLimit.Algebra.of (HeckeAlgebraB ℂ ((q : ℂ) - 1) (q : ℂ))
              (fun _ _ h => HeckeAlgebraB.incl ((q : ℂ) - 1) (q : ℂ) h) k (φ k a)) ∧
        ∃ star : DirectLimit (TangleAlgebra ℂ t⁻¹ t⁻¹ x)
              (fun _ _ h => TangleAlgebra.incl t⁻¹ t⁻¹ (x : ℂ) h) →
            DirectLimit (TangleAlgebra ℂ t⁻¹ t⁻¹ x)
              (fun _ _ h => TangleAlgebra.incl t⁻¹ t⁻¹ (x : ℂ) h),
          (∀ k : ℕ, ∃ s : HeckeAlgebraB ℂ ((q : ℂ) - 1) (q : ℂ) k →
              HeckeAlgebraB ℂ ((q : ℂ) - 1) (q : ℂ) k,
            HeckeAlgebraB.IsStarStructure (q : ℂ) s ∧ ∀ a : TangleAlgebra ℂ t⁻¹ t⁻¹ x k,
              star (DirectLimit.Algebra.of (TangleAlgebra ℂ t⁻¹ t⁻¹ x)
                  (fun _ _ h => TangleAlgebra.incl t⁻¹ t⁻¹ (x : ℂ) h) k a) =
                DirectLimit.Algebra.of (TangleAlgebra ℂ t⁻¹ t⁻¹ x)
                  (fun _ _ h => TangleAlgebra.incl t⁻¹ t⁻¹ (x : ℂ) h) k
                  ((φ k).symm (s (φ k a)))) ∧
          ∀ η : ℝ, η ∈ Set.uIcc (1 / (1 + q)) (q / (1 + q)) →
            ∃ Tr : DirectLimit (TangleAlgebra ℂ t⁻¹ t⁻¹ x)
                (fun _ _ h => TangleAlgebra.incl t⁻¹ t⁻¹ (x : ℂ) h) →ₗ[ℂ] ℂ,
              (HeckeAlgebraB.IsMarkovTrace (q : ℂ)
                  (Tr ∘ₗ Φ.symm.toLinearMap : DirectLimit (HeckeAlgebraB ℂ ((q : ℂ) - 1) (q : ℂ))
                    (fun _ _ h => HeckeAlgebraB.incl ((q : ℂ) - 1) (q : ℂ) h) →ₗ[ℂ] ℂ) ∧
                Tr (Φ.symm (DirectLimit.Algebra.of (HeckeAlgebraB ℂ ((q : ℂ) - 1) (q : ℂ))
                  (fun _ _ h => HeckeAlgebraB.incl ((q : ℂ) - 1) (q : ℂ) h) 2
                  (HeckeAlgebraB.idem (q : ℂ) 0))) = η) ∧
              ∀ a : DirectLimit (TangleAlgebra ℂ t⁻¹ t⁻¹ x)
                  (fun _ _ h => TangleAlgebra.incl t⁻¹ t⁻¹ (x : ℂ) h), a ≠ 0 →
                0 < (Tr (star a * a)).re ∧ (Tr (star a * a)).im = 0 := by
  have hq1 : q ≠ 1 := by
    rintro rfl
    apply hx
    rw [← hqx, Real.sqrt_one, inv_one, sub_self]
  have hs : ((Real.sqrt q : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hq).ne'
  have hxs : (x : ℂ) = (Units.mk0 _ hs : ℂ) - (↑(Units.mk0 _ hs)⁻¹ : ℂ) := by
    rw [← hqx, Complex.ofReal_sub, Complex.ofReal_inv]
    rfl
  -- the skein algebras of braids and of tangles
  let e := tangleAlgebraEquiv t t⁻¹ (Complex.ofReal_ne_zero.2 hx).isUnit
  let φ (k : ℕ) : TangleAlgebra ℂ t⁻¹ t⁻¹ x k ≃ₐ[ℂ] HeckeAlgebraB ℂ ((q : ℂ) - 1) (q : ℂ) k :=
    (e k).symm.trans (SkeinAlgebra.stdEquiv t t.ne_zero x q hq hqx k)
  have hφ (m n : ℕ) (h : m ≤ n) (a : TangleAlgebra ℂ t⁻¹ t⁻¹ x m) :
      φ n (TangleAlgebra.incl t⁻¹ t⁻¹ (x : ℂ) h a) =
        HeckeAlgebraB.incl ((q : ℂ) - 1) (q : ℂ) h (φ m a) := by
    obtain ⟨a, rfl⟩ := (e m).surjective a
    change SkeinAlgebra.stdEquiv t t.ne_zero x q hq hqx n ((e n).symm _) =
      HeckeAlgebraB.incl ((q : ℂ) - 1) (q : ℂ) h
        (SkeinAlgebra.stdEquiv t t.ne_zero x q hq hqx m ((e m).symm _))
    rw [← tangleAlgebraEquiv_incl, AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply,
      SkeinAlgebra.stdEquiv_incl]
  have hdim : ∀ k : ℕ, Module.finrank ℂ (TangleAlgebra ℂ t⁻¹ t⁻¹ x k) = k.factorial :=
    fun k => (e k).toLinearEquiv.finrank_eq.symm.trans
      (SkeinAlgebra.finrank_eq_factorial (t : ℂ) (x : ℂ) t.ne_zero k)
  refine ⟨fun m n h a b hab => (φ m).injective (HeckeAlgebraB.incl_injective _ _ h ?_),
    ⟨hdim, ?_⟩, ?_⟩
  · rw [← hφ, ← hφ, hab]
  · simp only [hdim]
    exact radius_ofScalars_factorial
  · obtain ⟨Φ, hΦ⟩ : ∃ Φ : DirectLimit (TangleAlgebra ℂ t⁻¹ t⁻¹ x)
          (fun _ _ h => TangleAlgebra.incl t⁻¹ t⁻¹ (x : ℂ) h) ≃ₐ[ℂ]
          HeckeAlgebraB.Limit ℂ ((q : ℂ) - 1) (q : ℂ),
        ∀ (k : ℕ) (a : TangleAlgebra ℂ t⁻¹ t⁻¹ x k),
          Φ (DirectLimit.Algebra.of _ (fun _ _ h => TangleAlgebra.incl t⁻¹ t⁻¹ (x : ℂ) h) k a) =
            HeckeAlgebraB.toLimit ((q : ℂ) - 1) (q : ℂ) k (φ k a) :=
      ⟨DirectLimit.Algebra.equivOfEquiv (fun _ _ h => TangleAlgebra.incl t⁻¹ t⁻¹ (x : ℂ) h)
        (fun _ _ h => HeckeAlgebraB.incl ((q : ℂ) - 1) (q : ℂ) h) φ hφ, fun _ _ => rfl⟩
    refine ⟨φ, fun k => ⟨Units.mk0 _ hs, rfl, hxs, by rw [← Complex.ofReal_pow, Real.sq_sqrt hq.le],
      fun i => ?_⟩, Φ, hΦ,
      fun a => Φ.symm (HeckeAlgebraB.limitConjAnti q (Φ a)), fun k => ⟨HeckeAlgebraB.conjAnti q k,
        HeckeAlgebraB.isStarStructure_conjAnti q k, fun a => ?_⟩, fun η hη => ?_⟩
    · change SkeinAlgebra.stdEquiv t t.ne_zero x q hq hqx k ((e k).symm _) = _
      rw [← tangleAlgebraEquiv_ofBraid t t⁻¹ (Complex.ofReal_ne_zero.2 hx).isUnit,
        AlgEquiv.symm_apply_apply, SkeinAlgebra.stdEquiv_ofBraid_σ, Units.val_inv_eq_inv_val]
      rfl
    · dsimp only
      rw [hΦ, HeckeAlgebraB.limitConjAnti_toLimit, AlgEquiv.symm_apply_eq, hΦ,
        AlgEquiv.apply_symm_apply]
    · obtain ⟨Tr, hTr, hpos⟩ := HeckeAlgebraB.exists_positive_markovTrace_limit q hq hq1 η hη
      refine ⟨Tr ∘ₗ Φ.toLinearMap, ⟨?_, ?_⟩, fun a ha => ?_⟩
      · have h : (Tr ∘ₗ Φ.toLinearMap) ∘ₗ Φ.symm.toLinearMap = Tr :=
          LinearMap.ext fun y => congrArg Tr (Φ.apply_symm_apply y)
        exact (congrArg (HeckeAlgebraB.IsMarkovTrace (q : ℂ)) h).mpr hTr.1
      · change Tr (Φ (Φ.symm _)) = _
        rw [AlgEquiv.apply_symm_apply]
        exact hTr.2
      · have h := hpos (Φ a) fun h => ha (Φ.injective (h.trans (map_zero Φ).symm))
        have e : (Tr ∘ₗ Φ.toLinearMap) (Φ.symm (HeckeAlgebraB.limitConjAnti q (Φ a)) * a) =
            Tr (HeckeAlgebraB.limitConjAnti q (Φ a) * Φ a) := by
          change Tr (Φ (Φ.symm (HeckeAlgebraB.limitConjAnti q (Φ a)) * a)) = _
          rw [map_mul, AlgEquiv.apply_symm_apply]
        rw [e]
        exact h

end Homfly
