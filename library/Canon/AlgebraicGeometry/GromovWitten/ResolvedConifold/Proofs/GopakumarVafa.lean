/-
Proof for the Gopakumar–Vafa invariants of the resolved conifold.
-/
import Canon.AlgebraicGeometry.GromovWitten.ResolvedConifold.Statements
import Canon.Lemmas.GromovWitten.Proofs.HodgeValues
import Canon.Lemmas.StatementNotions.GromovWitten.ConifoldInvariant
import Canon.Lemmas.StatementNotions.GromovWitten.StableFamily

/-!
# The Gopakumar–Vafa invariants of the resolved conifold: proof

The invariants are the multiple-cover numbers, whose sum over the genus is a power of a sine.
-/

open scoped Real AlgebraicGeometry
open Filter Asymptotics AlgebraicGeometry CategoryTheory StatementNotions.GromovWitten

noncomputable section

namespace GromovWitten

/-- The Gopakumar–Vafa invariants of the resolved conifold, proved.

Route: the arguments of Gopakumar and Vafa are physical, so the claim rests on the value that Faber
and Pandharipande find for the local line, here `conifoldInvariant_eq`.  They take the localisation
formula of Graber and Pandharipande, which here gives the invariants by definition as a sum over
graphs (`virtualIntegral_eq_conifoldSum`), at a lift for which only graphs with one edge count, the
integrals of `ψ ^ (2 * g - 2) * λ_g` and an identity of Bernoulli numbers.  Departure: these
integrals alone and the identity are not used.  Two vertices are glued
(`GopakumarVafa.gwInvariant_conifoldClass`), with all Hodge integrals (`hasHodgeNumbers`).  The sum
over the genus is `GopakumarVafa.genusSeries_conifoldNumber`, and the triangular formula determines
`n^h_e` (`GopakumarVafa.eq_of_isGopakumarVafaFamily`).  The vanishing of sections
(`IsStableMap.eq_zero`) and the rank (`IsStableFamily.cohomology`), which they take for granted, are
those of the multiple-cover formula, for both summands. -/
theorem gopakumarVafa_resolvedConifold_proved :
    (∀ (C : Scheme.{0}) (φ : C ⟶ (projectiveLine ℂ).left) (g d : ℕ), IsStableMap φ g d → 0 < d →
      ∀ v : Fin 2 → Γ(pullbackTautologicalLine φ, ⊤), v = 0) ∧
    (∀ (A : Type) [CommRing A] [Algebra ℂ A] (C : Scheme.{0}) (q : C ⟶ Spec (CommRingCat.of A))
      (f : C ⟶ (projectiveLine ℂ).left) (g d : ℕ)
      [HasDerivedCategory.{1} C.Modules] [HasDerivedCategory.{1} (ModuleCat.{0} A)],
      IsStableFamily q f g d → 0 < d →
      Module.Finite A
        (Fin 2 → Scheme.Modules.cohomologyModule q (pullbackTautologicalLine f) 1) ∧
      Module.Projective A
        (Fin 2 → Scheme.Modules.cohomologyModule q (pullbackTautologicalLine f) 1) ∧
      ∀ p : PrimeSpectrum A, (Module.rankAtStalk
        (Fin 2 → Scheme.Modules.cohomologyModule q (pullbackTautologicalLine f) 1) p : ℤ) =
          2 * g - 2 + 2 * d) ∧
    (∀ g d : ℕ, 0 < d →
      resolvedConifold.gwInvariant g (conifoldClass d) = conifoldInvariant g d) ∧
    (∀ (d : ℕ) (m : ℤ), {h : ℕ | ∃ k ∈ d.divisors,
      (twoSinHalf k ^ (2 * (h : ℤ) - 2)).coeff m ≠ 0}.Finite) ∧
    (∃ n, IsGopakumarVafaFamily conifoldInvariant n ∧
      ∀ n', IsGopakumarVafaFamily conifoldInvariant n' → ∀ h e : ℕ, 0 < e → n' h e = n h e) ∧
    (∀ n, IsGopakumarVafaFamily conifoldInvariant n →
      n 0 1 = 1 ∧ ∀ h e : ℕ, 0 < e → (h, e) ≠ (0, 1) → n h e = 0) ∧
    ∀ d : ℕ, 0 < d → genusSeries (fun g => conifoldInvariant g d) =
      HahnSeries.C (1 / (d : ℚ)) * twoSinHalf d ^ (-2 : ℤ) := by
  have hN (g d : ℕ) (hd : 0 < d) := conifoldInvariant_eq (hasHodgeNumbers g) hd
  have hfam := GopakumarVafa.isGopakumarVafaFamily_conifoldNumber hN
  have huniq := fun n (hn : IsGopakumarVafaFamily conifoldInvariant n) =>
    GopakumarVafa.eq_of_isGopakumarVafaFamily hN hn
  refine ⟨fun C φ g d h hd v => funext fun i => h.eq_zero hd (v i),
    fun A _ _ C q f g d _ _ h hd => ?_,
    fun g d hd => (ratCast_conifoldInvariant (hasHodgeNumbers g) hd).symm,
    fun d m => (Set.finite_le_nat (m + 2).toNat).subset fun h hh => ?_,
    ⟨_, hfam, huniq⟩, fun n hn => ⟨?_, fun h e he hne => ?_⟩, fun d hd => ?_⟩
  · obtain ⟨-, hfin, hproj, hrank⟩ := h.cohomology hd
    refine ⟨inferInstance, .of_equiv DFinsupp.linearEquivFunOnFintype, fun p => ?_⟩
    rw [Module.rankAtStalk_pi, finsum_eq_sum_of_fintype, Fin.sum_univ_two, hrank]
    omega
  · obtain ⟨k, hk, hne⟩ := hh
    by_contra hlt
    simp only [Set.mem_ofPred_eq, not_le] at hlt
    exact hne (coeff_twoSinHalf_zpow_of_lt (Nat.pos_of_mem_divisors hk).ne' (by omega))
  · simp [huniq n hn 0 1 Nat.one_pos]
  · rw [huniq n hn h e he, if_neg fun hc => hne (Prod.ext hc.1 hc.2)]
  · simp_rw [hN _ d hd]
    rw [GopakumarVafa.genusSeries_conifoldNumber hd.ne', one_div]

end GromovWitten
