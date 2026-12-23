import Canon.Lemmas.Checks.AmpleSections.SerreVanishing
import Canon.Lemmas.ClassicalLanglands.Coherent.EulerPolynomial

/-!
# The Hilbert polynomial of a coherent module

Let `X` be proper over a Noetherian domain, `L` an ample line bundle and `M` a coherent module.  The
ranks of the global sections of the `M ⊗ Lⁿ`, for the large multiples `n` of a fixed number, are the
values of a polynomial, whose value at `0` is the Euler characteristic of `M`.

## Main results

* `AlgebraicGeometry.Scheme.Modules.exists_hilbertPolynomial`.
-/

universe w w' u

open CategoryTheory Filter Limits Module TopologicalSpace StatementNotions

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {A : CommRingCat.{u}} [IsDomain A] [IsNoetherianRing A] (f : X ⟶ Spec A)
  [IsProper f] [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w'} (ModuleCat.{u} A)]
  {L M : X.Modules}

/-- **The Euler characteristic of a coherent module `M` is the value at `0` of its Hilbert
polynomial**: the polynomial whose values at large `n` are the ranks of the global sections of the
`M ⊗ Lᵐⁿ`, with `L` ample and some `m > 0`. -/
theorem exists_hilbertPolynomial (hL : IsAmple L) (hM : coherent M) :
    ∃ m > 0, ∃ p : Polynomial ℚ, p.eval 0 = eulerCharacteristic f M ∧ ∀ᶠ n : ℕ in atTop,
      p.eval (n : ℚ) = finrank A (cohomologyModule f (tensorObj M (tensorPower L (m * n))) 0) := by
  obtain ⟨m, hm, hcov⟩ := Checks.AmpleSections.exists_forall_isAffineOpen hL
  obtain ⟨p, hp⟩ := isPolynomialSequence_eulerCharacteristic f (isInvertible_tensorPower hL.1 m)
    (fun x => (hcov x).imp fun _ => And.left) hM
  refine ⟨m, hm, p, ?_, ?_⟩
  · simpa using (hp 0).trans (congrArg Int.cast (eulerCharacteristic_congr f
      (tensorSwap M (structureModule X) ≪≫ tensorUnitIso M)))
  · obtain ⟨n₀, hn₀⟩ := exists_forall_subsingleton_cohomologyModule f hL hM
    filter_upwards [eventually_ge_atTop n₀] with n hn
    obtain ⟨e⟩ := nonempty_tensorPower_tensorPower hL.1 m n
    refine (hp n).trans ?_
    beta_reduce
    rw [eulerCharacteristic_congr f (tensorMapIso (Iso.refl M) e), eulerCharacteristic_eq_finrank f
      fun i hi => hn₀ _ (hn.trans (Nat.le_mul_of_pos_left n hm)) i (mod_cast hi)]
    simp

end AlgebraicGeometry.Scheme.Modules
