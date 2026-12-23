/-
Commutative orthogonal ring spectra and the smash product.
-/
import Canon.Lemmas.ComplementaryLemmas.OrthogonalSmash.RingProduct
import Canon.Lemmas.ComplementaryLemmas.RingSmash.Pairing
import Canon.FurtherNotions.CommutativeRingSpectrum

/-!
# Commutative ring spectra and the smash product

Let `A` be an orthogonal ring spectrum with multiplication `μ : A ∧ A → A`, and let `τ` be the
exchange of the two factors of `A ∧ A`.  Then `A` is a commutative ring spectrum exactly when
`μ ∘ τ = μ`.

## Main results

* `ComplementaryLemmas.existsUnique_multiplication`: the multiplication.
* `ComplementaryLemmas.existsUnique_exchange`: the exchange.
* `ComplementaryLemmas.exists_commutativeRingSpectrum_iff`: **commutative ring spectra.**

See more: Schwede, *Global homotopy theory*, Definition 3.5.15.
-/

open CategoryTheory OrthogonalSpectrum FurtherNotions

namespace ComplementaryLemmas

variable {A : OrthogonalRing} (hA : HasConvenientLevels A.toMatrixGroupSpectrum)
  (P : OrthogonalSpectrum.SmashProduct A.toMatrixGroupSpectrum A.toMatrixGroupSpectrum)

/-- Maps out of a smash product are determined by bimorphisms. -/
theorem existsUnique_comp_pairing {X Y Z : OrthogonalSpectrum.{0}}
    (P : OrthogonalSpectrum.SmashProduct X Y) (hZ : HasConvenientLevels Z)
    (b : Bimorphism X Y Z) : ∃! φ : P.spectrum ⟶ Z,
      ∀ n m k h x y, φ.f k (P.ι.map n m k h x y) = b.map n m k h x y := by
  obtain ⟨φ, hφ, hu⟩ := (P.universal Z hZ).existsUnique b
  refine ⟨φ, fun n m k h x y => ?_, fun ψ hψ => hu ψ (OrthogonalSmash.bimorphism_ext ?_)⟩
  · rw [← hφ]
    rfl
  · exact funext fun n => funext fun m => funext fun k => funext fun h => funext fun x =>
      funext fun y => hψ n m k h x y

include hA

/-- **The multiplication** `A ∧ A → A` of an orthogonal ring spectrum. -/
theorem existsUnique_multiplication : ∃! μ : P.spectrum ⟶ A.toMatrixGroupSpectrum,
    ∀ n m k h x y, μ.f k (P.ι.map n m k h x y) = A.μ n m k h x y :=
  existsUnique_comp_pairing P hA (productPairing (𝟙 A) (𝟙 A))

/-- **The exchange** of the factors of `A ∧ A`. -/
theorem existsUnique_exchange : ∃! τ : P.spectrum ⟶ P.spectrum,
    ∀ n m k h x y, τ.f k (P.ι.map n m k h x y) = P.spectrum.act k (blockSwap n m k h)
      (P.ι.map m n k ((Nat.add_comm m n).trans h) y x) := by
  obtain ⟨φ, hφ, -⟩ := OrthogonalSmash.existsUnique_smashRing_hom hA hA P.convenient P.ι
  let b := (productPairing (OrthogonalSmash.smashInr A hA)
    (OrthogonalSmash.smashInl A hA)).postcomp φ
  have hb (n m k h x y) : b.map n m k h x y = P.spectrum.act k (blockSwap n m k h)
      (P.ι.map m n k ((Nat.add_comm m n).trans h) y x) := by
    have h' := (Nat.add_comm m n).trans h
    have h1 := OrthogonalSmash.smashInl_mul_smashInr_comm hA hA m n k h' h y x
    have h2 : blockSwap n m k h * blockSwap m n k h' = 1 := by
      rw [OrthogonalSmash.blockSwap_eq_exchange, OrthogonalSmash.blockSwap_eq_exchange,
        OrthogonalSmash.exchange_zero_mul_exchange_zero h h']
    rw [← hφ, h1, φ.f_act, ← P.spectrum.act_mul, h2, P.spectrum.act_one]
    rfl
  simpa only [hb] using existsUnique_comp_pairing P P.convenient b

/-- **Commutative ring spectra.**  The orthogonal ring spectrum `A` is a commutative ring spectrum
exactly when its multiplication `μ : A ∧ A → A` satisfies `μ ∘ τ = μ` for the exchange `τ` of the
factors. -/
theorem exists_commutativeRingSpectrum_iff {μ : P.spectrum ⟶ A.toMatrixGroupSpectrum}
    (hμ : ∀ n m k h x y, μ.f k (P.ι.map n m k h x y) = A.μ n m k h x y)
    {τ : P.spectrum ⟶ P.spectrum}
    (hτ : ∀ n m k h x y, τ.f k (P.ι.map n m k h x y) = P.spectrum.act k (blockSwap n m k h)
      (P.ι.map m n k ((Nat.add_comm m n).trans h) y x)) :
    (∃ B : CommutativeRingSpectrum, B.obj = A) ↔ τ ≫ μ = μ := by
  have key (n m k h x y) : (τ ≫ μ).f k (P.ι.map n m k h x y) =
      A.act k (blockSwap n m k h) (A.μ m n k ((Nat.add_comm m n).trans h) y x) := by
    rw [← hμ, ← μ.f_act, ← hτ]
    rfl
  constructor
  · rintro ⟨B, rfl⟩
    refine (existsUnique_multiplication hA P).unique (fun n m k h x y => ?_) hμ
    rw [key]
    exact (B.property n m k h _ x y).symm
  · intro h
    refine ⟨⟨A, fun n m k h₁ h₂ x y => ?_⟩, rfl⟩
    rw [← hμ, ← key, h]

end ComplementaryLemmas
