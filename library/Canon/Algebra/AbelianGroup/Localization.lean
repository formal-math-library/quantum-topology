import Canon.NumberTheory.Padics.Fracture
import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.RingTheory.AdicCompletion.Basic

namespace Int

/-- The integers prime to a set of primes `T`: the nonzero integers divisible by no prime of `T`.
Localizing at it gives `ℤ_T`; for `T = ∅` these are all nonzero integers, so `ℤ_∅ = ℚ`; for `T`
the set of all primes they are `±1`, so `ℤ_T = ℤ`. Elements of `T` that are not prime are ignored.

Original citation: May, Ponto, More Concise Algebraic Topology, §5.1.
See more: Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467, §8; May, What precisely
are E∞ ring spaces and E∞ ring spectra?, arXiv:0903.2813.
See more: Schwede, Symmetric spectra, p. 300, prose.
Original citation: Riehl, Categorical Homotopy Theory, p. 198.
See more: Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467, §8, opening notation and
prose; May, What precisely are E∞ ring spaces and E∞ ring spectra?, arXiv:0903.2813.
Original citation: May, Ponto, More Concise Algebraic Topology, 0.0.4.
See more: May, Localization and completion (lecture slides, 3 Aug 2020), slides 2–4, 45; May, What
precisely are E∞ ring spaces and E∞ ring spectra?, arXiv:0903.2813.
Catalogue: ht-def-localization-of-an-abelian-group-at-a-set-of-primes. -/
def primeToSubmonoid (T : Set ℕ) : Submonoid ℤ where
  carrier := {n | n ≠ 0 ∧ ∀ p : ℕ, p.Prime → p ∈ T → ¬ (p : ℤ) ∣ n}
  mul_mem' := by
    rintro a b ⟨ha0, ha⟩ ⟨hb0, hb⟩
    refine ⟨mul_ne_zero ha0 hb0, fun p hp hpT hdvd => ?_⟩
    rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hdvd with h | h
    exacts [ha p hp hpT h, hb p hp hpT h]
  one_mem' := ⟨one_ne_zero, fun p hp _ h => (Nat.prime_iff_prime_int.mp hp).not_dvd_one h⟩

@[simp]
theorem mem_primeToSubmonoid {T : Set ℕ} {n : ℤ} :
    n ∈ primeToSubmonoid T ↔ n ≠ 0 ∧ ∀ p : ℕ, p.Prime → p ∈ T → ¬ (p : ℤ) ∣ n :=
  Iff.rfl

end Int

namespace AddCommGroup

/-- An abelian group `B` is `T`-local, for a set of primes `T`, if multiplication by `q` is a
bijection `B → B` for every prime `q ∉ T`; equivalently `B` admits a (necessarily unique)
`ℤ_T`-module structure, equivalently `B → B ⊗ ℤ_T` is an isomorphism. For `T = ∅` these are the
rational vector spaces; for `T` the set of all primes every abelian group is `T`-local.

Original citation: May, Ponto, More Concise Algebraic Topology, §5.1.
See more: Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467, §8; May, What precisely
are E∞ ring spaces and E∞ ring spectra?, arXiv:0903.2813.
See more: Schwede, Symmetric spectra, p. 300, prose.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 10.41.
See more: Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467, §8; May, What precisely
are E∞ ring spaces and E∞ ring spectra?, arXiv:0903.2813.
Catalogue: ht-def-p-local-abelian-group. -/
def IsLocalAt (T : Set ℕ) (B : Type*) [AddCommGroup B] : Prop :=
  ∀ q : ℕ, q.Prime → q ∉ T → Function.Bijective (fun b : B => q • b)

/-- The localization `A_T` of an abelian group `A` at a set of primes `T`: the `ℤ`-module `A`
localized at the integers prime to `T`, whose elements are fractions `a / s` with `s` prime to
`T`. It is `A ⊗ ℤ_T` up to canonical isomorphism; `A_(p)` is `LocalizationAt {p} A`.

Original citation: May, Ponto, More Concise Algebraic Topology, §5.1.
See more: Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467, §8; May, What precisely
are E∞ ring spaces and E∞ ring spectra?, arXiv:0903.2813.
See more: Schwede, Symmetric spectra, p. 300, prose.
Original citation: Riehl, Categorical Homotopy Theory, p. 198.
See more: Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467, §8, opening notation and
prose; May, What precisely are E∞ ring spaces and E∞ ring spectra?, arXiv:0903.2813.
Original citation: May, Ponto, More Concise Algebraic Topology, 0.0.4.
See more: May, Localization and completion (lecture slides, 3 Aug 2020), slides 2–4, 45; May, What
precisely are E∞ ring spaces and E∞ ring spectra?, arXiv:0903.2813.
Catalogue: ht-def-localization-of-an-abelian-group-at-a-set-of-primes.
Catalogue: ht-not-localization-and-completion-of-an-abelian-group. -/
abbrev LocalizationAt (T : Set ℕ) (A : Type*) [AddCommGroup A] : Type _ :=
  LocalizedModule (Int.primeToSubmonoid T) A

/-- The localization map `φ : A → A_T`, `a ↦ a / 1` (the usual `a ↦ a ⊗ 1`), universal among
homomorphisms from `A` to `T`-local groups.

Original citation: May, Ponto, More Concise Algebraic Topology, §5.1.
See more: Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467, §8; Christensen, Opie,
Rijke, Scoccola, Localization in Homotopy Type Theory, arXiv:1807.04155.
See more: Schwede, Symmetric spectra, p. 300, prose.
Original citation: Riehl, Categorical Homotopy Theory, p. 198.
See more: Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467, §8;
Christensen–Opie–Rijke–Scoccola, Localization in Homotopy Type Theory, arXiv:1807.04155.
Original citation: May, Ponto, More Concise Algebraic Topology, 0.0.4.
See more: Christensen–Opie–Rijke–Scoccola, Localization in Homotopy Type Theory, arXiv:1807.04155.
Catalogue: ht-def-localization-of-an-abelian-group-at-a-set-of-primes. -/
noncomputable def toLocalizationAt (T : Set ℕ) (A : Type*) [AddCommGroup A] :
    A →+ LocalizationAt T A :=
  (LocalizedModule.mkLinearMap _ A).toAddMonoidHom

/-- The `p`-adic completion `Â_p = lim_n A / pⁿA` of an abelian group `A`: the adic completion of
the `ℤ`-module `A` at the ideal `(p)`. For `p` prime, `ℤ^_p` is the additive group of `ℤ_p`.

Original citation: May, Ponto, More Concise Algebraic Topology, 0.0.4.
See more: Stacks Project, Tag 00M9, with R = Z, I = (p); May, Localization and completion (lecture
slides, 3 Aug 2020).
Catalogue: ht-not-localization-and-completion-of-an-abelian-group. -/
abbrev PAdicCompletion (p : ℕ) (A : Type*) [AddCommGroup A] : Type _ :=
  AdicCompletion (Ideal.span {(p : ℤ)}) A

/-- The `T`-adic completion `Â_T = ∏_{p ∈ T} Â_p` of an abelian group `A`, the product of its
`p`-adic completions over the primes `p ∈ T`. For `T = ∅` it is the trivial group.

Original citation: May, Ponto, More Concise Algebraic Topology, 0.0.4.
See more: May, Localization and completion (lecture slides, 3 Aug 2020), slides 2–4, 45; May, What
precisely are E∞ ring spaces and E∞ ring spectra?, arXiv:0903.2813.
Catalogue: ht-def-localization-of-an-abelian-group-at-a-set-of-primes. -/
abbrev TAdicCompletion (T : Set ℕ) (A : Type*) [AddCommGroup A] : Type _ :=
  ∀ p : {p : ℕ // p.Prime ∧ p ∈ T}, PAdicCompletion p A

end AddCommGroup

namespace PadicInt

/-- The profinite ring `Ẑ_T = ∏_{p ∈ T} ℤ_p`, the product of the rings of `p`-adic integers over
the primes `p ∈ T`, with the product ring structure and topology. For `T = ∅` it is the zero ring.

Original citation: May, Ponto, More Concise Algebraic Topology, §10.1.4.
See more: May, Localization and completion (lecture slides, 3 Aug 2020), slide 45; Lenstra, Galois
theory for schemes; Sharifi, Abstract Algebra, Definition 10.6.29.
Catalogue: ht-not-the-profinite-ring-zhatt-product-of-zp-over-p-in-t. -/
abbrev ProdPrimes (T : Set ℕ) : Type :=
  ∀ p : {p : ℕ // p.Prime ∧ p ∈ T}, @PadicInt p.1 ⟨p.2.1⟩

end PadicInt
