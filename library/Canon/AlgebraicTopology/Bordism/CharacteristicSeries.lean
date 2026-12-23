import Canon.AlgebraicTopology.Bordism.Genus
import Mathlib.RingTheory.PowerSeries.Log

noncomputable section

open PowerSeries

namespace Bordism

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- The characteristic sequence `(bₙ)` of a characteristic series `K`, by
`log K(x) = -2 Σ_{n>0} bₙ xⁿ/n!`, so `bₙ = -(n!/2) [xⁿ] log K` (`b₀ = 0`; `bₙ = 0` for odd `n`
when `K` is even), with Mathlib's `PowerSeries.logOf K = (log A).subst (K - 1)` (a logarithm when
`K(0) = 1`). For `A = ℚ` it is `(b₂, b₄, …)` of a map `MSpin → KO`; for `A = ℚ⟦q⟧` it is
`(g₂, g₄, …)` of a representative of the class of a map `MO⟨8⟩ → tmf`.
See more: Hopkins, Algebraic topology and modular forms (ICM 2002), §6.2, prose (p. 300).
Catalogue: ht-def-characteristic-sequence-b2-b4-of-mspin-ko. -/
def characteristicSequence (K : A⟦X⟧) (n : ℕ) : A :=
  -((n.factorial : ℚ) / 2) • coeff n (logOf K)

/-- Milnor's `s`-numbers of a product `M⁴ᵏ × N⁴ˡ`: `s_λ[M × N] = Σ_{μ ∪ ν = λ} s_μ[M] s_ν[N]` over
`μ ⊢ k`, `ν ⊢ l` (from `s_λ(E ⊕ F) = Σ_{μ ∪ ν = λ} s_μ(E) s_ν(F)`, Milnor–Stasheff §16): the
product of rational bordism in `s`-number coordinates.
See more: Hopkins, Algebraic topology and modular forms (ICM 2002), §6.2, prose (p. 300).
Catalogue: ht-def-hirzebruch-genus-characteristic-series. -/
def sNumbersProd {k l : ℕ} (s : Nat.Partition k → ℚ) (t : Nat.Partition l → ℚ)
    (p : Nat.Partition (k + l)) : ℚ :=
  ∑ μν ∈ Finset.univ.filter (fun μν : Nat.Partition k × Nat.Partition l =>
    μν.1.parts + μν.2.parts = p.parts), s μν.1 * t μν.2

/-- A Hirzebruch genus: a ring homomorphism `Ω_* ⊗ ℚ → A` out of rational (oriented, equivalently
spin) bordism, with `Ω_{4k} ⊗ ℚ ≅ ℚ^{P(k)}` by `s`-numbers and `Ω_j ⊗ ℚ = 0` for `4 ∤ j`:
`ℚ`-linear in each degree `4k`, the point (`s_∅ = 1`) goes to `1`, and `φ(M × N) = φ(M) φ(N)`.
A map of ring spectra `MSpin → KO` gives one with `A = ℚ` (on `π_{4k}`, divided by the Bott
class through `π_{4k} KO ⊗ ℚ ≅ π_{4k} KU ⊗ ℚ`); a map `MO⟨8⟩ → tmf` gives one on string bordism,
extended to `Ω_*` by any value on the `p₁`-part, with `A = ℚ⟦q⟧`.
See more: Hopkins, Algebraic topology and modular forms (ICM 2002), §6.2, prose (p. 300).
Catalogue: ht-def-hirzebruch-genus-characteristic-series. -/
structure HirzebruchGenus (A : Type*) [CommRing A] [Algebra ℚ A] where
  /-- the genus in degree `4k`, as a function of the `s`-numbers `(s_λ)_{λ ⊢ k}` -/
  toFun : ∀ k, (Nat.Partition k → ℚ) →ₗ[ℚ] A
  map_one : toFun 0 (fun _ => 1) = 1
  map_mul : ∀ k l (s : Nat.Partition k → ℚ) (t : Nat.Partition l → ℚ),
    toFun (k + l) (sNumbersProd s t) = toFun k s * toFun l t

namespace HirzebruchGenus

variable (φ : HirzebruchGenus A)

/-- The characteristic series `K_φ(x) ∈ A⟦x⟧` of a genus: the even series with
`φ = ⟨Πᵢ K_φ(xᵢ), -⟩ = Σ_λ b_λ s_λ` (`b_λ = Πᵢ [x^{2λᵢ}] K_φ`, Hirzebruch), so
`[x^{2k}] K_φ = φ(δ_{(k)})`, the genus of the rational class whose only nonzero `s`-number is
`s_{(k)} = 1`; odd coefficients vanish and `K_φ(0) = φ(pt) = 1`.
See more: Hopkins, Algebraic topology and modular forms (ICM 2002), §6.2, prose (p. 300).
Catalogue: ht-def-hirzebruch-genus-characteristic-series. -/
def characteristicSeries : A⟦X⟧ :=
  PowerSeries.mk fun d =>
    if Even d then φ.toFun (d / 2) (Pi.single (Nat.Partition.indiscrete (d / 2)) 1) else 0

/-- The characteristic map on genera, `φ ↦ (b₂, b₄, …)`, `i ↦ b_{2i+2}` of `K_φ`; on
`π₀ E∞(MSpin, KO)` it is `[φ] ↦ characteristicMap` of the genus of `φ`.
See more: Hopkins, Algebraic topology and modular forms (ICM 2002), §6.2, prose (p. 300-301).
Catalogue: ht-con-the-characteristic-map-0-e-mspin-ko-b2-b4. -/
def characteristicMap (i : ℕ) : A :=
  characteristicSequence φ.characteristicSeries (2 * i + 2)

end HirzebruchGenus

/-- Even characteristic series `K(x) = Σ a_{2n} x^{2n}` with `K(0) = 1`, up to the exponential of
a quadratic function: `K ≈ K'` iff `K' = K · exp(a x²)`, i.e. `log K' = log K + a x²`, for some
`a ∈ A`.
See more: Hopkins, Algebraic topology and modular forms (ICM 2002), §6.2, prose (p. 302).
Catalogue: ht-def-characteristic-series-k-z-of-a-multiplicative-map-moh8i-tmf. -/
def quadraticExpSetoid (A : Type*) [CommRing A] [Algebra ℚ A] :
    Setoid {K : A⟦X⟧ // constantCoeff K = 1 ∧ ∀ n, Odd n → coeff n K = 0} where
  r K K' := ∃ a : A, logOf K'.1 = logOf K.1 + C a * X ^ 2
  iseqv := ⟨fun _ => ⟨0, by rw [map_zero, zero_mul, add_zero]⟩,
    fun ⟨a, h⟩ => ⟨-a, by rw [h, map_neg]; ring⟩,
    fun ⟨a, h⟩ ⟨b, h'⟩ => ⟨a + b, by rw [h', h, map_add]; ring⟩⟩

/-- The characteristic series of a multiplicative map `MO⟨8⟩ → tmf` lives here (with
`A = ℚ⟦q⟧`): even series `K(x) = Σ a_{2n} x^{2n}` with `K(0) = 1`, well-defined up to
multiplication by `exp(a x²)`, `a ∈ A`.
See more: Hopkins, Algebraic topology and modular forms (ICM 2002), §6.2, prose (p. 302).
Catalogue: ht-def-characteristic-series-k-z-of-a-multiplicative-map-moh8i-tmf. -/
def StringCharacteristicSeries (A : Type*) [CommRing A] [Algebra ℚ A] : Type _ :=
  Quotient (quadraticExpSetoid A)

/-- The characteristic series `K_φ` of the string genus `φ|_{MO⟨8⟩}` of a genus `φ`: the class of
`φ.characteristicSeries`; genera agreeing on string manifolds have the same class.
See more: Hopkins, Algebraic topology and modular forms (ICM 2002), §6.2, prose (p. 302).
Catalogue: ht-def-characteristic-series-k-z-of-a-multiplicative-map-moh8i-tmf. -/
def HirzebruchGenus.stringCharacteristicSeries (φ : HirzebruchGenus A) :
    StringCharacteristicSeries A :=
  Quotient.mk _ ⟨φ.characteristicSeries, by
      rw [← coeff_zero_eq_constantCoeff_apply, HirzebruchGenus.characteristicSeries, coeff_mk,
        if_pos Even.zero]
      show φ.toFun 0 (Pi.single (Nat.Partition.indiscrete 0) 1) = 1
      refine (congrArg (φ.toFun 0) (funext fun p => ?_)).trans φ.map_one
      rw [Subsingleton.elim p (Nat.Partition.indiscrete 0), Pi.single_eq_same],
    fun n hn => by
      rw [HirzebruchGenus.characteristicSeries, coeff_mk, if_neg (Nat.not_even_iff_odd.2 hn)]⟩

/-- The characteristic sequence `gₙ`, `n > 2`, of a class `K`: `log K = -2 Σ gₙ xⁿ/n!` on any
representative; independent of the factor `exp(a x²)`, which changes `g₂` only.
See more: Hopkins, Algebraic topology and modular forms (ICM 2002), §6.2, prose (p. 302).
Catalogue: ht-def-characteristic-sequence-g4-g6-of-a-multiplicative-map-moh8i. -/
def StringCharacteristicSeries.characteristicSequence (K : StringCharacteristicSeries A) (n : ℕ)
    (hn : 2 < n) : A :=
  Quotient.lift (s := quadraticExpSetoid A) (fun K => Bordism.characteristicSequence K.1 n)
    (fun K K' hK => by
      obtain ⟨a, h⟩ := hK
      simp only [Bordism.characteristicSequence, h, map_add, coeff_C_mul_X_pow,
        if_neg hn.ne', add_zero]) K

/-- The characteristic map on genera for `MO⟨8⟩ → tmf`, `φ ↦ (g₄, g₆, …)`, `i ↦ g_{2i+4}` of the
class of `K_φ` (for `A = ℚ⟦q⟧`, `g_{2n}` is the `q`-expansion of a form in `M_{2n} ⊗ ℚ`); on
`π₀ E∞(MO⟨8⟩, tmf)` it is `[φ] ↦ stringCharacteristicMap` of the genus of `φ`.
See more: Hopkins, Algebraic topology and modular forms (ICM 2002), §6.2, prose (p. 302).
Catalogue: ht-con-the-characteristic-map-0-e-moh8i-tmf-g2-g4. -/
def HirzebruchGenus.stringCharacteristicMap (φ : HirzebruchGenus A) (i : ℕ) : A :=
  φ.stringCharacteristicSeries.characteristicSequence (2 * i + 4) (by omega)

end Bordism
