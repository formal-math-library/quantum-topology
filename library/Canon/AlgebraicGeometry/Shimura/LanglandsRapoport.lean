import Canon.AlgebraicGeometry.Shimura.IntegralModel
import Canon.NumberTheory.Motive.FakeMotive

set_option backward.isDefEq.respectTransparency.types false

universe u v

open CategoryTheory IsDedekindDomain SemidirectProduct
open scoped RestrictedProduct

noncomputable section

namespace AlgebraicGroup

variable {F : Type u} [Field F] (G : CommAlgCat.{u} F ⥤ GrpCat.{u}) (F' L' : Type u) [Field F']
  [Field L'] [Algebra F F'] [Algebra F' L'] [Algebra F L'] [IsScalarTower F F' L']

/-- The local split extension `E_G(ℓ) = G(L') ⋊ Γ'`, `Γ' = Aut_{F'}(L')` acting through
`Aut_F(L')` (`F = ℚ`, `F' = ℚ_ℓ`, `L' = ℚ_ℓᵃ`; `F' = ℝ`, `L' = ℂ` at `∞`).
See more: milne-intro-shimura-varieties, p. 144-145, prose.
See more: clay-harmonic-analysis-trace-formula, §16, unnumbered (p.369, ⸢Definition of X^ℓ(φ)⸣).
Catalogue: nt-def-the-set-x-isom-attached-to-p-e-g-at-a-prime-p. -/
abbrev localSplit : Type u :=
  G.obj (.of F L') ⋊[(galoisAut L' G).comp (AlgEquiv.restrictScalarsHom F)] (L' ≃ₐ[F'] L')

end AlgebraicGroup

namespace IsDedekindDomain.PrimeToFiniteAdeleRing

/-- The diagonal embedding `ℚ → 𝔸_f^p`: `ℚ → 𝔸_f` followed by forgetting the `p`-component.
See more: Milne, *Introduction to Shimura Varieties*, p. 144.
See more: Clay Math. Proc. 4 (Milne), §16, unnumbered (p. 369).
Catalogue: nt-con-the-sets-i-x-and-s-x-of-the-langlands-rapoport-set. -/
def algebraMap (p : HeightOneSpectrum ℤ) : ℚ →+* PrimeToFiniteAdeleRing ℤ ℚ p :=
  (RestrictedProduct.mapAlongRingHom _ _ Subtype.val Subtype.val_injective.tendsto_cofinite
    (fun _ => RingHom.id _) (.of_forall fun _ _ => id)).comp (FiniteAdeleRing.algebraMap ℤ ℚ)

/-- `𝔸_f^p` is a `ℚ`-algebra through the diagonal embedding `algebraMap p : ℚ → 𝔸_f^p`.
See more: Milne, *Introduction to Shimura Varieties*, p. 144.
See more: Clay Math. Proc. 4 (Milne), §16, unnumbered (p. 369).
Catalogue: nt-con-the-sets-i-x-and-s-x-of-the-langlands-rapoport-set. -/
instance (p : HeightOneSpectrum ℤ) : Algebra ℚ (PrimeToFiniteAdeleRing ℤ ℚ p) :=
  (algebraMap p).toAlgebra

end IsDedekindDomain.PrimeToFiniteAdeleRing

namespace ShimuraDatum

variable {G : CommAlgCat.{0} ℚ ⥤ GrpCat.{0}} {X : Type*} [MulAction (G.obj (.of ℚ ℚ)) X]
  (v : HeightOneSpectrum ℤ) (Kp : Subgroup (G.obj (.of ℚ (v.adicCompletion ℚ))))

/-- `S(x) = I(x) \ (X^p(x) × X_p(x))` for `x ∈ X`: `I(x) = Stab_{G(ℚ)}(x)`
(`MulAction.stabilizer`), `X^p(x) = G(𝔸_f^p)`, `X_p(x) = G(ℚ_p)/K_p`, with `I(x)` acting
diagonally on the left through `G(ℚ) → G(𝔸_f^p)` and `G(ℚ) → G(ℚ_p)`.
See more: Milne, *Introduction to Shimura Varieties*, p. 144.
See more: Clay Math. Proc. 4 (Milne), §16, unnumbered (p. 369).
Catalogue: nt-con-the-sets-i-x-and-s-x-of-the-langlands-rapoport-set. -/
def stabilizerQuotient (x : X) : Type _ :=
  Quot fun a b : G.obj (.of ℚ (PrimeToFiniteAdeleRing ℤ ℚ v)) ×
      (G.obj (.of ℚ (v.adicCompletion ℚ)) ⧸ Kp) =>
    ∃ q ∈ MulAction.stabilizer (G.obj (.of ℚ ℚ)) x,
      b.1 = (G.map (CommAlgCat.ofHom (Algebra.ofId ℚ _))).hom q * a.1 ∧
      b.2 = (G.map (CommAlgCat.ofHom (Algebra.ofId ℚ (v.adicCompletion ℚ)))).hom q • a.2

end ShimuraDatum

namespace LanglandsRapoport

open AlgebraicGroup

section Local

variable {F : Type u} [Field F] {G : CommAlgCat.{u} F ⥤ GrpCat.{u}} {F' L' : Type u} [Field F']
  [Field L'] [Algebra F F'] [Algebra F' L'] [Algebra F L'] [IsScalarTower F F' L']

/-- `X_ℓ(ψ) = Isom(ξ_ℓ, s)` for `s = ψ(ℓ) ∘ ζ_ℓ : Γ' → E_G(ℓ)` and `ξ_ℓ(τ) = (1, τ)`: the
`g ∈ G(L')` with `s = ad(g) ∘ ξ_ℓ`. `Aut(ξ_ℓ) = G(L')^{Γ'}` acts on the right, `Aut(s)` on the left.
See more: milne-intro-shimura-varieties, p. 144-145, prose.
See more: clay-harmonic-analysis-trace-formula, §16, unnumbered (p.369, ⸢Definition of X^ℓ(φ)⸣).
Catalogue: nt-def-the-set-x-isom-attached-to-p-e-g-at-a-prime-p. -/
def localIsom (s : (L' ≃ₐ[F'] L') →* localSplit G F' L') : Set (G.obj (.of F L')) :=
  {g | ∀ τ, s τ = inl g * inr τ * (inl g)⁻¹}

/-- The admissibility condition at `ℓ ≠ p, ∞`: `X_ℓ(ψ)` is nonempty, i.e. `ψ(ℓ) ∘ ζ_ℓ ≅ ξ_ℓ`.
See more: milne-intro-shimura-varieties, p. 146, prose.
Catalogue: nt-def-admissibility-condition-at-a-prime-ell-p-for-a-homomorphism. -/
def IsAdmissibleAtPrime (s : (L' ≃ₐ[F'] L') →* localSplit G F' L') : Prop :=
  (localIsom s).Nonempty

end Local

section PrimeTo

variable {F : Type u} [Field F] {G : CommAlgCat.{u} F ⥤ GrpCat.{u}} {ι : Type*}
  {F' L' : ι → Type u} [∀ i, Field (F' i)] [∀ i, Field (L' i)] [∀ i, Algebra F (F' i)]
  [∀ i, Algebra (F' i) (L' i)] [∀ i, Algebra F (L' i)] [∀ i, IsScalarTower F (F' i) (L' i)]

/-- `X^p(ψ)`: the restricted product over the places `ℓ ∈ ι` (the primes `ℓ ≠ p`) of the
`X_ℓ(ψ)` with respect to subsets `U_ℓ ⊆ X_ℓ(ψ)` (the compact open subspaces given by a judicious
choice of the `w_ℓ`, p. 139): families `(x_ℓ)` with `x_ℓ ∈ U_ℓ` for all but finitely many `ℓ`.
See more: milne-intro-shimura-varieties, p. 145, prose.
See more: clay-harmonic-analysis-trace-formula, §16, unnumbered (p.370, opening paragraph).
Catalogue: nt-def-the-g-a-f-p-torsor-x-p. -/
def primeToIsom (s : ∀ i, (L' i ≃ₐ[F' i] L' i) →* localSplit G (F' i) (L' i))
    (U : ∀ i, Set (localIsom (s i))) : Type _ :=
  Πʳ i, [localIsom (s i), U i]

end PrimeTo

section AtP

variable {F : Type u} [Field F] {G : CommAlgCat.{u} F ⥤ GrpCat.{u}} {L : Type u} [Field L]
  [Algebra F L]

/-- `X_p(ψ) = {g K ∈ G(L)/K | g⁻¹ b σ(g) ∈ K μ(p) K}`, for `K = G(O_L)`, `b = b(ψ)`, `σ` the
Frobenius of `L` and `μp = μ(p)`. Auxiliary: the set of the notion `X_p(φ)`.
See more: milne-intro-shimura-varieties, p. 146, prose.
Catalogue: nt-def-admissibility-condition-at-p-for-a-homomorphism-psi-p-e-g. -/
def affineDeligneLusztigSet (σ : L ≃ₐ[F] L) (K : Subgroup (G.obj (.of F L)))
    (b μp : G.obj (.of F L)) : Set (G.obj (.of F L) ⧸ K) :=
  (QuotientGroup.mk : G.obj (.of F L) → _ ⧸ K) ''
    {g | ∃ k ∈ K, ∃ k' ∈ K, g⁻¹ * b * galoisAut L G σ g = k * μp * k'}

/-- The admissibility condition at `p`: `X_p(ψ)` is nonempty.
See more: milne-intro-shimura-varieties, p. 146, prose.
Catalogue: nt-def-admissibility-condition-at-p-for-a-homomorphism-psi-p-e-g. -/
def IsAdmissibleAtP (σ : L ≃ₐ[F] L) (K : Subgroup (G.obj (.of F L)))
    (b μp : G.obj (.of F L)) : Prop :=
  (affineDeligneLusztigSet σ K b μp).Nonempty

end AtP

/-- The admissibility condition at `∞` on `s = ψ(∞) ∘ ζ_∞ : E_∞ → E_G(∞) = G(ℂ) ⋊ Gal(ℂ/ℝ)`:
`s` is isomorphic to some `ξ_h`, `h ∈ X` (Proposition 16.7), with `ξ_h(z) = (w_X(z), 1)` on
`ℂˣ ⊆ E_∞` (`w_X(z) = h_ℂ(z, z)⁻¹`, the weight) and `ξ_h(j) = (μ_h(-1)⁻¹, ι)`,
`μ_h(z) = h_ℂ(z, 1)`. `E_∞ = ℂˣ ⊔ ℂˣ j ⊆ ℍˣ` enters through `c : ℂˣ → E_∞` and `j`.
See more: milne-intro-shimura-varieties, p. 146, prose.
Catalogue: nt-def-admissibility-condition-at-infinity-for-a-homomorphism-psi-p. -/
def IsAdmissibleAtInfinity {G : CommAlgCat.{0} ℚ ⥤ GrpCat.{0}} (X : Set (ShimuraDatum.DeligneHom G))
    {E : Type*} [Group E] (c : ℂˣ →* E) (j : E) (s : E →* localSplit G ℝ ℂ) : Prop :=
  ∃ h ∈ X, ∃ ξ : E →* localSplit G ℝ ℂ, (∀ z, ξ (c z) = inl (h.complex (z, z))⁻¹) ∧
    ξ j = inl (h.complex (-1, 1))⁻¹ * inr Complex.conjAe ∧
    ∃ g, ∀ e, s e = inl g * ξ e * (inl g)⁻¹

section Global

variable {F : Type u} [Field F] {L : Type u} [Field L] [Algebra F L]
  {G H : CommAlgCat.{u} F ⥤ GrpCat.{u}} {P : GaloisGroupExtension L H}

/-- The global condition on `ψ : P → E_G`: `q ∘ ψ ≅ ψ_h` as homomorphisms `P → E_T`, for
`q = ν : G → T` (the quotient by `G^der`) and `ψ_h` the homomorphism attached to `μ_h` by (15.15).
See more: milne-intro-shimura-varieties, p. 146, prose.
Catalogue: nt-def-global-admissibility-condition-for-a-homomorphism-psi-p-e-g. -/
def IsGloballyAdmissible {D : CommAlgCat.{u} F ⥤ CommGrpCat.{u}}
    (ν : G ⟶ D ⋙ forget₂ CommGrpCat GrpCat)
    (ψ : P.Hom (AffineExtension.split L G).toGaloisGroupExtension)
    (ψh : P.Hom (AffineExtension.split L (D ⋙ forget₂ CommGrpCat GrpCat)).toGaloisGroupExtension) :
    Prop :=
  Nonempty (((FakeMotive.splitMap L ν).comp ψ).TwoCell ψh)

/-- `LR(G, X) = ⊔_ψ S(ψ)`, over representatives `ψ : P → E_G` of the isomorphism classes
(`Hom.TwoCell`) of admissible homomorphisms (`Adm`: the conditions at `∞`, `ℓ ≠ p`, `p` and the
global one), `S ψ` the set `S(ψ) = I(ψ) \ (X^p(ψ) × X_p(ψ))`.
See more: milne-intro-shimura-varieties, p. 146, prose.
See more: clay-harmonic-analysis-trace-formula, §16, unnumbered (p.371, ⸢The Langlands-Rapoport set⸣).
Catalogue: nt-con-langlands-rapoport-set. -/
def langlandsRapoportSet (Adm : P.Hom (AffineExtension.split L G).toGaloisGroupExtension → Prop)
    (S : P.Hom (AffineExtension.split L G).toGaloisGroupExtension → Type v) : Type _ :=
  Σ c : Quot fun ψ ψ' : {ψ // Adm ψ} => Nonempty (ψ.1.TwoCell ψ'.1), S c.out.1

end Global

end LanglandsRapoport
