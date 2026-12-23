import Canon.AlgebraicTopology.Spectrum.PowerOperation.Tate
import Canon.AlgebraicTopology.Spectrum.PowerOperation.Tate.EquivariantNorm

universe u w

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial
  OnePoint

namespace EInfinityRingSpace
variable {P : Operad.EInfinityPair.{u}} (A : EInfinityRingSpace P)

/-- An étale extension of an `E∞` ring `S` with `π₀ S = ℤ_p` that is `ℤ_p → W(F_{p^n})` on `π₀`
(`n = 0` gives `W(F_p)`) and `p`-complete (each `πₖ` is `p`-adically complete).

For the `p`-complete sphere `S = Ω^∞S_p^∧` it is the ring `S_{W(F_{p^n})}` of spherical Witt vectors
of the source.  That `S` is this sphere is left to the user, not asked for here: over the discrete
ring `S = ℤ_p` the extension is the ordinary ring of Witt vectors, which is not spherical.
See more: Nikolaus–Scholze, On topological cyclic homology, p. 99-100, prose (Example IV.1.2(ii)).
Catalogue: ht-def-the-e-infinity-ring-spectrum-s-w-f-p-n-unramified-extension. -/
structure SphericalWittVectors (p : ℕ) [Fact p.Prime] (n : ℕ) (S : EInfinityRingSpace P) where
  ring : EInfinityRingSpace P
  unit : S.Hom ring
  flat : unit.FlatStructure
  etale : flat.φ.hom.Etale
  pi0Sphere : flat.R.ring ≃+* ℤ_[p]
  pi0 : flat.S.ring ≃+* WittVector p (GaloisField p n)
  pi0_unit : ∀ a, pi0 (flat.φ.hom a) = padicToWitt p n (pi0Sphere a)
  isPComplete : IsAdicComplete (Ideal.span {(p : flat.S.ring)}) flat.S.ring ∧
    ∀ k, IsAdicComplete (Ideal.span {(p : flat.S.ring)}) (flat.N k).mod

end EInfinityRingSpace

namespace SSet
variable {O : SSet.{u}} {q : O ⟶ finPointedNerve.{u}} [(underlyingCategory q).Quasicategory]
  {p : ℕ} {H : LocalSystemHomology (nerve (SingleObj (FinPointed.cyclicGroup.{u} p)))
    (underlyingQCat q)}

/-- Lurie's construction of the Frobenius `φ̃_p : R ⟶ (R ⊗ ⋯ ⊗ R)^{tC_p} ⟶ R^{tC_p}` of an `E∞`-ring
`R` with an action of `C_p`: the Tate diagonal `Δ_p` followed by `m̃^{tC_p}` for the norm map
`m̃ : r₁ ⊗ ⋯ ⊗ r_p ↦ ∏ᵢ σⁱ(rᵢ)`, where `σ` is the generator of `C_p`.

`ring` is the `E∞`-ring structure, on which `C_p` acts, and `norm` is `m̃` as a map of objects with
an action of `C_p`. That `m̃` is a map of `E∞`-rings is not recorded.
See more: Nikolaus–Scholze, On topological cyclic homology, p. 115, prose (attributed to Jacob Lurie).
Catalogue: ht-con-lurie-s-norm-type-construction-of-the-frobenius-for-e-infini. -/
structure NormFrobenius (T : PFoldTateConstruction q p H)
    (Δp : ((ihom (underlyingCategory q)).obj (underlyingCategory q)) _⦋1⦌)
    (R : (underlyingCategory q) _⦋0⦌) where
  isTateDiagonal : IsTateDiagonal T Δp
  /-- `R` with its action of `C_p`. -/
  action : ((ihom (nerve (SingleObj (FinPointed.cyclicGroup.{u} p)))).obj
    (underlyingCategory q)) _⦋0⦌
  action_base : (evalAt _ (baseVertex _)).app _ action = R
  /-- The `E∞`-ring structure of `R`. -/
  [ring : ComplementaryLemmas.CommAlgebraStructure q action]
  /-- The norm map `m̃`. -/
  norm : ((ihom (nerve (SingleObj (FinPointed.cyclicGroup.{u} p)))).obj
    (underlyingCategory q)) _⦋1⦌
  norm_src : faceOf 1 norm = (curry T.power.tensor).app _ R
  norm_tgt : faceOf 0 norm = action
  [isNorm : ComplementaryLemmas.IsEquivariantNorm T.power ⟨p - 1, Nat.sub_lt T.prime.pos one_pos⟩
    ring.algebra (uncurry (yonedaEquiv.symm norm))]
  /-- `R ⟶ (R ⊗ ⋯ ⊗ R)^{tC_p} ⟶ R^{tC_p}`. -/
  composite : (underlyingCategory q) _⦋2⦌
  composite_diagonal : faceOf 2 composite = (evalAt _ R).app _ Δp
  composite_norm : faceOf 0 composite = (homOfVertex (faceOf 0 T.can)).app _ norm

/-- The Frobenius `φ̃_p : R ⟶ R^{tC_p}`.
See more: Nikolaus–Scholze, On topological cyclic homology, p. 115, prose (attributed to Jacob Lurie).
Catalogue: ht-con-lurie-s-norm-type-construction-of-the-frobenius-for-e-infini. -/
noncomputable def NormFrobenius.frobenius {T : PFoldTateConstruction q p H} {Δp R}
    (F : NormFrobenius T Δp R) : (underlyingCategory q) _⦋1⦌ :=
  faceOf 1 F.composite
end SSet
