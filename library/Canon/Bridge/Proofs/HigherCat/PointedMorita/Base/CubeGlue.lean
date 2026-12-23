import Canon.Bridge.Proofs.HigherCat.PointedMorita.Ambient.Gluing
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Induction.PairFibre
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Instance.Cells

/-!
# The kernel pair of restriction to a part of a shape, at one finite pointed set

For a monomorphism `r : X' ⟶ X` of shapes the composite algebras at `⟨1⟩` of algebras of the shape
`X` glued to itself along `X'` are, as uple Segal spaces, the homotopy fibre product of those of
`X` with themselves over those of `X'`, and the two restrictions to the copies have the
restriction along the fold as a common section.

## Main definitions and results

* `HigherCat.Bridge.shapeSpace`, `HigherCat.Bridge.shapeSpaceMap`
* `HigherCat.Bridge.foldSection`, `HigherCat.Bridge.glueSndSpace`
* `HigherCat.Bridge.isWeakEquivalence_lift_glueSndSpace`
-/

universe u

open CategoryTheory Simplicial Opposite
open Canon (MultiSimplex glueShape glueFold glueInl glueInr)

namespace HigherCat.Bridge

/-- The map at `⟨1⟩` of the uple simplicial spaces of a map of `Γ`-spaces. -/
abbrev valueMap {N : ℕ} {A B : Canon.GammaSpace.{u} N} (g : A ⟶ B) :
    (ofGammaSpace A).obj (1 : ℕ) ⟶ (ofGammaSpace B).obj (1 : ℕ) :=
  (Functor.curry.map g).app (toCanonGamma.obj (1 : ℕ))

variable (S : Canon.SymmetricMonoidalQuasicategory.{u}) (n : ℕ) {ρ : ℕ} {X : SSet.{0}}
  (p : X ⟶ nerve (MultiSimplex ρ)ᵒᵖ)

/-- The composite algebras at `⟨1⟩` of algebras of a shape, as an uple simplicial space. -/
noncomputable abbrev shapeSpace : NUpleSimplicialSpace.{u} (n + 1) :=
  (ofGammaSpace ((S.shapeAlgebras p).moritaGamma n)).obj (1 : ℕ)

variable (hgood : Canon.HasGoodEnRelativeTensorProducts (S.underlyingEn 1)) (hn : 1 ≤ n)

/-- Restriction along a map of shapes between the spaces of composite algebras at `⟨1⟩`. -/
noncomputable abbrev shapeSpaceMap {X' : SSet.{0}} (φ : X' ⟶ X) :
    shapeSpace S n p ⟶ shapeSpace S n (φ ≫ p) :=
  valueMap (S.shapeMoritaMap n hgood hn p φ)

variable {X' : SSet.{0}} (r : X' ⟶ X)

/-- Restriction along the fold, on the composite algebras of the shape. -/
noncomputable abbrev foldSection : shapeSpace S n p ⟶ shapeSpace S n (glueFold r ≫ p) :=
  valueMap (S.glueFoldMap n r p hgood hn)

/-- The first of the two algebras given by an algebra of the glued shape. -/
noncomputable abbrev glueFstSpace : shapeSpace S n (glueFold r ≫ p) ⟶ shapeSpace S n p :=
  valueMap (S.glueFst n r p hgood hn)

/-- The second of the two algebras given by an algebra of the glued shape. -/
noncomputable abbrev glueSndSpace : shapeSpace S n (glueFold r ≫ p) ⟶ shapeSpace S n p :=
  valueMap (S.glueSnd n r p hgood hn)

include hn hgood in
/-- The composite algebras of a shape are uple Segal spaces. -/
theorem isNUpleSegal_shapeSpace : IsNUpleSegal (shapeSpace S n p) :=
  isNUpleSegal_moritaGamma _ hn (S.hasGoodEnRelativeTensorProducts_shapeAlgebras hgood p n) _

include hn hgood in
/-- The spaces of composite algebras of a shape are Kan complexes. -/
theorem kanComplex_shapeSpace (K : (Fin (n + 1) → SimplexCategory)ᵒᵖ) :
    SSet.KanComplex ((shapeSpace S n p).obj K) :=
  S.kanComplex_moritaGamma_shapeAlgebras hgood hn (p := p) (Canon.SegalGamma.mk 1, K)

/-- The two restrictions to the copies agree on the common part. -/
theorem glueSndSpace_comp_eq :
    glueFstSpace S n p hgood hn r ≫ shapeSpaceMap S n p hgood hn r =
      glueSndSpace S n p hgood hn r ≫ shapeSpaceMap S n p hgood hn r :=
  NatTrans.ext (funext fun v =>
    NatTrans.congr_app (S.glueFst_comp_eq r p hgood hn) (Canon.SegalGamma.mk 1, v))

/-- Restriction along the fold is a section of restriction to the first copy. -/
theorem foldSection_comp_glueFstSpace :
    foldSection S n p hgood hn r ≫ glueFstSpace S n p hgood hn r = 𝟙 (shapeSpace S n p) :=
  NatTrans.ext (funext fun v =>
    NatTrans.congr_app (S.glueFoldMap_glueFst n r p hgood hn) (Canon.SegalGamma.mk 1, v))

/-- Restriction along the fold is a section of restriction to the second copy. -/
theorem foldSection_comp_glueSndSpace :
    foldSection S n p hgood hn r ≫ glueSndSpace S n p hgood hn r = 𝟙 (shapeSpace S n p) :=
  NatTrans.ext (funext fun v =>
    NatTrans.congr_app (S.glueFoldMap_glueSnd n r p hgood hn) (Canon.SegalGamma.mk 1, v))

variable [Mono r]

/-- The composite algebras of the glued shape are the homotopy fibre product of those of the shape
with themselves over those of the common part. -/
theorem isWeakEquivalence_lift_glueSndSpace (K : (Fin (n + 1) → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((hoPullbackFunctor.lift (glueSndSpace_comp_eq S n p hgood hn r)).app K) :=
  S.isWeakEquivalence_gluePsi n r p hgood hn (Canon.SegalGamma.mk 1, K)

end HigherCat.Bridge
