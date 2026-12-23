import Canon.Bridge.Proofs.HigherCat.PointedMorita.Ambient.GlueFamilies
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.PairArrow
import Canon.Lemmas.HigherCat.HoPullbackFibrationFst

/-!
# Composite algebras over a glued shape and homotopy fibre products

For a monomorphism of shapes `r : X' ⟶ X` the composite algebras over two copies of `X` glued
along `X'` map to the homotopy fibre product of those over `X` with themselves over those over
`X'`, by a levelwise weak equivalence, natural in finite pointed sets and in the indices.

## Main definitions

* `Canon.SymmetricMonoidalQuasicategory.gluePsi`
* `Canon.SymmetricMonoidalQuasicategory.glueFoldMap`,
  `Canon.SymmetricMonoidalQuasicategory.glueSwapMap`

## Main results

* `Canon.SymmetricMonoidalQuasicategory.isWeakEquivalence_gluePsi`
-/

open CategoryTheory Limits Opposite Simplicial HomotopicalAlgebra
open SSet.modelCategoryQuillen
open HigherCat (hoPullbackFunctor)

universe u

namespace Canon.SymmetricMonoidalQuasicategory

variable (S : SymmetricMonoidalQuasicategory.{u}) {ρ : ℕ} (n : ℕ) {X X' : SSet.{0}} (r : X' ⟶ X)
  (p : X ⟶ nerve (MultiSimplex ρ)ᵒᵖ)
  (hgood : HasGoodEnRelativeTensorProducts (S.underlyingEn 1)) (hn : 1 ≤ n)

/-- Composite algebras over the shape as ones over the glued shape with two equal sides. -/
noncomputable def glueFoldMap : (S.shapeAlgebras p).moritaGamma n ⟶
    (S.shapeAlgebras (glueFold r ≫ p)).moritaGamma n :=
  S.shapeMoritaMap n hgood hn p (glueFold r)

/-- The exchange of the sides of composite algebras over the glued shape. -/
noncomputable def glueSwapMap : (S.shapeAlgebras (glueFold r ≫ p)).moritaGamma n ⟶
    (S.shapeAlgebras (glueFold r ≫ p)).moritaGamma n :=
  S.shapeMoritaMap n hgood hn (glueFold r ≫ p) (glueSwap r)

/-- The first side of the doubling is the identity. -/
theorem glueFoldMap_glueFst :
    S.glueFoldMap n r p hgood hn ≫ S.glueFst n r p hgood hn = 𝟙 _ :=
  NatTrans.ext (funext fun _ ↦ SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
    Subtype.ext (NerveSection.ext (funext fun _ ↦ funext fun _ ↦ rfl)))

/-- The first side after the exchange is the second. -/
theorem glueSwapMap_glueFst :
    S.glueSwapMap n r p hgood hn ≫ S.glueFst n r p hgood hn = S.glueSnd n r p hgood hn :=
  S.shapeMoritaMap_comp hgood hn (glueSwap r) (glueInl r)

/-- The doubling is invariant under the exchange. -/
theorem glueFoldMap_glueSwapMap :
    S.glueFoldMap n r p hgood hn ≫ S.glueSwapMap n r p hgood hn = S.glueFoldMap n r p hgood hn :=
  eq_of_heq (S.shapeMoritaMap_congr hgood hn (q := p)
    (show glueSwap r ≫ glueFold r = glueFold r from rfl))

/-- The second side of the doubling is the identity. -/
theorem glueFoldMap_glueSnd :
    S.glueFoldMap n r p hgood hn ≫ S.glueSnd n r p hgood hn = 𝟙 _ := by
  rw [← S.glueSwapMap_glueFst n r p hgood hn, ← Category.assoc, glueFoldMap_glueSwapMap,
    glueFoldMap_glueFst]

/-- Restriction along the identity is the identity. -/
theorem shapeMoritaMap_id {Y : SSet.{0}} (q : Y ⟶ nerve (MultiSimplex ρ)ᵒᵖ) :
    S.shapeMoritaMap n hgood hn q (𝟙 Y) = 𝟙 _ :=
  NatTrans.ext (funext fun _ ↦ SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
    Subtype.ext (NerveSection.ext (funext fun _ ↦ funext fun _ ↦ rfl)))

/-- Exchanging twice changes nothing. -/
theorem glueSwapMap_glueSwapMap :
    S.glueSwapMap n r p hgood hn ≫ S.glueSwapMap n r p hgood hn = 𝟙 _ :=
  (S.shapeMoritaMap_comp hgood hn (glueSwap r) (glueSwap r)).trans
    ((eq_of_heq (S.shapeMoritaMap_congr hgood hn (q := glueFold r ≫ p)
      (φ := glueSwap r ≫ glueSwap r) (φ' := 𝟙 (glueShape r)) (glueSwap_glueSwap r))).trans
      (S.shapeMoritaMap_id n hgood hn (glueFold r ≫ p)))

/-- The comparison of composite algebras over the glued shape with the homotopy fibre product. -/
noncomputable def gluePsi : (S.shapeAlgebras (glueFold r ≫ p)).moritaGamma n ⟶
    hoPullbackFunctor (S.shapeMoritaMap n hgood hn p r) (S.shapeMoritaMap n hgood hn p r) :=
  hoPullbackFunctor.lift (S.glueFst_comp_eq r p hgood hn)

/-- **The comparison is a weak equivalence at every finite pointed set and index.** -/
theorem isWeakEquivalence_gluePsi [Mono r] (x : SegalGamma × (MultiSimplex (n + 1))ᵒᵖ) :
    HigherCat.IsWeakEquivalence ((S.gluePsi n r p hgood hn).app x) :=
  have := S.fibration_shapeMoritaMap (p := p) hgood hn r x
  HigherCat.isWeakEquivalence_hoPullback_lift_of_fibration_fst
    (S.isPullback_glueFst_glueSnd (r := r) hgood hn x)

end Canon.SymmetricMonoidalQuasicategory
