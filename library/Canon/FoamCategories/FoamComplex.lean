/-
The sl_n foam complexes of coloured framed link diagrams.
-/
import Canon.FoamCategories.LadderComplex
import Canon.FoamCategories.Foamation

/-!
# The `sl_n` foam complex of a coloured link diagram

* `FoamCat.foamComplex`: the complex of a diagram at a stage, for a foamation.
* `FoamCat.IsWebComplex`: a bounded complex of sums of webs.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Bicategory

namespace FoamCat

variable {k : Type u} [CommRing k] {n s : ℕ}
  {Φ : Pseudofunctor (CategorifiedGl k (2 * s)) (NFoam k n)}

/-- The complex `⟦D⟧` of Queffelec and Rose of a coloured link diagram at the stage `s`, for a
foamation `Φ` of `gl_{2s}`: the complex `FoamCat.ladderComplex` of a tangle diagram in the case
without ends, so the horizontal composite of the images of the complexes of the layers, a bounded
complex of direct summands of sums of shifted webs from the object of `s` labels `n` and `s`
labels `0` to itself, with the foams of degree zero as morphisms.  At every large stage there is a
foamation, and all of them give `D` the same complex up to isomorphism
(`FoamCat.exists_foamComplex_iso`).  The complexes of tangles with ends are the values of
`FoamCat.ladderComplex`.

See more: queffelec-rose-athfraksl-n-foam p.185
See more: queffelec-rose-athfraksl-n-foam p.186
See more: queffelec-rose-athfraksl-n-foam p.182
Convention: `Φ` is `Φ_n`: `IsFoamation` fixes its values on weights, words, generators; proved: one exists, over every `k` (`foamComplex_source_case`), all give isomorphic complexes (`foamComplex_independent`); stages: `FitsStage` for `s - 2`, else unused; first layer first; idempotents split. -/
def foamComplex (hΦ : IsFoamation n Φ) (D : LinkDiagram n) :
    CochainComplex
      (Idempotents.Karoubi (Φ.obj (glWeight k (stageWeight s ([] : List (Strand n)))) ⟶
        Φ.obj (glWeight k (stageWeight s ([] : List (Strand n)))))) ℤ :=
  (ladderComplex hΦ D.1 D.2).1

/-- `K` is a bounded complex in the additive closure of the webs between two objects: finitely many
of its terms are non-zero and each of them is a formal sum of shifted webs, not only a direct
summand of one. Up to isomorphism these are exactly the bounded complexes in the category of the
formal sums of shifted webs and foams of degree zero (`FoamCat.isWebComplex_iff_exists_iso`).

See more: queffelec-rose-athfraksl-n-foam p.178
See more: queffelec-rose-athfraksl-n-foam p.180
Convention: 1-morphisms of `nFoam` are formal sums of shifted webs; `K` lives in the category with images of idempotents adjoined, where `foamComplex` takes values, and its terms are such sums up to isomorphism. -/
structure IsWebComplex {a b : NFoam k n} (K : CochainComplex (Idempotents.Karoubi (a ⟶ b)) ℤ) :
    Prop where
  /-- Only finitely many terms are not zero. -/
  finite : {i : ℤ | ¬ Limits.IsZero (K.X i)}.Finite
  /-- Every term is a formal sum of shifted webs. -/
  exists_iso : ∀ i : ℤ, ∃ W : a ⟶ b, Nonempty ((Idempotents.toKaroubi (a ⟶ b)).obj W ≅ K.X i)

end FoamCat

end
