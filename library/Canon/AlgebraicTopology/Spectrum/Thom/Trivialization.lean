import Canon.AlgebraicTopology.Spectrum.Thom.RLine

universe u v

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial SSet

noncomputable section

namespace CoordinateFree.LSmashStructure.SAlgebra.ModInfinityCategory

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {𝕃 : Monad (Spectrum.{u, v} (IndexingSet.univ : IndexingSet U))} {L : LSmashStructure 𝕃}
  {R : L.SAlgebra} (𝓜 : R.ModInfinityCategory)

/-- `R-triv` in the source's point-case notation: `R_X-triv = (R_X-line)_{/R_X}` at the terminal
Kan complex `X = Δ⁰`, the trivialized objects of `Fun((Δ⁰)^op, R-line)`.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, An ∞-categorical approach to R-line bundles, §2.4,
p. 11, prose before Definition 2.16.
Catalogue: ht-not-notation-r-triv-for-the-terminal-object. -/
abbrev pointTrivializedLines : SSet := 𝓜.trivializedLineBundles Δ[0]

/-- `ι : R-triv ⟶ R-line` in the source's point-case notation: `ι_X` at `X = Δ⁰`, followed by
the identification `R_{Δ⁰}-line = Fun((Δ⁰)^op, R-line) ⟶ R-line`, evaluation at the point.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, An ∞-categorical approach to R-line bundles, §2.4,
p. 11, prose before Definition 2.16.
Catalogue: ht-not-notation-r-triv-for-the-terminal-object. -/
def pointTrivializedLinesι : 𝓜.pointTrivializedLines ⟶ (𝓜.lines : SSet) :=
  𝓜.trivializedLineBundlesProj Δ[0] ≫
    evalAt (𝓜.lines : SSet) (opObjEquiv.symm (stdSimplex.obj₀Equiv.symm 0))

variable {𝓜} in
/-- A *trivialization* of a bundle of `R`-lines `f : X^op ⟶ R-line`: a factorization of `f`
through `ι : R-triv ⟶ R-line` up to coherent homotopy, i.e. a map `X^op ⟶ R-triv` with an
equivalence in `Fun(X^op, R-line)` from the composite `X^op ⟶ R-triv ⟶ R-line` to `f`.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, An ∞-categorical approach to R-line bundles, §2.4,
p. 11, diagram (2.15).
Catalogue: ht-def-trivialization-of-a-map-to-r-line. -/
structure LineBundle.Trivialization {X : SSet} (f : 𝓜.LineBundle X) where
  /-- The lift `X^op ⟶ R-triv`: a line at each point of `X` with an equivalence to `R`. -/
  lift : X.op ⟶ 𝓜.trivializedLines
  /-- The homotopy: an edge of `Fun(X^op, R-line)` from `ι ∘ lift` to `f`. -/
  homotopy : Edge (diagramVertex (lift ≫ 𝓜.trivializedLinesForget)) (diagramVertex f)
  /-- The homotopy is an equivalence of functors `X^op ⟶ R-line`. -/
  isEquivalence : IsEquivalenceEdge homotopy.edge

/-- `ι_* : Fun(X^op, R-triv) ⟶ Fun(X^op, R-line)`, post-composition with the forgetful map
`ι : R-triv ⟶ R-line`; `Triv(f)` is its fibre over `f`. It is a fibration in the source because
`ι` is a Kan fibration and `Fun(X^op, -)` preserves Kan fibrations.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, An ∞-categorical approach to R-line bundles, §2.4,
Definition 2.16.
Catalogue: ht-def-space-of-trivializations-triv-f. -/
def trivializedLinesPostcomp (X : SSet) :
    (ihom X.op).obj 𝓜.trivializedLines ⟶ 𝓜.lineBundles X :=
  (ihom X.op).map 𝓜.trivializedLinesForget

variable {𝓜} in
/-- The *space of trivializations* `Triv(f)` of `f : X^op ⟶ R-line`: the fibre over the vertex
`f` of the fibration `ι_* : Fun(X^op, R-triv) ⟶ Fun(X^op, R-line)` of post-composition with
`ι`, as the subcomplex of `Fun(X^op, R-triv)` of simplices whose image is a degeneracy of `f`.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, An ∞-categorical approach to R-line bundles, §2.4,
Definition 2.16.
Catalogue: ht-def-space-of-trivializations-triv-f. -/
def LineBundle.trivializationSpace {X : SSet} (f : 𝓜.LineBundle X) :
    ((ihom X.op).obj 𝓜.trivializedLines).Subcomplex :=
  (Subcomplex.ofSimplex (diagramVertex f)).preimage (𝓜.trivializedLinesPostcomp X)

end CoordinateFree.LSmashStructure.SAlgebra.ModInfinityCategory
