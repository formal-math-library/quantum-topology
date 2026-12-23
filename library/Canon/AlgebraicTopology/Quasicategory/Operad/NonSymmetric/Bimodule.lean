import Canon.AlgebraicTopology.Quasicategory.Operad.NonSymmetric.Category
import Canon.AlgebraicTopology.SimplicialCategory.Homotopy

universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory

noncomputable section

namespace SSet

/-- The comparison map from the nerve of `Δᵒᵖ` made small in universe `u`,
`N(AsSmall Δᵒᵖ)`, to the lifted nerve `SSet.deltaOpNerve` of `Δᵒᵖ`. On `n`-simplices it forgets
the `AsSmall` wrapper; it is bijective on simplices.

See more: Haugseng, The higher Morita category of E_n-algebras, Lemma 4.10 (pdf p. 33).
Catalogue: qt-def-bimodule-in-a-monoidal-infinity-category. -/
def deltaOpNerveOfAsSmall : nerve (AsSmall.{u} SimplexCategoryᵒᵖ) ⟶ deltaOpNerve.{u} where
  app _ := ↾fun x => ULift.up (x ⋙ AsSmall.down)

/-- It is the
opfibration attached to `Hom(–, [1]) : Δᵒᵖ → Set`. The print's further claim (Lemma 4.10) that it
is a double ∞-category is not claimed here.
See more: Haugseng, The higher Morita category of E_n-algebras, Lemma 4.10 and its proof
(pdf p. 33).
Catalogue: qt-def-bimodule-in-a-monoidal-infinity-category. -/
def bimodulePatternProj : nerve (AsSmall.{u} (Over (⦋1⦌ : SimplexCategory))ᵒᵖ) ⟶ deltaOpNerve.{u} :=
  sliceForget ≫ deltaOpNerveOfAsSmall

/-- `Bimod(C) = Alg¹_{Δᵒᵖ_{/[1]}}(C)`: for a monoidal ∞-category `q : C^⊗ ⟶ N(Δᵒᵖ)`, a *bimodule in
`C`* is a `Δᵒᵖ_{/[1]}`-algebra in `C^⊗`, a functor `Δᵒᵖ_{/[1]} → C^⊗` over `Δᵒᵖ` carrying
coCartesian edges over inert maps to coCartesian edges over inert maps. The ∞-category of them is
the full simplicial subset of `Fun_{Δᵒᵖ}(Δᵒᵖ_{/[1]}, C^⊗)` on these functors.
The print assumes that `q` is a monoidal ∞-category (Definition 4.1); that assumption stands in
no binder here.
See more: Haugseng, The higher Morita category of E_n-algebras, Definition 4.12 (pdf p. 33), with
Definition 4.6 and the paragraph after Remark 4.9 (pdf pp. 31–32) for `Alg¹`.
Catalogue: qt-def-bimodule-in-a-monoidal-infinity-category. -/
def monoidalBimodules {C : SSet.{u}} (q : C ⟶ deltaOpNerve.{u}) :
    (relativeFunctorSpace bimodulePatternProj.{u} q).Subcomplex :=
  planarOperadAlgebras bimodulePatternProj q

/-- The comparison map from the lifted nerve `SSet.deltaOpNerve` of `Δᵒᵖ` to the nerve
`N(AsSmall Δᵒᵖ)`, inverse to `SSet.deltaOpNerveOfAsSmall` on simplices.

See more: Haugseng, The higher Morita category of E_n-algebras, Definition 5.43 (pdf p. 70).
Catalogue: qt-def-e-n-minus-1-monoidal-structure-on-bimodules. -/
def asSmallOfDeltaOpNerve : deltaOpNerve.{u} ⟶ nerve (AsSmall.{u} SimplexCategoryᵒᵖ) where
  app _ := ↾fun x => x.down ⋙ AsSmall.up

/-- The inclusion `Δᵒᵖ ⟶ Δᵒᵖ_{/[1]}` at the vertex `ε` of `[1]`, `[n] ↦ ([n] → {ε} ⊆ [1])`: the
two components of the map `Δᵒᵖ ⊔ Δᵒᵖ → Δᵒᵖ_{/[1]}` along which a bimodule restricts to its two
algebras. It is a section of `SSet.bimodulePatternProj`.
See more: Haugseng, The higher Morita category of E_n-algebras, Definition 5.43 (pdf p. 70), read
with Definition 4.12 (pdf p. 33).
Catalogue: qt-def-e-n-minus-1-monoidal-structure-on-bimodules. -/
def bimoduleEndpoint (ε : Fin 2) :
    deltaOpNerve.{u} ⟶ nerve (AsSmall.{u} (Over (⦋1⦌ : SimplexCategory))ᵒᵖ) :=
  asSmallOfDeltaOpNerve ≫ vertexRestrict ε

/-- `SSet.bimoduleEndpoint ε` is a section of the projection `Δᵒᵖ_{/[1]} ⟶ Δᵒᵖ`.

See more: Haugseng, The higher Morita category of E_n-algebras, Definition 5.43 (pdf p. 70).
Catalogue: qt-def-e-n-minus-1-monoidal-structure-on-bimodules. -/
theorem bimoduleEndpoint_comp_proj (ε : Fin 2) :
    bimoduleEndpoint.{u} ε ≫ bimodulePatternProj = 𝟙 _ :=
  rfl

/-- The restriction `Bimod(C) → Fun_{Δᵒᵖ}(Δᵒᵖ, C^⊗) × Fun_{Δᵒᵖ}(Δᵒᵖ, C^⊗)` of a bimodule to its two
algebras, along the inclusions of the vertices `0` and `1` of `[1]`.
See more: Haugseng, The higher Morita category of E_n-algebras, Definition 5.43 (pdf p. 70), the
case `n = 0`.
Catalogue: qt-def-e-n-minus-1-monoidal-structure-on-bimodules. -/
def monoidalBimodulesRestrict {C : SSet.{u}} (q : C ⟶ deltaOpNerve.{u}) :
    (monoidalBimodules q : SSet.{u}) ⟶
      relativeFunctorSpace (𝟙 deltaOpNerve.{u}) q ⊗ relativeFunctorSpace (𝟙 deltaOpNerve.{u}) q :=
  CartesianMonoidalCategory.lift
    ((monoidalBimodules q).ι ≫
      relativeFunctorSpace.precomp (bimoduleEndpoint 0) (bimoduleEndpoint_comp_proj 0) q)
    ((monoidalBimodules q).ι ≫
      relativeFunctorSpace.precomp (bimoduleEndpoint 1) (bimoduleEndpoint_comp_proj 1) q)

/-- `Bimod_{A,B}(C)`: for associative algebras `A`, `B` in a monoidal ∞-category
`q : C^⊗ ⟶ N(Δᵒᵖ)` (vertices of `Alg¹_{Δᵒᵖ}(C)`), the ∞-category of `A`-`B`-bimodules, the
pullback of `Bimod(C)` along `(A, B) : Δ[0] ⟶ Fun_{Δᵒᵖ}(Δᵒᵖ, C^⊗) × Fun_{Δᵒᵖ}(Δᵒᵖ, C^⊗)`. It is the
case `n = 0` of the source's pullback square (there `Δ^{0,op}` is a point and `Bimod^⊗(C)` is
`Bimod(C)`). The source's further hypotheses on `q` do not appear as binders here.
See more: Haugseng, The higher Morita category of E_n-algebras, Corollary 5.45 (pdf p. 71), the
case `n = 0`, with Definition 4.12 (pdf p. 33).
Catalogue: qt-def-e-n-minus-1-monoidal-structure-on-bimodules. -/
abbrev monoidalBimodulesOver {C : SSet.{u}} (q : C ⟶ deltaOpNerve.{u})
    (A B : (planarOperadAlgebras (𝟙 deltaOpNerve.{u}) q : SSet.{u}) _⦋0⦌) : SSet.{u} :=
  pullback (monoidalBimodulesRestrict q)
    (CartesianMonoidalCategory.lift (const (X := Δ[0]) A.1) (const (X := Δ[0]) B.1))

end SSet
