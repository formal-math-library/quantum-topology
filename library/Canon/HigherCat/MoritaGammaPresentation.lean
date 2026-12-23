import Canon.HigherCat.MoritaGamma
import Canon.HigherCat.NFoldLooping
import Canon.InfinityCat.ClassifyingDiagram

/-!
# Presentations of the symmetric monoidal Morita category and underlying objects

The symmetric monoidal higher Morita category of a symmetric monoidal infinity-category `S` is a
completion of the `Γ`-object of composite algebras of `S`.  An `n`-fold loop of composite algebras
at a unit is an `n`-fold bimodule between iterated units, that is, an object of `S` without further
structure.  This file keeps the completion as data, so that a composite algebra names a cell of the
Morita category, and says which object of `S` underlies an `n`-fold loop.

## Main definitions

* `HigherCat.wholeValue z`: the value of a map at the whole grid, an object of `S`.
* `HigherCat.MoritaGammaPresentation q n B`: a `Γ`-object of composite algebras with a map that
  exhibits `B` as its completion.
* `HigherCat.MoritaGammaPresentation.values`: the values of the composite algebras.
* `HigherCat.MoritaGammaPresentation.IsUnderlyingObject`: the object of `S` under an `n`-fold loop.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace HigherCat

open InfinityCat

variable {n : ℕ} {V : SSet.{u}}

/-- The value of a point `z` of a level `K = (I, [j])` of the space of all maps to the first power of
a symmetric monoidal infinity-category `V` at the whole grid `I`: the first map of the chain `z` is
evaluated at the identity of `I`, and the family of objects of `V` found there at the identity of
`⟨1⟩`. -/
noncomputable def wholeValue {K : Fin (n + 1) → SimplexCategory}
    (z : (((gammaAmbient V n).obj (1 : ℕ)).obj (op K)) _⦋0⦌) : V _⦋0⦌ :=
  let 𝒜 := (homVertexEquiv (NDelta.over.{u} ((initFunctor n).obj K)) _).symm
    (((homVertexEquiv (stdSimplex.{u}.obj (K (Fin.last n))) _).symm z).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 0))
  ((homVertexEquiv (gammaUnder.{u}.obj (op (1 : ℕ))) V).symm
    (𝒜.app (op ⦋0⦌) (nerveEquiv.symm (op (Over.mk (𝟙 _))))).1).app (op ⦋0⦌)
      (nerveEquiv.symm (Under.mk (𝟙 _)))

/-- A *presentation* of a functor `B` from Segal's category `Γ` to `(n + 1)`-uple simplicial spaces
as the symmetric monoidal higher Morita category of a symmetric monoidal infinity-category
`q : V ⟶ N(Fin_*)` with good relative tensor products: the data whose existence defines
`HigherCat.IsMoritaGamma q n B`.  The `Γ`-object `algebras` is the one of composite algebras of `q`,
as a part of the `Γ`-object of all maps to the powers of `q`, so it is determined by `q` up to a
unique isomorphism over the latter.  The map `toCategory` exhibits every value of `B` as a
completion of the fold Segal space underlying the composite algebras.

See more: haugseng-higher-morita p.70 ; haugseng-higher-morita p.69
See more: lurie-classification-tft-cobordism-hypothesis p.88

Convention: as in `IsMoritaGamma`; a structure, so that composite algebras name cells of `B`. -/
structure MoritaGammaPresentation (q : V ⟶ NFin.{u}) (n : ℕ)
    (B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)) where
  /-- The `Γ`-object of composite algebras. -/
  algebras : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)
  /-- The inclusion of the composite algebras in all maps to the powers of `q`. -/
  toMaps : algebras ⟶ gammaAmbient V n
  /-- The map to `B` from the fold Segal spaces underlying the composite algebras. -/
  toCategory : algebras ⋙ underlyingSegal (n + 1) ⟶ B
  /-- The map `q` is a symmetric monoidal infinity-category. -/
  isSymmetricMonoidal : InfinityCat.IsSymmetricMonoidal q
  /-- The underlying monoidal infinity-category has good relative tensor products. -/
  hasGoodRelativeTensorProducts : ∀ (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
    IsDeltaOfSymmetric q r → HasGoodRelativeTensorProducts r
  /-- The image of `toMaps` consists, in each power and each shape, of the composite algebras. -/
  isAlgEmbedding : ∀ (m : SegalGamma) (K : Fin (n + 1) → SimplexCategory),
    Mono ((toMaps.app m).app (op K)) ∧
      Subcomplex.range ((toMaps.app m).app (op K)) =
        (algLevel (deltaPower.proj q n m) ((initFunctor n).obj K) (K (Fin.last n))).image
          (((algAmbient n).map (deltaPower q n m).ι).app (op K))
  /-- Every value of `B` is the completion of the underlying fold Segal space. -/
  isCompletion : ∀ m, IsCompletion (toCategory.app m)

/-- The values of the composite algebras from which the cells of `X⟨1⟩` are made.  An object of the
first power of `q` over `I` is a family of objects of `V` over the smash products of the pointed
sets under `⟨1⟩` with the cells of `I`; its value is the member at `⟨1⟩` itself, an object of `V`
over the cells of `I`, and determines it up to equivalence.  So a chain of composite algebras of
shape `I` goes to the chain of its maps from the nerve of the opposite of `Δⁿ_{/I}` to `V`.

Convention: the first power of q stands for q; it is used for its strict functoriality on Segal's category Γ.

See more: standard textbooks -/
noncomputable def MoritaGammaPresentation.values {q : V ⟶ NFin.{u}}
    {X : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)} (M : MoritaGammaPresentation q n X) :
    (M.algebras ⋙ underlyingSegal (n + 1)).obj (1 : ℕ) ⟶ (algAmbient n).obj V :=
  (underlyingSegalCounit (n + 1)).app (M.algebras.obj (1 : ℕ)) ≫ M.toMaps.app (1 : ℕ) ≫
    (algAmbient n).map (fst _ (NDelta.{u} n) ≫
      lift (SSet.const (nerveEquiv.symm (Under.mk (𝟙 (FinPtd.ofGamma.{u}.obj (1 : ℕ)))))) (𝟙 _) ≫
        (ihom.ev (gammaUnder.{u}.obj (op (1 : ℕ)))).app V)

namespace MoritaGammaPresentation

variable {q : V ⟶ NFin.{u}} {B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)}

/-- A `Γ`-object with a presentation is a Morita `Γ`-object. -/
theorem isMoritaGamma (M : MoritaGammaPresentation q n B) : IsMoritaGamma q n B :=
  ⟨M.isSymmetricMonoidal, M.hasGoodRelativeTensorProducts, M.algebras, M.toCategory,
    ⟨M.toMaps, M.isAlgEmbedding⟩, M.isCompletion⟩

/-- Let `M` present `B` as the Morita category of `q`, let `S` be the infinity-category underlying
`q`, and let `γ` be an object of the `n`-fold looping, at an object `e` over `⟨0⟩`, of the fold Segal
spaces underlying the composite algebras: an `n`-fold endomorphism of the unit, before completion.
Its cell is a composite algebra of shape `([1], …, [1])` whose faces are unit algebras, so that
its value at the whole grid, an `n`-fold bimodule over units, is an object of `S` without further
structure.  The object `s` of `S`, an object of the classifying diagram of `S`, *underlies* `γ` if it
is this value.

See more: lurie-classification-tft-cobordism-hypothesis p.89

Convention: the source's equivalence from the `n`-fold endomorphisms of the unit to `S` sends an endomorphism to its underlying object; the looping keeps the paths from the faces of the cell to the unit. -/
def IsUnderlyingObject (M : MoritaGammaPresentation q n B)
    {e : ((M.algebras ⋙ underlyingSegal (n + 1)).obj (0 : ℕ)).Obj}
    (γ : ((nFoldLoopGamma n (M.algebras ⋙ underlyingSegal (n + 1)) e).obj (1 : ℕ)).Obj)
    (s : ((classifyingDiagram (underlying q : SSet.{u})).obj (op ⦋0⦌)) _⦋0⦌) : Prop :=
  (((homVertexEquiv _ _).symm s.1).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)).1 =
    wholeValue (((((underlyingSegalCounit (n + 1)).app (M.algebras.obj (1 : ℕ)) ≫
      M.toMaps.app (1 : ℕ))).app _).app (op ⦋0⦌)
        ((NUpleSimplicialSpace.iteratedLooping.toCell n _ _ (fun _ => ⦋0⦌)).app (op ⦋0⦌) γ))

end MoritaGammaPresentation

end HigherCat
