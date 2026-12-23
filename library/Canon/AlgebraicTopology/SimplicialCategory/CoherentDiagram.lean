import Canon.AlgebraicTopology.SimplicialCategory.DwyerKan
import Canon.AlgebraicTopology.SimplicialCategory.Spaces
import Canon.AlgebraicTopology.SimplicialObject.Bar
import Canon.AlgebraicTopology.HomotopyColimit.Basic.Resolution
import Mathlib.AlgebraicTopology.ModelCategory.Basic
import Mathlib.AlgebraicTopology.ModelCategory.FibrantObjectHomotopy
import Mathlib.CategoryTheory.Localization.Resolution

universe w v u v' u'

open CategoryTheory Limits Opposite MonoidalCategory TypeCat HomotopicalAlgebra

open Simplicial
namespace CategoryTheory

variable {S : Type u}

/-- The objects `S` of the simplicial category presented by a simplicial object `I` in `Cat(S)`.
See more: Groth, A short course on ∞-categories, p. 25, prose.
Original citation: Riehl, Categorical Homotopy Theory, §16.3.
See more: Riehl, Homotopical categories: from model categories to (∞,1)-categories, arXiv:1904.00886,
§6.2 prose and Definition 6.2.2; recalled in §7.2 after Theorem 7.2.2; Lurie, Higher Topos Theory,
arXiv:math/0608040, Definition 1.1.4.1.
See more: Dugger, A primer on homotopy colimits, Definition 16.8.
See more: Dugger, A primer on homotopy colimits, §16.1, p. 69, prose.
Catalogue: ht-def-homotopy-coherent-diagram-3. -/
@[nolint unusedArguments]
def CategoryOn.SimplicialObj (_ : SimplicialObject (CategoryOn.{w} S)) : Type u := S

/-- The simplicial category of `I`: mapping spaces `homSSet I s t`, composition levelwise.
See more: Groth, A short course on ∞-categories, p. 25, prose.
Original citation: Riehl, Categorical Homotopy Theory, §16.3.
See more: Riehl, Homotopical categories: from model categories to (∞,1)-categories, arXiv:1904.00886,
§6.2 prose and Definition 6.2.2; recalled in §7.2 after Theorem 7.2.2; Lurie, Higher Topos Theory,
arXiv:math/0608040, Definition 1.1.4.1.
See more: Dugger, A primer on homotopy colimits, Definition 16.8.
See more: Dugger, A primer on homotopy colimits, §16.1, p. 69, prose.
Catalogue: ht-def-homotopy-coherent-diagram-3. -/
instance (I : SimplicialObject (CategoryOn.{w} S)) :
    EnrichedCategory SSet.{w} (CategoryOn.SimplicialObj I) where
  Hom s t := CategoryOn.homSSet I s t
  id s := { app k := ↾fun _ => 𝟙 (show (I.obj k).Obj from s)
            naturality _ _ θ := by ext; exact ((I.map θ).map_id s).symm }
  comp s t r := { app k := ↾fun p => (p.1 ≫ p.2 : @Quiver.Hom (I.obj k).Obj _ s r)
                  naturality _ _ θ := by ext p; exact ((I.map θ).map_comp p.1 p.2).symm }
  id_comp s t := by ext k f; exact Category.id_comp (obj := (I.obj k).Obj) f
  comp_id s t := by ext k f; exact Category.comp_id (obj := (I.obj k).Obj) f
  assoc s t r q := by ext k ⟨f, g, h⟩; exact Category.assoc (obj := (I.obj k).Obj) f g h

/-- A homotopy coherent diagram of shape `A` in `M` is a simplicially enriched functor
`C_*A → M` (`coh(A, M)`). Here `C_*A = FU•A` is the resolution `R` of `A` by free categories
in `Cat(ob A)` (`PointedGraphOn.FreeBarResolution`).
See more: Groth, A short course on ∞-categories, p. 25, prose.
Original citation: Riehl, Categorical Homotopy Theory, §16.3.
See more: Riehl, Homotopical categories: from model categories to (∞,1)-categories, arXiv:1904.00886,
§6.2 prose and Definition 6.2.2; recalled in §7.2 after Theorem 7.2.2; Lurie, Higher Topos Theory,
arXiv:math/0608040, Definition 1.1.4.1.
See more: Dugger, A primer on homotopy colimits, Definition 16.8.
See more: Dugger, A primer on homotopy colimits, §16.1, p. 69, prose.
Catalogue: ht-def-homotopy-coherent-diagram-3. -/
abbrev HomotopyCoherentDiagram {A : Type u} [SmallCategory A]
    (R : PointedGraphOn.FreeBarResolution (CategoryOn.mk ‹SmallCategory A›))
    (M : Type u') [EnrichedCategory SSet.{u} M] : Type _ :=
  EnrichedFunctor SSet.{u} (CategoryOn.SimplicialObj R.toAugmented.left) M

end CategoryTheory

namespace HomotopicalAlgebra
variable {M : Type u} [Category.{v} M] [ModelCategory M]

/-- A cosimplicial resolution of `x`: Reedy cofibrant `X̃` with levelwise weak equivalences to `cx`.
See more: Groth, A short course on ∞-categories, p. 21, prose.
See more: Dugger, A primer on homotopy colimits, Part 3, introduction, unnumbered prose.
Catalogue: ht-def-homotopy-function-complex. -/
structure CosimplicialResolution (x : M) where
  /-- The cosimplicial object `X̃`. -/
  obj : CosimplicialObject M
  /-- The latching objects `Lⁿ X̃`, the matching objects of `X̃.op`, exist. -/
  [hasMatching : ∀ n : ℕ, HasWeightedLimit (∂Δ[n] : SSet.{0}) obj.op]
  /-- The map `X̃ ⟶ cx`. -/
  π : obj ⟶ (CosimplicialObject.const M).obj x
  /-- Each `X̃ⁿ ⟶ x` is a weak equivalence. -/
  weakEquivalence_π (n : SimplexCategory) : WeakEquivalence (π.app n)
  /-- Reedy cofibrancy: every latching map `Lⁿ X̃ ⟶ X̃ⁿ` is a cofibration; as in
  `CosimplicialFrame`, it is the `unop` of the matching map of `X̃.op` (Reedy/Latching). -/
  cofibration_latchingMap (n : ℕ) : Cofibration (SimplicialObject.matchingMap n obj.op).unop

attribute [instance] CosimplicialResolution.hasMatching

/-- A fibrant approximation `y ⟶ Ŷ`: a weak equivalence to a fibrant object. This is Mathlib's
right resolution of `y` along the inclusion of fibrant objects: `X₁` is `Ŷ`, `w` is `y ⟶ Ŷ`.
See more: Groth, A short course on ∞-categories, p. 21, prose.
See more: Dugger, A primer on homotopy colimits, Part 3, introduction, unnumbered prose.
Catalogue: ht-def-homotopy-function-complex. -/
abbrev FibrantApproximation (y : M) := (FibrantObject.localizerMorphism M).RightResolution y

/-- The (left) homotopy function complex `Map_M(x, y)`, `n ↦ M(X̃ⁿ, Ŷ)`, for resolutions `X̃`, `Ŷ`.
See more: Groth, A short course on ∞-categories, p. 21, prose.
See more: Dugger, A primer on homotopy colimits, Part 3, introduction, unnumbered prose.
Catalogue: ht-def-homotopy-function-complex. -/
def homotopyFunctionComplex {x y : M} (X : CosimplicialResolution x)
    (Y : FibrantApproximation y) : SSet.{v} :=
  X.obj.op ⋙ yoneda.obj Y.X₁.obj

end HomotopicalAlgebra
