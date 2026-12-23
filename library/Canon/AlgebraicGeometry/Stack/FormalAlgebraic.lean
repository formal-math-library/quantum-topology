import Canon.AlgebraicGeometry.Stack.Basic
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.CategoryTheory.Bicategory.Grothendieck
import Mathlib.CategoryTheory.Category.Preorder

universe u u'

open CategoryTheory Bicategory Opposite AlgebraicGeometry Pseudofunctor.CoGrothendieck

namespace CategoryTheory.Pseudofunctor

variable {Y : Scheme.{u}} (F : LocallyDiscrete (Over Y)ᵒᵖ ⥤ᵖ Cat.{u, u'})

/-- An affine formal algebraic space `U = colim_λ T_λ` with a morphism `U → X`: a directed
system of affine schemes `T_λ` over `Y` whose transition maps are thickenings (surjective closed
immersions), with compatible objects `x_λ ∈ X(T_λ)`, i.e. a functor `J ⥤ ∫ᶜ F`.
See more: The Stacks Project, Tag 0AHW.
Catalogue: nt-def-formal-algebraic-stack. -/
structure IndAffineChart where
  /-- The directed index set. -/
  J : Type u
  [preorder : Preorder J]
  [isDirected : IsDirected J (· ≤ ·)]
  [nonempty : Nonempty J]
  /-- The levels `x_λ : T_λ → X` and the transitions `T_λ → T_μ` over `X`. -/
  diagram : J ⥤ ∫ᶜ F
  isAffine (j : J) : IsAffine (diagram.obj j).base.left
  isClosedImmersion {i j : J} (h : i ⟶ j) : IsClosedImmersion (diagram.map h).base.left
  surjective {i j : J} (h : i ⟶ j) : Surjective (diagram.map h).base.left

attribute [instance] IndAffineChart.preorder IndAffineChart.isDirected IndAffineChart.nonempty

variable {F} in
/-- The 2-fibre product `U ×_X T` of a chart `U = colim_λ T_λ` with `t : T → X`, represented by
a scheme. Each `T_λ ×_X T` is represented by a terminal span `T_λ ← ω_λ → T` in `∫ᶜ F`, and the
scheme `W → T` is the colimit of the `ω_λ`: monomorphisms `ω_λ → W` over `T`, compatible with
the transition maps, through one of which every morphism `Spec R → W` factors.
See more: A.6 (representable by algebraic spaces), narrowed to schemes.
Catalogue: nt-def-formal-algebraic-stack. -/
structure IndAffineChart.FibreProduct (U : F.IndAffineChart) (τ : ∫ᶜ F) where
  /-- The representing object `ω_λ` of `T_λ ×_X T`. -/
  level (j : U.J) : ∫ᶜ F
  /-- The projection `ω_λ → T_λ`. -/
  fst (j : U.J) : level j ⟶ U.diagram.obj j
  /-- The projection `ω_λ → T`. -/
  snd (j : U.J) : level j ⟶ τ
  existsUnique_lift (j : U.J) {σ : ∫ᶜ F} (a : σ ⟶ U.diagram.obj j) (b : σ ⟶ τ) :
    ∃! k : σ ⟶ level j, k ≫ fst j = a ∧ k ≫ snd j = b
  /-- The scheme `W = U ×_X T`. -/
  W : Scheme.{u}
  /-- The projection `W → T`. -/
  toBase : W ⟶ τ.base.left
  /-- The inclusion `ω_λ → W`. -/
  incl (j : U.J) : (level j).base.left ⟶ W
  mono_incl (j : U.J) : Mono (incl j)
  incl_toBase (j : U.J) : incl j ≫ toBase = (snd j).base.left
  incl_comp {i j : U.J} (h : i ⟶ j) (k : level i ⟶ level j)
    (hfst : k ≫ fst j = fst i ≫ U.diagram.map h) (hsnd : k ≫ snd j = snd i) :
    k.base.left ≫ incl j = incl i
  exists_factor (R : CommRingCat.{u}) (g : Spec R ⟶ W) :
    ∃ (j : U.J) (g' : Spec R ⟶ (level j).base.left), g' ≫ incl j = g

/-- A formal atlas of `X`: affine formal algebraic spaces `Uᵢ → X` such that `∐ Uᵢ → X` is
representable (here: by schemes), smooth and surjective. For every `t : T → X` each
`Uᵢ ×_X T → T` is smooth, and together they cover `T`.
See more: A.6.
Catalogue: nt-def-formal-algebraic-stack. -/
structure FormalAtlas where
  /-- The index set of the charts. -/
  I : Type u
  /-- The charts `Uᵢ → X`. -/
  chart : I → F.IndAffineChart
  /-- The fibre products `Uᵢ ×_X T`. -/
  fibreProduct (i : I) (τ : ∫ᶜ F) : (chart i).FibreProduct τ
  smooth (i : I) (τ : ∫ᶜ F) : Smooth (fibreProduct i τ).toBase
  exists_mem_range (τ : ∫ᶜ F) (p : τ.base.left) :
    ∃ (i : I) (w : (fibreProduct i τ).W), (fibreProduct i τ).toBase w = p

/-- `X` is a formal algebraic stack over `Y`: an fppf stack in groupoids over `Y`
admitting a morphism `U → X` from a formal algebraic space which is representable by algebraic
spaces (here: by schemes), smooth and surjective.
See more: A.6.
Catalogue: nt-def-formal-algebraic-stack. -/
class IsFormalAlgebraicStack : Prop extends F.IsStack (Scheme.fppfTopology.over Y) where
  isGroupoid (T : Over Y) : IsGroupoid (F.obj (.mk (op T)))
  nonempty_formalAtlas : Nonempty F.FormalAtlas

end CategoryTheory.Pseudofunctor
