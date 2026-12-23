import Canon.AlgebraicGeometry.Perverse.Verdier
import Canon.Lemmas.ComplementaryLemmas.FourFunctors.Arrow

/-!
# A formalism in which the dualizing complex is not the constant sheaf

The formalism of four functors of one map `f : false ⟶ true`, with vector spaces as coefficients
and `f_! = f^! = 0`. The constant sheaf of `false` is `ℚ` and its dualizing complex is `0`; on the
point `true` both are `ℚ`.
-/

open CategoryTheory Limits MonoidalCategory Pretriangulated Triangulated
open scoped ZeroObject

noncomputable section

namespace ComplementaryLemmas.Vanishing

/-- The functor of vector spaces with value `0`. -/
def zeroFunctor : Vec ⥤ Vec := (Functor.const Vec).obj 0

/-- The values of `zeroFunctor` are zero. -/
theorem isZero_zeroFunctor (V : Vec) : IsZero (zeroFunctor.obj V) := isZero_zero Vec

instance : zeroFunctor.CommShift ℤ := trivialCommShift zeroFunctor

instance : zeroFunctor.IsTriangulated where
  map_distinguished T _ := by
    refine isomorphic_distinguished _ (contractible_distinguished (0 : Vec)) _ ?_
    exact Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) ((isZero_zero Vec).iso (isZero_zero Vec))
      ((isZero_zero Vec).eq_of_src _ _) ((isZero_zero Vec).eq_of_src _ _)
      ((isZero_zero Vec).eq_of_src _ _)

/-- The zero functor is adjoint to itself. -/
def zeroAdj : zeroFunctor ⊣ zeroFunctor :=
  Adjunction.mkOfUnitCounit
    { unit := 0
      counit := 0
      left_triangle := by ext V; exact (isZero_zero Vec).eq_of_src _ _
      right_triangle := by ext V; exact (isZero_zero Vec).eq_of_src _ _ }

/-- The formalism of four functors of one map with `f_! = f^! = 0`. -/
def model : FourFunctorFormalism Bool (fun _ => Vec) := Arrow.formalism zeroAdj

/-- The map `false ⟶ true`. -/
abbrev arrow : false ⟶ true := homOfLE (by decide)

/-- The point is `true`. -/
theorem terminal_eq : (⊤_ Bool) = true := le_antisymm le_top (leOfHom (terminal.from true))

/-- The unit `ℚ` is not zero. -/
theorem not_isZero_unit : ¬ IsZero (𝟙_ Vec) := fun h =>
  one_ne_zero (@Subsingleton.elim ℚ (ModuleCat.subsingleton_of_isZero h) 1 0)

/-- The sheaf `f^! ℚ` of `false`, for the map `f` to the point, is zero. -/
theorem isZero_pullbackShriek :
    IsZero ((model.pullbackShriek (terminal.from false)).obj (𝟙_ Vec)) := by
  have key : ∀ (T : Bool) (t : false ⟶ T), T = true →
      IsZero ((model.pullbackShriek t).obj (𝟙_ Vec)) := by
    rintro T t rfl
    exact isZero_zeroFunctor _
  exact key _ _ terminal_eq

/-- The dualizing complex of `false` is zero. -/
theorem isZero_dualizingComplex : IsZero (model.dualizingComplex false) := isZero_pullbackShriek

/-- The dualizing complex of the point is `ℚ`. -/
theorem dualizingComplex_true : model.dualizingComplex true = 𝟙_ Vec := by
  have key : ∀ (T : Bool) (t : true ⟶ T), T = true →
      (model.pullbackShriek t).obj (𝟙_ Vec) = 𝟙_ Vec := by
    rintro T t rfl
    rfl
  exact key _ _ terminal_eq

end ComplementaryLemmas.Vanishing
