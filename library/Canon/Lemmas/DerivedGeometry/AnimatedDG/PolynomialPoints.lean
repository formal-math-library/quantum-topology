import Canon.Lemmas.DerivedGeometry.AnimatedDG.PointsAtObject
import Canon.Lemmas.DerivedGeometry.AnimatedDG.PolynomialCycles
import Canon.Lemmas.DerivedGeometry.AnimatedDG.StrictCocone
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.CycleMaps
import Canon.Lemmas.InfinityCat.SpacesComponents

/-!
# The points of polynomial algebras are discrete

Over a `ℚ`-algebra every cycle of degree zero of a polynomial algebra with forms is a constant.
The spaces of points of a polynomial algebra are thus the discrete spaces of maps of polynomial
algebras, naturally in both of them.

## Main definitions and results

* `DerivedGeometry.constantPoints`: the maps of polynomial algebras as constant points.
* `DerivedGeometry.polynomialPointsIn`, `DerivedGeometry.polynomialPointsOut`: the two natural
  transformations from the discrete spaces of maps to the spaces of points.
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- The maps from `b` to `a`, as constant points of `a` at `b`. -/
def constantPoints (a b : PolynomialAlgebraCat k) :
    discreteKanComplex.obj (b ⟶ a) ⟶
      (cyclePoints ((polynomialInclusion k).obj a).1).obj (op b) :=
  ObjectProperty.homMk
    { app := fun l => ↾fun (g : b.Ring →ₐ[k] a.Ring) => (tautologicalPoint a l).comp g
      naturality := fun {l l'} θ => by
        apply ConcreteCategory.hom_ext
        intro g
        exact (congrArg (fun h : a.Ring →ₐ[k] _ => h.comp (show b.Ring →ₐ[k] a.Ring from g))
          (map_tautologicalPoint a θ).symm).trans (AlgHom.comp_assoc _ _ _) }

/-- The constant points are all the points. -/
theorem isIso_constantPoints [Algebra ℚ k] (a b : PolynomialAlgebraCat k) :
    IsIso (constantPoints a b).hom := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro l
  rw [isIso_iff_bijective]
  let e := AlgEquiv.ofBijective _ (bijective_tautologicalPoint a l)
  show Function.Bijective fun g : b.Ring →ₐ[k] a.Ring => e.toAlgHom.comp g
  exact ⟨fun g g' h => AlgHom.ext fun x => e.injective (DFunLike.congr_fun h x),
    fun g => ⟨e.symm.toAlgHom.comp g, AlgHom.ext fun x => e.apply_symm_apply _⟩⟩

/-- The constant points give a homotopy equivalence. -/
theorem isHomotopyEquivalence_constantPoints [Algebra ℚ k] (a b : PolynomialAlgebraCat k) :
    IsHomotopyEquivalence (constantPoints a b).hom :=
  have := isIso_constantPoints a b
  isHomotopyEquivalence_of_isIso _

/-- The maps into a polynomial algebra give its spaces of points, naturally in the algebra at
which they are taken. -/
def polynomialPointsIn (a : PolynomialAlgebraCat k) :
    yoneda.obj a ⋙ discreteKanComplex ⟶ cyclePoints ((polynomialInclusion k).obj a).1 where
  app b := constantPoints a b.unop
  naturality _ _ _ := rfl

/-- The maps out of a polynomial algebra give the spaces of points at it, naturally in the
algebras of which they are taken. -/
def polynomialPointsOut (b : PolynomialAlgebraCat k) :
    coyoneda.obj (op b) ⋙ discreteKanComplex ⟶
      polynomialInclusion k ⋙ CoherentNerve.underlying (enrichedPointsAt b) where
  app a := constantPoints a b
  naturality a a' f := by
    apply ObjectProperty.hom_ext
    ext l g
    refine AlgHom.ext fun x => Subtype.ext ?_
    exact (congrArg (fun h : CommDGAlgCat.ofAlgebra k a.Ring ⟶ _ => h.hom.toAlgHom _)
      (constants_tensorFormsHom (polynomialMap f) l)).symm

end DerivedGeometry
