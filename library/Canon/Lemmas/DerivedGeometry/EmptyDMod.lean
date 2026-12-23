import Canon.AlgebraicTopology.Quasicategory.Stable
import Canon.DerivedGeometry.DeRham
import Canon.Lemmas.DerivedGeometry.AlgebraLocus
import Canon.Lemmas.InfinityCat.TrivialFibrationSpan

/-!
# D-modules on a prestack without points

On a prestack without points the quasi-coherent sheaves, and so the D-modules, form a simplicial
set with one simplex in each degree, so that the single D-module is a zero object.

## Main definitions and results

* `DerivedGeometry.emptyLocus k`: such a prestack.
* `SSet.isZeroVertex_of_subsingleton`: the vertex of such a simplicial set is a zero vertex.
* `DerivedGeometry.Prestack.isZeroVertex_dmod_of_isEmpty`,
  `DerivedGeometry.Prestack.nonempty_dmod_of_isEmpty`.
-/

universe u

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace SSet

variable {X : SSet.{u}}

/-- Maps into a simplicial set with at most one simplex in each degree agree. -/
theorem hom_eq_of_subsingleton (h : ∀ d, Subsingleton (X.obj d)) {Z : SSet.{u}} (f g : Z ⟶ X) :
    f = g :=
  NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun _ => (h d).elim _ _)

/-- In a simplicial set with one simplex in each degree every vertex is a zero vertex. -/
theorem isZeroVertex_of_subsingleton (h : ∀ d, Subsingleton (X.obj d)) (v : X _⦋0⦌) :
    IsZeroVertex X v := by
  have hX : ∀ {Z : SSet.{u}} (f g : Z ⟶ X), f = g := fun f g => hom_eq_of_subsingleton h f g
  have key : ∀ x y : X _⦋0⦌, trivialFibrations (toUnit (homSpace X x y)) := fun x y => by
    let s : 𝟙_ SSet.{u} ⟶ (ihom Δ[1]).obj X :=
      MonoidalClosed.curry (toUnit _ ≫ SSet.const v)
    have : IsIso (toUnit (homSpace X x y)) := by
      refine ⟨⟨pullback.lift s (stdSimplex.isTerminalObj₀.from _)
        (CartesianMonoidalCategory.hom_ext _ _ (hX _ _) (hX _ _)),
          pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _), toUnit_unique _ _⟩⟩
      exact MonoidalClosed.uncurry_injective (hX _ _)
    exact trivialFibrations_of_isIso _
  exact ⟨fun w => key v w, fun w => key w v⟩

end SSet

namespace DerivedGeometry

/-- The prestack of the algebras with an impossible property. -/
abbrev emptyLocus (k : Type u) [CommRing k] : Prestack k :=
  algebraLocus (fun _ => False) fun _ _ _ h => h

/-- It has no points. -/
theorem isEmpty_points_emptyLocus {k : Type u} [CommRing k] (d : SimplexCategoryᵒᵖ) :
    IsEmpty ((emptyLocus k).points.obj d) :=
  ⟨fun x => x.2 (SimplexCategory.const ⦋0⦌ d.unop 0)⟩

end DerivedGeometry

namespace DerivedGeometry.Prestack

open SSet

variable {k : Type u} [CommRing k] {Y : Prestack k}

/-- A map out of the product with the dg points of a prestack without points is unique. -/
theorem hom_ihom_dgPoints_ext (hY : ∀ d, IsEmpty (Y.points.obj d)) {Z X : SSet.{u + 1}}
    (f g : Z ⟶ (ihom (dgPoints Y : SSet.{u + 1})).obj X) : f = g := by
  refine MonoidalClosed.uncurry_injective (NatTrans.ext (funext fun d =>
    ConcreteCategory.hom_ext _ _ fun x => ?_))
  exact ((hY d).false x.1.1.1).elim

/-- The points of the de Rham prestack of a prestack without points are none. -/
theorem isEmpty_points_deRham (hY : ∀ d, IsEmpty (Y.points.obj d)) (d : SimplexCategoryᵒᵖ) :
    IsEmpty ((deRham Y).points.obj d) :=
  ⟨fun x => (hY d).false x.1.1⟩

variable [Algebra ℚ k]

/-- On a prestack without points there is one simplex of quasi-coherent sheaves in each degree. -/
theorem subsingleton_qcoh_of_isEmpty (hY : ∀ d, IsEmpty (Y.points.obj d))
    (d : SimplexCategoryᵒᵖ) : Subsingleton ((QCoh Y : SSet.{u + 1}).obj d) := by
  induction d using Opposite.rec with | op n => ?_
  refine ⟨fun x y => Subtype.ext (Subtype.ext (Prod.ext ?_ ?_))⟩
  · exact SSet.yonedaEquiv.symm.injective (hom_ihom_dgPoints_ext hY _ _)
  · have h := congrArg (fun m => m.app (op n)) (InfinityCat.fibre_ι_comp (qcohProj Y)
      (InfinityCat.NFin.pt.{u + 1} 1))
    exact (ConcreteCategory.congr_hom h x).trans (ConcreteCategory.congr_hom h y).symm

/-- On a prestack without points every D-module is a zero object. -/
theorem isZeroVertex_dmod_of_isEmpty (hY : ∀ d, IsEmpty (Y.points.obj d))
    (M : (DMod Y : SSet.{u + 1}) _⦋0⦌) : IsZeroVertex (DMod Y : SSet.{u + 1}) M :=
  isZeroVertex_of_subsingleton (subsingleton_qcoh_of_isEmpty (isEmpty_points_deRham hY)) M

/-- A prestack without points has a D-module. -/
theorem nonempty_dmod_of_isEmpty (hY : ∀ d, IsEmpty (Y.points.obj d)) :
    Nonempty ((DMod Y : SSet.{u + 1}) _⦋0⦌) := by
  have hK : ∀ d, IsEmpty ((dgPoints (deRham Y) : SSet.{u + 1}).obj d) := fun d =>
    ⟨fun x => (isEmpty_points_deRham hY d).false x.1.1⟩
  let s : (dgPoints (deRham Y) : SSet.{u + 1}) ⟶ moduleFamily k :=
    { app := fun d => ↾fun x => (hK d).elim x
      naturality := fun d _ _ => ConcreteCategory.hom_ext _ _ fun x => (hK d).elim x }
  refine ⟨⟨⟨(InfinityCat.homVertexEquiv _ _ s, InfinityCat.NFin.pt.{u + 1} 1),
    ?_, fun v e => (hK _).elim e⟩, (InfinityCat.vertex_mem_fibre_iff _ _ _).2 rfl⟩⟩
  exact SSet.yonedaEquiv.symm.injective (hom_ihom_dgPoints_ext (isEmpty_points_deRham hY) _ _)

end DerivedGeometry.Prestack

end
