import Canon.DerivedGeometry.DG.Comparison
import Canon.DerivedGeometry.InvariantAlgebra

/-!
# The values of invariants along the animated algebras of a simplex of dg algebras

For a simplex of semifree dg algebras with vertices `Rᵢ`, the animated algebras of its vertices
have the spaces of points of the `Rᵢ`, and the values of an invariant of spaces act through the
maps of these spaces given by the values of the simplex at the paths without intermediate vertex.

* `DerivedGeometry.simplexAlgebra σ i`, `DerivedGeometry.simplexHom σ h`: vertices and maps.
* `DerivedGeometry.valuesFunctor_toAnimated_map`: the action on morphisms.
-/

universe u

open CategoryTheory Simplicial Opposite SimplicialCategory SSet InfinityCat

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {m : SimplexCategoryᵒᵖ}

/-- A simplex of dg algebras as a simplicial functor. -/
abbrev simplexFunctor (σ : (DGAlgebra k).obj m) :
    EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (m.unop.len + 1))))
      (SemifreeObj k) :=
  σ

/-- The algebra at a vertex of a simplex of dg algebras. -/
abbrev simplexAlgebra (σ : (DGAlgebra k).obj m) (i : Fin (m.unop.len + 1)) : SemifreeObj k :=
  (simplexFunctor σ).obj ⟨⟨i⟩⟩

/-- The map between two vertices of a simplex of dg algebras. -/
def simplexHom (σ : (DGAlgebra k).obj m) {i j : Fin (m.unop.len + 1)} (h : i ≤ j) :
    simplexAlgebra σ i ⟶ simplexAlgebra σ j :=
  (CoherentNerve.underlying (simplexFunctor σ)).map
    (CoherentNerve.edgePath (⟨i⟩ : ULift.{u} (Fin (m.unop.len + 1))) ⟨j⟩ h)

/-- The map of spaces of points given by a map `R ⊗ Ω(Δ^•) ⟶ S ⊗ Ω(Δ^•)` and a map of
polynomial algebras. -/
def pointsHom {R S : CommDGAlgCat.{u} k} (φ : tensorForms R ⟶ tensorForms S)
    {a b : (PolynomialAlgebraCat k)ᵒᵖ} (g : a ⟶ b) :
    (cyclePoints R).obj a ⟶ (cyclePoints S).obj b :=
  (homEquiv' _ _).symm (pointsMap (homEquiv' (tensorForms R) (tensorForms S) φ) g)

/-- The spaces of the animated algebras along a simplex are the spaces of points. -/
theorem kanObj_toAnimated (σ : (DGAlgebra k).obj m)
    (x : Fin (m.unop.len + 1) × (PolynomialAlgebraCat k)ᵒᵖ) :
    kanObj (simplexValues ((toAnimated k).app m σ)) x =
      (cyclePoints (simplexAlgebra σ x.1).1).obj x.2 :=
  rfl

variable {P : Kan.{u} ⥤ Type u} (hP : CoherentNerve.IsConstantOnEdges P)

/-- The values of an invariant act through the maps of spaces of points. -/
theorem valuesFunctor_toAnimated_map (σ : (DGAlgebra k).obj m)
    {x y : Fin (m.unop.len + 1) × (PolynomialAlgebraCat k)ᵒᵖ} (f : x ⟶ y) :
    (valuesFunctor hP (simplexValues ((toAnimated k).app m σ))).map f =
      P.map (pointsHom (simplexHom σ (leOfHom f.1)).1 f.2 :
        (cyclePoints (simplexAlgebra σ x.1).1).obj x.2 ⟶
          (cyclePoints (simplexAlgebra σ y.1).1).obj y.2) := by
  obtain ⟨l, hl, hl'⟩ := exists_kanHom (simplexValues ((toAnimated k).app m σ)) f
  refine (hl P hP).trans (congrArg P.map (ObjectProperty.hom_ext _ (eq_of_heq (hl'.trans ?_))))
  let e : ComposableArrows
      (AsSmall.{u + 1} (Fin (m.unop.len + 1) × (PolynomialAlgebraCat k)ᵒᵖ)) 1 :=
    (nerve.edgeMk ((AsSmall.up
      (C := Fin (m.unop.len + 1) × (PolynomialAlgebraCat k)ᵒᵖ)).map f)).edge
  show SSet.infinityCategoryOfSpaces.edgeMap
    ((simplexValues ((toAnimated k).app m σ)).app (op ⦋1⦌) e) ≍ _
  rw [SSet.infinityCategoryOfSpaces.edgeMap]
  refine heq_of_eq (congrArg InducedCategory.Hom.hom (congrArg (homEquiv' _ _).symm ?_))
  let c : ComposableArrows (Fin (m.unop.len + 1)) 1 :=
    e ⋙ AsSmall.down ⋙ CategoryTheory.Prod.fst _ _
  let θ : ULift.{u} (Fin 2) →o ULift.{u} (Fin (m.unop.len + 1)) :=
    OrderHom.uliftMap ⟨fun i => c.obj i, fun i j h => leOfHom (c.map (homOfLE h))⟩
  let g : ComposableArrows (AsSmall.{u + 1} (PolynomialAlgebraCat k)ᵒᵖ) 1 :=
    e ⋙ AsSmall.down ⋙ CategoryTheory.Prod.snd _ _ ⋙ AsSmall.up
  let S' : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 2))) (SemifreeObj k) :=
    EnrichedFunctor.comp SSet (SimplicialThickening.functor θ) (simplexFunctor σ)
  show ((pairingFunctor k S' (CoherentNerve.down.{u} 1 ⋙ g ⋙ AsSmall.down)).map
    (SimplicialThickening.mk (⟨0⟩ : ULift.{u} (Fin 2))) (SimplicialThickening.mk ⟨1⟩)).app
      (op ⦋0⦌) _ = _
  show pointsMap ((S'.map (SimplicialThickening.mk (⟨0⟩ : ULift.{u} (Fin 2)))
    (SimplicialThickening.mk ⟨1⟩)).app (op ⦋0⦌) _).1 _ = _
  refine congrArg₂ (fun φ g => pointsMap φ g) ?_ rfl
  have h2 : (CoherentNerve.underlying S').map
      (CoherentNerve.edgePath (⟨0⟩ : ULift.{u} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2))) =
        simplexHom σ (leOfHom f.1) :=
    (CoherentNerve.underlying_comp_map (SimplicialThickening.functor θ) (simplexFunctor σ) _).trans
      (congrArg (CoherentNerve.underlying (simplexFunctor σ)).map
        (CoherentNerve.underlying_functor_map_edgePath θ _ _ _))
  rw [CoherentNerve.underlying_map] at h2
  refine congrArg Subtype.val ((congrArg _ ?_).trans ((Equiv.symm_apply_eq _).1 h2))
  exact ComposableArrows.ext₀ (CoherentNerve.path_eq_edgePath SSet.edgePath)

end DerivedGeometry

end
