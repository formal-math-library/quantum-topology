import Canon.DerivedGeometry.QCoh
import Canon.Lemmas.DerivedGeometry.DG.UnitSection
import Canon.Lemmas.InfinityCat.CoCartesianSections

/-!
# The structure sheaf of a prestack

The algebra of each dg point as a module over itself is a quasi-coherent sheaf: the section of the
family of modules given by the unit tuples, restricted to the dg points.

## Main definitions and results

* `DerivedGeometry.Prestack.structureSheaf Y`: the sheaf.
* `DerivedGeometry.Prestack.evaluation_eq_section`: the value of a sheaf at a dg point.
* `DerivedGeometry.Prestack.tupleOf_evaluation_structureSheaf`: that of the structure sheaf.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet

/-- The value at `a` of a vertex of the coCartesian sections is the value of its section. -/
theorem InfinityCat.coCartesianSectionsEval_app_vertex {A T X B : SSet.{u}} (q : X ⟶ B)
    (g : A ⊗ T ⟶ B) (a : A _⦋0⦌) (x : (InfinityCat.coCartesianSections q g : SSet.{u}) _⦋0⦌) :
    (InfinityCat.coCartesianSectionsEval q g a).app _ x =
      ((InfinityCat.homVertexEquiv A X).symm x.1.1).app _ a := by
  have h := InfinityCat.homVertexEquiv_symm_app_eq_lift_comp_uncurry
    ((InfinityCat.coCartesianSections q g).ι ≫ fst _ _) x
  rw [show x.1.1 = ((InfinityCat.coCartesianSections q g).ι ≫ fst _ _).app _ x from rfl, h,
    InfinityCat.coCartesianSectionsEval, NatTrans.comp_app_apply, NatTrans.comp_app_apply]
  congr 1
  refine Prod.ext ?_ ?_
  · change (SSet.const a : (InfinityCat.coCartesianSections q g : SSet.{u}) ⟶ A).app _ x = a
    simp
  · change x = (InfinityCat.coCartesianSections q g : SSet.{u}).map _ x
    rw [show (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op = 𝟙 (op ⦋0⦌) from
      congrArg Quiver.Hom.op (Subsingleton.elim _ _), Functor.map_id_apply]

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] (Y : Prestack k)

/-- A family of modules over the dg points that lies over a pointed set and has coCartesian edges
is a vertex of the tuples of sheaves. -/
theorem vertex_mem_QCohTensor (s : (dgPoints Y : SSet.{u + 1}) ⟶ moduleFamily k)
    (t : InfinityCat.NFin.{u + 1} _⦋0⦌) (h₁ : s ≫ moduleFamilyToAlgebra k = dgPoints.algebra Y)
    (h₂ : s ≫ moduleFamilyToNFin k = SSet.const t)
    (h₃ : ∀ e, InfinityCat.IsCoCartesianEdge (moduleFamilyProj k) (s.app _ e)) :
    ((InfinityCat.homVertexEquiv _ _ s, t) :
      ((ihom (dgPoints Y : SSet.{u + 1})).obj (moduleFamily k) ⊗
        InfinityCat.NFin.{u + 1}) _⦋0⦌) ∈ (QCohTensor Y).obj (op ⦋0⦌) := by
  have hfun : (MonoidalClosed.curry (dgPoints.algebra Y ▷ InfinityCat.NFin.{u + 1})).app _ t =
      InfinityCat.homVertexEquiv _ _ (lift (𝟙 _) (SSet.const t) ≫
        dgPoints.algebra Y ▷ InfinityCat.NFin.{u + 1}) := by
    apply (InfinityCat.homVertexEquiv _ _).symm.injective
    rw [Equiv.symm_apply_apply, InfinityCat.homVertexEquiv_symm_app_eq_lift_comp_uncurry,
      MonoidalClosed.uncurry_curry]
  refine ⟨?_, (InfinityCat.vertex_mem_fullSubcomplex_iff _).2 fun e => ?_⟩
  · change ((ihom (dgPoints Y : SSet.{u + 1})).map (moduleFamilyProj k)).app _
      (InfinityCat.homVertexEquiv _ _ s) =
        (MonoidalClosed.curry (dgPoints.algebra Y ▷ InfinityCat.NFin.{u + 1})).app _ t
    rw [hfun, show ((ihom (dgPoints Y : SSet.{u + 1})).map (moduleFamilyProj k)).app _
      (InfinityCat.homVertexEquiv _ _ s) =
        InfinityCat.homVertexEquiv _ _ (s ≫ moduleFamilyProj k) from rfl]
    refine congrArg (InfinityCat.homVertexEquiv _ _) ?_
    rw [moduleFamilyProj, comp_lift, lift_whiskerRight, Category.id_comp, h₁, h₂]
  · change InfinityCat.IsCoCartesianEdge _
      (((InfinityCat.homVertexEquiv _ _).symm (InfinityCat.homVertexEquiv _ _ s)).app _ e)
    rw [Equiv.symm_apply_apply]
    exact h₃ e

/-- The value of a sheaf at a dg point is the value of its family there. -/
theorem evaluation_eq_section (y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌)
    (x : (QCohTensor Y : SSet.{u + 1}) _⦋0⦌) :
    (evaluation Y y ≫ (Mod _).ι).app _ x =
      ((InfinityCat.homVertexEquiv _ _).symm x.1.1).app _ y := by
  rw [show evaluation Y y ≫ (Mod _).ι = InfinityCat.coCartesianSectionsEval (moduleFamilyProj k)
    (dgPoints.algebra Y ▷ InfinityCat.NFin.{u + 1}) y from Subcomplex.lift_ι _ _]
  exact InfinityCat.coCartesianSectionsEval_app_vertex (moduleFamilyProj k)
    (dgPoints.algebra Y ▷ InfinityCat.NFin.{u + 1}) y x

theorem structureSheaf_mem :
    ((InfinityCat.homVertexEquiv _ _ (dgPoints.algebra Y ≫ unitSection k),
        InfinityCat.NFin.pt.{u + 1} 1) :
      ((ihom (dgPoints Y : SSet.{u + 1})).obj (moduleFamily k) ⊗
        InfinityCat.NFin.{u + 1}) _⦋0⦌) ∈ (QCohTensor Y).obj (op ⦋0⦌) :=
  vertex_mem_QCohTensor Y _ _
    (by rw [Category.assoc, unitSection_algebra, Category.comp_id])
    (by rw [Category.assoc, unitSection_toNFin, SSet.comp_const])
    (fun _ => isCoCartesianEdge_unitSection _)

/-- The structure sheaf: at each dg point the algebra of the point as a module over itself. -/
noncomputable def structureSheaf : (QCoh Y : SSet.{u + 1}) _⦋0⦌ :=
  ⟨⟨_, structureSheaf_mem Y⟩, (InfinityCat.vertex_mem_fibre_iff _ _ _).2 rfl⟩

/-- The value of the structure sheaf at a dg point. -/
theorem evaluation_structureSheaf (y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) :
    ((evaluation Y y ≫ (Mod _).ι).app _ (structureSheaf Y).1) =
      (unitSection k).app _ ((dgPoints.algebra Y).app _ y) := by
  refine (evaluation_eq_section Y y (structureSheaf Y).1).trans ?_
  exact congrArg (fun s : (dgPoints Y : SSet.{u + 1}) ⟶ moduleFamily k => s.app (op ⦋0⦌) y)
    ((InfinityCat.homVertexEquiv _ _).symm_apply_apply (dgPoints.algebra Y ≫ unitSection k))

/-- At a dg point the structure sheaf is the tuple of one copy of the algebra. -/
theorem tupleOf_evaluation_structureSheaf (y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) :
    ∃ R, tupleOf ((evaluation Y y ≫ (Mod _).ι).app _ (structureSheaf Y).1) = unitTuple R :=
  ⟨_, (congrArg tupleOf (evaluation_structureSheaf Y y)).trans (tupleOf_unitSection _)⟩

end DerivedGeometry.Prestack
