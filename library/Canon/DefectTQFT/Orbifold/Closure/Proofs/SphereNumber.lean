/-
The number of the 3-sphere in a theory of a modular category, in any universe.
-/
import Canon.DefectTQFT.RT.Theory
import Canon.Lemmas.CGP.SphereGraphMap
import Canon.Lemmas.DGGPR.PlainCobordism
import Canon.Lemmas.RibbonDiagram.Eval
import Canon.Lemmas.RibbonGraph.SpaceDrawing
import Canon.Lemmas.SkeinStructure.Interface.IsGraphInvariant
import Canon.Lemmas.TensorCat.ModularRep

/-!
# The number of the 3-sphere

The 3-sphere without ribbons is presented by the empty link, so every theory of a modular
category gives it the inverse of the chosen root of the dimension, which is not zero.

## Main results

* `FurtherProofs.Orbifold.map_plain_sphere`: the number of the 3-sphere.
* `FurtherProofs.Orbifold.map_plain_sphere_ne_zero`: it is not zero.
-/

open CategoryTheory MonoidalCategory DGGPR RibbonGraphB DefectTQFT
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace FurtherProofs.Orbifold

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C]

/-- The 3-sphere without ribbons is connected. -/
theorem connectedSpace_plain_sphere :
    ConnectedSpace (DecoratedCobordism.plain (C := C) (S := DecoratedSurface.empty)
      (S' := DecoratedSurface.empty) rfl rfl (BordismB.sphere 2) 0).toBordismB.carrier :=
  have : SimplyConnectedSpace (BordismB.sphere 2).carrier :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  inferInstanceAs (ConnectedSpace (BordismB.sphere 2).carrier)

variable [IsAlgClosed k] [BraidedCategory C] [Preadditive C] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C} {r : k}

/-- **The number of the 3-sphere without ribbons** is the inverse of the root of the dimension. -/
theorem map_plain_sphere (hθ : TensorCat.IsModular k θ)
    (hr : r ^ 2 = TensorCat.premodularDim k θ) (Z : RTTheory k θ r) :
    Z.unit.hom ≫ Z.map (DecoratedCobordism.plain (C := C) (S := DecoratedSurface.empty)
      (S' := DecoratedSurface.empty) rfl rfl (BordismB.sphere 2) 0) ≫ Z.unit.inv =
        r⁻¹ • 𝟙 (𝟙_ (ModuleCat.{v} k)) := by
  classical
  have := hθ.1.1
  have : Finite (TensorCat.SimpleClass C) := hθ.2.1
  let _ := Fintype.ofFinite (TensorCat.SimpleClass C)
  let Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty := Diagram.void rfl rfl
  -- the empty link presents the sphere
  have hinv : ReshetikhinTuraev.IsGraphInvariant k θ r (CGP.halfSpaceSphereGraph Λ) 0 r⁻¹ := by
    refine ⟨⟨hθ, fun X _ => TensorCat.IsLocallyFinite.bijective_algebraMap_end k X⟩, hr,
      inferInstance, 0, _, CGP.emptyTube, _, _, Fin.elim0, fun _ => 1,
      CGP.isSurgeryPresentation_halfSpaceSphereGraph _ _, fun _ =>
        ⟨Λ, RibbonDiagramB.id FreeMonoidalCategory.unit, ⟨rfl, Set.ext fun ⟨p, t, f, X⟩ =>
          ⟨fun h => ⟨X, h, Or.inl ⟨fun i => i.elim0, rfl⟩⟩, ?_⟩⟩,
          ⟨Λ, (Diagram.void_figure _ _).trans figure_id_unit.symm, Diagram.IsDeformableTo.refl _⟩,
          (RibbonDiagramB.eval_id θ _).trans (one_smul k _).symm⟩, ?_⟩
    · rintro ⟨_, h, ⟨-, rfl⟩ | ⟨i, -⟩⟩
      exacts [h, i.elim0]
    · simp [ReshetikhinTuraev.anomalyFactor, ReshetikhinTuraev.surgeryFactor,
        Matrix.signature_of_isEmpty]
  obtain ⟨T, hT, -, hval⟩ := SkeinStructure.IsGraphTQFT.closed_weightless Z.isGraphTQFT _
    (connectedSpace_plain_sphere (C := C))
  have hfig : (CGP.halfSpaceSphereGraph Λ).figure = (∅, ∅) := by
    have h : (CGP.halfSpaceSphereDrawing Λ).diagram.figure = (∅, ∅) := Diagram.void_figure rfl rfl
    rw [CGP.halfSpaceSphereGraph, InManifold.Drawing.figure_graph, h]
    exact Prod.ext (Set.image_empty _) (Set.eq_empty_of_forall_notMem fun _ ⟨_, hw, _⟩ => hw.elim)
  obtain rfl : T = CGP.halfSpaceSphereGraph Λ := InManifold.ext_figure
    ((Eq.trans hT (CobordismGraph.figure_withoutRibbons rfl rfl _)).trans hfig.symm)
  refine (hval _ hinv).trans ?_
  simp [ReshetikhinTuraev.anomalyFactor, DecoratedCobordism.plain]

/-- The number of the 3-sphere without ribbons is not zero. -/
theorem map_plain_sphere_ne_zero (hθ : TensorCat.IsModular k θ)
    (hr : r ^ 2 = TensorCat.premodularDim k θ) (Z : RTTheory k θ r) :
    Z.unit.hom ≫ Z.map (DecoratedCobordism.plain (C := C) (S := DecoratedSurface.empty)
      (S' := DecoratedSurface.empty) rfl rfl (BordismB.sphere 2) 0) ≫ Z.unit.inv ≠ 0 := by
  classical
  have := hθ.1.1
  have : Finite (TensorCat.SimpleClass C) := hθ.2.1
  let _ := Fintype.ofFinite (TensorCat.SimpleClass C)
  have hr0 : r ≠ 0 := fun h0 => (hθ.isUnit_premodularDim k).ne_zero (by rw [← hr, h0]; simp)
  rw [map_plain_sphere hθ hr Z]
  intro h
  have h1 := congrArg (fun f : 𝟙_ (ModuleCat.{v} k) ⟶ 𝟙_ (ModuleCat.{v} k) => f.hom (1 : k)) h
  exact inv_ne_zero hr0 (by simpa using h1)

end FurtherProofs.Orbifold

end
