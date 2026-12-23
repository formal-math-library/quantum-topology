/-
Two Reshetikhin–Turaev theories of one modular category are isomorphic.
-/
import Canon.Lemmas.SkeinStructure.Interface.IsGraphInvariant
import Canon.DefectTQFT.Proofs.RT.Uniqueness.Components
import Canon.DefectTQFT.RT.Theory
import Canon.Lemmas.CGP.SphereGraphMap
import Canon.Lemmas.DGGPR.PlainCobordism
import Canon.Lemmas.RibbonGraph.SpaceDrawing
import Canon.Lemmas.RibbonDiagram.Eval
import Canon.DefectTQFT.Proofs.RT.Surgery.GraphValue

/-!
# Uniqueness of the Reshetikhin–Turaev theory

A theory gives a connected closed cobordism the number of every invariant of its graph, so two
theories agree on these cobordisms; on the 3-sphere without ribbons the number is not zero, so
they are related by a monoidal natural isomorphism.

## Main results

* `DefectTQFT.RT.isGraphInvariant_sphere`: the empty graph in the 3-sphere has `D⁻¹`.
* `DefectTQFT.RT.exists_connected_map_ne_zero`: some closed connected value is not zero.
* `DefectTQFT.RT.exists_monoidalIso`: the isomorphism.
-/

open scoped Manifold ContDiff
open BordismB CategoryTheory MonoidalCategory DGGPR RibbonGraphB Set Metric

noncomputable section

universe v

namespace DefectTQFT.RT

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D : k}

omit [IsAlgClosed k] [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] in
/-- The empty diagram in the 3-sphere has the empty figure. -/
theorem figure_halfSpaceSphereGraph_void :
    (CGP.halfSpaceSphereGraph (Diagram.void rfl rfl :
      Diagram (Boundary.empty : Boundary C) Boundary.empty)).figure = (∅, ∅) := by
  rw [CGP.halfSpaceSphereGraph, InManifold.Drawing.figure_graph]
  have h : (CGP.halfSpaceSphereDrawing (Diagram.void rfl rfl :
      Diagram (Boundary.empty : Boundary C) Boundary.empty)).diagram.figure = (∅, ∅) :=
    Diagram.void_figure rfl rfl
  rw [h]
  exact Prod.ext (Set.image_empty _)
    (eq_empty_of_forall_notMem fun _ ⟨_, hw, _⟩ => hw.elim)

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The empty graph in the 3-sphere has the invariant `D⁻¹`. -/
theorem isGraphInvariant_sphere (hθ : TensorCat.IsModular k θ)
    (hD : D ^ 2 = TensorCat.premodularDim k θ) :
    ReshetikhinTuraev.IsGraphInvariant k θ D (CGP.halfSpaceSphereGraph (Diagram.void rfl rfl :
      Diagram (Boundary.empty : Boundary C) Boundary.empty)) 0 D⁻¹ := by
  have := hθ.1.1
  obtain ⟨hfin, -⟩ := hθ.2
  let _ : Fintype (TensorCat.SimpleClass C) := Fintype.ofFinite _
  refine ⟨⟨hθ, fun X _ => TensorCat.IsLocallyFinite.bijective_algebraMap_end k X⟩, hD,
    inferInstance, 0, _, CGP.emptyTube, _, _, Fin.elim0, fun _ => (1 : k),
    CGP.isSurgeryPresentation_halfSpaceSphereGraph _ _, fun col =>
      ⟨_, RibbonDiagramB.id FreeMonoidalCategory.unit, ⟨rfl, ?_⟩, ⟨Diagram.void rfl rfl,
        (Diagram.void_figure _ _).trans RibbonGraphB.figure_id_unit.symm,
        Diagram.IsDeformableTo.refl _⟩, ?_⟩, ?_⟩
  · ext ⟨p, t, f, X⟩
    refine ⟨fun h => ⟨X, h, Or.inl ⟨fun i => i.elim0, rfl⟩⟩, ?_⟩
    rintro ⟨Y, h, ⟨-, h'⟩ | ⟨i, -⟩⟩
    · subst h'
      exact h
    · exact i.elim0
  · rw [RibbonDiagramB.eval_id, one_smul]
    rfl
  · simp [ReshetikhinTuraev.anomalyFactor, ReshetikhinTuraev.surgeryFactor, Matrix.signature_of_isEmpty]

/-- A theory gives some connected closed cobordism a number other than zero: the 3-sphere
without ribbons has `D⁻¹`. -/
theorem exists_connected_map_ne_zero (hθ : TensorCat.IsModular k θ)
    (hD : D ^ 2 = TensorCat.premodularDim k θ) (Z : RTTheory k θ D) :
    ∃ X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty,
      ConnectedSpace X.toBordismB.carrier ∧ Z.unit.hom ≫ Z.map X ≫ Z.unit.inv ≠ 0 := by
  obtain ⟨d⟩ := nonempty_surgeryData k hθ
  let X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty := DecoratedCobordism.plain rfl rfl (BordismB.sphere 2) 0
  have hX : ConnectedSpace X.toBordismB.carrier :=
    have : SimplyConnectedSpace X.toBordismB.carrier :=
      EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
    inferInstance
  refine ⟨X, hX, fun h => ?_⟩
  obtain ⟨T, hT, -, hval⟩ := SkeinStructure.IsGraphTQFT.closed_weightless Z.isGraphTQFT X hX
  have hTe : T = CGP.halfSpaceSphereGraph (Diagram.void rfl rfl :
      Diagram (Boundary.empty : Boundary C) Boundary.empty) :=
    InManifold.ext_figure ((Eq.trans hT (CobordismGraph.figure_withoutRibbons rfl rfl _)).trans
      figure_halfSpaceSphereGraph_void.symm)
  have h1 := (hval _ (hTe ▸ isGraphInvariant_sphere hθ hD)).symm.trans h
  have h2 := congrArg (fun f : 𝟙_ (ModuleCat.{v} k) ⟶ 𝟙_ (ModuleCat.{v} k) => f.hom (1 : k)) h1
  simp [ReshetikhinTuraev.anomalyFactor, d.ne_zero hD, X, DecoratedCobordism.plain] at h2

/-- **Two theories are isomorphic** by a monoidal natural isomorphism. -/
theorem exists_monoidalIso (hθ : TensorCat.IsModular k θ)
    (hD : D ^ 2 = TensorCat.premodularDim k θ) (Z Z' : RTTheory k θ D) :
    ∃ Φ : ∀ S : DecoratedSurface C, Z.obj S ≅ Z'.obj S,
      (∀ {S T : DecoratedSurface C} (M : DecoratedCobordism S T),
        Z.map M ≫ (Φ T).hom = (Φ S).hom ≫ Z'.map M) ∧
      (∀ S T : DecoratedSurface C, (Z.μ S T).hom ≫ (Φ (S.sum T)).hom =
        ((Φ S).hom ⊗ₘ (Φ T).hom) ≫ (Z'.μ S T).hom) ∧
      Z.unit.hom ≫ (Φ DecoratedSurface.empty).hom = Z'.unit.hom := by
  refine exists_monoidalIso_of_connected Z.isGraphTQFT.1 Z'.isGraphTQFT.1 Z.isGraphTQFT.2.1
    Z'.isGraphTQFT.2.1 (fun X hX => ?_) ?_
  · obtain ⟨T, hT, ⟨z, hz⟩, hval⟩ := SkeinStructure.IsGraphTQFT.closed_weightless Z.isGraphTQFT X hX
    obtain ⟨T', hT', -, hval'⟩ := SkeinStructure.IsGraphTQFT.closed_weightless Z'.isGraphTQFT X hX
    obtain rfl : T' = T := InManifold.ext_figure (Eq.trans hT' hT.symm)
    exact (hval z hz).trans (hval' z hz).symm
  · exact exists_connected_map_ne_zero hθ hD Z

end DefectTQFT.RT

end
