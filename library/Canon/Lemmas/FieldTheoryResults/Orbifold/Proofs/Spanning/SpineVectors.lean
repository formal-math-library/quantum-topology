/-
Theories of one modular category are isomorphic, compatibly with the vectors of fillings.
-/
import Canon.DefectTQFT.Proofs.RT.Uniqueness.Theory
import Canon.Homfly.GraphBasis.Proofs.Category.Family
import Canon.Homfly.GraphBasis.Proofs.Closed.Unique
import Canon.Homfly.GraphBasis.Proofs.Theory.GraphTheory
import Canon.Homfly.GraphBasis.Proofs.Theory.Spans.CutRelation
import Canon.Homfly.GraphBasis.Proofs.Trade.HasTradeLaw

/-!
# Graph field theories of one category

Every theory of a modular category gives the 3-sphere a number other than zero, and is isomorphic
to the theory built from the closed invariant by a map that carries vectors of fillings to vectors
of the same fillings.

## Main results

* `FieldTheoryResults.Orbifold.map_plain_sphere_ne_zero`: the value of the 3-sphere is not zero.
* `FieldTheoryResults.Orbifold.exists_map_ne_zero`: some connected closed value is not zero.
* `FieldTheoryResults.Orbifold.exists_iso_theory`: the isomorphism.
-/

open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory DGGPR DefectTQFT SkeinStructure.GraphBasis

noncomputable section

universe v u

namespace FieldTheoryResults.Orbifold

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C} {r : k}

omit [BraidedCategory C] [Preadditive C] in
/-- The 3-sphere without ribbons is connected. -/
theorem connectedSpace_plain_sphere :
    ConnectedSpace (DecoratedCobordism.plain (C := C) (S := DecoratedSurface.empty)
      (S' := DecoratedSurface.empty) rfl rfl (BordismB.sphere 2) 0).toBordismB.carrier :=
  have : SimplyConnectedSpace (DecoratedCobordism.plain (C := C) (S := DecoratedSurface.empty)
      (S' := DecoratedSurface.empty) rfl rfl (BordismB.sphere 2) 0).toBordismB.carrier :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  inferInstance

/-- A theory gives the 3-sphere without ribbons a number other than zero. -/
theorem map_plain_sphere_ne_zero (hθ : TensorCat.IsModular k θ)
    (hS : ∀ X : C, Simple X → IsSimpleObject k X)
    (hr : r ^ 2 = TensorCat.premodularDim k θ) (Z : RTTheory k θ r) :
    Z.unit.hom ≫ Z.map (DecoratedCobordism.plain (C := C) (S := DecoratedSurface.empty)
      (S' := DecoratedSurface.empty) rfl rfl (BordismB.sphere 2) 0) ≫ Z.unit.inv ≠ 0 := by
  let X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty := DecoratedCobordism.plain rfl rfl (BordismB.sphere 2) 0
  have hX : ConnectedSpace X.toBordismB.carrier := connectedSpace_plain_sphere
  let Λ : RibbonGraphB.Diagram (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary C)
      RibbonGraphB.Boundary.empty := RibbonGraphB.Diagram.void rfl rfl
  have hfig : (CGP.halfSpaceSphereGraph Λ).figure = (∅, ∅) := by
    rw [CGP.halfSpaceSphereGraph, RibbonGraphB.InManifold.Drawing.figure_graph]
    have h : (CGP.halfSpaceSphereDrawing Λ).diagram.figure = (∅, ∅) :=
      RibbonGraphB.Diagram.void_figure rfl rfl
    rw [h]
    exact Prod.ext (Set.image_empty _)
      (Set.eq_empty_of_forall_notMem fun _ ⟨_, hw, _⟩ => hw.elim)
  have hinv : ReshetikhinTuraev.IsGraphInvariant k θ r (CGP.halfSpaceSphereGraph Λ) 0 r⁻¹ := by
    have : Finite (TensorCat.SimpleClass C) := hθ.2.1
    let _ : Fintype (TensorCat.SimpleClass C) := Fintype.ofFinite _
    refine ⟨⟨hθ, hS⟩, hr, inferInstance, 0, _, CGP.emptyTube, _, _, Fin.elim0, fun _ => (1 : k),
      CGP.isSurgeryPresentation_halfSpaceSphereGraph _ _, fun col =>
        ⟨_, RibbonDiagramB.id FreeMonoidalCategory.unit, ⟨rfl, ?_⟩, ⟨Λ,
          (RibbonGraphB.Diagram.void_figure _ _).trans RibbonGraphB.figure_id_unit.symm,
          RibbonGraphB.Diagram.IsDeformableTo.refl _⟩, ?_⟩, ?_⟩
    · ext ⟨p, t, f, Y⟩
      refine ⟨fun h => ⟨Y, h, Or.inl ⟨fun i => i.elim0, rfl⟩⟩, ?_⟩
      rintro ⟨Y', h, ⟨-, h'⟩ | ⟨i, -⟩⟩
      · subst h'
        exact h
      · exact i.elim0
    · rw [RibbonDiagramB.eval_id, one_smul]
      rfl
    · simp [ReshetikhinTuraev.anomalyFactor, ReshetikhinTuraev.surgeryFactor,
        Matrix.signature_of_isEmpty]
  intro h
  obtain ⟨T, hT, -, hval⟩ := SkeinStructure.IsGraphTQFT.closed_weightless Z.isGraphTQFT X hX
  have hTe : T = CGP.halfSpaceSphereGraph Λ :=
    RibbonGraphB.InManifold.ext_figure
      ((Eq.trans hT (CobordismGraph.figure_withoutRibbons rfl rfl _)).trans hfig.symm)
  have h1 := (hval _ (hTe ▸ hinv)).symm.trans h
  have h2 := congrArg (fun f : 𝟙_ (ModuleCat.{v} k) ⟶ 𝟙_ (ModuleCat.{v} k) => f.hom (1 : k)) h1
  have hr0 : r ≠ 0 := fun h0 => anomaly_ne_zero hθ hS hr (by rw [h0, zero_div])
  simp [ReshetikhinTuraev.anomalyFactor, hr0, X, DecoratedCobordism.plain] at h2

/-- A theory gives some connected closed cobordism a number other than zero. -/
theorem exists_map_ne_zero (hθ : TensorCat.IsModular k θ)
    (hS : ∀ X : C, Simple X → IsSimpleObject k X)
    (hr : r ^ 2 = TensorCat.premodularDim k θ) (Z : RTTheory k θ r) :
    ∃ X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty,
      ConnectedSpace X.toBordismB.carrier ∧ Z.unit.hom ≫ Z.map X ≫ Z.unit.inv ≠ 0 :=
  ⟨_, connectedSpace_plain_sphere, map_plain_sphere_ne_zero hθ hS hr Z⟩

/-- **Graph field theories of one category are isomorphic**, by maps that carry vectors of
fillings to vectors of the same fillings. -/
theorem exists_iso_theory (hθ : TensorCat.IsModular k θ)
    (hS : ∀ X : C, Simple X → IsSimpleObject k X)
    (hr : r ^ 2 = TensorCat.premodularDim k θ) (Z : RTTheory k θ r)
    {obj : DecoratedSurface C → ModuleCat.{v} k}
    {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
    {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
    {u : 𝟙_ (ModuleCat.{v} k) ≅ obj DecoratedSurface.empty}
    (hT : ReshetikhinTuraev.IsGraphTQFT k θ r obj map μ u) :
    ∃ Φ : ∀ S : DecoratedSurface C, obj S ≅ Z.obj S,
      (∀ {S T : DecoratedSurface C} (M : DecoratedCobordism S T),
        map M ≫ (Φ T).hom = (Φ S).hom ≫ Z.map M) ∧
      (∀ S T : DecoratedSurface C, (μ S T).hom ≫ (Φ (S.sum T)).hom =
        ((Φ S).hom ⊗ₘ (Φ T).hom) ≫ (Z.μ S T).hom) ∧
      u.hom ≫ (Φ DecoratedSurface.empty).hom = Z.unit.hom :=
  DefectTQFT.exists_monoidalIso_of_connected (μ := μ) (μ' := Z.μ) hT.1
    Z.isGraphTQFT.1 hT.2.1 Z.isGraphTQFT.2.1 (fun X hX => by
      obtain ⟨T, hT₁, ⟨z, hz⟩, hval₁⟩ := SkeinStructure.IsGraphTQFT.closed_weightless hT X hX
      obtain ⟨T', hT₂, -, hval₂⟩ :=
        SkeinStructure.IsGraphTQFT.closed_weightless Z.isGraphTQFT X hX
      obtain rfl : T' = T := RibbonGraphB.InManifold.ext_figure (Eq.trans hT₂ hT₁.symm)
      exact (hval₁ z hz).trans (hval₂ z hz).symm)
    (by
      obtain ⟨X, hX, h⟩ := exists_map_ne_zero hθ hS hr Z
      refine ⟨X, hX, fun h0 => h ?_⟩
      obtain ⟨T, hT₁, ⟨z, hz⟩, hval₁⟩ := SkeinStructure.IsGraphTQFT.closed_weightless hT X hX
      obtain ⟨T', hT₂, -, hval₂⟩ :=
        SkeinStructure.IsGraphTQFT.closed_weightless Z.isGraphTQFT X hX
      obtain rfl : T' = T := RibbonGraphB.InManifold.ext_figure (Eq.trans hT₂ hT₁.symm)
      exact ((hval₂ z hz).trans (hval₁ z hz).symm).trans h0)

end FieldTheoryResults.Orbifold

end
