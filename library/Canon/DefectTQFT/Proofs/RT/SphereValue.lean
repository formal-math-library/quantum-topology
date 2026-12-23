/-
The number of a closed diagram drawn in the 3-sphere.
-/
import Canon.DefectTQFT.Proofs.FRS.ClosedSubstitution
import Canon.DefectTQFT.Proofs.RT.Uniqueness.Theory

/-!
# The number of a diagram in the 3-sphere

A closed diagram presented by an expression with the value `a`, drawn in the 3-sphere through the
inverse stereographic projection, has the graph invariant `D⁻¹ a`, and a cobordism of weight `0`
that is the 3-sphere with this graph has this number in every theory.

## Main results

* `DefectTQFT.RT.isGraphInvariant_diagram`.
* `DefectTQFT.RTTheory.closedValue_diagram`.
-/

open CategoryTheory MonoidalCategory BordismB DGGPR RibbonGraphB Set

noncomputable section

universe v

namespace DefectTQFT

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D : k}
  (hθ : TensorCat.IsModular k θ) (hD : D ^ 2 = TensorCat.premodularDim k θ)
  {Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty}
  {G : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit}
  (hG : Λ.IsPresentedBy G) {a : k}
  (ha : RibbonDiagramB.eval θ G = a • 𝟙 (𝟙_ C))

namespace RT

include hθ hD hG ha in
omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- **A diagram in the 3-sphere has the invariant `D⁻¹` times its value.** -/
theorem isGraphInvariant_diagram :
    ReshetikhinTuraev.IsGraphInvariant k θ D (CGP.halfSpaceSphereGraph Λ) 0 (D⁻¹ * a) := by
  have := hθ.1.1
  obtain ⟨hfin, -⟩ := hθ.2
  let _ : Fintype (TensorCat.SimpleClass C) := Fintype.ofFinite _
  refine ⟨⟨hθ, fun X _ => TensorCat.IsLocallyFinite.bijective_algebraMap_end k X⟩, hD,
    inferInstance, 0, _, CGP.emptyTube, _, Λ, Fin.elim0, fun _ => a,
    CGP.isSurgeryPresentation_halfSpaceSphereGraph _ _,
    fun col => ⟨Λ, G, ⟨rfl, ?_⟩, hG, ha⟩, ?_⟩
  · ext ⟨p, t, f, X⟩
    refine ⟨fun h => ⟨X, h, Or.inl ⟨fun i => i.elim0, rfl⟩⟩, ?_⟩
    rintro ⟨Y, h, ⟨-, h'⟩ | ⟨i, -⟩⟩
    · subst h'
      exact h
    · exact i.elim0
  · simp [ReshetikhinTuraev.anomalyFactor, ReshetikhinTuraev.surgeryFactor, Matrix.signature_of_isEmpty]

end RT

include hθ hD hG ha in
omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- **The number of the 3-sphere with a diagram** in a theory. -/
theorem RTTheory.closedValue_diagram (Z : RTTheory k θ D)
    (X : CobordismGraph (S := (DecoratedSurface.empty : DecoratedSurface C))
      (S' := DecoratedSurface.empty) (BordismB.sphere 2))
    (hX : X.figure = (CGP.halfSpaceSphereGraph Λ).figure) :
    closedValue Z.map Z.unit
      (⟨BordismB.sphere 2, X, 0⟩ : DecoratedCobordism DecoratedSurface.empty
        DecoratedSurface.empty) = D⁻¹ * a := by
  have : SimplyConnectedSpace (BordismB.sphere 2).carrier :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  obtain ⟨T, hT, hval⟩ := Z.exists_closedValue_eq
    (⟨BordismB.sphere 2, X, 0⟩ : DecoratedCobordism DecoratedSurface.empty
        DecoratedSurface.empty) (inferInstanceAs (ConnectedSpace (BordismB.sphere 2).carrier))
  obtain rfl : T = CGP.halfSpaceSphereGraph Λ := InManifold.ext_figure (Eq.trans hT hX)
  rw [hval _ (RT.isGraphInvariant_diagram hθ hD hG ha)]
  simp [ReshetikhinTuraev.anomalyFactor]

end DefectTQFT

end
