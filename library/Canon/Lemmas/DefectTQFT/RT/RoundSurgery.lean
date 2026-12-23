/-
The graph invariant of a surgery on the round circle of framing zero.
-/
import Canon.Lemmas.CGP.RoundAnnulusValue
import Canon.Lemmas.CGP.RoundLinkClass
import Canon.Lemmas.RibbonDiagram.Eval
import Canon.Lemmas.RibbonDiagram.UnknotLoop.Isotopy
import Canon.Lemmas.RibbonGraph.Deformation
import Canon.Lemmas.Pivotal.Ribbon
import Canon.Lemmas.TensorCat.EndScalar
import Canon.ReshetikhinTuraev.GraphTQFT

/-!
# Surgery on the round circle

Whatever manifold the surgery on the round circle of framing zero gives, its empty graph has the
invariant `1`: the link has signature zero, and the coloured circle the value `dim`, so the
surgery sum is the dimension of the category.
-/

noncomputable section

open CategoryTheory MonoidalCategory RibbonGraphB TensorCat Metric
open scoped Manifold ContDiff

universe v u

namespace DefectTQFT

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D : k}

/-- The surgery on the round circle of framing zero gives the invariant `1`. -/
theorem isGraphInvariant_of_roundLinkTube (hθ : IsModular k θ)
    (hS : ∀ X : C, Simple X → IsSimpleObject k X) (hD : D ^ 2 = premodularDim k θ) (hD0 : D ≠ 0)
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
    {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M} {T : InManifold C o} {X : C}
    (hP : CGP.IsSurgeryPresentation CGP.roundLinkTube φ (Diagram.roundAnnulus X true)
      (fun _ => (0 : Fin 1)) T) :
    ReshetikhinTuraev.IsGraphInvariant k θ D T 0 1 := by
  have := hθ.2.1
  let : Fintype (SimpleClass C) := Fintype.ofFinite _
  have hval : ∀ U : C, ∃ G, (Diagram.roundAnnulus U true).IsPresentedBy G ∧
      RibbonDiagramB.eval θ G = ribbonScalarDim k θ U • 𝟙 (𝟙_ C) := fun U => by
    obtain ⟨D', hD', hiso⟩ := RibbonDiagramB.UnknotLoop.exists_isomorphic_roundAnnulus U
    refine ⟨_, ⟨D', hD', hiso.isDeformableTo Boundary.isCentred_empty Boundary.isCentred_empty⟩,
      Eq.trans ?_ (endScalar_smul_id_eq hθ.1.1.unit_end (ribbonDim θ U)).symm⟩
    rw [RibbonDiagramB.eval_closure, ribbonDim, ribbonTrace_eq_braiding_comp_evaluation]
    rfl
  choose G hG hev using hval
  refine ⟨⟨hθ, hS⟩, hD, inferInstance, 1, _, CGP.roundLinkTube, φ, Diagram.roundAnnulus X true,
    fun _ => (0 : Fin 1), fun col => ribbonScalarDim k θ (col 0).out, hP,
    fun col => ⟨_, G (col 0).out, ?_, hG _, hev _⟩, ?_⟩
  · rw [funext fun j => congrArg (fun c => (col c).out) (Subsingleton.elim j 0)]
    exact Diagram.isRecolouring_roundAnnulus _ X true _
  have hlink : ((CGP.roundLink.linkingMatrix fun j =>
      (CGP.roundLinkTube.corePair j).sphereLinkingNumber 0 1).map (Int.cast : ℤ → ℝ)) =
      Matrix.diagonal 0 := Matrix.ext fun i j => by
    simp [Subsingleton.elim i 0, Subsingleton.elim j 0, Knot.Link.linkingMatrix,
      CGP.sphereLinkingNumber_corePair_roundLinkTube]
  have hsum : ∑ col : Fin 1 → SimpleClass C,
      (∏ j, ribbonScalarDim k θ (col j).out) * ribbonScalarDim k θ (col 0).out = D ^ 2 := by
    rw [hD, premodularDim, if_pos hθ.1, premodularDimAux, finsum_eq_sum_of_fintype]
    exact Fintype.sum_equiv (Equiv.funUnique _ _) _ _ fun col => by simp [sq]
  rw [ReshetikhinTuraev.anomalyFactor, zpow_zero, one_mul, hsum, hlink, ReshetikhinTuraev.surgeryFactor, Matrix.signature, Matrix.posInertia_diagonal,
    Matrix.negInertia_diagonal]
  simp
  field_simp

end DefectTQFT

end
