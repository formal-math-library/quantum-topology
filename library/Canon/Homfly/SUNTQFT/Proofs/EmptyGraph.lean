/-
The invariant of the empty graph is the invariant of the manifold.
-/
import Canon.Bridge.Proofs.ReshetikhinTuraev.Components
import Canon.Bridge.Proofs.SpinModular.Link.WeightedValue
import Canon.Homfly.GraphBasis.Proofs.Closed.Reading
import Canon.Lemmas.RibbonGraph.InManifold

/-!
# The invariant of the empty graph

In a connected closed manifold the surgery formula for the graph without ribbons and coupons is
the surgery formula for the manifold.

## Main results

* `SkeinStructure.GraphBasis.isSurgeryValue_of_isGraphInvariant`: an invariant of the empty graph
  is a surgery value of the manifold.
-/

noncomputable section

open CategoryTheory MonoidalCategory Set
open Canon Canon.RibbonValue Canon.Skein Canon.Skein.RibbonLevel
open scoped Manifold ContDiff

namespace SkeinStructure.GraphBasis

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C]

section Other

variable [Abelian C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RigidCategory C] [BraidedCategory C] [Canon.RibbonCategory C]
  [IsModularCategory k C] [∀ s : Canon.SimpleClass C, HasScalarEnd_o k s.rep] {D z : k}
  {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M}

omit [∀ s : Canon.SimpleClass C, HasScalarEnd_o k s.rep] in
/-- Every connected closed manifold is integral surgery on a framed link in space. -/
theorem exists_isSurgeryGluing (o : ManifoldOrientation (𝓡 3) M) :
    ∃ (L : Canon.SpatialFramedLink) (τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3))
      (ψ : Canon.SphereThree → M) (σ : Fin L.numComponents → ℝ × ℂ → M),
      L.toLink.HasTubeFramings τ L.framingNumber ∧ L.toLink.IsSurgeryGluing o τ ψ σ := by
  let X : Canon.ClosedOrientedManifold 3 := { carrier := M, orientation := o }
  have : ConnectedSpace X.carrier := ‹ConnectedSpace M›
  obtain ⟨N, hN, g, _, _, hg, -⟩ := Canon.exists_isSurgeryEquivalent_orientedSphereThree X
  obtain ⟨K, hK⟩ := hN.exists_isSurgeryPresentation
  have hMN : Canon.AreOrientedHomeomorphic X.orientation N.orientation := ⟨g, hg⟩
  obtain ⟨f, hf⟩ := hMN.symm.exists_diffeomorph
  obtain ⟨F, -, τ, ψ, σ, hτ, gl⟩ := hK.map_diffeomorph (M := X) f hf
  exact ⟨F, τ, ψ, σ, hτ, gl⟩

open ReshetikhinTuraev (IsGraphInvariant IsInvariant.IsSurgeryValue) in
/-- The invariant of a graph with no ribbon and no coupon is a surgery value of the manifold, for
a modular category of the other part of the library. -/
theorem isSurgeryValue_otherTwist {T : RibbonGraphB.InManifold C o} (hT : T.figure = (∅, ∅))
    (hz : IsGraphInvariant k (TensorCat.otherTwist C) D T 0 z) :
    IsInvariant.IsSurgeryValue k (TensorCat.otherTwist C) D M o z := by
  classical
  have : Finite (Canon.SimpleClass C) := IsMultifusionCategory.finite_simpleClass (k := k)
  let _ : Fintype (Canon.SimpleClass C) := Fintype.ofFinite _
  have hD : D ^ 2 = Canon.sphericalDim k C := by
    have h := TensorCat.otherSphericalDim_eq k (TensorCat.isRibbon_otherTwist C)
      (TensorCat.isModular_of_otherModular k).1
    rw [TensorCat.toOtherRibbonCategory_otherTwist] at h
    exact (IsGraphInvariant.sq_eq hz).trans h.symm
  obtain ⟨x⟩ : Nonempty M := inferInstance
  let Q : RibbonGraphB.InManifold.Drawing C o := RibbonGraphB.InManifold.Drawing.void o x
  have hQ : Q.graph.figure = T.figure := by
    rw [RibbonGraphB.InManifold.Drawing.void_graph, RibbonGraphB.InManifold.void_figure, hT]
  have hzQ : IsGraphInvariant k (TensorCat.otherTwist C) D Q.graph 0 z :=
    IsGraphInvariant.congr_figure hz hQ
  obtain ⟨RQ⟩ := Q.diagram.exists_realisation
  obtain ⟨L, τ, ψ, σ, hτ, hg⟩ := exists_isSurgeryGluing o.toOther
  let X : Canon.ClosedOrientedManifold 3 := { carrier := M, orientation := o.toOther }
  have : IsEmpty (Fin Q.diagram.graph.ribbons) := inferInstanceAs (IsEmpty (Fin 0))
  have : IsEmpty (Fin (emptyGraph C).1.numLoops) := inferInstanceAs (IsEmpty (Fin 0))
  have : IsEmpty (Fin (emptyGraph C).1.numEdges) := inferInstanceAs (IsEmpty (Fin 0))
  have : IsEmpty (Fin (emptyGraph C).1.numCoupons) := inferInstanceAs (IsEmpty (Fin 0))
  let G := RQ.embedded Q.diagram.colourLabelling
    (Q.isEmbeddingOn_comp (Diffeomorph.refl (𝓡 3) X.carrier ∞).symm) Q.support_subset_nhd
    Q.diagram.not_isFree_empty
  have hl : G.1.numLoops = 0 := Fintype.card_eq_zero
    (α := {r : Fin Q.diagram.graph.ribbons // Q.diagram.graph.annular r = true})
  have he' : G.1.numEdges = 0 := Fintype.card_eq_zero
    (α := {r : Fin Q.diagram.graph.ribbons // Q.diagram.graph.annular r = false})
  have : IsEmpty (Fin G.1.numLoops) := hl.symm ▸ Fin.isEmpty
  have : IsEmpty (Fin G.1.numEdges) := he'.symm ▸ Fin.isEmpty
  have : IsEmpty (Fin G.1.numCoupons) := inferInstanceAs (IsEmpty (Fin 0))
  have hc : Canon.EmbeddedRibbonGraph.IsCarriedBy (ψ ∘ Canon.toSphereThree) (emptyGraph C).1
      G.1 :=
    ⟨Equiv.equivOfIsEmpty _ _, Equiv.equivOfIsEmpty _ _, Equiv.equivOfIsEmpty _ _,
      isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim⟩
  have hval := eq_valueWithLoops_of_reading hzQ X (Diffeomorph.refl (𝓡 3) X.carrier ∞)
    (Canon.isOrientationPreserving_id o.toOther) Q rfl RQ L (emptyGraph C)
    (disjoint_emptyGraph L.toFramedLink) hτ hg hc
  obtain ⟨d, hd⟩ := L.exists_isNumberedDiagram
  refine (ReshetikhinTuraev.isSurgeryValue_iff_other hD o z).2
    ⟨hD, L, _, d, hd.isComponentLabelled,
      ⟨L, Canon.SpatialFramedLink.isIsotopicUnoriented_refl L, τ, ψ, σ, hτ, hg⟩,
      hd.representsFramed, ?_⟩
  rw [hval, Canon.reshetikhinTuraevFormula]
  exact congrArg (_ * ·) (weightedValue_eq_sum_eval L hd _ _)

end Other

variable [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D z : k}

open ReshetikhinTuraev (IsGraphInvariant IsInvariant.IsSurgeryValue) in
/-- **The invariant of the empty graph in a connected closed manifold is a surgery value of the
manifold.** -/
theorem isSurgeryValue_of_isGraphInvariant (N : BordismB.ClosedOrientedManifold 3)
    [ConnectedSpace N.carrier] {T : RibbonGraphB.InManifold C N.orientation}
    (hT : T.figure = (∅, ∅)) (hz : IsGraphInvariant k θ D T 0 z) :
    IsInvariant.IsSurgeryValue k θ D N.carrier N.orientation z := by
  have hmod : TensorCat.IsModular k θ := IsGraphInvariant.isModular hz
  have hF : TensorCat.IsFusion k C := hmod.1.1
  obtain ⟨a, rfl⟩ := hF.abelian
  have := hF.monoidalPreadditiveB
  have : MonoidalLinear k C := hF.monoidalLinear
  obtain ⟨rigid⟩ := hF.rigid
  let : RigidCategory C :=
    { toRightRigidCategory := ‹RightRigidCategory C›
      toLeftRigidCategory := rigid.toLeftRigidCategory }
  let := TensorCat.toOtherRibbonCategory θ hmod.1.2
  have : Canon.IsModularCategory k C := hmod.toOtherModular k
  have : ∀ s : Canon.SimpleClass C, Canon.HasScalarEnd_o k s.rep := fun s =>
    TensorCat.hasScalarEnd_other k (IsGraphInvariant.isSimpleObject hz s.rep inferInstance)
  have htw : TensorCat.otherTwist C = θ := Iso.ext (NatTrans.ext rfl)
  rw [← htw] at hz ⊢
  exact isSurgeryValue_otherTwist hT hz

end SkeinStructure.GraphBasis

end
