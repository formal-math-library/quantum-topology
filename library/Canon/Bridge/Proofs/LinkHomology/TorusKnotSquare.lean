/-
The diagram of the torus knot T(3, 4) of the other part of the library and the square on its degree eleven.
-/
import Canon.Bridge.Proofs.Diagram.Projection
import Canon.Bridge.Proofs.Knot.Families.TorusKnot
import Canon.Bridge.Proofs.LinkHomology.CubeFunctor
import Canon.Bridge.Proofs.LinkHomology.Generators
import Canon.Khovanov.BurnsideFunctor
import Canon.Lemmas.Knot.TorusKnotSwap
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.TorusKnotSquare

/-!
# The torus knot `T(3, 4)` and the square in the quantum grading eleven

The code read from the standard diagram of `T(3, 4)` with eight crossings is a diagram of the
torus knot of the sphere, and every Khovanov functor of it in the grading `11` gives a functor of
the other part of the library whose generators and edges are those of the Khovanov bracket. So every spatial
refinement of that functor has a square in the height two.

* `Diagram.PD.torusThreeFour`, `Diagram.PD.torusThreeFourOrientation`: the code.
* `Diagram.PD.isDiagramOfSphere_torusThreeFour`: it is a diagram of the torus knot.
* `KhovanovB.IsBurnsideFunctor.exists_edgeCondition`: generators and edges.
* `KhovanovB.IsBurnsideFunctor.hasSquare_torusThreeFour`: the square.
-/

open CategoryTheory
open scoped Manifold

namespace Diagram.PD

/-- The code read from the standard diagram of `T(3, 4)`. -/
noncomputable def torusThreeFour : PD :=
  ofUnoriented Canon.LinkDiagram.torusThreeFour.toUnorientedDiagram
    Canon.LinkDiagram.isPlanar_torusThreeFour

/-- Its orientation. -/
noncomputable def torusThreeFourOrientation : torusThreeFour.Orientation :=
  ofLinkOrientation Canon.LinkDiagram.torusThreeFour Canon.LinkDiagram.isPlanar_torusThreeFour

/-- **The code is a diagram of the torus knot `T(3, 4)` of the sphere.** -/
theorem isDiagramOfSphere_torusThreeFour :
    torusThreeFour.IsDiagramOfSphere torusThreeFourOrientation
      (Knot.torusKnot 3 4 (by decide)) := by
  obtain ⟨k, hk, hiso⟩ := Knot.exists_torusKnot_eq_toSphere (p := 4) (q := 3) (by decide)
  refine ⟨k, hk.symm ▸ Knot.torusKnot_isotopic_swap 3 4 (by decide) (by decide), ?_⟩
  refine isDiagramOf_iff_represents.2 (Canon.LinkDiagram.Represents.of_isIso ?_
    (Canon.LinkDiagram.isIso_toLinkDiagram_ofUnoriented _ _).symm)
  exact (Canon.LinkDiagram.represents_torusThreeFour ⟨-1, 1, by norm_num⟩).of_isIsotopic
    hiso.symm

end Diagram.PD

namespace KhovanovB

open Diagram Diagram.PD Burnside
open Canon.LinkHomology (KhovanovGenerator vertexState EdgeCondition)

/-- The enhanced states over one state with a property, as labellings. -/
def labellingsOverEquiv {D : PD} (s : D.State) (p : EnhancedState D → Prop) :
    {l : D.Circle s → Bool // p ⟨s, l⟩} ≃ {x : EnhancedState D // x.state = s ∧ p x} where
  toFun l := ⟨⟨s, l.1⟩, rfl, l.2⟩
  invFun x := ⟨fun C => x.1.label (cast (congrArg D.Circle x.2.1.symm) C), by
    obtain ⟨⟨t, l⟩, rfl, hp⟩ := x
    exact hp⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨t, l⟩, rfl, hp⟩
    rfl

/-- **The generators and the edges of a Khovanov functor of a diagram read from the other
part of the library.** -/
theorem IsBurnsideFunctor.exists_edgeCondition {L : Canon.LinkDiagram} (h : L.IsPlanar)
    {J : Set ℤ}
    {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube L.numCrossings)) FiniteSet.{0}}
    (hF : IsBurnsideFunctor (ofUnoriented L.toUnorientedDiagram h) (ofLinkOrientation L h) J F) :
    ∃ gen : ∀ v, (toCubeFunctor F).obj v ≃ {g : KhovanovGenerator L.toUnorientedDiagram //
      g.state = vertexState v ∧ g.quantumDegree ∈ J}, EdgeCondition gen := by
  obtain ⟨e, hedge, -⟩ := hF
  let G := generatorEquiv L.toUnorientedDiagram h
  let P : EnhancedState (ofUnoriented L.toUnorientedDiagram h) → Prop := fun x =>
    x.qDegree + (Finset.univ.filter fun c => (ofUnoriented L.toUnorientedDiagram h).sign
          (ofLinkOrientation L h) c = 1).card -
        2 * (Finset.univ.filter fun c => (ofUnoriented L.toUnorientedDiagram h).sign
          (ofLinkOrientation L h) c = -1).card ∈ J
  have hG : ∀ (v : Canon.LinkHomology.CubeVertex L.numCrossings) x,
      (x.state = v ∧ P x) ↔
        ((G x).state = vertexState v ∧ (G x).quantumDegree ∈ J) := fun v x => by
    rw [KhovanovGenerator.quantumDegree, bracketDegree_generatorEquiv,
      ← card_sign_eq_one_ofLinkOrientation L h, ← card_sign_eq_neg_one_ofLinkOrientation L h]
    exact and_congr_left' ⟨fun hx => congrArg trueSet hx, fun hx => trueSet_injective hx⟩
  refine ⟨fun v => (e v).trans ((labellingsOverEquiv v P).trans (G.subtypeEquiv (hG v))),
    fun u v huv hcard x y => ?_⟩
  have hss := Canon.LinkHomology.RealizationCohomology.vertexState_ssubset huv
  obtain ⟨c, hcu, hcv⟩ := Finset.exists_of_ssubset hss
  have hins : vertexState u = insert c (vertexState v) :=
    (Finset.eq_of_subset_of_card_le (Finset.insert_subset hcu hss.subset)
      (by rw [Finset.card_insert_of_notMem hcv, hcard])).symm
  obtain rfl : u = Function.update v c true :=
    trueSet_injective (hins.trans (trueSet_update v c).symm)
  have hc : v c = false := Bool.eq_false_iff.2 fun ht =>
    hcv (Canon.LinkHomology.mem_vertexState.2 ht)
  refine (hedge v c hc (cubeArrow huv.le).toLoc x y).trans ?_
  rw [← ite_not]
  exact if_congr (bracketDifferential_generatorEquiv_ne_zero_iff L.toUnorientedDiagram h
    (c := c) (x := ⟨v, (e v y).1⟩) (y := ⟨Function.update v c true, (e _ x).1⟩) hc rfl).symm
    rfl rfl

open Canon.LinkHomology Canon.LinkHomology.TorusKnotPart
  Canon.LinkHomology.RealizationCohomology in
/-- **The square in the height two of a Khovanov functor of the diagram of `T(3, 4)` in the
quantum grading `11`.** -/
theorem IsBurnsideFunctor.hasSquare_torusThreeFour
    {F : StrictlyUnitaryLaxFunctor
      (LocallyDiscrete (Cube Canon.LinkDiagram.torusThreeFour.numCrossings)) FiniteSet.{0}}
    (hF : IsBurnsideFunctor Diagram.PD.torusThreeFour Diagram.PD.torusThreeFourOrientation
      {11} F)
    {k : ℕ} (hk : Canon.LinkDiagram.torusThreeFour.numCrossings < k)
    (r : Canon.LinkHomology.SpatialRefinement (toCubeFunctor F) k) :
    Canon.ModTwoCochain.HasSquare ({{base r}} : Set (Set r.Realization)) (2 + k) := by
  obtain ⟨gen, hedge⟩ := hF.exists_edgeCondition Canon.LinkDiagram.isPlanar_torusThreeFour
  -- the proof of `hasSquare_torusThreeFour`, which uses the generators and the edges only
  have hS : (BurnsideCubeFunctor.quot (isStable_lowPart gen)).IsStable (tablePart gen) :=
    isStable_tablePart gen hedge
  refine hasSquare_of_subquotient (isStable_lowPart gen) hS (by omega) r
    (fun v x hx => by rcases hx with hx | ⟨hx, -⟩ <;> omega) (fun c' hc' => ?_)
    (SquareTable.hasSquare_of_isEdgeTable (gen := tableEquiv gen hS)
      (fun u v h hc x y => card_span_tableEquiv gen hedge hS h hc x y) hk _)
  refine ⟨_, isCellCocycle_const gen hedge
    (c' (Finsupp.single (bottomIndex gen hS card_vertex_zero) 1)),
    Finsupp.addHom_ext fun z s => ?_⟩
  obtain ⟨g, hg, rfl⟩ := eq_bottomIndex gen hS z
  rw [← Finsupp.smul_single_one _ s, AddMonoidHom.comp_apply]
  simp only [map_zsmul]
  congr 1
  rw [CellularMap.vertexImage, Canon.ElementComplex.ofValues_single, one_smul]
  show (Canon.ElementComplex.ofValues _) (Finsupp.single _ 1) = _
  rw [Canon.ElementComplex.ofValues_single, one_smul, eq_bottom_zero gen hedge hS hc' g hg]

end KhovanovB
