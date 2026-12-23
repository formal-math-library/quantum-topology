/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Exterior.Data
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.RimSum
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.RimTriangulation
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Theory.Transfer
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Regular.Map
import Canon.Lemmas.HQFT.StateSum.Degree
import Canon.Lemmas.HQFT.StateSum.PatternIdentities
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.GluedCells
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Proofs.Spanning.Connected

/-!
# The vectors of exterior systems of a filling

A rim of the graph of a filling is a family of triangles on the frontier of the thickened graph
with paths to the base point at their vertices and a weight of labels and states there.  A glued
oriented system of tetrahedra in an exterior of the graph whose free faces are this rim and the
triangles of a mark of the surface gives a vector of the surface: at a colouring of the mark, the
sum of the system with the rim weighted and the mark frozen.  These vectors are related to the
filling.

## Main definitions

* `FurtherProofs.HQFTComparison.GraphRim`: weighted rims.
* `FurtherProofs.HQFTComparison.ExteriorSystem`: exterior systems, and their vectors.
* `FurtherProofs.HQFTComparison.RimRelated`: the vectors related to a filling.
* `FurtherProofs.HQFTComparison.IsNaturalRim`: rims that follow images and unions of graphs.

## Main results

* `FurtherProofs.HQFTComparison.unitIso_act_markProj`: the value of a closed related vector.
-/

open Set Function CategoryTheory MonoidalCategory TensorCat HQFT HQFT.StateSum DefectTQFT
  DefectTQFT.SurgeryHQFT FieldTheoryResults.RimSystem FieldTheoryResults.SurgeryHQFT HQFTExterior
open scoped Manifold ContDiff

universe w w' v' v u v₁ u₁

noncomputable section

namespace FurtherProofs.HQFTComparison

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]

/-- The holonomies of a map, closed up by paths from the images of all points, as a degree of
paths. -/
def holonomyDegree {W : Type} [TopologicalSpace W] (φ : FundamentalGroup.Concat X x ≃* G)
    (g : C(W, X)) (η : ∀ p, Path (g p) x) : PathDegree W G where
  deg {a b} p := holonomy φ g (η a) (η b) p
  deg_congr h := holonomy_congr φ g (Path.Homotopic.refl _) (Path.Homotopic.refl _) h
  deg_trans p q := holonomy_trans φ g (η _) (η _) (η _) p q

variable {B : Type u} [Category.{v} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
  {S : BraidedGCrossed k G B} {φ : FundamentalGroup.Concat X x ≃* G}
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsAdditiveSpherical k C] {γ : Grading G C}

/-- A weighted rim of the graph of a filling: triangles on the frontier of the thickened graph,
paths to the base point off the graph and a weight of the labels and states on the frontier. -/
structure GraphRim (P : Filling S φ) (R : Reps k γ) where
  /-- The number of triangles. -/
  card : ℕ
  /-- The triangles. -/
  face : Fin card → C(stdSimplex ℝ (Fin 3), P.bare.W)
  face_mem : ∀ i q, face i q ∈ frontier (graphBody P.graph)
  vertex_mem : ∀ i l, face i (stdSimplex.vertex l) ∈ P.graph.supportᶜ
  /-- The paths to the base point. -/
  path : ∀ q : ↥P.graph.supportᶜ, Path (P.map q) x
  /-- The weight of labels and states. -/
  weight : (P.bare.W → R.Label) → (P.bare.W → ℕ) → k
  isRimFunctional_weight : IsRimFunctional (frontier (graphBody P.graph)) weight

variable {R : Reps k γ}

/-- An exterior of a graph with a glued oriented system whose free faces are the rim and the
triangles of a mark of the surface, and with paths to the base point that extend theirs. -/
structure ExteriorSystem {P : Filling S φ} (r : GraphRim P R) where
  /-- The exterior. -/
  exterior : ExteriorData P
  /-- The mark of the surface. -/
  mark : Mark x exterior.cob.xBase₁
  /-- The system. -/
  system : TetraSystem exterior.cob.W ((𝓡∂ (2 + 1)).boundary exterior.cob.W)
  isGlued : system.IsGlued
  isOriented : system.IsOriented exterior.cob.orientation.toOrientation
  freeFaces_eq : FieldTheoryResults.Orbifold.freeFaces system =
    {f | ∃ i, ∀ q, exterior.place (f q) = r.face i q} ∪
      range fun t : mark.T.Simplex 2 => exterior.cob.incl₁ ∘ t.toSingular
  /-- A homotopy from the map of the exterior to that of the filling. -/
  homotopy : (exterior.cob.charMap.restrict (supportFree P exterior.place)).HomotopyRel
    (pulledMap P exterior.place) (Subtype.val ⁻¹' range exterior.cob.incl₁)
  /-- The paths to the base point. -/
  path : ∀ p, Path (exterior.cob.charMap p) x
  path_rim : ∀ (i : Fin r.card) (l : Fin 3) (p : ↥(supportFree P exterior.place)),
    exterior.place p = r.face i (stdSimplex.vertex l) → (path p).Homotopic
      ((homotopy.toHomotopy.evalAt p).trans (r.path ⟨exterior.place p, p.2⟩))
  path_mark : ∀ v, (path (exterior.cob.incl₁ (mark.T.vertex v))).Homotopic (mark.path v)

namespace ExteriorSystem

variable {P : Filling S φ} {r : GraphRim P R} (E : ExteriorSystem r)

open scoped Classical in
/-- The indicator of a colouring at the middles of the mark of the surface. -/
def markIndicator (c : E.mark.Col φ R) (χ : E.exterior.cob.W → R.Label)
    (s : E.exterior.cob.W → ℕ) : k :=
  if (∀ e, χ (E.exterior.cob.incl₁ (edgePoint E.mark.T e)) = E.mark.label φ R c.1 e) ∧
      ∀ t, s (E.exterior.cob.incl₁ (trianglePoint E.mark.T t)) = c.2 t then 1 else 0

open scoped Classical in
/-- The coordinates of the vector of an exterior system: the sums of the system with the rim
weighted and the mark frozen. -/
def vector [Nonempty R.Label] (c : E.mark.Col φ R) : k :=
  systemSumWith (holonomyDegree φ E.exterior.cob.charMap E.path) E.system R.gp R.gn
    R.labelsOfDegree (fun a b e => Finset.range (R.rank a b e)) R.weight
    (PivotalCategoryB.categoryDim k (R.S 1)) fun χ s =>
      r.weight (extend E.exterior.place χ fun _ => Classical.arbitrary R.Label)
          (extend E.exterior.place s fun _ => 0) *
        E.markIndicator c χ s

end ExteriorSystem

/-- The vectors that the exterior systems of a filling give in the theory of marks and
fillings. -/
def RimRelated [Nonempty R.Label] (rim : ∀ P : Filling S φ, GraphRim P R)
    (L : TransportLaws.{0} φ R) (U : UnionLaws.{0} φ R) (P : Filling S φ)
    (y : (L.kernel U).theory.space P.surface) : Prop :=
  ∃ E : ExteriorSystem (rim P),
    y = (L.kernel U).theory.act E.exterior.toSurface ((L.kernel U).markProj E.mark E.vector)

/-- The triangles of a rim and the paths at their vertices go to those of another along a map. -/
structure RimImage {P Q : Filling S φ} (r : GraphRim P R) (r' : GraphRim Q R)
    (j : P.bare.W → Q.bare.W) : Prop where
  face_eq : ∀ i, ∃ i', ∀ q, r'.face i' q = j (r.face i q)
  path_eq : ∀ i l (h : j (r.face i (stdSimplex.vertex l)) ∈ Q.graph.supportᶜ),
    ∃ e : P.map ⟨r.face i (stdSimplex.vertex l), r.vertex_mem i l⟩ =
        Q.map ⟨j (r.face i (stdSimplex.vertex l)), h⟩,
      ((r'.path ⟨_, h⟩).cast e rfl).Homotopic (r.path ⟨_, r.vertex_mem i l⟩)

/-- A choice of rims that follows images and disjoint unions of graphs: triangles and paths are
carried along, weights multiply, and without points the weight is one. -/
structure IsNaturalRim (rim : ∀ P : Filling S φ, GraphRim P R) : Prop where
  image : ∀ (P Q : Filling S φ) (j : P.bare.W → Q.bare.W) (F : P.GraphImage Q j),
    Continuous j → Injective j → Function.Bijective F.index →
    RimImage (rim P) (rim Q) j ∧
      (∀ i', ∃ i, ∀ q, (rim Q).face i' q = j ((rim P).face i q)) ∧
      ∀ χ s, (rim Q).weight χ s = (rim P).weight (χ ∘ j) (s ∘ j)
  union : ∀ (P P' Q : Filling S φ) (i : P.bare.W → Q.bare.W) (j : P'.bare.W → Q.bare.W)
    (F : P.GraphImage Q i) (F' : P'.GraphImage Q j),
    Continuous i → Continuous j → Injective i → Injective j → IsCompl (range i) (range j) →
    IsCompl (range F.index) (range F'.index) →
    RimImage (rim P) (rim Q) i ∧ RimImage (rim P') (rim Q) j ∧
      (∀ a, (∃ b, ∀ q, (rim Q).face a q = i ((rim P).face b q)) ∨
        ∃ b, ∀ q, (rim Q).face a q = j ((rim P').face b q)) ∧
      ∀ χ s, (rim Q).weight χ s =
        (rim P).weight (χ ∘ i) (s ∘ i) * (rim P').weight (χ ∘ j) (s ∘ j)
  weight_empty : ∀ P : Filling S φ, IsEmpty P.bare.W → ∀ χ s, (rim P).weight χ s = 1

/-- **The value of a closed related vector**: its only coordinate. -/
theorem unitIso_act_markProj (L : TransportLaws.{0} φ R) (U : UnionLaws.{0} φ R)
    {M N : XManifold.{0} X x 2} (f : M.XHomeomorph N) (hM : IsEmpty M.M) (hN : IsEmpty N.M)
    (m : Mark x M) (v : m.Col φ R → k) (c : m.Col φ R) :
    (L.kernel U).theory.unitIso N hN ((L.kernel U).theory.act f ((L.kernel U).markProj m v)) =
      v c := by
  set K := L.kernel U
  refine (FieldTheoryResults.SurgeryHQFT.unitIso_act K.theory f hM hN _).trans ?_
  change K.coord M (K.markProj m v) (K.emptyCol hM) = v c
  exact (congrFun (K.coord_markProj _ _) _).trans (K.refl_mulVec_empty hM m _ _ c _)

end FurtherProofs.HQFTComparison

end
