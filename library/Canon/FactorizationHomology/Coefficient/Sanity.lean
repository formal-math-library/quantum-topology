import Canon.FactorizationHomology.Coefficient
import Canon.FactorizationHomology.DiskCells.Sanity
import Canon.Lemmas.FactorizationHomology.DiskUnit
import Canon.Lemmas.FactorizationHomology.ZeroAlgebraMonoidal
import Canon.Lemmas.FactorizationHomology.ZeroRingDisks
import Canon.Lemmas.PrOperad.Cells
import Canon.Lemmas.PrOperad.BraidedCyclicRepresentations
import Canon.Lemmas.PrOperad.CyclicRepresentations
import Canon.Lemmas.PrOperad.ModuleCat

/-!
# Tests for the disk algebra of a balanced braided monoidal category

The standard operations of the little disks:

* the multiplication puts the first plane on the left half and the second on the right half,
  keeping the second coordinate (`Disk2Op.mulMap_map`);
* the isotopies start and end where the definition needs them: associativity between the two
  iterated multiplications, the units between the identity and the multiplication with the
  empty family, the braiding between the multiplication and the exchange followed by it, the
  rotation at the identity at both ends (`Disk2Op.assocIsotopy_ends`,
  `Disk2Op.unitIsotopy_ends`, `Disk2Op.braidIsotopy_ends`, `Disk2Op.rotationIsotopy_ends`), so
  that the composites have the faces of the homotopies (`Disk2Op.faces_agree`) and the ten
  2-simplices have the expected edges (`Disk2Op.faces_relationCells`);
* read through the identity, the cells of a balanced braided monoidal category are their own
  image (`isBalancedBraidedImage_id`), and the cells of associativity, of the units, of the
  exchange and of the loop are then forced (`isBalancedBraidedImage_assoc_iff` and the tests
  after it); examples are modules, and representations of a cyclic group with a twist that is
  no involution or a braiding that is not symmetric; `-1` on modules over `ℤ` has no image
  (`not_isBalancedBraidedImage_neg`);
* the isotopies are tied to the orientation through the cells themselves
  (`Disk2Op.relationCells_orientation`), and their values are forced
  (`IsDiskAlgebraOf.values_iff`);
* the pairing can be met: whatever equalities hold between faces of the ten cells of the disks
  hold between the same faces of the cells of any balanced braided monoidal category
  (`faces_consistent`), since the faces are twelve pairwise distinct embeddings, each paired
  with one morphism of families of the category (`Disk2Op.node_injective`,
  `Disk2Op.faces_eq_node`, `standard_faces_eq_node`); and a disk algebra with these values is
  the disk algebra of the category (`IsDiskAlgebraOf.values_consistent`);
* the orientation conventions: at half time the first plane is below and the second above,
  and at a quarter of the loop `(1, 0)` is at `(0, 1)` (`Disk2Op.braidIsotopy_half`,
  `Disk2Op.rotationIsotopy_quarter`); the two loops are not constant
  (`Disk2Op.rotationIsotopy_not_constant`).

Properties of every disk algebra `𝔸` of `(A, θ)`:

* the value on the plane is `A`, the multiplication goes to the tensor product, the exchange to
  the exchange and the empty family to the unit object (`IsDiskAlgebraOf.app_mulMap`,
  `IsDiskAlgebraOf.app_swapMap`, `IsDiskAlgebraOf.app_unitMap`,
  `IsDiskAlgebraOf.app_pt_plane`);
* it is a symmetric monoidal functor, `θ` satisfies the balancing axiom, and `𝔸` determines
  `θ` and the braiding (`IsDiskAlgebraOf.isSymMonFunctor`, `IsDiskAlgebraOf.isTwist`,
  `IsDiskAlgebraOf.twist_unique`, `IsDiskAlgebraOf.braiding_unique`).

The values can be met by a map of the disks: over the zero ring the zero algebra is the algebra
of the zero category (`exists_isDiskAlgebraOf_zeroRing`).

Non-examples: over a nontrivial ring the zero algebra, whose value on every plane is the zero
category, is the algebra of nothing, as it is not symmetric monoidal
(`not_isDiskAlgebraOf_zero`), and no map is the algebra of the modules over `ℤ` with `-1` in
place of a twist (`not_isDiskAlgebraOf_neg`).
-/

namespace FactorizationHomology

universe w u

open CategoryTheory MonoidalCategory Simplicial Opposite

open InfinityCat InfinityCat.OperadicNerve

noncomputable section


namespace Disk2Op

open IncreasingMap

theorem mulMap_map (p : EuclideanSpace ℝ (Fin 2)) :
    (mulMap.map 0 p 0 = -Real.exp (-p 0) ∧ mulMap.map 0 p 1 = p 1) ∧
      (mulMap.map 1 p 0 = Real.exp (p 0) ∧ mulMap.map 1 p 1 = p 1) :=
  ⟨⟨rfl, rfl⟩, rfl, rfl⟩

theorem mulMap_halves (p q : EuclideanSpace ℝ (Fin 2)) :
    mulMap.map 0 p 0 < 0 ∧ 0 < mulMap.map 1 q 0 :=
  ⟨negExp_neg (p 0), exp_pos (q 0)⟩

theorem unitMap_index : unitMap.index = Fin.elim0 :=
  funext fun i => i.elim0

theorem swapMap_index : swapMap.index = ![1, 0] ∧ ∀ i p, swapMap.map i p = p :=
  ⟨rfl, fun _ p => congrFun PlaneMap.prod_id p⟩

theorem assocIsotopy_ends :
    assocIsotopy 0 = mulLeftMap.comp mulMap ∧ assocIsotopy 1 = mulRightMap.comp mulMap :=
  ⟨PlanesEmbedding.ext' rfl (funext fun _ =>
      congrArg (fun a => PlaneMap.prod (a : IncreasingMap) IncreasingMap.id) (mix_zero _ _)),
    PlanesEmbedding.ext' rfl (funext fun _ =>
      congrArg (fun a => PlaneMap.prod (a : IncreasingMap) IncreasingMap.id) (mix_one _ _))⟩

theorem unitIsotopy_ends :
    (∀ a, unitIsotopy a 0 = PlanesEmbedding.refl 1) ∧
      unitIsotopy .exp 1 = unitLeftMap.comp mulMap ∧
        unitIsotopy .negExp 1 = unitRightMap.comp mulMap :=
  ⟨fun _ => PlanesEmbedding.ext' (funext fun _ => Subsingleton.elim _ _) (funext fun _ =>
      (congrArg (fun b => PlaneMap.prod (b : IncreasingMap) IncreasingMap.id) (mix_zero _ _)).trans
        PlaneMap.prod_id),
    PlanesEmbedding.ext' rfl (funext fun _ =>
      congrArg (fun b => PlaneMap.prod (b : IncreasingMap) IncreasingMap.id) (mix_one _ _)),
    PlanesEmbedding.ext' rfl (funext fun _ =>
      congrArg (fun b => PlaneMap.prod (b : IncreasingMap) IncreasingMap.id) (mix_one _ _))⟩

theorem braidIsotopy_ends :
    braidIsotopy 0 = mulMap ∧ braidIsotopy 1 = swapMap.comp mulMap := by
  refine ⟨PlanesEmbedding.ext' rfl (funext fun i => funext fun p => ?_),
    PlanesEmbedding.ext' (funext fun i => Subsingleton.elim _ _)
      (funext fun i => funext fun p => ?_)⟩
  · change PlaneMap.rot (Real.pi * (0 : ℝ)) (mulMap.map i (PlaneMap.rot (-(Real.pi * (0 : ℝ))) p))
      = mulMap.map i p
    rw [mul_zero, neg_zero, PlaneMap.rot_zero, id, id]
  · change PlaneMap.rot (Real.pi * (1 : ℝ)) (mulMap.map i (PlaneMap.rot (-(Real.pi * (1 : ℝ))) p))
      = mulMap.map (swapMap.index i) (swapMap.map i p)
    rw [mul_one Real.pi, swapMap_index.2]
    refine PiLp.ext fun j => ?_
    fin_cases i <;> fin_cases j <;>
      simp [PlaneMap.rot, mulMap, swapMap, strips, PlaneMap.prod]

theorem rotationIsotopy_ends :
    rotationIsotopy 0 = PlanesEmbedding.refl 1 ∧ rotationIsotopy 1 = PlanesEmbedding.refl 1 := by
  refine ⟨PlanesEmbedding.ext' rfl (funext fun i => ?_),
    PlanesEmbedding.ext' rfl (funext fun i => ?_)⟩
  · change PlaneMap.rot (2 * Real.pi * (0 : ℝ)) = id
    rw [mul_zero, PlaneMap.rot_zero]
  · change PlaneMap.rot (2 * Real.pi * (1 : ℝ)) = id
    rw [mul_one, PlaneMap.rot_two_pi]

/-- The composites of the standard embeddings are the ends of the standard isotopies, so the
2-simplices can be composed: the third edge of each composite is an edge of the homotopy. -/
theorem faces_agree :
    (Disk2Op.{u} false false : SSet.{u + 1}).δ 1 (relationCells 0) =
        (Disk2Op.{u} false false : SSet.{u + 1}).δ 1 (relationCells 2) ∧
      (Disk2Op.{u} false false : SSet.{u + 1}).δ 1 (relationCells 1) =
        (Disk2Op.{u} false false : SSet.{u + 1}).δ 2 (relationCells 2) ∧
      (Disk2Op.{u} false false : SSet.{u + 1}).δ 1 (relationCells 3) =
        (Disk2Op.{u} false false : SSet.{u + 1}).δ 2 (relationCells 4) ∧
      (Disk2Op.{u} false false : SSet.{u + 1}).δ 1 (relationCells 5) =
        (Disk2Op.{u} false false : SSet.{u + 1}).δ 2 (relationCells 6) ∧
      (Disk2Op.{u} false false : SSet.{u + 1}).δ 1 (relationCells 7) =
        (Disk2Op.{u} false false : SSet.{u + 1}).δ 2 (relationCells 8) :=
  ⟨(δ_one_compositeSimplex ..).trans
      ((congrArg embeddingEdge (assocIsotopy_ends.1).symm).trans (δ_one_homotopySimplex ..).symm),
    (δ_one_compositeSimplex ..).trans
      ((congrArg embeddingEdge (assocIsotopy_ends.2).symm).trans (δ_two_homotopySimplex ..).symm),
    (δ_one_compositeSimplex ..).trans
      ((congrArg embeddingEdge (unitIsotopy_ends.2.1).symm).trans (δ_two_homotopySimplex ..).symm),
    (δ_one_compositeSimplex ..).trans
      ((congrArg embeddingEdge (unitIsotopy_ends.2.2).symm).trans (δ_two_homotopySimplex ..).symm),
    (δ_one_compositeSimplex ..).trans
      ((congrArg embeddingEdge (braidIsotopy_ends.2).symm).trans (δ_two_homotopySimplex ..).symm)⟩

/-- The first edges of the composites are the multiplications with a plane kept, the units with
a plane added and the exchange; their second edges are the multiplication. -/
theorem faces_relationCells :
    (Disk2Op.{u} false false : SSet.{u + 1}).δ 2 (relationCells 0) = embeddingEdge mulLeftMap ∧
      (Disk2Op.{u} false false : SSet.{u + 1}).δ 2 (relationCells 1) = embeddingEdge mulRightMap ∧
      (Disk2Op.{u} false false : SSet.{u + 1}).δ 2 (relationCells 3) = embeddingEdge unitLeftMap ∧
      (Disk2Op.{u} false false : SSet.{u + 1}).δ 2 (relationCells 5) = embeddingEdge unitRightMap ∧
      (Disk2Op.{u} false false : SSet.{u + 1}).δ 2 (relationCells 7) = embeddingEdge swapMap ∧
      (Disk2Op.{u} false false : SSet.{u + 1}).δ 0 (relationCells 0) = embeddingEdge mulMap ∧
      (Disk2Op.{u} false false : SSet.{u + 1}).δ 1 (relationCells 9) =
        embeddingEdge (PlanesEmbedding.refl 1) :=
  ⟨δ_two_compositeSimplex .., δ_two_compositeSimplex .., δ_two_compositeSimplex ..,
    δ_two_compositeSimplex .., δ_two_compositeSimplex .., δ_zero_compositeSimplex ..,
    (δ_one_homotopySimplex ..).trans (congrArg embeddingEdge rotationIsotopy_ends.1)⟩

/-- Half-way through the braiding the first plane is in the lower half-plane and the second in
the upper one: the exchange is counterclockwise. -/
theorem braidIsotopy_half (t : unitInterval) (ht : (t : ℝ) = 1 / 2)
    (p q : EuclideanSpace ℝ (Fin 2)) :
    (braidIsotopy t).map 0 p 1 < 0 ∧ 0 < (braidIsotopy t).map 1 q 1 := by
  change Real.sin (Real.pi * (t : ℝ)) *
        (mulMap.map 0 (PlaneMap.rot (-(Real.pi * (t : ℝ))) p) 0) +
      Real.cos (Real.pi * (t : ℝ)) * (mulMap.map 0 (PlaneMap.rot (-(Real.pi * (t : ℝ))) p) 1) < 0 ∧
    0 < Real.sin (Real.pi * (t : ℝ)) *
        (mulMap.map 1 (PlaneMap.rot (-(Real.pi * (t : ℝ))) q) 0) +
      Real.cos (Real.pi * (t : ℝ)) * (mulMap.map 1 (PlaneMap.rot (-(Real.pi * (t : ℝ))) q) 1)
  rw [ht, mul_one_div, Real.sin_pi_div_two, Real.cos_pi_div_two]
  simp only [one_mul, zero_mul, add_zero]
  exact mulMap_halves _ _

/-- A quarter of the rotation loop sends `(1, 0)` to `(0, 1)`: the loop is counterclockwise. -/
theorem rotationIsotopy_quarter (t : unitInterval) (ht : (t : ℝ) = 1 / 4) :
    (rotationIsotopy t).map 0 !₂[(1 : ℝ), 0] = !₂[(0 : ℝ), 1] := by
  change PlaneMap.rot (2 * Real.pi * (t : ℝ)) !₂[(1 : ℝ), 0] = _
  rw [ht, show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring]
  refine PiLp.ext fun j => ?_
  fin_cases j <;> simp [PlaneMap.rot]

theorem rotationIsotopy_not_constant :
    homotopySimplex.{u} rotationIsotopy (fun _ => rfl) continuous_rotationIsotopy ≠
      compositeSimplex (rotationIsotopy 1) (PlanesEmbedding.refl 1) := by
  intro h
  let t : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
  have h1 : rotationIsotopy t = PlanesEmbedding.refl 1 :=
    (apply_of_isotopySimplex_eq _ _ h t).trans
      ((PlanesEmbedding.comp_refl _).trans rotationIsotopy_ends.2)
  have h2 := congrArg (fun f : PlanesEmbedding 1 1 => f.map 0 !₂[(1 : ℝ), 0] 1) h1
  simp only [rotationIsotopy_quarter t rfl] at h2
  exact one_ne_zero (h2 : (1 : ℝ) = 0)

/-- The number of the node of the face `δ i` of the cell `a`. -/
def faceNode : Fin 10 → Fin 3 → Fin 12 :=
  ![![4, 2, 0],
    ![4, 3, 1],
    ![9, 2, 3],
    ![4, 10, 6],
    ![9, 9, 10],
    ![4, 11, 7],
    ![9, 9, 11],
    ![4, 5, 8],
    ![9, 4, 5],
    ![9, 9, 9]]

/-- The twelve edges that occur as faces of the cells. -/
def node : Fin 12 → (Disk2Op.{u} false false : SSet.{u + 1}) _⦋1⦌ :=
  ![embeddingEdge mulLeftMap,
    embeddingEdge mulRightMap,
    embeddingEdge (mulLeftMap.comp mulMap),
    embeddingEdge (mulRightMap.comp mulMap),
    embeddingEdge mulMap,
    embeddingEdge (swapMap.comp mulMap),
    embeddingEdge unitLeftMap,
    embeddingEdge unitRightMap,
    embeddingEdge swapMap,
    embeddingEdge (PlanesEmbedding.refl 1),
    embeddingEdge (unitLeftMap.comp mulMap),
    embeddingEdge (unitRightMap.comp mulMap)]

/-- The numbers of planes at the origin and at the end of an edge. -/
def arity (e : (Disk2Op.{u} false false : SSet.{u + 1}) _⦋1⦌) : ℕ × ℕ :=
  ((OperadicNerve.family ((Disk2Op.{u} false false : SSet.{u + 1}).δ 1 e).1).1,
    (OperadicNerve.family ((Disk2Op.{u} false false : SSet.{u + 1}).δ 0 e).1).1)

theorem arity_embeddingEdge {m n : ℕ} (f : PlanesEmbedding m n) :
    arity (embeddingEdge.{u} f) = (m, n) := by
  unfold arity
  rw [δ_one_embeddingEdge, δ_zero_embeddingEdge, OperadicNerve.family_vertex,
    OperadicNerve.family_vertex]

theorem node_injective : Function.Injective node.{u} := by
  have h1 : mulLeftMap ≠ mulRightMap := fun h =>
    absurd (congrArg (fun f : PlanesEmbedding 3 2 => f.index 1) h) (by decide)
  have h2 : mulLeftMap.comp mulMap ≠ mulRightMap.comp mulMap := fun h => by
    have e := congrArg (fun f : PlanesEmbedding 3 1 => f.map 0 0 0) h
    change -Real.exp (-(-Real.exp (-(0 : ℝ)))) = -Real.exp (-(0 : ℝ)) at e
    simp at e
  have h3 : mulMap ≠ swapMap.comp mulMap := fun h => by
    have e := congrArg (fun f : PlanesEmbedding 2 1 => f.map 0 0 0) h
    change -Real.exp (-(0 : ℝ)) = Real.exp (0 : ℝ) at e
    simp at e
    norm_num at e
  have h4 : unitLeftMap ≠ unitRightMap := fun h =>
    absurd (congrArg (fun f : PlanesEmbedding 1 2 => f.index 0) h) (by decide)
  have h5 : PlanesEmbedding.refl 1 ≠ unitLeftMap.comp mulMap := fun h => by
    have e := congrArg (fun f : PlanesEmbedding 1 1 => f.map 0 0 0) h
    change (0 : ℝ) = Real.exp (0 : ℝ) at e
    simp at e
  have h6 : PlanesEmbedding.refl 1 ≠ unitRightMap.comp mulMap := fun h => by
    have e := congrArg (fun f : PlanesEmbedding 1 1 => f.map 0 0 0) h
    change (0 : ℝ) = -Real.exp (-(0 : ℝ)) at e
    simp at e
  have h7 : unitLeftMap.comp mulMap ≠ unitRightMap.comp mulMap := fun h => by
    have e := congrArg (fun f : PlanesEmbedding 1 1 => f.map 0 0 0) h
    change Real.exp (0 : ℝ) = -Real.exp (-(0 : ℝ)) at e
    simp at e
    norm_num at e
  have harity : ∀ a, arity (node.{u} a) = (![(3, 2), (3, 2), (3, 1), (3, 1), (2, 1), (2, 1), (1, 2), (1, 2), (2, 2), (1, 1), (1, 1), (1, 1)] : Fin 12 → ℕ × ℕ) a := by
    intro a
    fin_cases a <;> exact arity_embeddingEdge _
  have hpair : ∀ a b : Fin 12,
      (![(3, 2), (3, 2), (3, 1), (3, 1), (2, 1), (2, 1), (1, 2), (1, 2), (2, 2), (1, 1), (1, 1), (1, 1)] : Fin 12 → ℕ × ℕ) a =
          (![(3, 2), (3, 2), (3, 1), (3, 1), (2, 1), (2, 1), (1, 2), (1, 2), (2, 2), (1, 1), (1, 1), (1, 1)] : Fin 12 → ℕ × ℕ) b →
        a = b ∨ (a, b) ∈ [(0, 1), (2, 3), (4, 5), (6, 7), (9, 10), (9, 11), (10, 11), (1, 0), (3, 2), (5, 4), (7, 6), (10, 9), (11, 9), (11, 10)] := by
    decide
  intro a b h
  rcases hpair a b ((harity a).symm.trans ((congrArg arity h).trans (harity b))) with e | e
  · exact e
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at e
  rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact absurd (embeddingEdge_injective h) h1
  · exact absurd (embeddingEdge_injective h) h2
  · exact absurd (embeddingEdge_injective h) h3
  · exact absurd (embeddingEdge_injective h) h4
  · exact absurd (embeddingEdge_injective h) h5
  · exact absurd (embeddingEdge_injective h) h6
  · exact absurd (embeddingEdge_injective h) h7
  · exact absurd (embeddingEdge_injective h) h1.symm
  · exact absurd (embeddingEdge_injective h) h2.symm
  · exact absurd (embeddingEdge_injective h) h3.symm
  · exact absurd (embeddingEdge_injective h) h4.symm
  · exact absurd (embeddingEdge_injective h) h5.symm
  · exact absurd (embeddingEdge_injective h) h6.symm
  · exact absurd (embeddingEdge_injective h) h7.symm

/-- The faces of the ten cells are the nodes. -/
theorem faces_eq_node (a : Fin 10) (i : Fin 3) :
    (Disk2Op.{u} false false : SSet.{u + 1}).δ i (relationCells a) = node (faceNode a i) := by
  fin_cases a <;> fin_cases i
  · exact δ_zero_compositeSimplex ..
  · exact δ_one_compositeSimplex ..
  · exact δ_two_compositeSimplex ..
  · exact δ_zero_compositeSimplex ..
  · exact δ_one_compositeSimplex ..
  · exact δ_two_compositeSimplex ..
  · exact δ_zero_isotopySimplex ..
  · exact (δ_one_homotopySimplex ..).trans (congrArg embeddingEdge assocIsotopy_ends.1)
  · exact (δ_two_homotopySimplex ..).trans (congrArg embeddingEdge assocIsotopy_ends.2)
  · exact δ_zero_compositeSimplex ..
  · exact δ_one_compositeSimplex ..
  · exact δ_two_compositeSimplex ..
  · exact δ_zero_isotopySimplex ..
  · exact (δ_one_homotopySimplex ..).trans (congrArg embeddingEdge (unitIsotopy_ends.1 _))
  · exact (δ_two_homotopySimplex ..).trans (congrArg embeddingEdge unitIsotopy_ends.2.1)
  · exact δ_zero_compositeSimplex ..
  · exact δ_one_compositeSimplex ..
  · exact δ_two_compositeSimplex ..
  · exact δ_zero_isotopySimplex ..
  · exact (δ_one_homotopySimplex ..).trans (congrArg embeddingEdge (unitIsotopy_ends.1 _))
  · exact (δ_two_homotopySimplex ..).trans (congrArg embeddingEdge unitIsotopy_ends.2.2)
  · exact δ_zero_compositeSimplex ..
  · exact δ_one_compositeSimplex ..
  · exact δ_two_compositeSimplex ..
  · exact δ_zero_isotopySimplex ..
  · exact (δ_one_homotopySimplex ..).trans (congrArg embeddingEdge braidIsotopy_ends.1)
  · exact (δ_two_homotopySimplex ..).trans (congrArg embeddingEdge braidIsotopy_ends.2)
  · exact δ_zero_isotopySimplex ..
  · exact (δ_one_homotopySimplex ..).trans (congrArg embeddingEdge rotationIsotopy_ends.1)
  · exact (δ_two_homotopySimplex ..).trans (congrArg embeddingEdge rotationIsotopy_ends.2)

/-- The cells of the multiplication, of the half-turn and of the loop are those of motions in
the counterclockwise sense: the first plane is the left half and passes below the second, and at
a quarter of the loop `(1, 0)` is at `(0, 1)`. -/
theorem relationCells_orientation :
    (relationCells.{u} 7 = compositeSimplex swapMap mulMap ∧
        ∀ p q : EuclideanSpace ℝ (Fin 2), mulMap.map 0 p 0 < 0 ∧ 0 < mulMap.map 1 q 0) ∧
      (relationCells.{u} 8 = homotopySimplex braidIsotopy (fun _ => rfl) continuous_braidIsotopy ∧
        ∀ (t : unitInterval), (t : ℝ) = 1 / 2 → ∀ p q : EuclideanSpace ℝ (Fin 2),
          (braidIsotopy t).map 0 p 1 < 0 ∧ 0 < (braidIsotopy t).map 1 q 1) ∧
      relationCells.{u} 9 = homotopySimplex rotationIsotopy (fun _ => rfl)
          continuous_rotationIsotopy ∧
        ∀ (t : unitInterval), (t : ℝ) = 1 / 4 →
          (rotationIsotopy t).map 0 !₂[(1 : ℝ), 0] = !₂[(0 : ℝ), 1] :=
  ⟨⟨rfl, mulMap_halves⟩, ⟨rfl, braidIsotopy_half⟩, rfl, rotationIsotopy_quarter⟩

end Disk2Op

open PrTensor PrTensor.PrOp PrTensor.PrOp.Fam

/-- Read through the identity, the structure of a balanced braided monoidal category with
cocontinuous linear tensor product is its own image. -/
theorem isBalancedBraidedImage_id {k : Type w} [CommRing k] (A : CategoryTheory.Pr.{w, w, w+1} k)
    [MonoidalCategory A.carrier] [BraidedCategory A.carrier] (θ : 𝟭 A.carrier ≅ 𝟭 A.carrier)
    (hθ : TensorCat.IsTwist θ)
    (tensor : IsCocontinuousMultilinear k (uncurry₂ (curriedTensor A.carrier))) :
    IsBalancedBraidedImage (𝟙 (PrOp.{w} k)) A θ (PrOp.edge (Fam.unitHom A))
      ![PrOp.triangle (Fam.tensorLeftHom A tensor) (Fam.tensorHom A tensor) (𝟙 _),
        PrOp.triangle (Fam.tensorRightHom A tensor) (Fam.tensorHom A tensor) (𝟙 _),
        PrOp.homotopy (Fam.associatorCell A tensor),
        PrOp.triangle (Fam.unitLeftHom A) (Fam.tensorHom A tensor) (𝟙 _),
        PrOp.homotopy (Groupoid.inv (Fam.leftUnitorCell A tensor)),
        PrOp.triangle (Fam.unitRightHom A) (Fam.tensorHom A tensor) (𝟙 _),
        PrOp.homotopy (Groupoid.inv (Fam.rightUnitorCell A tensor)),
        PrOp.triangle (Fam.Hom.swap A A) (Fam.tensorHom A tensor) (𝟙 _),
        PrOp.homotopy (Fam.braidingCell A tensor), PrOp.homotopy (Fam.twistCell A θ)] :=
  ⟨hθ, rfl, tensor, rfl,
    ⟨_, 𝟙 _, rfl, _, 𝟙 _, Fam.associatorCell A tensor, rfl, rfl,
      (Category.comp_id _).trans (Category.id_comp _).symm⟩,
    ⟨_, 𝟙 _, _, rfl, rfl, Category.comp_id _⟩, ⟨_, 𝟙 _, _, rfl, rfl, Category.comp_id _⟩,
    ⟨_, 𝟙 _, _, rfl, rfl, Category.comp_id _⟩⟩

end

end FactorizationHomology

noncomputable section

namespace PrTensor.PrOp

universe w

open CategoryTheory MonoidalCategory Simplicial Opposite

open PrOp.Fam FactorizationHomology

variable {k : Type w} [CommRing k]

/-- The category of modules over a commutative ring, as a locally presentable linear
category. -/
abbrev modules (k : Type w) [CommRing k] : Pr.{w, w, w+1} k where
  carrier := ModuleCat.{w} k
  isLocallyPresentable := isLocallyPresentable_moduleCat k

/-- The tensor product of modules is cocontinuous and linear in each variable. -/
theorem isCocontinuousMultilinear_tensor_modules (k : Type w) [CommRing k] :
    IsCocontinuousMultilinear k (uncurry₂ (curriedTensor (modules k).carrier)) :=
  isCocontinuousMultilinear_uncurry₂ _
    (additive_linear_preservesColimits_curriedTensor_flip_obj k)
    (additive_linear_preservesColimits_curriedTensor_obj k)

/-- The modules over a commutative ring, a symmetric monoidal category, with the trivial
twist. -/
theorem exists_isBalancedBraidedImage_modules (k : Type w) [CommRing k] :
    ∃ e c, IsBalancedBraidedImage (𝟙 (PrOp.{w} k)) (modules k) (Iso.refl _) e c :=
  ⟨_, _, isBalancedBraidedImage_id (modules k) _ (fun X Y => by simp)
    (isCocontinuousMultilinear_tensor_modules k)⟩

section Iff

variable (A : Pr.{w, w, w+1} k) [MonoidalCategory A.carrier] [BraidedCategory A.carrier]
  (θ : 𝟭 A.carrier ≅ 𝟭 A.carrier) (hθ : TensorCat.IsTwist θ)
  (tensor : IsCocontinuousMultilinear k (uncurry₂ (curriedTensor A.carrier)))
include hθ

theorem isBalancedBraidedImage_assoc_iff
    (c : tensorLeftHom A tensor ≫ tensorHom A tensor ⟶
      tensorRightHom A tensor ≫ tensorHom A tensor) :
    IsBalancedBraidedImage (𝟙 (PrOp.{w} k)) A θ (edge (unitHom A))
      ![triangle (tensorLeftHom A tensor) (tensorHom A tensor) (𝟙 _),
        triangle (tensorRightHom A tensor) (tensorHom A tensor) (𝟙 _),
        homotopy c,
        triangle (unitLeftHom A) (tensorHom A tensor) (𝟙 _),
        homotopy (Groupoid.inv (leftUnitorCell A tensor)),
        triangle (unitRightHom A) (tensorHom A tensor) (𝟙 _),
        homotopy (Groupoid.inv (rightUnitorCell A tensor)),
        triangle (Hom.swap A A) (tensorHom A tensor) (𝟙 _),
        homotopy (braidingCell A tensor),
        homotopy (twistCell A θ)] ↔
      c = associatorCell A tensor := by
  refine ⟨?_, fun h => h ▸ isBalancedBraidedImage_id A θ hθ tensor⟩
  rintro ⟨-, -, _, -, ⟨h, a, hL, hR⟩, -⟩
  obtain rfl : tensorLeftHom A tensor ≫ tensorHom A tensor = h := edge_injective
    ((δ_one_triangle ..).symm.trans ((congrArg _ hL).trans (δ_one_triangle ..)))
  obtain rfl : 𝟙 _ = a := triangle_injective _ _ hL
  exact (Category.comp_id c).symm.trans
    ((IsCompositeCell.unique ⟨_, 𝟙 _, c, rfl, rfl, rfl⟩ hR).trans (Category.id_comp _))

theorem isBalancedBraidedImage_leftUnit_iff
    (c : 𝟙 (Fam.single A) ⟶ unitLeftHom A ≫ tensorHom A tensor) :
    IsBalancedBraidedImage (𝟙 (PrOp.{w} k)) A θ (edge (unitHom A))
      ![triangle (tensorLeftHom A tensor) (tensorHom A tensor) (𝟙 _),
        triangle (tensorRightHom A tensor) (tensorHom A tensor) (𝟙 _),
        homotopy (associatorCell A tensor),
        triangle (unitLeftHom A) (tensorHom A tensor) (𝟙 _),
        homotopy c,
        triangle (unitRightHom A) (tensorHom A tensor) (𝟙 _),
        homotopy (Groupoid.inv (rightUnitorCell A tensor)),
        triangle (Hom.swap A A) (tensorHom A tensor) (𝟙 _),
        homotopy (braidingCell A tensor),
        homotopy (twistCell A θ)] ↔
      c = Groupoid.inv (leftUnitorCell A tensor) := by
  refine ⟨?_, fun h => h ▸ isBalancedBraidedImage_id A θ hθ tensor⟩
  rintro ⟨-, -, _, -, -, hc, -⟩
  exact (Category.comp_id c).symm.trans (IsCompositeCell.unique ⟨_, 𝟙 _, c, rfl, rfl, rfl⟩ hc)

theorem isBalancedBraidedImage_rightUnit_iff
    (c : 𝟙 (Fam.single A) ⟶ unitRightHom A ≫ tensorHom A tensor) :
    IsBalancedBraidedImage (𝟙 (PrOp.{w} k)) A θ (edge (unitHom A))
      ![triangle (tensorLeftHom A tensor) (tensorHom A tensor) (𝟙 _),
        triangle (tensorRightHom A tensor) (tensorHom A tensor) (𝟙 _),
        homotopy (associatorCell A tensor),
        triangle (unitLeftHom A) (tensorHom A tensor) (𝟙 _),
        homotopy (Groupoid.inv (leftUnitorCell A tensor)),
        triangle (unitRightHom A) (tensorHom A tensor) (𝟙 _),
        homotopy c,
        triangle (Hom.swap A A) (tensorHom A tensor) (𝟙 _),
        homotopy (braidingCell A tensor),
        homotopy (twistCell A θ)] ↔
      c = Groupoid.inv (rightUnitorCell A tensor) := by
  refine ⟨?_, fun h => h ▸ isBalancedBraidedImage_id A θ hθ tensor⟩
  rintro ⟨-, -, _, -, -, -, hc, -⟩
  exact (Category.comp_id c).symm.trans (IsCompositeCell.unique ⟨_, 𝟙 _, c, rfl, rfl, rfl⟩ hc)

theorem isBalancedBraidedImage_braid_iff
    (c : tensorHom A tensor ⟶ Hom.swap A A ≫ tensorHom A tensor) :
    IsBalancedBraidedImage (𝟙 (PrOp.{w} k)) A θ (edge (unitHom A))
      ![triangle (tensorLeftHom A tensor) (tensorHom A tensor) (𝟙 _),
        triangle (tensorRightHom A tensor) (tensorHom A tensor) (𝟙 _),
        homotopy (associatorCell A tensor),
        triangle (unitLeftHom A) (tensorHom A tensor) (𝟙 _),
        homotopy (Groupoid.inv (leftUnitorCell A tensor)),
        triangle (unitRightHom A) (tensorHom A tensor) (𝟙 _),
        homotopy (Groupoid.inv (rightUnitorCell A tensor)),
        triangle (Hom.swap A A) (tensorHom A tensor) (𝟙 _),
        homotopy c,
        homotopy (twistCell A θ)] ↔
      c = braidingCell A tensor := by
  refine ⟨?_, fun h => h ▸ isBalancedBraidedImage_id A θ hθ tensor⟩
  rintro ⟨-, -, _, -, -, -, -, hc⟩
  exact (Category.comp_id c).symm.trans (IsCompositeCell.unique ⟨_, 𝟙 _, c, rfl, rfl, rfl⟩ hc)

omit hθ in
theorem braidingCell_app (X Y : A.carrier) :
    (Hom.multiIso (braidingCell A tensor)).hom.app ((pairFunctor A A).obj (X, Y)) = (β_ X Y).hom := by
  rw [braidingCell, Hom.multiIso_homOfMultiIso]
  rfl

/-- The crossing is `β_{X,Y}` on every pair of objects, not the inverse of `β_{Y,X}`. -/
theorem isBalancedBraidedImage_braid_components
    (c : tensorHom A tensor ⟶ Hom.swap A A ≫ tensorHom A tensor) :
    IsBalancedBraidedImage (𝟙 (PrOp.{w} k)) A θ (edge (unitHom A))
      ![triangle (tensorLeftHom A tensor) (tensorHom A tensor) (𝟙 _),
        triangle (tensorRightHom A tensor) (tensorHom A tensor) (𝟙 _),
        homotopy (associatorCell A tensor),
        triangle (unitLeftHom A) (tensorHom A tensor) (𝟙 _),
        homotopy (Groupoid.inv (leftUnitorCell A tensor)),
        triangle (unitRightHom A) (tensorHom A tensor) (𝟙 _),
        homotopy (Groupoid.inv (rightUnitorCell A tensor)),
        triangle (Hom.swap A A) (tensorHom A tensor) (𝟙 _),
        homotopy c,
        homotopy (twistCell A θ)] ↔
      ∀ X Y : A.carrier,
        (Hom.multiIso c).hom.app ((pairFunctor A A).obj (X, Y)) = (β_ X Y).hom := by
  rw [isBalancedBraidedImage_braid_iff A θ hθ tensor c]
  refine ⟨fun h X Y => h ▸ braidingCell_app A tensor X Y, fun h => ?_⟩
  refine Hom.multiIso_injective (Iso.ext (NatTrans.ext (funext fun x => ?_)))
  have hx : x = (pairFunctor A A).obj (x 0, x 1) := funext fun i => by fin_cases i <;> rfl
  rw [hx]
  exact (h _ _).trans (braidingCell_app A tensor _ _).symm

theorem isBalancedBraidedImage_twist_iff (c : 𝟙 (Fam.single A) ⟶ 𝟙 (Fam.single A)) :
    IsBalancedBraidedImage (𝟙 (PrOp.{w} k)) A θ (edge (unitHom A))
      ![triangle (tensorLeftHom A tensor) (tensorHom A tensor) (𝟙 _),
        triangle (tensorRightHom A tensor) (tensorHom A tensor) (𝟙 _),
        homotopy (associatorCell A tensor),
        triangle (unitLeftHom A) (tensorHom A tensor) (𝟙 _),
        homotopy (Groupoid.inv (leftUnitorCell A tensor)),
        triangle (unitRightHom A) (tensorHom A tensor) (𝟙 _),
        homotopy (Groupoid.inv (rightUnitorCell A tensor)),
        triangle (Hom.swap A A) (tensorHom A tensor) (𝟙 _),
        homotopy (braidingCell A tensor),
        homotopy c] ↔
      c = twistCell A θ := by
  refine ⟨fun h => homotopy_injective h.2.1, fun h => h ▸ ?_⟩
  exact isBalancedBraidedImage_id A θ hθ tensor

end Iff

theorem braidingCell_modules_tmul (k : Type w) [CommRing k] (X Y : (modules k).carrier) (x : X)
    (y : Y) :
    let f : (X ⊗ Y : (modules k).carrier) ⟶ Y ⊗ X :=
      (Hom.multiIso (braidingCell (modules k) (isCocontinuousMultilinear_tensor_modules k))).hom.app
        ((pairFunctor (modules k) (modules k)).obj (X, Y))
    f.hom (x ⊗ₜ[k] y) = y ⊗ₜ[k] x :=
  rfl

open CyclicRep in
theorem exists_isBalancedBraidedImage_cyclic :
    ∃ e c, IsBalancedBraidedImage (𝟙 (PrOp.{0} (ZMod 7))) CyclicRep.category CyclicRep.twist e c ∧
      CyclicRep.twist ≠ Iso.refl _ ∧ CyclicRep.twist ≠ CyclicRep.twist.symm :=
  ⟨_, _, isBalancedBraidedImage_id CyclicRep.category _
    isTwist_twist isCocontinuousMultilinear_tensor, twist_ne_refl, twist_ne_symm⟩

/-- The representations of the cyclic group with the braiding of a bicharacter, which is not
symmetric, and its twist are an example. -/
theorem exists_isBalancedBraidedImage_character :
    ∃ e c, @IsBalancedBraidedImage _ _ _ (𝟙 (PrOp.{0} (ZMod 7))) CyclicRep.category _
        CyclicRep.characterBraiding CyclicRep.characterTwist e c ∧
      CyclicRep.crossing CyclicRep.seven CyclicRep.seven (CyclicRep.crossing CyclicRep.seven
          CyclicRep.seven (CyclicRep.sevenOne ⊗ₜ[ZMod 7] CyclicRep.sevenOne)) =
        (4 : ZMod 7) • (CyclicRep.sevenOne ⊗ₜ[ZMod 7] CyclicRep.sevenOne) :=
  ⟨_, _,
    @isBalancedBraidedImage_id _ _ CyclicRep.category _ CyclicRep.characterBraiding _
      CyclicRep.isTwist_characterTwist CyclicRep.isCocontinuousMultilinear_tensor,
    CyclicRep.double_braiding_seven⟩

/-- For the braiding of the bicharacter the action of the generator, a monoidal automorphism of
the identity functor, is no twist, and no simplices are data for it. -/
theorem not_isBalancedBraidedImage_character_generator {X : SSet.{2}}
    (F : X ⟶ PrOp.{0} (ZMod 7)) (e : X _⦋1⦌) (c : Fin 10 → X _⦋2⦌) :
    ¬ @IsBalancedBraidedImage _ _ _ F CyclicRep.category _ CyclicRep.characterBraiding
      CyclicRep.twist e c :=
  fun h => CyclicRep.not_isTwist_twist_character h.1

theorem twistCell_injective (A : Pr.{w, w, w+1} k) [MonoidalCategory A.carrier]
    {θ θ' : 𝟭 A.carrier ≅ 𝟭 A.carrier} (h : twistCell A θ = twistCell A θ') : θ = θ' := by
  ext X
  exact congrArg (fun a => (Hom.multiIso a).hom.app (fun _ => X)) h

theorem not_isBalancedBraidedImage_cyclic_symm :
    let A := CyclicRep.category
    let θ := CyclicRep.twist
    let tensor := CyclicRep.isCocontinuousMultilinear_tensor
    ¬ IsBalancedBraidedImage (𝟙 (PrOp.{0} (ZMod 7))) A θ (edge (unitHom A))
      ![triangle (tensorLeftHom A tensor) (tensorHom A tensor) (𝟙 _),
        triangle (tensorRightHom A tensor) (tensorHom A tensor) (𝟙 _),
        homotopy (associatorCell A tensor),
        triangle (unitLeftHom A) (tensorHom A tensor) (𝟙 _),
        homotopy (Groupoid.inv (leftUnitorCell A tensor)),
        triangle (unitRightHom A) (tensorHom A tensor) (𝟙 _),
        homotopy (Groupoid.inv (rightUnitorCell A tensor)),
        triangle (Hom.swap A A) (tensorHom A tensor) (𝟙 _),
        homotopy (braidingCell A tensor),
        homotopy (twistCell A θ.symm)] := fun h =>
  CyclicRep.twist_ne_symm (twistCell_injective _ (homotopy_injective h.2.1)).symm

end PrTensor.PrOp

namespace FactorizationHomology.IsBalancedBraidedImage

universe w

open CategoryTheory MonoidalCategory Simplicial Opposite

open PrTensor PrTensor.PrOp PrTensor.PrOp.Fam

variable {k : Type w} [CommRing k] {A : CategoryTheory.Pr.{w, w, w+1} k}
  [MonoidalCategory A.carrier] [BraidedCategory A.carrier]
  {θ : 𝟭 A.carrier ≅ 𝟭 A.carrier} {X : SSet.{w + 2}} {F : X ⟶ PrTensor.PrOp.{w} k}
  {e : X _⦋1⦌} {c : Fin 10 → X _⦋2⦌}

theorem hom_unit (h : IsBalancedBraidedImage F A θ e c) :
    F.app _ e = edge (Hom.ofObj (𝟙_ A.carrier)) :=
  h.2.2.choose_spec.1

theorem faces_mul (h : IsBalancedBraidedImage F A θ e c) :
    ∃ tensor, (PrOp.{w} k).δ 2 (F.app _ (c 0)) = edge (tensorLeftHom A tensor) ∧
      (PrOp.{w} k).δ 0 (F.app _ (c 0)) = edge (tensorHom A tensor) ∧
      (PrOp.{w} k).δ 2 (F.app _ (c 1)) = edge (tensorRightHom A tensor) ∧
      (PrOp.{w} k).δ 0 (F.app _ (c 1)) = edge (tensorHom A tensor) ∧
      (PrOp.{w} k).δ 2 (F.app _ (c 7)) = edge (Hom.swap A A) ∧
      (PrOp.{w} k).δ 0 (F.app _ (c 7)) = edge (tensorHom A tensor) ∧
      (PrOp.{w} k).δ 1 (F.app _ (c 8)) = edge (tensorHom A tensor) := by
  obtain ⟨-, -, tensor, -, ⟨_, _, hL, _, _, _, hR, -, -⟩, -, -, ⟨_, _, _, hS, hB, -⟩⟩ := h
  exact ⟨tensor, (congrArg _ hL).trans (δ_two_triangle ..),
    (congrArg _ hL).trans (δ_zero_triangle ..), (congrArg _ hR).trans (δ_two_triangle ..),
    (congrArg _ hR).trans (δ_zero_triangle ..), (congrArg _ hS).trans (δ_two_triangle ..),
    (congrArg _ hS).trans (δ_zero_triangle ..), (congrArg _ hB).trans (δ_one_triangle ..)⟩

theorem faces_units (h : IsBalancedBraidedImage F A θ e c) :
    (PrOp.{w} k).δ 2 (F.app _ (c 3)) = edge (unitLeftHom A) ∧
      (PrOp.{w} k).δ 2 (F.app _ (c 5)) = edge (unitRightHom A) ∧
      (PrOp.{w} k).δ 1 (F.app _ (c 4)) = edge (𝟙 (Fam.single A)) ∧
      (PrOp.{w} k).δ 1 (F.app _ (c 6)) = edge (𝟙 (Fam.single A)) := by
  obtain ⟨-, -, tensor, -, -, ⟨_, _, _, hL, hl, -⟩, ⟨_, _, _, hR, hr, -⟩, -⟩ := h
  exact ⟨(congrArg _ hL).trans (δ_two_triangle ..), (congrArg _ hR).trans (δ_two_triangle ..),
    (congrArg _ hl).trans (δ_one_triangle ..), (congrArg _ hr).trans (δ_one_triangle ..)⟩

theorem faces_twist (h : IsBalancedBraidedImage F A θ e c) :
    (PrOp.{w} k).δ 1 (F.app _ (c 9)) = edge (𝟙 (Fam.single A)) ∧
      (PrOp.{w} k).δ 2 (F.app _ (c 9)) = edge (𝟙 (Fam.single A)) := by
  exact ⟨(congrArg _ h.2.1).trans (δ_one_triangle ..), (congrArg _ h.2.1).trans (δ_two_triangle ..)⟩

/-- Two automorphisms of the identity with the same images are equal. -/
theorem twist_unique {θ' : 𝟭 A.carrier ≅ 𝟭 A.carrier} (h : IsBalancedBraidedImage F A θ e c)
    (h' : IsBalancedBraidedImage F A θ' e c) : θ = θ' :=
  twistCell_injective A (homotopy_injective (h.2.1.symm.trans h'.2.1))

/-- Two braidings of a monoidal category with the same images are equal. -/
theorem braiding_unique {A : CategoryTheory.Pr.{w, w, w+1} k} [MonoidalCategory A.carrier]
    (b b' : BraidedCategory A.carrier) {θ θ' : 𝟭 A.carrier ≅ 𝟭 A.carrier}
    (h : @IsBalancedBraidedImage _ _ _ F A _ b θ e c)
    (h' : @IsBalancedBraidedImage _ _ _ F A _ b' θ' e c) : b = b' := by
  obtain ⟨-, -, tensor, -, -, -, -, hb⟩ := h
  obtain ⟨-, -, tensor', -, -, -, -, hb'⟩ := h'
  have h1 : @braidingCell _ _ A _ tensor b = @braidingCell _ _ A _ tensor b' := hb.unique hb'
  have h2 : b.braiding = b'.braiding := funext fun Y => funext fun Z => Iso.ext
    (congrArg (fun a => (Hom.multiIso a).hom.app ((pairFunctor A A).obj (Y, Z))) h1)
  cases b
  cases b'
  congr

/-- The images determine the unit object. -/
theorem unit_unique (h : IsBalancedBraidedImage F A θ e c) (d : A.carrier)
    (hd : F.app _ e = edge (Hom.ofObj d)) : d = 𝟙_ A.carrier := by
  have h1 := congrArg Hom.toObj (edge_injective (hd.symm.trans h.hom_unit))
  rwa [Hom.toObj_ofObj, Hom.toObj_ofObj] at h1

end FactorizationHomology.IsBalancedBraidedImage

namespace PrTensor.PrOp

open CategoryTheory MonoidalCategory Simplicial Opposite
open PrOp.Fam FactorizationHomology

/-! ### A non-example -/

/-- The automorphism `-1` of the identity functor of the modules over `ℤ`. -/
def negIso : 𝟭 (modules ℤ).carrier ≅ 𝟭 (modules ℤ).carrier :=
  NatIso.ofComponents (fun X => ⟨-𝟙 X, -𝟙 X, by simp, by simp⟩) fun f => by simp

theorem not_isBalancedBraidedImage_neg {X : SSet.{2}} (F : X ⟶ PrOp.{0} ℤ)
    (e : X _⦋1⦌) (c : Fin 10 → X _⦋2⦌) :
    ¬ IsBalancedBraidedImage F (modules ℤ) negIso e c := by
  intro h
  have h1 : -𝟙 (ModuleCat.of ℤ ℤ ⊗ ModuleCat.of ℤ ℤ) = _ := h.1 (ModuleCat.of ℤ ℤ) (ModuleCat.of ℤ ℤ)
  have h2 : -𝟙 (ModuleCat.of ℤ ℤ ⊗ ModuleCat.of ℤ ℤ) = 𝟙 _ := by
    refine h1.trans ?_
    simp [negIso, tensorHom_def]
    rw [show (-𝟙 (ModuleCat.of ℤ ℤ)) ▷ ModuleCat.of ℤ ℤ = -(𝟙 _ ▷ ModuleCat.of ℤ ℤ) from
        (tensorRight (ModuleCat.of ℤ ℤ)).map_neg,
      show ModuleCat.of ℤ ℤ ◁ (-𝟙 (ModuleCat.of ℤ ℤ)) = -(ModuleCat.of ℤ ℤ ◁ 𝟙 _) from
        (tensorLeft (ModuleCat.of ℤ ℤ)).map_neg]
    simp
  have h3 := congrArg (fun φ => (λ_ (ModuleCat.of ℤ ℤ)).inv ≫ φ ≫ (λ_ (ModuleCat.of ℤ ℤ)).hom) h2
  simp only [Preadditive.neg_comp, Preadditive.comp_neg] at h3
  exact absurd (congrArg (fun φ => φ.hom (1 : ℤ)) h3) (by decide)

end PrTensor.PrOp

namespace FactorizationHomology

universe w u

open CategoryTheory MonoidalCategory Simplicial Opposite
open InfinityCat InfinityCat.OperadicNerve PrTensor PrTensor.PrOp PrTensor.PrOp.Fam

section Consistent

variable {k : Type w} [CommRing k] (A : CategoryTheory.Pr.{w, w, w+1} k)
  [MonoidalCategory A.carrier] [BraidedCategory A.carrier] (θ : 𝟭 A.carrier ≅ 𝟭 A.carrier)
  (tensor : IsCocontinuousMultilinear k (uncurry₂ (curriedTensor A.carrier)))

/-- The faces of the cells of a balanced braided monoidal category follow the same table, the
nodes being read as morphisms of families of the category. -/
theorem standard_faces_eq_node (a : Fin 10) (i : Fin 3) :
    (PrOp.{w} k).δ i
      (![PrOp.triangle (Fam.tensorLeftHom A tensor) (Fam.tensorHom A tensor) (𝟙 _),
        PrOp.triangle (Fam.tensorRightHom A tensor) (Fam.tensorHom A tensor) (𝟙 _),
        PrOp.homotopy (Fam.associatorCell A tensor),
        PrOp.triangle (Fam.unitLeftHom A) (Fam.tensorHom A tensor) (𝟙 _),
        PrOp.homotopy (Groupoid.inv (Fam.leftUnitorCell A tensor)),
        PrOp.triangle (Fam.unitRightHom A) (Fam.tensorHom A tensor) (𝟙 _),
        PrOp.homotopy (Groupoid.inv (Fam.rightUnitorCell A tensor)),
        PrOp.triangle (Fam.Hom.swap A A) (Fam.tensorHom A tensor) (𝟙 _),
        PrOp.homotopy (Fam.braidingCell A tensor), PrOp.homotopy (Fam.twistCell A θ)]
        a) =
    ((![PrOp.edge (Fam.tensorLeftHom A tensor),
    PrOp.edge (Fam.tensorRightHom A tensor),
    PrOp.edge (Fam.tensorLeftHom A tensor ≫ Fam.tensorHom A tensor),
    PrOp.edge (Fam.tensorRightHom A tensor ≫ Fam.tensorHom A tensor),
    PrOp.edge (Fam.tensorHom A tensor),
    PrOp.edge (Fam.Hom.swap A A ≫ Fam.tensorHom A tensor),
    PrOp.edge (Fam.unitLeftHom A),
    PrOp.edge (Fam.unitRightHom A),
    PrOp.edge (Fam.Hom.swap A A),
    PrOp.edge (𝟙 (Fam.single A)),
    PrOp.edge (Fam.unitLeftHom A ≫ Fam.tensorHom A tensor),
    PrOp.edge (Fam.unitRightHom A ≫ Fam.tensorHom A tensor)] :
        Fin 12 → (PrOp.{w} k) _⦋1⦌) (Disk2Op.faceNode a i)) := by
  fin_cases a <;> fin_cases i
  · exact PrOp.δ_zero_triangle ..
  · exact PrOp.δ_one_triangle ..
  · exact PrOp.δ_two_triangle ..
  · exact PrOp.δ_zero_triangle ..
  · exact PrOp.δ_one_triangle ..
  · exact PrOp.δ_two_triangle ..
  · exact PrOp.δ_zero_triangle ..
  · exact PrOp.δ_one_triangle ..
  · exact PrOp.δ_two_triangle ..
  · exact PrOp.δ_zero_triangle ..
  · exact PrOp.δ_one_triangle ..
  · exact PrOp.δ_two_triangle ..
  · exact PrOp.δ_zero_triangle ..
  · exact PrOp.δ_one_triangle ..
  · exact PrOp.δ_two_triangle ..
  · exact PrOp.δ_zero_triangle ..
  · exact PrOp.δ_one_triangle ..
  · exact PrOp.δ_two_triangle ..
  · exact PrOp.δ_zero_triangle ..
  · exact PrOp.δ_one_triangle ..
  · exact PrOp.δ_two_triangle ..
  · exact PrOp.δ_zero_triangle ..
  · exact PrOp.δ_one_triangle ..
  · exact PrOp.δ_two_triangle ..
  · exact PrOp.δ_zero_triangle ..
  · exact PrOp.δ_one_triangle ..
  · exact PrOp.δ_two_triangle ..
  · exact PrOp.δ_zero_triangle ..
  · exact PrOp.δ_one_triangle ..
  · exact PrOp.δ_two_triangle ..

/-- An equality between faces of the ten cells of the disks holds between the same faces of
the cells of every balanced braided monoidal category. -/
theorem faces_consistent (a b : Fin 10) (i j : Fin 3)
    (h : (Disk2Op.{w + 1} false false : SSet.{w + 2}).δ i (Disk2Op.relationCells a) =
      (Disk2Op.{w + 1} false false : SSet.{w + 2}).δ j (Disk2Op.relationCells b)) :
    let c : Fin 10 → (PrOp.{w} k) _⦋2⦌ := ![PrOp.triangle (Fam.tensorLeftHom A tensor) (Fam.tensorHom A tensor) (𝟙 _),
        PrOp.triangle (Fam.tensorRightHom A tensor) (Fam.tensorHom A tensor) (𝟙 _),
        PrOp.homotopy (Fam.associatorCell A tensor),
        PrOp.triangle (Fam.unitLeftHom A) (Fam.tensorHom A tensor) (𝟙 _),
        PrOp.homotopy (Groupoid.inv (Fam.leftUnitorCell A tensor)),
        PrOp.triangle (Fam.unitRightHom A) (Fam.tensorHom A tensor) (𝟙 _),
        PrOp.homotopy (Groupoid.inv (Fam.rightUnitorCell A tensor)),
        PrOp.triangle (Fam.Hom.swap A A) (Fam.tensorHom A tensor) (𝟙 _),
        PrOp.homotopy (Fam.braidingCell A tensor), PrOp.homotopy (Fam.twistCell A θ)]
    (PrOp.{w} k).δ i (c a) = (PrOp.{w} k).δ j (c b) := by
  intro c
  rw [Disk2Op.faces_eq_node, Disk2Op.faces_eq_node] at h
  exact (standard_faces_eq_node A θ tensor a i).trans
    ((congrArg _ (Disk2Op.node_injective h)).trans (standard_faces_eq_node A θ tensor b j).symm)

/-- The cells of a balanced braided monoidal category can be the values of a disk algebra: they
satisfy every equality of faces that holds among the cells of the disks, and a disk algebra
with these values is the disk algebra of the category. -/
theorem IsDiskAlgebraOf.values_consistent (hθ : TensorCat.IsTwist θ) :
    (∀ (a b : Fin 10) (i j : Fin 3),
      (Disk2Op.{w + 1} false false : SSet.{w + 2}).δ i (Disk2Op.relationCells a) =
          (Disk2Op.{w + 1} false false : SSet.{w + 2}).δ j (Disk2Op.relationCells b) →
        (PrOp.{w} k).δ i ((![PrOp.triangle (Fam.tensorLeftHom A tensor) (Fam.tensorHom A tensor) (𝟙 _),
        PrOp.triangle (Fam.tensorRightHom A tensor) (Fam.tensorHom A tensor) (𝟙 _),
        PrOp.homotopy (Fam.associatorCell A tensor),
        PrOp.triangle (Fam.unitLeftHom A) (Fam.tensorHom A tensor) (𝟙 _),
        PrOp.homotopy (Groupoid.inv (Fam.leftUnitorCell A tensor)),
        PrOp.triangle (Fam.unitRightHom A) (Fam.tensorHom A tensor) (𝟙 _),
        PrOp.homotopy (Groupoid.inv (Fam.rightUnitorCell A tensor)),
        PrOp.triangle (Fam.Hom.swap A A) (Fam.tensorHom A tensor) (𝟙 _),
        PrOp.homotopy (Fam.braidingCell A tensor), PrOp.homotopy (Fam.twistCell A θ)] : Fin 10 → (PrOp.{w} k) _⦋2⦌) a) =
          (PrOp.{w} k).δ j ((![PrOp.triangle (Fam.tensorLeftHom A tensor) (Fam.tensorHom A tensor) (𝟙 _),
        PrOp.triangle (Fam.tensorRightHom A tensor) (Fam.tensorHom A tensor) (𝟙 _),
        PrOp.homotopy (Fam.associatorCell A tensor),
        PrOp.triangle (Fam.unitLeftHom A) (Fam.tensorHom A tensor) (𝟙 _),
        PrOp.homotopy (Groupoid.inv (Fam.leftUnitorCell A tensor)),
        PrOp.triangle (Fam.unitRightHom A) (Fam.tensorHom A tensor) (𝟙 _),
        PrOp.homotopy (Groupoid.inv (Fam.rightUnitorCell A tensor)),
        PrOp.triangle (Fam.Hom.swap A A) (Fam.tensorHom A tensor) (𝟙 _),
        PrOp.homotopy (Fam.braidingCell A tensor), PrOp.homotopy (Fam.twistCell A θ)] : Fin 10 → (PrOp.{w} k) _⦋2⦌) b)) ∧
      ∀ 𝔸 : (Disk2Op.{w + 1} false false : SSet.{w + 2}) ⟶ PrTensor.PrOp.{w} k,
        IsDiskAlgebra false false (PrTensor.PrOp.proj k) 𝔸 →
        𝔸.app _ (Disk2Op.embeddingEdge Disk2Op.unitMap) = PrOp.edge (Fam.unitHom A) →
        (∀ a, 𝔸.app _ (Disk2Op.relationCells a) =
          (![PrOp.triangle (Fam.tensorLeftHom A tensor) (Fam.tensorHom A tensor) (𝟙 _),
        PrOp.triangle (Fam.tensorRightHom A tensor) (Fam.tensorHom A tensor) (𝟙 _),
        PrOp.homotopy (Fam.associatorCell A tensor),
        PrOp.triangle (Fam.unitLeftHom A) (Fam.tensorHom A tensor) (𝟙 _),
        PrOp.homotopy (Groupoid.inv (Fam.leftUnitorCell A tensor)),
        PrOp.triangle (Fam.unitRightHom A) (Fam.tensorHom A tensor) (𝟙 _),
        PrOp.homotopy (Groupoid.inv (Fam.rightUnitorCell A tensor)),
        PrOp.triangle (Fam.Hom.swap A A) (Fam.tensorHom A tensor) (𝟙 _),
        PrOp.homotopy (Fam.braidingCell A tensor), PrOp.homotopy (Fam.twistCell A θ)] : Fin 10 → (PrOp.{w} k) _⦋2⦌) a) →
        IsDiskAlgebraOf 𝔸 A θ := by
  refine ⟨faces_consistent A θ tensor, fun 𝔸 h hu hc => ⟨h, ?_⟩⟩
  refine ⟨hθ, hc 9, tensor, hu, ⟨_, 𝟙 _, hc 0, _, 𝟙 _, Fam.associatorCell A tensor, hc 1, hc 2,
      (Category.comp_id _).trans (Category.id_comp _).symm⟩,
    ⟨_, 𝟙 _, _, hc 3, hc 4, Category.comp_id _⟩, ⟨_, 𝟙 _, _, hc 5, hc 6, Category.comp_id _⟩,
    ⟨_, 𝟙 _, _, hc 7, hc 8, Category.comp_id _⟩⟩

open PrTensor PrTensor.PrOp PrTensor.PrOp.Fam

/-- The simplices of the tensor product and of the unitors of `A`, with given simplices of
associativity, of the exchange and of the loop. -/
def cellValues (a : tensorLeftHom A tensor ≫ tensorHom A tensor ⟶
      tensorRightHom A tensor ≫ tensorHom A tensor)
    (b : tensorHom A tensor ⟶ Hom.swap A A ≫ tensorHom A tensor)
    (t : 𝟙 (Fam.single A) ⟶ 𝟙 (Fam.single A)) : Fin 10 → (PrOp.{w} k) _⦋2⦌ :=
  ![triangle (tensorLeftHom A tensor) (tensorHom A tensor) (𝟙 _),
    triangle (tensorRightHom A tensor) (tensorHom A tensor) (𝟙 _), homotopy a,
    triangle (unitLeftHom A) (tensorHom A tensor) (𝟙 _),
    homotopy (Groupoid.inv (leftUnitorCell A tensor)),
    triangle (unitRightHom A) (tensorHom A tensor) (𝟙 _),
    homotopy (Groupoid.inv (rightUnitorCell A tensor)),
    triangle (Hom.swap A A) (tensorHom A tensor) (𝟙 _), homotopy b, homotopy t]

/-- A disk algebra that sends the standard operations to the tensor product, the unit and the
unitors is the algebra of `(A, θ)` exactly when it sends the three isotopies to the associator,
to the braiding and to the twist; already the simplices themselves are data only then. -/
theorem IsDiskAlgebraOf.values_iff (hθ : TensorCat.IsTwist θ)
    (a : tensorLeftHom A tensor ≫ tensorHom A tensor ⟶
      tensorRightHom A tensor ≫ tensorHom A tensor)
    (b : tensorHom A tensor ⟶ Hom.swap A A ≫ tensorHom A tensor)
    (t : 𝟙 (Fam.single A) ⟶ 𝟙 (Fam.single A)) :
    (IsBalancedBraidedImage (𝟙 (PrOp.{w} k)) A θ (edge (unitHom A)) (cellValues A tensor a b t) ↔
        a = associatorCell A tensor ∧ b = braidingCell A tensor ∧ t = twistCell A θ) ∧
      ∀ 𝔸 : (Disk2Op.{w + 1} false false : SSet.{w + 2}) ⟶ PrTensor.PrOp.{w} k,
        IsDiskAlgebra false false (PrTensor.PrOp.proj k) 𝔸 →
        𝔸.app _ (Disk2Op.embeddingEdge Disk2Op.unitMap) = edge (unitHom A) →
        (∀ i, 𝔸.app _ (Disk2Op.relationCells i) = cellValues A tensor a b t i) →
        (IsDiskAlgebraOf 𝔸 A θ ↔
          a = associatorCell A tensor ∧ b = braidingCell A tensor ∧ t = twistCell A θ) := by
  have key : IsBalancedBraidedImage (𝟙 (PrOp.{w} k)) A θ (edge (unitHom A))
        (cellValues A tensor a b t) ↔
      a = associatorCell A tensor ∧ b = braidingCell A tensor ∧ t = twistCell A θ := by
    constructor
    · rintro ⟨-, h9, _, -, ⟨h, x, hL, hR⟩, -, -, hb⟩
      obtain rfl : tensorLeftHom A tensor ≫ tensorHom A tensor = h := PrOp.edge_injective
        ((PrOp.δ_one_triangle ..).symm.trans ((congrArg _ hL).trans (PrOp.δ_one_triangle ..)))
      obtain rfl : 𝟙 _ = x := PrOp.triangle_injective _ _ hL
      exact ⟨(Category.comp_id a).symm.trans
          ((IsCompositeCell.unique ⟨_, 𝟙 _, a, rfl, rfl, rfl⟩ hR).trans (Category.id_comp _)),
        (Category.comp_id b).symm.trans
          (IsCompositeCell.unique ⟨_, 𝟙 _, b, rfl, rfl, rfl⟩ hb), homotopy_injective h9⟩
    · rintro ⟨rfl, rfl, rfl⟩
      exact isBalancedBraidedImage_id A θ hθ tensor
  refine ⟨key, fun 𝔸 hA hu hc => ?_⟩
  rw [← key, ← hu, ← (funext hc : (fun i => 𝔸.app _ (Disk2Op.relationCells i)) = _)]
  exact ⟨fun h => h.2, fun h => ⟨hA, h⟩⟩

end Consistent

namespace IsDiskAlgebraOf

variable {k : Type w} [CommRing k]
  {𝔸 : (Disk2Op.{w + 1} false false : SSet.{w + 2}) ⟶ PrTensor.PrOp.{w} k}
  {A : CategoryTheory.Pr.{w, w, w+1} k} [MonoidalCategory A.carrier] [BraidedCategory A.carrier]
  {θ : 𝟭 A.carrier ≅ 𝟭 A.carrier}

theorem isSymMonFunctor (h : IsDiskAlgebraOf 𝔸 A θ) :
    InfinityCat.IsSymMonFunctor ((Disk2Op.{w + 1} false false).ι ≫ (Mfld2Op.{w + 1} false).2)
      (PrOp.proj k) 𝔸 :=
  h.1.2

theorem isTwist (h : IsDiskAlgebraOf 𝔸 A θ) : TensorCat.IsTwist θ :=
  h.2.1

theorem app_unitMap (h : IsDiskAlgebraOf 𝔸 A θ) :
    𝔸.app _ (Disk2Op.embeddingEdge Disk2Op.unitMap) = PrOp.edge (Fam.unitHom A) :=
  h.2.hom_unit

theorem app_mulMap (h : IsDiskAlgebraOf 𝔸 A θ) :
    ∃ tensor, 𝔸.app _ (Disk2Op.embeddingEdge Disk2Op.mulMap) =
      PrOp.edge (Fam.tensorHom A tensor) := by
  obtain ⟨tensor, -, h0, -, -, -, -, -⟩ := h.2.faces_mul
  refine ⟨tensor, ?_⟩
  rwa [← SSet.δ_naturality_apply, Disk2Op.faces_relationCells.2.2.2.2.2.1] at h0

theorem app_swapMap (h : IsDiskAlgebraOf 𝔸 A θ) :
    𝔸.app _ (Disk2Op.embeddingEdge Disk2Op.swapMap) = PrOp.edge (Fam.Hom.swap A A) := by
  obtain ⟨tensor, -, -, -, -, h2, -, -⟩ := h.2.faces_mul
  rwa [← SSet.δ_naturality_apply, Disk2Op.faces_relationCells.2.2.2.2.1] at h2

theorem app_unitLeftMap (h : IsDiskAlgebraOf 𝔸 A θ) :
    𝔸.app _ (Disk2Op.embeddingEdge Disk2Op.unitLeftMap) = PrOp.edge (Fam.unitLeftHom A) := by
  have h2 := h.2.faces_units.1
  rwa [← SSet.δ_naturality_apply, Disk2Op.faces_relationCells.2.2.1] at h2

theorem app_pt_plane (h : IsDiskAlgebraOf 𝔸 A θ)
    (hM : Mfld2Op.pt (Surface.plane.{w + 1} false) ∈ (Disk2Op false false).obj (op ⦋0⦌)) :
    𝔸.app _ ⟨Mfld2Op.pt (Surface.plane.{w + 1} false), hM⟩ = PrOp.pt A := by
  have h1 : (Disk2Op.{w + 1} false false : SSet.{w + 2}).δ 0
      (Disk2Op.embeddingEdge Disk2Op.unitMap) = ⟨Mfld2Op.pt (Surface.plane.{w + 1} false), hM⟩ :=
    Subtype.ext ((Disk2Op.δ_zero_embeddingEdge _).trans rfl)
  rw [← h1, SSet.δ_naturality_apply, h.app_unitMap]
  exact (PrOp.δ_zero_edge _).trans (PrOp.pt_eq_vertex _).symm

theorem twist_unique {θ' : 𝟭 A.carrier ≅ 𝟭 A.carrier} (h : IsDiskAlgebraOf 𝔸 A θ)
    (h' : IsDiskAlgebraOf 𝔸 A θ') : θ = θ' :=
  h.2.twist_unique h'.2

theorem braiding_unique {A : CategoryTheory.Pr.{w, w, w+1} k} [MonoidalCategory A.carrier]
    (b b' : BraidedCategory A.carrier) {θ θ' : 𝟭 A.carrier ≅ 𝟭 A.carrier}
    (h : @IsDiskAlgebraOf _ _ 𝔸 A _ b θ) (h' : @IsDiskAlgebraOf _ _ 𝔸 A _ b' θ') : b = b' :=
  IsBalancedBraidedImage.braiding_unique b b' h.2 h'.2

/-- On the standard cells, the isotopy of associativity goes to the associator and not to
another isomorphism of the two iterated tensor products. -/
theorem eq_associatorCell (h : IsDiskAlgebraOf 𝔸 A θ)
    (tensor : IsCocontinuousMultilinear k (uncurry₂ (curriedTensor A.carrier)))
    (c : Fam.tensorLeftHom A tensor ≫ Fam.tensorHom A tensor ⟶
      Fam.tensorRightHom A tensor ≫ Fam.tensorHom A tensor)
    (h0 : 𝔸.app _ (Disk2Op.relationCells 0) =
      PrOp.triangle (Fam.tensorLeftHom A tensor) (Fam.tensorHom A tensor) (𝟙 _))
    (h1 : 𝔸.app _ (Disk2Op.relationCells 1) =
      PrOp.triangle (Fam.tensorRightHom A tensor) (Fam.tensorHom A tensor) (𝟙 _))
    (h2 : 𝔸.app _ (Disk2Op.relationCells 2) = PrOp.homotopy c) :
    c = Fam.associatorCell A tensor := by
  obtain ⟨-, -, _, -, ⟨g, a, hL, hR⟩, -⟩ := h.2
  have hL' := h0.symm.trans hL
  obtain rfl : Fam.tensorLeftHom A tensor ≫ Fam.tensorHom A tensor = g := PrOp.edge_injective
    ((PrOp.δ_one_triangle ..).symm.trans ((congrArg _ hL').trans (PrOp.δ_one_triangle ..)))
  obtain rfl : 𝟙 _ = a := PrOp.triangle_injective _ _ hL'
  exact (Category.comp_id c).symm.trans
    ((IsCompositeCell.unique ⟨_, 𝟙 _, c, h1, h2, rfl⟩ hR).trans (Category.id_comp _))

/-- The half-turn goes to the braiding itself. -/
theorem eq_braidingCell (h : IsDiskAlgebraOf 𝔸 A θ)
    (tensor : IsCocontinuousMultilinear k (uncurry₂ (curriedTensor A.carrier)))
    (c : Fam.tensorHom A tensor ⟶ Fam.Hom.swap A A ≫ Fam.tensorHom A tensor)
    (h7 : 𝔸.app _ (Disk2Op.relationCells 7) =
      PrOp.triangle (Fam.Hom.swap A A) (Fam.tensorHom A tensor) (𝟙 _))
    (h8 : 𝔸.app _ (Disk2Op.relationCells 8) = PrOp.homotopy c) :
    c = Fam.braidingCell A tensor := by
  obtain ⟨-, -, _, -, -, -, -, hc⟩ := h.2
  exact (Category.comp_id c).symm.trans
    (IsCompositeCell.unique ⟨_, 𝟙 _, c, h7, h8, rfl⟩ hc)

end IsDiskAlgebraOf

variable (k : Type w) [CommRing k]

/-- The zero algebra is the disk algebra of no category: it does not send the empty surface to
the unit. -/
theorem not_isDiskAlgebraOf_zero [Nontrivial k] (A : CategoryTheory.Pr.{w, w, w+1} k)
    [MonoidalCategory A.carrier] [BraidedCategory A.carrier] (θ : 𝟭 A.carrier ≅ 𝟭 A.carrier) :
    ¬ IsDiskAlgebraOf ((Disk2Op.{w + 1} false false).ι ≫ zeroAlgebra k false) A θ := by
  intro h
  let S₀ : Surface.{w + 1} false := (Surface.plane.{w + 1} false).restrict ⊥
  have : IsEmpty S₀ := inferInstanceAs (IsEmpty ((Surface.plane.{w + 1} false).restrict ⊥))
  have h' := h.1.2.2 _ (isCoCartesianEdge_disk2Op_edge_ofEmpty false S₀)
  rw [show ((Disk2Op.{w + 1} false false).ι ≫ zeroAlgebra k false).app _
      ⟨_, edge_ofEmpty_mem_disk2Op false S₀⟩ = _ from zeroAlgebra_app_ofEmpty k false S₀] at h'
  exact PrOp.not_isCoCartesianEdge_edge_ofObj_zero _ h'

theorem not_isDiskAlgebraOf_neg :
    (∀ 𝔸 : (Disk2Op.{1} false false : SSet.{2}) ⟶ PrTensor.PrOp.{0} ℤ,
      ¬ IsDiskAlgebraOf 𝔸 (PrOp.modules ℤ) PrOp.negIso) ∧
    ∀ {X : SSet.{2}} (F : X ⟶ PrTensor.PrOp.{0} ℤ) (e : X _⦋1⦌) (c : Fin 10 → X _⦋2⦌),
      ¬ IsBalancedBraidedImage F (PrOp.modules ℤ) PrOp.negIso e c :=
  ⟨fun _ h => PrOp.not_isBalancedBraidedImage_neg _ _ _ h.2,
    fun F e c => PrOp.not_isBalancedBraidedImage_neg F e c⟩


/-- A map of the disks with the prescribed values exists: over the zero ring the zero algebra is
the disk algebra of the zero category, whose only automorphism is the twist. -/
theorem exists_isDiskAlgebraOf_zeroRing [Subsingleton k] :
    ∃ 𝔸 : (Disk2Op.{w + 1} false false : SSet.{w + 2}) ⟶ PrTensor.PrOp.{w} k,
      IsDiskAlgebraOf 𝔸 (PrCat.zero.{w} k) (Iso.refl _) :=
  ⟨_, isDiskAlgebraOf_zeroAlgebra k⟩

/-- The modules over a commutative ring with the trivial twist are an example: their cells have
every face that the cells of the disks require, and a disk algebra with these values is their
disk algebra. -/
theorem exists_isDiskAlgebraOf_values_modules :
    ∃ e c, IsBalancedBraidedImage (𝟙 (PrOp.{w} k)) (PrOp.modules k) (Iso.refl _) e c ∧
      (∀ (a b : Fin 10) (i j : Fin 3),
        (Disk2Op.{w + 1} false false : SSet.{w + 2}).δ i (Disk2Op.relationCells a) =
            (Disk2Op.{w + 1} false false : SSet.{w + 2}).δ j (Disk2Op.relationCells b) →
          (PrOp.{w} k).δ i (c a) = (PrOp.{w} k).δ j (c b)) ∧
      ∀ 𝔸 : (Disk2Op.{w + 1} false false : SSet.{w + 2}) ⟶ PrTensor.PrOp.{w} k,
        IsDiskAlgebra false false (PrTensor.PrOp.proj k) 𝔸 →
        𝔸.app _ (Disk2Op.embeddingEdge Disk2Op.unitMap) = e →
        (∀ a, 𝔸.app _ (Disk2Op.relationCells a) = c a) →
        IsDiskAlgebraOf 𝔸 (PrOp.modules k) (Iso.refl _) :=
  have hθ : TensorCat.IsTwist (Iso.refl (𝟭 (PrOp.modules k).carrier)) := fun X Y => by simp
  have tensor := PrOp.isCocontinuousMultilinear_tensor_modules k
  ⟨_, _, isBalancedBraidedImage_id _ _ hθ tensor,
    (IsDiskAlgebraOf.values_consistent _ _ tensor hθ).1,
    (IsDiskAlgebraOf.values_consistent _ _ tensor hθ).2⟩

/-- The representations of a cyclic group with the braiding of a bicharacter, which is no
symmetry, and its twist are an example in the same sense; with the action of the generator in
place of the twist, no map is their algebra and no simplices are data. -/
theorem exists_isDiskAlgebraOf_values_character :
    (∃ e c, @IsBalancedBraidedImage _ _ _ (𝟙 (PrOp.{0} (ZMod 7))) CyclicRep.category _
        CyclicRep.characterBraiding CyclicRep.characterTwist e c ∧
      ∀ 𝔸 : (Disk2Op.{1} false false : SSet.{2}) ⟶ PrTensor.PrOp.{0} (ZMod 7),
        IsDiskAlgebra false false (PrTensor.PrOp.proj (ZMod 7)) 𝔸 →
        𝔸.app _ (Disk2Op.embeddingEdge Disk2Op.unitMap) = e →
        (∀ a, 𝔸.app _ (Disk2Op.relationCells a) = c a) →
        @IsDiskAlgebraOf _ _ 𝔸 CyclicRep.category _ CyclicRep.characterBraiding
          CyclicRep.characterTwist) ∧
      (∀ 𝔸 : (Disk2Op.{1} false false : SSet.{2}) ⟶ PrTensor.PrOp.{0} (ZMod 7),
        ¬ @IsDiskAlgebraOf _ _ 𝔸 CyclicRep.category _ CyclicRep.characterBraiding
          CyclicRep.twist) ∧
      ∀ {X : SSet.{2}} (F : X ⟶ PrTensor.PrOp.{0} (ZMod 7)) (e : X _⦋1⦌) (c : Fin 10 → X _⦋2⦌),
        ¬ @IsBalancedBraidedImage _ _ _ F CyclicRep.category _ CyclicRep.characterBraiding
          CyclicRep.twist e c :=
  ⟨⟨_, _, @isBalancedBraidedImage_id _ _ CyclicRep.category _ CyclicRep.characterBraiding _
      CyclicRep.isTwist_characterTwist CyclicRep.isCocontinuousMultilinear_tensor,
    (@IsDiskAlgebraOf.values_consistent _ _ CyclicRep.category _ CyclicRep.characterBraiding _
      CyclicRep.isCocontinuousMultilinear_tensor CyclicRep.isTwist_characterTwist).2⟩,
    fun _ h => PrOp.not_isBalancedBraidedImage_character_generator _ _ _ h.2,
    fun F e c => PrOp.not_isBalancedBraidedImage_character_generator F e c⟩

end FactorizationHomology

end
