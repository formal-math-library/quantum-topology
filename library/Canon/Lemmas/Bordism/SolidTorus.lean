/-
The solid torus with boundary the torus, and its product with the circle.
-/
import Canon.Bordism.TwoBordism
import Canon.Bordism.TwoDim
import Canon.Lemmas.Bordism.ClosedBordism
import Canon.Lemmas.Bordism.ProdCollar
import Canon.Lemmas.Bordism.TwoDim
import Canon.Lemmas.Manifold.Orientation.TorusOverHalfSpace
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Homotopy.Contractible

/-!
# The solid torus and the 3-torus with their bounding manifolds

The solid torus `S¹ × D²` is a compact oriented 3-manifold whose boundary is the torus, and the
product `S¹ × (S¹ × D²)` is a compact oriented 4-manifold whose boundary is the 3-torus
`S¹ × T²`.  Both are connected with connected boundary.

## Main definitions

* `BordismB.SolidTorus.Core`: the circle, charted over the half-line.
* `BordismB.SolidTorus.collar`: the collar `[0, ∞) × T² → S¹ × D²` of the boundary of the solid
  torus.
* `BordismB.SolidTorus.solidTorus`: the solid torus, as a bordism with corners from the empty
  surface to the torus.
* `BordismB.SolidTorus.ThreeTorus`, `BordismB.SolidTorus.CircleSolidTorus`,
  `BordismB.SolidTorus.circleCollar`: the 3-torus `S¹ × T²`, the 4-manifold `S¹ × (S¹ × D²)`
  and the collar of its boundary, the 3-torus.

## Main results

* `BordismB.SolidTorus.exists_homotopy_boundary`: the 4-manifold `S¹ × (S¹ × D²)` can be
  deformed into its boundary.
-/

open scoped Manifold ContDiff
open Set Function Module

noncomputable section

namespace BordismB

namespace SolidTorus

open ClosedOrientedManifold (empty)

/-- The circle, charted over the half-line: a closed 1-manifold. -/
abbrev Core : Type := Manifold.OverHalfSpace 1 Circle

/-- The counterclockwise orientation of the circle charted over the half-line. -/
def coreOrientation : Manifold.Orientation (𝓡∂ 1) Core :=
  Manifold.OverHalfSpace.orientation 1 Surface.circleOrientation

/-- The identification of the torus, charted over the half-plane, with the product of the circle
charted over the half-line and the circle: the point with coordinates `(a, b)` goes to
`(b, a)`. -/
def torusDiffeomorph :
    Manifold.TorusOverHalfSpace ≃ₘ^∞⟮𝓡∂ 2, (𝓡∂ 1).prod (𝓡 1)⟯ Core × circle.carrier :=
  (Manifold.EuclideanProdOverHalfSpace.diffeomorph Manifold.torusCoord
    Manifold.torusCoord_inr_zero (Circle × Core) ∞).symm.trans
    (Diffeomorph.prodComm (𝓡 1) (𝓡∂ 1) Circle Core ∞)

/-- The identification of the torus with the product of two circles, second coordinate first,
reverses orientation. -/
theorem reverses_torusDiffeomorph :
    Manifold.TorusOverHalfSpace.orientation.Reverses
      (coreOrientation.prod circle.orientation) torusDiffeomorph := by
  have h1 : (Surface.circleOrientation.prod coreOrientation).Preserves
      Manifold.TorusOverHalfSpace.orientation
      (Manifold.EuclideanProdOverHalfSpace.diffeomorph Manifold.torusCoord
        Manifold.torusCoord_inr_zero (Circle × Core) ∞) :=
    Manifold.ModelChange.preserves_equiv _ _ _
  have h2 : (Surface.circleOrientation.prod coreOrientation).Preserves
      (-(coreOrientation.prod Surface.circleOrientation))
      (Diffeomorph.prodComm (𝓡 1) (𝓡∂ 1) Circle Core ∞) :=
    Manifold.Orientation.reverses_prod_swap_of_odd _ _ (by
      rw [finrank_euclideanSpace_fin]
      exact odd_one)
  exact h1.diffeomorph_symm.diffeomorph_trans h2

/-- The collar of the boundary of the solid torus `S¹ × D²`: the point at height `t` over the
point of the torus with coordinates `(a, b)` is the point `b` of the circle and the point at
height `t` over `a` in the collar of the disc. -/
def collar (p : EuclideanHalfSpace 1 × Manifold.TorusOverHalfSpace) : Core × disc.carrier :=
  prodCollar Core disc.outCollar (p.1, torusDiffeomorph p.2)

/-- The collar of the solid torus is the collar of the product, after the identification of the
torus with the product of two circles. -/
theorem collar_eq_comp :
    collar = prodCollar Core disc.outCollar ∘
      (Manifold.prodCongrDiffeomorph (Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞)
        torusDiffeomorph) :=
  rfl

/-- The collar of the solid torus is a local diffeomorphism. -/
theorem isLocalDiffeomorph_collar :
    IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ∞ collar := by
  rw [collar_eq_comp]
  exact (Diffeomorph.isLocalDiffeomorph_comp_diffeomorph_iff _).2
    (isLocalDiffeomorph_prodCollar disc.isLocalDiffeomorph_outCollar)

/-- The collar of the solid torus is injective. -/
theorem injective_collar : Injective collar :=
  (injective_prodCollar disc.injective_outCollar).comp
    (Manifold.prodCongrDiffeomorph (Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞)
        torusDiffeomorph).injective

/-- The collar of the solid torus reverses the product orientation of `[0, ∞) × T²`, for the
product orientation of `S¹ × D²`. -/
theorem reverses_collar :
    (BordismB.halfLine.prod Manifold.TorusOverHalfSpace.orientation).Reverses
      (coreOrientation.prod disc.orientation) collar := by
  have hodd : Odd (finrank ℝ (EuclideanSpace ℝ (Fin 1))) := by
    rw [finrank_euclideanSpace_fin]
    exact odd_one
  have h1 : (BordismB.halfLine.prod Manifold.TorusOverHalfSpace.orientation).Preserves
      (-(BordismB.halfLine.prod (coreOrientation.prod circle.orientation)))
      (Manifold.prodCongrDiffeomorph (Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞)
        torusDiffeomorph) := by
    rw [← Manifold.Orientation.prod_neg]
    exact Manifold.Orientation.Preserves.prodMap
      (Manifold.Orientation.preserves_diffeomorph_refl _) reverses_torusDiffeomorph
      ((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).mdifferentiable (by simp))
      (torusDiffeomorph.mdifferentiable (by simp))
  have h2 : (-(BordismB.halfLine.prod (coreOrientation.prod circle.orientation))).Preserves
      (-(coreOrientation.prod disc.orientation)) (prodCollar Core disc.outCollar) :=
    Manifold.Orientation.preserves_neg_neg_iff.2
      (preserves_prodCollar_of_odd coreOrientation circle.orientation disc.orientation
        disc.isLocalDiffeomorph_outCollar disc.reverses_outCollar hodd)
  intro x
  rw [collar_eq_comp]
  exact Manifold.Orientation.PreservesAt.comp (h2 _) (h1 x)
    ((isLocalDiffeomorph_prodCollar disc.isLocalDiffeomorph_outCollar).contMDiff.mdifferentiable
      (by simp) _)
    ((Manifold.prodCongrDiffeomorph (Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞)
      torusDiffeomorph).mdifferentiable (by simp) _)

/-- The boundary of the solid torus consists of the points of the collar at half-line
coordinate `0`. -/
theorem boundary_eq :
    ((𝓡∂ 1).prod (𝓡∂ (1 + 1))).boundary (Core × disc.carrier) =
      collar '' {p | p.1.1 0 = 0} := by
  rw [ModelWithCorners.boundary_of_boundaryless_left, disc.boundary_eq]
  have h0 : disc.inCollar '' {p | p.1.1 0 = 0} = ∅ :=
    image_eq_empty.2 (eq_empty_of_forall_notMem fun p => isEmptyElim p.2)
  rw [h0, empty_union]
  change (univ : Set Core) ×ˢ (disc.outCollar '' {p | p.1.1 0 = 0}) = _
  rw [← image_prodCollar]
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨(p.1, torusDiffeomorph.symm p.2), hp, by
      change prodCollar Core disc.outCollar (p.1, torusDiffeomorph (torusDiffeomorph.symm p.2)) = _
      rw [torusDiffeomorph.apply_symm_apply]⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨(p.1, torusDiffeomorph p.2), hp, rfl⟩

/-- The torus, a closed oriented surface, as a bordism from the empty 1-manifold to itself. -/
abbrev torus : BordismB (empty 1) (empty 1) :=
  BordismB.ofClosed Manifold.TorusOverHalfSpace Manifold.TorusOverHalfSpace.orientation

/-- The solid torus `S¹ × D²`, as a bordism with corners from the empty surface to the torus:
a compact oriented 3-manifold whose boundary is the torus. -/
def solidTorus : TwoBordism (emptyBordism (empty 1) (empty 1)) torus :=
  haveI := isEmpty_cylinder_empty 1
  { carrier := Core × disc.carrier
    orientation := coreOrientation.prod disc.orientation
    sourceCollar := fun p => isEmptyElim p.2
    targetCollar := collar
    inCollar := fun p => isEmptyElim p.2
    outCollar := fun p => isEmptyElim p.2
    isLocalDiffeomorph_sourceCollar := fun p => isEmptyElim p.2
    injective_sourceCollar := fun p => isEmptyElim p.2
    preserves_sourceCollar := fun p => isEmptyElim p.2
    isLocalDiffeomorph_targetCollar := isLocalDiffeomorph_collar
    injective_targetCollar := injective_collar
    reverses_targetCollar := reverses_collar
    isLocalDiffeomorph_inCollar := fun p => isEmptyElim p.2
    injective_inCollar := fun p => isEmptyElim p.2
    isLocalDiffeomorph_outCollar := fun p => isEmptyElim p.2
    injective_outCollar := fun p => isEmptyElim p.2
    disjoint_range_sourceCollar_targetCollar := by
      rw [Set.disjoint_left]
      rintro _ ⟨p, -⟩
      exact isEmptyElim p.2
    disjoint_range_inCollar_outCollar := by
      rw [Set.disjoint_left]
      rintro _ ⟨p, -⟩
      exact isEmptyElim p.2
    exists_sourceCollar_inCollar := ⟨1, one_pos, fun _ _ x => isEmptyElim x⟩
    exists_sourceCollar_outCollar := ⟨1, one_pos, fun _ _ y => isEmptyElim y⟩
    exists_targetCollar_inCollar := ⟨1, one_pos, fun _ _ x => isEmptyElim x⟩
    exists_targetCollar_outCollar := ⟨1, one_pos, fun _ _ y => isEmptyElim y⟩
    boundary_eq := by
      rw [boundary_eq]
      have h1 : (fun p : EuclideanHalfSpace 1 × (emptyBordism (empty 1) (empty 1)).carrier =>
          (isEmptyElim p.2 : Core × disc.carrier)) '' {p | p.1.1 0 = 0} = ∅ :=
        image_eq_empty.2 (eq_empty_of_forall_notMem fun p => isEmptyElim p.2)
      have h2 : (fun p : EuclideanHalfSpace 1 × (cylinder (empty 1)).carrier =>
          (isEmptyElim p.2 : Core × disc.carrier)) '' {p | p.1.1 0 = 0} = ∅ :=
        image_eq_empty.2 (eq_empty_of_forall_notMem fun p => isEmptyElim p.2)
      rw [h1, h2, empty_union, union_empty, union_empty]
      rfl }

/-- The solid torus is connected. -/
instance connectedSpace_solidTorus : ConnectedSpace solidTorus.carrier :=
  haveI := connectedSpace_disc
  inferInstanceAs (ConnectedSpace (Core × disc.carrier))

/-- The 3-torus `S¹ × T²`, a closed 3-manifold charted over `[0, ∞) × ([0, ∞) × ℝ)`. -/
abbrev ThreeTorus : Type := Core × Manifold.TorusOverHalfSpace

/-- The product orientation of the 3-torus. -/
def threeTorusOrientation : Manifold.Orientation ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ThreeTorus :=
  coreOrientation.prod Manifold.TorusOverHalfSpace.orientation

/-- The 3-torus has a point. -/
instance nonempty_threeTorus : Nonempty ThreeTorus :=
  ⟨((1 : Circle), Manifold.TorusOverHalfSpace.mk 1 1)⟩

/-- The 4-manifold `S¹ × (S¹ × D²)`, the product of the circle with the solid torus. -/
abbrev CircleSolidTorus : Type := Core × (Core × disc.carrier)

/-- The orientation of `S¹ × (S¹ × D²)` for which its boundary, oriented with the outward
normal first, is the 3-torus: the opposite of the product orientation. -/
def circleSolidTorusOrientation :
    Manifold.Orientation ((𝓡∂ 1).prod ((𝓡∂ 1).prod (𝓡∂ (1 + 1)))) CircleSolidTorus :=
  -(coreOrientation.prod (coreOrientation.prod disc.orientation))

/-- The collar of the boundary of `S¹ × (S¹ × D²)`: the product of the circle with the collar
of the solid torus. -/
def circleCollar : EuclideanHalfSpace 1 × ThreeTorus → CircleSolidTorus :=
  prodCollar Core collar

/-- The collar of `S¹ × (S¹ × D²)` is a local diffeomorphism. -/
theorem isLocalDiffeomorph_circleCollar :
    IsLocalDiffeomorph ((𝓡∂ 1).prod ((𝓡∂ 1).prod (𝓡∂ (1 + 1))))
      ((𝓡∂ 1).prod ((𝓡∂ 1).prod (𝓡∂ (1 + 1)))) ∞ circleCollar :=
  isLocalDiffeomorph_prodCollar isLocalDiffeomorph_collar

/-- The collar of `S¹ × (S¹ × D²)` is injective. -/
theorem injective_circleCollar : Injective circleCollar :=
  injective_prodCollar injective_collar

/-- The collar of `S¹ × (S¹ × D²)` reverses the product orientation of `[0, ∞) × (S¹ × T²)`. -/
theorem reverses_circleCollar :
    (BordismB.halfLine.prod threeTorusOrientation).Reverses circleSolidTorusOrientation
      circleCollar :=
  reverses_prodCollar_of_odd coreOrientation Manifold.TorusOverHalfSpace.orientation
    (coreOrientation.prod disc.orientation) isLocalDiffeomorph_collar reverses_collar (by
      rw [finrank_euclideanSpace_fin]
      exact odd_one)

/-- The boundary of `S¹ × (S¹ × D²)` consists of the points of the collar at half-line
coordinate `0`. -/
theorem boundary_circleSolidTorus :
    ((𝓡∂ 1).prod ((𝓡∂ 1).prod (𝓡∂ (1 + 1)))).boundary CircleSolidTorus =
      circleCollar '' {p | p.1.1 0 = 0} := by
  rw [ModelWithCorners.boundary_of_boundaryless_left, boundary_eq, circleCollar,
    image_prodCollar]
  rfl

/-- The 4-manifold `S¹ × (S¹ × D²)` is connected. -/
instance connectedSpace_circleSolidTorus : ConnectedSpace CircleSolidTorus :=
  haveI := connectedSpace_disc
  inferInstanceAs (ConnectedSpace (Core × (Core × disc.carrier)))

/-- The disc is contractible: it is homeomorphic to the closed unit disc of the plane. -/
theorem contractibleSpace_disc : ContractibleSpace disc.carrier := by
  obtain ⟨ι, h⟩ := disc_spec
  have := Metric.contractibleSpace_closedBall (x := (0 : ℂ)) zero_le_one
  exact (h.1.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr h.2.1)).contractibleSpace

/-- The 4-manifold `S¹ × (S¹ × D²)` can be deformed into its boundary: the identity is
homotopic to a map `(a, b, d) ↦ (a, b, d₀)`, for a point `d₀` of the boundary circle of the
disc, since the disc is contractible. -/
theorem exists_homotopy_boundary :
    ∃ r : C(CircleSolidTorus, CircleSolidTorus),
      (∀ x, r x ∈ ((𝓡∂ 1).prod ((𝓡∂ 1).prod (𝓡∂ (1 + 1)))).boundary CircleSolidTorus) ∧
        Nonempty ((ContinuousMap.id CircleSolidTorus).Homotopy r) := by
  have hc := contractibleSpace_disc
  obtain ⟨y, ⟨G⟩⟩ := id_nullhomotopic disc.carrier
  set d₀ : disc.carrier := disc.outCollar (Manifold.halfLineMk 0, (1 : Circle)) with hd₀
  have hd₀' : d₀ ∈ (𝓡∂ (1 + 1)).boundary disc.carrier := by
    rw [disc.boundary_eq]
    exact Or.inr ⟨_, (halfLine_coord_eq_zero_iff _).2 rfl, rfl⟩
  obtain ⟨γ⟩ := PathConnectedSpace.joined y d₀
  have G' : (ContinuousMap.id disc.carrier).Homotopy (ContinuousMap.const _ d₀) :=
    G.trans γ.toHomotopyConst
  refine ⟨⟨fun x => (x.1, (x.2.1, d₀)), by fun_prop⟩, fun x => ?_,
    ⟨{ toFun := fun p => (p.2.1, (p.2.2.1, G' (p.1, p.2.2.2)))
       continuous_toFun := by fun_prop
       map_zero_left := fun x => by simp
       map_one_left := fun x => by simp }⟩⟩
  change (x.1, (x.2.1, d₀)) ∈
    ((𝓡∂ 1).prod ((𝓡∂ 1).prod (𝓡∂ (1 + 1)))).boundary CircleSolidTorus
  rw [ModelWithCorners.boundary_of_boundaryless_left,
    ModelWithCorners.boundary_of_boundaryless_left]
  exact ⟨mem_univ _, mem_univ _, hd₀'⟩

end SolidTorus

end BordismB
