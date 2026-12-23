import Canon.CobordismLow.Framed.Examples
import Canon.Lemmas.CobordismLow.Transfer.DisjUnionAlgebra

/-!
# The structural bijections of disjoint unions of framed points

Framed points in a union carry tags, so unions are associative, unital and commutative only up to
bijections keeping the bases: rebracketing, removal of an empty summand and exchange of the
summands. They satisfy the pentagon, the triangle and the hexagon
equations, and the exchange is its own inverse.

## Main definitions

* `CobordismLow.FramedPoints.Bijection.assoc`, `leftUnit`, `rightUnit`, `braid`: the bijections.

## Main results

* `CobordismLow.FramedPoints.Bijection.pentagon`, `triangle`, `left_triangle`, `right_triangle`,
  `hexagon`, `hexagon_symm`: the coherence equations.
-/

open Set

noncomputable section

namespace CobordismLow

/-- Rebracketing of tags to the right. -/
def assocPoint : Ambient → Ambient :=
  splitPoint (splitPoint (pointTag 0) (pointTag 1 ∘ pointTag 0)) (pointTag 1 ∘ pointTag 1)

/-- Rebracketing of tags to the left. -/
def assocInvPoint : Ambient → Ambient :=
  splitPoint (pointTag 0 ∘ pointTag 0) (splitPoint (pointTag 0 ∘ pointTag 1) (pointTag 1))

/-- Exchange of the two tags. -/
def braidPoint : Ambient → Ambient :=
  splitPoint (pointTag 1) (pointTag 0)

namespace FramedPoints

variable {X X' Y Y' Z Z' : FramedPoints}

/-- A point tagged by `0` is in a union iff it comes from the first summand. -/
@[simp]
theorem pointTag_zero_mem_iff {u : Ambient} :
    pointTag 0 u ∈ (X.disjUnion Y).carrier ↔ u ∈ X.carrier := by
  simp [mem_carrier_disjUnion, (injective_pointTag 0).eq_iff, pointTag_ne one_ne_zero]

/-- A point tagged by `1` is in a union iff it comes from the second summand. -/
@[simp]
theorem pointTag_one_mem_iff {u : Ambient} :
    pointTag 1 u ∈ (X.disjUnion Y).carrier ↔ u ∈ Y.carrier := by
  simp [mem_carrier_disjUnion, (injective_pointTag 1).eq_iff, pointTag_ne zero_ne_one]

/-- The empty framed manifold has no point. -/
@[simp]
theorem notMem_empty (u : Ambient) : u ∉ FramedPoints.empty.carrier :=
  Finset.notMem_empty u

namespace Bijection

/-- Mutually inverse maps of positions which keep the bases give a bijection. -/
def ofMaps (f g : Ambient → Ambient)
    (hf : ∀ u ∈ X.carrier, f u ∈ Y.carrier ∧ g (f u) = u ∧ Y.frame (f u) = X.frame u)
    (hg : ∀ v ∈ Y.carrier, g v ∈ X.carrier ∧ f (g v) = v) : X.Bijection Y where
  toEquiv :=
    { toFun := fun u ↦ ⟨f u, (hf u u.2).1⟩
      invFun := fun v ↦ ⟨g v, (hg v v.2).1⟩
      left_inv := fun u ↦ Subtype.ext (hf u u.2).2.1
      right_inv := fun v ↦ Subtype.ext (hg v v.2).2 }
  frame_toEquiv u := (hf u u.2).2.2

/-- The values of a bijection given by maps. -/
theorem toFun_ofMaps {f g : Ambient → Ambient}
    (hf : ∀ u ∈ X.carrier, f u ∈ Y.carrier ∧ g (f u) = u ∧ Y.frame (f u) = X.frame u)
    (hg : ∀ v ∈ Y.carrier, g v ∈ X.carrier ∧ f (g v) = v) {u : Ambient} (hu : u ∈ X.carrier) :
    (ofMaps f g hf hg).toFun u = f u :=
  toFun_of_mem _ hu

variable (X Y Z)

/-- The rebracketing `(X ⊔ Y) ⊔ Z ≅ X ⊔ (Y ⊔ Z)`. -/
def assoc : ((X.disjUnion Y).disjUnion Z).Bijection (X.disjUnion (Y.disjUnion Z)) :=
  ofMaps assocPoint assocInvPoint
    (fun u hu ↦ by
      rcases mem_carrier_disjUnion.1 hu with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
      · rcases mem_carrier_disjUnion.1 hv with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩ <;>
          simp [assocPoint, assocInvPoint, frame_disjUnion_pointTag_zero,
            frame_disjUnion_pointTag_one, hw]
      · simp [assocPoint, assocInvPoint, frame_disjUnion_pointTag_one, hv])
    fun u hu ↦ by
      rcases mem_carrier_disjUnion.1 hu with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
      · simp [assocPoint, assocInvPoint, hv]
      · rcases mem_carrier_disjUnion.1 hv with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩ <;>
          simp [assocPoint, assocInvPoint, hw]

/-- The removal `∅ ⊔ X ≅ X` of an empty first summand. -/
def leftUnit : (FramedPoints.empty.disjUnion X).Bijection X :=
  ofMaps unshiftCoords (pointTag 1)
    (fun u hu ↦ by
      rcases mem_carrier_disjUnion.1 hu with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
      · exact absurd hv (notMem_empty v)
      · simp [unshiftCoords_pointTag, frame_disjUnion_pointTag_one, hv])
    fun u hu ↦ by simp [unshiftCoords_pointTag, hu]

/-- The removal `X ⊔ ∅ ≅ X` of an empty second summand. -/
def rightUnit : (X.disjUnion FramedPoints.empty).Bijection X :=
  ofMaps unshiftCoords (pointTag 0)
    (fun u hu ↦ by
      rcases mem_carrier_disjUnion.1 hu with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
      · simp [unshiftCoords_pointTag, frame_disjUnion_pointTag_zero, hv]
      · exact absurd hv (notMem_empty v))
    fun u hu ↦ by simp [unshiftCoords_pointTag, hu]

/-- The exchange `X ⊔ Y ≅ Y ⊔ X` of two summands. -/
def braid : (X.disjUnion Y).Bijection (Y.disjUnion X) :=
  ofMaps braidPoint braidPoint
    (fun u hu ↦ by
      rcases mem_carrier_disjUnion.1 hu with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩ <;>
        simp [braidPoint, frame_disjUnion_pointTag_zero, frame_disjUnion_pointTag_one, hv])
    fun u hu ↦ by
      rcases mem_carrier_disjUnion.1 hu with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩ <;> simp [braidPoint, hv]

variable {X Y Z}

/-- The rebracketing as a map of positions. -/
theorem toFun_assoc {u : Ambient} (hu : u ∈ ((X.disjUnion Y).disjUnion Z).carrier) :
    (assoc X Y Z).toFun u = assocPoint u :=
  toFun_ofMaps _ _ hu

/-- The inverse rebracketing as a map of positions. -/
theorem toFun_assoc_symm {u : Ambient} (hu : u ∈ (X.disjUnion (Y.disjUnion Z)).carrier) :
    (assoc X Y Z).symm.toFun u = assocInvPoint u :=
  toFun_of_mem _ hu

/-- The removal of an empty first summand as a map of positions. -/
theorem toFun_leftUnit {u : Ambient} (hu : u ∈ (FramedPoints.empty.disjUnion X).carrier) :
    (leftUnit X).toFun u = unshiftCoords u :=
  toFun_ofMaps _ _ hu

/-- The removal of an empty second summand as a map of positions. -/
theorem toFun_rightUnit {u : Ambient} (hu : u ∈ (X.disjUnion FramedPoints.empty).carrier) :
    (rightUnit X).toFun u = unshiftCoords u :=
  toFun_ofMaps _ _ hu

/-- The exchange as a map of positions. -/
theorem toFun_braid {u : Ambient} (hu : u ∈ (X.disjUnion Y).carrier) :
    (braid X Y).toFun u = braidPoint u :=
  toFun_ofMaps _ _ hu

/-- The exchange is its own inverse. -/
theorem braid_symm (X Y : FramedPoints) : (braid X Y).symm = braid Y X :=
  ext fun _ ↦ rfl

/-- The pentagon of rebracketings. -/
theorem pentagon (X Y Z W : FramedPoints) :
    ((assoc X Y Z).disjUnion (Bijection.refl W)).trans
        ((assoc X (Y.disjUnion Z) W).trans ((Bijection.refl X).disjUnion (assoc Y Z W))) =
      (assoc (X.disjUnion Y) Z W).trans (assoc X Y (Z.disjUnion W)) := by
  refine ext_disjUnion (fun u hu ↦ ?_) fun u hu ↦ ?_
  · rcases mem_carrier_disjUnion.1 hu with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
    · rcases mem_carrier_disjUnion.1 hv with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩ <;>
        simp [toFun_trans, toFun_assoc, toFun_disjUnion_left, toFun_disjUnion_right, toFun_refl,
          assocPoint, hw]
    · simp [toFun_trans, toFun_assoc, toFun_disjUnion_left, toFun_disjUnion_right, assocPoint, hv]
  · simp [toFun_trans, toFun_assoc, toFun_disjUnion_right, toFun_refl, assocPoint, hu]

/-- The triangle of an empty middle summand. -/
theorem triangle (X Y : FramedPoints) :
    (assoc X FramedPoints.empty Y).trans ((Bijection.refl X).disjUnion (leftUnit Y)) =
      (rightUnit X).disjUnion (Bijection.refl Y) := by
  refine ext_disjUnion (fun u hu ↦ ?_) fun u hu ↦ ?_
  · rcases mem_carrier_disjUnion.1 hu with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
    · simp [toFun_trans, toFun_assoc, toFun_rightUnit, toFun_disjUnion_left, toFun_refl,
        assocPoint, unshiftCoords_pointTag, hv]
    · exact absurd hv (notMem_empty v)
  · simp [toFun_trans, toFun_assoc, toFun_leftUnit, toFun_disjUnion_right, toFun_refl,
      assocPoint, unshiftCoords_pointTag, hu]

/-- The triangle of an empty first summand. -/
theorem left_triangle (X Y : FramedPoints) :
    (assoc FramedPoints.empty X Y).trans (leftUnit (X.disjUnion Y)) =
      (leftUnit X).disjUnion (Bijection.refl Y) := by
  refine ext_disjUnion (fun u hu ↦ ?_) fun u hu ↦ ?_
  · rcases mem_carrier_disjUnion.1 hu with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
    · exact absurd hv (notMem_empty v)
    · simp [toFun_trans, toFun_assoc, toFun_leftUnit, toFun_disjUnion_left,
        assocPoint, unshiftCoords_pointTag, hv]
  · simp [toFun_trans, toFun_assoc, toFun_leftUnit, toFun_disjUnion_right, toFun_refl,
      assocPoint, unshiftCoords_pointTag, hu]

/-- The triangle of an empty last summand. -/
theorem right_triangle (X Y : FramedPoints) :
    (assoc X Y FramedPoints.empty).trans ((Bijection.refl X).disjUnion (rightUnit Y)) =
      rightUnit (X.disjUnion Y) := by
  refine ext_disjUnion (fun u hu ↦ ?_) fun u hu ↦ absurd hu (notMem_empty u)
  rcases mem_carrier_disjUnion.1 hu with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩ <;>
    simp [toFun_trans, toFun_assoc, toFun_rightUnit, toFun_disjUnion_left, toFun_disjUnion_right,
      toFun_refl, assocPoint, unshiftCoords_pointTag, hv]

/-- The hexagon of rebracketings and exchanges. -/
theorem hexagon (X Y Z : FramedPoints) :
    (assoc X Y Z).trans ((braid X (Y.disjUnion Z)).trans (assoc Y Z X)) =
      ((braid X Y).disjUnion (Bijection.refl Z)).trans
        ((assoc Y X Z).trans ((Bijection.refl Y).disjUnion (braid X Z))) := by
  refine ext_disjUnion (fun u hu ↦ ?_) fun u hu ↦ ?_
  · rcases mem_carrier_disjUnion.1 hu with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩ <;>
      simp [toFun_trans, toFun_assoc, toFun_braid, toFun_disjUnion_left, toFun_disjUnion_right,
        toFun_refl, assocPoint, braidPoint, hv]
  · simp [toFun_trans, toFun_assoc, toFun_braid, toFun_disjUnion_right, toFun_refl, assocPoint,
      braidPoint, hu]

/-- The hexagon of inverse rebracketings and exchanges. -/
theorem hexagon_symm (X Y Z : FramedPoints) :
    (assoc X Y Z).symm.trans ((braid (X.disjUnion Y) Z).trans (assoc Z X Y).symm) =
      ((Bijection.refl X).disjUnion (braid Y Z)).trans
        ((assoc X Z Y).symm.trans ((braid X Z).disjUnion (Bijection.refl Y))) := by
  refine ext_disjUnion (fun u hu ↦ ?_) fun u hu ↦ ?_
  · simp [toFun_trans, toFun_assoc_symm, toFun_braid, toFun_disjUnion_left, toFun_refl,
      assocInvPoint, braidPoint, hu]
  · rcases mem_carrier_disjUnion.1 hu with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩ <;>
      simp [toFun_trans, toFun_assoc_symm, toFun_braid, toFun_disjUnion_left,
        toFun_disjUnion_right, toFun_refl, assocInvPoint, braidPoint, hv]

end Bijection

end FramedPoints

end CobordismLow
