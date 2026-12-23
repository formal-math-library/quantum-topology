/-
Linked bordisms whose ends have no points, as linked bordisms between empty surfaces.
-/
import Canon.Bridge.Proofs.BHMV.CupForm
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.ThetaValue

/-!
# Ends without points

A linked bordism whose incoming end has no points is one from the empty surface, and one with both
ends without points is a closed one, on the same carrier.

## Main definitions

* `Canon.Bordism.withEmptySource`, `Canon.Bordism.withEmptyTarget`.
* `Canon.LinkedBordism.withEmptySource`, `Canon.LinkedBordism.withEmptyTarget`.

## Main results

* `Canon.LinkedBordism.withEmptySource_comp`, `Canon.LinkedBordism.comp_withEmptyTarget`: they
  commute with gluing.
* `Canon.LinkedBordism.IsEquivalent.withEmptySource`: it respects equivalence.
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

/-- A surface without points stays one in the other part of the library. -/
instance BordismB.ExtendedSurface.isEmpty_toOther (E : BordismB.ExtendedSurface)
    [h : IsEmpty E.surface.carrier] : IsEmpty E.toOther.surface.carrier := h

namespace Canon

variable {d : ℕ}

instance (d : ℕ) : IsEmpty (ClosedOrientedManifold.empty d).carrier :=
  inferInstanceAs (IsEmpty Empty)

namespace Bordism

variable {X Y : ClosedOrientedManifold d}

/-- A bordism from a manifold without points, from the empty one. -/
def withEmptySource (W : Bordism X Y) [IsEmpty X.carrier] :
    Bordism (ClosedOrientedManifold.empty d) Y where
  carrier := W.carrier
  orientation := W.orientation
  inCollar p := isEmptyElim p.1
  outCollar := W.outCollar
  isOpenEmbedding_inCollar :=
    have : IsEmpty (ClosedOrientedManifold.empty d).Collar := Prod.isEmpty_left
    Topology.IsOpenEmbedding.of_isEmpty _
  isOpenEmbedding_outCollar := W.isOpenEmbedding_outCollar
  isLocalDiffeomorph_inCollar p := isEmptyElim p.1
  isLocalDiffeomorph_outCollar := W.isLocalDiffeomorph_outCollar
  isOrientationPreserving_inCollar p := isEmptyElim p.1
  isOrientationReversing_outCollar := W.isOrientationReversing_outCollar
  disjoint_collars := disjoint_left.2 fun _ ⟨p, _⟩ _ => isEmptyElim p.1
  boundary_eq := by
    rw [W.boundary_eq]
    congr 1
    ext x
    constructor <;> rintro ⟨p, -, -⟩ <;> exact isEmptyElim p.1

/-- A bordism to a manifold without points, to the empty one. -/
def withEmptyTarget (W : Bordism X Y) [IsEmpty Y.carrier] :
    Bordism X (ClosedOrientedManifold.empty d) where
  carrier := W.carrier
  orientation := W.orientation
  inCollar := W.inCollar
  outCollar p := isEmptyElim p.1
  isOpenEmbedding_inCollar := W.isOpenEmbedding_inCollar
  isOpenEmbedding_outCollar :=
    have : IsEmpty (ClosedOrientedManifold.empty d).Collar := Prod.isEmpty_left
    Topology.IsOpenEmbedding.of_isEmpty _
  isLocalDiffeomorph_inCollar := W.isLocalDiffeomorph_inCollar
  isLocalDiffeomorph_outCollar p := isEmptyElim p.1
  isOrientationPreserving_inCollar := W.isOrientationPreserving_inCollar
  isOrientationReversing_outCollar p := isEmptyElim p.1
  disjoint_collars := disjoint_left.2 fun _ _ ⟨p, _⟩ => isEmptyElim p.1
  boundary_eq := by
    rw [W.boundary_eq]
    congr 1
    ext x
    constructor <;> rintro ⟨p, -, -⟩ <;> exact isEmptyElim p.1

end Bordism

namespace LinkedBordism

variable {S T U : ExtendedSurface}

/-- A linked bordism from a surface without points, from the empty one. -/
def withEmptySource (x : LinkedBordism S T) [IsEmpty S.surface.carrier] :
    LinkedBordism ExtendedSurface.empty T where
  bordism := x.bordism.withEmptySource
  weight := x.weight
  link := x.link
  link_subset_interior := x.link_subset_interior

/-- A linked bordism to a surface without points, to the empty one. -/
def withEmptyTarget (x : LinkedBordism S T) [IsEmpty T.surface.carrier] :
    LinkedBordism S ExtendedSurface.empty where
  bordism := x.bordism.withEmptyTarget
  weight := x.weight
  link := x.link
  link_subset_interior := x.link_subset_interior

/-- It respects equivalence. -/
theorem IsEquivalent.withEmptySource [IsEmpty S.surface.carrier] {x y : LinkedBordism S T}
    (h : x.IsEquivalent y) : x.withEmptySource.IsEquivalent y.withEmptySource :=
  let ⟨hw, φ, hφ, _, hout, hiso⟩ := h
  ⟨hw, φ, hφ, fun p => isEmptyElim p, hout, hiso⟩

/-- It respects equivalence. -/
theorem IsEquivalent.withEmptyTarget [IsEmpty T.surface.carrier] {x y : LinkedBordism S T}
    (h : x.IsEquivalent y) : x.withEmptyTarget.IsEquivalent y.withEmptyTarget :=
  let ⟨hw, φ, hφ, hin, _, hiso⟩ := h
  ⟨hw, φ, hφ, hin, fun p => isEmptyElim p, hiso⟩

/-- From the empty surface nothing changes. -/
theorem withEmptySource_isEquivalent (x : LinkedBordism ExtendedSurface.empty T) :
    haveI : IsEmpty ExtendedSurface.empty.surface.carrier :=
      inferInstanceAs (IsEmpty (ClosedOrientedManifold.empty 2).carrier)
    x.withEmptySource.IsEquivalent x :=
  haveI : IsEmpty ExtendedSurface.empty.surface.carrier :=
    inferInstanceAs (IsEmpty (ClosedOrientedManifold.empty 2).carrier)
  ⟨rfl, Diffeomorph.refl _ _ _, isOrientationPreserving_id _, fun p => isEmptyElim p,
    fun _ => .rfl, FramedLink.isIsotopic_of_support_eq ((x.link.support_mapAt _ _).trans
      ((congrArg (fun f => f '' _) (tangentMap_id (I := collarModel 2)
        (M := x.bordism.carrier))).trans (image_id _)))⟩

/-- To the empty surface nothing changes. -/
theorem withEmptyTarget_isEquivalent (x : LinkedBordism S ExtendedSurface.empty) :
    haveI : IsEmpty ExtendedSurface.empty.surface.carrier :=
      inferInstanceAs (IsEmpty (ClosedOrientedManifold.empty 2).carrier)
    x.withEmptyTarget.IsEquivalent x :=
  haveI : IsEmpty ExtendedSurface.empty.surface.carrier :=
    inferInstanceAs (IsEmpty (ClosedOrientedManifold.empty 2).carrier)
  ⟨rfl, Diffeomorph.refl _ _ _, isOrientationPreserving_id _, fun _ => .rfl,
    fun p => isEmptyElim p, FramedLink.isIsotopic_of_support_eq ((x.link.support_mapAt _ _).trans
      ((congrArg (fun f => f '' _) (tangentMap_id (I := collarModel 2)
        (M := x.bordism.carrier))).trans (image_id _)))⟩

/-- The incoming end commutes with gluing. -/
theorem withEmptySource_comp [IsEmpty S.surface.carrier] (x : LinkedBordism S T)
    (y : LinkedBordism T U) :
    (x.withEmptySource.comp y).IsEquivalent (x.comp y).withEmptySource := by
  have hp : x.withEmptySource.bordism.pushLagrangian ExtendedSurface.empty.lagrangian =
      x.bordism.pushLagrangian S.lagrangian := by
    have : IsEmpty ExtendedSurface.empty.surface.carrier :=
      inferInstanceAs (IsEmpty (ClosedOrientedManifold.empty 2).carrier)
    have h₁ : ExtendedSurface.empty.lagrangian.comap x.withEmptySource.bordism.restrictIn = ⊤ :=
      eq_top_iff.2 fun c _ => Submodule.mem_comap.2 <| by
        rw [Subsingleton.elim (x.withEmptySource.bordism.restrictIn c) 0]; exact zero_mem _
    have h₂ : S.lagrangian.comap x.bordism.restrictIn = ⊤ :=
      eq_top_iff.2 fun c _ => Submodule.mem_comap.2 <| by
        rw [Subsingleton.elim (x.bordism.restrictIn c) 0]; exact zero_mem _
    show (ExtendedSurface.empty.lagrangian.comap _).map _ = (S.lagrangian.comap _).map _
    rw [h₁, h₂]
    rfl
  refine isEquivalent_of_support_eq ?_ (Diffeomorph.refl _ _ _) (isOrientationPreserving_id _)
    (fun p => isEmptyElim p) (fun _ => .rfl)
    ((congrArg (fun f => f '' _) tangentMap_id).trans (image_id _))
  show x.weight + y.weight - maslovIndex _ _ _ _ = x.weight + y.weight - maslovIndex _ _ _ _
  rw [← hp]

/-- The outgoing end commutes with gluing. -/
theorem comp_withEmptyTarget [IsEmpty U.surface.carrier] (x : LinkedBordism S T)
    (y : LinkedBordism T U) :
    (x.comp y.withEmptyTarget).IsEquivalent (x.comp y).withEmptyTarget := by
  have hp : y.withEmptyTarget.bordism.pullLagrangian ExtendedSurface.empty.lagrangian =
      y.bordism.pullLagrangian U.lagrangian := by
    have : IsEmpty ExtendedSurface.empty.surface.carrier :=
      inferInstanceAs (IsEmpty (ClosedOrientedManifold.empty 2).carrier)
    have h₁ : ExtendedSurface.empty.lagrangian.comap y.withEmptyTarget.bordism.restrictOut = ⊤ :=
      eq_top_iff.2 fun c _ => Submodule.mem_comap.2 <| by
        rw [Subsingleton.elim (y.withEmptyTarget.bordism.restrictOut c) 0]; exact zero_mem _
    have h₂ : U.lagrangian.comap y.bordism.restrictOut = ⊤ :=
      eq_top_iff.2 fun c _ => Submodule.mem_comap.2 <| by
        rw [Subsingleton.elim (y.bordism.restrictOut c) 0]; exact zero_mem _
    show (ExtendedSurface.empty.lagrangian.comap _).map _ = (U.lagrangian.comap _).map _
    rw [h₁, h₂]
    rfl
  refine isEquivalent_of_support_eq ?_ (Diffeomorph.refl _ _ _) (isOrientationPreserving_id _)
    (fun _ => .rfl) (fun p => isEmptyElim p)
    ((congrArg (fun f => f '' _) tangentMap_id).trans (image_id _))
  show x.weight + y.weight - maslovIndex _ _ _ _ = x.weight + y.weight - maslovIndex _ _ _ _
  rw [← hp]

/-- Every linked bordism to the empty surface is, up to equivalence, one to a surface equal to
it. -/
theorem exists_withEmptyTarget_isEquivalent [IsEmpty U.surface.carrier]
    (hU : U = ExtendedSurface.empty) (y : LinkedBordism S ExtendedSurface.empty) :
    ∃ y' : LinkedBordism S U, y'.withEmptyTarget.IsEquivalent y := by
  subst hU
  exact ⟨y, y.withEmptyTarget_isEquivalent⟩

/-- Every linked bordism from the empty surface is, up to equivalence, one from a surface equal
to it. -/
theorem exists_withEmptySource_isEquivalent [IsEmpty S.surface.carrier]
    (hS : S = ExtendedSurface.empty) (x : LinkedBordism ExtendedSurface.empty T) :
    ∃ x' : LinkedBordism S T, x'.withEmptySource.IsEquivalent x := by
  subst hS
  exact ⟨x, x.withEmptySource_isEquivalent⟩

end LinkedBordism

end Canon
