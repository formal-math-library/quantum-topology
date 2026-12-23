import Canon.Other.Proofs.Lemmas.CharacterVariety.AssociatedSurface.BoundarySlope
import Canon.Other.Proofs.Lemmas.Manifold.BasePointPath

/-!
# Regular traces on a torus mapped to a manifold, at any base point

Let the pieces of a surface fix vertices and edges for the action at a lift of an ideal point,
for the fundamental group of the manifold at any base point, and let a space be mapped to the
manifold and joined to the base point by a path.  The class of a closed curve of the space that
is carried into the surface has regular trace at the ideal point, and so has every class of the
space when the space misses the surface.

## Main results

* `Canon.CharacterVariety.IsLift.isRegularAt_map_curveClass`.
* `Canon.CharacterVariety.IsLift.isRegularAt_map_of_forall_notMem`.
-/

open FundamentalGroup

namespace Canon.CharacterVariety

variable {N B : Type*} [TopologicalSpace N] [TopologicalSpace B] {b : N}
  {P : Ideal (coordinateRing (FundamentalGroup N b))} [P.IsPrime]
  {x : ValuationSubring P.ResidueField}
  {Q : Ideal (representationRing (FundamentalGroup N b))} [Q.IsPrime]
  {y : ValuationSubring Q.ResidueField} {S : Set N}

/-- The class of a closed curve carried into an associated surface has regular trace at the ideal
point. -/
theorem IsLift.isRegularAt_map_curveClass (h : IsLift P x Q y)
    (hS : PiecesFixVerticesAndEdges y (tautologicalRepresentation Q) S) (F : C(B, N)) {b₀ : B}
    (η : Path (F b₀) b) (c : C(Circle, B)) (hc : ∀ u, F (c u) ∈ S) (γ : Path b₀ (c 1)) :
    IsRegularAt P x (regularTraceFunction _ (fundamentalGroupMulEquivOfPath η
      (FundamentalGroup.map F b₀ ((fundamentalGroupMulEquivOfPath γ).symm (curveClass c))))) := by
  obtain ⟨v, w, -, hfix⟩ := hS.surface_fixesEdge (F (c 1)) (hc 1)
    (η.symm.trans (γ.map F.continuous))
  refine h.isRegularAt_of_fixed (v := v) (hfix _ ?_).1
  have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  have hmem : ∀ u, F (c u) ∈ connectedComponentIn S (F (c 1)) := fun u =>
    (isPreconnected_range (F.continuous.comp c.continuous)).subset_connectedComponentIn
      (x := F (c 1)) ⟨1, rfl⟩ (by rintro _ ⟨u', rfl⟩; exact hc u') ⟨u, rfl⟩
  let c' : C(Circle, connectedComponentIn S (F (c 1))) :=
    ⟨fun u => ⟨F (c u), hmem u⟩, (F.continuous.comp c.continuous).subtype_mk _⟩
  refine MonoidHom.mem_range.mpr ⟨curveClass c', ?_⟩
  have hmap : FundamentalGroup.map F (c 1) (curveClass c) =
      FundamentalGroup.map
        (⟨Subtype.val, continuous_subtype_val⟩ : C(connectedComponentIn S (F (c 1)), N)) (c' 1)
        (curveClass c') := by
    rw [curveClass, curveClass, ← fundamentalGroup_map_comp, ← fundamentalGroup_map_comp]
    rfl
  rw [MonoidHom.comp_apply]
  refine (MulEquiv.symm_apply_eq _).mpr (hmap.symm.trans ?_)
  rw [equivOfPath_trans, equivOfPath_symm η, MulEquiv.symm_apply_apply, ← map_equivOfPath F γ,
    MulEquiv.apply_symm_apply]

/-- When a connected space misses an associated surface, all its classes have regular trace at
the ideal point. -/
theorem IsLift.isRegularAt_map_of_forall_notMem [ConnectedSpace B] (h : IsLift P x Q y)
    (hS : PiecesFixVerticesAndEdges y (tautologicalRepresentation Q) S) (F : C(B, N)) {b₀ : B}
    (η : Path (F b₀) b) (hout : ∀ p, F p ∉ S) (a : FundamentalGroup B b₀) :
    IsRegularAt P x (regularTraceFunction _
      (fundamentalGroupMulEquivOfPath η (FundamentalGroup.map F b₀ a))) := by
  obtain ⟨v, hfix⟩ := hS.complement_fixesVertex (F b₀) (hout b₀) η.symm
  refine h.isRegularAt_of_fixed (v := v) (hfix _ ?_)
  have hmem : ∀ p, F p ∈ connectedComponentIn Sᶜ (F b₀) := fun p =>
    (isPreconnected_range F.continuous).subset_connectedComponentIn
      (x := F b₀) ⟨b₀, rfl⟩ (by rintro _ ⟨q, rfl⟩; exact hout q) ⟨p, rfl⟩
  let f : C(B, connectedComponentIn Sᶜ (F b₀)) :=
    ⟨fun p => ⟨F p, hmem p⟩, F.continuous.subtype_mk _⟩
  refine MonoidHom.mem_range.mpr ⟨FundamentalGroup.map f b₀ a, ?_⟩
  rw [MonoidHom.comp_apply]
  refine (MulEquiv.symm_apply_eq _).mpr ?_
  rw [equivOfPath_symm η, MulEquiv.symm_apply_apply]
  exact (fundamentalGroup_map_comp
    (⟨Subtype.val, continuous_subtype_val⟩ : C(connectedComponentIn Sᶜ (F b₀), N)) f a).symm

end Canon.CharacterVariety
