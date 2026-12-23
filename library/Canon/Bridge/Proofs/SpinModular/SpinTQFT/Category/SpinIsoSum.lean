/-
The isomorphisms of spin surfaces that make disjoint union a symmetric monoidal operation.
-/
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.SpinIso
import Canon.Other.Proofs.TQFT.Weighted.MaslovExtension

/-!
# Associativity, symmetry and units of disjoint unions of spin surfaces

## Main definitions

* `BordismB.ExtendedSpinSurface.SpinIso.sumAssoc`, `sumComm`, `sumEmpty`, `emptySum`.
-/

open scoped Manifold ContDiff Topology
open Set Function Module Manifold.OrientedFrameBundle

noncomputable section

namespace BordismB.ExtendedSpinSurface

instance isEmpty_empty : IsEmpty ExtendedSpinSurface.empty.toExtendedSurface.surface.carrier :=
  ExtendedSurface.isEmpty_surface_empty

/-- The Lagrangian of a disjoint union, read on the parts. -/
theorem mem_lagrangian_disjointUnion (S T : ExtendedSpinSurface)
    (v : Canon.RealFirstCohomology (S.disjointUnion T).toExtendedSurface.toOther.surface.carrier) :
    v ∈ (S.disjointUnion T).toExtendedSurface.toOther.lagrangian ↔
      Canon.RealFirstCohomology.map Canon.inlMap v ∈ S.toExtendedSurface.toOther.lagrangian ∧
        Canon.RealFirstCohomology.map Canon.inrMap v ∈ T.toExtendedSurface.toOther.lagrangian := by
  rw [show (S.disjointUnion T).toExtendedSurface.toOther.lagrangian =
      (S.toExtendedSurface.toOther.disjointUnion T.toExtendedSurface.toOther).lagrangian from
      ExtendedSurface.map_sumLagrangian _ _]
  exact Iff.rfl

namespace SpinIso

/-- Restricting twice along maps of surfaces. -/
theorem comap_push_push {S T U : ExtendedSpinSurface}
    {f : S.toExtendedSurface.surface.carrier → T.toExtendedSurface.surface.carrier}
    {g : T.toExtendedSurface.surface.carrier → U.toExtendedSurface.surface.carrier}
    (hf : S.toExtendedSurface.surface.orientation.Preserves
      T.toExtendedSurface.surface.orientation f)
    (hg : T.toExtendedSurface.surface.orientation.Preserves
      U.toExtendedSurface.surface.orientation g)
    (cf : ContMDiff (𝓡 2) (𝓡 2) 1 f) (cg : ContMDiff (𝓡 2) (𝓡 2) 1 g)
    (τ : PathTransport (Manifold.OrientedFrameBundle U.toExtendedSurface.surface.orientation) ℤˣ) :
    (τ.comap (push hg cg)).comap (push hf cf) = τ.comap (push (hg.comp hf
      (cg.mdifferentiable one_ne_zero) (cf.mdifferentiable one_ne_zero)) (cg.comp cf)) := by
  rw [← PathTransport.comap_comp]
  exact congrArg _ (ContinuousMap.ext fun p => push_push hf hg _ cf cg p)

/-- Restricting along maps of surfaces with equal values. -/
theorem comap_push_congr {S U : ExtendedSpinSurface}
    {f g : S.toExtendedSurface.surface.carrier → U.toExtendedSurface.surface.carrier}
    {hf : S.toExtendedSurface.surface.orientation.Preserves
      U.toExtendedSurface.surface.orientation f}
    {hg : S.toExtendedSurface.surface.orientation.Preserves
      U.toExtendedSurface.surface.orientation g}
    {cf : ContMDiff (𝓡 2) (𝓡 2) 1 f} {cg : ContMDiff (𝓡 2) (𝓡 2) 1 g} (e : ∀ x, f x = g x)
    (τ : PathTransport (Manifold.OrientedFrameBundle U.toExtendedSurface.surface.orientation) ℤˣ) :
    τ.comap (push hf cf) = τ.comap (push hg cg) := by
  obtain rfl : f = g := funext e
  rfl

variable (S T U : ExtendedSpinSurface)

/-- The associativity of disjoint unions. -/
def sumAssoc : SpinIso ((S.disjointUnion T).disjointUnion U) (S.disjointUnion (T.disjointUnion U))
    where
  toDiffeomorph := Diffeomorph.sumAssoc (𝓡 2) S.toExtendedSurface.surface.carrier ∞
    T.toExtendedSurface.surface.carrier U.toExtendedSurface.surface.carrier
  preserves := Manifold.Orientation.preserves_sumAssoc _ _ _
  preservesLagrangian v := by
    refine (mem_lagrangian_disjointUnion S (T.disjointUnion U) _).trans (Iff.trans ?_
      ((mem_lagrangian_disjointUnion (S.disjointUnion T) U v).trans
        (and_congr_left' (mem_lagrangian_disjointUnion S T _))).symm)
    refine Iff.trans (and_congr_right' (mem_lagrangian_disjointUnion T U _)) ?_
    exact Canon.ExtendedSurface.preservesLagrangian_sumAssoc S.toExtendedSurface.toOther
      T.toExtendedSurface.toOther U.toExtendedSurface.toOther v
  comap_spin := by
    have hinr := fun {X : ExtendedSpinSurface}
        {f : X.toExtendedSurface.surface.carrier → (T.disjointUnion U).toExtendedSurface.surface.carrier}
        (hf : X.toExtendedSurface.surface.orientation.Preserves
          (T.disjointUnion U).toExtendedSurface.surface.orientation f)
        (cf : ContMDiff (𝓡 2) (𝓡 2) 1 f) =>
      (comap_push_push hf (Manifold.Orientation.preserves_inr S.toExtendedSurface.surface.orientation
        (T.disjointUnion U).toExtendedSurface.surface.orientation) cf ContMDiff.inr
          (S.disjointUnion (T.disjointUnion U)).spin.transport).symm.trans
        (congrArg (fun τ : PathTransport _ ℤˣ => τ.comap (push hf cf))
          (comap_inr_disjointUnion S (T.disjointUnion U)))
    refine transport_disjointUnion_ext _ _ (transport_disjointUnion_ext _ _ ?_ ?_) ?_
    · exact ((comap_push_push _ _ _ _ _).trans (comap_push_push _ _ _ _ _)).trans
        ((comap_push_congr (fun _ => rfl) _).trans (comap_inl_disjointUnion S (T.disjointUnion U)))
    · exact ((comap_push_push _ _ _ _ _).trans (comap_push_push _ _ _ _ _)).trans
        ((comap_push_congr (fun _ => rfl) _).trans ((hinr
          (Manifold.Orientation.preserves_inl T.toExtendedSurface.surface.orientation
            U.toExtendedSurface.surface.orientation) ContMDiff.inl).trans
          (comap_inl_disjointUnion T U)))
    · exact (comap_push_push _ _ _ _ _).trans
        ((comap_push_congr (fun _ => rfl) _).trans ((hinr
          (Manifold.Orientation.preserves_inr T.toExtendedSurface.surface.orientation
            U.toExtendedSurface.surface.orientation) ContMDiff.inr).trans
          (comap_inr_disjointUnion T U)))

/-- The symmetry of disjoint unions. -/
def sumComm : SpinIso (S.disjointUnion T) (T.disjointUnion S) where
  toDiffeomorph := Diffeomorph.sumComm (𝓡 2) S.toExtendedSurface.surface.carrier ∞
    T.toExtendedSurface.surface.carrier
  preserves := Manifold.Orientation.preserves_sumSwap _ _
  preservesLagrangian v := by
    refine (mem_lagrangian_disjointUnion T S _).trans (Iff.trans ?_
      (mem_lagrangian_disjointUnion S T v).symm)
    exact Canon.ExtendedSurface.preservesLagrangian_sumComm S.toExtendedSurface.toOther
      T.toExtendedSurface.toOther v
  comap_spin := by
    refine transport_disjointUnion_ext _ _ ?_ ?_
    · exact (comap_push_push _ _ _ _ _).trans <| (comap_push_congr (fun _ => rfl) _).trans (comap_inr_disjointUnion T S)
    · exact (comap_push_push _ _ _ _ _).trans <| (comap_push_congr (fun _ => rfl) _).trans (comap_inl_disjointUnion T S)

/-- The empty surface is a unit on the right. -/
def sumEmpty : SpinIso (S.disjointUnion ExtendedSpinSurface.empty) S where
  toDiffeomorph := Diffeomorph.sumEmpty (𝓡 2) S.toExtendedSurface.surface.carrier
    (M' := ExtendedSpinSurface.empty.toExtendedSurface.surface.carrier) ∞
  preserves := Manifold.Orientation.preserves_sumEmpty _ _
  preservesLagrangian v := by
    refine Iff.trans ?_ (mem_lagrangian_disjointUnion S ExtendedSpinSurface.empty v).symm
    refine Iff.trans ?_ (and_iff_left ?_).symm
    · exact Iff.rfl
    · rw [Subsingleton.elim (Canon.RealFirstCohomology.map Canon.inrMap v) 0]
      exact zero_mem _
  comap_spin := by
    refine transport_disjointUnion_ext _ _ ?_ ?_
    · refine (comap_push_push _ _ _ _ _).trans ((comap_push_congr (g := id)
        (hg := Manifold.Orientation.Preserves.id _) (cg := contMDiff_id) (fun _ => rfl) _).trans ?_)
      exact (congrArg S.spin.transport.comap (ContinuousMap.ext fun p => push_id _ _ p :
        push _ _ = ContinuousMap.id _)).trans rfl
    · exact PathTransport.ext' fun {a b} γ => isEmptyElim (proj a)

/-- The empty surface is a unit on the left. -/
def emptySum : SpinIso (ExtendedSpinSurface.empty.disjointUnion S) S :=
  (sumComm ExtendedSpinSurface.empty S).trans (sumEmpty S)

end SpinIso

end BordismB.ExtendedSpinSurface

end
