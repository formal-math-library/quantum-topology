/-
Isomorphisms of spin surfaces.
-/
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.Sum
import Canon.Other.Proofs.Lemmas.TQFT.LinkedBordism.Units

/-!
# Isomorphisms of spin surfaces

An isomorphism of spin surfaces is a diffeomorphism that preserves orientations and Lagrangians and
pulls the spin structure of the target back exactly.

## Main definitions

* `BordismB.ExtendedSpinSurface.SpinIso S T`, with `refl`, `trans`, `symm` and `sumCongr`.
-/

open scoped Manifold ContDiff Topology
open Set Function Module Manifold.OrientedFrameBundle

noncomputable section

namespace Canon.ExtendedSurface

variable {S T U S' T' : ExtendedSurface}

/-- Composites of diffeomorphisms that keep the Lagrangians keep them. -/
theorem preservesLagrangian_trans {φ : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier}
    {ψ : T.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ U.surface.carrier} (hφ : PreservesLagrangian φ)
    (hψ : PreservesLagrangian ψ) : PreservesLagrangian (S := S) (T := U) (φ.trans ψ) := fun v => by
  refine Iff.trans ?_ ((hψ _).trans (hφ v))
  rw [RealFirstCohomology.map_map]
  rfl

/-- Disjoint unions of diffeomorphisms that keep the Lagrangians keep them. -/
theorem preservesLagrangian_sumCongr {φ : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier}
    {ψ : S'.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T'.surface.carrier} (hφ : PreservesLagrangian φ)
    (hψ : PreservesLagrangian ψ) :
    PreservesLagrangian (S := S.disjointUnion S') (T := T.disjointUnion T') (φ.sumCongr ψ) := by
  intro v
  simp only [Submodule.mem_inf, Submodule.mem_comap, RealFirstCohomology.map_map]
  refine and_congr (Iff.trans ?_ (hφ _)) (Iff.trans ?_ (hψ _))
  · rw [RealFirstCohomology.map_map]
    rfl
  · rw [RealFirstCohomology.map_map]
    rfl

end Canon.ExtendedSurface

namespace BordismB.ExtendedSpinSurface

/-- An isomorphism of spin surfaces. -/
structure SpinIso (S T : ExtendedSpinSurface) where
  /-- The diffeomorphism. -/
  toDiffeomorph : S.toExtendedSurface.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
    T.toExtendedSurface.surface.carrier
  preserves : S.toExtendedSurface.surface.orientation.Preserves
    T.toExtendedSurface.surface.orientation toDiffeomorph
  preservesLagrangian : Canon.ExtendedSurface.PreservesLagrangian
    (S := S.toExtendedSurface.toOther) (T := T.toExtendedSurface.toOther) toDiffeomorph
  comap_spin : T.spin.transport.comap
    (push preserves (toDiffeomorph.contMDiff.of_le (by simp))) = S.spin.transport

namespace SpinIso

variable {S T U S' T' : ExtendedSpinSurface}

/-- Two isomorphisms with one underlying map are equal. -/
@[ext]
theorem ext {g h : SpinIso S T} (e : ∀ x, g.toDiffeomorph x = h.toDiffeomorph x) : g = h := by
  obtain ⟨φ, _, _, _⟩ := g
  obtain ⟨ψ, _, _, _⟩ := h
  obtain rfl : φ = ψ := Diffeomorph.ext e
  rfl

theorem contMDiff (g : SpinIso S T) : ContMDiff (𝓡 2) (𝓡 2) 1 g.toDiffeomorph :=
  g.toDiffeomorph.contMDiff.of_le (by simp)

/-- The orientations of the other part of the library are preserved. -/
theorem isOrientationPreserving (g : SpinIso S T) :
    Canon.IsOrientationPreserving S.toExtendedSurface.toOther.surface.orientation
      T.toExtendedSurface.toOther.surface.orientation g.toDiffeomorph :=
  (Manifold.Orientation.preserves_toOther_iff _ _ _).2 g.preserves

/-- The identity. -/
def refl (S : ExtendedSpinSurface) : SpinIso S S where
  toDiffeomorph := Diffeomorph.refl _ _ _
  preserves := Manifold.Orientation.Preserves.id _
  preservesLagrangian := Canon.LinkedBordism.preservesLagrangian_refl _
  comap_spin := by
    exact (congrArg S.spin.transport.comap (ContinuousMap.ext fun p => push_id _ _ p :
      push (o' := S.toExtendedSurface.surface.orientation)
        (Manifold.Orientation.Preserves.id S.toExtendedSurface.surface.orientation) contMDiff_id =
          ContinuousMap.id _)).trans rfl

@[simp]
theorem refl_apply (S : ExtendedSpinSurface) (x : S.toExtendedSurface.surface.carrier) :
    (refl S).toDiffeomorph x = x :=
  rfl

/-- The composite. -/
def trans (g : SpinIso S T) (h : SpinIso T U) : SpinIso S U where
  toDiffeomorph := g.toDiffeomorph.trans h.toDiffeomorph
  preserves := h.preserves.comp g.preserves (h.toDiffeomorph.mdifferentiable (by simp))
    (g.toDiffeomorph.mdifferentiable (by simp))
  preservesLagrangian :=
    Canon.ExtendedSurface.preservesLagrangian_trans (S := S.toExtendedSurface.toOther)
      (T := T.toExtendedSurface.toOther) (U := U.toExtendedSurface.toOther)
      (φ := g.toDiffeomorph) (ψ := h.toDiffeomorph) g.preservesLagrangian h.preservesLagrangian
  comap_spin := by
    refine Eq.trans ?_ g.comap_spin
    rw [← h.comap_spin, ← PathTransport.comap_comp]
    exact congrArg _ (ContinuousMap.ext fun p =>
      (push_push g.preserves h.preserves _ g.contMDiff h.contMDiff p).symm)

@[simp]
theorem trans_apply (g : SpinIso S T) (h : SpinIso T U)
    (x : S.toExtendedSurface.surface.carrier) :
    (g.trans h).toDiffeomorph x = h.toDiffeomorph (g.toDiffeomorph x) :=
  rfl

/-- The inverse. -/
def symm (g : SpinIso S T) : SpinIso T S where
  toDiffeomorph := g.toDiffeomorph.symm
  preserves := g.preserves.of_inverse g.toDiffeomorph.apply_symm_apply
    (g.toDiffeomorph.mdifferentiable (by simp)) (g.toDiffeomorph.symm.mdifferentiable (by simp))
  preservesLagrangian := g.preservesLagrangian.symm
  comap_spin := by
    have hs := g.preserves.of_inverse g.toDiffeomorph.apply_symm_apply
      (g.toDiffeomorph.mdifferentiable (by simp)) (g.toDiffeomorph.symm.mdifferentiable (by simp))
    rw [← g.comap_spin, ← PathTransport.comap_comp]
    refine Eq.trans (congrArg _ (ContinuousMap.ext fun p => ?_))
      (show T.spin.transport.comap (ContinuousMap.id _) = T.spin.transport from rfl)
    refine (push_push hs g.preserves (g.preserves.comp hs
      (g.toDiffeomorph.mdifferentiable (by simp)) (g.toDiffeomorph.symm.mdifferentiable (by simp)))
      (g.toDiffeomorph.symm.contMDiff.of_le (by simp)) g.contMDiff p).trans ?_
    refine (isImageFrame_push _ _ p).eq ⟨(g.toDiffeomorph.apply_symm_apply _).symm, fun i => ?_⟩
    rw [show (g.toDiffeomorph ∘ g.toDiffeomorph.symm : T.toExtendedSurface.surface.carrier → _) = id
      from funext g.toDiffeomorph.apply_symm_apply, tangentMap_id]
    rfl

@[simp]
theorem symm_apply (g : SpinIso S T) (x : T.toExtendedSurface.surface.carrier) :
    g.symm.toDiffeomorph x = g.toDiffeomorph.symm x :=
  rfl

theorem trans_symm (g : SpinIso S T) : g.trans g.symm = refl S :=
  ext fun x => g.toDiffeomorph.symm_apply_apply x

theorem symm_trans (g : SpinIso S T) : g.symm.trans g = refl T :=
  ext fun x => g.toDiffeomorph.apply_symm_apply x

theorem preservesLagrangian_sumCongr (g : SpinIso S T) (h : SpinIso S' T') :
    Canon.ExtendedSurface.PreservesLagrangian (S := (S.disjointUnion S').toExtendedSurface.toOther)
      (T := (T.disjointUnion T').toExtendedSurface.toOther)
      (g.toDiffeomorph.sumCongr h.toDiffeomorph) := fun v => by
  show _ ∈ (T.toExtendedSurface.sum T'.toExtendedSurface).toOther.lagrangian ↔
    _ ∈ (S.toExtendedSurface.sum S'.toExtendedSurface).toOther.lagrangian
  rw [show (T.toExtendedSurface.sum T'.toExtendedSurface).toOther.lagrangian =
      (T.toExtendedSurface.toOther.disjointUnion T'.toExtendedSurface.toOther).lagrangian from
      ExtendedSurface.map_sumLagrangian _ _,
    show (S.toExtendedSurface.sum S'.toExtendedSurface).toOther.lagrangian =
      (S.toExtendedSurface.toOther.disjointUnion S'.toExtendedSurface.toOther).lagrangian from
      ExtendedSurface.map_sumLagrangian _ _]
  exact Canon.ExtendedSurface.preservesLagrangian_sumCongr (S := S.toExtendedSurface.toOther)
    (T := T.toExtendedSurface.toOther) (S' := S'.toExtendedSurface.toOther)
    (T' := T'.toExtendedSurface.toOther) (φ := g.toDiffeomorph) (ψ := h.toDiffeomorph)
    g.preservesLagrangian h.preservesLagrangian v

/-- The disjoint union of two isomorphisms. -/
def sumCongr (g : SpinIso S T) (h : SpinIso S' T') :
    SpinIso (S.disjointUnion S') (T.disjointUnion T') where
  toDiffeomorph := g.toDiffeomorph.sumCongr h.toDiffeomorph
  preserves := g.preserves.sumMap h.preserves
  preservesLagrangian := preservesLagrangian_sumCongr g h
  comap_spin := by
    refine transport_disjointUnion_ext S S' ?_ ?_
    · refine Eq.trans ?_ g.comap_spin
      rw [← comap_inl_disjointUnion T T']
      refine Canon.SpinLinkedBordism.comap_frames_sum _ _ _ _ fun p => ?_
      exact (push_push g.preserves
        (Manifold.Orientation.preserves_inl T.toExtendedSurface.surface.orientation
          T'.toExtendedSurface.surface.orientation) _ g.contMDiff ContMDiff.inl p).trans
        (push_push (Manifold.Orientation.preserves_inl S.toExtendedSurface.surface.orientation
            S'.toExtendedSurface.surface.orientation) (g.preserves.sumMap h.preserves)
          ((Manifold.Orientation.preserves_inl T.toExtendedSurface.surface.orientation
            T'.toExtendedSurface.surface.orientation).comp g.preserves
            ((ContMDiff.inl (n := 1)).mdifferentiable one_ne_zero)
            (g.contMDiff.mdifferentiable one_ne_zero))
          ContMDiff.inl (g.contMDiff.sumMap h.contMDiff) p).symm
    · refine Eq.trans ?_ h.comap_spin
      rw [← comap_inr_disjointUnion T T']
      refine Canon.SpinLinkedBordism.comap_frames_sum _ _ _ _ fun p => ?_
      exact (push_push h.preserves
        (Manifold.Orientation.preserves_inr T.toExtendedSurface.surface.orientation
          T'.toExtendedSurface.surface.orientation) _ h.contMDiff ContMDiff.inr p).trans
        (push_push (Manifold.Orientation.preserves_inr S.toExtendedSurface.surface.orientation
            S'.toExtendedSurface.surface.orientation) (g.preserves.sumMap h.preserves)
          ((Manifold.Orientation.preserves_inr T.toExtendedSurface.surface.orientation
            T'.toExtendedSurface.surface.orientation).comp h.preserves
            ((ContMDiff.inr (n := 1)).mdifferentiable one_ne_zero)
            (h.contMDiff.mdifferentiable one_ne_zero))
          ContMDiff.inr (g.contMDiff.sumMap h.contMDiff) p).symm

end SpinIso

end BordismB.ExtendedSpinSurface

end
