/-
A lifted piece with a side of finite index gives an end of finite index of the cut manifold.
-/
import Canon.Bridge.Proofs.Manifold3.Lifted.Faces
import Canon.Bridge.Proofs.Manifold3.Lifted.SimplyConnected
import Canon.Bridge.Proofs.TorusTheorem.Homology.Deck
import Mathlib.GroupTheory.Index

/-!
# Lifted sides of finite index

Let a manifold be cut along a surface.  The stabiliser of a lifted piece contains the
group of the cut manifold, and the stabiliser of a lifted surface beside the piece is the group of
a copy of the surface.  So if the second has finite index in the first, the copy has a group of
finite index in the cut manifold.  With no pattern at the top of a hierarchy this turns the absence
of product pieces into a statement about the ends of the cut manifold.

## Main results

* `Manifold3.IsSplitting.exists_finiteIndex_side`

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set Topology Filter TopManifold MulAction Function
open scoped Pointwise
open Path.Homotopic.Quotient renaming mk → qmk

universe u

namespace Manifold3.IsSplitting

variable {X X' : Type} {W : Type u} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace W]
  {q : X' → X} {p : W → X} {A B : Set X'} {C : Canon.TwoSidedCut X}
  [LocallyPathConnectedSpace W] [T2Space X]

/-- A component of the cover over the complement of the surface is the set of a piece. -/
theorem connectedComponentIn_compl_eq_pieceSet (hp : Canon.IsUniversalCover p) (w₀ : W) {v : W}
    (hv : p v ∈ C.surfaceᶜ) :
    connectedComponentIn (p ⁻¹' C.surfaceᶜ) v =
      hp.pieceSet w₀ (hp.pieceAt w₀ C.surfaceᶜ v hv) := by
  set K := connectedComponentIn (p ⁻¹' C.surfaceᶜ) v
  refine Subset.antisymm (fun z hz => ?_)
    ((hp.isPathConnected_pieceSet w₀ _).isConnected.isPreconnected.subset_connectedComponentIn
      ⟨hv, rfl⟩ fun z hz => hz.1)
  have hK : PreconnectedSpace K :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_connectedComponentIn
  have hKO : K ⊆ p ⁻¹' C.surfaceᶜ := connectedComponentIn_subset _ _
  refine ⟨hKO hz, IsLocallyConstant.apply_eq_of_preconnectedSpace
    (f := fun y : K => hp.pieceAt w₀ C.surfaceᶜ y.1 (hKO y.2))
    ((IsLocallyConstant.iff_eventually_eq _).2 fun y => ?_) ⟨z, hz⟩
    ⟨v, mem_connectedComponentIn hv⟩⟩
  exact (continuous_subtype_val.continuousAt.eventually
    (hp.eventually_pieceAt_eq w₀ C.isCompact.isClosed.isOpen_compl (hKO y.2))).mono
      fun _ ⟨_, h⟩ => h

variable [PathConnectedSpace X] [LocallyPathConnectedSpace X] [CompactSpace X']

/-- **A side of finite index.**  If the stabiliser of a lifted surface has finite index in that of
a lifted piece beside it, one copy of the surface has a group of finite index in the cut
manifold. -/
theorem exists_finiteIndex_side (hq : IsSplitting q C.surface A B) (hp : Canon.IsUniversalCover p)
    (hX' : IsTopologicalManifold 3 X') (hX : IsTopologicalManifold 3 X)
    (hS : IsTopologicalManifold 2 C.surface)
    (hb : ∀ s : C.surface, (connectedComponent s ∩ boundary 2 C.surface).Nonempty)
    (hinj : Canon.IsPi1Injective C.surface) {e v : W} (hv : p v ∉ C.surface)
    (hmeet : (closure (connectedComponentIn (p ⁻¹' C.surfaceᶜ) v) ∩
      connectedComponentIn (p ⁻¹' C.surface) e).Nonempty)
    (hrel : (stabilizer (Canon.deckTransformations p)
        (connectedComponentIn (p ⁻¹' C.surface) e)).relIndex
      (stabilizer (Canon.deckTransformations p)
        (connectedComponentIn (p ⁻¹' C.surfaceᶜ) v)) ≠ 0) :
    ∃ (S' : Set X') (_ : S' = A ∨ S' = B) (a : S'), (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(S', X')) a).range.FiniteIndex := by
  have := hp.simplyConnectedSpace
  obtain ⟨w, hwv, hwe⟩ := hmeet
  rw [connectedComponentIn_eq hwe] at hrel
  have hwS : p w ∈ C.surface := connectedComponentIn_subset (p ⁻¹' C.surface) e hwe
  set v₀ := hp.pieceAt w C.surfaceᶜ v hv with hv₀
  have hcomp := connectedComponentIn_compl_eq_pieceSet (C := C) hp w hv
  obtain ⟨z, hz, hzw⟩ := (hq.image_vertex_preimage hp w hX' v₀).ge
    ((C.isClosed_region hp w v₀).closure_subset_iff.2 (hcomp.le.trans subset_union_left) hwv)
  have hqa : q z.1.1 = p w := z.2.trans (congrArg p hzw)
  obtain ⟨S', hS', ha, himg, hio, hcl⟩ : ∃ S', (S' = A ∨ S' = B) ∧ z.1.1 ∈ S' ∧
      q '' S' = C.surface ∧ InjOn q S' ∧ IsClosed S' :=
    (hq.preimage_eq.le (show q z.1.1 ∈ C.surface from hqa ▸ hwS)).elim
      (fun h => ⟨A, .inl rfl, h, hq.image_left, hq.injOn_left, hq.isClosed_left⟩)
      fun h => ⟨B, .inr rfl, h, hq.image_right, hq.injOn_right, hq.isClosed_right⟩
  set a : S' := ⟨z.1.1, ha⟩
  set incl : C(S', X') := ⟨Subtype.val, continuous_subtype_val⟩
  refine ⟨S', hS', a, ?_⟩
  -- the group of the cut manifold in the deck group
  set Φ := TorusTheorem.deckLoopEquiv hp w
  set φ := FundamentalGroup.mapOfEq (⟨q, hq.continuous⟩ : C(X', X)) hqa
  set ψ := Φ.symm.toMonoidHom.comp φ with hψ
  have hψinj : Injective ψ := Φ.symm.injective.comp fun g g' h => by
    simp only [φ, FundamentalGroup.mapOfEq_apply] at h
    exact hq.injective_map hp hX' hX hS hb hinj _
      (by
        have h2 := congrArg (fun r : Path.Homotopic.Quotient (p w) (p w) => r.cast hqa hqa) h
        simp only [Path.Homotopic.Quotient.cast_cast, Path.Homotopic.Quotient.cast_rfl_rfl] at h2
        exact h2)
  -- a loop and a lift of it give a deck transformation
  have key : ∀ (l : Path z.1.1 z.1.1) (δ : Canon.deckTransformations p) (Γ : Path w (δ • w)),
      (∀ t, p (Γ t) = q (l t)) → ψ (qmk l) = δ⁻¹ := by
    intro l δ Γ hΓ
    refine (MulEquiv.symm_apply_eq Φ).2 ?_
    rw [map_inv, TorusTheorem.deckLoopEquiv_apply, Canon.IsUniversalCover.deckLoop, inv_inv,
      hp.pathClass_eq Γ, FundamentalGroup.mapOfEq_apply, ← Path.Homotopic.Quotient.mk_map,
      ← Path.Homotopic.Quotient.mk_cast, ← Path.Homotopic.Quotient.mk_cast]
    exact congrArg qmk (Path.ext (funext fun t => (hΓ t).symm))
  -- the stabiliser of the lifted piece contains it
  have hP : ψ.range ≤ stabilizer (Canon.deckTransformations p)
      (connectedComponentIn (p ⁻¹' C.surfaceᶜ) v) := by
    rintro _ ⟨g, rfl⟩
    induction g using Path.Homotopic.Quotient.ind with | mk l => ?_
    obtain ⟨z', Γ, hz', hΓ⟩ := hq.exists_lift_path hp (z := z) l
    obtain ⟨δ, hδ, hδv⟩ := hq.exists_deck_of_fst_eq hp w hX' (z := z) (z' := z')
      ((hq.isLocallyConstant_vertex hp w hX').apply_eq_of_isPreconnected
        (isPreconnected_range Γ.continuous) ⟨1, Γ.target⟩ ⟨0, Γ.source⟩) hz'
    have hsnd : Continuous fun y : LiftedCut q p => y.1.2 := by fun_prop
    have hend : δ • w = z'.1.2 := by rw [← hδ]; exact congrArg (δ • ·) hzw.symm
    rw [key l δ ((Γ.map hsnd).cast hzw.symm hend) fun t =>
      (Γ t).2.symm.trans (congrArg q (hΓ t))]
    refine inv_mem ((mem_stabilizer_iff).2 ?_)
    rw [hz] at hδv
    have hδS : p (δ • v) ∈ C.surfaceᶜ := (δ.2 v).symm ▸ hv
    have hmem : δ • v ∈ connectedComponentIn (p ⁻¹' C.surfaceᶜ) v := by
      rw [hcomp]
      exact ⟨hδS, (hp.pieceAt_deck w δ v hv hδS).trans hδv⟩
    have himO : (δ • ·) '' (p ⁻¹' C.surfaceᶜ) = p ⁻¹' C.surfaceᶜ := by
      ext y
      refine ⟨?_, fun hy => ⟨δ⁻¹ • y, ?_, smul_inv_smul δ y⟩⟩
      · rintro ⟨y, hy, rfl⟩
        show p (δ • y) ∈ C.surfaceᶜ
        rw [show p (δ • y) = p y from δ.2 y]
        exact hy
      · show p (δ⁻¹ • y) ∈ C.surfaceᶜ
        rw [show p (δ⁻¹ • y) = p y from (δ⁻¹).2 y]
        exact hy
    calc δ • connectedComponentIn (p ⁻¹' C.surfaceᶜ) v
        = δ.1 '' connectedComponentIn (p ⁻¹' C.surfaceᶜ) v := rfl
      _ = connectedComponentIn (δ.1 '' (p ⁻¹' C.surfaceᶜ)) (δ • v) :=
          δ.1.image_connectedComponentIn hv
      _ = _ := by
          rw [show δ.1 '' (p ⁻¹' C.surfaceᶜ) = p ⁻¹' C.surfaceᶜ from himO]
          exact (connectedComponentIn_eq hmem).symm
  -- the stabiliser of the lifted surface lies in the group of the copy
  have hE : (stabilizer (Canon.deckTransformations p)
      (connectedComponentIn (p ⁻¹' C.surface) w)).comap ψ ≤
      (FundamentalGroup.map incl a).range := by
    intro x hx
    have hwK : w ∈ connectedComponentIn (p ⁻¹' C.surface) w := mem_connectedComponentIn hwS
    set δ := (ψ x)⁻¹ with hδdef
    have hδ : δ • w ∈ connectedComponentIn (p ⁻¹' C.surface) w := by
      have := smul_mem_smul_set (a := δ) hwK
      rwa [mem_stabilizer_iff.1 (inv_mem hx)] at this
    obtain ⟨h₁, h₂⟩ := C.subset_pieceSet_of_isPreconnected hp w
      isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _)
      ⟨w, hwK, hwS, rfl⟩ hδ
    obtain ⟨Γ, hΓ⟩ := (hp.pieceAt_eq_iff w hwS h₁).1 h₂.symm
    have : CompactSpace S' := isCompact_iff_compactSpace.1 hcl.isCompact
    let f : S' → C.surface := fun y => ⟨q y, himg.le (mem_image_of_mem q y.2)⟩
    have hf : Bijective f := ⟨fun y y' h => Subtype.ext (hio y.2 y'.2 (congrArg Subtype.val h)),
      fun s => by
        obtain ⟨y, hy, hys⟩ := himg.ge s.2
        exact ⟨⟨y, hy⟩, Subtype.ext hys⟩⟩
    have hfc : Continuous f := (hq.continuous.comp continuous_subtype_val).subtype_mk _
    let F := hfc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf)
    have hend : ∀ (y : W) (hy : p y ∈ C.surface), p y = p w → F.symm ⟨p y, hy⟩ = a := by
      intro y hy h
      rw [F.symm_apply_eq]
      exact Subtype.ext (h.trans hqa.symm)
    have hc : Continuous fun t => F.symm ⟨p (Γ t), hΓ t⟩ :=
      F.symm.continuous.comp ((hp.isCoveringMap.continuous.comp Γ.continuous).subtype_mk _)
    let l : Path a a := ⟨⟨_, hc⟩, hend _ (hΓ 0) (congrArg p Γ.source),
      hend _ (hΓ 1) ((congrArg p Γ.target).trans (δ.2 w))⟩
    refine ⟨qmk l, hψinj ?_⟩
    rw [show FundamentalGroup.map incl a (qmk l) = qmk (l.map incl.continuous) from rfl,
      key (l.map incl.continuous) δ Γ fun t => (congrArg Subtype.val
        (F.apply_symm_apply ⟨p (Γ t), hΓ t⟩)).symm, hδdef, inv_inv]
  refine ⟨fun h0 => hrel (Subgroup.relIndex_eq_zero_of_le_right hP ?_)⟩
  rw [← Subgroup.index_comap]
  exact Nat.eq_zero_of_zero_dvd (h0 ▸ Subgroup.index_dvd_of_le hE)

end Manifold3.IsSplitting

end
