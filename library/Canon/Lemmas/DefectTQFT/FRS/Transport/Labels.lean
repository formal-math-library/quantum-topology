/-
The combinatorics of a pushed network.
-/
import Canon.Lemmas.DefectTQFT.FRS.ArrowReassoc
import Canon.Lemmas.DefectTQFT.FRS.Transport.Drawing

/-!
# Kinds and shapes of a pushed network

The legs, colours and targets of a pushed network are those of the network, at the corresponding
insertions.

## Main results

* `DefectTQFT.FRS.Network.hasShape_push`: shapes.
* `DefectTQFT.FRS.Network.hasTarget_push`: targets.
* `DefectTQFT.FRS.bdryPositive_iff`: the signs of boundary germs.
-/

open CategoryTheory MonoidalCategory MonObj Set
open scoped ContDiff Manifold

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X Y : WorldSheet k A} {f : WorldSheet.Iso X Y}

omit [RightRigidCategory C] in
/-- The germ of a boundary insertion is positive exactly when that of its image is. -/
theorem bdryPositive_iff {D' : Double Y} (b : X.Bdry) :
    IsBoundaryPositive Y.orientation (Y.bdryPt (f.bdryEquiv b)) (Y.bdryVec (f.bdryEquiv b)) ↔
      IsBoundaryPositive X.orientation (X.bdryPt b) (X.bdryVec b) := by
  obtain ⟨c, hc, hv⟩ := f.map_bdryVec b
  have key : ∀ (y : Y.carrier) (w : TangentSpace (𝓡∂ 2) y), f.toDiffeomorph (X.bdryPt b) = y →
      tangentCoord (mfderiv (𝓡∂ 2) (𝓡∂ 2) f.toDiffeomorph (X.bdryPt b) (X.bdryVec b)) =
        c • tangentCoord w →
      (IsBoundaryPositive Y.orientation y w ↔
        IsBoundaryPositive X.orientation (X.bdryPt b) (X.bdryVec b)) := by
    rintro y w rfl h
    have hD := D'.isBoundaryDefining
    rw [← isBoundaryPositive_map_iff f.preserves hD.contMDiff hD.nonneg hD.eq_zero_iff
      hD.mfderiv_ne_zero (X.bdryPt_boundary b),
      show mfderiv (𝓡∂ 2) (𝓡∂ 2) f.toDiffeomorph (X.bdryPt b) (X.bdryVec b) = c • w from h,
      isBoundaryPositive_smul_iff hc]
  exact key _ _ (f.map_bdryPt b) hv

namespace CouponKind

omit [RightRigidCategory C] in
/-- The colours at the bottom of a pushed coupon. -/
theorem bottom_push (κ : CouponKind X) : (κ.push f).bottom = κ.bottom := by
  cases κ with
  | bulkField b => simp only [push, bottom, f.bulkLeft_eq, f.bulkRight_eq]
  | boundaryVertex x =>
    simp only [push, bottom]
    rw [f.segmentLabel_eq x]
    rfl
  | boundaryField b => simp only [push, bottom, f.bdrySource_eq, f.bdryColour_eq]
  | _ => rfl

omit [RightRigidCategory C] in
/-- The colours at the top of a pushed coupon. -/
theorem top_push (κ : CouponKind X) : (κ.push f).top = κ.top := by
  cases κ with
  | boundaryVertex x =>
    simp only [push, top]
    rw [f.segmentLabel_eq x]
    rfl
  | boundaryField b => simp only [push, top, f.bdryTarget_eq]
  | _ => rfl

omit [RightRigidCategory C] in
/-- The morphism of a pushed coupon. -/
theorem morphism_push (κ : CouponKind X) : (κ.push f).morphism = κ.morphism := by
  cases κ with
  | bulkField b =>
    exact arrow_reassoc (f.bulkLeft_eq b) (f.bulkRight_eq b) (f.bulkField_eq b)
  | boundaryVertex x =>
    simp only [push, morphism]
    rw [f.segmentLabel_eq x]
    rfl
  | boundaryField b => exact f.bdryField_eq b
  | _ => rfl

end CouponKind

namespace Network

variable {N : Network X} {F : AmbientMap f}

/-- The kind is pushed. -/
theorem kind_push_iff (c : Fin N.graph.coupons) (κ : CouponKind X) :
    (N.push F).kind c = κ.push f ↔ N.kind c = κ :=
  (CouponKind.push_injective f).eq_iff

/-- A coupon of the pushed network is a boundary coupon when the coupon is. -/
theorem boundaryKind_push_iff (c : Fin N.graph.coupons) :
    ((∃ y, (N.push F).kind c = .boundaryVertex y) ∨
        ∃ b, (N.push F).kind c = .boundaryField b) ↔
      (∃ y, N.kind c = .boundaryVertex y) ∨ ∃ b, N.kind c = .boundaryField b := by
  cases hk : N.kind c <;> simp [Network.push, hk, CouponKind.push]

/-- Ribbons ending at edges. -/
theorem endsAtEdge_push_iff (r : Fin N.graph.ribbons) :
    (N.push F).EndsAtEdge r ↔ N.EndsAtEdge r :=
  exists_congr fun c => and_congr_left fun _ => kind_push_iff (N := N) (F := F) c .edge

/-- Ribbons ending at bulk fields. -/
theorem endsAtBulk_push_iff (p : X.Bulk) (r : Fin N.graph.ribbons) :
    (N.push F).EndsAtBulk (f.bulkEquiv p) r ↔ N.EndsAtBulk p r :=
  exists_congr fun c => and_congr_left fun _ => kind_push_iff (N := N) (F := F) c (.bulkField p)

/-- Module ribbons. -/
theorem endsAsModule_push_iff (r : Fin N.graph.ribbons) :
    (N.push F).EndsAsModule r ↔ N.EndsAsModule r :=
  exists_congr fun c => and_congr_left fun _ => boundaryKind_push_iff (N := N) (F := F) c

/-- Vertical ribbons. -/
theorem isVertical_push_iff (p : X.Bulk) (above : Bool) (r : Fin N.graph.ribbons) :
    (N.push F).IsVertical (f.bulkEquiv p) above r ↔ N.IsVertical p above r :=
  exists_congr fun c => and_congr_left fun _ => kind_push_iff (N := N) (F := F) c (.bulkField p)

/-- Planar ribbons. -/
theorem isPlanar_push_iff (r : Fin N.graph.ribbons) :
    (N.push F).IsPlanar r ↔ N.IsPlanar r := by
  refine ⟨fun h p a hp => h _ a ((isVertical_push_iff p a r).2 hp), fun h p a hp => ?_⟩
  obtain ⟨p, rfl⟩ := f.bulkEquiv.surjective p
  exact h p a ((isVertical_push_iff p a r).1 hp)

/-- The ribbons of boundary insertions. -/
theorem isBoundaryLeg_push_iff (b : X.Bdry) (r : Fin N.graph.ribbons) :
    (N.push F).IsBoundaryLeg (f.bdryEquiv b) r ↔ N.IsBoundaryLeg b r :=
  exists_congr fun c => and_congr_left fun _ => kind_push_iff (N := N) (F := F) c (.boundaryField b)

/-- Pushed coupons have the shapes of their kinds. -/
theorem hasShape_push {c : Fin N.graph.coupons} (h : N.HasShape c) : (N.push F).HasShape c := by
  obtain ⟨bot, top, hl, hb, ht, hm⟩ := h
  exact ⟨bot, top, hl, hb.trans ((N.kind c).bottom_push).symm, ht.trans ((N.kind c).top_push).symm,
    hm.trans ((N.kind c).morphism_push).symm⟩

/-- Pushed targets. -/
theorem hasTarget_push {c : Fin N.graph.coupons} {i : ℕ} {r : Fin N.graph.ribbons}
    (h : N.HasTarget c i r) : (N.push F).HasTarget c i r := by
  have hk' : (N.push F).kind c = (N.kind c).push f := rfl
  cases hk : N.kind c with
  | vertex =>
    simp only [Network.HasTarget, hk', hk, CouponKind.push] at h ⊢
    exact (endsAtEdge_push_iff r).2 h
  | edge =>
    simp only [Network.HasTarget, hk', hk, CouponKind.push] at h ⊢
    exact (endsAtEdge_push_iff r).2 h
  | pair b =>
    rcases i with _ | i
    · simp only [Network.HasTarget, hk', hk, CouponKind.push] at h ⊢
      exact (endsAtBulk_push_iff b r).2 h
    · simp only [Network.HasTarget, hk', hk, CouponKind.push] at h ⊢
      exact (endsAtEdge_push_iff r).2 h
  | bulkField b =>
    simp only [Network.HasTarget, hk', hk, CouponKind.push] at h ⊢
    exact (endsAtEdge_push_iff r).2 h
  | boundaryVertex x =>
    rcases i with _ | _ | i <;> simp only [Network.HasTarget, hk', hk, CouponKind.push] at h ⊢
    · exact (endsAtEdge_push_iff r).2 h
    · exact (endsAsModule_push_iff r).2 h
    · exact (endsAtEdge_push_iff r).2 h
  | boundaryField b =>
    simp only [Network.HasTarget, hk', hk, CouponKind.push] at h ⊢
    exact (endsAsModule_push_iff r).2 h

/-- Pushed kinds occur once. -/
theorem existsUnique_push {κ : CouponKind X} (h : ∃! c, N.kind c = κ) :
    ∃! c, (N.push F).kind c = κ.push f := by
  obtain ⟨c, hc, hu⟩ := h
  exact ⟨c, (kind_push_iff (N := N) (F := F) c κ).2 hc,
    fun d hd => hu d ((kind_push_iff (N := N) (F := F) d κ).1 hd)⟩

end Network

end DefectTQFT.FRS

end
