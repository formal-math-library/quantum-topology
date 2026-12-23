/-
Models over space of connected cobordisms cut along a sphere.
-/
import Canon.Bridge.Proofs.CGP.State.Value.ExistsModel
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.Components
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.SelfJoined
import Canon.Lemmas.CGP.UnitBall.Ball

/-!
# Models of cuts along one sphere

All cuts of a connected closed cobordism along one sphere are read in the same manifolds over
space, the cobordism in one and the cuts in one or in two, with the same charts of the two balls
and the same maps of the exteriors.  The second ball is read in turned coordinates.

## Main results

* `DGGPR.SphereSum.exists_selfJoined_model`: the balls in one component.
* `DGGPR.SphereSum.exists_joined_model`: the balls in two components.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set Filter Function TopologicalSpace
  Metric
open CGP.UnitBall (preserves_coords3)

noncomputable section

universe v u

namespace DGGPR.SphereSum

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The square of the distance from the origin of a point in coordinates is that of its norm. -/
theorem sqRadius_coords3 (v : E3) : sqRadius (Knot.coords3 v) = ‖v‖ ^ 2 := by
  simp [sqRadius, Knot.coords3_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]

/-- In coordinates the round balls correspond. -/
theorem image_coords3_closedBall {r : ℝ} (hr : 0 ≤ r) :
    Knot.coords3 '' closedBall (0 : E3) r = spaceBall r := by
  ext p
  constructor
  · rintro ⟨v, hv, rfl⟩
    show sqRadius (Knot.coords3 v) ≤ r ^ 2
    rw [sqRadius_coords3]
    have := mem_closedBall_zero_iff.1 hv
    nlinarith [norm_nonneg v]
  · intro hp
    refine ⟨Skein.ofCoords3 p, mem_closedBall_zero_iff.2 ?_, Skein.coords3_ofCoords3 p⟩
    have h : sqRadius (Knot.coords3 (Skein.ofCoords3 p)) ≤ r ^ 2 := by
      rw [Skein.coords3_ofCoords3]; exact hp
    rw [sqRadius_coords3] at h
    nlinarith [norm_nonneg (Skein.ofCoords3 p)]

/-- In coordinates the collars correspond. -/
theorem coords3_mem_cutShell_iff {v : E3} :
    Knot.coords3 v ∈ cutShell ↔ v ∈ Canon.collarShell := by
  show sqRadius (Knot.coords3 v) ∈ Ioo (1 : ℝ) 16 ↔ 1 < ‖v‖ ∧ ‖v‖ < 4
  rw [sqRadius_coords3, mem_Ioo]
  have := norm_nonneg v
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> nlinarith

/-- The quarter turn of space about the first axis. -/
private def quarterTurn : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    ((-((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))).prod
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))

/-- The coordinates in which the second ball is read, the half turn about the first axis of those
of space: they carry the turn of space, whose mirror is in the last coordinate, to that of
Euclidean space, whose mirror is in the middle one. -/
def turnedCoords (v : E3) : ℝ × ℝ × ℝ :=
  (v 0, -v 1, -v 2)

private theorem turnedCoords_eq (v : E3) :
    turnedCoords v = quarterTurn (quarterTurn (Knot.coords3 v)) := by
  simp [turnedCoords, quarterTurn, Knot.coords3_apply]

/-- The turned coordinates keep the square of the distance from the origin. -/
theorem sqRadius_turnedCoords (v : E3) : sqRadius (turnedCoords v) = ‖v‖ ^ 2 := by
  simp [sqRadius, turnedCoords, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]

/-- In the coordinates of the two balls the turns correspond. -/
theorem turnedCoords_sphereTurn (v : E3) :
    turnedCoords (Canon.sphereTurn v) = sphereTurn (Knot.coords3 v) := by
  show _ = (4 / sqRadius (Knot.coords3 v)) • _
  rw [sqRadius_coords3]
  simp [Canon.sphereTurn, turnedCoords, Knot.coords3_apply, Canon.ModifiedStrand.mirror_apply_o]

/-- The turned coordinates are injective. -/
theorem turnedCoords_injective : Function.Injective turnedCoords := fun a b h =>
  Knot.coords3_injective (by
    simp only [turnedCoords, Prod.mk.injEq, neg_inj] at h
    simp [Knot.coords3_apply, h])

/-- In turned coordinates the round balls correspond. -/
theorem image_turnedCoords_closedBall {r : ℝ} (hr : 0 ≤ r) :
    turnedCoords '' closedBall (0 : E3) r = spaceBall r := by
  have hsurj : ∀ p : ℝ × ℝ × ℝ, turnedCoords (Skein.ofCoords3 (p.1, -p.2.1, -p.2.2)) = p :=
    fun p => by simp [turnedCoords, Skein.ofCoords3_apply]
  ext p
  constructor
  · rintro ⟨v, hv, rfl⟩
    show sqRadius (turnedCoords v) ≤ r ^ 2
    rw [sqRadius_turnedCoords]
    have := mem_closedBall_zero_iff.1 hv
    nlinarith [norm_nonneg v]
  · intro hp
    refine ⟨_, mem_closedBall_zero_iff.2 ?_, hsurj p⟩
    have h : sqRadius (turnedCoords (Skein.ofCoords3 (p.1, -p.2.1, -p.2.2))) ≤ r ^ 2 := by
      rw [hsurj]; exact hp
    rw [sqRadius_turnedCoords] at h
    nlinarith [norm_nonneg (Skein.ofCoords3 (p.1, -p.2.1, -p.2.2))]

/-- The coordinates of space are a local diffeomorphism. -/
private theorem isLocalDiffeomorph_coords3 :
    IsLocalDiffeomorph (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ Knot.coords3 :=
  (ContinuousLinearEquiv.equivOfInverse Knot.coords3 Skein.ofCoords3 Skein.ofCoords3_coords3
    Skein.coords3_ofCoords3).toDiffeomorph.isLocalDiffeomorph

/-- The turned coordinates are a positive local diffeomorphism. -/
private theorem isPositive_turnedCoords :
    IsLocalDiffeomorph (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ turnedCoords ∧
      (Manifold.Orientation.euclidean 3).Preserves
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) turnedCoords := by
  have hinv : ∀ p, quarterTurn (quarterTurn (quarterTurn (quarterTurn p))) = p := fun p => by
    simp [quarterTurn]
  let Q : (ℝ × ℝ × ℝ) ≃L[ℝ] ℝ × ℝ × ℝ := ContinuousLinearEquiv.equivOfInverse quarterTurn
    (quarterTurn.comp (quarterTurn.comp quarterTurn)) hinv hinv
  have he : turnedCoords = quarterTurn ∘ quarterTurn ∘ Knot.coords3 := funext turnedCoords_eq
  have hdet : 0 < (quarterTurn.comp quarterTurn).det := by
    show 0 < LinearMap.det (quarterTurn.toLinearMap ∘ₗ quarterTurn.toLinearMap)
    rw [LinearMap.det_comp]
    exact mul_self_pos.2 Q.toLinearEquiv.isUnit_det'.ne_zero
  rw [he]
  refine ⟨fun v => (isLocalDiffeomorph_coords3 v).comp _ _
    ((Q.trans Q).toDiffeomorph.isLocalDiffeomorph _), fun v => ?_⟩
  show Manifold.Orientation.PreservesAt _ _ (⇑(quarterTurn.comp quarterTurn) ∘ Knot.coords3) v
  exact (Manifold.Orientation.preservesAt_ofModel_of_det_pos _
      (by rw [ContinuousLinearMap.fderiv]; exact hdet)).comp (preserves_coords3 v)
    (((quarterTurn.comp quarterTurn).contMDiff (n := ∞)).mdifferentiableAt (by simp))
    ((isLocalDiffeomorph_coords3 v).mdifferentiableAt (by simp))

variable {X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
    DecoratedSurface.empty}

/-- A connected closed cobordism has a model over space. -/
theorem exists_model (W : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
    DecoratedSurface.empty) [ConnectedSpace W.toBordismB.carrier] :
    ∃ (M : ClosedOrientedManifold 3) (_ : ConnectedSpace M.carrier)
      (f : W.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡 3⟯ M.carrier),
      W.toBordismB.orientation.Preserves M.orientation f := by
  obtain ⟨M, hM, f₀, hf₀⟩ := W.toBordismB.exists_partModel ⊤ isClosed_univ
    isConnected_univ
  let u : (⊤ : Opens W.toBordismB.carrier) ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W.toBordismB.carrier :=
    IsLocalDiffeomorph.diffeomorphOfBijective
      (Manifold.isLocalDiffeomorph_subtype_val (⊤ : Opens W.toBordismB.carrier))
      ⟨Subtype.val_injective, fun x => ⟨⟨x, trivial⟩, rfl⟩⟩
  have hu : (W.toBordismB.orientation.restrictOpens ⊤).Preserves W.toBordismB.orientation u :=
    W.toBordismB.orientation.restrictOpens_preserves ⊤
  exact ⟨M, hM, u.symm.trans f₀, hu.diffeomorph_symm.diffeomorph_trans hf₀⟩

variable {X' : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
    DecoratedSurface.empty}
  {e : X'.toBordismB.carrier → X.toBordismB.carrier}
  {φ φ' : ℝ × ℝ × ℝ → X'.toBordismB.carrier} {F F' : Figure C}
  {Y M : ClosedOrientedManifold 3} {κ : Y.carrier → X'.toBordismB.carrier}

/-- A chart in a part of the cut is a chart of its model. -/
private theorem exists_chart (hκ : IsLocalDiffeomorph (𝓡 3) (𝓡∂ (2 + 1)) ∞ κ)
    (hinj : Function.Injective κ) (hor : Y.orientation.Preserves X'.toBordismB.orientation κ)
    {χ : ℝ × ℝ × ℝ → X'.toBordismB.carrier} (hχ : IsSpaceChart X'.toBordismB.orientation χ)
    {co : E3 → ℝ × ℝ × ℝ} (hco : IsLocalDiffeomorph (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ co ∧
      (Manifold.Orientation.euclidean 3).Preserves
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) co)
    (hci : Function.Injective co) (hr : range χ ⊆ range κ) :
    ∃ ψ : E3 → Y.carrier, (∀ v, κ (ψ v) = χ (co v)) ∧
      IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ ψ ∧ Function.Injective ψ ∧
      Canon.IsOrientationPreserving (Canon.standardOrientation 3) Y.toOther.orientation ψ := by
  choose ψ hψ using fun v : E3 => hr (mem_range_self (co v))
  have he : κ ∘ ψ = χ ∘ co := funext hψ
  have hl : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ ψ := fun v =>
    Manifold.isLocalDiffeomorphAt_of_comp_left hinj (hκ _) (by
      rw [he]
      exact (hco.1 v).comp _ _ (hχ.isLocalDiffeomorph _))
  refine ⟨ψ, hψ, hl, fun a b hab => hci (hχ.injective (by
    rw [← hψ, ← hψ, hab])), ?_⟩
  rw [← Manifold.Orientation.toOther_euclidean]
  refine (Manifold.Orientation.preserves_toOther_iff _ _ _).2 fun v => ?_
  refine (hor _).of_comp_left ?_ ((hκ _).mdifferentiableAt (by simp))
    ((hl v).mdifferentiableAt (by simp))
  rw [he]
  exact (hχ.preserves _).comp (hco.2 v)
    ((hχ.isLocalDiffeomorph _).mdifferentiableAt (by simp))
    ((hco.1 v).mdifferentiableAt (by simp))

/-- The map of the exterior of a cut, read in models. -/
private theorem exterior_model (h : X.IsSphereCut X' e φ φ' F F')
    (hκ : IsLocalDiffeomorph (𝓡 3) (𝓡∂ (2 + 1)) ∞ κ)
    (hor : Y.orientation.Preserves X'.toBordismB.orientation κ)
    (f : X.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡 3⟯ M.carrier)
    (hf : X.toBordismB.orientation.Preserves M.orientation f) {B : Set Y.carrier}
    (hB : ∀ y ∉ B, κ y ∉ φ '' spaceBall 1 ∪ φ' '' spaceBall 1) :
    IsExteriorEmbedding M.toOther Y.toOther B (f ∘ e ∘ κ) := by
  have hl : ∀ y ∉ B, IsLocalDiffeomorphAt (𝓡 3) (𝓡∂ (2 + 1)) ∞ (e ∘ κ) y := fun y hy =>
    (hκ y).comp _ _ (h.exterior.isLocalDiffeomorphAt _ (hB y hy))
  refine ⟨fun y hy => (hl y hy).comp _ _ (f.isLocalDiffeomorph _), fun y hy => ?_⟩
  refine (Manifold.Orientation.preservesAt_iff_other _ _ _ _).1 ((hf _).comp ?_
    (f.mdifferentiable (by simp) _) ((hl y hy).mdifferentiableAt (by simp)))
  exact (h.exterior.preservesAt _ (hB y hy)).comp (hor y)
    ((h.exterior.isLocalDiffeomorphAt _ (hB y hy)).mdifferentiableAt (by simp))
    ((hκ y).mdifferentiableAt (by simp))

/-- In a model the images of the balls are the models of their images. -/
private theorem image_ball {χ : ℝ × ℝ × ℝ → X'.toBordismB.carrier} {ψ : E3 → Y.carrier}
    {co : E3 → ℝ × ℝ × ℝ} (hψ : ∀ v, κ (ψ v) = χ (co v)) {r : ℝ}
    (hco : co '' closedBall 0 r = spaceBall r) :
    κ '' (ψ '' closedBall 0 r) = χ '' spaceBall r := by
  simp only [← hco, image_image, hψ]

variable {K : Type*} {X' : K → DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
    DecoratedSurface.empty}
  {e : ∀ a, (X' a).toBordismB.carrier → X.toBordismB.carrier}
  {φ φ' : ∀ a, ℝ × ℝ × ℝ → (X' a).toBordismB.carrier} {F F' : K → Figure C}
  {ι : ℝ × ℝ × ℝ → X.toBordismB.carrier}

/-- **Cuts with the balls in one component** of a connected cobordism along one sphere have one
model, which glues along the two balls to the model of the cobordism. -/
theorem exists_selfJoined_model [ConnectedSpace X.toBordismB.carrier]
    (h : ∀ a, X.IsSphereCut (X' a) (e a) (φ a) (φ' a) (F a) (F' a))
    (hι : ∀ a, ∀ z ∈ cutShell, e a (φ a z) = ι z) (a₀ : K)
    (hcomp : φ' a₀ 0 ∈ connectedComponent (φ a₀ 0)) :
    ∃ (M N : ClosedOrientedManifold 3) (_ : ConnectedSpace M.carrier)
      (_ : ConnectedSpace N.carrier)
      (f : X.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡 3⟯ M.carrier)
      (_ : X.toBordismB.orientation.Preserves M.orientation f)
      (g : ∀ a, (X' a).toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡 3⟯ N.carrier)
      (_ : ∀ a, (X' a).toBordismB.orientation.Preserves N.orientation (g a))
      (ψ₁ ψ₂ : E3 → N.carrier) (e₀ : N.carrier → M.carrier),
      IsSelfJoined M.toOther N.toOther ψ₁ ψ₂ e₀ ∧
      (∀ a, ∀ v ∈ closedBall (0 : E3) 4,
        g a (φ a (Knot.coords3 v)) = ψ₁ v ∧ g a (φ' a (turnedCoords v)) = ψ₂ v) ∧
      ∀ a, ∀ p ∉ φ a '' spaceBall 1 ∪ φ' a '' spaceBall 1, e₀ (g a p) = f (e a p) := by
  obtain ⟨M, hM, f, hf⟩ := exists_model X
  have : ConnectedSpace (X' a₀).toBordismB.carrier := by
    rw [connectedSpace_iff_univ, ← (h a₀).union_connectedComponent_eq_univ,
      ← connectedComponent_eq hcomp, union_self]
    exact isConnected_connectedComponent
  obtain ⟨N, hN, g₀, hg₀⟩ := exists_model (X' a₀)
  choose k hk hkball hkout using fun a =>
    (h a).exists_diffeomorph (h a₀) fun z hz => (hι a z hz).trans (hι a₀ z hz).symm
  have hκo := hg₀.diffeomorph_symm
  obtain ⟨ψ₁, hψ₁, hl₁, hi₁, ho₁⟩ := exists_chart g₀.symm.isLocalDiffeomorph g₀.symm.injective
    hκo (h a₀).chart₁ ⟨isLocalDiffeomorph_coords3, preserves_coords3⟩ Knot.coords3_injective
    (fun p _ => g₀.symm.surjective p)
  obtain ⟨ψ₂, hψ₂, hl₂, hi₂, ho₂⟩ := exists_chart g₀.symm.isLocalDiffeomorph g₀.symm.injective
    hκo (h a₀).chart₂ isPositive_turnedCoords turnedCoords_injective
    (fun p _ => g₀.symm.surjective p)
  have hgi : Function.Injective g₀.symm := g₀.symm.injective
  have hB : ∀ y, y ∈ ψ₁ '' closedBall 0 1 ∪ ψ₂ '' closedBall 0 1 ↔
      g₀.symm y ∈ φ a₀ '' spaceBall 1 ∪ φ' a₀ '' spaceBall 1 := fun y => by
    rw [← image_ball hψ₁ (image_coords3_closedBall zero_le_one),
      ← image_ball hψ₂ (image_turnedCoords_closedBall zero_le_one), ← image_union,
      hgi.mem_set_image]
  have hex : ∀ y, y ∉ ψ₁ '' closedBall 0 1 ∪ ψ₂ '' closedBall 0 1 →
      g₀.symm y ∉ φ a₀ '' spaceBall 1 ∪ φ' a₀ '' spaceBall 1 := fun y hy hm => hy ((hB y).2 hm)
  refine ⟨M, N, hM, hN, f, hf, fun a => (k a).trans g₀, fun a => (hk a).diffeomorph_trans hg₀,
    ψ₁, ψ₂, f ∘ e a₀ ∘ g₀.symm,
    { isLocalDiffeomorph := ⟨hl₁, hl₂⟩
      injective := ⟨hi₁, hi₂⟩
      positive := ⟨ho₁, ho₂⟩
      disjoint := by
        rw [← disjoint_image_iff hgi, image_ball hψ₁ (image_coords3_closedBall (by norm_num)),
          image_ball hψ₂ (image_turnedCoords_closedBall (by norm_num))]
        exact (h a₀).disjoint
      exterior := exterior_model (h a₀) g₀.symm.isLocalDiffeomorph hκo f hf hex
      turn := fun v hv => by
        show f (e a₀ (g₀.symm (ψ₁ v))) = f (e a₀ (g₀.symm (ψ₂ (Canon.sphereTurn v))))
        rw [hψ₁, hψ₂, turnedCoords_sphereTurn, (h a₀).turn _ (coords3_mem_cutShell_iff.2 hv)]
      cover := ?_
      eq_iff := ?_ }, fun a v hv => ?_, fun a p hp => ?_⟩
  · refine eq_univ_of_forall fun m => ?_
    obtain ⟨p, hp, hpe⟩ := (h a₀).exterior.image_compl.superset (mem_univ (f.symm m))
    refine ⟨g₀ p, fun hm => hp ?_, ?_⟩
    · simpa using (hB (g₀ p)).1 hm
    · show f (e a₀ (g₀.symm (g₀ p))) = m
      rw [g₀.symm_apply_apply, hpe, f.apply_symm_apply]
  · intro p hp q hq hpq
    refine ((h a₀).eq_iff _ (hex p hp) _ (hex q hq) (f.injective hpq)).imp
      (fun he => hgi he) ?_
    rintro ⟨z, hz, hz'⟩
    refine ⟨Skein.ofCoords3 z,
      coords3_mem_cutShell_iff.1 (by rwa [Skein.coords3_ofCoords3]), ?_⟩
    simp only [← hgi.eq_iff, hψ₁, hψ₂, turnedCoords_sphereTurn, Skein.coords3_ofCoords3]
    exact hz'
  · have hv' : Knot.coords3 v ∈ spaceBall 4 := by
      rw [← image_coords3_closedBall (by norm_num)]
      exact mem_image_of_mem _ hv
    have hv₂ : turnedCoords v ∈ spaceBall 4 := by
      rw [← image_turnedCoords_closedBall (by norm_num)]
      exact mem_image_of_mem _ hv
    constructor
    · show g₀ (k a (φ a _)) = _
      rw [(hkball a _ hv').1, ← hψ₁, g₀.apply_symm_apply]
    · show g₀ (k a (φ' a _)) = _
      rw [(hkball a _ hv₂).2, ← hψ₂, g₀.apply_symm_apply]
  · show f (e a₀ (g₀.symm (g₀ (k a p)))) = _
    rw [g₀.symm_apply_apply, (hkout a p hp).2]

/-- **Cuts with the balls in two components** of a connected cobordism along one sphere have one
pair of models, which glue along the balls to the model of the cobordism. -/
theorem exists_joined_model [ConnectedSpace X.toBordismB.carrier]
    (h : ∀ a, X.IsSphereCut (X' a) (e a) (φ a) (φ' a) (F a) (F' a))
    (hι : ∀ a, ∀ z ∈ cutShell, e a (φ a z) = ι z) (a₀ : K)
    (hcomp : φ' a₀ 0 ∉ connectedComponent (φ a₀ 0)) :
    ∃ (M N₁ N₂ : ClosedOrientedManifold 3) (_ : ConnectedSpace M.carrier)
      (_ : ConnectedSpace N₁.carrier) (_ : ConnectedSpace N₂.carrier)
      (f : X.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡 3⟯ M.carrier)
      (_ : X.toBordismB.orientation.Preserves M.orientation f)
      (U₁ U₂ : ∀ a, Opens (X' a).toBordismB.carrier)
      (_ : ∀ a, (U₂ a : Set (X' a).toBordismB.carrier) = (U₁ a : Set _)ᶜ)
      (g₁ : ∀ a, U₁ a ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡 3⟯ N₁.carrier)
      (g₂ : ∀ a, U₂ a ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡 3⟯ N₂.carrier)
      (_ : ∀ a, ((X' a).toBordismB.orientation.restrictOpens (U₁ a)).Preserves N₁.orientation
        (g₁ a))
      (_ : ∀ a, ((X' a).toBordismB.orientation.restrictOpens (U₂ a)).Preserves N₂.orientation
        (g₂ a))
      (ψ₁ : E3 → N₁.carrier) (ψ₂ : E3 → N₂.carrier) (e₁ : N₁.carrier → M.carrier)
      (e₂ : N₂.carrier → M.carrier),
      IsJoinedSum M.toOther N₁.toOther N₂.toOther ψ₁ ψ₂ e₁ e₂ ∧
      (IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ ψ₁ ∧ Canon.IsOrientationPreserving
          (Canon.standardOrientation 3) N₁.toOther.orientation ψ₁) ∧
      (IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ ψ₂ ∧ Canon.IsOrientationPreserving
          (Canon.standardOrientation 3) N₂.toOther.orientation ψ₂) ∧
      (∀ a, ∀ v ∈ closedBall (0 : E3) 4,
        ((g₁ a).symm (ψ₁ v) : (X' a).toBordismB.carrier) = φ a (Knot.coords3 v) ∧
          ((g₂ a).symm (ψ₂ v) : (X' a).toBordismB.carrier) = φ' a (turnedCoords v)) ∧
      ∀ a, (∀ x : U₁ a, ↑x ∉ φ a '' spaceBall 1 → e₁ (g₁ a x) = f (e a x)) ∧
        ∀ x : U₂ a, ↑x ∉ φ' a '' spaceBall 1 → e₂ (g₂ a x) = f (e a x) := by
  obtain ⟨M, hM, f, hf⟩ := exists_model X
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace (2 + 1))
    (X' a₀).toBordismB.carrier
  set A := connectedComponent (φ a₀ 0)
  have hA : connectedComponent (φ' a₀ 0) = Aᶜ := by
    refine Subset.antisymm (fun p hp hpA => hcomp ?_) fun p hp =>
      ((h a₀).union_connectedComponent_eq_univ.superset (mem_univ p)).resolve_left hp
    show φ' a₀ 0 ∈ connectedComponent (φ a₀ 0)
    rw [connectedComponent_eq hpA, ← connectedComponent_eq hp]
    exact mem_connectedComponent
  obtain ⟨N₁, hN₁, g₀₁, hg₁⟩ := (X' a₀).toBordismB.exists_partModel
    ⟨A, isOpen_connectedComponent⟩ isClosed_connectedComponent isConnected_connectedComponent
  obtain ⟨N₂, hN₂, g₀₂, hg₂⟩ := (X' a₀).toBordismB.exists_partModel
    ⟨connectedComponent (φ' a₀ 0), isOpen_connectedComponent⟩ isClosed_connectedComponent
    isConnected_connectedComponent
  choose k hk hkball hkout using fun a =>
    (h a).exists_diffeomorph (h a₀) fun z hz => (hι a z hz).trans (hι a₀ z hz).symm
  -- the inclusions of the models
  set κ₁ : N₁.carrier → (X' a₀).toBordismB.carrier := fun y => (g₀₁.symm y).1 with hκ₁
  set κ₂ : N₂.carrier → (X' a₀).toBordismB.carrier := fun y => (g₀₂.symm y).1 with hκ₂
  have incl : ∀ {U : Opens (X' a₀).toBordismB.carrier} {N : ClosedOrientedManifold 3}
      (g : U ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡 3⟯ N.carrier),
      ((X' a₀).toBordismB.orientation.restrictOpens U).Preserves N.orientation g →
      IsLocalDiffeomorph (𝓡 3) (𝓡∂ (2 + 1)) ∞ (fun y => (g.symm y).1) ∧
        Function.Injective (fun y => (g.symm y).1) ∧
        N.orientation.Preserves (X' a₀).toBordismB.orientation (fun y => (g.symm y).1) ∧
        range (fun y => (g.symm y).1) = U := fun {U N} g hg =>
    ⟨fun y => (g.symm.isLocalDiffeomorph y).comp _ _
        (Manifold.isLocalDiffeomorph_subtype_val U _),
      Subtype.val_injective.comp g.symm.injective,
      fun y => ((X' a₀).toBordismB.orientation.restrictOpens_preserves U _).comp
        (hg.diffeomorph_symm y) ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
        (g.symm.mdifferentiable (by simp) _),
      (g.symm.surjective.range_comp Subtype.val).trans Subtype.range_coe⟩
  obtain ⟨hl₁, hi₁, ho₁, hr₁⟩ := incl g₀₁ hg₁
  obtain ⟨hl₂, hi₂, ho₂, hr₂⟩ := incl g₀₂ hg₂
  have hsub : range (φ a₀) ⊆ A ∧ range (φ' a₀) ⊆ connectedComponent (φ' a₀ 0) :=
    ⟨(isPreconnected_range (h a₀).chart₁.isLocalDiffeomorph.contMDiff.continuous
      ).subset_connectedComponent (mem_range_self 0),
    (isPreconnected_range (h a₀).chart₂.isLocalDiffeomorph.contMDiff.continuous
      ).subset_connectedComponent (mem_range_self 0)⟩
  obtain ⟨ψ₁, hψ₁, hlψ₁, hiψ₁, hoψ₁⟩ := exists_chart hl₁ hi₁ ho₁ (h a₀).chart₁
    ⟨isLocalDiffeomorph_coords3, preserves_coords3⟩ Knot.coords3_injective (hr₁.symm ▸ hsub.1)
  obtain ⟨ψ₂, hψ₂, hlψ₂, hiψ₂, hoψ₂⟩ := exists_chart hl₂ hi₂ ho₂ (h a₀).chart₂
    isPositive_turnedCoords turnedCoords_injective (hr₂.symm ▸ hsub.2)
  replace hψ₁ : ∀ v, κ₁ (ψ₁ v) = φ a₀ (Knot.coords3 v) := hψ₁
  replace hψ₂ : ∀ v, κ₂ (ψ₂ v) = φ' a₀ (turnedCoords v) := hψ₂
  replace hr₁ : range κ₁ = A := hr₁
  replace hr₂ : range κ₂ = connectedComponent (φ' a₀ 0) := hr₂
  replace hi₁ : Function.Injective κ₁ := hi₁
  replace hi₂ : Function.Injective κ₂ := hi₂
  have hcross₁ : ∀ y z, κ₁ y ≠ φ' a₀ z := fun y z he => by
    have h1 : κ₁ y ∈ A := (g₀₁.symm y).2
    have h2 : κ₁ y ∈ connectedComponent (φ' a₀ 0) := he ▸ hsub.2 (mem_range_self z)
    rw [hA] at h2
    exact h2 h1
  have hcross₂ : ∀ y z, κ₂ y ≠ φ a₀ z := fun y z he => by
    have h1 : κ₂ y ∈ connectedComponent (φ' a₀ 0) := (g₀₂.symm y).2
    rw [hA] at h1
    exact h1 (he ▸ hsub.1 (mem_range_self z))
  have hex₁ : ∀ y, y ∉ ψ₁ '' closedBall 0 1 →
      κ₁ y ∉ φ a₀ '' spaceBall 1 ∪ φ' a₀ '' spaceBall 1 := by
    rintro y hy (hm | ⟨z, -, hz⟩)
    · rw [← image_ball hψ₁ (image_coords3_closedBall zero_le_one)] at hm
      exact hy (hi₁.mem_set_image.1 hm)
    · exact hcross₁ y z hz.symm
  have hex₂ : ∀ y, y ∉ ψ₂ '' closedBall 0 1 →
      κ₂ y ∉ φ a₀ '' spaceBall 1 ∪ φ' a₀ '' spaceBall 1 := by
    rintro y hy (⟨z, -, hz⟩ | hm)
    · exact hcross₂ y z hz.symm
    · rw [← image_ball hψ₂ (image_turnedCoords_closedBall zero_le_one)] at hm
      exact hy (hi₂.mem_set_image.1 hm)
  -- the parts of the other cuts
  let U₁ : ∀ a, Opens (X' a).toBordismB.carrier := fun a =>
    ⟨k a ⁻¹' A, isOpen_connectedComponent.preimage (k a).continuous⟩
  let U₂ : ∀ a, Opens (X' a).toBordismB.carrier := fun a =>
    ⟨k a ⁻¹' connectedComponent (φ' a₀ 0), isOpen_connectedComponent.preimage (k a).continuous⟩
  choose l₁ hl₁' hlo₁ using fun a => DecoratedCobordism.exists_diffeomorph_part (U := U₁ a)
    (V := ⟨A, isOpen_connectedComponent⟩) (k a).isLocalDiffeomorph (k a).injective (hk a)
    (image_preimage_eq _ (k a).surjective).symm
  choose l₂ hl₂' hlo₂ using fun a => DecoratedCobordism.exists_diffeomorph_part (U := U₂ a)
    (V := ⟨connectedComponent (φ' a₀ 0), isOpen_connectedComponent⟩) (k a).isLocalDiffeomorph
    (k a).injective (hk a) (image_preimage_eq _ (k a).surjective).symm
  have hback₁ : ∀ a y, k a ((((l₁ a).trans g₀₁).symm y).1) = κ₁ y := fun a y => by
    show k a ((l₁ a).symm (g₀₁.symm y)).1 = _
    rw [← hl₁' a, (l₁ a).apply_symm_apply]
  have hback₂ : ∀ a y, k a ((((l₂ a).trans g₀₂).symm y).1) = κ₂ y := fun a y => by
    show k a ((l₂ a).symm (g₀₂.symm y)).1 = _
    rw [← hl₂' a, (l₂ a).apply_symm_apply]
  refine ⟨M, N₁, N₂, hM, hN₁, hN₂, f, hf, U₁, U₂, fun a => by
      ext x
      exact iff_of_eq (congrArg (k a x ∈ ·) hA),
    fun a => (l₁ a).trans g₀₁, fun a => (l₂ a).trans g₀₂,
    fun a => (hlo₁ a).diffeomorph_trans hg₁, fun a => (hlo₂ a).diffeomorph_trans hg₂,
    ψ₁, ψ₂, f ∘ e a₀ ∘ κ₁, f ∘ e a₀ ∘ κ₂,
    { injective₁ := hiψ₁
      injective₂ := hiψ₂
      exterior₁ := exterior_model (h a₀) hl₁ ho₁ f hf hex₁
      exterior₂ := exterior_model (h a₀) hl₂ ho₂ f hf hex₂
      injOn₁ := ?_
      injOn₂ := ?_
      turn := fun v hv => by
        show f (e a₀ (κ₁ (ψ₁ v))) = f (e a₀ (κ₂ (ψ₂ (Canon.sphereTurn v))))
        rw [hψ₁, hψ₂, turnedCoords_sphereTurn, (h a₀).turn _ (coords3_mem_cutShell_iff.2 hv)]
      cover := ?_
      overlap := ?_ }, ⟨hlψ₁, hoψ₁⟩, ⟨hlψ₂, hoψ₂⟩, fun a v hv => ?_,
    fun a => ⟨fun x hx => ?_, fun x hx => ?_⟩⟩
  · intro p hp q hq hpq
    rcases (h a₀).eq_iff _ (hex₁ p hp) _ (hex₁ q hq) (f.injective hpq) with
      he | ⟨z, -, ⟨-, he⟩ | ⟨-, he⟩⟩
    exacts [hi₁ he, absurd he (hcross₁ q _), absurd he (hcross₁ p _)]
  · intro p hp q hq hpq
    rcases (h a₀).eq_iff _ (hex₂ p hp) _ (hex₂ q hq) (f.injective hpq) with
      he | ⟨z, -, ⟨he, -⟩ | ⟨he, -⟩⟩
    exacts [hi₂ he, absurd he (hcross₂ p z), absurd he (hcross₂ q z)]
  · refine eq_univ_of_forall fun m => ?_
    obtain ⟨p, hp, hpe⟩ := (h a₀).exterior.image_compl.superset (mem_univ (f.symm m))
    by_cases hpA : p ∈ A
    · obtain ⟨y, hy⟩ : p ∈ range κ₁ := hr₁.superset hpA
      subst hy
      refine Or.inl ⟨y, fun hm => hp (Or.inl ?_), ?_⟩
      · rw [← image_ball hψ₁ (image_coords3_closedBall zero_le_one)]
        exact mem_image_of_mem _ hm
      · show f (e a₀ (κ₁ y)) = m
        rw [hpe, f.apply_symm_apply]
    · have hpB : p ∈ connectedComponent (φ' a₀ 0) := hA.superset hpA
      obtain ⟨y, hy⟩ : p ∈ range κ₂ := hr₂.superset hpB
      subst hy
      refine Or.inr ⟨y, fun hm => hp (Or.inr ?_), ?_⟩
      · rw [← image_ball hψ₂ (image_turnedCoords_closedBall zero_le_one)]
        exact mem_image_of_mem _ hm
      · show f (e a₀ (κ₂ y)) = m
        rw [hpe, f.apply_symm_apply]
  · rintro _ ⟨⟨p, hp, rfl⟩, q, hq, hqp⟩
    rcases (h a₀).eq_iff _ (hex₁ p hp) _ (hex₂ q hq) (f.injective hqp.symm) with
      he | ⟨z, hz, ⟨he, -⟩ | ⟨-, he⟩⟩
    · have h1 : κ₁ p ∈ A := (g₀₁.symm p).2
      have h2 : κ₁ p ∈ connectedComponent (φ' a₀ 0) := he ▸ (g₀₂.symm q).2
      rw [hA] at h2
      exact absurd h1 h2
    · refine ⟨ψ₁ (Skein.ofCoords3 z), mem_image_of_mem _ (coords3_mem_cutShell_iff.1
        (by rwa [Skein.coords3_ofCoords3])), ?_⟩
      show f (e a₀ (κ₁ _)) = f (e a₀ (κ₁ p))
      rw [hψ₁, Skein.coords3_ofCoords3, he]
    · exact absurd he (hcross₁ p _)
  · have hv' : Knot.coords3 v ∈ spaceBall 4 := by
      rw [← image_coords3_closedBall (by norm_num)]
      exact mem_image_of_mem _ hv
    have hv₂ : turnedCoords v ∈ spaceBall 4 := by
      rw [← image_turnedCoords_closedBall (by norm_num)]
      exact mem_image_of_mem _ hv
    exact ⟨(k a).injective ((hback₁ a _).trans ((hψ₁ v).trans (hkball a _ hv').1.symm)),
      (k a).injective ((hback₂ a _).trans ((hψ₂ v).trans (hkball a _ hv₂).2.symm))⟩
  · have hK : (x : (X' a).toBordismB.carrier) ∉ φ a '' spaceBall 1 ∪ φ' a '' spaceBall 1 := by
      rintro (hm | ⟨z, hz, hzx⟩)
      · exact hx hm
      · have h1 : k a (φ' a z) ∈ A := hzx.symm ▸ x.2
        rw [(hkball a z (DecoratedCobordism.IsSphereCut.spaceBall_one_subset hz)).2] at h1
        exact absurd h1 (hA.subset (hsub.2 (mem_range_self z)))
    show f (e a₀ (g₀₁.symm (g₀₁ (l₁ a x))).1) = _
    rw [g₀₁.symm_apply_apply, hl₁', (hkout a _ hK).2]
  · have hK : (x : (X' a).toBordismB.carrier) ∉ φ a '' spaceBall 1 ∪ φ' a '' spaceBall 1 := by
      rintro (⟨z, hz, hzx⟩ | hm)
      · have h1 : k a (φ a z) ∈ connectedComponent (φ' a₀ 0) := hzx.symm ▸ x.2
        rw [(hkball a z (DecoratedCobordism.IsSphereCut.spaceBall_one_subset hz)).1] at h1
        exact absurd (hsub.1 (mem_range_self z)) (hA.subset h1)
      · exact hx hm
    show f (e a₀ (g₀₂.symm (g₀₂ (l₂ a x))).1) = _
    rw [g₀₂.symm_apply_apply, hl₂', (hkout a _ hK).2]

end DGGPR.SphereSum

end
