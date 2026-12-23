/-
A connected filling as surgery on a link in the upper half space.
-/
import Canon.Bridge.Proofs.ReshetikhinTuraev.DoubleModel.CutTubes
import Canon.Bridge.Proofs.ReshetikhinTuraev.DoubleModel.SingleSurgery
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedConnected
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.ClosedSides
import Canon.Other.Proofs.Lemmas.TQFT.TubeExterior.CompositeSurgery

/-!
# Half presentations of fillings

A connected filling of the surface of genus `g` is surgery on the standard filling along tubes.
Through the gluing map of the standard double these are tubes in the upper half space off the cut
circles, about the components of a half link framed by their velocities.

## Main definitions

* `Canon.DoubleModel.HalfPresentation`: such data for a filling.

## Main results

* `Canon.DoubleModel.nonempty_halfPresentation`.
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Canon.DoubleModel

open SolidTorus (coverManifoldOrientation)
open Link (tubeCover)

variable (g : ℕ)

/-- The standard filling is connected. -/
instance connectedSpace_standardFilling : ConnectedSpace (standardFilling g).carrier := by
  have : ConnectedSpace SphereThree :=
    isConnected_iff_connectedSpace.1 (isConnected_sphere (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 zero_le_one)
  have : ConnectedSpace (doubleGluing g).Space :=
    (isFramedSurgeryGluing_standardDouble g).connectedSpace
  let F : (doubleGluing g).Space → (standardFilling g).carrier :=
    (doubleGluing g).desc id id fun _ => rfl
  have hF : Continuous F := by
    refine continuous_quot_lift _ (continuous_sum_dom.2 ⟨?_, ?_⟩) <;> exact continuous_id
  exact Function.Surjective.connectedSpace (fun w => ⟨(doubleGluing g).inl w, rfl⟩) hF

variable {g}

/-- A connected filling as surgery on tubes which come from tubes about a half link. -/
structure HalfPresentation (x : Bordism (ClosedOrientedManifold.empty 2) (boundarySurface g)) where
  /-- The link. -/
  link : SpatialFramedLink
  /-- The tubes in space. -/
  tube : Fin link.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)
  /-- The tubes in the standard filling. -/
  innerTube : Fin link.numComponents → Circle × ℂ → (standardFilling g).carrier
  /-- The new tubes. -/
  newTube : Fin link.numComponents → Circle × ℂ → x.carrier
  /-- The gluing map. -/
  map : (standardFilling g).carrier → x.carrier
  /-- The filling is surgery on the inner tubes. -/
  surgery : (standardFilling g).IsSurgeryAlong x innerTube newTube map
  /-- The tubes are about the link. -/
  tubes : link.toLink.IsOpenTubeFamily tube
  /-- The framing is the velocity of the tubes. -/
  framing_eq : ∀ i t, link.framing i t = Link.tubeVector tube i t
  /-- The tubes are positive. -/
  positive : ∀ i p, PreservesOrientationAt coverManifoldOrientation (standardOrientation 3)
    (tube i) p
  /-- The tubes lie above the plane. -/
  pos : ∀ i p, 0 < tube i p 1
  /-- The tubes are off the circles. -/
  mem_offCircles : ∀ i p, cutTurn (toSphereThree (tube i p)) ∈ offCircles g
  /-- The gluing map of the double carries the tubes to the inner ones. -/
  cutPoint_tube : ∀ i p, cutPoint g (toSphereThree (tube i p)) =
    upperCopy g (innerTube i (tubeCover p))

namespace HalfPresentation

variable {x : Bordism (ClosedOrientedManifold.empty 2) (boundarySurface g)}
  (P : HalfPresentation x)

/-- The tubes have the framing numbers of the link. -/
theorem hasTubeFramings : P.link.toLink.HasTubeFramings P.tube P.link.framingNumber :=
  Link.hasTubeFramings_of_hasPushOffLinking P.tubes fun i => by
    have h := P.link.hasPushOffLinking_framingNumber i
    rwa [show P.link.framing i = Link.tubeVector P.tube i from funext (P.framing_eq i)] at h

/-- The link is a half link. -/
theorem isHalfLink : P.link.IsHalfLink (cutAxis g) where
  pos i t := by
    rw [← P.tubes.core]
    exact P.pos i _
  apart i j s t e := by
    refine notMem_image_cutCircles g (P.mem_offCircles j (t, 0)) ?_
    rw [P.tubes.core j t]
    exact mem_iUnion.2 ⟨i, s, e⟩

end HalfPresentation

/-- Every connected filling has a half presentation. -/
theorem nonempty_halfPresentation
    (x : Bordism (ClosedOrientedManifold.empty 2) (boundarySurface g)) [ConnectedSpace x.carrier] :
    Nonempty (HalfPresentation x) := by
  obtain ⟨n, τ, σ, ψ, h⟩ := (standardFilling g).exists_isSurgeryAlong_of_connected x
  obtain ⟨C₀, κ₀, hκ₀⟩ := (standardDouble g).exists_closedOrientedManifold_diffeomorph
  obtain ⟨φ, hA, -, -⟩ := h.exists_comp (standardFilling g).reverse
  obtain ⟨C₁, κ₁, hκ₁⟩ :=
    (x.comp (standardFilling g).reverse).exists_closedOrientedManifold_diffeomorph
  have hl := (hA.gluing.read (C := C₀.carrier) κ₀ hκ₀ κ₁ hκ₁).link
  have hθ := hl.isTubeSystem_tubeCover
  have hθp := hl.preservesOrientationAt_tubeCover
  set θ : Fin n → ℝ × ℂ → C₀.carrier :=
    fun i => (κ₀.symm ∘ (standardFilling g).compTubes (standardFilling g).reverse τ i) ∘ tubeCover
    with hθdef
  have : Nonempty SphereThree := ⟨SphereThree.northPole⟩
  have gF := isSurgeryGluing_cutCircles g κ₀ hκ₀
  have G := gF.isSurgeryExchange
  have hc := gF.tubes.tubeCores_toSphereThree
  -- every point of a tube comes from the upper half space
  have key : ∀ i p, ∃ v, 0 < v 1 ∧ cutTurn (toSphereThree v) ∈ offCircles g ∧
      cutPoint g (toSphereThree v) = upperCopy g (τ i (tubeCover p)) := fun i p =>
    exists_cutPoint_eq_upperCopy (h.range_subset i (mem_range_self _))
  choose T hpos hoff hcut using key
  have hTc : ∀ i p, toSphereThree (T i p) ∉
      tubeCores fun j q => toSphereThree (cutTube g j q) := fun i p hm => by
    replace hm := hc.subset hm
    obtain ⟨v, hv, e⟩ := hm
    exact notMem_image_cutCircles g (hoff i p) (toSphereThree_injective e ▸ hv)
  have hθT : ∀ i p, θ i p = (κ₀.symm ∘ cutPoint g) (toSphereThree (T i p)) := fun i p =>
    congrArg κ₀.symm (hcut i p).symm
  have hmem : ∀ i p, θ i p ∈
      (tubeCores fun j => (κ₀.symm ∘ beltTube g j ∘ tubeCover) ∘ turnTube)ᶜ := fun i p =>
    hθT i p ▸ G.notMem_tubeCores (hTc i p)
  set inv := invFunOn (κ₀.symm ∘ cutPoint g)
    (tubeCores fun j q => toSphereThree (cutTube g j q))ᶜ
  have hinv : ∀ i p, inv (θ i p) = toSphereThree (T i p) := fun i p => by
    rw [hθT]
    exact G.injOn.leftInvOn_invFunOn (hTc i p)
  have hsys : IsTubeSystem fun i => inv ∘ θ i :=
    hθ.comp hmem (fun _ hy => G.isLocalDiffeomorphAt_invFunOn hy) G.symm.injOn
  have hTsys : IsTubeSystem T := by
    have h' := hsys.ofSphereThree fun i p => by
      rw [comp_apply, hinv]
      exact toSphereThree_ne_northPole _
    convert h' using 2 with i p
    funext p
    rw [comp_apply, hinv, ofSphereThree_toSphereThree]
  let L : SpatialFramedLink :=
    ⟨hTsys.coreLink, Link.tubeVector T, hTsys.isOpenTubeFamily.isFraming_tubeVector⟩
  have hposT : ∀ i p, PreservesOrientationAt coverManifoldOrientation (standardOrientation 3)
      (T i) p := fun i p => by
    refine PreservesOrientationAt.of_comp_left (g := toSphereThree)
      (preservesOrientationAt_toSphereThree _) ?_
      ((contMDiff_toSphereThree _).mdifferentiableAt (by simp))
      ((hTsys.contDiff i).differentiable (by simp) _).mdifferentiableAt
    refine PreservesOrientationAt.congr (f := inv ∘ θ i) ?_ (.of_forall fun q => (hinv i q).symm)
    exact (G.symm.preservesOrientationAt (hmem i p)).comp (hθp i p)
      ((G.isLocalDiffeomorphAt_invFunOn (hmem i p)).mdifferentiableAt (by simp))
      ((hθ.isLocalDiffeomorph i p).mdifferentiableAt (by simp))
  exact ⟨⟨L, T, τ, σ, ψ, h, hTsys.isOpenTubeFamily, fun _ _ => rfl, hposT, hpos, hoff, hcut⟩⟩

end Canon.DoubleModel

end
