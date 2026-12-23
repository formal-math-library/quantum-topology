/-
The components of a surface cut along a separating curve and capped.
-/
import Canon.Bridge.Proofs.Surface.DehnLickorish.CappedGroup
import Canon.Bridge.Proofs.Surface.DehnLickorish.Capping
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CurveSides
import Canon.Other.Proofs.Manifold.StandardOrientation

/-!
# The capped sides

The component of a point in a cut and capped surface is a closed surface, whose homeomorphisms
extend by the identity. Each component holds one of the two new points.

## Main definitions

* `BordismPresentation.Separating.side C p`: the component of `p`, a closed oriented surface.
* `BordismPresentation.Separating.extend C p`: the extension by the identity, a homomorphism.

## Main results

* `BordismPresentation.Separating.mem_connectedComponent_centre`: the components are two at most.
* `BordismPresentation.Separating.exists_restrict`: a diffeomorphism fixing `p` restricts.
-/

noncomputable section

open Set Function Filter Canon
open scoped Topology ContDiff Manifold unitInterval
open Homeomorph (fixing IsotopicThrough)

namespace BordismPresentation.Separating

variable {S : ClosedOrientedManifold 2} {γ : SimpleClosedCurve (𝓡 2) S.carrier}
  (C : γ.CutAndCap) (p : C.surface.carrier)

/-- The component of a point, as an open set. -/
def component : TopologicalSpace.Opens C.surface.carrier :=
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) C.surface.carrier
  ⟨connectedComponent p, isOpen_connectedComponent⟩

/-- The component of a point, as a closed oriented surface. -/
def side : ClosedOrientedManifold 2 where
  carrier := component C p
  compactSpace := isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
  orientation := C.surface.orientation.restrict (component C p)

/-- The point in its component. -/
def sidePoint : (side C p).carrier :=
  ⟨p, mem_connectedComponent⟩

/-- The inclusion of a component. -/
def incl : C((side C p).carrier, C.surface.carrier) :=
  ⟨Subtype.val, continuous_subtype_val⟩

/-- The component of a point is connected. -/
instance : ConnectedSpace (side C p).carrier :=
  isConnected_iff_connectedSpace.1 (isConnected_connectedComponent (x := p))

variable {C p}

/-- The inclusion of a component is injective. -/
theorem injective_incl : Injective (incl C p) :=
  Subtype.val_injective

/-- A band of a component is a band of the capped surface. -/
theorem isAnnularBand_incl_comp {b : ℝ × ℝ → (side C p).carrier}
    (hb : IsAnnularBand (𝓡 2) b) : IsAnnularBand (𝓡 2) (incl C p ∘ b) where
  contMDiff := contMDiff_subtype_val.comp hb.contMDiff
  periodic x s := congrArg (incl C p) (hb.periodic x s)
  injective_mod q q' h := hb.injective_mod q q' (injective_incl h)
  bijective_mfderiv q := by
    have h := mfderiv_comp (I' := 𝓡 2) (g := (Subtype.val : component C p → C.surface.carrier)) q
      ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
      (hb.contMDiff.mdifferentiableAt (by simp))
    refine (congrArg (fun L : (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) => Bijective L) h).mpr ?_
    exact (ManifoldOrientation.bijective_differential_val (component C p) (b q)).comp
      (hb.bijective_mfderiv q)

variable (C p) in
/-- A self-map of the component extended by the identity. -/
def extendFun (u : (side C p).carrier → (side C p).carrier) :
    C.surface.carrier → C.surface.carrier :=
  Function.extend (incl C p) (incl C p ∘ u) id

/-- The extension on the component. -/
theorem extendFun_incl (u : (side C p).carrier → (side C p).carrier) (z : (side C p).carrier) :
    extendFun C p u (incl C p z) = incl C p (u z) :=
  injective_incl.extend_apply _ _ z

/-- The extension off the component. -/
theorem extendFun_of_notMem (u : (side C p).carrier → (side C p).carrier) {y : C.surface.carrier}
    (hy : y ∉ connectedComponent p) : extendFun C p u y = y :=
  extend_apply' _ _ _ fun ⟨z, hz⟩ => hy (hz ▸ z.2)

/-- A point is in the component or off it. -/
theorem eq_incl_or_notMem (y : C.surface.carrier) :
    (∃ z, incl C p z = y) ∨ y ∉ connectedComponent p :=
  (em (y ∈ connectedComponent p)).imp (fun h => ⟨⟨y, h⟩, rfl⟩) id

/-- Extensions of a continuous family form a continuous family. -/
theorem continuous_extendFun {T : Type*} [TopologicalSpace T]
    {F : T → (side C p).carrier → (side C p).carrier}
    (hF : Continuous fun q : T × (side C p).carrier => F q.1 q.2) :
    Continuous fun q : T × C.surface.carrier => extendFun C p (F q.1) q.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨t, y⟩ => ?_
  rcases eq_incl_or_notMem (p := p) y with ⟨z, rfl⟩ | hy
  · refine ((Topology.IsOpenEmbedding.id.prodMap (component C p).isOpen.isOpenEmbedding_subtypeVal
      ).continuousAt_iff (x := (t, z))).1 (Continuous.continuousAt ?_)
    refine (continuous_subtype_val.comp hF).congr fun q => ?_
    exact (extendFun_incl (F q.1) q.2).symm
  · refine continuous_snd.continuousAt.congr ?_
    filter_upwards [continuous_snd.continuousAt
      (isClosed_connectedComponent.isOpen_compl.mem_nhds hy)] with q hq
    exact (extendFun_of_notMem _ hq).symm

variable (C p) in
/-- Homeomorphisms of the component extended by the identity. -/
def extend : ((side C p).carrier ≃ₜ (side C p).carrier) →*
    (C.surface.carrier ≃ₜ C.surface.carrier) where
  toFun u :=
    { toFun := extendFun C p u
      invFun := extendFun C p u.symm
      left_inv := fun y => by
        rcases eq_incl_or_notMem (p := p) y with ⟨z, rfl⟩ | hy
        · rw [extendFun_incl, extendFun_incl, u.symm_apply_apply]
        · rw [extendFun_of_notMem _ hy, extendFun_of_notMem _ hy]
      right_inv := fun y => by
        rcases eq_incl_or_notMem (p := p) y with ⟨z, rfl⟩ | hy
        · rw [extendFun_incl, extendFun_incl, u.apply_symm_apply]
        · rw [extendFun_of_notMem _ hy, extendFun_of_notMem _ hy]
      continuous_toFun := (continuous_extendFun (T := Unit) (F := fun _ => u)
        (u.continuous.comp continuous_snd)).comp
          ((continuous_const (y := ())).prodMk continuous_id)
      continuous_invFun := (continuous_extendFun (T := Unit) (F := fun _ => u.symm)
        (u.symm.continuous.comp continuous_snd)).comp
          ((continuous_const (y := ())).prodMk continuous_id) }
  map_one' := Homeomorph.ext fun y => by
    rcases eq_incl_or_notMem (p := p) y with ⟨z, rfl⟩ | hy
    · exact extendFun_incl id z
    · exact extendFun_of_notMem id hy
  map_mul' u v := Homeomorph.ext fun y => by
    show extendFun C p (u * v : _ ≃ₜ _) y = extendFun C p u (extendFun C p v y)
    rcases eq_incl_or_notMem (p := p) y with ⟨z, rfl⟩ | hy
    · rw [extendFun_incl, extendFun_incl, extendFun_incl]
      rfl
    · simp only [extendFun_of_notMem _ hy]

/-- The extension on the component. -/
theorem extend_apply_incl (u : (side C p).carrier ≃ₜ (side C p).carrier)
    (z : (side C p).carrier) : extend C p u (incl C p z) = incl C p (u z) :=
  extendFun_incl u z

/-- The extension off the component. -/
theorem extend_apply_of_notMem (u : (side C p).carrier ≃ₜ (side C p).carrier)
    {y : C.surface.carrier} (hy : y ∉ connectedComponent p) : extend C p u y = y :=
  extendFun_of_notMem u hy

/-- The twist along a band of the component extends to the twist along it in the capped
surface. -/
theorem extend_twistHomeomorph {b : ℝ × ℝ → (side C p).carrier} (hb : IsAnnularBand (𝓡 2) b)
    (n : ℤ) : extend C p (Band.twistHomeomorph hb n) =
      Band.twistHomeomorph (isAnnularBand_incl_comp hb) n := Homeomorph.ext fun y => by
  show extendFun C p (Band.twist b n) y = Band.twist (incl C p ∘ b) n y
  rcases eq_incl_or_notMem (p := p) y with ⟨z, rfl⟩ | hy
  · rw [extendFun_incl]
    by_cases hz : z ∈ range b
    · obtain ⟨q, rfl⟩ := hz
      rw [Band.twist_apply hb]
      exact (Band.twist_apply (isAnnularBand_incl_comp hb) n q).symm
    · rw [Band.twist_of_notMem hz]
      exact (Band.twist_of_notMem (e := incl C p ∘ b)
        (fun ⟨q, hq⟩ => hz ⟨q, injective_incl hq⟩) n).symm
  · rw [extendFun_of_notMem _ hy, Band.twist_of_notMem]
    rintro ⟨q, rfl⟩
    exact hy (b q).2

/-- The extension fixes the new points if the map fixes those of its component. -/
theorem extend_mem_fixing_centres (hp : ∀ z ∈ C.centres, z ∈ connectedComponent p → z = p)
    {u : (side C p).carrier ≃ₜ (side C p).carrier} (hu : u ∈ fixing {sidePoint C p}) :
    extend C p u ∈ fixing C.centres := fun z hz => by
  by_cases hz' : z ∈ connectedComponent p
  · obtain rfl := hp z hz hz'
    exact (extend_apply_incl u (sidePoint C z)).trans (congrArg (incl C z) (hu _ rfl))
  · exact extend_apply_of_notMem u hz'

/-- An isotopy of the component fixing the point extends to one fixing the new points. -/
theorem isotopicThrough_extend (hp : ∀ z ∈ C.centres, z ∈ connectedComponent p → z = p)
    {u v : (side C p).carrier ≃ₜ (side C p).carrier}
    (h : IsotopicThrough (fixing {sidePoint C p}) u v) :
    IsotopicThrough (fixing C.centres) (extend C p u) (extend C p v) := by
  obtain ⟨K, hK0, hK1, hK⟩ := Homeomorph.isotopicThrough_iff.1 h
  choose F hF hFK using hK
  have hc : Continuous fun q : I × (side C p).carrier => F q.1 q.2 := by
    simpa only [hFK] using K.continuous
  have hcx : Continuous fun q : I × C.surface.carrier => extend C p (F q.1) q.2 :=
    continuous_extendFun (F := fun t => ⇑(F t)) hc
  have := Homeomorph.isotopicThrough_of_family (G := fixing C.centres)
    (F := fun t => extend C p (F t)) hcx
    fun t => extend_mem_fixing_centres hp (hF t)
  simpa only [show F 0 = u from Homeomorph.ext fun z => (hFK 0 z).trans (hK0 z),
    show F 1 = v from Homeomorph.ext fun z => (hFK 1 z).trans (hK1 z)] using this

/-- A diffeomorphism of the capped surface fixing the point restricts to its component. -/
theorem exists_restrict
    (f : markedDiffeomorphismGroup C.surface.orientation (∅ : Set C.surface.carrier))
    (hf : (f : C.surface.carrier ≃ₜ C.surface.carrier) p = p) :
    ∃ u : markedDiffeomorphismGroup (side C p).orientation (∅ : Set (side C p).carrier),
      (u : (side C p).carrier ≃ₜ (side C p).carrier) ∈ fixing {sidePoint C p} ∧
        ∀ z, (f : C.surface.carrier ≃ₜ C.surface.carrier) (incl C p z) =
          incl C p ((u : (side C p).carrier ≃ₜ (side C p).carrier) z) := by
  set F : C.surface.carrier ≃ₜ C.surface.carrier := (f : C.surface.carrier ≃ₜ C.surface.carrier)
  have hmaps : ∀ G : C.surface.carrier ≃ₜ C.surface.carrier, G p = p →
      ∀ y ∈ connectedComponent p, G y ∈ connectedComponent p := fun G hG y hy => by
    have := G.continuous.image_connectedComponent_subset p ⟨y, hy, rfl⟩
    rwa [hG] at this
  have hF' : F.symm p = p := F.symm_apply_eq.2 hf.symm
  let u : (side C p).carrier ≃ₜ (side C p).carrier :=
    F.subtype fun y => ⟨hmaps F hf y, fun h => F.symm_apply_apply y ▸ hmaps F.symm hF' _ h⟩
  have hu : ContMDiff (𝓡 2) (𝓡 2) ∞ u :=
    (ContMDiff.subtypeVal_comp_iff _ _).1 (f.2.1.1.comp contMDiff_subtype_val)
  have hu' : ContMDiff (𝓡 2) (𝓡 2) ∞ u.symm :=
    (ContMDiff.subtypeVal_comp_iff _ _).1 (f.2.1.2.comp contMDiff_subtype_val)
  have hor : IsOrientationPreserving (side C p).orientation (side C p).orientation u := fun z =>
    PreservesOrientationAt.of_comp_left (g := incl C p) (o'' := C.surface.orientation)
      (C.surface.orientation.isOrientationPreserving_restrict (component C p) (u z))
      (PreservesOrientationAt.comp (f := incl C p) (g := F) (f.2.2.1 _)
        (C.surface.orientation.isOrientationPreserving_restrict (component C p) z)
        (f.2.1.1.mdifferentiableAt (by simp))
        (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp)))
      (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))
      (hu.mdifferentiableAt (by simp))
  refine ⟨⟨u, ⟨hu, hu'⟩, hor, image_empty _⟩, ?_, fun z => rfl⟩
  rintro _ rfl
  exact Subtype.ext hf

variable [ConnectedSpace S.carrier]

/-- Every component of the capped surface holds one of the two new points. -/
theorem mem_connectedComponent_centre (y : C.surface.carrier) :
    y ∈ connectedComponent (C.disc₁ 0) ∨ y ∈ connectedComponent (C.disc₂ 0) := by
  have hd : ∀ (d : EuclideanSpace ℝ (Fin 2) → C.surface.carrier), Continuous d → ∀ v,
      d v ∈ connectedComponent (d 0) := fun d hd v =>
    (isPreconnected_range hd).subset_connectedComponent ⟨0, rfl⟩ ⟨v, rfl⟩
  have h₁ := hd _ C.isLocalDiffeomorph_disc₁.contMDiff.continuous
  have h₂ := hd _ C.isLocalDiffeomorph_disc₂.contMDiff.continuous
  by_cases hy : y ∈ C.centres
  · rcases hy with rfl | rfl
    exacts [.inl mem_connectedComponent, .inr mem_connectedComponent]
  set x := C.invFun y with hxdef
  have hx : x ∉ γ.range := C.mapsTo_invFun hy
  have hcl := C.isAnnularBand_band.range_subset_closure_connectedComponentIn C.band_core hx
    ⟨γ 0, by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial, ⟨0, rfl⟩⟩
  obtain ⟨z, ⟨q, rfl⟩, hzQ⟩ := mem_closure_iff.1 (hcl ⟨0, rfl⟩) _
    C.isAnnularBand_band.isLocalDiffeomorph.isOpen_range ⟨(0, 0), C.band_core 0⟩
  have hq : C.band q ∉ γ.range := connectedComponentIn_subset _ _ hzQ
  have hconn : C.toFun (C.band q) ∈ connectedComponent y := by
    have hc : IsPreconnected (C.toFun '' connectedComponentIn γ.rangeᶜ x) :=
      isPreconnected_connectedComponentIn.image _
        (C.contMDiffOn_toFun.continuousOn.mono (connectedComponentIn_subset _ _))
    have hy' : C.toFun x = y := C.rightInvOn hy
    exact hc.subset_connectedComponent ⟨x, mem_connectedComponentIn hx, hy'⟩
      (mem_image_of_mem _ hzQ)
  rcases lt_trichotomy q.2 0 with h | h | h
  · rw [C.toFun_band_neg q h] at hconn
    refine .inr ?_
    rw [connectedComponent_eq (h₂ _), ← connectedComponent_eq hconn]
    exact mem_connectedComponent
  · exact absurd ⟨q.1, by rw [← C.band_core, ← h]⟩ hq
  · rw [C.toFun_band_pos q h] at hconn
    refine .inl ?_
    rw [connectedComponent_eq (h₁ _), ← connectedComponent_eq hconn]
    exact mem_connectedComponent

end BordismPresentation.Separating
