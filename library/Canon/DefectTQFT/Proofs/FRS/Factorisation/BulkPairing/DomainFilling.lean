/-
A collared domain of space and its outside as a filling and a cofilling.
-/
import Canon.DGGPR.Proofs.StateSpace.Model.ComplementDomain

/-!
# A domain of space as a filling, its outside as a cofilling

A collared compact domain of space about the origin, whose collars reverse the orientation of a
closed surface times the line, is a filling of that surface; its outside in the three-sphere,
read through the inversion, is a cofilling, and the two glue to the three-sphere.

## Main definitions

* `DefectTQFT.SpaceDomain.filling`, `DefectTQFT.SpaceDomain.cofilling`.
* `DefectTQFT.SpaceDomain.toSpace`, `DefectTQFT.SpaceDomain.toOutside`: reading them in space.

## Main results

* `DefectTQFT.SpaceDomain.toSpace_outCollar`, `DefectTQFT.SpaceDomain.toOutside_inCollar`.
* `DefectTQFT.SpaceDomain.isGluing`: they glue to the three-sphere.
-/

open scoped Manifold ContDiff
open BordismB RibbonGraphB Set Function
open Canon (collarModel)
open DGGPR.StateSpace.SphereGluing (near far turnInv turnInv_turnInv)
open DGGPR.StateSpace.Complement (coords3_inversion ofCoords3_eq_zero_iff)

noncomputable section

namespace DefectTQFT.SpaceDomain

variable {S : ClosedOrientedManifold 2}
  (D : Canon.Manifold.CollaredDomain 2 S.toOther.carrier)
  (hD : Canon.IsOrientationReversing (S.toOther.orientation.prod Canon.ManifoldOrientation.real)
    (Canon.standardOrientation 3) D.collarMap)

include hD in
theorem preserves_reverse :
    Canon.IsOrientationPreserving
      (S.toOther.reverse.orientation.prod Canon.ManifoldOrientation.real)
      (Canon.standardOrientation 3) D.collarMap := by
  have e : S.toOther.reverse.orientation.prod Canon.ManifoldOrientation.real =
      -(S.toOther.orientation.prod Canon.ManifoldOrientation.real) :=
    Canon.ManifoldOrientation.ext (funext fun _ => Canon.prodOrientation_neg_left _ _)
  rw [e]
  intro q
  have h := Canon.preservesOrientationAt_neg_neg_iff.2 (hD q)
  rw [neg_neg] at h
  exact h

include hD in
theorem reverses_collar :
    Canon.IsOrientationReversing S.toOther.collarOrientation D.orientation D.collar := by
  have h := D.isOrientationPreserving_collar (S := S.toOther.reverse) (preserves_reverse D hD)
  rw [Canon.ClosedOrientedManifold.collarOrientation_reverse] at h
  intro p
  have h' := Canon.preservesOrientationAt_neg_neg_iff.2 (h p)
  rw [neg_neg] at h'
  exact h'

/-- The domain as a bordism from the empty surface. -/
def otherFilling : Canon.Bordism (Canon.ClosedOrientedManifold.empty 2) S.toOther where
  carrier := D.Space
  orientation := D.orientation
  inCollar := isEmptyElim
  outCollar := D.collar
  isOpenEmbedding_inCollar :=
    ⟨⟨⟨Subsingleton.elim _ _⟩, isEmptyElim⟩, by simp [range_eq_empty]⟩
  isOpenEmbedding_outCollar := D.isOpenEmbedding_collar
  isLocalDiffeomorph_inCollar := isEmptyElim
  isLocalDiffeomorph_outCollar := D.isLocalDiffeomorph_collar
  isOrientationPreserving_inCollar := isEmptyElim
  isOrientationReversing_outCollar := reverses_collar D hD
  disjoint_collars := by simp [range_eq_empty]
  boundary_eq := by simp [D.boundary_eq, Set.eq_empty_of_isEmpty]

/-- **The domain as a filling.** -/
@[reducible] def filling : BordismB (ClosedOrientedManifold.empty 2) S :=
  BordismB.ofOther (S := ClosedOrientedManifold.empty 2) (T := S) (otherFilling D hD)

/-- The filling is the domain, charted over the half-space. -/
def fillingDiffeomorph : D.Space ≃ₘ^∞⟮collarModel 2, 𝓡∂ (2 + 1)⟯ (filling D hD).carrier :=
  BordismB.ofOtherDiffeomorph (S := ClosedOrientedManifold.empty 2) (T := S) (otherFilling D hD)

/-- A point of the filling read in space. -/
def toSpace (w : (filling D hD).carrier) : ℝ × ℝ × ℝ :=
  Knot.coords3 (D.val ((fillingDiffeomorph D hD).symm w))

/-- **The collar of the filling is the collar of the domain.** -/
theorem toSpace_outCollar (u : EuclideanHalfSpace 1) (x : S.carrier) :
    toSpace D hD ((filling D hD).outCollar (u, x)) = Knot.coords3 (D.collarMap (x, u.1 0)) :=
  rfl

theorem injective_toSpace : Injective (toSpace D hD) :=
  Knot.coords3_injective.comp (D.val_injective.comp (fillingDiffeomorph D hD).symm.injective)

theorem contMDiff_toSpace : ContMDiff (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (toSpace D hD) :=
  (Knot.coords3.contMDiff.comp D.contMDiff_val).comp (fillingDiffeomorph D hD).symm.contMDiff

theorem range_toSpace : range (toSpace D hD) = Skein.ofCoords3 ⁻¹' D.carrier := by
  ext p
  constructor
  · rintro ⟨w, rfl⟩
    rw [mem_preimage, toSpace, Skein.ofCoords3_coords3]
    exact D.val_mem _
  · intro hp
    refine ⟨(fillingDiffeomorph D hD) ⟨Skein.ofCoords3 p, hp⟩, ?_⟩
    refine (congrArg (fun z => Knot.coords3 (D.val z))
      ((fillingDiffeomorph D hD).symm_apply_apply _)).trans ?_
    exact Skein.coords3_ofCoords3 p

/-- Reading in space preserves orientation. -/
theorem preserves_toSpace :
    (filling D hD).orientation.Preserves
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) (toSpace D hD) := by
  intro w
  let o := Manifold.Orientation.ofOther D.orientation
  have h1 : (filling D hD).orientation.PreservesAt o (fillingDiffeomorph D hD).symm w :=
    Manifold.ModelChange.preserves_equiv_symm
      (Manifold.contMDiffOn_euclideanProdHalfSpace collarCoords collarCoords_inr_zero 1 _)
      (Manifold.contMDiffOn_euclideanProdHalfSpace_symm collarCoords collarCoords_inr_zero 1 _)
      o w
  have h2 : o.PreservesAt (Manifold.Orientation.euclidean 3) D.val
      ((fillingDiffeomorph D hD).symm w) :=
    (Manifold.Orientation.preserves_toOther_iff o (Manifold.Orientation.euclidean 3) D.val).1 (by
      rw [Manifold.Orientation.toOther_euclidean]
      exact D.isOrientationPreserving_val) _
  have hd := (fillingDiffeomorph D hD).symm.mdifferentiable (by simp) w
  have hv : MDifferentiableAt (collarModel 2) (𝓡 3) D.val ((fillingDiffeomorph D hD).symm w) :=
    (D.contMDiff_val _).mdifferentiableAt (by simp)
  exact (CGP.UnitBall.preserves_coords3 _).comp (h2.comp h1 hv hd)
    (Knot.coords3.contMDiff.mdifferentiableAt (n := ∞) (by simp)) (hv.comp w hd)

/-- Reading in space is a local diffeomorphism off the end. -/
theorem isLocalDiffeomorphAt_toSpace {w : (filling D hD).carrier}
    (hw : w ∉ (filling D hD).outCollar '' {p | p.1.1 0 = 0}) :
    IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (toSpace D hD) w := by
  refine (((fillingDiffeomorph D hD).symm.isLocalDiffeomorph _).comp _ _
    (D.isLocalDiffeomorphAt_val ?_)).comp _ _
    ((ContinuousLinearEquiv.equivOfInverse Knot.coords3 Skein.ofCoords3 Skein.ofCoords3_coords3
      Skein.coords3_ofCoords3).toDiffeomorph.isLocalDiffeomorph _)
  rintro ⟨⟨x, s⟩, hs, e⟩
  obtain rfl : s = 0 := hs
  exact hw ⟨(0, x), rfl, (fillingDiffeomorph D hD).symm.injective
    (((fillingDiffeomorph D hD).symm_apply_apply _).trans e)⟩

section Outside

variable (h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ D.carrier)
  (h0' : (0 : EuclideanSpace ℝ (Fin 3)) ∉ range D.collarMap)

/-- The collared outside. -/
abbrev out : Canon.Manifold.CollaredDomain 2 S.toOther.carrier :=
  D.outside h0 h0'

include hD in
theorem preserves_out :
    Canon.IsOrientationPreserving (S.toOther.orientation.prod Canon.ManifoldOrientation.real)
      (Canon.standardOrientation 3) (out D h0 h0').collarMap := fun q => by
  have h := Canon.Manifold.CollaredDomain.isOrientationReversing_outside_collarMap
    (S := S.toOther.reverse) D (preserves_reverse D hD) h0 h0' q
  have e : S.toOther.reverse.orientation.prod Canon.ManifoldOrientation.real =
      -(S.toOther.orientation.prod Canon.ManifoldOrientation.real) :=
    Canon.ManifoldOrientation.ext (funext fun _ => Canon.prodOrientation_neg_left _ _)
  rw [e] at h
  exact Canon.preservesOrientationAt_neg_neg_iff.1 h

/-- The outside as a bordism to the empty surface. -/
def otherCofilling : Canon.Bordism S.toOther (Canon.ClosedOrientedManifold.empty 2) :=
  Canon.Manifold.CollaredDomain.cofilling (S := S.toOther) (out D h0 h0')
    (preserves_out D hD h0 h0')

/-- **The outside as a cofilling.** -/
@[reducible] def cofilling : BordismB S (ClosedOrientedManifold.empty 2) :=
  BordismB.ofOther (S := S) (T := ClosedOrientedManifold.empty 2) (otherCofilling D hD h0 h0')

/-- The cofilling is the outside, charted over the half-space. -/
def cofillingDiffeomorph :
    (out D h0 h0').Space ≃ₘ^∞⟮collarModel 2, 𝓡∂ (2 + 1)⟯ (cofilling D hD h0 h0').carrier :=
  BordismB.ofOtherDiffeomorph (S := S) (T := ClosedOrientedManifold.empty 2)
    (otherCofilling D hD h0 h0')

/-- A point of the cofilling read in space, through the inversion. -/
def toOutside (w : (cofilling D hD h0 h0').carrier) : ℝ × ℝ × ℝ :=
  Knot.coords3 ((out D h0 h0').val ((cofillingDiffeomorph D hD h0 h0').symm w))

/-- **The collar of the cofilling is the inverted collar of the domain.** -/
theorem toOutside_inCollar (u : EuclideanHalfSpace 1) (x : S.carrier) :
    toOutside D hD h0 h0' ((cofilling D hD h0 h0').inCollar (u, x)) =
      turnInv (Knot.coords3 (D.collarMap (x, -u.1 0))) := by
  rw [← coords3_inversion, Skein.ofCoords3_coords3]
  rfl

theorem injective_toOutside : Injective (toOutside D hD h0 h0') :=
  Knot.coords3_injective.comp
    ((out D h0 h0').val_injective.comp (cofillingDiffeomorph D hD h0 h0').symm.injective)

theorem contMDiff_toOutside :
    ContMDiff (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (toOutside D hD h0 h0') :=
  (Knot.coords3.contMDiff.comp (out D h0 h0').contMDiff_val).comp
    (cofillingDiffeomorph D hD h0 h0').symm.contMDiff

theorem range_toOutside :
    range (toOutside D hD h0 h0') =
      {q | q = 0 ∨ turnInv q ∉ Skein.ofCoords3 ⁻¹' D.inside} := by
  have key : ∀ p : ℝ × ℝ × ℝ, Skein.ofCoords3 p ∈ (out D h0 h0').carrier ↔
      p = 0 ∨ turnInv p ∉ Skein.ofCoords3 ⁻¹' D.inside := fun p => by
    show Skein.ofCoords3 p = 0 ∨ Canon.Tie.inversion (Skein.ofCoords3 p) ∉ D.inside ↔ _
    rw [ofCoords3_eq_zero_iff, mem_preimage, ← coords3_inversion, Skein.ofCoords3_coords3]
  ext p
  constructor
  · rintro ⟨w, rfl⟩
    rw [mem_ofPred_eq, ← key]
    rw [toOutside, Skein.ofCoords3_coords3]
    exact (out D h0 h0').val_mem _
  · intro hp
    refine ⟨(cofillingDiffeomorph D hD h0 h0') ⟨Skein.ofCoords3 p, (key p).2 hp⟩, ?_⟩
    refine (congrArg (fun z => Knot.coords3 ((out D h0 h0').val z))
      ((cofillingDiffeomorph D hD h0 h0').symm_apply_apply _)).trans ?_
    exact Skein.coords3_ofCoords3 p

/-- Reading the outside in space preserves orientation. -/
theorem preserves_toOutside :
    (cofilling D hD h0 h0').orientation.Preserves
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation)
      (toOutside D hD h0 h0') := by
  intro w
  let o := Manifold.Orientation.ofOther (out D h0 h0').orientation
  have h1 : (cofilling D hD h0 h0').orientation.PreservesAt o
      (cofillingDiffeomorph D hD h0 h0').symm w :=
    Manifold.ModelChange.preserves_equiv_symm
      (Manifold.contMDiffOn_euclideanProdHalfSpace collarCoords collarCoords_inr_zero 1 _)
      (Manifold.contMDiffOn_euclideanProdHalfSpace_symm collarCoords collarCoords_inr_zero 1 _)
      o w
  have h2 : o.PreservesAt (Manifold.Orientation.euclidean 3) (out D h0 h0').val
      ((cofillingDiffeomorph D hD h0 h0').symm w) :=
    (Manifold.Orientation.preserves_toOther_iff o (Manifold.Orientation.euclidean 3)
      (out D h0 h0').val).1 (by
        rw [Manifold.Orientation.toOther_euclidean]
        exact (out D h0 h0').isOrientationPreserving_val) _
  have hd := (cofillingDiffeomorph D hD h0 h0').symm.mdifferentiable (by simp) w
  have hv : MDifferentiableAt (collarModel 2) (𝓡 3) (out D h0 h0').val
      ((cofillingDiffeomorph D hD h0 h0').symm w) :=
    ((out D h0 h0').contMDiff_val _).mdifferentiableAt (by simp)
  exact (CGP.UnitBall.preserves_coords3 _).comp (h2.comp h1 hv hd)
    (Knot.coords3.contMDiff.mdifferentiableAt (n := ∞) (by simp)) (hv.comp w hd)

/-- Reading the outside in space is a local diffeomorphism off the end. -/
theorem isLocalDiffeomorphAt_toOutside {w : (cofilling D hD h0 h0').carrier}
    (hw : w ∉ (cofilling D hD h0 h0').inCollar '' {p | p.1.1 0 = 0}) :
    IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (toOutside D hD h0 h0') w := by
  refine (((cofillingDiffeomorph D hD h0 h0').symm.isLocalDiffeomorph _).comp _ _
    ((out D h0 h0').isLocalDiffeomorphAt_val ?_)).comp _ _
    ((ContinuousLinearEquiv.equivOfInverse Knot.coords3 Skein.ofCoords3 Skein.ofCoords3_coords3
      Skein.coords3_ofCoords3).toDiffeomorph.isLocalDiffeomorph _)
  rintro ⟨⟨x, s⟩, hs, e⟩
  obtain rfl : s = 0 := hs
  exact hw ⟨(0, x), rfl, (cofillingDiffeomorph D hD h0 h0').symm.injective
    (((cofillingDiffeomorph D hD h0 h0').symm_apply_apply _).trans e)⟩

/-- **The domain and its outside glue to the three-sphere.** -/
theorem isGluing :
    IsGluing (filling D hD) (cofilling D hD h0 h0') (BordismB.sphere 2)
      (near ∘ toSpace D hD) (far ∘ toOutside D hD h0 h0') := by
  set e := (ContinuousLinearEquiv.equivOfInverse Knot.coords3 Skein.ofCoords3
    Skein.ofCoords3_coords3 Skein.coords3_ofCoords3).toDiffeomorph
  refine DGGPR.StateSpace.SphereGluing.isGluing_sphere
    (c := fun q => Knot.coords3 (D.collarMap (q.2, -q.1)))
    (K := Skein.ofCoords3 ⁻¹' D.carrier) (U := Skein.ofCoords3 ⁻¹' D.inside)
    (preimage_mono sdiff_subset) (by rw [mem_preimage, map_zero]; exact D.zero_mem_inside h0 h0')
    ?_ (contMDiff_toSpace D hD).continuous (injective_toSpace D hD) (range_toSpace D hD)
    (fun w hw => ⟨isLocalDiffeomorphAt_toSpace D hD hw, preserves_toSpace D hD w⟩)
    (contMDiff_toOutside D hD h0 h0').continuous (injective_toOutside D hD h0 h0')
    (range_toOutside D hD h0 h0')
    (fun w hw => ⟨isLocalDiffeomorphAt_toOutside D hD h0 h0' hw,
      preserves_toOutside D hD h0 h0' w⟩)
    (fun y => ⟨?_, ?_⟩) ⟨1, one_pos, fun t y ht _ => ?_⟩
  · rintro p ⟨hp, hn⟩
    obtain ⟨⟨y, s⟩, hs, h⟩ : Skein.ofCoords3 p ∈ D.collarMap '' {q | q.2 = 0} := by
      by_contra h
      exact hn ⟨hp, h⟩
    obtain rfl : s = 0 := hs
    refine ⟨y, ?_⟩
    show Knot.coords3 (D.collarMap (y, -0)) = p
    rw [neg_zero, h, Skein.coords3_ofCoords3]
  · have hflip : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) ((𝓡 2).prod 𝓘(ℝ)) ∞
        (fun q : ℝ × S.carrier => (q.2, -q.1)) (0, y) :=
      ((Diffeomorph.prodComm 𝓘(ℝ, ℝ) (𝓡 2) ℝ S.carrier ∞).trans
        ((Diffeomorph.refl (𝓡 2) S.carrier ∞).prodCongr
          (ContinuousLinearEquiv.neg ℝ).toDiffeomorph)).isLocalDiffeomorph (0, y)
    exact (hflip.comp _ _ (D.isLocalDiffeomorph_collarMap _)).comp _ _ (e.isLocalDiffeomorph _)
  · show Skein.ofCoords3 (Knot.coords3 (D.collarMap (y, -0))) ∉ D.inside
    rw [Skein.ofCoords3_coords3, D.collarMap_mem_inside_iff]
    simp
  · rw [toSpace_outCollar, toOutside_inCollar,
      show (Manifold.halfLineMk t).1 0 = t from Manifold.halfLineCoord_mk_of_nonneg ht]
    exact ⟨congrArg (fun s => Knot.coords3 (D.collarMap (y, s))) (neg_neg t).symm, rfl⟩

end Outside

end DefectTQFT.SpaceDomain

end
