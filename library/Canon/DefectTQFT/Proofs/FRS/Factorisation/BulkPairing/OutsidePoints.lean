/-
Points of space outside a collared domain as points of its cofilling.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.BulkPairing.DomainFilling
import Canon.Lemmas.DefectTQFT.Manifold.CurveLift
import Canon.Lemmas.Manifold.TangentBundleModelSpaceMk

/-!
# Points outside a domain in its cofilling

A point of space which is neither the origin nor inside a collared domain is a point of the
cofilling of the domain.  In the three-sphere, read from the other pole, it lies where the point
lies read from the first one, and so do its tangent vectors.

## Main definitions

* `DefectTQFT.SpaceDomain.outerReading`: the cofilling read in the three-sphere.
* `DefectTQFT.SpaceDomain.outsidePoint`, `DefectTQFT.SpaceDomain.outsideVector`: points and
  vectors of space in the cofilling.

## Main results

* `DefectTQFT.SpaceDomain.outerReading_outsidePoint`, `DefectTQFT.SpaceDomain.outerReading_inCollar`.
* `DefectTQFT.SpaceDomain.mfderiv_outerReading_outsideVector`.
* `DefectTQFT.SpaceDomain.contMDiffOn_outsideVector`.
-/

open scoped Manifold ContDiff Topology
open BordismB RibbonGraphB Set Function
open Canon (collarModel)
open DGGPR.StateSpace.SphereGluing (near far turnInv turnInv_turnInv turnInv_ne_zero far_eq_near
  sq_sum_pos isLocalDiffeomorph_near isLocalDiffeomorph_far preservesAt_near preservesAt_far)

noncomputable section

namespace DefectTQFT.SpaceDomain

theorem contDiffAt_turnInv {p : ℝ × ℝ × ℝ} (hp : p ≠ 0) : ContDiffAt ℝ ∞ turnInv p := by
  have hs : p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≠ 0 := (sq_sum_pos hp).ne'
  unfold turnInv
  fun_prop (disch := exact hs)

theorem far_turnInv {q : ℝ × ℝ × ℝ} (hq : q ≠ 0) : far (turnInv q) = near q := by
  rw [far_eq_near (turnInv_ne_zero hq), turnInv_turnInv]

/-- A vector of space read from the other pole. -/
def farVector (p v : ℝ × ℝ × ℝ) : EuclideanSpace ℝ (Fin (2 + 1)) :=
  mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) far p v

theorem mfderiv_far_turnInv {p : ℝ × ℝ × ℝ} (hp : p ≠ 0) (v : ℝ × ℝ × ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) far (turnInv p) (fderiv ℝ turnInv p v) :
        EuclideanSpace ℝ (Fin (2 + 1))) =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) near p v := by
  have he : far ∘ turnInv =ᶠ[𝓝 p] near :=
    Filter.eventually_of_mem (isOpen_ne.mem_nhds hp) fun q hq => far_turnInv hq
  refine Eq.trans ?_ (DFunLike.congr_fun he.mfderiv_eq v)
  refine Eq.trans ?_ (mfderiv_comp_apply p (isLocalDiffeomorph_far.mdifferentiable (by simp) _)
    ((contDiffAt_turnInv hp).differentiableAt (by simp)).mdifferentiableAt v).symm
  rw [mfderiv_eq_fderiv]
  rfl

theorem preservesAt_turnInv {p : ℝ × ℝ × ℝ} (hp : p ≠ 0) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) turnInv p := by
  refine Manifold.Orientation.PreservesAt.of_comp_left (preservesAt_far _) ?_
    (isLocalDiffeomorph_far.mdifferentiable (by simp) _)
    ((contDiffAt_turnInv hp).differentiableAt (by simp)).mdifferentiableAt
  exact (preservesAt_near p).congr_of_eventuallyEq
    (Filter.eventually_of_mem (isOpen_ne.mem_nhds hp) fun q hq => (far_turnInv hq).symm)

variable {S : ClosedOrientedManifold 2} [Nonempty S.carrier]
  (D : Canon.Manifold.CollaredDomain 2 S.toOther.carrier)
  (hD : Canon.IsOrientationReversing (S.toOther.orientation.prod Canon.ManifoldOrientation.real)
    (Canon.standardOrientation 3) D.collarMap)
  (h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ D.carrier)
  (h0' : (0 : EuclideanSpace ℝ (Fin 3)) ∉ range D.collarMap)

/-- The points which are neither the origin nor inside the domain. -/
def offDomain : Set (ℝ × ℝ × ℝ) :=
  {q | q ≠ 0 ∧ Skein.ofCoords3 q ∉ D.inside}

omit [Nonempty S.carrier] in
theorem mem_offDomain_of_notMem_carrier {q : ℝ × ℝ × ℝ} (hq : Skein.ofCoords3 q ∉ D.carrier)
    (h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ D.carrier) : q ∈ offDomain D :=
  ⟨fun h => hq (by rw [h, map_zero]; exact h0), fun h => hq (sdiff_subset h)⟩

/-- The cofilling read in the three-sphere from the other pole. -/
def outerReading (w : (cofilling D hD h0 h0').carrier) : (BordismB.sphere 2).carrier :=
  far (toOutside D hD h0 h0' w)

/-- A point of space outside the domain as a point of the cofilling, with junk inside. -/
def outsidePoint (q : ℝ × ℝ × ℝ) : (cofilling D hD h0 h0').carrier :=
  have : Nonempty S.toOther.carrier := ‹Nonempty S.carrier›
  cofillingDiffeomorph D hD h0 h0' ((out D h0 h0').retract (Skein.ofCoords3 (turnInv q)))

variable {D hD h0 h0'}

theorem toOutside_outsidePoint {q : ℝ × ℝ × ℝ} (hq : q ∈ offDomain D) :
    toOutside D hD h0 h0' (outsidePoint D hD h0 h0' q) = turnInv q := by
  have : Nonempty S.toOther.carrier := ‹Nonempty S.carrier›
  obtain ⟨w, hw⟩ := (range_toOutside D hD h0 h0').ge
    (show turnInv q ∈ {p : ℝ × ℝ × ℝ | p = 0 ∨ turnInv p ∉ Skein.ofCoords3 ⁻¹' D.inside} from
      Or.inr (by rw [turnInv_turnInv]; exact hq.2))
  show Knot.coords3 ((out D h0 h0').val ((cofillingDiffeomorph D hD h0 h0').symm
    (cofillingDiffeomorph D hD h0 h0' _))) = _
  rw [Diffeomorph.symm_apply_apply, (out D h0 h0').val_retract, Skein.coords3_ofCoords3]
  rw [← hw, toOutside, Skein.ofCoords3_coords3]
  exact (out D h0 h0').val_mem _

theorem outerReading_outsidePoint {q : ℝ × ℝ × ℝ} (hq : q ∈ offDomain D) :
    outerReading D hD h0 h0' (outsidePoint D hD h0 h0' q) = near q := by
  rw [outerReading, toOutside_outsidePoint hq, far_turnInv hq.1]

omit [Nonempty S.carrier] in
theorem injective_outerReading : Injective (outerReading D hD h0 h0') :=
  DGGPR.StateSpace.SphereGluing.injective_far.comp (injective_toOutside D hD h0 h0')

omit [Nonempty S.carrier] in
theorem contMDiff_outerReading :
    ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ (outerReading D hD h0 h0') :=
  isLocalDiffeomorph_far.contMDiff.comp (contMDiff_toOutside D hD h0 h0')

omit [Nonempty S.carrier] in
/-- On the collar the cofilling is read as the collar of the domain, run backwards. -/
theorem outerReading_inCollar (u : EuclideanHalfSpace 1) (x : S.carrier) :
    outerReading D hD h0 h0' ((cofilling D hD h0 h0').inCollar (u, x)) =
      near (Knot.coords3 (D.collarMap (x, -u.1 0))) := by
  have hne : Knot.coords3 (D.collarMap (x, -u.1 0)) ≠ 0 := fun h =>
    h0' ⟨(x, -u.1 0), Knot.coords3_injective (h.trans (map_zero Knot.coords3).symm)⟩
  rw [outerReading, toOutside_inCollar, far_turnInv hne]

theorem outsidePoint_injOn : InjOn (outsidePoint D hD h0 h0') (offDomain D) := fun q hq q' hq' h => by
  have h' := congrArg (toOutside D hD h0 h0') h
  rw [toOutside_outsidePoint hq, toOutside_outsidePoint hq'] at h'
  have h'' := congrArg turnInv h'
  rwa [turnInv_turnInv, turnInv_turnInv] at h''

theorem contMDiffOn_outsidePoint :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (outsidePoint D hD h0 h0') (offDomain D) := by
  have : Nonempty S.toOther.carrier := ‹Nonempty S.carrier›
  refine (cofillingDiffeomorph D hD h0 h0').contMDiff.comp_contMDiffOn
    ((out D h0 h0').contMDiffOn_retract.comp
      (Skein.ofCoords3.contMDiff.comp_contMDiffOn fun q hq =>
        (contDiffAt_turnInv hq.1).contMDiffAt.contMDiffWithinAt) fun q hq => ?_)
  show Skein.ofCoords3 (turnInv q) ∈ (out D h0 h0').carrier
  rw [← toOutside_outsidePoint (hD := hD) (h0 := h0) (h0' := h0') hq,
    toOutside, Skein.ofCoords3_coords3]
  exact (out D h0 h0').val_mem _

omit [Nonempty S.carrier] in
theorem bijective_mfderiv_toOutside (w : (cofilling D hD h0 h0').carrier) :
    Bijective (mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) (toOutside D hD h0 h0') w) := by
  set e := (cofillingDiffeomorph D hD h0 h0').symm
  set L := ContinuousLinearEquiv.equivOfInverse Knot.coords3 Skein.ofCoords3
    Skein.ofCoords3_coords3 Skein.coords3_ofCoords3
  have hv : MDifferentiableAt (collarModel 2) (𝓡 3) (out D h0 h0').val (e w) :=
    ((out D h0 h0').contMDiff_val _).mdifferentiableAt (by simp)
  have he : MDifferentiableAt (𝓡∂ (2 + 1)) (collarModel 2) e w :=
    e.mdifferentiable (by simp) _
  show Bijective (mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) (L ∘ ((out D h0 h0').val ∘ e)) w)
  rw [mfderiv_comp w L.differentiableAt.mdifferentiableAt (hv.comp w he), mfderiv_comp w hv he,
    mfderiv_eq_fderiv, L.fderiv]
  exact L.bijective.comp (((out D h0 h0').bijective_differential_val _).comp
    ((e.isLocalDiffeomorph w).bijective_mfderiv (by simp)))

omit [Nonempty S.carrier] in
theorem mfderiv_outerReading (w : (cofilling D hD h0 h0').carrier)
    (v : TangentSpace (𝓡∂ (2 + 1)) w) :
    (mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (outerReading D hD h0 h0') w v :
        EuclideanSpace ℝ (Fin (2 + 1))) =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) far (toOutside D hD h0 h0' w)
        (mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) (toOutside D hD h0 h0') w v) :=
  mfderiv_comp_apply w (isLocalDiffeomorph_far.mdifferentiable (by simp) _)
    ((contMDiff_toOutside D hD h0 h0').mdifferentiableAt (by simp)) v

omit [Nonempty S.carrier] in
theorem injective_mfderiv_outerReading (w : (cofilling D hD h0 h0').carrier) :
    Injective (mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (outerReading D hD h0 h0') w) := fun a b h => by
  have h' := (mfderiv_outerReading w a).symm.trans (h.trans (mfderiv_outerReading w b))
  exact (bijective_mfderiv_toOutside w).injective
    (((isLocalDiffeomorph_far _).bijective_mfderiv (by simp)).injective h')

variable (D hD h0 h0')

/-- A vector of space at a point outside as a vector of the cofilling. -/
def outsideVector (q v : ℝ × ℝ × ℝ) :
    TangentSpace (𝓡∂ (2 + 1)) (outsidePoint D hD h0 h0' q) :=
  surjInv (bijective_mfderiv_toOutside (outsidePoint D hD h0 h0' q)).surjective
    (fderiv ℝ turnInv q v : ℝ × ℝ × ℝ)

variable {D hD h0 h0'}

theorem mfderiv_toOutside_outsideVector (q v : ℝ × ℝ × ℝ) :
    (mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) (toOutside D hD h0 h0') (outsidePoint D hD h0 h0' q)
      (outsideVector D hD h0 h0' q v) : ℝ × ℝ × ℝ) = fderiv ℝ turnInv q v :=
  surjInv_eq (bijective_mfderiv_toOutside (outsidePoint D hD h0 h0' q)).surjective _

theorem farVector_outsideVector {q : ℝ × ℝ × ℝ} (hq : q ∈ offDomain D) (v : ℝ × ℝ × ℝ) :
    farVector (toOutside D hD h0 h0' (outsidePoint D hD h0 h0' q))
        (mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) (toOutside D hD h0 h0')
          (outsidePoint D hD h0 h0' q) (outsideVector D hD h0 h0' q v)) =
      farVector (turnInv q) (fderiv ℝ turnInv q v) :=
  congrArg₂ farVector (toOutside_outsidePoint hq) (mfderiv_toOutside_outsideVector q v)

/-- **The vectors outside are read as those of space.** -/
theorem mfderiv_outerReading_outsideVector {q : ℝ × ℝ × ℝ} (hq : q ∈ offDomain D)
    (v : ℝ × ℝ × ℝ) :
    (mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (outerReading D hD h0 h0') (outsidePoint D hD h0 h0' q)
        (outsideVector D hD h0 h0' q v) : EuclideanSpace ℝ (Fin (2 + 1))) =
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) near q v : EuclideanSpace ℝ (Fin (2 + 1))) :=
  (mfderiv_outerReading (outsidePoint D hD h0 h0' q) (outsideVector D hD h0 h0' q v) :).trans
    ((farVector_outsideVector hq v).trans (mfderiv_far_turnInv hq.1 v))

theorem outsideVector_add (q v w : ℝ × ℝ × ℝ) :
    outsideVector D hD h0 h0' q (v + w) =
      outsideVector D hD h0 h0' q v + outsideVector D hD h0 h0' q w :=
  (bijective_mfderiv_toOutside (outsidePoint D hD h0 h0' q)).injective (by
    rw [map_add, mfderiv_toOutside_outsideVector, mfderiv_toOutside_outsideVector,
      mfderiv_toOutside_outsideVector, map_add]
    rfl)

theorem outsideVector_smul (q v : ℝ × ℝ × ℝ) (c : ℝ) :
    outsideVector D hD h0 h0' q (c • v) = c • outsideVector D hD h0 h0' q v :=
  (bijective_mfderiv_toOutside (outsidePoint D hD h0 h0' q)).injective (by
    rw [map_smul, mfderiv_toOutside_outsideVector, mfderiv_toOutside_outsideVector, map_smul]
    rfl)

theorem injective_outsideVector {q : ℝ × ℝ × ℝ} (hq : q ∈ offDomain D) :
    Injective (outsideVector D hD h0 h0' q) := fun a b h => by
  have h' := congrArg (mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (outerReading D hD h0 h0')
    (outsidePoint D hD h0 h0' q)) h
  exact ((isLocalDiffeomorph_near q).bijective_mfderiv (by simp)).injective
    ((mfderiv_outerReading_outsideVector hq a).symm.trans
      (h'.trans (mfderiv_outerReading_outsideVector hq b)))

/-- Smooth vectors along a smooth curve outside are smooth in the cofilling. -/
theorem contMDiffOn_outsideVector {c v : ℝ → ℝ × ℝ × ℝ} {K : Set ℝ} (hc : ContDiffOn ℝ ∞ c K)
    (hv : ContDiffOn ℝ ∞ v K) (hK : MapsTo c K (offDomain D)) :
    ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)).tangent ∞
      (fun s => (⟨outsidePoint D hD h0 h0' (c s), outsideVector D hD h0 h0' (c s) (v s)⟩ :
        TangentBundle (𝓡∂ (2 + 1)) (cofilling D hD h0 h0').carrier)) K := by
  refine Manifold.contMDiffOn_vector_of_comp_bijective (I := 𝓡∂ (2 + 1))
    (J := 𝓘(ℝ, ℝ × ℝ × ℝ)) (f := toOutside D hD h0 h0') (contMDiff_toOutside D hD h0 h0')
    bijective_mfderiv_toOutside (contMDiffOn_outsidePoint.comp hc.contMDiffOn hK) ?_
  refine Manifold.contMDiffOn_tangentBundle_modelSpace_mk_iff.2
    ⟨(contMDiff_toOutside D hD h0 h0').comp_contMDiffOn
      (contMDiffOn_outsidePoint.comp hc.contMDiffOn hK), ?_⟩
  refine ContMDiffOn.congr (f := fun s => fderiv ℝ turnInv (c s) (v s)) ?_
    fun s _ => mfderiv_toOutside_outsideVector _ _
  refine ContDiffOn.contMDiffOn ?_
  intro s hs
  exact (((contDiffAt_turnInv (hK hs).1).fderiv_right (m := ∞) (by simp)).comp_contDiffWithinAt s
    (hc s hs)).clm_apply (hv s hs)

/-- The velocity of a curve outside. -/
theorem mfderivWithin_outsidePoint {c : ℝ → ℝ × ℝ × ℝ} {K : Set ℝ} (hc : Differentiable ℝ c)
    (hu : UniqueDiffOn ℝ K) (hK : MapsTo c K (offDomain D)) {s : ℝ} (hs : s ∈ K) :
    mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => outsidePoint D hD h0 h0' (c s)) K s (1 : ℝ) =
      outsideVector D hD h0 h0' (c s) (deriv c s) := by
  refine (bijective_mfderiv_toOutside (outsidePoint D hD h0 h0' (c s))).injective ?_
  rw [mfderiv_toOutside_outsideVector]
  have hu' : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) K s :=
    uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (hu s hs)
  have hP : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1))
      (fun s => outsidePoint D hD h0 h0' (c s)) K s :=
    ((contMDiffOn_outsidePoint _ (hK hs)).mdifferentiableWithinAt (by simp)).comp s
      (hc s).mdifferentiableAt.mdifferentiableWithinAt hK
  have h := mfderiv_comp_mfderivWithin s
    ((contMDiff_toOutside D hD h0 h0').mdifferentiableAt (by simp)) hP hu'
  refine (DFunLike.congr_fun h (1 : ℝ)).symm.trans ?_
  rw [mfderivWithin_congr (f := turnInv ∘ c)
    (f₁ := toOutside D hD h0 h0' ∘ fun s => outsidePoint D hD h0 h0' (c s))
    (fun t ht => toOutside_outsidePoint (hK ht)) (toOutside_outsidePoint (hK hs)),
    mfderivWithin_eq_fderivWithin]
  have hd := ((contDiffAt_turnInv (hK hs).1).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
    s (hc s).hasDerivAt
  exact (fderivWithin_derivWithin (f := turnInv ∘ c)).trans
    (hd.hasDerivWithinAt.derivWithin (hu s hs))

variable (h0)

omit [Nonempty S.carrier] in
theorem isOpen_notMem_carrier : IsOpen {q : ℝ × ℝ × ℝ | Skein.ofCoords3 q ∉ D.carrier} :=
  D.isCompact_carrier.isClosed.isOpen_compl.preimage Skein.ofCoords3.continuous

theorem mdifferentiableAt_outsidePoint {q : ℝ × ℝ × ℝ} (hq : Skein.ofCoords3 q ∉ D.carrier) :
    MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (outsidePoint D hD h0 h0') q :=
  ((contMDiffOn_outsidePoint _ (mem_offDomain_of_notMem_carrier D hq h0)).mono
    fun p hp => mem_offDomain_of_notMem_carrier D hp h0).contMDiffAt
      ((isOpen_notMem_carrier (D := D)).mem_nhds hq) |>.mdifferentiableAt (by simp)

/-- Off the domain the differential of the point of the cofilling gives its vectors. -/
theorem mfderiv_outsidePoint {q : ℝ × ℝ × ℝ} (hq : Skein.ofCoords3 q ∉ D.carrier)
    (v : ℝ × ℝ × ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (outsidePoint D hD h0 h0') q v =
      outsideVector D hD h0 h0' q v := by
  refine (bijective_mfderiv_toOutside (outsidePoint D hD h0 h0' q)).injective ?_
  rw [mfderiv_toOutside_outsideVector]
  refine (mfderiv_comp_apply q ((contMDiff_toOutside D hD h0 h0').mdifferentiableAt (by simp))
    (mdifferentiableAt_outsidePoint h0 hq) v).symm.trans ?_
  have he : toOutside D hD h0 h0' ∘ outsidePoint D hD h0 h0' =ᶠ[𝓝 q] turnInv :=
    Filter.eventually_of_mem ((isOpen_notMem_carrier (D := D)).mem_nhds hq) fun p hp =>
      toOutside_outsidePoint (mem_offDomain_of_notMem_carrier D hp h0)
  rw [he.mfderiv_eq, mfderiv_eq_fderiv]
  rfl

theorem preservesAt_outsidePoint {q : ℝ × ℝ × ℝ} (hq : Skein.ofCoords3 q ∉ D.carrier) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      (cofilling D hD h0 h0').orientation (outsidePoint D hD h0 h0') q := by
  have hq' := mem_offDomain_of_notMem_carrier D hq h0
  refine Manifold.Orientation.PreservesAt.of_comp_left (preserves_toOutside D hD h0 h0' _) ?_
    ((contMDiff_toOutside D hD h0 h0').mdifferentiableAt (by simp))
    (mdifferentiableAt_outsidePoint h0 hq)
  exact (preservesAt_turnInv hq'.1).congr_of_eventuallyEq
    (Filter.eventually_of_mem ((isOpen_notMem_carrier (D := D)).mem_nhds hq) fun p hp =>
      (toOutside_outsidePoint (mem_offDomain_of_notMem_carrier D hp h0)).symm)

/-- The points off the domain are inside the cofilling, those of its surface on the end. -/
theorem outsidePoint_interior_iff {q : ℝ × ℝ × ℝ} (hq : q ∈ offDomain D) :
    outsidePoint D hD h0 h0' q ∈ (𝓡∂ (2 + 1)).interior (cofilling D hD h0 h0').carrier ↔
      Skein.ofCoords3 q ∉ D.carrier := by
  refine (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).trans ?_
  have hb : (𝓡∂ (2 + 1)).boundary (cofilling D hD h0 h0').carrier =
      (cofilling D hD h0 h0').inCollar '' {p | p.1.1 0 = 0} := by
    rw [(cofilling D hD h0 h0').boundary_eq]
    ext z
    exact ⟨fun h => h.resolve_right fun ⟨p, _, _⟩ => isEmptyElim p.2, Or.inl⟩
  show outsidePoint D hD h0 h0' q ∉ (𝓡∂ (2 + 1)).boundary (cofilling D hD h0 h0').carrier ↔ _
  rw [hb]
  refine ⟨fun h hc => h ?_, ?_⟩
  · obtain ⟨⟨x, t⟩, ht, he⟩ : Skein.ofCoords3 q ∈ D.collarMap '' {p | p.2 = 0} := by
      by_contra hn
      exact hq.2 ⟨hc, hn⟩
    obtain rfl : t = 0 := ht
    refine ⟨(0, x), rfl, injective_outerReading (D := D) (hD := hD) (h0 := h0) (h0' := h0') ?_⟩
    rw [outerReading_inCollar, outerReading_outsidePoint hq]
    rw [show (-(0 : EuclideanHalfSpace 1).1 0 : ℝ) = 0 from neg_zero, he, Skein.coords3_ofCoords3]
  · rintro hn ⟨⟨u, x⟩, hu, he⟩
    have h := congrArg (outerReading D hD h0 h0') he
    rw [outerReading_inCollar, outerReading_outsidePoint hq, show u.1 0 = 0 from hu, neg_zero] at h
    refine hn ?_
    rw [← DGGPR.StateSpace.SphereGluing.injective_near h, Skein.ofCoords3_coords3]
    exact (D.mem_carrier_iff _).2 le_rfl

end DefectTQFT.SpaceDomain

end
