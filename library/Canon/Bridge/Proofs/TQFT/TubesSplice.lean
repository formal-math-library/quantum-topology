/-
Two exteriors of several tubes glued along their tori.
-/
import Canon.Other.Proofs.Lemmas.Manifold.GlueOrientation
import Canon.Other.Proofs.Lemmas.Manifold.TubeStretch
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.Neck.Gluing
import Canon.Other.Proofs.Lemmas.TQFT.TubeExterior.Blowup
import Canon.Other.Proofs.Lemmas.TQFT.TubeExterior.Splice
import Canon.Other.Proofs.TQFT.BordismReversal

/-!
# Two exteriors of several tubes glued along their tori

The case of several tubes of `Canon.TubeExterior.exists_diffeomorph_blowup_splice`: two closed
manifolds with equally many tubes and maps of the exteriors of the cores to a third, matching the
punctured tubes by inverting the radius, present the third as the exterior of the first tubes,
turned round, glued to that of the second.

## Main definitions

* `Canon.TubeExterior.tubesBlowup`: the exterior of tubes in a closed manifold as a bordism out of
  their tori;
* `Canon.TubeExterior.stretchedTubesMap`: a map of the exterior of the cores, read on the blown up
  tubes through the stretching.

## Main results

* `Canon.TubeExterior.exists_diffeomorph_tubesBlowup_splice`
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Canon.TubeExterior

open Canon.Manifold (halfLineCoord halfLineMk stretchedRadius)

variable {k : ℕ} [Nonempty (Fin k)]
  {W : Bordism (ClosedOrientedManifold.empty 2) (ClosedOrientedManifold.empty 2)}
  {τ : Fin k → Circle × ℂ → W.carrier} (h : IsFramedLinkTubes W.orientation τ)

omit [Nonempty (Fin k)] in
theorem range_subset_interior_tubes (i : Fin k) :
    range (τ i) ⊆ (collarModel 2).interior W.carrier := fun w _ => mem_interior_closed w

/-- The blown up tubes of a closed manifold, a bordism out of the tori. -/
abbrev tubesBlowup : Bordism (tori k) (ClosedOrientedManifold.empty 2) :=
  blowup W (Equiv.refl (Fin k)) h range_subset_interior_tubes

/-- The stretching carried to the manifold along the tubes. -/
def pushStretchTubes (θ : Fin k → Circle × ℂ → W.carrier) : W.carrier → W.carrier :=
  Function.extend (fun z : Fin k × (Circle × ℂ) => θ z.1 z.2)
    (fun z => θ z.1 (stretchPoint z.2)) id

omit [Nonempty (Fin k)] in
include h in
/-- A point of the manifold is one point of one tube at most. -/
theorem injective_uncurry_tubes : Injective fun z : Fin k × (Circle × ℂ) => τ z.1 z.2 := by
  rintro ⟨i, p⟩ ⟨j, q⟩ e
  obtain rfl : i = j := by
    by_contra hij
    exact disjoint_left.1 (h.disjoint hij) ⟨p, rfl⟩ ⟨q, (e : τ i p = τ j q).symm⟩
  exact congrArg (Prod.mk i) ((h.isEmbeddedTubeFamily.isOpenEmbedding i).injective e)

omit [Nonempty (Fin k)] in
include h in
theorem pushStretchTubes_apply_tube (i : Fin k) (p : Circle × ℂ) :
    pushStretchTubes τ (τ i p) = τ i (stretchPoint p) :=
  (injective_uncurry_tubes h).extend_apply _ _ (i, p)

/-- The stretched radius over a point of the collar of the tori. -/
def stretchTori (b : (tori k).carrier × ℝ) : Circle × ℂ :=
  tubePolar ((toriIndex b.1).2, halfLineMk (stretchedRadius b.2))

omit [Nonempty (Fin k)] in
@[simp] theorem norm_stretchTori_snd (b : (tori k).carrier × ℝ) :
    ‖(stretchTori b).2‖ = stretchedRadius b.2 := by
  simp [stretchTori, (Manifold.stretchedRadius_pos b.2).le]

variable {N : Type*}

/-- A point of the signed collar of the tori in the manifold, by the stretching. -/
def collarPoint (τ : Fin k → Circle × ℂ → W.carrier) (b : (tori k).carrier × ℝ) : W.carrier :=
  τ (toriIndex b.1).1 (stretchTori b)

/-- A map of the exterior of the cores read on the blown up tubes through the stretching. -/
def stretchedTubesMap (f : W.carrier → N) : (tubesBlowup h).carrier → N :=
  Sum.elim (fun a : exterior W h => f (pushStretchTubes τ a.1))
    fun b => f (collarPoint τ (b.1.1, halfLineCoord b.1.2))

variable {f : W.carrier → N}

omit [Nonempty (Fin k)] in
include h in
theorem pushStretchTubes_of_notMem {w : W.carrier} (hw : ∀ i, w ∉ τ i '' {p | ‖p.2‖ < 2}) :
    pushStretchTubes τ w = w := by
  by_cases hr : ∃ z : Fin k × (Circle × ℂ), τ z.1 z.2 = w
  · obtain ⟨⟨i, p⟩, rfl⟩ := hr
    rw [pushStretchTubes_apply_tube h, stretchPoint_of_le (not_lt.1 fun hp => hw i ⟨p, hp, rfl⟩)]
  · exact extend_apply' _ _ _ hr

theorem stretchedTubesMap_left (a : exterior W h) :
    stretchedTubesMap h f (OpenGluing.left (gluingMap W (Equiv.refl _) h) a) =
      f (pushStretchTubes τ a.1) :=
  rfl

theorem stretchedTubesMap_right (b : (tori k).Collar) :
    stretchedTubesMap h f (OpenGluing.right (gluingMap W (Equiv.refl _) h) b) =
      f (collarPoint τ (b.1, halfLineCoord b.2)) := by
  by_cases hb : b ∈ (gluingMap W (Equiv.refl _) h).source
  · rw [OpenGluing.right_of_mem hb, stretchedTubesMap_left, gluingMap_apply]
    induction b using forall_collar with | h i p t => ?_
    rw [coe_polarMap_toriIncl W _ h i p hb, Equiv.refl_apply, pushStretchTubes_apply_tube h,
      stretchPoint_tubePolar p hb]
    simp [collarPoint, stretchTori]
  · rw [OpenGluing.right_of_notMem hb]
    rfl

theorem stretchedTubesMap_inCollar (y : (tori k).carrier) {s : ℝ} (h0 : 0 ≤ s) (hs : s ≤ 1 / 8) :
    stretchedTubesMap h f ((tubesBlowup h).inCollar (y, halfLineMk s)) =
      f (collarPoint τ (y, s)) := by
  show stretchedTubesMap h f (OpenGluing.right _ (y, Manifold.shrinkCoord 1 (halfLineMk s))) = _
  rw [Manifold.shrinkCoord_of_le one_pos (by simp [h0]; linarith), stretchedTubesMap_right]
  simp [h0]

/-- A point of the blown up tubes is one off the tubes or one of the collar. -/
theorem exists_outside_or_right_tubes (x : (tubesBlowup h).carrier) :
    (∃ a : exterior W h, (∀ i, a.1 ∉ range (τ i)) ∧ OpenGluing.left _ a = x) ∨
      ∃ b, OpenGluing.right (gluingMap W (Equiv.refl _) h) b = x := by
  obtain ⟨a, rfl⟩ | ⟨b, -, rfl⟩ := OpenGluing.exists_left_or_right x
  · by_cases hr : ∃ i, a.1 ∈ range (τ i)
    · obtain ⟨i, w, hw⟩ := hr
      have hw0 : w.2 ≠ 0 := h.isEmbeddedTubeFamily.mem_coresExterior_iff.1 (hw ▸ a.2)
      obtain ⟨q, hq⟩ := exists_tubePolar_eq hw0
      have hpos : 0 < halfLineCoord (halfLineMk ‖w.2‖) := by simp [hw0]
      refine .inr ⟨(toriIncl i q, halfLineMk ‖w.2‖), ?_⟩
      rw [OpenGluing.right_of_mem hpos]
      refine congrArg _ (Subtype.ext ?_)
      rw [gluingMap_apply, coe_polarMap_toriIncl W _ h i q hpos, Equiv.refl_apply, hq, hw]
    · exact .inl ⟨a, not_exists.1 hr, rfl⟩
  · exact .inr ⟨b, rfl⟩

omit [Nonempty (Fin k)] in
theorem pushStretchTubes_of_notMem_range {w : W.carrier} (hw : ∀ i, w ∉ range (τ i)) :
    pushStretchTubes τ w = w :=
  extend_apply' _ _ _ fun ⟨z, hz⟩ => hw z.1 ⟨z.2, hz⟩

omit [Nonempty (Fin k)] in
include h in
theorem collarPoint_mem_coresExterior (b : (tori k).carrier × ℝ) :
    collarPoint τ b ∈ coresExterior τ :=
  h.isEmbeddedTubeFamily.mem_coresExterior_iff.2 (norm_ne_zero_iff.1
    (by rw [norm_stretchTori_snd]; exact (Manifold.stretchedRadius_pos _).ne'))

/-- The stretched map is injective if the map is so off the core. -/
theorem injective_stretchedTubesMap (hfi : InjOn f (coresExterior τ)) :
    Injective (stretchedTubesMap h f) := fun x y e => by
  obtain ⟨a, ha, rfl⟩ | ⟨b, rfl⟩ := exists_outside_or_right_tubes h x <;>
    obtain ⟨a', ha', rfl⟩ | ⟨b', rfl⟩ := exists_outside_or_right_tubes h y
  · rw [stretchedTubesMap_left, stretchedTubesMap_left, pushStretchTubes_of_notMem_range ha,
      pushStretchTubes_of_notMem_range ha'] at e
    exact congrArg _ (Subtype.ext (hfi a.2 a'.2 e))
  · rw [stretchedTubesMap_left, stretchedTubesMap_right, pushStretchTubes_of_notMem_range ha] at e
    exact absurd ⟨_, (hfi a.2 (collarPoint_mem_coresExterior h _) e).symm⟩ (ha _)
  · rw [stretchedTubesMap_left, stretchedTubesMap_right, pushStretchTubes_of_notMem_range ha'] at e
    exact absurd ⟨_, hfi (collarPoint_mem_coresExterior h _) a'.2 e⟩ (ha' _)
  · rw [stretchedTubesMap_right, stretchedTubesMap_right] at e
    obtain ⟨hi, e'⟩ := Prod.ext_iff.1 (injective_uncurry_tubes h
      (a₁ := ((toriIndex b.1).1, stretchTori (b.1, halfLineCoord b.2)))
      (a₂ := ((toriIndex b'.1).1, stretchTori (b'.1, halfLineCoord b'.2)))
      (hfi (collarPoint_mem_coresExterior h _) (collarPoint_mem_coresExterior h _) e))
    obtain ⟨hp, ht⟩ := Prod.ext_iff.1 (injOn_tubePolar
      (x₁ := ((toriIndex b.1).2, _)) (by simp [Manifold.stretchedRadius_pos])
      (x₂ := ((toriIndex b'.1).2, _)) (by simp [Manifold.stretchedRadius_pos]) e')
    have ht' := congrArg halfLineCoord ht
    simp only [Manifold.halfLineCoord_mk, max_eq_left (Manifold.stretchedRadius_pos _).le] at ht'
    refine congrArg _ (Prod.ext ?_ (Manifold.halfLineCoord_injective
      (Manifold.strictMono_stretchedRadius.injective ht')))
    dsimp only at hi
    rw [← toriIncl_toriIndex b.1, ← toriIncl_toriIndex b'.1, hi]
    exact congrArg _ hp

/-- The stretched map reaches the image of what lies at radius one or more. -/
theorem range_stretchedTubesMap : range (stretchedTubesMap h f) = f '' (openUnitTubes τ)ᶜ := by
  refine Subset.antisymm (range_subset_iff.2 fun x => ?_) ?_
  · obtain ⟨a, ha, rfl⟩ | ⟨b, rfl⟩ := exists_outside_or_right_tubes h x
    · rw [stretchedTubesMap_left, pushStretchTubes_of_notMem_range ha]
      refine ⟨a.1, fun hm => ?_, rfl⟩
      obtain ⟨i, p, -, hp⟩ := mem_iUnion.1 hm
      exact ha i ⟨p, hp⟩
    · rw [stretchedTubesMap_right]
      refine ⟨_, fun hm => ?_, rfl⟩
      obtain ⟨i, p, hp, he⟩ := mem_iUnion.1 hm
      obtain ⟨-, rfl⟩ := Prod.ext_iff.1 (injective_uncurry_tubes h (a₁ := (i, p))
        (a₂ := ((toriIndex b.1).1, stretchTori (b.1, halfLineCoord b.2))) he)
      exact (not_lt.2 ((Manifold.stretchedRadius_zero).ge.trans
        (Manifold.strictMono_stretchedRadius.monotone (Manifold.halfLineCoord_nonneg b.2))))
        (by simpa using hp)
  · rintro _ ⟨w, hw, rfl⟩
    by_cases hr : ∃ i, w ∈ range (τ i)
    · obtain ⟨i, p, rfl⟩ := hr
      have hp : 1 ≤ ‖p.2‖ := not_lt.1 fun hp => hw (mem_iUnion.2 ⟨i, p, hp, rfl⟩)
      obtain ⟨q, hq⟩ := exists_tubePolar_eq (w := p) (norm_ne_zero_iff.1 (by linarith))
      obtain ⟨s, hs0, hs⟩ : ∃ s, 0 ≤ s ∧ stretchedRadius s = ‖p.2‖ := by
        rcases hp.eq_or_lt with hp | hp
        · exact ⟨0, le_rfl, Manifold.stretchedRadius_zero.trans hp⟩
        · exact (Manifold.exists_stretchedRadius_eq hp).imp fun s hs => ⟨hs.1.le, hs.2⟩
      refine ⟨OpenGluing.right _ (toriIncl i q, halfLineMk s), ?_⟩
      rw [stretchedTubesMap_right]
      simp [collarPoint, stretchTori, hs0, hs, hq]
    · refine ⟨OpenGluing.left _ ⟨w, fun hc => hr ?_⟩, ?_⟩
      · obtain ⟨i, z, hz⟩ := mem_iUnion.1 hc
        exact ⟨i, (z, 0), hz⟩
      · rw [stretchedTubesMap_left, pushStretchTubes_of_notMem_range (not_exists.1 hr)]

/-! ### Smoothness -/

open TubePolar (chartMap)

/-- The coordinates in which the stretching is read: an angle pair and a signed height. -/
def toriPoint (i : Fin k) (v : TorusTranslation.PlaneLine) : (tori k).carrier × ℝ :=
  (toriIncl i (FlatTorus.quot v.1), v.2)

omit [Nonempty (Fin k)] in
theorem collarPoint_toriPoint (i : Fin k) (v : TorusTranslation.PlaneLine) :
    collarPoint τ (toriPoint i v) =
      τ i (tubePolar (chartMap (Prod.map id stretchedRadius v))) := by
  simp [collarPoint, stretchTori, toriPoint, chartMap, Prod.map]

variable [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  (hf : ∀ w ∈ coresExterior τ, IsLocalDiffeomorphAt (collarModel 2) (𝓡 3) ∞ f w)
  {oN : ManifoldOrientation (𝓡 3) N}
  (ho : ∀ w ∈ coresExterior τ, PreservesOrientationAt W.orientation oN f w)

omit [Nonempty (Fin k)] in
omit [IsManifold (𝓡 3) ∞ N] in
include h hf in
theorem isLocalDiffeomorphAt_comp_toriPoint (i : Fin k) (v : TorusTranslation.PlaneLine) :
    IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞
      (fun u => f (collarPoint τ (toriPoint i u))) v := by
  have hr : 0 < stretchedRadius v.2 := Manifold.stretchedRadius_pos _
  refine ((((((Diffeomorph.refl (𝓡 2) (EuclideanSpace ℝ (Fin 2)) ∞).isLocalDiffeomorph v.1).prodMap
    (Manifold.isLocalDiffeomorph_stretchedRadius v.2)).comp _ _
      (TubePolar.isLocalDiffeomorphAt_chartMap (p := Prod.map id stretchedRadius v) hr)).comp _ _
    (isLocalDiffeomorphAt_tubePolar (by simpa [chartMap] using hr))).comp _ _
    (((h.tube i).isLocalDiffeomorph _).comp _ _ (hf _ ?_))).congr_of_eventuallyEq
      (Eventually.of_forall fun u => congrArg f (collarPoint_toriPoint i u))
  exact h.isEmbeddedTubeFamily.mem_coresExterior_iff.2 (tubePolar_snd_ne_zero
    (by simpa [chartMap] using hr))

omit [Nonempty (Fin k)] in
omit [IsManifold (𝓡 3) ∞ N] in
include h hf in
/-- The map of the signed collar of the torus is a local diffeomorphism. -/
theorem isLocalDiffeomorph_collarPoint :
    IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ fun b => f (collarPoint τ b) := by
  rintro ⟨y, s⟩
  obtain ⟨i, p, rfl⟩ := exists_toriIncl_eq y
  rw [show ((toriIncl i p, s) : (tori k).carrier × ℝ) = toriPoint i (FlatTorus.lift p, s) by
    simp [toriPoint, FlatTorus.quot_lift]]
  exact IsLocalDiffeomorphAt.of_comp_right
    (((TorusTranslation.isLocalDiffeomorph_quot _).comp _ _
        (isLocalDiffeomorph_toriIncl i _)).prodMap
      ((Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph s))
    (isLocalDiffeomorphAt_comp_toriPoint h hf i (FlatTorus.lift p, s))

include h hf ho in
/-- Off its boundary the stretched map is an orientation preserving local diffeomorphism. -/
theorem isLocalDiffeomorphAt_and_preservesOrientationAt_stretchedTubesMap
    {x : (tubesBlowup h).carrier} (hx : ∀ y, (tubesBlowup h).inCollar (y, 0) ≠ x) :
    IsLocalDiffeomorphAt (collarModel 2) (𝓡 3) ∞ (stretchedTubesMap h f) x ∧
      PreservesOrientationAt (tubesBlowup h).orientation oN (stretchedTubesMap h f) x := by
  set Φ := gluingMap W (Equiv.refl _) h
  have hleft : IsOrientationPreserving (W.orientation.restrict (exterior W h))
      (tubesBlowup h).orientation (OpenGluing.left Φ) :=
    OpenGluing.isOrientationPreserving_left (preservesOrientationAt_gluingMap W (Equiv.refl _) h)
  obtain ⟨a, rfl⟩ | ⟨b, hb, rfl⟩ := OpenGluing.exists_left_or_right x
  swap
  · refine absurd ?_ (hx b.1)
    show OpenGluing.right Φ (b.1, Manifold.shrinkCoord 1 0) = OpenGluing.right Φ b
    rw [Manifold.shrinkCoord_zero one_pos]
    exact congrArg _ (Prod.ext rfl (Manifold.halfLineCoord_injective
      (by simpa using le_antisymm (Manifold.halfLineCoord_nonneg b.2) (not_lt.1 hb))))
  by_cases ha : ∃ i, a.1 ∈ τ i '' {p | ‖p.2‖ ≤ 2}
  swap
  · have hev : stretchedTubesMap h f ∘ OpenGluing.left Φ =ᶠ[𝓝 a] f ∘ Subtype.val := by
      filter_upwards [((isClosed_iUnion_of_finite fun i => (((isCompact_univ (X := Circle)).prod
        (isCompact_closedBall (0 : ℂ) 2)).image
          (h.isEmbeddedTubeFamily.isOpenEmbedding i).continuous).isClosed).isOpen_compl.preimage
            continuous_subtype_val).mem_nhds (show a ∈ _ ⁻¹' _ from fun hm =>
              have ⟨i, p, hp, he⟩ := mem_iUnion.1 hm
              ha ⟨i, p, by simpa using hp.2, he⟩)] with a' ha'
      exact (stretchedTubesMap_left h a').trans (congrArg f (pushStretchTubes_of_notMem h
        fun i ⟨p, hp, he⟩ =>
          ha' (mem_iUnion.2 ⟨i, p, ⟨mem_univ _, by simpa using le_of_lt hp⟩, he⟩)))
    have hd := ((((exterior W h).isLocalDiffeomorph_val (n := ∞) a).comp _ _
      (hf _ a.2))).congr_of_eventuallyEq hev
    refine ⟨(OpenGluing.isLocalDiffeomorph_left a).of_comp_right hd, ?_⟩
    refine PreservesOrientationAt.of_comp_right (hleft a)
      (((ho _ a.2).comp (W.orientation.isOrientationPreserving_restrict (exterior W h) a)
        ((hf _ a.2).mdifferentiableAt (by simp))
        (((exterior W h).isLocalDiffeomorph_val (n := ∞) a).mdifferentiableAt (by simp))).congr
          hev) ?_ ((OpenGluing.isLocalDiffeomorph_left a).mdifferentiableAt (by simp))
    exact ((OpenGluing.isLocalDiffeomorph_left a).of_comp_right hd).mdifferentiableAt (by simp)
  -- inside the tube: the collar with a positive height
  obtain ⟨i, w, -, hw⟩ := ha
  have hw0 : w.2 ≠ 0 := h.isEmbeddedTubeFamily.mem_coresExterior_iff.1 (hw ▸ a.2)
  obtain ⟨q, hq⟩ := exists_tubePolar_eq hw0
  set v : TorusTranslation.PlaneLine := (FlatTorus.lift q, ‖w.2‖)
  have hv : 0 < v.2 := norm_pos_iff.2 hw0
  let ψ : TorusTranslation.PlaneLine → (tori k).Collar := Prod.map (toriIncl i) id ∘ chartMap
  have hψv : ψ v = (toriIncl i q, halfLineMk ‖w.2‖) := by
    simp [ψ, v, chartMap, FlatTorus.quot_lift]
  have hψpos : ψ v ∈ Φ.source := by
    rw [hψv]
    show 0 < halfLineCoord _
    simp [hw0]
  have hx' : OpenGluing.right Φ (ψ v) = OpenGluing.left Φ a := by
    rw [OpenGluing.right_of_mem hψpos]
    refine congrArg _ (Subtype.ext ?_)
    rw [hψv, gluingMap_apply, coe_polarMap_toriIncl W _ h i q (by simp [hw0]), Equiv.refl_apply,
      hq, hw]
  have hψd : IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ)) (collarModel 2) ∞ ψ v :=
    (TubePolar.isLocalDiffeomorphAt_chartMap hv).comp _ _
      ((isLocalDiffeomorph_toriIncl i _).prodMap
        ((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph _))
  have hψo : PreservesOrientationAt ((standardOrientation 2).prod ManifoldOrientation.real)
      (tori k).collarOrientation ψ v :=
    PreservesOrientationAt.comp
      (((isOrientationPreserving_toriIncl i).prodMap (isOrientationPreserving_id _)
        ((isLocalDiffeomorph_toriIncl i).mdifferentiable (by simp)) mdifferentiable_id) _)
      (TubePolar.preservesOrientationAt_chartMap hv)
      (((isLocalDiffeomorph_toriIncl i _).prodMap
        ((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph _)).mdifferentiableAt
          (by simp))
      ((TubePolar.isLocalDiffeomorphAt_chartMap hv).mdifferentiableAt (by simp))
  have hRd : IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ)) (collarModel 2) ∞ (OpenGluing.right Φ ∘ ψ) v :=
    hψd.comp _ _ (OpenGluing.isLocalDiffeomorph_right _)
  have hRo : PreservesOrientationAt ((standardOrientation 2).prod ManifoldOrientation.real)
      (tubesBlowup h).orientation (OpenGluing.right Φ ∘ ψ) v :=
    PreservesOrientationAt.comp
      (OpenGluing.isOrientationPreserving_right
        (preservesOrientationAt_gluingMap W (Equiv.refl _) h) _) hψo
      ((OpenGluing.isLocalDiffeomorph_right _).mdifferentiableAt (by simp))
      (hψd.mdifferentiableAt (by simp))
  have hev : stretchedTubesMap h f ∘ OpenGluing.right Φ ∘ ψ =ᶠ[𝓝 v]
      fun u => f (collarPoint τ (toriPoint i u)) := by
    filter_upwards [(isOpen_Ioi.preimage continuous_snd).mem_nhds hv] with u hu
    show stretchedTubesMap h f (OpenGluing.right Φ (ψ u)) = _
    rw [stretchedTubesMap_right]
    simp [ψ, chartMap, toriPoint, Prod.map, max_eq_left (le_of_lt hu : (0 : ℝ) ≤ u.2)]
  have hd := (isLocalDiffeomorphAt_comp_toriPoint h hf i v).congr_of_eventuallyEq hev
  rw [← hx']
  have hd' : IsLocalDiffeomorphAt (collarModel 2) (𝓡 3) ∞ (stretchedTubesMap h f)
      ((OpenGluing.right Φ ∘ ψ) v) := hRd.of_comp_right hd
  let R : TorusTranslation.PlaneLine → (tubesBlowup h).carrier := OpenGluing.right Φ ∘ ψ
  refine ⟨hd', PreservesOrientationAt.of_comp_right (f := R) hRo ?_
    (hd'.mdifferentiableAt (by simp)) (hRd.mdifferentiableAt (by simp))⟩
  refine PreservesOrientationAt.congr ?_ hev
  have hr : 0 < stretchedRadius v.2 := Manifold.stretchedRadius_pos _
  have hτo := (h.tube i).preservesOrientationAt_tubePolar
    (q := chartMap (Prod.map id stretchedRadius v)) (by simpa [chartMap] using hr)
  have hτd : IsLocalDiffeomorphAt (collarModel 2) (collarModel 2) ∞ (τ i ∘ tubePolar)
      (chartMap (Prod.map id stretchedRadius v)) :=
    (isLocalDiffeomorphAt_tubePolar (by simpa [chartMap] using hr)).comp _ _
      ((h.tube i).isLocalDiffeomorph _)
  have hmem : τ i (tubePolar (chartMap (Prod.map id stretchedRadius v))) ∈ coresExterior τ :=
    h.isEmbeddedTubeFamily.mem_coresExterior_iff.2
      (tubePolar_snd_ne_zero (by simpa [chartMap] using hr))
  have hPd : MDifferentiableAt ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ))
      (Prod.map (id : EuclideanSpace ℝ (Fin 2) → _) stretchedRadius) v :=
    mdifferentiableAt_id.prodMap
      (Manifold.contDiff_stretchedRadius.contMDiff.mdifferentiableAt (by simp))
  have hPo := ((isOrientationPreserving_id (standardOrientation 2)).prodMap
    Manifold.isOrientationPreserving_stretchedRadius mdifferentiable_id
    (Manifold.contDiff_stretchedRadius.contMDiff.mdifferentiable (by simp))) v
  have hCd := (TubePolar.isLocalDiffeomorphAt_chartMap
    (p := Prod.map id stretchedRadius v) hr).mdifferentiableAt (n := ∞) (by simp)
  refine PreservesOrientationAt.congr
    (f := f ∘ ((τ i ∘ tubePolar) ∘ (chartMap ∘
      Prod.map (id : EuclideanSpace ℝ (Fin 2) → _) stretchedRadius))) ?_
    (Eventually.of_forall fun u => congrArg f (collarPoint_toriPoint i u))
  exact PreservesOrientationAt.comp (ho _ hmem)
    (PreservesOrientationAt.comp hτo
      ((TubePolar.preservesOrientationAt_chartMap (p := Prod.map id stretchedRadius v) hr).comp
        hPo hCd hPd) (hτd.mdifferentiableAt (by simp)) (hCd.comp _ hPd))
    ((hf _ hmem).mdifferentiableAt (by simp))
    ((hτd.mdifferentiableAt (by simp)).comp v (hCd.comp v hPd))

/-! ### The two exteriors glued -/

/-- Two closed manifolds with equally many tubes, mapped off the cores onto a third so that the
punctured tubes are matched by inverting the radius, one map reversing and the other preserving
orientations: the exteriors of the tubes glued along the tori are the third manifold, by the
stretched maps. -/
theorem exists_diffeomorph_tubesBlowup_splice
    {W₁ W₂ : Bordism (ClosedOrientedManifold.empty 2) (ClosedOrientedManifold.empty 2)}
    {θ₁ : Fin k → Circle × ℂ → W₁.carrier} (h₁ : IsFramedLinkTubes W₁.orientation θ₁)
    {θ₂ : Fin k → Circle × ℂ → W₂.carrier} (h₂ : IsFramedLinkTubes W₂.orientation θ₂)
    {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold (𝓡 3) ∞ N] {oN : ManifoldOrientation (𝓡 3) N}
    {f₁ : W₁.carrier → N} {f₂ : W₂.carrier → N}
    (hf₁ : ∀ w ∈ coresExterior θ₁, IsLocalDiffeomorphAt (collarModel 2) (𝓡 3) ∞ f₁ w)
    (hf₂ : ∀ w ∈ coresExterior θ₂, IsLocalDiffeomorphAt (collarModel 2) (𝓡 3) ∞ f₂ w)
    (ho₁ : ∀ w ∈ coresExterior θ₁, PreservesOrientationAt W₁.orientation (-oN) f₁ w)
    (ho₂ : ∀ w ∈ coresExterior θ₂, PreservesOrientationAt W₂.orientation oN f₂ w)
    (hi₁ : InjOn f₁ (coresExterior θ₁)) (hi₂ : InjOn f₂ (coresExterior θ₂))
    (hseam : ∀ (i : Fin k) (p : Circle × ℂ), p.2 ≠ 0 →
      f₁ (θ₁ i p) = f₂ (θ₂ i (p.1, (‖p.2‖ ^ 2)⁻¹ • p.2)))
    (hmeet : ∀ a ∈ coresExterior θ₁, ∀ b ∈ coresExterior θ₂, f₁ a = f₂ b → ∃ i, a ∈ range (θ₁ i))
    (hcover : f₁ '' coresExterior θ₁ ∪ f₂ '' coresExterior θ₂ = univ) :
    ∃ Ψ : ((tubesBlowup h₁).reverse.comp (tubesBlowup h₂)).carrier
        ≃ₘ^∞⟮collarModel 2, 𝓡 3⟯ N,
      IsOrientationPreserving ((tubesBlowup h₁).reverse.comp (tubesBlowup h₂)).orientation oN Ψ ∧
      (∀ w, Ψ (((tubesBlowup h₁).reverse.gluing (tubesBlowup h₂)).inl w) = stretchedTubesMap h₁ f₁ w) ∧
      ∀ w, Ψ (((tubesBlowup h₁).reverse.gluing (tubesBlowup h₂)).inr w) = stretchedTubesMap h₂ f₂ w := by
  set G := (tubesBlowup h₁).reverse.gluing (tubesBlowup h₂)
  -- inverting a stretched radius near the tori
  have hinv : ∀ (y : (tori k).carrier) (s : ℝ), |s| ≤ 1 / 3 →
      f₁ (collarPoint θ₁ (y, -s)) = f₂ (collarPoint θ₂ (y, s)) := fun y s hs => by
    have hp := Manifold.stretchedRadius_pos s
    have hne : (stretchTori (y, -s)).2 ≠ 0 := norm_ne_zero_iff.1 (by
      rw [norm_stretchTori_snd]; exact (Manifold.stretchedRadius_pos _).ne')
    rw [collarPoint, hseam _ _ hne, norm_stretchTori_snd, Manifold.stretchedRadius_neg hs]
    refine congrArg (f₂ ∘ θ₂ _) (Prod.ext rfl ?_)
    show _ • (halfLineCoord _ • _) = halfLineCoord _ • _
    rw [smul_smul, Manifold.halfLineCoord_mk, Manifold.halfLineCoord_mk,
      max_eq_left (Manifold.stretchedRadius_pos _).le, max_eq_left hp.le,
      Manifold.stretchedRadius_neg hs]
    congr 1
    field_simp
  obtain ⟨Ψ, hΨ₁, hΨ₂⟩ := Bordism.exists_diffeomorph_comp_of_closed
    (tubesBlowup h₁).reverse (tubesBlowup h₂) (f := stretchedTubesMap h₁ f₁) (g := stretchedTubesMap h₂ f₂)
    (fun w hw => (isLocalDiffeomorphAt_and_preservesOrientationAt_stretchedTubesMap h₁ hf₁ ho₁
      fun y he => hw ⟨y, he⟩).1)
    (fun w hw => (isLocalDiffeomorphAt_and_preservesOrientationAt_stretchedTubesMap h₂ hf₂ ho₂
      fun y he => hw ⟨y, he⟩).1)
    (F := fun p => f₂ (collarPoint θ₂ p))
    (fun y => isLocalDiffeomorph_collarPoint h₂ hf₂ (y, 0))
    (fun y s h0 hs => (stretchedTubesMap_inCollar h₁ y h0 (by linarith)).trans (by
      simpa using hinv y (-s) (by rw [abs_neg, abs_of_nonneg h0]; linarith)))
    (fun y s h0 hs => stretchedTubesMap_inCollar h₂ y h0 (by linarith))
    (injective_stretchedTubesMap h₁ hi₁) (injective_stretchedTubesMap h₂ hi₂)
    (fun a b e => by
      obtain ⟨u, hu, hua⟩ := (range_stretchedTubesMap h₁ (f := f₁)).le ⟨a, rfl⟩
      obtain ⟨u', hu', hub⟩ := (range_stretchedTubesMap h₂ (f := f₂)).le ⟨b, rfl⟩
      have hue : u ∈ coresExterior θ₁ := fun hc => hu (by
        obtain ⟨i, z, hz⟩ := mem_iUnion.1 hc
        exact mem_iUnion.2 ⟨i, (z, 0), by simp, hz⟩)
      have hue' : u' ∈ coresExterior θ₂ := fun hc => hu' (by
        obtain ⟨i, z, hz⟩ := mem_iUnion.1 hc
        exact mem_iUnion.2 ⟨i, (z, 0), by simp, hz⟩)
      have hee : f₁ u = f₂ u' := hua.trans (e.trans hub.symm)
      obtain ⟨i, p, rfl⟩ := hmeet u hue u' hue' hee
      have hp0 : p.2 ≠ 0 := h₁.isEmbeddedTubeFamily.mem_coresExterior_iff.1 hue
      rw [hseam i p hp0] at hee
      have hu'' := hi₂ (h₂.isEmbeddedTubeFamily.mem_coresExterior_iff.2
        (smul_ne_zero (inv_ne_zero (pow_ne_zero _ (norm_ne_zero_iff.2 hp0))) hp0)) hue' hee
      have h1 : 1 ≤ ‖p.2‖ := not_lt.1 fun hlt => hu (mem_iUnion.2 ⟨i, p, hlt, rfl⟩)
      have h2 : 1 ≤ ‖p.2‖⁻¹ := by
        have : 1 ≤ ‖(‖p.2‖ ^ 2)⁻¹ • p.2‖ :=
          not_lt.1 fun hlt => hu' (mem_iUnion.2 ⟨i, _, hlt, hu''⟩)
        refine this.trans_eq ?_
        rw [norm_smul, norm_inv, norm_pow, norm_norm]
        field_simp
      have hp1 : ‖p.2‖ = 1 := le_antisymm ((one_le_inv₀ (by linarith)).1 h2) h1
      obtain ⟨q, hq⟩ := exists_tubePolar_eq hp0
      have hy : collarPoint θ₁ (toriIncl i q, (0 : ℝ)) = θ₁ i p := by
        simp [collarPoint, stretchTori, Manifold.stretchedRadius_zero, ← hp1, hq]
      refine ⟨toriIncl i q, injective_stretchedTubesMap h₁ hi₁ (Eq.symm ?_),
        injective_stretchedTubesMap h₂ hi₂ (Eq.symm ?_)⟩
      · show stretchedTubesMap h₁ f₁ ((tubesBlowup h₁).inCollar (_, 0)) = _
        rw [← Manifold.halfLineMk_of_nonpos le_rfl, stretchedTubesMap_inCollar h₁ _ le_rfl (by norm_num),
          hy, hua]
      · show stretchedTubesMap h₂ f₂ ((tubesBlowup h₂).inCollar (_, 0)) = _
        rw [← Manifold.halfLineMk_of_nonpos le_rfl, stretchedTubesMap_inCollar h₂ _ le_rfl (by norm_num),
          ← hub, ← hu'', ← hinv _ 0 (by norm_num), neg_zero, hy, hseam i p hp0])
    (fun z => by
      refine ((congrArg₂ (· ∪ ·) (range_stretchedTubesMap h₁ (f := f₁))
        (range_stretchedTubesMap h₂ (f := f₂))).trans (eq_univ_iff_forall.2 fun z => ?_)).ge (mem_univ z)
      rcases hcover.ge (mem_univ z) with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
      · by_cases hr : a ∈ openUnitTubes θ₁
        · obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hr
          have hp0 : p.2 ≠ 0 := h₁.isEmbeddedTubeFamily.mem_coresExterior_iff.1 ha
          refine .inr ⟨_, fun hm => ?_, (hseam i p hp0).symm⟩
          obtain ⟨j, p', hp', he⟩ := mem_iUnion.1 hm
          obtain ⟨-, rfl⟩ := Prod.ext_iff.1 (injective_uncurry_tubes h₂ (a₁ := (j, p'))
            (a₂ := (i, (p.1, (‖p.2‖ ^ 2)⁻¹ • p.2))) he)
          simp only [mem_ofPred_eq, norm_smul, norm_inv, norm_pow, norm_norm] at hp'
          rw [inv_mul_lt_iff₀ (pow_pos (norm_pos_iff.2 hp0) 2)] at hp'
          have hp1 : ‖p.2‖ < 1 := hp
          nlinarith [norm_pos_iff.2 hp0]
        · exact .inl ⟨a, hr, rfl⟩
      · by_cases hr : a ∈ openUnitTubes θ₂
        · obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hr
          have hp0 : p.2 ≠ 0 := h₂.isEmbeddedTubeFamily.mem_coresExterior_iff.1 ha
          have hn := norm_pos_iff.2 hp0
          refine .inl ⟨θ₁ i (p.1, (‖p.2‖ ^ 2)⁻¹ • p.2), fun hm => ?_, ?_⟩
          · obtain ⟨j, p', hp', he⟩ := mem_iUnion.1 hm
            obtain ⟨-, rfl⟩ := Prod.ext_iff.1 (injective_uncurry_tubes h₁ (a₁ := (j, p'))
              (a₂ := (i, (p.1, (‖p.2‖ ^ 2)⁻¹ • p.2))) he)
            simp only [mem_ofPred_eq, norm_smul, norm_inv, norm_pow, norm_norm] at hp'
            rw [inv_mul_lt_iff₀ (pow_pos hn 2)] at hp'
            have hp1 : ‖p.2‖ < 1 := hp
            nlinarith [hn]
          · rw [hseam _ _ (smul_ne_zero (inv_ne_zero (pow_ne_zero _ hn.ne')) hp0)]
            refine congrArg (f₂ ∘ θ₂ i) (Prod.ext rfl ?_)
            show (‖(‖p.2‖ ^ 2)⁻¹ • p.2‖ ^ 2)⁻¹ • (‖p.2‖ ^ 2)⁻¹ • p.2 = p.2
            rw [norm_smul, norm_inv, norm_pow, norm_norm, smul_smul]
            conv_rhs => rw [← one_smul ℝ p.2]
            congr 1
            field_simp
        · exact .inr ⟨a, hr, rfl⟩)
  refine ⟨Ψ, Manifold.CollarGluing.isOrientationPreserving_of_away G
    (hc₁ := (tubesBlowup h₁).reverse.isOrientationPreserving_gluing₁ (tubesBlowup h₂))
    (hc₂ := (tubesBlowup h₁).reverse.isOrientationReversing_gluing₂ (tubesBlowup h₂))
    Ψ.isLocalDiffeomorph (fun w hw => ?_) (fun w hw => ?_), hΨ₁, hΨ₂⟩
  · refine PreservesOrientationAt.congr (preservesOrientationAt_neg_neg_iff.1 ?_) (.of_forall hΨ₁)
    rw [show -(tubesBlowup h₁).reverse.orientation = (tubesBlowup h₁).orientation from neg_neg _]
    exact (isLocalDiffeomorphAt_and_preservesOrientationAt_stretchedTubesMap h₁ hf₁ ho₁
      fun y he => hw ⟨y, he⟩).2
  · exact PreservesOrientationAt.congr
      (isLocalDiffeomorphAt_and_preservesOrientationAt_stretchedTubesMap h₂ hf₂ ho₂
        fun y he => hw ⟨y, he⟩).2 (.of_forall hΨ₂)

end Canon.TubeExterior

end
