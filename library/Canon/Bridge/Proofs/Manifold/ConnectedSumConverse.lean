/-
From connected sums glued by reversing the radius to connected sums glued by inversion.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Bridge.Proofs.Manifold.ConnectedSumPush
import Canon.Lemmas.Manifold3.ConnectedSum.MapsInto
import Canon.Other.Proofs.Lemmas.Manifold.ConnectedSum.Disc

/-!
# Connected sums glued by reversing the radius are connected sums glued by inversion

The radial shrinking `Canon.radialShrink` carries the whole space onto the open unit ball and
inversion in the unit sphere to `t u ↦ (1 - t) u`.  Composed with it, the discs of a
`Canon.IsOrientedConnectedSum` are the charts asked for by `Manifold3.IsConnectedSum`.

## Main results

* `Canon.IsOrientedConnectedSum.isConnectedSum`: a connected sum in the second sense is one in
  the first.
-/

noncomputable section

open Set Metric Function Filter Topology Module
open EuclideanGeometry (inversion)
open scoped Manifold ContDiff

namespace Canon

/-- A nondecreasing step which is `t / 4` up to one and one from two on. -/
def shrinkStep (t : ℝ) : ℝ := t / 4 + Real.smoothTransition (t - 1) * (1 - t / 4)

/-- The radius to which `t > 0` shrinks: inverse radii go to radii adding up to one. -/
def shrinkRadius (t : ℝ) : ℝ := (shrinkStep t + 1 - shrinkStep t⁻¹) / 2

/-- Up to one the step is linear. -/
theorem shrinkStep_of_le {t : ℝ} (ht : t ≤ 1) : shrinkStep t = t / 4 := by
  simp [shrinkStep, Real.smoothTransition.zero_of_nonpos (show t - 1 ≤ 0 by linarith)]

/-- From two on the step is one. -/
theorem shrinkStep_of_ge {t : ℝ} (ht : 2 ≤ t) : shrinkStep t = 1 := by
  simp [shrinkStep, Real.smoothTransition.one_of_one_le (show 1 ≤ t - 1 by linarith)]

/-- The step is smooth. -/
theorem contDiff_shrinkStep : ContDiff ℝ ∞ shrinkStep :=
  (contDiff_id.div_const 4).add ((Real.smoothTransition.contDiff.comp
    (contDiff_id.sub contDiff_const)).mul (contDiff_const.sub (contDiff_id.div_const 4)))

/-- The slope of the step is not negative, and positive up to one. -/
theorem exists_hasDerivAt_shrinkStep (t : ℝ) :
    ∃ d, 0 ≤ d ∧ (t ≤ 1 → 0 < d) ∧ HasDerivAt shrinkStep d t := by
  rcases lt_or_ge 2 t with ht | ht
  · exact ⟨0, le_rfl, fun h => absurd h (by linarith), (hasDerivAt_const t 1).congr_of_eventuallyEq
      (eventually_of_mem (Ioi_mem_nhds ht) fun s hs => shrinkStep_of_ge (le_of_lt hs))⟩
  have hσ : HasDerivAt (fun s => Real.smoothTransition (s - 1))
      (deriv Real.smoothTransition (t - 1)) t :=
    ((Real.smoothTransition.contDiff.differentiable (n := ∞) (by simp) _).hasDerivAt).comp_sub_const
      t 1
  have hq : HasDerivAt (fun s : ℝ => s / 4) (1 / 4) t := (hasDerivAt_id t).div_const 4
  have hσ' := Real.smoothTransition.monotone.deriv_nonneg (x := t - 1)
  have h1 := Real.smoothTransition.le_one (t - 1)
  refine ⟨_, ?_, fun h => ?_, hq.add (hσ.mul (hq.const_sub 1))⟩
  · nlinarith
  · rw [Real.smoothTransition.zero_of_nonpos (show t - 1 ≤ 0 by linarith)]
    nlinarith

/-- Inverse radii shrink to radii adding up to one. -/
theorem shrinkRadius_inv (t : ℝ) : shrinkRadius t⁻¹ = 1 - shrinkRadius t := by
  rw [shrinkRadius, shrinkRadius, inv_inv]
  ring

/-- Near the origin the profile is linear. -/
theorem shrinkRadius_of_le {t : ℝ} (ht : 0 < t) (h : t ≤ 1 / 2) : shrinkRadius t = t / 8 := by
  have h' : 2 ≤ t⁻¹ := by
    rw [le_inv_comm₀ two_pos ht]
    linarith
  rw [shrinkRadius, shrinkStep_of_le (by linarith), shrinkStep_of_ge h']
  ring

/-- The profile is smooth away from zero. -/
theorem contDiffAt_shrinkRadius {t : ℝ} (ht : t ≠ 0) : ContDiffAt ℝ ∞ shrinkRadius t :=
  ((contDiff_shrinkStep.contDiffAt.add contDiffAt_const).sub
    (contDiff_shrinkStep.contDiffAt.comp t (contDiffAt_inv ℝ ht))).div_const 2

/-- The profile has positive slope at positive radii. -/
theorem exists_hasDerivAt_shrinkRadius {t : ℝ} (ht : 0 < t) :
    ∃ d, 0 < d ∧ HasDerivAt shrinkRadius d t := by
  obtain ⟨a, ha, ha', hda⟩ := exists_hasDerivAt_shrinkStep t
  obtain ⟨b, hb, hb', hdb⟩ := exists_hasDerivAt_shrinkStep t⁻¹
  refine ⟨(a - b * -(t ^ 2)⁻¹) / 2, ?_,
    ((hda.add_const 1).sub (hdb.comp t (hasDerivAt_inv ht.ne'))).div_const 2⟩
  have h2 : 0 < (t ^ 2)⁻¹ := by positivity
  rcases le_total t 1 with h | h
  · nlinarith [ha' h]
  · nlinarith [hb' (inv_le_one_of_one_le₀ h)]

/-- The profile is strictly increasing at positive radii. -/
theorem strictMonoOn_shrinkRadius : StrictMonoOn shrinkRadius (Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun t ht => (contDiffAt_shrinkRadius (ne_of_gt ht)).continuousAt.continuousWithinAt) ?_
  intro t ht
  rw [interior_Ioi] at ht
  obtain ⟨d, hd, h⟩ := exists_hasDerivAt_shrinkRadius ht
  rwa [h.deriv]

/-- A positive radius shrinks into the open unit interval. -/
theorem shrinkRadius_mem {t : ℝ} (ht : 0 < t) : shrinkRadius t ∈ Ioo (0 : ℝ) 1 := by
  have key : ∀ {t}, 0 < t → 0 < shrinkRadius t := fun {t} ht => by
    have hs : 0 < min t (1 / 2) := lt_min ht (by norm_num)
    refine lt_of_lt_of_le ?_ (strictMonoOn_shrinkRadius.monotoneOn hs ht (min_le_left _ _))
    rw [shrinkRadius_of_le hs (min_le_right _ _)]
    linarith
  refine ⟨key ht, ?_⟩
  have h := key (inv_pos.2 ht)
  rw [shrinkRadius_inv] at h
  linarith

/-- Every number in the open unit interval is a shrunk positive radius. -/
theorem exists_shrinkRadius_eq {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    ∃ t, 0 < t ∧ shrinkRadius t = y := by
  have key : ∀ {y : ℝ}, 0 < y → ∃ a, 0 < a ∧ a ≤ 1 / 2 ∧ shrinkRadius a ≤ y := fun {y} hy => by
    refine ⟨min (8 * y) (1 / 2), lt_min (by linarith) (by norm_num), min_le_right _ _, ?_⟩
    rw [shrinkRadius_of_le (lt_min (by linarith) (by norm_num)) (min_le_right _ _)]
    linarith [min_le_left (8 * y) (1 / 2)]
  obtain ⟨a, ha, ha', hay⟩ := key hy.1
  obtain ⟨b, hb, hb', hby⟩ := key (sub_pos.2 hy.2)
  have hab : a ≤ b⁻¹ := by
    refine le_trans (by linarith) (one_le_inv₀ hb |>.2 (by linarith))
  obtain ⟨t, ht, hty⟩ := intermediate_value_Icc hab
    (fun t ht =>
      (contDiffAt_shrinkRadius (lt_of_lt_of_le ha ht.1).ne').continuousAt.continuousWithinAt)
    (show y ∈ Icc (shrinkRadius a) (shrinkRadius b⁻¹) from
      ⟨hay, by rw [shrinkRadius_inv]; linarith⟩)
  exact ⟨t, lt_of_lt_of_le ha ht.1, hty⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The radial map with the profile `shrinkRadius`, fixing the origin. -/
def radialShrink (v : E) : E := (shrinkRadius ‖v‖ / ‖v‖) • v

/-- The origin stays. -/
theorem radialShrink_zero : radialShrink (0 : E) = 0 := smul_zero _

/-- Near the origin the map divides by eight. -/
theorem radialShrink_eventuallyEq :
    radialShrink =ᶠ[𝓝 (0 : E)] fun v : E => (8 : ℝ)⁻¹ • v := by
  refine eventually_of_mem (closedBall_mem_nhds (0 : E) (by norm_num : (0 : ℝ) < 1 / 2))
    fun v hv => ?_
  rcases eq_or_ne v 0 with rfl | h0
  · simp [radialShrink_zero]
  have h := norm_pos_iff.2 h0
  rw [radialShrink, shrinkRadius_of_le h (mem_closedBall_zero_iff.1 hv)]
  congr 1
  field_simp

/-- On a ray the map is the profile. -/
theorem radialShrink_smul {u : E} (hu : ‖u‖ = 1) {t : ℝ} (ht : 0 < t) :
    radialShrink (t • u) = shrinkRadius t • u := by
  rw [radialShrink, norm_smul, hu, Real.norm_of_nonneg ht.le, mul_one, smul_smul,
    div_mul_cancel₀ _ ht.ne']

/-- The shrunk vector has the shrunk norm. -/
theorem norm_radialShrink {v : E} (hv : v ≠ 0) : ‖radialShrink v‖ = shrinkRadius ‖v‖ := by
  have h := norm_pos_iff.2 hv
  rw [radialShrink, norm_smul, Real.norm_of_nonneg (div_nonneg (shrinkRadius_mem h).1.le h.le),
    div_mul_cancel₀ _ h.ne']

/-- The map is injective. -/
theorem injective_radialShrink : Injective (radialShrink (E := E)) := by
  intro v w e
  have h0 : ∀ {v : E}, radialShrink v = 0 → v = 0 := fun {v} e => by_contra fun hv => by
    have := (shrinkRadius_mem (norm_pos_iff.2 hv)).1
    rw [← norm_radialShrink hv, e, norm_zero] at this
    exact this.false
  rcases eq_or_ne v 0 with rfl | hv
  · rw [radialShrink_zero] at e
    exact (h0 e.symm).symm
  have hw : w ≠ 0 := fun hw => hv (h0 (e.trans (by rw [hw, radialShrink_zero])))
  have hn : ‖v‖ = ‖w‖ := strictMonoOn_shrinkRadius.injOn (norm_pos_iff.2 hv) (norm_pos_iff.2 hw)
    (by rw [← norm_radialShrink hv, ← norm_radialShrink hw, e])
  rw [radialShrink, radialShrink, hn] at e
  exact smul_right_injective E
    (div_pos (shrinkRadius_mem (norm_pos_iff.2 hw)).1 (norm_pos_iff.2 hw)).ne' e

/-- A point at a positive radius below one is a shrunk non-zero vector, and the shrinking takes
its inverse in the unit sphere to the point at the complementary radius. -/
theorem exists_radialShrink_eq {u : E} (hu : ‖u‖ = 1) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∃ x, x ≠ 0 ∧ radialShrink x = t • u ∧ radialShrink (inversion 0 1 x) = (1 - t) • u := by
  obtain ⟨r, hr, rfl⟩ := exists_shrinkRadius_eq ht
  refine ⟨r • u, smul_ne_zero hr.ne' fun e => by simp [e] at hu, radialShrink_smul hu hr, ?_⟩
  rw [← shrinkRadius_inv, ← radialShrink_smul hu (inv_pos.2 hr), EuclideanGeometry.inversion,
    dist_zero_right, norm_smul, hu, Real.norm_of_nonneg hr.le, mul_one, vsub_eq_sub, sub_zero,
    vadd_eq_add, add_zero, smul_smul]
  congr 2
  field_simp

/-- A non-zero vector and its inverse shrink to complementary radii on one ray. -/
theorem exists_smul_radialShrink {x : E} (hx : x ≠ 0) :
    ∃ u ∈ sphere (0 : E) 1, ∃ t ∈ Ioo (0 : ℝ) 1,
      radialShrink x = t • u ∧ radialShrink (inversion 0 1 x) = (1 - t) • u := by
  have h := norm_pos_iff.2 hx
  have hu : ‖‖x‖⁻¹ • x‖ = 1 := by simp [norm_smul, h.ne']
  obtain ⟨y, -, h₁, h₂⟩ := exists_radialShrink_eq hu (shrinkRadius_mem h)
  obtain rfl : y = x := injective_radialShrink (by rw [h₁, smul_smul, ← div_eq_mul_inv]; rfl)
  exact ⟨_, mem_sphere_zero_iff_norm.2 hu, _, shrinkRadius_mem h, h₁, h₂⟩

/-- The map is smooth. -/
theorem contDiff_radialShrink : ContDiff ℝ ∞ (radialShrink (E := E)) := by
  refine contDiff_iff_contDiffAt.2 fun v => ?_
  rcases eq_or_ne v 0 with rfl | hv
  · exact (contDiffAt_id.const_smul _).congr_of_eventuallyEq radialShrink_eventuallyEq
  · exact (((contDiffAt_shrinkRadius (norm_ne_zero_iff.2 hv)).comp v (contDiffAt_norm ℝ hv)).div
      (contDiffAt_norm ℝ hv) (norm_ne_zero_iff.2 hv)).smul contDiffAt_id

variable [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- At the origin the differential divides by eight. -/
theorem differential_radialShrink_zero :
    differential 𝓘(ℝ, E) 𝓘(ℝ, E) (radialShrink (E := E)) (0 : E) =
      (8 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ E :=
  ((((hasFDerivAt_id (0 : E)).const_smul (8 : ℝ)⁻¹).congr_of_eventuallyEq
    radialShrink_eventuallyEq).hasMFDerivAt).mfderiv

/-- The map is a local diffeomorphism. -/
theorem isLocalDiffeomorph_radialShrink :
    IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (radialShrink (E := E)) := fun v => by
  refine isLocalDiffeomorphAt_of_injOn isOpen_univ contDiff_radialShrink.contMDiff.contMDiffOn
    injective_radialShrink.injOn (fun w _ => ?_) (mem_univ v)
  rcases eq_or_ne w 0 with rfl | hw
  · change Bijective (differential 𝓘(ℝ, E) 𝓘(ℝ, E) radialShrink 0)
    rw [differential_radialShrink_zero]
    exact (LinearEquiv.smulOfNeZero ℝ E (8 : ℝ)⁻¹ (by norm_num)).bijective
  · have h := norm_pos_iff.2 hw
    obtain ⟨d, hd, hdr⟩ := exists_hasDerivAt_shrinkRadius h
    have hm :=
      ((contDiff_radialShrink (E := E)).differentiable (by simp) w).hasFDerivAt.hasMFDerivAt.mfderiv
    change Bijective (differential 𝓘(ℝ, E) 𝓘(ℝ, E) (radialShrink (E := E)) w)
    rw [show differential 𝓘(ℝ, E) 𝓘(ℝ, E) (radialShrink (E := E)) w =
      fderiv ℝ (radialShrink (E := E)) w from hm]
    exact bijective_fderiv_radial hw (contDiffAt_shrinkRadius h.ne') hd hdr (shrinkRadius_mem h).1

/-- The map preserves every orientation. -/
theorem isOrientationPreserving_radialShrink
    (o : _root_.Orientation ℝ E (Fin (finrank ℝ E))) :
    IsOrientationPreserving (ManifoldOrientation.ofVectorSpace o)
      (ManifoldOrientation.ofVectorSpace o) (radialShrink (E := E)) := fun v => by
  refine PreservesOrientationAt.of_isPreconnected (x := 0) isPreconnected_univ
    (fun w _ => (contDiff_radialShrink.contMDiff w).of_le (by simp))
    (fun w _ => bijective_differential (isLocalDiffeomorph_radialShrink w) (by simp))
    (mem_univ 0) ?_ (mem_univ v)
  change PreservesOrientation (differential 𝓘(ℝ, E) 𝓘(ℝ, E) radialShrink 0).toLinearMap o o
  rw [differential_radialShrink_zero, preservesOrientation_self_iff_det_pos]
  simp

end Canon

namespace Canon

open PuncturedSum

variable {m : ℕ} {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (V m) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {P : Type*} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]

/-- A map on a punctured manifold extends to one which is, off the puncture, a local
diffeomorphism and preserves orientation as the given one does. -/
theorem exists_extension_of_puncturedAt {c : M} {ψ : puncturedAt I c → P}
    {o : ManifoldOrientation I M} {o' : ManifoldOrientation I P} (z : P)
    (hl : IsLocalDiffeomorph I I ∞ ψ)
    (ho : IsOrientationPreserving (o.restrict (puncturedAt I c)) o' ψ) :
    ∃ j : M → P, (∀ p : puncturedAt I c, j p = ψ p) ∧ IsLocalDiffeomorphOn I I ∞ j {c}ᶜ ∧
      ∀ x, x ≠ c → PreservesOrientationAt o o' j x := by
  set j := extend (Subtype.val : puncturedAt I c → M) ψ fun _ => z
  have hj : j ∘ Subtype.val = ψ :=
    funext fun p => Subtype.val_injective.extend_apply ψ (fun _ => z) p
  have hval := (puncturedAt I c).isLocalDiffeomorph_val (I := I) (n := ∞)
  refine ⟨j, congrFun hj, fun x => (hval ⟨x, x.2⟩).of_comp_right (hj.symm ▸ hl ⟨x, x.2⟩),
    fun x hx => ?_⟩
  have hd := (hval ⟨x, hx⟩).of_comp_right (h := j) (hj.symm ▸ hl ⟨x, hx⟩)
  exact PreservesOrientationAt.of_comp_right (f := Subtype.val) (x := ⟨x, hx⟩)
    (o.isOrientationPreserving_restrict _ ⟨x, hx⟩) (hj.symm ▸ ho ⟨x, hx⟩)
    (hd.mdifferentiableAt (by simp)) ((hval ⟨x, hx⟩).mdifferentiableAt (by simp))

variable {oM : ManifoldOrientation I M} {oN : ManifoldOrientation I N}
  {oP : ManifoldOrientation I P}

/-- A connected sum glued by reversing the radius is one glued by inversion. -/
theorem IsOrientedConnectedSum.isConnectedSum (h : IsOrientedConnectedSum oM oN oP) :
    Manifold3.IsConnectedSum (Manifold.Orientation.ofOther oM) (Manifold.Orientation.ofOther oN)
      (Manifold.Orientation.ofOther oP) := by
  obtain ⟨-, -, d₁, d₂, ψ₁, ψ₂, h⟩ := h
  obtain ⟨e, he⟩ := exists_norm_eq (V m) (zero_le_one (α := ℝ))
  have he0 : e ≠ 0 := fun e0 => by simp [e0] at he
  set p₀ : puncturedAt I (d₁ 0) := ⟨d₁ e, fun e' => he0 (h.disc₁.isOpenEmbedding.injective e')⟩
  obtain ⟨j₁, hj₁, hl₁, ho₁⟩ :=
    exists_extension_of_puncturedAt (ψ₁ p₀) h.isLocalDiffeomorph₁ h.orientation₁
  obtain ⟨j₂, hj₂, hl₂, ho₂⟩ :=
    exists_extension_of_puncturedAt (ψ₁ p₀) h.isLocalDiffeomorph₂ h.orientation₂
  have hz₁ : (d₁ ∘ radialShrink) 0 = d₁ 0 := congrArg d₁ radialShrink_zero
  have hz₂ : (d₂ ∘ radialShrink) 0 = d₂ 0 := congrArg d₂ radialShrink_zero
  have hs := isLocalDiffeomorph_radialShrink (E := V m)
  have hso := isOrientationPreserving_radialShrink (euclideanOrientation (m + 1))
  have hne : ∀ {x : V m}, x ≠ 0 → radialShrink x ≠ 0 := fun hx e' =>
    hx (injective_radialShrink (e'.trans radialShrink_zero.symm))
  have hinv : ∀ {x : V m}, x ≠ 0 → inversion 0 1 x ≠ 0 := fun hx =>
    (EuclideanGeometry.inversion_eq_center one_ne_zero).not.2 hx
  have hne₁ : ∀ {x : V m}, x ≠ 0 → d₁ (radialShrink x) ≠ d₁ 0 := fun hx e' =>
    hne hx (h.disc₁.isOpenEmbedding.injective e')
  have hne₂ : ∀ {x : V m}, x ≠ 0 → d₂ (radialShrink x) ≠ d₂ 0 := fun hx e' =>
    hne hx (h.disc₂.isOpenEmbedding.injective e')
  have hglue : ∀ x : V m, x ≠ 0 →
      j₁ (d₁ (radialShrink x)) = j₂ (d₂ (radialShrink (inversion 0 1 x))) := fun x hx => by
    rw [hj₁ ⟨_, hne₁ hx⟩, hj₂ ⟨_, hne₂ (hinv hx)⟩]
    obtain ⟨u, hu, t, ht, e₁, e₂⟩ := exists_smul_radialShrink hx
    exact (h.eq_iff _ _).2 ⟨u, hu, t, ht, congrArg d₁ e₁, congrArg d₂ e₂⟩
  refine Manifold3.isConnectedSum_iff_mapsInto.2 ⟨d₁ ∘ radialShrink, d₂ ∘ radialShrink, j₁, j₂,
    fun v => (hs v).comp (K := I) (P := M) (h.disc₁.isLocalDiffeomorph _),
    h.disc₁.isOpenEmbedding.injective.comp injective_radialShrink,
    fun v => (hs v).comp (K := I) (P := N) (h.disc₂.isLocalDiffeomorph _),
    h.disc₂.isOpenEmbedding.injective.comp injective_radialShrink,
    ⟨euclideanOrientation (m + 1), ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hglue⟩
  · rw [← Manifold.Orientation.preserves_toOther_iff, Manifold.Orientation.toOther_ofModel]
    exact fun v => PreservesOrientationAt.comp (h.disc₁.preservesOrientationAt (radialShrink v))
      (hso v) ((h.disc₁.isLocalDiffeomorph _).mdifferentiableAt (by simp))
      ((hs v).mdifferentiableAt (by simp))
  · rw [← Manifold.Orientation.reverses_toOther_iff, Manifold.Orientation.toOther_ofModel]
    exact fun v => PreservesOrientationAt.comp (h.disc₂.preservesOrientationAt (radialShrink v))
      (hso v) ((h.disc₂.isLocalDiffeomorph _).mdifferentiableAt (by simp))
      ((hs v).mdifferentiableAt (by simp))
  · rwa [hz₁]
  · rw [hz₁]
    exact fun a ha b hb e' => congrArg Subtype.val
      (h.injective₁ (((hj₁ ⟨a, ha⟩).symm.trans e').trans (hj₁ ⟨b, hb⟩)))
  · rwa [hz₂]
  · rw [hz₂]
    exact fun a ha b hb e' => congrArg Subtype.val
      (h.injective₂ (((hj₂ ⟨a, ha⟩).symm.trans e').trans (hj₂ ⟨b, hb⟩)))
  · intro x hx
    exact (Manifold.Orientation.preservesAt_iff_other _ _ j₁ x).2 (ho₁ x (hz₁ ▸ hx))
  · intro y hy
    exact (Manifold.Orientation.preservesAt_iff_other _ _ j₂ y).2 (ho₂ y (hz₂ ▸ hy))
  · rw [hz₁, hz₂]
    refine eq_univ_of_forall fun z => ?_
    rcases h.cover.symm ▸ mem_univ z with ⟨p, rfl⟩ | ⟨q, rfl⟩
    · exact .inl ⟨p, p.2, hj₁ p⟩
    · exact .inr ⟨q, q.2, hj₂ q⟩
  · rw [hz₁, hz₂]
    refine Subset.antisymm ?_ ?_
    · rintro z ⟨⟨a, ha, rfl⟩, b, hb, e'⟩
      obtain ⟨u, hu, t, ht, ha', -⟩ := (h.eq_iff ⟨a, ha⟩ ⟨b, hb⟩).1
        (by rw [← hj₁, ← hj₂]; exact e'.symm)
      obtain ⟨x, hx, hxt, -⟩ := exists_radialShrink_eq (mem_sphere_zero_iff_norm.1 hu) ht
      exact ⟨_, ⟨x, hx, rfl⟩, by rw [comp_apply, hxt]; exact congrArg j₁ ha'.symm⟩
    · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨mem_image_of_mem j₁ (hne₁ hx), ⟨_, hne₂ (hinv hx), (hglue x hx).symm⟩⟩

end Canon
