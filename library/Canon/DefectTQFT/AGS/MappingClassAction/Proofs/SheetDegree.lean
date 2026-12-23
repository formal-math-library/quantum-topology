import Canon.DefectTQFT.AGS.MappingClassAction.Proofs.SheetCore
import Canon.Lemmas.Surface.TwistTransvection.CircleMaps
import Canon.Surface.DehnTwist

/-!
# The handedness of the twist round the hole of a first loop

A loop of the standard pattern crosses the dual map of the annulus of another one in the strip
only, so the degree on it is the difference of the values at its two feet: minus one for the
second loop of a handle across the annulus of the first, one the other way round.  So the
right-handed twist about the core of the annulus of the first loop, which adds to a map to the
circle its degree on the core times the dual map, does not act on the second loop as the twist
`twistA` does.

## Main results

* `DefectTQFT.AGS.loopDegree_loopClass`: the degrees.
* `DefectTQFT.AGS.degree_core_eq`: the degree on the core is that on the loop.
* `DefectTQFT.AGS.exists_rightTwist_not_induces_twistA`: the handedness.
-/

open Set Function Topology FactorizationHomology Bruschlinsky
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace DefectTQFT.AGS

open BandCoordinates
open Surface.AnnulusTwist (profile profile_of_le profile_of_ge contDiff_profile)

variable {g : ℕ} (i : Fin (2 * g))

/-- The size of the ellipse through a point. -/
def ovalSize (q : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  √(((q 0 - handleMid i) / (23 / 20)) ^ 2 + ((q 1 + 1 / 2) / (13 / 10)) ^ 2)

/-- The value of the dual map over a point of the strip, in turns. -/
def crossValue (q : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  profile ((ovalSize i q - 9 / 10) / (3 / 20))

theorem continuous_crossValue : Continuous (crossValue i) := by
  unfold crossValue ovalSize
  exact contDiff_profile.continuous.comp (by fun_prop)

theorem crossValue_of_le {q : EuclideanSpace ℝ (Fin 2)}
    (h : ((q 0 - handleMid i) / (23 / 20)) ^ 2 + ((q 1 + 1 / 2) / (13 / 10)) ^ 2 ≤ (9 / 10) ^ 2) :
    crossValue i q = 0 := by
  refine profile_of_le ?_
  have : ovalSize i q ≤ 9 / 10 := (Real.sqrt_le_left (by norm_num)).2 h
  rw [div_le_iff₀ (by norm_num)]
  linarith

theorem crossValue_of_ge {q : EuclideanSpace ℝ (Fin 2)}
    (h : (21 / 20) ^ 2 ≤ ((q 0 - handleMid i) / (23 / 20)) ^ 2 + ((q 1 + 1 / 2) / (13 / 10)) ^ 2) :
    crossValue i q = 1 := by
  refine profile_of_ge ?_
  have : 21 / 20 ≤ ovalSize i q := (Real.le_sqrt' (by norm_num)).2 h
  rw [le_div_iff₀ (by norm_num)]
  linarith

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [CompactSpace S] [T2Space S] {o : Manifold.Orientation (𝓡 2) S}
  (e : FatGraph (standardPattern g) o) {j : Fin (2 * g)} {d : C(S, Circle)}
  (hd : ∀ p, d (sheetAnnulus e i p) = Circle.exp (2 * Real.pi * profile p.2))
  (hdo : ∀ x, x ∉ range (sheetAnnulus e i) → d x = 1)

include hd hdo in
/-- The dual map over the strip, in every sheet. -/
theorem dual_strip {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ stripRegion) :
    d (sheetMap e.toMap j q) = Circle.exp (2 * Real.pi * crossValue i q) := by
  have hsame : sheetMap e.toMap j q = sheetMap e.toMap i q := by
    rw [sheetMap, sheetMap, sheetExt_of_mem j (stripRegion_subset j hq),
      sheetExt_of_mem i (stripRegion_subset i hq)]
    refine congrArg e.toMap (ULift.ext _ _ (Subtype.ext (Prod.ext rfl ?_)))
    show _ * min (q 1) 0 = _ * min (q 1) 0
    rw [min_eq_right hq.1.le, mul_zero, mul_zero]
  rw [hsame]
  by_cases hr : sheetMap e.toMap i q ∈ range (sheetAnnulus e i)
  · obtain ⟨p, hp⟩ := hr
    have hpq : ringPoint i (p.1, (p.2 : ℝ)) = q :=
      injOn_sheetExt i (ringPoint_mem i p.2.2) (stripRegion_subset i hq)
        (e.isFatGraphEmbedding.1.injective hp)
    have h0 : (0 : ℝ) ≤ p.2 := p.2.2.1
    have hz := Surface.circle_re_sq_add_im_sq p.1
    have hs : ovalSize i q = 9 / 10 + 3 / 20 * p.2 := by
      rw [← hpq, ovalSize, Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
      simp [ringPoint, ovalPoint]
      field_simp
      linear_combination (21902400 + 7300800 * (p.2 : ℝ) + 608400 * (p.2 : ℝ) ^ 2) * hz
    rw [← hp, hd, crossValue, hs, show (9 / 10 + 3 / 20 * (p.2 : ℝ) - 9 / 10) / (3 / 20) = p.2 by
      ring]
  · rw [hdo _ hr]
    rcases le_or_gt (ovalSize i q) (9 / 10) with h | h
    · rw [crossValue, profile_of_le, mul_zero, Circle.exp_zero]
      rw [div_le_iff₀ (by norm_num)]
      linarith
    rcases le_or_gt (21 / 20) (ovalSize i q) with h' | h'
    · rw [crossValue, profile_of_ge, mul_one, Circle.exp_two_pi]
      rw [le_div_iff₀ (by norm_num)]
      linarith
    refine absurd ?_ hr
    set r := ovalSize i q with hrdef
    have h0 : (0 : ℝ) < r := by linarith
    have hr2 : r ^ 2 = ((q 0 - handleMid i) / (23 / 20)) ^ 2 + ((q 1 + 1 / 2) / (13 / 10)) ^ 2 :=
      Real.sq_sqrt (by positivity)
    let w : ℂ := ⟨(q 0 - handleMid i) / (23 / 20) / r, (q 1 + 1 / 2) / (13 / 10) / r⟩
    have hw : w ∈ Submonoid.unitSphere ℂ := by
      refine mem_sphere_zero_iff_norm.2 ?_
      rw [Complex.norm_def, Complex.normSq_apply, Real.sqrt_eq_one]
      simp only [w]
      field_simp
      field_simp at hr2
      linear_combination -hr2
    refine ⟨(⟨w, hw⟩, ⟨(r - 9 / 10) / (3 / 20), ?_, ?_⟩), ?_⟩
    · apply div_nonneg <;> linarith
    · rw [div_le_one (by norm_num)]; linarith
    show e.toMap (sheetExt i (ringPoint i _)) = e.toMap (sheetExt i q)
    congr 2
    refine PiLp.ext fun k => ?_
    fin_cases k <;> simp [ringPoint, ovalPoint, w] <;> field_simp <;> ring

include hdo in
/-- The dual map is one on the part below the strip of the sheet of another loop. -/
theorem dual_band (hji : j ≠ i) {q : EuclideanSpace ℝ (Fin 2)} (hq : q 1 ≤ 0)
    (hm : q ∈ sheetSet (standardPattern g) j) : d (sheetMap e.toMap j q) = 1 := by
  refine hdo _ fun ⟨p, hp⟩ => hji ?_
  have h := e.isFatGraphEmbedding.1.injective hp
  rw [sheetExt_of_mem i (ringPoint_mem i (p := (p.1, (p.2 : ℝ))) p.2.2),
    sheetExt_of_mem j hm] at h
  have hq' : ringPoint i (p.1, (p.2 : ℝ)) = q :=
    congrArg (fun m : GluingPattern.Carrier.{0} (standardPattern g) => m.down.1.1) h
  have hz : ((i : ℕ) + 1 : ℝ) * min (ringPoint i (p.1, (p.2 : ℝ)) 1) 0 =
      ((j : ℕ) + 1 : ℝ) * min (q 1) 0 :=
    congrArg (fun m : GluingPattern.Carrier.{0} (standardPattern g) => m.down.1.2) h
  have hi := ringPoint_mem i (p := (p.1, (p.2 : ℝ))) p.2.2
  rw [hq', min_eq_left hq] at hz
  rw [hq'] at hi
  rcases hq.lt_or_eq with hlt | heq
  · exact Fin.ext (by exact_mod_cast (add_right_cancel (mul_right_cancel₀ hlt.ne hz.symm) :
      ((j : ℕ) : ℝ) = (i : ℕ)))
  · rcases hm with hm | hm
    · linarith [hm.1]
    rcases hi with hi | hi
    · linarith [hi.1]
    exact GluingPattern.eq_of_mem_band (standardPattern g) hm hi (by linarith)

include hd hdo in
/-- The degree of the dual map on the loop of another band: the difference of its values at the
two feet. -/
theorem loopDegree_loopClass (hji : j ≠ i) {εL εR : ℤ}
    (hL : ∀ y, 0 < y → y ≤ 1 / 2 →
      crossValue i (footVec ((standardPattern g).toEquiv (.inl j)) y) = εL)
    (hR : ∀ y, 0 < y → y ≤ 1 / 2 →
      crossValue i (footVec ((standardPattern g).toEquiv (.inr j)) y) = εR) :
    loopDegree (e.toMap (basePoint (standardPattern g))) d (loopClass e.toMap j) =
      Multiplicative.ofAdd (εL - εR) := by
  set Lt := footVec ((standardPattern g).toEquiv (.inl j)) (1 / 2)
  set Lb := footVec ((standardPattern g).toEquiv (.inl j)) (-3 / 2)
  set Rb := footVec ((standardPattern g).toEquiv (.inr j)) (-3 / 2)
  set Rt := footVec ((standardPattern g).toEquiv (.inr j)) (1 / 2)
  have hc : Continuous fun q => 2 * Real.pi * crossValue i q :=
    continuous_const.mul (continuous_crossValue i)
  have hLt : 2 * Real.pi * crossValue i Lt = 2 * Real.pi * εL := by
    rw [hL _ (by norm_num) le_rfl]
  have hRt : 2 * Real.pi * crossValue i Rt + 2 * Real.pi * (εL - εR) = 2 * Real.pi * εL := by
    rw [hR _ (by norm_num) le_rfl]; ring
  let p1 : Path (2 * Real.pi * crossValue i baseVec) (2 * Real.pi * εL) :=
    ((Path.segment baseVec Lt).map hc).cast rfl hLt.symm
  let p5 : Path (2 * Real.pi * (εL : ℝ))
      (2 * Real.pi * crossValue i baseVec + 2 * Real.pi * (εL - εR)) :=
    ((Path.segment Rt baseVec).map (hc.add continuous_const)).cast hRt.symm rfl
  let Γ := (((p1.trans (Path.refl _)).trans (Path.refl _)).trans (Path.refl _)).trans p5
  refine (Circle.fundamentalGroupEquiv_apply_eq_iff _ Γ.toContinuousMap (fun t => ?_) _).2 ?_
  · show Circle.exp (Γ t) = d (e.toMap (sheet _ j ⟨planeLoop _ j t, planeLoop_mem _ j t⟩))
    rw [← sheetExt_of_mem j (planeLoop_mem _ j t)]
    show _ = d (sheetMap e.toMap j _)
    have hone : ∀ n : ℤ, Circle.exp (2 * Real.pi * n) = 1 := fun n => by
      rw [mul_comm, Circle.exp_int_mul_two_pi]
    have hseg : ∀ (a b : EuclideanSpace ℝ (Fin 2)) (u : I) (k : Fin 2),
        Path.segment a b u k = (1 - (u : ℝ)) * a k + u * b k := fun a b u k => by
      simp [AffineMap.lineMap_apply]; ring
    obtain ⟨hlt, hrt⟩ := foot_coords j (1 / 2)
    obtain ⟨hlb, hrb⟩ := foot_coords j (-3 / 2)
    obtain ⟨⟨qS, ltS, rtS⟩, -⟩ := turnPoint_mem j
    replace ltS : Lt ∈ stripRegion := by rw [show Lt = _ from hlt]; exact ltS
    replace rtS : Rt ∈ stripRegion := by rw [show Rt = _ from hrt]; exact rtS
    simp only [Γ, planeLoop, Path.trans_apply]
    split_ifs
    · rw [dual_strip i e hd hdo (segment_mem (regions_convex j).1 qS ltS _)]
      rfl
    · -- the left leg
      generalize (⟨_, _⟩ : I) = u
      have h0 : Path.segment Lt Lb u 0 = handleMid j - 1 := by
        rw [hseg, show Lt = _ from hlt, show Lb = _ from hlb]; simp; ring
      have h1 : Path.segment Lt Lb u 1 = 1 / 2 - 2 * u := by
        rw [hseg, show Lt = _ from hlt, show Lb = _ from hlb]; simp; ring
      rw [Path.refl_apply, hone]
      symm
      rcases le_or_gt (Path.segment Lt Lb u 1) 0 with hy | hy
      · exact dual_band i e hdo hji hy (leftRegion_subset j ⟨by rw [h1]; linarith [u.2.2],
          by linarith, by linarith, by linarith⟩)
      · rw [dual_strip i e hd hdo ⟨hy, by rw [h1]; linarith [u.2.1]⟩,
          show Path.segment Lt Lb u = footVec ((standardPattern g).toEquiv (.inl j))
            (Path.segment Lt Lb u 1) by
            rw [(foot_coords j _).1]; ext k; fin_cases k; exacts [h0, rfl],
          hL _ hy (by rw [h1]; linarith [u.2.1]), hone]
    · -- the bar
      generalize (⟨_, _⟩ : I) = u
      have hm := segment_mem (regions_convex j).2.2.2 (a := Lb) (b := Rb)
        (by rw [show Lb = _ from hlb]; exact (turnPoint_mem j).2.2.1.1)
        (by rw [show Rb = _ from hrb]; exact (turnPoint_mem j).2.2.1.2) u
      rw [Path.refl_apply, hone, dual_band i e hdo hji (by linarith [hm.2.1])
        (barRegion_subset j hm)]
    · -- the right leg
      generalize (⟨_, _⟩ : I) = u
      have h0 : Path.segment Rb Rt u 0 = handleMid j + 1 := by
        rw [hseg, show Rt = _ from hrt, show Rb = _ from hrb]; simp; ring
      have h1 : Path.segment Rb Rt u 1 = 2 * u - 3 / 2 := by
        rw [hseg, show Rt = _ from hrt, show Rb = _ from hrb]; simp; ring
      rw [Path.refl_apply, hone]
      symm
      rcases le_or_gt (Path.segment Rb Rt u 1) 0 with hy | hy
      · exact dual_band i e hdo hji hy (rightRegion_subset j ⟨by rw [h1]; linarith [u.2.1],
          by linarith, by linarith, by linarith⟩)
      · rw [dual_strip i e hd hdo ⟨hy, by rw [h1]; linarith [u.2.2]⟩,
          show Path.segment Rb Rt u = footVec ((standardPattern g).toEquiv (.inr j))
            (Path.segment Rb Rt u 1) by
            rw [(foot_coords j _).2]; ext k; fin_cases k; exacts [h0, rfl],
          hR _ hy (by rw [h1]; linarith [u.2.2]), hone]
    · rw [dual_strip i e hd hdo (segment_mem (regions_convex j).1 rtS qS _)]
      show Circle.exp (2 * Real.pi * crossValue i _ + 2 * Real.pi * (εL - εR)) = _
      rw [Circle.exp_add, ← Int.cast_sub, hone, mul_one]
  · show Γ 1 = Γ 0 + ((εL - εR : ℤ) : ℝ) * (2 * Real.pi)
    rw [Γ.source, Γ.target]
    push_cast
    ring

/-- The degree of a map to the circle on a closed curve is its degree on every class that the
curve represents. -/
theorem toAdd_loopDegree_of_loopRepresents {X : Type*} [TopologicalSpace X] {x₀ : X}
    {γ : C(Circle, X)} {c : FundamentalGroup X x₀} {u : C(X, Circle)}
    (h : Canon.LoopRepresents (fun t : ℝ => γ (Circle.exp (2 * Real.pi * t))) c) :
    Multiplicative.toAdd (loopDegree x₀ u c) = degree γ (cls u) := by
  obtain ⟨ℓ, p, hℓ, rfl⟩ := h
  obtain ⟨F, hF⟩ := Circle.exists_lift (u.comp γ)
  obtain ⟨P, hP⟩ := Circle.exists_lift_exp (p.map u.continuous)
  obtain ⟨n, hn⟩ : ∃ n : ℤ, F 0 = P 1 + n * (2 * Real.pi) := by
    refine Circle.exp_eq_exp.1 ((hF 0).trans ?_)
    rw [hP 1, (p.map u.continuous).target]
    show u (γ (Circle.exp 0)) = u (γ (Circle.exp (2 * Real.pi * 0)))
    rw [mul_zero]
  set D : ℝ := (degree γ (cls u) : ℤ) * (2 * Real.pi) with hD
  have h1 : F (2 * Real.pi * 1) - n * (2 * Real.pi) = P 1 + D := by
    have := Circle.lift_add_two_pi F.continuous hF 0
    rw [zero_add] at this
    rw [mul_one, this, hn, hD, degree_cls]
    ring
  let a₁ : Path (P 0) (P 1) := ⟨P, rfl, rfl⟩
  let a₂ : Path (P 1) (P 1 + D) :=
    ⟨⟨fun t : I => F (2 * Real.pi * (t : ℝ)) - n * (2 * Real.pi), by fun_prop⟩,
      by show F (2 * Real.pi * 0) - _ = _; rw [mul_zero, hn]; ring, h1⟩
  let a₃ : Path (P 1 + D) (P 0 + D) := a₁.symm.map (continuous_id.add continuous_const)
  refine congrArg Multiplicative.toAdd ((Circle.fundamentalGroupEquiv_apply_eq_iff _
    ((a₁.trans a₂).trans a₃).toContinuousMap (fun t => ?_) (degree γ (cls u))).2 ?_)
  · show Circle.exp ((a₁.trans a₂).trans a₃ t) = u ((p.trans ℓ).trans p.symm t)
    simp only [Path.trans_apply]
    split_ifs
    · exact hP _
    · show Circle.exp (F _ - n * (2 * Real.pi)) = _
      rw [sub_eq_add_neg, Circle.exp_add, Circle.exp_neg, Circle.exp_int_mul_two_pi, inv_one,
        mul_one, hF, hℓ]
      rfl
    · show Circle.exp (P _ + D) = _
      rw [hD, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one, hP]
      rfl
  · show ((a₁.trans a₂).trans a₃) 1 = ((a₁.trans a₂).trans a₃) 0 + _
    rw [Path.source, Path.target]

theorem sheetAnnulus_core (t : ℝ) :
    Surface.core (sheetAnnulus e i) (Circle.exp (2 * Real.pi * t)) =
      sheetMap e.toMap i (corePoint i t) := by
  show e.toMap (sheetExt i (ringPoint i _)) = e.toMap (sheetExt i (corePoint i t))
  rw [ringPoint, corePoint]
  norm_num

/-- The degree on the core is that on the loop of the band. -/
theorem degree_core_eq (u : C(S, Circle)) :
    Multiplicative.toAdd (loopDegree (e.toMap (basePoint (standardPattern g))) u
      (loopClass e.toMap i)) = degree (Surface.core (sheetAnnulus e i)) (cls u) := by
  refine toAdd_loopDegree_of_loopRepresents ?_
  simp only [sheetAnnulus_core i e]
  exact loopRepresents_sheetAnnulus e.toMap i

theorem handleMid_index (k : Fin g) :
    handleMid (indexA k) = 4 * (k : ℕ) + 3 / 2 ∧ handleMid (indexB k) = 4 * (k : ℕ) + 5 / 2 := by
  constructor
  · simp only [handleMid, Nat.mul_mod_right, Nat.mul_div_cancel_left _ two_pos]
    norm_num
  · simp only [handleMid, show (2 * (k : ℕ) + 1) / 2 = k by omega,
      show (2 * (k : ℕ) + 1) % 2 = 1 by omega]
    norm_num
    ring

theorem indexB_ne_indexA (k : Fin g) : indexB k ≠ indexA k := fun h => by
  simp [Fin.ext_iff] at h

theorem loopDegree_second (k : Fin g) {u : C(S, Circle)}
    (hu : ∀ p, u (sheetAnnulus e (indexB k) p) = Circle.exp (2 * Real.pi * profile p.2))
    (huo : ∀ x, x ∉ range (sheetAnnulus e (indexB k)) → u x = 1) :
    loopDegree (e.toMap (basePoint (standardPattern g))) u (loopClass e.toMap (indexA k)) =
      Multiplicative.ofAdd (1 - 0 : ℤ) := by
  obtain ⟨mA, mB⟩ := handleMid_index k
  refine loopDegree_loopClass (indexB k) e hu huo (indexB_ne_indexA k).symm (fun y h h' => ?_)
    fun y h h' => ?_
  · rw [(foot_coords (indexA k) y).1, crossValue_of_ge]
    · simp
    · simp [mA, mB]; nlinarith
  · rw [(foot_coords (indexA k) y).2, crossValue_of_le]
    · simp
    · simp [mA, mB]; nlinarith

theorem loopDegree_first (k : Fin g) {u : C(S, Circle)}
    (hu : ∀ p, u (sheetAnnulus e (indexA k) p) = Circle.exp (2 * Real.pi * profile p.2))
    (huo : ∀ x, x ∉ range (sheetAnnulus e (indexA k)) → u x = 1) :
    loopDegree (e.toMap (basePoint (standardPattern g))) u (loopClass e.toMap (indexB k)) =
      Multiplicative.ofAdd (0 - 1 : ℤ) := by
  obtain ⟨mA, mB⟩ := handleMid_index k
  refine loopDegree_loopClass (indexA k) e hu huo (indexB_ne_indexA k) (fun y h h' => ?_)
    fun y h h' => ?_
  · rw [(foot_coords (indexB k) y).1, crossValue_of_le]
    · simp
    · simp [mA, mB]; nlinarith
  · rw [(foot_coords (indexB k) y).2, crossValue_of_ge]
    · simp
    · simp [mA, mB]; nlinarith

/-- The middle circle of an annulus is its core. -/
theorem image_half_eq_range_core {X : Type*} [TopologicalSpace X]
    (a : C(Circle × Icc (0 : ℝ) 1, X)) : a '' {p | (p.2 : ℝ) = 1 / 2} = range (Surface.core a) := by
  ext x
  constructor
  · rintro ⟨⟨z, s⟩, hp, rfl⟩
    obtain rfl : s = ⟨1 / 2, by norm_num⟩ := Subtype.ext hp
    exact ⟨z, rfl⟩
  · rintro ⟨z, rfl⟩
    exact ⟨(z, ⟨1 / 2, by norm_num⟩), rfl, rfl⟩

/-- **The right-handed twist round the hole of a first loop.**  It has a representative that
does not act on the loops as the twist about the first loop. -/
theorem exists_rightTwist_not_induces_twistA (k : Fin g) :
    ∃ f : Surface.diffeoGroup o (∅ : Set S),
      Surface.IsDehnTwist o ∅ (range (Surface.core (sheetAnnulus e (indexA k))))
          (QuotientGroup.mk f) ∧
        ∀ φ, (f : S ≃ₜ S).Induces (graphMarking e.toMap) φ → φ ≠ twistA k := by
  have he := fun i => isEmbedding_sheetAnnulus e i
  have hbij := fun i => Surface.AnnulusExtension.bijective_mfderiv_of_preserves
    (preserves_sheetAnnulus e i)
  obtain ⟨f, hfe, hfo⟩ := Surface.AnnulusExtension.exists_twist o (P := (∅ : Set S))
    (he (indexA k)).injective (contMDiff_sheetAnnulus e (indexA k)) (hbij _) (disjoint_empty _)
  refine ⟨f, ⟨sheetAnnulus e (indexA k), f, he _, contMDiff_sheetAnnulus e _,
    preserves_sheetAnnulus e _, disjoint_empty _, ?_, hfe, hfo, rfl⟩, ?_⟩
  · exact image_half_eq_range_core _
  rintro φ ⟨p, hp⟩ rfl
  set x := e.toMap (basePoint (standardPattern g))
  obtain ⟨dA, hA, hAo⟩ := Surface.exists_dualMap (he (indexA k))
    (contMDiff_sheetAnnulus e _) (hbij _)
  obtain ⟨u, hu, huo⟩ := Surface.exists_dualMap (he (indexB k))
    (contMDiff_sheetAnnulus e _) (hbij _)
  have huA := loopDegree_second e k hu huo
  have hdB := loopDegree_first e k hA hAo
  have hcls := Surface.cls_comp_twist (e := sheetAnnulus e (indexA k)) (he _)
    (contMDiff_sheetAnnulus e _) (hbij _) (f := ((f : S ≃ₜ S) : C(S, S))) hfe hfo hA hAo u
  rw [← degree_core_eq, huA] at hcls
  have hstep : Multiplicative.toAdd (loopDegree x u (graphMarking e.toMap (twistA k (handleB k)))) =
      Multiplicative.toAdd (loopDegree x (u.comp ((f : S ≃ₜ S) : C(S, S)))
        (graphMarking e.toMap (handleB k))) := by
    rw [hp, loopDegree_apply, loopDegree_apply, FundamentalGroup.map_fundamentalGroupMulEquivOfPath,
      Circle.fundamentalGroupEquiv_mulEquivOfPath, FundamentalGroup.map_comp_apply]
    rfl
  have hL : ∀ (v : C(S, Circle)) (c : FundamentalGroup S x),
      Multiplicative.toAdd (loopDegree x v c) =
        loopPairing x (cls v) (Additive.ofMul (Abelianization.of c)) := fun _ _ => rfl
  rw [(twistA_apply k k).2, if_pos rfl, map_mul, map_mul, toAdd_mul,
    hL (u.comp ((f : S ≃ₜ S) : C(S, S))), hcls, map_add, map_zsmul, AddMonoidHom.add_apply,
    AddMonoidHom.smul_apply, ← hL, ← hL, graphMarking_of, graphMarking_of] at hstep
  simp only [map_inv, toAdd_inv, smul_eq_mul] at hstep
  rw [show loopDegree x u (loopClass e.toMap (indexA k)) = _ from huA,
    show loopDegree x dA (loopClass e.toMap (indexB k)) = _ from hdB] at hstep
  simp only [toAdd_ofAdd] at hstep
  linarith

end DefectTQFT.AGS
