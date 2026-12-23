/-
The standard stars in a surface made of round pieces and bands.
-/
import Canon.Lemmas.Checks.Clasper.FlatCharts.Defs
import Canon.Lemmas.Clasper.RoundPiece.Sides

/-!
# The standard stars in a surface made of round pieces and bands

The standard piece of a constituent and the standard bands at its slots are mapped to the surface
by one smooth map.

## Main results

* `Clasper.exists_starMap`: a map of the piece and maps of the bands which agree near the chords are
  one map.
* `Clasper.IsRoundSurface.exists_isPlaneAtlas`: the standard stars in the surface.
-/

open Set Function Filter Metric Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace Clasper

variable {nl nd nn ne : ℕ}

/-- A chord lies in the standard disc. -/
theorem slotDir_mul_mem_discPlane (k : Fin 3) {z : ℂ} (hz : z ∈ endChord) :
    slotDir k * z ∈ discPlane := by
  refine ⟨by rw [norm_mul, norm_slotDir, one_mul]; exact norm_le_of_mem_endChord hz, fun j => ?_⟩
  by_cases hj : j = k
  · rw [hj, slotCoord_mul_self]
    exact hz.1.le
  · have h1 := slotCoord_other k z.re z.im hj
    rw [Complex.re_add_im] at h1
    have h2 := le_abs_self (slotCoord j (slotDir k * z) + z.re / 2)
    nlinarith [hz.1, hz.2, sqrt_three_bounds.2, abs_nonneg z.im]

/-- A map of the standard disc and maps of the bands at the places of a constituent which agree near
the chords are the restrictions of one map. -/
theorem exists_starMap {Y : Type*} (c : Fin nl ⊕ Fin nd ⊕ Fin nn) (f : ℂ → Y)
    (g : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 → ℂ → Y)
    (hfg : ∀ x, endConstituent x = c → ∀ z ∈ endChord, ∀ᶠ w in 𝓝 z,
      f (slotDir (endSlot x) * w) = g x w) :
    ∃ φ : ℂ → Y, (∀ z ∈ discPlane, ∀ᶠ w in 𝓝 z, φ w = f w) ∧
      ∀ x, endConstituent x = c → ∀ z : ℂ, 2 ≤ z.re → |z.im| ≤ 21 / 10 → ∀ᶠ w in 𝓝 z,
        φ (slotDir (endSlot x) * w) = g x w := by
  classical
  let A : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 → ℂ → Prop := fun x z =>
    endConstituent x = c ∧ 2 < slotCoord (endSlot x) z ∧ |slotSide (endSlot x) z| < 11 / 5
  have hconj : ∀ k (w : ℂ), starRingEnd ℂ (slotDir k) * (slotDir k * w) = w := fun k w => by
    rw [← mul_assoc, Complex.conj_mul', norm_slotDir]
    simp
  have hconj' : ∀ k (w : ℂ), slotDir k * (starRingEnd ℂ (slotDir k) * w) = w := fun k w => by
    rw [← mul_assoc, Complex.mul_conj', norm_slotDir]
    simp
  have huniq : ∀ x y z, A x z → A y z → x = y := fun x y z hx hy => by
    refine eq_of_endConstituent_eq_of_endSlot_eq (hx.1.trans hy.1.symm) ?_
    by_contra hne
    have h1 := slotCoord_other (endSlot x) (slotCoord (endSlot x) z) (slotSide (endSlot x) z)
      (Ne.symm hne)
    rw [slotDir_mul_coords] at h1
    have h2 := le_abs_self (slotCoord (endSlot y) z + slotCoord (endSlot x) z / 2)
    nlinarith [hx.2.1, hx.2.2, hy.2.1, sqrt_three_bounds.2, abs_nonneg (slotSide (endSlot x) z)]
  let φ : ℂ → Y := fun z => if h : ∃ x, A x z then
    g h.choose (starRingEnd ℂ (slotDir (endSlot h.choose)) * z) else f z
  have hφ : ∀ x z, A x z → φ z = g x (starRingEnd ℂ (slotDir (endSlot x)) * z) := fun x z h => by
    have h' : ∃ x, A x z := ⟨x, h⟩
    simp only [φ, dif_pos h', huniq _ _ _ h'.choose_spec h]
  have h1 : ∀ z ∈ discPlane, ∀ᶠ w in 𝓝 z, φ w = f w := fun z hz => by
    have h2 : ∀ᶠ w in 𝓝 z, ∀ x, A x w → f w = g x (starRingEnd ℂ (slotDir (endSlot x)) * w) :=
      eventually_all.2 fun x => by
        by_cases hx : endConstituent x = c
        · rcases (hz.2 (endSlot x)).lt_or_eq with h3 | h3
          · filter_upwards [(slotCoord (endSlot x)).continuous.continuousAt.eventually
              (gt_mem_nhds h3)] with w hw h4
            exact absurd h4.2.1 (not_lt.2 (le_of_lt hw))
          · have h4 : starRingEnd ℂ (slotDir (endSlot x)) * z ∈ endChord := by
              refine ⟨h3, ?_⟩
              have h5 := sq_slotCoord_add_sq_slotSide (endSlot x) z
              rw [h3] at h5
              refine abs_le_of_sq_le_sq (a := slotSide (endSlot x) z) ?_ (by norm_num)
              nlinarith [hz.1, norm_nonneg z]
            have h5 : ContinuousAt (fun w => starRingEnd ℂ (slotDir (endSlot x)) * w) z := by
              fun_prop
            filter_upwards [h5.eventually (hfg x hx _ h4)] with w hw _
            rwa [hconj'] at hw
        · exact .of_forall fun w h => absurd h.1 hx
    filter_upwards [h2] with w hw
    by_cases h : ∃ x, A x w
    · obtain ⟨x, hx⟩ := h
      rw [hφ x w hx, hw x hx]
    · exact dif_neg h
  refine ⟨φ, h1, fun x hx z hz hz' => ?_⟩
  rcases hz.lt_or_eq with h2 | h2
  · filter_upwards [Complex.continuous_re.continuousAt.eventually (lt_mem_nhds h2),
      Complex.continuous_im.abs.continuousAt.eventually
        (gt_mem_nhds (lt_of_le_of_lt hz' (show (21 / 10 : ℝ) < 11 / 5 by norm_num)))] with w h3 h4
    rw [hφ x _ ⟨hx, by rwa [slotCoord_mul_self], by rwa [slotSide_mul_self]⟩, hconj]
  · have h3 := slotDir_mul_mem_discPlane (endSlot x) (z := z) ⟨h2.symm, hz'⟩
    have h4 : ContinuousAt (fun w => slotDir (endSlot x) * w) z := by fun_prop
    filter_upwards [h4.eventually (h1 _ h3), hfg x hx z ⟨h2.symm, hz'⟩] with w h5 h6
    rw [h5, h6]

variable {F : Type*} [TopologicalSpace F] [ChartedSpace ℂ F]
  {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool}
  {ψ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℂ → F} {β : Fin ne → ℂ → F}

/-- The band seen from its other end. -/
theorem bandCoord_stdFlip (s t : Bool) (z : ℂ) :
    bandCoord t (stdFlip (xor s t) (0, z)).2 = 1 - bandCoord s z := by
  apply Complex.ext
  · cases s <;> cases t <;> simp [bandCoord, stdFlip] <;> ring
  · cases s <;> cases t <;> simp [bandCoord, stdFlip]

/-- Every point of the rectangle is a point of the standard band. -/
theorem exists_bandCoord_eq (s : Bool) {w : ℂ} (hw : w ∈ roundBand) :
    ∃ q ∈ stdBand, bandCoord s q.2 = w := by
  have hs : cond s (-1) 1 * cond s (-1) 1 = (1 : ℝ) := by cases s <;> norm_num
  have hs' : |cond s (-1) (1 : ℝ)| = 1 := by cases s <;> norm_num
  refine ⟨(0, ⟨w.re * (6 / 5) + 2, cond s (-1) 1 * (w.im * (21 / 10))⟩), ⟨rfl, ?_, ?_, ?_⟩, ?_⟩
  · show 2 ≤ w.re * (6 / 5) + 2
    linarith [hw.1]
  · show w.re * (6 / 5) + 2 ≤ 16 / 5
    linarith [hw.2.1]
  · show |cond s (-1) 1 * (w.im * (21 / 10))| ≤ 21 / 10
    rw [abs_mul, hs', one_mul, abs_mul, abs_of_pos (show (0 : ℝ) < 21 / 10 by norm_num)]
    linarith [hw.2.2]
  · apply Complex.ext
    · simp only [bandCoord]
      ring
    · simp only [bandCoord]
      linear_combination w.im * hs

omit [TopologicalSpace F] [ChartedSpace ℂ F] in
/-- The edge seen from its two ends. -/
theorem endBand_eq_endBand (ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool)
    (β : Fin ne → ℂ → F) {x y : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3} (hxy : x ≠ y)
    (he : (ends x).1 = (ends y).1) (s t : Bool) (z : ℂ) :
    endBand ends β y t (stdFlip (xor s t) (0, z)).2 = endBand ends β x s z := by
  have h1 : (ends y).2 = !(ends x).2 := by
    have h2 : (ends y).2 ≠ (ends x).2 := fun h => hxy (ends.injective (Prod.ext he h.symm))
    revert h2
    cases (ends y).2 <;> cases (ends x).2 <;> simp
  rw [endBand, endBand, bandCoord_stdFlip, ← he, h1]
  congr 1
  cases (ends x).2 <;> simp [flipRect]

/-- **The standard stars in a surface.** -/
theorem IsRoundSurface.exists_isPlaneAtlas [T2Space F] (h : IsRoundSurface ends ψ β) {U : Set F}
    (hU : IsOpen U)
    (hUβ : ∀ e, ∀ w ∈ roundBand, w.re = 0 ∨ w.re = 1 → |w.im| = 1 → β e w ∈ U) :
    ∃ (ends' : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool) (twist : Fin ne → Bool)
      (φ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℂ → F),
      IsPlaneAtlas 𝓘(ℝ, ℂ) ∅
        (fun l => φ (Sum.inl l) '' piecePlane (nd := nd) (nn := nn) (Sum.inl l))
        (fun d => φ (Sum.inr (Sum.inl d)) '' discPlane)
        (fun v => φ (Sum.inr (Sum.inr v)) '' discPlane) (fun e => β e '' roundBand) ends' twist φ ∧
      ∀ c, MapsTo (φ c) (piecePlane c) (ψ c '' roundPiece c) ∧
        ∀ ζ ∈ roundPiece c, ψ c ζ ∉ U →
          ∃ z ∈ piecePlane c, φ c z = ψ c ζ ∧ (‖ζ‖ < 1 → z ∈ interior discPlane) := by
  obtain ⟨β', hβ', h', hside⟩ := h.exists_side
  have hUβ' : ∀ e, ∀ w ∈ roundBand, w.re = 0 ∨ w.re = 1 → |w.im| = 1 → β' e w ∈ U :=
    fun e w hw h1 h2 => by
      rw [hβ' e hw]
      exact hUβ e w hw h1 h2
  have hedges : (fun e => β e '' roundBand) = fun e => β' e '' roundBand :=
    funext fun e => (hβ' e).image_eq.symm
  rw [hedges]
  obtain ⟨ρ, s, σ, hρ, hσ, hσβ⟩ := h'.exists_pieceMaps hside hU hUβ'
  choose φ hφ hφβ using fun c => exists_starMap c (fun z => ψ c (σ c z))
    (fun x => endBand ends β' (ρ x) (s (ρ x))) (fun x hx z hz => by
      subst hx
      exact hσβ x z hz)
  have hpiece : ∀ c, ∀ z ∈ piecePlane c, φ c =ᶠ[𝓝 z] fun z => ψ c (σ c z) := fun c z hz =>
    hφ c z (piecePlane_subset c hz)
  have hband : ∀ x, ∀ q ∈ stdBand, ∀ᶠ w in 𝓝 q.2,
      φ (endConstituent x) (slotDir (endSlot x) * w) = endBand ends β' (ρ x) (s (ρ x)) w :=
    fun x q hq => hφβ _ x rfl q.2 hq.2.1 hq.2.2.2
  have hcoord : ∀ t, ∀ q ∈ stdBand, bandCoord t q.2 ∈ roundBand := fun t q hq =>
    bandCoord_mem hq.2.1 hq.2.2.1 hq.2.2.2
  have hconj : ∀ k (w : ℂ), starRingEnd ℂ (slotDir k) * (slotDir k * w) = w := fun k w =>
    congrArg Prod.snd (slotRotInv_slotRot k (0, w))
  have hconj' : ∀ k (w : ℂ), slotDir k * (starRingEnd ℂ (slotDir k) * w) = w := fun k w =>
    congrArg Prod.snd (slotRot_slotRotInv k (0, w))
  let twist : Fin ne → Bool := fun e => xor (s (ends.symm (e, false))) (s (ends.symm (e, true)))
  have htwist : ∀ x y, x ≠ y → (ends x).1 = (ends y).1 → twist (ends x).1 = xor (s x) (s y) := by
    intro x y hxy he
    obtain ⟨⟨e, t⟩, rfl⟩ := ends.symm.surjective x
    obtain ⟨⟨e', t'⟩, rfl⟩ := ends.symm.surjective y
    simp only [Equiv.apply_symm_apply] at he ⊢
    subst he
    cases t <;> cases t'
    exacts [absurd rfl hxy, rfl, Bool.xor_comm _ _, absurd rfl hxy]
  have hdiff : ∀ c, ∀ p ∈ stdStar c, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (φ c) p.2 := by
    rintro c p (hp | hp)
    · have hz := ((mem_stdPiece_iff c p).1 hp).2
      exact isLocalDiffeomorphAt_congr_of_eventuallyEq (IsLocalDiffeomorphAt.comp _ _
        (isLocalDiffeomorphAt_of_det_pos ((hσ c).contDiffAt _ hz) ((hσ c).det_pos _ hz))
        (h'.piece_diffeo c _ ((hσ c).mapsTo hz))) (hpiece c _ hz).symm
    · obtain ⟨⟨x, rfl⟩, q, hq, rfl⟩ := mem_iUnion.1 hp
      have h0 : starRingEnd ℂ (slotDir (endSlot x)) ≠ 0 := by
        rw [Ne, map_eq_zero, ← norm_eq_zero, norm_slotDir]
        exact one_ne_zero
      have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞
          (fun z => starRingEnd ℂ (slotDir (endSlot x)) * z) (slotDir (endSlot x) * q.2) :=
        isLocalDiffeomorphAt_of_det_pos
          (.of_forall fun w => (contDiff_const.mul contDiff_id).contDiffAt)
          (det_fderiv_pos_of_hasDerivAt (by
            simpa using (hasDerivAt_id (slotDir (endSlot x) * q.2)).const_mul
              (starRingEnd ℂ (slotDir (endSlot x)))) h0)
      have h2 := h'.endBand_diffeo (ρ x) (s (ρ x)) (hcoord (s (ρ x)) q hq)
      rw [← hconj (endSlot x) q.2] at h2
      refine isLocalDiffeomorphAt_congr_of_eventuallyEq (IsLocalDiffeomorphAt.comp _ _ h1 h2) ?_
      have h3 := h1.contMDiffAt.continuousAt
      rw [ContinuousAt, hconj] at h3
      filter_upwards [h3.eventually (hband x q hq)] with w hw
      rw [hconj'] at hw
      exact hw.symm
  have hmaps : ∀ c, MapsTo (φ c) (piecePlane c) (ψ c '' roundPiece c) := fun c z hz => by
    rw [(hpiece c z hz).self_of_nhds]
    exact mem_image_of_mem _ ((hσ c).mapsTo hz)
  have hstd : ∀ c, φ c '' piecePlane c = (fun p => φ c p.2) '' stdPiece c := fun c => by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨(0, z), (mem_stdPiece_iff c _).2 ⟨rfl, hz⟩, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p.2, ((mem_stdPiece_iff c p).1 hp).2, rfl⟩
  have hedge : ∀ x, ∀ q ∈ stdBand, φ (endConstituent x) (slotRot (endSlot x) q).2 =
      endBand ends β' (ρ x) (s (ρ x)) q.2 := fun x q hq => (hband x q hq).self_of_nhds
  have hflip : ∀ x y, x ≠ y → (ends (ρ x)).1 = (ends (ρ y)).1 → ∀ z,
      endBand ends β' (ρ y) (s (ρ y)) (stdFlip (twist (ends (ρ x)).1) (0, z)).2 =
        endBand ends β' (ρ x) (s (ρ x)) z := fun x y hxy he z => by
    rw [htwist _ _ (ρ.injective.ne hxy) he]
    exact endBand_eq_endBand ends β' (ρ.injective.ne hxy) he _ _ z
  have hflip0 : ∀ (t : Bool) (q : ℝ × ℂ), q.1 = 0 → (0, (stdFlip t q).2) = stdFlip t q ∧
      stdFlip t (0, q.2) = stdFlip t q := fun t q hq => by
    have h1 : ((0 : ℝ), q.2) = q := Prod.ext hq.symm rfl
    refine ⟨Prod.ext ?_ rfl, by rw [h1]⟩
    cases t <;> simp [stdFlip, hq]
  -- two points of pieces
  have hPP : ∀ c c', ∀ p ∈ stdPiece c, ∀ p' ∈ stdPiece c', φ c p.2 = φ c' p'.2 →
      c = c' ∧ p = p' := fun c c' p hp p' hp' e => by
    rw [mem_stdPiece_iff] at hp hp'
    rw [(hpiece c _ hp.2).self_of_nhds, (hpiece c' _ hp'.2).self_of_nhds] at e
    obtain ⟨rfl, h1⟩ := h'.piece_inj c c' _ ((hσ c).mapsTo hp.2) _ ((hσ c').mapsTo hp'.2) e
    exact ⟨rfl, Prod.ext (hp.1.trans hp'.1.symm) ((hσ c).injOn hp.2 hp'.2 h1)⟩
  have hchord : ∀ x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3, ∀ q ∈ stdBand, q.2.re = 2 →
      slotRot (endSlot x) q ∈ stdPiece (endConstituent x) := fun x q hq hq2 => by
      have h1 := slotDir_mul_mem_discPlane (endSlot x) (z := q.2) ⟨hq2, hq.2.2.2⟩
      refine (mem_stdPiece_iff _ _).2 ⟨hq.1, ?_⟩
      rcases x with l | d | ⟨v, k⟩
      · refine ⟨h1, fun h2 => ?_⟩
        have h3 : ‖slotDir 0 * q.2‖ < 1 / 2 := mem_ball_zero_iff.1 h2
        rw [norm_mul, norm_slotDir, one_mul] at h3
        linarith [Complex.re_le_norm q.2]
      exacts [h1, h1]
  -- a point of a piece and a point of a band
  have hPB : ∀ c, ∀ p ∈ stdPiece c, ∀ x, ∀ q ∈ stdBand,
      φ c p.2 = φ (endConstituent x) (slotRot (endSlot x) q).2 →
      (c = endConstituent x ∧ p = slotRot (endSlot x) q) ∨ ∃ y, x ≠ y ∧
        (ends (ρ x)).1 = (ends (ρ y)).1 ∧ endConstituent y = c ∧
          p = slotRot (endSlot y) (stdFlip (twist (ends (ρ x)).1) q) := fun c p hp x q hq e => by
    have hp' := (mem_stdPiece_iff c p).1 hp
    have e' := e
    rw [(hpiece c _ hp'.2).self_of_nhds, hedge x q hq] at e'
    obtain ⟨b, hb, hb0⟩ := h'.exists_end (flipRect_mem (hcoord (s (ρ x)) q hq))
      ((hσ c).mapsTo hp'.2) e'.symm
    by_cases hbx : b = (ends (ρ x)).2
    · subst hbx
      rw [flipRect_flipRect] at hb0
      refine Or.inl (hPP _ _ p hp _ (hchord x q hq ?_) e)
      simp only [bandCoord] at hb0
      linarith
    · have hy : ends (ρ (ρ.symm (ends.symm ((ends (ρ x)).1, b)))) = ((ends (ρ x)).1, b) := by simp
      set y := ρ.symm (ends.symm ((ends (ρ x)).1, b)) with hydef
      have hxy : x ≠ y := fun h' => hbx (by rw [h', hy])
      have he : (ends (ρ x)).1 = (ends (ρ y)).1 := by rw [hy]
      have hyc : endConstituent y = c := by
        rw [← hρ y, ← hb, hydef, Equiv.apply_symm_apply]
      refine Or.inr ⟨y, hxy, he, hyc, ?_⟩
      have hq' := stdFlip_mem_stdBand (twist (ends (ρ x)).1) hq
      refine (hPP c _ p hp _ (hchord y _ hq' ?_) ?_).2
      · have h1 : (stdFlip (twist (ends (ρ x)).1) q).2.re = 26 / 5 - q.2.re := by
          cases twist (ends (ρ x)).1 <;> simp [stdFlip]
        have h2 : b = !(ends (ρ x)).2 := by
          revert hbx
          cases b <;> cases (ends (ρ x)).2 <;> simp
        rw [h2] at hb0
        rw [h1]
        have h3 : 1 - (bandCoord (s (ρ x)) q.2).re = 0 := by
          revert hb0
          cases (ends (ρ x)).2 <;> simp [flipRect]
        simp only [bandCoord] at h3
        linarith
      · rw [e, hedge x q hq, hedge y _ hq', ← (hflip0 _ q hq.1).2, hflip x y hxy he]
  have hBB : ∀ x, ∀ q ∈ stdBand, ∀ q' ∈ stdBand,
      endBand ends β' (ρ x) (s (ρ x)) q.2 = endBand ends β' (ρ x) (s (ρ x)) q'.2 → q = q' :=
    fun x q hq q' hq' e => Prod.ext (hq.1.trans hq'.1.symm) (bandCoord_injective _
      (flipRect_injective _ (h'.band_inj _ _ _ (flipRect_mem (hcoord _ q hq)) _
        (flipRect_mem (hcoord _ q' hq')) e).2))
  refine ⟨ρ.trans ends, twist, φ, ⟨fun c p hp => ?_, fun c p hp => ?_, fun c p hp =>
    BoundarylessManifold.isInteriorPoint, fun l => hstd (Sum.inl l), fun d => hstd _,
    fun v => hstd _, fun x => ?_,
    fun x y hxy he q hq => ?_, fun c c' p hp p' hp' e => ?_, fun l => disjoint_empty _, fun v =>
    disjoint_empty _, fun e => disjoint_empty _, fun d ζ hζ hζ' => absurd hζ' (notMem_empty _)⟩,
    fun c => ⟨hmaps c, fun ζ hζ hζU => ?_⟩⟩
  · obtain ⟨Φ, h1, h2⟩ := hdiff c p hp
    filter_upwards [Φ.open_source.mem_nhds h1] with ζ hζ
    exact IsLocalDiffeomorphAt.contMDiffAt ⟨Φ, hζ, h2⟩
  · exact ((hdiff c p hp).mfderivToContinuousLinearEquiv (by simp)).injective
  · ext y
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨q, hq, hqw⟩ := exists_bandCoord_eq (s (ρ x)) (flipRect_mem (b := (ends (ρ x)).2) hw)
      refine ⟨q, hq, (hedge x q hq).trans ?_⟩
      rw [endBand, hqw, flipRect_flipRect]
      rfl
    · rintro ⟨q, hq, rfl⟩
      exact ⟨_, flipRect_mem (hcoord _ q hq), (hedge x q hq).symm⟩
  · have hc : Continuous fun ζ : ℂ => (stdFlip (twist (ends (ρ x)).1) (0, ζ)).2 := by
      cases twist (ends (ρ x)).1
      · exact continuous_const.sub continuous_id
      · exact continuous_const.sub Complex.continuous_conj
    have h1 := hband y _ (stdFlip_mem_stdBand (twist (ends (ρ x)).1) hq)
    rw [← (hflip0 _ q hq.1).2] at h1
    filter_upwards [hband x q hq, hc.continuousAt.eventually h1] with ζ h2 h3
    exact h2.trans ((hflip x y hxy he ζ).symm.trans h3.symm)
  · rcases hp with hp | hp
    · rcases hp' with hp' | hp'
      · exact Or.inl (hPP c c' p hp p' hp' e)
      · obtain ⟨⟨x, rfl⟩, q, hq, rfl⟩ := mem_iUnion.1 hp'
        refine (hPB c p hp x q hq e).imp id ?_
        rintro ⟨y, hxy, he, hy, hpy⟩
        refine ⟨y, x, hxy.symm, he.symm, hy, rfl, _, stdFlip_mem_stdBand _ hq, hpy, ?_⟩
        show _ = slotRot (endSlot x) (stdFlip (twist (ends (ρ y)).1) _)
        rw [← he, stdFlip_stdFlip]
    · obtain ⟨⟨x, rfl⟩, q, hq, rfl⟩ := mem_iUnion.1 hp
      rcases hp' with hp' | hp'
      · refine (hPB c' p' hp' x q hq e.symm).imp (fun h1 => ⟨h1.1.symm, h1.2.symm⟩) ?_
        rintro ⟨y, hxy, he, hy, hpy⟩
        exact ⟨x, y, hxy, he, rfl, hy, q, hq, rfl, hpy⟩
      · obtain ⟨⟨y, rfl⟩, q', hq', rfl⟩ := mem_iUnion.1 hp'
        have e' := ((hedge x q hq).symm.trans e).trans (hedge y q' hq')
        by_cases hxy : x = y
        · subst hxy
          exact Or.inl ⟨rfl, by rw [hBB x q hq q' hq' e']⟩
        · have he : (ends (ρ x)).1 = (ends (ρ y)).1 := (h'.band_inj _ _ _
            (flipRect_mem (hcoord _ q hq)) _ (flipRect_mem (hcoord _ q' hq')) e').1
          refine Or.inr ⟨x, y, hxy, he, rfl, rfl, q, hq, rfl, ?_⟩
          rw [← hBB y _ (stdFlip_mem_stdBand (twist (ends (ρ x)).1) hq) q' hq' ?_]
          · rfl
          · rw [← (hflip0 _ q hq.1).2, hflip x y hxy he, e']
  · obtain ⟨z, hz, h1, h2⟩ := (hσ c).exists_eq ζ hζ hζU
    exact ⟨z, hz, (hpiece c z hz).self_of_nhds.trans (congrArg (ψ c) h1), h2⟩

end Clasper
