/-
Rectangles of links of a marked surface with their middle lines ending over marked points.
-/
import Canon.Bridge.Proofs.Skein.Marked.EndLevel
import Canon.Bridge.Proofs.Skein.Marked.ParamChange
import Canon.Lemmas.Skein.MarkedEnds

/-!
# Centred parametrisations

If on every end of the rectangles of a link of a marked surface the point over a marked point is
not a corner, the levels are changed near the two ends so that the middle lines end over marked
points.  In every cross-section the change is a fractional linear map of `[-1, 1]` which fixes
both edges, so the link, its good rectangles and everything inside a given closed set away from
the boundary stay what they are.  In particular the bands of a crossing in a ball stay exact.

## Main definitions and results

* `Skein.MarkedBridge.centreMap`: the change of levels.
* `Skein.MarkedBridge.exists_centred`: the centred parametrisation.
* `Skein.MarkedBridge.isArcCrossStrip_of_eqOn_image`: the bands of a crossing stay exact.
-/

noncomputable section

open Set Function Canon Canon.Skein
open scoped Manifold ContDiff

namespace Skein.MarkedBridge

/-- In the cross-section `t` the fractional linear map of `[-1, 1]` which fixes both edges and
sends the middle to `c t`. -/
def centreMap (c : ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1, (p.2 + c p.1) / (1 + c p.1 * p.2))

/-- Where the middle stays the map is the identity. -/
theorem centreMap_of_eq_zero {c : ℝ → ℝ} {p : ℝ × ℝ} (h : c p.1 = 0) : centreMap c p = p := by
  simp [centreMap, h]

/-- The middle goes to the given level. -/
theorem centreMap_middle (c : ℝ → ℝ) (t : ℝ) : centreMap c (t, 0) = (t, c t) := by
  simp [centreMap]

/-- The denominator of the map is positive on the levels of the rectangle. -/
theorem one_add_mul_pos {x s : ℝ} (hx : |x| < 1) (hs : s ∈ Icc (-1 : ℝ) 1) : 0 < 1 + x * s := by
  have h : |x * s| < 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg x) (abs_le.2 hs)).trans_lt hx
  linarith [(abs_lt.1 h).1]

/-- The map keeps the rectangle. -/
theorem mapsTo_centreMap {c : ℝ → ℝ} (hc : ∀ t, |c t| < 1) :
    MapsTo (centreMap c) bandRect bandRect := by
  intro p hp
  obtain ⟨h₁, h₂⟩ := abs_lt.1 (hc p.1)
  have hd := one_add_mul_pos (hc p.1) hp.2
  refine ⟨hp.1, ?_, ?_⟩
  · show -1 ≤ (p.2 + c p.1) / (1 + c p.1 * p.2)
    rw [le_div_iff₀ hd]
    nlinarith [hp.2.1, hp.2.2]
  · show (p.2 + c p.1) / (1 + c p.1 * p.2) ≤ 1
    rw [div_le_iff₀ hd]
    nlinarith [hp.2.1, hp.2.2]

/-- The opposite level gives the inverse. -/
theorem centreMap_neg_centreMap {c : ℝ → ℝ} (hc : ∀ t, |c t| < 1) {p : ℝ × ℝ}
    (hp : p ∈ bandRect) : centreMap (-c) (centreMap c p) = p := by
  obtain ⟨h₁, h₂⟩ := abs_lt.1 (hc p.1)
  have hd := (one_add_mul_pos (hc p.1) hp.2).ne'
  have hd' : 1 + -c p.1 * ((p.2 + c p.1) / (1 + c p.1 * p.2)) ≠ 0 :=
    (one_add_mul_pos (by rw [abs_neg]; exact hc p.1) (mapsTo_centreMap hc hp).2).ne'
  refine Prod.ext rfl ?_
  show ((p.2 + c p.1) / (1 + c p.1 * p.2) + -c p.1) /
    (1 + -c p.1 * ((p.2 + c p.1) / (1 + c p.1 * p.2))) = p.2
  have hd2 : 1 + p.2 * c p.1 ≠ 0 := by rwa [mul_comm]
  rw [div_eq_iff hd']
  field_simp
  ring

/-- The map is smooth on the rectangle. -/
theorem contDiffOn_centreMap {c : ℝ → ℝ} (hs : ContDiff ℝ ∞ c) (hc : ∀ t, |c t| < 1) :
    ContDiffOn ℝ ∞ (centreMap c) bandRect := by
  have h : ContDiff ℝ ∞ fun p : ℝ × ℝ => c p.1 := hs.comp contDiff_fst
  exact contDiff_fst.contDiffOn.prodMk ((contDiff_snd.add h).contDiffOn.div
    (contDiff_const.add (h.mul contDiff_snd)).contDiffOn
    fun p hp => (one_add_mul_pos (hc p.1) hp.2).ne')

/-- The change of levels is a change of parameters of the rectangle. -/
theorem rectChange_centreMap {c : ℝ → ℝ} (hs : ContDiff ℝ ∞ c) (hc : ∀ t, |c t| < 1) :
    RectChange (centreMap c) := by
  have hc' : ∀ t, |(-c) t| < 1 := fun t => by simpa using hc t
  refine ⟨contDiffOn_centreMap hs hc, mapsTo_centreMap hc,
    LeftInvOn.injOn (f₁' := centreMap (-c)) fun p hp => centreMap_neg_centreMap hc hp,
    fun p hp => ⟨centreMap (-c) p, mapsTo_centreMap hc' hp, ?_⟩, fun p hp => ?_,
    fun _ _ => Iff.rfl⟩
  · simpa using centreMap_neg_centreMap hc' hp
  · have hu := uniqueDiffOn_rect p hp
    have hcomp : fderivWithin ℝ (centreMap (-c) ∘ centreMap c) bandRect p =
        (fderivWithin ℝ (centreMap (-c)) bandRect (centreMap c p)).comp
          (fderivWithin ℝ (centreMap c) bandRect p) :=
      fderivWithin_comp p
        (((contDiffOn_centreMap hs.neg hc').differentiableOn (by simp)) _
          (mapsTo_centreMap hc hp))
        (((contDiffOn_centreMap hs hc).differentiableOn (by simp)) p hp)
        (mapsTo_centreMap hc) hu
    have hid : fderivWithin ℝ (centreMap (-c) ∘ centreMap c) bandRect p =
        ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
      rw [fderivWithin_congr (f₁ := centreMap (-c) ∘ centreMap c)
        (f := (id : ℝ × ℝ → ℝ × ℝ)) (fun q hq => centreMap_neg_centreMap hc hq)
        (centreMap_neg_centreMap hc hp),
        fderivWithin_id hu]
    intro v w hvw
    have := DFunLike.congr_fun (hcomp.symm.trans hid)
    simpa using (this v).symm.trans ((congrArg _ hvw).trans (this w))

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {B : Set F} {n m : ℕ} {c : Fin n → ℝ × ℝ → F × ℝ}
  {a : Fin m → ℝ × ℝ → F × ℝ}

/-- **Centred parametrisations.**  If no point over a marked point is a corner of an end, the
link has a parametrisation whose middle lines end over marked points.  It agrees with the given
one at every point which either of them sends into a given closed set off the boundary, and its
rectangles are good where those of the given one are. -/
theorem exists_centred [T2Space F] (h : IsMarkedLinkParam (𝓡∂ 2) B c a)
    (hlev : ∀ j b, endLevel B (a j) (endTime b) ∈ Ioo (-1 : ℝ) 1) {C : Set (F × ℝ)}
    (hC : IsClosed C) (hCb : Disjoint C (thickeningModel.boundary (F × ℝ))) :
    ∃ a' : Fin m → ℝ × ℝ → F × ℝ, IsMarkedLinkParam (𝓡∂ 2) B c a' ∧
      bandSystemSet c a' = bandSystemSet c a ∧
      (∀ j b, (a' j (endTime b, 0)).1 ∈ B) ∧
      (∀ j, IsGood (a j) → IsGood (a' j)) ∧
      ∀ j, ∀ p ∈ bandRect, a j p ∈ C ∨ a' j p ∈ C → a' j p = a j p := by
  -- the times at which rectangles are in the closed set
  set K : Fin m → Set (ℝ × ℝ) := fun j => bandRect ∩ a j ⁻¹' C
  have hK : ∀ j, IsCompact (K j) := fun j =>
    (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
      ((h.1.2.1 j).continuousOn.preimage_isClosed_of_isClosed
        (isClosed_Icc.prod isClosed_Icc) hC) inter_subset_left
  have hpos : ∀ p ∈ ⋃ j, K j, 0 < min p.1 (1 - p.1) := by
    intro p hp
    obtain ⟨j, hp, hpC⟩ := mem_iUnion.1 hp
    have hne : ¬(p.1 = 0 ∨ p.1 = 1) := fun he =>
      disjoint_left.1 hCb hpC ((h.1.2.2.2.2.1 j p hp).2 he)
    push Not at hne
    exact lt_min (hp.1.1.lt_of_ne (Ne.symm hne.1))
      (sub_pos.2 (hp.1.2.lt_of_ne hne.2))
  obtain ⟨ε', hε', hεK⟩ := (isCompact_iUnion hK).exists_forall_le'
    (by fun_prop : Continuous fun p : ℝ × ℝ => min p.1 (1 - p.1)).continuousOn hpos
  set ε := min ε' (1 / 2) with hεdef
  have hε : 0 < ε := lt_min hε' (by norm_num)
  -- the middle of each cross-section
  set lev : Fin m → ℝ → ℝ := fun j t =>
    endLevel B (a j) 0 * Real.smoothTransition (1 - t / ε) +
      endLevel B (a j) 1 * Real.smoothTransition (1 - (1 - t) / ε)
  have hcs : ∀ j, ContDiff ℝ ∞ (lev j) := fun j => by
    exact (contDiff_const.mul (Real.smoothTransition.contDiff.comp
      (contDiff_const.sub (contDiff_id.div_const ε)))).add
      (contDiff_const.mul (Real.smoothTransition.contDiff.comp
        (contDiff_const.sub ((contDiff_const.sub contDiff_id).div_const ε))))
  have hout : ∀ t, ε ≤ t → t ≤ 1 - ε → ∀ j, lev j t = 0 := fun t h₁ h₂ j => by
    simp only [lev]
    rw [Real.smoothTransition.zero_of_nonpos (by rw [sub_nonpos, one_le_div hε]; exact h₁),
      Real.smoothTransition.zero_of_nonpos (by rw [sub_nonpos, one_le_div hε]; linarith)]
    ring
  have hc1 : ∀ j t, |lev j t| < 1 := by
    intro j t
    obtain ⟨ha, hb⟩ := hlev j false, hlev j true
    simp only [endTime, cond_false, cond_true] at ha hb
    simp only [lev]
    have hτ : ∀ x s : ℝ, s ∈ Ioo (-1 : ℝ) 1 → |s * Real.smoothTransition x| < 1 := fun x s hs => by
      rw [abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg x)]
      calc |s| * Real.smoothTransition x ≤ |s| * 1 :=
            mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one x) (abs_nonneg s)
        _ < 1 := by rw [mul_one]; exact abs_lt.2 hs
    rcases le_total t (1 / 2) with ht | ht
    · rw [Real.smoothTransition.zero_of_nonpos (x := 1 - (1 - t) / ε) (by
        rw [sub_nonpos, one_le_div hε]; linarith [min_le_right ε' (1 / 2 : ℝ)]),
        mul_zero, add_zero]
      exact hτ _ _ ha
    · rw [Real.smoothTransition.zero_of_nonpos (x := 1 - t / ε) (by
        rw [sub_nonpos, one_le_div hε]; linarith [min_le_right ε' (1 / 2 : ℝ)]),
        mul_zero, zero_add]
      exact hτ _ _ hb
  have hends : ∀ j b, lev j (endTime b) = endLevel B (a j) (endTime b) := by
    intro j b
    have hbig : 1 ≤ ε⁻¹ := by
      rw [← one_div, one_le_div hε]; linarith [min_le_right ε' (1 / 2 : ℝ)]
    cases b <;> simp [lev, endTime, hbig]
  have hΛ : ∀ j, RectChange (centreMap (lev j)) := fun j =>
    rectChange_centreMap (hcs j) (hc1 j)
  obtain ⟨hP, hset⟩ := isMarkedLinkParam_comp_rectChange h h.1.1 rfl (Equiv.refl _) hΛ
  refine ⟨fun j => a j ∘ centreMap (lev j), hP, hset, fun j b => ?_, fun j hg => ?_,
    fun j p hp hpC => ?_⟩
  · show (a j (centreMap (lev j) (endTime b, 0))).1 ∈ B
    rw [centreMap_middle, hends]
    exact (endLevel_spec (h.2.2.1 j _ (by cases b <;> simp [endTime]))).2
  · exact isGood_comp
      ⟨h.1.2.1 j, h.1.2.2.1 j, fun p hp q hq e => (h.1.2.2.2.1 j j p hp q hq e).2,
        h.1.2.2.2.2.1 j⟩ (h.2.1 j) hg (hΛ j)
  · have hmem : ∀ q ∈ bandRect, a j q ∈ C → lev j q.1 = 0 := fun q hq hqC => by
      have h' := (min_le_left ε' (1 / 2)).trans (hεK q (mem_iUnion.2 ⟨j, hq, hqC⟩))
      obtain ⟨h₁, h₂⟩ := le_min_iff.1 h'
      exact hout _ h₁ (by linarith) j
    have hp0 : lev j p.1 = 0 := hpC.elim (hmem p hp) fun hq =>
      hmem (centreMap (lev j) p) (mapsTo_centreMap (hc1 j) hp) hq
    show a j (centreMap (lev j) p) = a j p
    rw [centreMap_of_eq_zero hp0]

omit [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- A band of a picture in the closed set stays exact. -/
theorem isArcCrossStrip_of_eqOn_image {φ : EuclideanSpace ℝ (Fin 3) → F × ℝ}
    {σ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {a' : Fin m → ℝ × ℝ → F × ℝ} {C : Set (F × ℝ)}
    (heq : ∀ j, ∀ p ∈ bandRect, a j p ∈ C → a' j p = a j p)
    (hσ : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1, φ (σ (t, s)) ∈ C)
    (h : IsArcCrossStrip a φ σ) : IsArcCrossStrip a' φ σ := by
  obtain ⟨j, t₀, v, e, hv, he, hs⟩ := h
  refine ⟨j, t₀, v, e, hv, he, fun t ht s hs' => ?_⟩
  obtain ⟨h₀, h₁, h₂⟩ := hs t ht s hs'
  have hmem : (t₀ + v * t, e * s) ∈ bandRect := by
    refine ⟨⟨h₀, h₁⟩, abs_le.1 ?_⟩
    rw [abs_mul, he, one_mul]
    exact abs_le.2 hs'
  exact ⟨h₀, h₁, (heq j _ hmem (h₂ ▸ hσ t ht s hs')).trans h₂⟩

end Skein.MarkedBridge
