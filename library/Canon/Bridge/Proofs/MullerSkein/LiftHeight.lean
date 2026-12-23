import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.ShiftHomotopy

/-!
# Heights and a width for the vertical lift of a link

A link of a marked surface of the other part of the library is lifted to the thickened surface by vertical
bands of half-width `r` over its curves.  The lift is a tangle when the heights keep the crossing
data with gaps wider than the bands and tell apart the ends at each marked point.  Heights with a
small width are such data, and stay such data at nearby times of a family of links.

## Main definitions and results

* `Canon.MarkedSurface.IsLiftHeight L h r`: the condition on heights and width;
* `Canon.MarkedSurface.LinkFamily.eventually_isLiftHeight`: it holds near a time at which the
  heights are valid, for all small widths;
* `Canon.MarkedSurface.IsLiftHeight.lerp`: the convex combinations of two such data with the same
  order of the ends are such data;
* `Canon.MarkedSurface.IsHeightField.congr`: a field of heights serves every link with the same
  points and crossings.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace Canon.MarkedSurface

open Skein Skein.Shift

variable {S : MarkedSurface}

/-- Heights and a half-width for the vertical lift of a link: the heights compare like those of
the link at its crossings, differ at different ends at one marked point, and in both cases their
difference is more than the width of a band. -/
structure IsLiftHeight (L : Link S) (h : Fin L.numCurves → ℝ → ℝ) (r : ℝ) : Prop
    extends IsLinkHeight L h where
  width_pos : 0 < r
  crossing_gap : ∀ i j, ∀ s ∈ innerDomain (L.isArc i), ∀ t ∈ innerDomain (L.isArc j),
    L.curve i s = L.curve j t → ¬(i = j ∧ ∃ k : ℤ, t = s + k) → 2 * r < |h i s - h j t|
  end_gap : ∀ i, L.isArc i = true → ∀ a j, L.isArc j = true → ∀ b,
    L.curve i (endParam a) = L.curve j (endParam b) → ¬(i = j ∧ a = b) →
    2 * r < |h i (endParam a) - h j (endParam b)|

/-- A field of heights serves every link with the same points and the same data at the
crossings. -/
lemma IsHeightField.congr {L L' : Link S} {G : S.carrier → EuclideanSpace ℝ (Fin 2) → ℝ}
    (F : IsHeightField L G) (h' : ∀ x, x ∉ S.marked → L.IsOver x = L'.IsOver x) :
    IsHeightField L' G where
  line := F.line
  crossing x hx u w := h' x hx ▸ F.crossing x hx u w

/-- Two numbers of one sign keep a gap along the segment between them. -/
lemma two_mul_lerp_lt_abs {a b r r' u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (h : 0 < a * b)
    (ha : 2 * r < |a|) (hb : 2 * r' < |b|) :
    2 * ((1 - u) * r + u * r') < |(1 - u) * a + u * b| ∧ 0 < ((1 - u) * a + u * b) * a := by
  have hu0 := hu.1
  have hu1 : 0 ≤ 1 - u := sub_nonneg.2 hu.2
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos h with ⟨p, q⟩ | ⟨p, q⟩
  · have hpos : 0 < (1 - u) * a + u * b := by
      rcases hu0.eq_or_lt with rfl | hu'
      · simpa using p
      · nlinarith [mul_pos hu' q]
    rw [abs_of_pos p] at ha
    rw [abs_of_pos q] at hb
    refine ⟨?_, mul_pos hpos p⟩
    rw [abs_of_pos hpos]
    rcases hu0.eq_or_lt with rfl | hu'
    · simpa using ha
    · nlinarith
  · have hneg : (1 - u) * a + u * b < 0 := by
      rcases hu0.eq_or_lt with rfl | hu'
      · simpa using p
      · nlinarith [mul_neg_of_pos_of_neg hu' q]
    rw [abs_of_neg p] at ha
    rw [abs_of_neg q] at hb
    refine ⟨?_, mul_pos_of_neg_of_neg hneg p⟩
    rw [abs_of_neg hneg]
    rcases hu0.eq_or_lt with rfl | hu'
    · simpa using ha
    · nlinarith

namespace IsLiftHeight

variable {L : Link S} {h h' : Fin L.numCurves → ℝ → ℝ} {r r' : ℝ}

/-- Two valid choices with the same order of the ends at each marked point are joined by their
convex combinations. -/
theorem lerp (H : IsLiftHeight L h r) (H' : IsLiftHeight L h' r')
    (hord : ∀ i, L.isArc i = true → ∀ a j, L.isArc j = true → ∀ b,
      L.curve i (endParam a) = L.curve j (endParam b) →
      (h i (endParam a) < h j (endParam b) ↔ h' i (endParam a) < h' j (endParam b)))
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    IsLiftHeight L (fun i t => (1 - u) * h i t + u * h' i t) ((1 - u) * r + u * r') := by
  have hcr : ∀ i j, ∀ s ∈ innerDomain (L.isArc i), ∀ t ∈ innerDomain (L.isArc j),
      L.curve i s = L.curve j t → ¬(i = j ∧ ∃ k : ℤ, t = s + k) →
      2 * ((1 - u) * r + u * r') < |(1 - u) * (h i s - h j t) + u * (h' i s - h' j t)| ∧
        0 < ((1 - u) * (h i s - h j t) + u * (h' i s - h' j t)) *
          (L.height i s - L.height j t) := by
    intro i j s hs t ht he hne
    have c := H.crossing i j s hs t ht he hne
    have c' := H'.crossing i j s hs t ht he hne
    have hp : 0 < (h i s - h j t) * (h' i s - h' j t) := by
      rcases pos_and_pos_or_neg_and_neg_of_mul_pos c with ⟨p, q⟩ | ⟨p, q⟩
      · exact mul_pos p (pos_of_mul_pos_left c' q.le)
      · exact mul_pos_of_neg_of_neg p (neg_of_mul_pos_left c' q.le)
    obtain ⟨k, k'⟩ := two_mul_lerp_lt_abs hu hp (H.crossing_gap i j s hs t ht he hne)
      (H'.crossing_gap i j s hs t ht he hne)
    refine ⟨k, ?_⟩
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos c with ⟨p, q⟩ | ⟨p, q⟩
    · exact mul_pos (pos_of_mul_pos_left k' p.le) q
    · exact mul_pos_of_neg_of_neg (neg_of_mul_pos_left k' p.le) q
  have hend : ∀ i, L.isArc i = true → ∀ a j, L.isArc j = true → ∀ b,
      L.curve i (endParam a) = L.curve j (endParam b) → ¬(i = j ∧ a = b) →
      2 * ((1 - u) * r + u * r') <
        |(1 - u) * (h i (endParam a) - h j (endParam b)) +
          u * (h' i (endParam a) - h' j (endParam b))| := by
    intro i hi a j hj b he hne
    have hiff := hord i hi a j hj b he
    have hp : 0 < (h i (endParam a) - h j (endParam b)) *
        (h' i (endParam a) - h' j (endParam b)) := by
      rcases (H.end_ne i hi a j hj b he hne).lt_or_gt with h1 | h1
      · exact mul_pos_of_neg_of_neg (sub_neg.2 h1) (sub_neg.2 (hiff.1 h1))
      · exact mul_pos (sub_pos.2 h1) (sub_pos.2 (lt_of_le_of_ne
          (not_lt.1 fun h2 => h1.not_gt (hiff.2 h2)) (H'.end_ne i hi a j hj b he hne).symm))
    exact (two_mul_lerp_lt_abs hu hp (H.end_gap i hi a j hj b he hne)
      (H'.end_gap i hi a j hj b he hne)).1
  have hlin : ∀ a b c d : ℝ, (1 - u) * a + u * b - ((1 - u) * c + u * d) =
      (1 - u) * (a - c) + u * (b - d) := fun a b c d => by ring
  have hw : 0 < (1 - u) * r + u * r' := by
    rcases hu.1.eq_or_lt with rfl | hu'
    · simpa using H.width_pos
    · nlinarith [mul_pos hu' H'.width_pos, mul_nonneg (sub_nonneg.2 hu.2) H.width_pos.le]
  exact
    { contDiffOn := fun i => (contDiffOn_const.mul (H.contDiffOn i)).add
        (contDiffOn_const.mul (H'.contDiffOn i))
      periodic := fun i hi t => by simp only [H.periodic i hi t, H'.periodic i hi t]
      crossing := fun i j s hs t ht he hne => by
        rw [hlin]
        exact (hcr i j s hs t ht he hne).2
      end_ne := fun i hi a j hj b he hne e => by
        have := hend i hi a j hj b he hne
        rw [← hlin, e, sub_self, abs_zero] at this
        linarith
      width_pos := hw
      crossing_gap := fun i j s hs t ht he hne => by
        rw [hlin]
        exact (hcr i j s hs t ht he hne).1
      end_gap := fun i hi a j hj b he hne => by
        rw [hlin]
        exact hend i hi a j hj b he hne }

/-- A smaller width is valid too. -/
theorem mono (H : IsLiftHeight L h r) {r₀ : ℝ} (h0 : 0 < r₀) (hle : r₀ ≤ r) :
    IsLiftHeight L h r₀ where
  toIsLinkHeight := H.toIsLinkHeight
  width_pos := h0
  crossing_gap i j s hs t ht he hne :=
    lt_of_le_of_lt (by linarith) (H.crossing_gap i j s hs t ht he hne)
  end_gap i hi a j hj b he hne :=
    lt_of_le_of_lt (by linarith) (H.end_gap i hi a j hj b he hne)

end IsLiftHeight

namespace LinkFamily

variable (F : LinkFamily S) (B : ShiftBoxes S)

/-- Near a time at which heights are valid, they keep the crossings with gaps, for all small
widths. -/
lemma eventually_crossing {s₀ : ℝ} {h : Fin F.numCurves → ℝ → ℝ}
    (H : IsLinkHeight (F.link s₀) h) (B : ShiftBoxes S) :
    ∀ᶠ q : ℝ × ℝ in 𝓝 (s₀, 0), ∀ i j, ∀ t ∈ innerDomain (F.isArc i),
      ∀ u ∈ innerDomain (F.isArc j), F.curve i q.1 t = F.curve j q.1 u →
      ¬(i = j ∧ ∃ k : ℤ, u = t + k) →
      0 < (h i t - h j u) * (F.height i q.1 t - F.height j q.1 u) ∧
        2 * q.2 < |h i t - h j u| := by
  have hcr : ∀ᶠ q : ℝ × ℝ in 𝓝 (s₀, 0), ∀ i j, ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      x.1 ∈ innerDomain (F.isArc i) → x.2 ∈ innerDomain (F.isArc j) →
      F.curve i q.1 x.1 = F.curve j q.1 x.2 → ¬(i = j ∧ ∃ k : ℤ, x.2 = x.1 + k) →
      0 < (h i x.1 - h j x.2) * (F.height i q.1 x.1 - F.height j q.1 x.2) ∧
        2 * q.2 < |h i x.1 - h j x.2| := by
    simp only [eventually_all]
    intro i j
    refine (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually
      (P := fun (q : ℝ × ℝ) (x : ℝ × ℝ) => x.1 ∈ innerDomain (F.isArc i) →
        x.2 ∈ innerDomain (F.isArc j) → F.curve i q.1 x.1 = F.curve j q.1 x.2 →
        ¬(i = j ∧ ∃ k : ℤ, x.2 = x.1 + k) →
        0 < (h i x.1 - h j x.2) * (F.height i q.1 x.1 - F.height j q.1 x.2) ∧
          2 * q.2 < |h i x.1 - h j x.2|)
      fun x hx => ?_
    obtain ⟨t, u⟩ := x
    have ht : t ∈ paramDomain (F.isArc i) := by
      cases F.isArc i <;> [exact trivial; exact hx.1]
    have hu : u ∈ paramDomain (F.isArc j) := by
      cases F.isArc j <;> [exact trivial; exact hx.2]
    set A : Set ((ℝ × ℝ) × ℝ × ℝ) :=
      univ ×ˢ (paramDomain (F.isArc i) ×ˢ paramDomain (F.isArc j))
    have c1 : Tendsto (fun z : (ℝ × ℝ) × ℝ × ℝ => (z.1.1, z.2.1))
        (𝓝[A] ((s₀, 0), t, u)) (𝓝[univ ×ˢ paramDomain (F.isArc i)] (s₀, t)) :=
      tendsto_nhdsWithin_iff.2 ⟨(((continuous_fst.comp continuous_fst).prodMk
        (continuous_fst.comp continuous_snd)).tendsto _).mono_left nhdsWithin_le_nhds,
        eventually_mem_nhdsWithin.mono fun z hz => ⟨trivial, hz.2.1⟩⟩
    have c2 : Tendsto (fun z : (ℝ × ℝ) × ℝ × ℝ => (z.1.1, z.2.2))
        (𝓝[A] ((s₀, 0), t, u)) (𝓝[univ ×ˢ paramDomain (F.isArc j)] (s₀, u)) :=
      tendsto_nhdsWithin_iff.2 ⟨(((continuous_fst.comp continuous_fst).prodMk
        (continuous_snd.comp continuous_snd)).tendsto _).mono_left nhdsWithin_le_nhds,
        eventually_mem_nhdsWithin.mono fun z hz => ⟨trivial, hz.2.2⟩⟩
    suffices key : ∀ᶠ z : (ℝ × ℝ) × ℝ × ℝ in 𝓝[A] ((s₀, 0), t, u),
        z.2.1 ∈ innerDomain (F.isArc i) → z.2.2 ∈ innerDomain (F.isArc j) →
        F.curve i z.1.1 z.2.1 = F.curve j z.1.1 z.2.2 →
        ¬(i = j ∧ ∃ k : ℤ, z.2.2 = z.2.1 + k) →
        0 < (h i z.2.1 - h j z.2.2) * (F.height i z.1.1 z.2.1 - F.height j z.1.1 z.2.2) ∧
          2 * z.1.2 < |h i z.2.1 - h j z.2.2| by
      rw [eventually_nhdsWithin_iff] at key
      filter_upwards [key] with z hz h1 h2
      exact hz ⟨trivial, innerDomain_subset _ h1, innerDomain_subset _ h2⟩ h1 h2
    by_cases he : B.slideCurve (F.link s₀).toCurveDiagram i t =
        B.slideCurve (F.link s₀).toCurveDiagram j u
    · by_cases hsame : i = j ∧ ∃ k : ℤ, u = t + k
      · obtain ⟨rfl, k, rfl⟩ := hsame
        have hk : F.isArc i = true → (k : ℝ) = 0 := fun hi => by
          rcases B.slideCurve_meet _ ht hu he with ⟨-, h'⟩ | ⟨h1, h2, -⟩
          · linarith
          · rw [show (F.link s₀).isArc i = F.isArc i from rfl, hi] at h1 h2
            have h1' : (k : ℝ) < 1 := by linarith [h1.1, h2.2]
            have h2' : (-1 : ℝ) < k := by linarith [h1.2, h2.1]
            have : k < 1 ∧ -1 < k := ⟨by exact_mod_cast h1', by exact_mod_cast h2'⟩
            exact_mod_cast (show k = 0 by omega)
        obtain ⟨U, hU, hinj⟩ := F.exists_injective_nhds i s₀ ht
        have c3 : Tendsto (fun z : (ℝ × ℝ) × ℝ × ℝ => (z.1.1, z.2.2 - k))
            (𝓝[A] ((s₀, 0), t, t + k)) (𝓝[univ ×ˢ paramDomain (F.isArc i)] (s₀, t)) := by
          refine tendsto_nhdsWithin_iff.2 ⟨((((continuous_fst.comp continuous_fst).prodMk
            ((continuous_snd.comp continuous_snd).sub continuous_const))).tendsto' _ _
              (by simp)).mono_left nhdsWithin_le_nhds,
            eventually_mem_nhdsWithin.mono fun z hz => ⟨trivial, ?_⟩⟩
          rcases hi : F.isArc i with _ | _
          · exact trivial
          · rw [hk hi, sub_zero]
            exact hi ▸ hz.2.2
        filter_upwards [c1 hU, c3 hU] with z h1 h2 _ _ e hne
        refine absurd ⟨rfl, k, ?_⟩ hne
        have e' : F.curve i z.1.1 z.2.1 = F.curve i z.1.1 (z.2.2 - k) := by
          rcases hi : F.isArc i with _ | _
          · rw [e]
            simpa using (((F.isTransverse z.1.1).periodic hi).int_mul k (z.2.2 - k)).symm.symm
          · rw [hk hi, sub_zero, e]
        linarith [hinj _ h1 _ h2 rfl e']
      · rcases B.slideCurve_meet _ ht hu he with ⟨rfl, h'⟩ | ⟨h1, h2, hc⟩
        · exact absurd ⟨rfl, 0, by simp [h']⟩ hsame
        · have h0 := H.crossing i j t h1 u h2 hc hsame
          have hcont : ∀ (l : Fin F.numCurves) (v : ℝ), v ∈ paramDomain (F.isArc l) →
              ContinuousWithinAt (fun q : ℝ × ℝ => h l q.2)
                (univ ×ˢ paramDomain (F.isArc l)) (s₀, v) := fun l v hv =>
            ((H.contDiffOn l).continuousOn v hv).comp continuous_snd.continuousWithinAt
              fun q hq => hq.2
          have ha := ((hcont i t ht).tendsto.comp c1).sub ((hcont j u hu).tendsto.comp c2)
          have hb := (((F.continuousOn_height i) _ ⟨trivial, ht⟩).tendsto.comp c1).sub
            (((F.continuousOn_height j) _ ⟨trivial, hu⟩).tendsto.comp c2)
          have hr : Tendsto (fun z : (ℝ × ℝ) × ℝ × ℝ => 2 * z.1.2) (𝓝[A] ((s₀, 0), t, u))
              (𝓝 0) :=
            ((continuous_const.mul (continuous_snd.comp continuous_fst)).tendsto' _ _
              (by simp)).mono_left nhdsWithin_le_nhds
          have hab : 0 < |h i t - h j u| :=
            abs_pos.2 fun h00 => h0.ne' (by rw [h00, zero_mul])
          filter_upwards [(ha.mul hb).eventually (lt_mem_nhds h0), hr.eventually_lt ha.abs hab]
            with z hz hz' _ _ _ _
          exact ⟨hz, hz'⟩
    · have c := (((F.contMDiffOn_slide B i).continuousOn _ ⟨trivial, ht⟩).tendsto.comp
        c1).prodMk_nhds (((F.contMDiffOn_slide B j).continuousOn _ ⟨trivial, hu⟩).tendsto.comp c2)
      have hne : B.slidePunctured (F.link s₀).toCurveDiagram i t ≠
          B.slidePunctured (F.link s₀).toCurveDiagram j u := fun e => he (congrArg Subtype.val e)
      filter_upwards [c.eventually (isClosed_diagonal.isOpen_compl.mem_nhds hne)]
        with z hz h1 h2 e _
      refine absurd (Subtype.ext ?_) hz
      show B.slideCurve (F.link z.1.1).toCurveDiagram i z.2.1 =
        B.slideCurve (F.link z.1.1).toCurveDiagram j z.2.2
      rw [B.slideCurve_inner (F.link z.1.1).toCurveDiagram h1,
        B.slideCurve_inner (F.link z.1.1).toCurveDiagram h2]
      exact congrArg B.slide e
  filter_upwards [hcr] with q hc i j t ht u hu he hne
  obtain ⟨t', ht', hI, k, hk, hf⟩ := exists_mem_Icc i ht
  obtain ⟨u', hu', hJ, l, hl, hg⟩ := exists_mem_Icc j hu
  have := hc i j (t', u') ⟨hI, hJ⟩ ht' hu'
    ((hf _ (F.isTransverse q.1).periodic).trans
      (he.trans (hg _ (F.isTransverse q.1).periodic).symm))
    fun ⟨hij, m, hm⟩ => hne ⟨hij, m + l - k, by push_cast; linarith [hm, hk, hl]⟩
  rwa [hf _ (H.periodic i), hg _ (H.periodic j), hf _ (F.periodic_height i q.1),
    hg _ (F.periodic_height j q.1)] at this

/-- Near a time at which heights are valid, they are valid for all small widths. -/
theorem eventually_isLiftHeight {s₀ : ℝ} {h : Fin F.numCurves → ℝ → ℝ}
    (H : IsLinkHeight (F.link s₀) h) (B : ShiftBoxes S) :
    ∀ᶠ q : ℝ × ℝ in 𝓝 (s₀, 0), 0 < q.2 → IsLiftHeight (F.link q.1) h q.2 := by
  have hend : ∀ᶠ q : ℝ × ℝ in 𝓝 (s₀, 0), ∀ i j, ∀ a b : Bool,
      h i (endParam a) ≠ h j (endParam b) → 2 * q.2 < |h i (endParam a) - h j (endParam b)| := by
    simp only [eventually_all]
    exact fun i j a b hne => ((continuous_const.mul continuous_snd).tendsto'
      ((s₀, 0) : ℝ × ℝ) (0 : ℝ) (by simp)).eventually (gt_mem_nhds (abs_pos.2 (sub_ne_zero.2 hne)))
  filter_upwards [hend, F.eventually_crossing H B] with q he hc hpos
  have hne : ∀ i, F.isArc i = true → ∀ a j, F.isArc j = true → ∀ b,
      F.curve i q.1 (endParam a) = F.curve j q.1 (endParam b) → ¬(i = j ∧ a = b) →
      h i (endParam a) ≠ h j (endParam b) := fun i hi a j hj b e hne =>
    H.end_ne i hi a j hj b (by
      show F.curve i s₀ (endParam a) = F.curve j s₀ (endParam b)
      rw [F.curve_endParam hi a s₀ q.1, F.curve_endParam hj b s₀ q.1, e]) hne
  exact
    { contDiffOn := H.contDiffOn
      periodic := H.periodic
      crossing := fun i j s hs t ht e n => (hc i j s hs t ht e n).1
      end_ne := hne
      width_pos := hpos
      crossing_gap := fun i j s hs t ht e n => (hc i j s hs t ht e n).2
      end_gap := fun i hi a j hj b e n => he i j a b (hne i hi a j hj b e n) }

end LinkFamily

/-- A link as a family that stands still. -/
def Link.constFamily (L : Link S) : LinkFamily S where
  numCurves := L.numCurves
  isArc := L.isArc
  curve i _ := L.curve i
  height i _ := L.height i
  isTransverse _ := L.isTransverse
  continuous_height i _ := L.continuous_height i
  periodic_height i _ := L.periodic_height i
  height_ne _ := L.height_ne
  contMDiffOn i := by
    have h := (L.isTransverse.contMDiffOn i).comp
      (contMDiff_snd (M := ℝ) (N := ℝ) (I := 𝓘(ℝ, ℝ)) (J := 𝓘(ℝ, ℝ))).contMDiffOn
      (s := (univ : Set ℝ) ×ˢ paramDomain (L.isArc i)) (fun q hq => hq.2)
    rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
  continuousOn_height i :=
    ((L.continuous_height i).comp continuous_snd).continuousOn
  height_end_lt_iff _ _ _ _ _ _ _ _ _ := Iff.rfl

/-- Valid heights are valid for some width. -/
theorem IsLinkHeight.exists_isLiftHeight (hS : S.BoundaryMarked) {L : Link S}
    {h : Fin L.numCurves → ℝ → ℝ} (H : IsLinkHeight L h) : ∃ r, IsLiftHeight L h r := by
  obtain ⟨B⟩ := exists_shiftBoxes hS
  have := (LinkFamily.eventually_isLiftHeight L.constFamily (s₀ := (0 : ℝ)) (h := h) H B)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 this
  refine ⟨ε / 2, hball (0, ε / 2) ?_ (half_pos hε)⟩
  rw [Metric.mem_ball, Prod.dist_eq]
  simp [abs_of_pos hε, hε]

/-- Every link has lift data, with heights read from a field. -/
theorem Link.exists_isLiftHeight (hS : S.BoundaryMarked) (L : Link S) :
    ∃ G, IsHeightField L G ∧ ∃ r, IsLiftHeight L (fieldHeight G L) r := by
  let e : Fin L.numCurves → Bool → ℝ := fun i b => 2 * (i : ℕ) + if b then 1 else 0
  obtain ⟨G, hG, he⟩ := exists_heightField hS L e
  refine ⟨G, hG, (hG.isLinkHeight fun i hi a j hj b _ hne => ?_).exists_isLiftHeight hS⟩
  rw [he i hi a, he j hj b]
  intro heq
  have h2 : 2 * (i : ℕ) + (if a then 1 else 0) = 2 * (j : ℕ) + (if b then 1 else 0) := by
    have : ((2 * (i : ℕ) + (if a then 1 else 0) : ℕ) : ℝ) =
        ((2 * (j : ℕ) + (if b then 1 else 0) : ℕ) : ℝ) := by
      push_cast
      simpa [e] using heq
    exact_mod_cast this
  refine hne ⟨Fin.ext ?_, ?_⟩
  · cases a <;> cases b <;> simp at h2 <;> omega
  · cases a <;> cases b <;> first | rfl | (simp at h2; omega)

end Canon.MarkedSurface
