/-
The decomposition of the disc with holes and its chart at the reference place.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.PlaneReferenceHoles

/-!
# The chart of a region at the reference place

The disc with `g` holes goes back onto the quadrilateral with discs left out about the slots, is
contracted about them, and the holes are closed onto the slits.  Pulled back by this chart the
straight triangles of the region at the reference place decompose the disc with holes; the side of
a triangle tells which image a point of a slit has.  For a large exponent of the gain the middles
of the triangles are in the flat part.

## Main definitions

* `FieldTheoryResults.Orbifold.referenceFold`: the contraction and the closing.
* `FieldTheoryResults.Orbifold.referenceChart`: the chart.
* `FieldTheoryResults.Orbifold.referenceTriangle`: the triangles in the disc with holes.

## Main results

* `FieldTheoryResults.Orbifold.isRegionReference_of_flat`: the straight triangles with middles in the flat
  part and their chart.
* `FieldTheoryResults.Orbifold.eventually_planeProfile_eq_edge`: for a large exponent compact parts high
  above the slots are flat.
* `FieldTheoryResults.Orbifold.exists_regionReference`: a decomposition with a chart at the reference place.
-/

open Set Filter Topology
open scoped ContDiff
open DefectTQFT.SurgeryHQFT.OpenBook DefectTQFT.SurgeryHQFT.OpenBook.Model
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (slots)

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {g N : ℕ}

/-- The slots are centres. -/
theorem isCentres_slots (g : ℕ) : IsCentres (slots g) :=
  (Stages.triangulates_rowStage g).isCentres

/-- The quadrilateral without the open discs of radius `1 / 3` about the slots. -/
def holedQuad (g : ℕ) : Set ℂ :=
  referenceQuad g ∩ {z | ∀ k : Fin g, 1 / 3 ≤ ‖z - k.val‖}

theorem isCompact_holedQuad (g : ℕ) : IsCompact (holedQuad g) :=
  (isCompact_referenceQuad g).inter_right <| by
    simp only [ofPred_forall]
    exact isClosed_iInter fun k => isClosed_le continuous_const (by fun_prop)

/-- The contraction of the holed quadrilateral. -/
theorem bijOn_holeShrink_holedQuad (g : ℕ) : BijOn (holeShrink g) (holedQuad g)
    (referenceQuad g ∩ {z | ∀ k : Fin g, 1 / 20 ≤ ‖z - k.val‖}) := by
  refine ⟨fun z hz => ⟨(holeShrink_mem_iff hz.2).1.2 hz.1, (bijOn_holeShrink g).mapsTo hz.2⟩,
    (bijOn_holeShrink g).injOn.mono inter_subset_right, fun w hw => ?_⟩
  obtain ⟨z, hz, rfl⟩ := (bijOn_holeShrink g).surjOn hw.2
  exact ⟨z, ⟨(holeShrink_mem_iff hz).1.1 hw.1, hz⟩, rfl⟩

/-- The opening keeps the quadrilateral and its inside. -/
theorem push_mem_iff (b : Fin g → Bool) (z : ℂ) :
    (push (slots g) b z ∈ referenceQuad g ↔ z ∈ referenceQuad g) ∧
      (|quadAcross g (push (slots g) b z)| + |quadUp g (push (slots g) b z)| < 1 ↔
        |quadAcross g z| + |quadUp g z| < 1) := by
  by_cases hn : ∃ k : Fin g, ‖z - slots g k‖ < 1 / 10
  · obtain ⟨k, hk⟩ := hn
    have h := (discMap_sub_slot (N := 0) (z := z) k (by simp only [slots] at hk; linarith)).1
    have h' := (discMap_sub_slot (N := 0) (z := push (slots g) b z) k (by
      have := norm_push_sub_lt (isCentres_slots g) b hk
      simp only [slots] at this ⊢
      linarith)).1
    exact ⟨iff_of_true h'.le h.le, iff_of_true h' h⟩
  · push Not at hn
    rw [push_of_far b hn]
    exact ⟨Iff.rfl, Iff.rfl⟩

/-- A point of the disc with holes, opened and stretched back. -/
def unfold (g : ℕ) (b : Bool) (z : ℂ) : ℂ :=
  Function.invFunOn (holeShrink g) (holedQuad g) (push (slots g) (fun _ => b) z)

/-- The contraction and the closing. -/
def referenceFold (g : ℕ) (z : ℂ) : ℂ :=
  collapse (slots g) (holeShrink g z)

theorem unfold_spec (b : Bool) {z : ℂ} (hz : z ∈ referenceQuad g) :
    unfold g b z ∈ holedQuad g ∧ holeShrink g (unfold g b z) = push (slots g) (fun _ => b) z :=
  Function.invFunOn_pos ((bijOn_holeShrink_holedQuad g).surjOn ⟨(push_mem_iff _ z).1.2 hz,
    fun k => (norm_push_sub (isCentres_slots g) _ z k).1⟩)

theorem referenceFold_unfold (b : Bool) {z : ℂ} (hz : z ∈ referenceQuad g) :
    referenceFold g (unfold g b z) = z := by
  rw [referenceFold, (unfold_spec b hz).2, collapse_push (isCentres_slots g)]

/-- An opened point is inside exactly off the slits. -/
theorem unfold_inside_iff (b : Bool) {z : ℂ} (hz : z ∈ referenceQuad g) :
    (|quadAcross g (unfold g b z)| + |quadUp g (unfold g b z)| < 1 ∧
      ∀ k : Fin g, 1 / 3 < ‖unfold g b z - k.val‖) ↔ z ∈ referenceDomain g := by
  obtain ⟨⟨-, hu⟩, e⟩ := unfold_spec b hz
  rw [← (holeShrink_mem_iff hu).2, e, (push_mem_iff _ z).2]
  refine and_congr_right fun _ => forall_congr' fun k => ?_
  have hn := norm_push_sub (isCentres_slots g) (fun _ => b) z k
  rw [← e] at hn
  simp only [slots] at hn ⊢
  constructor
  · intro hk h₀
    by_contra hle
    push Not at hle
    have h := hn.2.2 ⟨h₀, hle⟩
    rcases le_or_gt ‖unfold g b z - k.val‖ (207 / 500) with h' | h'
    · rw [(norm_holeShrink_sub hk.le h').1] at h
      linarith [strictMono_shrunkRadius hk, shrunkRadius_third]
    · have := (holeShrink_near_iff hu k).1 (by rw [h]; norm_num)
      linarith
  · intro hk
    refine (hu k).lt_of_ne fun heq => ?_
    have h := (norm_holeShrink_sub (hu k) (by rw [← heq]; norm_num)).1
    rw [← heq, shrunkRadius_third] at h
    obtain ⟨h₀, h₁⟩ := hn.2.1 h
    linarith [hk h₀]

/-- The sides of a point off the holes. -/
def sideOf (g : ℕ) (w : ℂ) (k : Fin g) : Bool :=
  decide (0 ≤ (frame (slots g k) w).im)

/-- Off the holes the opening undoes the closing, with the sides of the point. -/
theorem push_sideOf {w : ℂ} (hw : ∀ k : Fin g, 1 / 20 ≤ ‖w - k.val‖) :
    push (slots g) (sideOf g w) (collapse (slots g) w) = w :=
  push_collapse (isCentres_slots g) _ hw fun k _ _ => by simp [sideOf]

/-- Strictly off the holes the closing avoids the slits. -/
theorem collapse_notMem_slit {w : ℂ} (hw : ∀ k : Fin g, 1 / 20 < ‖w - k.val‖) (k : Fin g)
    (h₀ : (frame (slots g k) (collapse (slots g) w)).im = 0) :
    1 / 20 < |(frame (slots g k) (collapse (slots g) w)).re| := by
  by_contra hle
  push Not at hle
  have h := (norm_push_sub (isCentres_slots g) (sideOf g w) (collapse (slots g) w) k).2.2
    ⟨h₀, hle⟩
  rw [push_sideOf fun k => (hw k).le] at h
  exact (hw k).ne' h

/-- **The chart at the reference place**, the same at every height. -/
def referenceChart (g N : ℕ) (p : ℝ × ℝ × ℝ) : ℂ :=
  referenceFold g (discInverse g N (planePoint (p.1, p.2.1))) + 1

/-- A triangle in the disc with holes, before it is a continuous map. -/
def referenceTriangle (g N : ℕ) (x : RegionIndex g) (q : stdSimplex ℝ (Fin 3)) : ℝ × ℝ :=
  ((discMap g N (unfold g (regionUpper x) (referencePoint g x q))).re,
    (discMap g N (unfold g (regionUpper x) (referencePoint g x q))).im)

theorem planePoint_referenceTriangle (x : RegionIndex g) (q : stdSimplex ℝ (Fin 3)) :
    planePoint (referenceTriangle g N x q) =
      discMap g N (unfold g (regionUpper x) (referencePoint g x q)) :=
  Complex.eta _

/-- The straight point of a point of a triangle in the disc with holes. -/
theorem referenceChart_triangle (x : RegionIndex g) (q : stdSimplex ℝ (Fin 3)) (t : ℝ) :
    referenceChart g N ((referenceTriangle g N x q).1, (referenceTriangle g N x q).2, t) =
      regionPoint (reference_le g) x q := by
  have hz := referencePoint_mem x q
  rw [referenceChart, Prod.mk.eta, planePoint_referenceTriangle,
    discInverse_discMap (unfold_spec _ hz).1.1, referenceFold_unfold _ hz, regionPoint_reference]

theorem continuous_referenceTriangle (x : RegionIndex g) :
    Continuous (referenceTriangle g N x) := by
  have hp : Continuous fun q => push (slots g) (fun _ => regionUpper x) (referencePoint g x q) :=
    continuous_push (c := fun _ => slots g) continuous_const (continuous_referencePoint x) _
      fun k => referencePoint_side x k
  have hu : Continuous fun q => unfold g (regionUpper x) (referencePoint g x q) := by
    refine ContinuousOn.comp_continuous (continuousOn_invFunOn_of_isCompact
      (isCompact_holedQuad g) ((continuousOn_holeShrink g).mono inter_subset_right)
      (bijOn_holeShrink_holedQuad g).injOn) hp fun q => ?_
    obtain ⟨h, e⟩ := unfold_spec (regionUpper x) (referencePoint_mem x q)
    exact ⟨_, h, e⟩
  have h := (contDiff_discMap g N).1.continuous.comp hu
  exact (Complex.continuous_re.comp h).prodMk (Complex.continuous_im.comp h)

/-- The profile in a triangle. -/
theorem planeProfile_referenceTriangle (x : RegionIndex g) (q : stdSimplex ℝ (Fin 3)) :
    0 ≤ planeProfile g (referenceTriangle g N x q) ∧
      (0 < planeProfile g (referenceTriangle g N x q) ↔
        referencePoint g x q ∈ referenceDomain g) := by
  obtain ⟨h, -⟩ := unfold_spec (regionUpper x) (referencePoint_mem x q)
  obtain ⟨h₀, h₁⟩ := planeProfile_discMap (N := N) h.1
  exact ⟨h₀.2 h.2, h₁.trans (unfold_inside_iff _ (referencePoint_mem x q))⟩

/-- A point of a triangle at a slit, in the coordinates of the slit. -/
theorem slot_weights (k : Fin g) (b : Bool) (q : stdSimplex ℝ (Fin 3))
    (h₀ : (frame (slots g k) (referencePoint g (.inl (k, b)) q)).im = 0)
    (h₁ : |(frame (slots g k) (referencePoint g (.inl (k, b)) q)).re| < 1 / 20) (l : Fin 3) :
    q l ≠ 1 := by
  intro hl
  have hq : ∀ m, m ≠ l → q m = 0 := fun m hm => by
    have h := sum_simplex q
    fin_cases l <;> fin_cases m <;> simp at hl hm ⊢ <;>
      linarith [stdSimplex.zero_le q 0, stdSimplex.zero_le q 1, stdSimplex.zero_le q 2]
  have e : referencePoint g (.inl (k, b)) q = referenceCorner g (.inl (k, b)) l := by
    rw [referencePoint, Finset.sum_eq_single l (fun m _ hm => by rw [hq m hm, zero_smul]) (by simp),
      hl, one_smul]
  rw [e] at h₀ h₁
  have hH := quadHeight_eq g
  have hk : (k.val : ℝ) + 1 ≤ g := by exact_mod_cast k.isLt
  have hk0 : (0 : ℝ) ≤ k.val := by positivity
  cases b <;> fin_cases l <;>
    simp [referenceCorner, frame, slots, Complex.div_re, Complex.div_im, slitDir,
      Complex.normSq_apply, regionMiddle] at h₀ h₁ <;>
    (field_simp at h₀; linarith)

/-- Two points have one image exactly when they open to one point. -/
theorem referenceTriangle_eq_iff_push (x x' : RegionIndex g) (q q' : stdSimplex ℝ (Fin 3)) :
    referenceTriangle g N x q = referenceTriangle g N x' q' ↔
      push (slots g) (fun _ => regionUpper x) (referencePoint g x q) =
        push (slots g) (fun _ => regionUpper x') (referencePoint g x' q') := by
  obtain ⟨hu, eu⟩ := unfold_spec (regionUpper x) (referencePoint_mem x q)
  obtain ⟨hu', eu'⟩ := unfold_spec (regionUpper x') (referencePoint_mem x' q')
  rw [← eu, ← eu', (bijOn_holeShrink_holedQuad g).injOn.eq_iff hu hu',
    ← (bijOn_discMap g N).injOn.eq_iff hu.1 hu'.1, ← planePoint_referenceTriangle,
    ← planePoint_referenceTriangle]
  exact ⟨congrArg planePoint, fun e => Prod.ext (congrArg Complex.re e) (congrArg Complex.im e)⟩

/-- **Two points have one image exactly when they are one point of the page.** -/
theorem referenceTriangle_eq_iff (x x' : RegionIndex g) (q q' : stdSimplex ℝ (Fin 3)) :
    referenceTriangle g N x q = referenceTriangle g N x' q' ↔
      IsOnePagePoint (reference_le g) x x' q q' := by
  rw [referenceTriangle_eq_iff_push, push_eq_push_iff (isCentres_slots g), IsOnePagePoint,
    regionPoint_reference, regionPoint_reference, add_left_inj]
  set z := referencePoint g x q with hz
  set z' := referencePoint g x' q'
  refine and_congr_right fun e => ⟨fun h k b hx hx' => ?_, fun h k h₀ h₁ => ?_⟩
  · subst hx hx'
    have hz₀ : (frame (slots g k) z).im = 0 := by
      have h₁ := frame_im_of_slot k q
      have h₂ := frame_im_of_slot k q'
      cases b
      · exact le_antisymm h₁.2 (show 0 ≤ (frame (slots g k) z).im from e ▸ h₂.1)
      · exact le_antisymm (show (frame (slots g k) z).im ≤ 0 from e ▸ h₂.2) h₁.1
    have hge : 1 / 20 ≤ |(frame (slots g k) z).re| := by
      by_contra hlt
      have := h k hz₀ (not_le.1 hlt)
      simp [regionUpper] at this
    -- a point of a slot triangle on the line of the slit
    have hk : (k.val : ℝ) + 1 ≤ g := by exact_mod_cast k.isLt
    have hk0 : (0 : ℝ) ≤ k.val := by positivity
    have hs := sum_simplex q
    have := stdSimplex.zero_le q 0
    have := stdSimplex.zero_le q 1
    have := stdSimplex.zero_le q 2
    cases b <;>
      simp [z, referencePoint, referenceCorner, Fin.sum_univ_three, frame, slots, Complex.div_re,
        Complex.div_im, slitDir, Complex.normSq_apply, regionMiddle, quadHeight_eq] at hz₀ hge <;>
      field_simp at hz₀ <;> norm_num at hge
    · have hq₀ : q 0 = 0 := by nlinarith
      rw [hq₀] at hge hs
      have e' : (k.val : ℝ) * q 1 + k.val * q 2 = k.val := by linear_combination (k.val : ℝ) * hs
      rcases le_abs.1 hge with h' | h'
      · exact ⟨2, by linarith⟩
      · exact ⟨1, by linarith⟩
    · have hq₂ : q 2 = 0 := by nlinarith
      rw [hq₂] at hge hs
      have e' : (k.val : ℝ) * q 0 + k.val * q 1 = k.val := by linear_combination (k.val : ℝ) * hs
      rcases le_abs.1 hge with h' | h'
      · exact ⟨1, by linarith⟩
      · exact ⟨0, by linarith⟩
  · by_cases hx : ∀ b, x ≠ .inl (k, b)
    · exact absurd h₁ (le_abs_re_of_ne x k hx q h₀).not_gt
    by_cases hx' : ∀ b, x' ≠ .inl (k, b)
    · rw [e] at h₀ h₁
      exact absurd h₁ (le_abs_re_of_ne x' k hx' q' h₀).not_gt
    push Not at hx hx'
    obtain ⟨b, rfl⟩ := hx
    obtain ⟨b', rfl⟩ := hx'
    by_contra hne
    obtain rfl : b' = !b := by cases b <;> cases b' <;> simp [regionUpper] at hne ⊢
    obtain ⟨l, hl⟩ := h k b rfl rfl
    exact slot_weights k b q h₀ h₁ l hl

/-- **The triangles cover the disc with holes.** -/
theorem exists_referenceTriangle_eq {u : ℝ × ℝ} (hu : 0 ≤ planeProfile g u) :
    ∃ x q, referenceTriangle g N x q = u := by
  obtain ⟨hR, hh⟩ := (planeProfile_iff u).1.1 hu
  obtain ⟨hv, ev⟩ := discInverse_spec (N := N) hR
  set v := discInverse g N (planePoint u)
  have hv' : v ∈ holedQuad g :=
    ⟨hv, fun k => (norm_discMap_sub_slot hv k).1.1 (by rw [ev]; exact hh k)⟩
  obtain ⟨hwq, hw⟩ := (bijOn_holeShrink_holedQuad g).mapsTo hv'
  set w := holeShrink g v
  set z := collapse (slots g) w
  have hpush : push (slots g) (sideOf g w) z = w := push_sideOf hw
  have hz : z ∈ referenceQuad g := (push_mem_iff (sideOf g w) z).1.1 (hpush.symm ▸ hwq)
  -- a triangle through the point, on the side of its origin
  obtain ⟨x, q, e, hside⟩ : ∃ x q, referencePoint g x q = z ∧
      ∀ k, (frame (slots g k) z).im = 0 → |(frame (slots g k) z).re| < 1 / 20 →
        regionUpper x = sideOf g w k := by
    by_cases hs : ∃ k, (frame (slots g k) z).im = 0 ∧ |(frame (slots g k) z).re| < 1 / 20
    · obtain ⟨k, h₀, h₁⟩ := hs
      obtain ⟨q, hq⟩ := exists_referencePoint_slit k (sideOf g w k) h₁.le
      refine ⟨.inl (k, sideOf g w k), q, ?_, fun j g₀ g₁ => ?_⟩
      · rw [hq]
        conv_rhs => rw [← add_slitDir_mul_frame (slots g k) z,
          show frame (slots g k) z = ((frame (slots g k) z).re : ℂ) from
            Complex.ext rfl (by simpa using h₀)]
        simp [slots, Complex.real_smul, mul_comm]
      · obtain rfl : j = k := by
          by_contra hjk
          have near : ∀ k, (frame (slots g k) z).im = 0 → |(frame (slots g k) z).re| < 1 / 20 →
              ‖z - k.val‖ < 1 / 20 := fun k a b => by
            have := Complex.norm_le_abs_re_add_abs_im (frame (slots g k) z)
            rw [norm_frame, a, abs_zero, add_zero] at this
            exact this.trans_lt b
          linarith [one_le_norm_sub_add (z := z) hjk, near j g₀ g₁, near k h₀ h₁]
        rfl
    · push Not at hs
      obtain ⟨x, q, e⟩ := exists_referencePoint_eq hz
      exact ⟨x, q, e, fun k g₀ g₁ => absurd g₁ (hs k g₀).not_gt⟩
  refine ⟨x, q, ?_⟩
  have e₁ : push (slots g) (fun _ => regionUpper x) z = w := by
    rw [← hpush]
    exact (push_eq_push_iff (isCentres_slots g) _ _ z z).2 ⟨rfl, hside⟩
  obtain ⟨hu', eu'⟩ := unfold_spec (regionUpper x) (referencePoint_mem x q)
  rw [e] at hu' eu'
  have e₂ : unfold g (regionUpper x) z = v :=
    (bijOn_holeShrink_holedQuad g).injOn hu' hv' (eu'.trans e₁)
  have e₃ := planePoint_referenceTriangle (N := N) x q
  rw [e, e₂, ev] at e₃
  exact Prod.ext (congrArg Complex.re e₃) (congrArg Complex.im e₃)

/-- A point of the inside of the rounded handlebody, in the quadrilateral. -/
theorem discInverse_inside {u : ℝ × ℝ} (hu : 0 < planeProfile g u) :
    ‖planePoint u‖ < discRadius g ∧ discInverse g N (planePoint u) ∈ holedQuad g ∧
      ∀ k : Fin g, 1 / 3 < ‖discInverse g N (planePoint u) - k.val‖ := by
  obtain ⟨hR, hh⟩ := (planeProfile_iff u).2.1 hu
  obtain ⟨hv, ev⟩ := discInverse_spec (N := N) hR.le
  have h : ∀ k : Fin g, 1 / 3 < ‖discInverse g N (planePoint u) - k.val‖ := fun k =>
    (norm_discMap_sub_slot hv k).2.1 (by rw [ev]; exact hh k)
  exact ⟨hR, ⟨hv, fun k => (h k).le⟩, h⟩

/-- Off the discs of the slots the contraction stays strictly off the holes. -/
theorem lt_norm_holeShrink_sub {z : ℂ} (hz : ∀ k : Fin g, 1 / 3 < ‖z - k.val‖) (k : Fin g) :
    1 / 20 < ‖holeShrink g z - k.val‖ := by
  rcases le_or_gt ‖z - k.val‖ (207 / 500) with h | h
  · rw [(norm_holeShrink_sub (hz k).le h).1, ← shrunkRadius_third]
    exact strictMono_shrunkRadius (hz k)
  · by_contra hle
    exact absurd ((holeShrink_near_iff (fun k => (hz k).le) k).1 (by linarith)) h.not_ge

/-- Inside, the chart is smooth with positive Jacobian at every height. -/
theorem referenceChart_smooth {p : ℝ × ℝ × ℝ} (hp : p ∈ openRounded g) :
    ContDiffAt ℝ ∞ (referenceChart g N) p ∧
      0 < (fderiv ℝ (referenceChart g N) p (1, 0, 0)).re *
          (fderiv ℝ (referenceChart g N) p (0, 1, 0)).im -
        (fderiv ℝ (referenceChart g N) p (1, 0, 0)).im *
          (fderiv ℝ (referenceChart g N) p (0, 1, 0)).re := by
  obtain ⟨hR, -, hk⟩ := discInverse_inside (N := N) (u := (p.1, p.2.1))
    ((sq_nonneg p.2.2).trans_lt hp)
  set L : ℝ × ℝ × ℝ →L[ℝ] ℂ := Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) with hL
  have hLp : ∀ p : ℝ × ℝ × ℝ, L p = planePoint (p.1, p.2.1) := fun p => by
    apply Complex.ext <;> simp [L, planePoint]
  obtain ⟨h₁, d₁⟩ := contDiffAt_discInverse (N := N) hR
  obtain ⟨h₂, d₂⟩ := contDiffAt_holeShrink hk
  set W := planePoint (p.1, p.2.1)
  have hw := lt_norm_holeShrink_sub hk
  have h₃ := (contDiff_collapse (slots g)).contDiffAt (x := holeShrink g (discInverse g N W))
  have d₃ := det_fderiv_collapse_pos (isCentres_slots g) hw
  set G : ℂ → ℂ := fun W => referenceFold g (discInverse g N W)
  have hG : ContDiffAt ℝ ∞ G W :=
    (h₃.comp (discInverse g N W) h₂).comp W h₁
  have dG : 0 < (fderiv ℝ G W).det := by
    rw [show G = (collapse (slots g) ∘ holeShrink g) ∘ discInverse g N from rfl,
      fderiv_comp _ ((h₃.comp (discInverse g N W) h₂).differentiableAt (by simp))
        (h₁.differentiableAt (by simp)),
      fderiv_comp _ (h₃.differentiableAt (by simp)) (h₂.differentiableAt (by simp))]
    simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
    exact mul_pos (mul_pos d₃ d₂) d₁
  have e : referenceChart g N = fun p => G (L p) + 1 := funext fun p => by
    rw [hLp]; rfl
  rw [e]
  refine ⟨((show ContDiffAt ℝ ∞ G (L p) by rw [hLp]; exact hG).comp p
    L.contDiff.contDiffAt).add contDiffAt_const, ?_⟩
  have hd : HasFDerivAt (fun p => G (L p) + 1) ((fderiv ℝ G W).comp L) p := by
    have := (HasFDerivAt.comp p (g := G) (g' := fderiv ℝ G W)
      (by rw [hLp]; exact (hG.differentiableAt (by simp)).hasFDerivAt)
      L.hasFDerivAt).add_const 1
    exact this
  rw [hd.fderiv]
  rw [det_eq] at dG
  have e₁ : L (1, 0, 0) = 1 := by apply Complex.ext <;> simp [L]
  have e₂ : L (0, 1, 0) = Complex.I := by apply Complex.ext <;> simp [L]
  simp only [ContinuousLinearMap.comp_apply, e₁, e₂]
  linarith

/-- The weights of the middle. -/
theorem barycenter_apply (l : Fin 3) :
    (stdSimplex.barycenter : stdSimplex ℝ (Fin 3)) l = 1 / 3 := by
  show (Fintype.card (Fin 3) : ℝ)⁻¹ = _
  simp

/-- The middle of a triangle is high. -/
theorem im_barycenter (x : RegionIndex g) :
    300 * ((g : ℝ) + 3) ≤ |(referencePoint g x stdSimplex.barycenter).im| := by
  have hH := quadHeight_eq g
  have hg : (0 : ℝ) ≤ g := g.cast_nonneg
  rcases x with ⟨k, b⟩ | ⟨k, b⟩ <;> cases b <;>
    simp [referencePoint, referenceCorner, Fin.sum_univ_three, slitDir, barycenter_apply] <;>
    rw [abs_of_nonneg (by linarith)] <;> linarith

/-- Past the ovals, where the gain is low the image is far from the circle. -/
theorem half_lt_sq_sub_discMap {z : ℂ} (hz : |quadAcross g z| + |quadUp g z| < 1)
    (hoval : ((g : ℝ) / 2 + 1 / 30) ^ 2 ≤ ovalSq g z)
    (hN : (1 - quadBump g z) ^ (N + 1) < 1 / 2) :
    1 / 2 < discRadius g ^ 2 - ‖discMap g N z‖ ^ 2 := by
  have hg : (0 : ℝ) ≤ g := g.cast_nonneg
  obtain ⟨ha0, ha1⟩ := gainFloor_mem g
  obtain ⟨hp, hpR⟩ := discMiddle_lt g
  set w := z - (regionMiddle g : ℂ) with hw
  have hw0 : w ≠ 0 := fun e => by
    rw [hw, sub_eq_zero] at e
    simp [e, ovalSq] at hoval
    nlinarith
  have hlam := (exists_sq_norm_ray g hw0).1
  set lam := rayRoot g w
  set G := quadGain g N z with hG
  have hG0 : 0 ≤ G := ha0.le.trans (gainFloor_le_quadGain hz.le)
  have hG1 : G < 1 := quadGain_lt_one hz
  obtain ⟨k, -, e⟩ := (exists_sq_norm_ray g hw0).2 lam hlam.le
  rw [sub_self, zero_mul, sub_eq_zero] at e
  have hbound : ‖discMap g N z‖ ^ 2 ≤ (1 - G) * discMiddle g ^ 2 + G * discRadius g ^ 2 := by
    rw [← e, show discMap g N z = (discMiddle g : ℂ) + (lam * G) • w by
      simp [discMap, discScale, ovalCut_eq_one hoval, lam, G, w]]
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
    nlinarith [mul_nonneg (mul_nonneg hG0 (sub_nonneg.2 hG1.le))
      (add_nonneg (sq_nonneg (lam * w.re)) (sq_nonneg (lam * w.im)))]
  have hhalf : (1 - gainFloor g) / 2 ≤ 1 - G := by
    rw [hG, quadGain]
    nlinarith
  have hgap : 0 < discRadius g ^ 2 - discMiddle g ^ 2 := by nlinarith
  have hval : (1 - gainFloor g) * (discRadius g ^ 2 - discMiddle g ^ 2) ≥ 7 / 5 := by
    rw [show 1 - gainFloor g = (2 / 5) / (3 * (g : ℝ) / 2 + 1 / 2) by
      rw [gainFloor, one_sub_div (by linarith)]; norm_num, ge_iff_le, div_mul_eq_mul_div,
      le_div_iff₀ (by linarith)]
    simp only [discRadius, discMiddle]
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hhalf hgap.le]

/-- High above the slots a point is past the ovals. -/
theorem lt_ovalSq_of_high {z : ℂ} (hy : 300 * ((g : ℝ) + 3) ≤ |z.im|) :
    ((g : ℝ) / 2 + 1 / 30) ^ 2 < ovalSq g z := by
  have hg : (0 : ℝ) ≤ g := g.cast_nonneg
  have hy2 : (300 * ((g : ℝ) + 3)) ^ 2 ≤ z.im ^ 2 := by
    rw [← sq_abs z.im]; exact pow_le_pow_left₀ (by positivity) hy 2
  rw [ovalSq]
  nlinarith [sq_nonneg (z.re - regionMiddle g), mul_nonneg hg (sq_nonneg z.im)]

/-- High above the slots the image is far from the holes. -/
theorem lt_sq_norm_discMap_sub {z : ℂ} (hz : z ∈ referenceQuad g)
    (hy : 300 * ((g : ℝ) + 3) ≤ |z.im|) (k : Fin g) :
    3 / 2 < ‖discMap g N z - 3 * ((k.val : ℂ) + 1)‖ ^ 2 := by
  have hk : (1 : ℝ) ≤ g := by exact_mod_cast (Nat.succ_le_of_lt k.pos)
  set w := z - (regionMiddle g : ℂ) with hw
  have hwim : w.im = z.im := by simp [w]
  have hy2 : (300 * ((g : ℝ) + 3)) ^ 2 ≤ z.im ^ 2 := by
    rw [← sq_abs z.im]; exact pow_le_pow_left₀ (by positivity) hy 2
  have hoval := (lt_ovalSq_of_high hy).le
  have hx : w.re ^ 2 ≤ ((g : ℝ) + 1) ^ 2 := by
    obtain ⟨e₁, -⟩ := re_im_of_quad g z
    change |quadAcross g z| + |quadUp g z| ≤ 1 at hz
    have h₁ : |quadAcross g z * (quadSide g).re| ≤ (g : ℝ) + 1 := by
      rw [abs_mul, abs_of_pos (quadSide_re_pos g)]
      nlinarith [(quadSide_re_im g).1, quadSide_re_pos g, abs_nonneg (quadUp g z)]
    rw [show w.re = quadAcross g z * (quadSide g).re by simp [w, e₁], ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h₁ 2
  have hw0 : w ≠ 0 := fun e => by
    rw [e] at hwim
    simp at hwim
    rw [← hwim, abs_zero] at hy
    linarith
  set lam := rayRoot g w
  set G := quadGain g N z
  have hG0 : gainFloor g ≤ G := gainFloor_le_quadGain hz
  obtain ⟨ha0, -⟩ := gainFloor_mem g
  have him : (discMap g N z - 3 * ((k.val : ℂ) + 1)).im = lam * G * z.im := by
    simp [discMap, discScale, ovalCut_eq_one hoval, lam, G, w]
  have hl2 : (3 * ((g : ℝ) / 2 + 1 / 30)) ^ 2 ≤ (lam * G) ^ 2 * ‖w‖ ^ 2 := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by linarith) ?_ 2
    have h := mul_le_mul hG0 (le_rayRoot_mul_norm g hw0) (by linarith [discMiddle_lt g])
      (ha0.le.trans hG0)
    rw [show gainFloor g * (discRadius g - discMiddle g) = 3 * ((g : ℝ) / 2 + 1 / 30) by
      rw [gainFloor, discRadius, discMiddle]; field_simp; ring] at h
    linarith
  have hn : ‖w‖ ^ 2 ≤ 11 / 10 * z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hwim]
    nlinarith
  have h3 : (8 / 5 : ℝ) ^ 2 ≤ (3 * ((g : ℝ) / 2 + 1 / 30)) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) (by linarith) 2
  rw [Complex.sq_norm, Complex.normSq_apply, him]
  nlinarith [mul_le_mul_of_nonneg_left hn (sq_nonneg (lam * G)),
    sq_nonneg (discMap g N z - 3 * ((k.val : ℂ) + 1)).re]

/-- The profile over the plane is at most the edge. -/
theorem planeProfile_le_edge (u : ℝ × ℝ) :
    planeProfile g u ≤ Canon.HandlebodyProfile.edge :=
  Canon.HandlebodyProfile.profile_le_edge g _

/-- Away from the holes the profile depends only on the distance to the circle. -/
theorem planeProfile_eq_of_far {u : ℝ × ℝ}
    (h : ∀ k : Fin g, 3 / 2 ≤ ‖planePoint u - 3 * ((k.val : ℂ) + 1)‖ ^ 2) :
    planeProfile g u = Canon.HandlebodyProfile.edge -
      Canon.HandlebodyProfile.bump (1 - 2 * (discRadius g ^ 2 - ‖planePoint u‖ ^ 2)) := by
  have hn : ∀ v : ℂ, ‖v‖ ^ 2 = v.re ^ 2 + v.im ^ 2 := fun v => by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [planeProfile, Canon.HandlebodyProfile.profile, Fintype.sum_option,
    Finset.sum_eq_zero fun k _ => Canon.HandlebodyProfile.bump_of_nonpos (by
      have := h k
      simp [Canon.HandlebodyProfile.factor, Skein.ofCoords3_apply, hn, planePoint] at this ⊢
      linarith)]
  simp [Canon.HandlebodyProfile.factor, Skein.ofCoords3_apply, discRadius, hn, planePoint]

/-- **For a large exponent a compact part of the inside high above the slots is flat.** -/
theorem eventually_planeProfile_eq_edge {K : Set ℂ} (hK : IsCompact K)
    (hin : ∀ z ∈ K, |quadAcross g z| + |quadUp g z| < 1 ∧ 300 * ((g : ℝ) + 3) ≤ |z.im|) :
    ∀ᶠ N in atTop, ∀ z ∈ K, ∀ᶠ u in 𝓝 ((discMap g N z).re, (discMap g N z).im),
      planeProfile g u = Canon.HandlebodyProfile.edge := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨z₀, hz₀, hmin⟩ := hK.exists_isMinOn hne (f := quadBump g)
    (show ContinuousOn (quadBump g) K by
      unfold quadBump quadUp quadAcross; fun_prop)
  have hb := quadBump_pos (hin z₀ hz₀).1
  have hb1 := (quadBump_mem (show z₀ ∈ referenceQuad g from (hin z₀ hz₀).1.le)).2
  filter_upwards [((tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith)
    (show 1 - quadBump g z₀ < 1 by linarith)).comp (tendsto_add_atTop_nat 1)).eventually
      (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with N hN z hz
  obtain ⟨hzi, hy⟩ := hin z hz
  have hzq : z ∈ referenceQuad g := hzi.le
  have hle : (1 - quadBump g z) ^ (N + 1) ≤ (1 - quadBump g z₀) ^ (N + 1) :=
    pow_le_pow_left₀ (sub_nonneg.2 (quadBump_mem hzq).2)
      (sub_le_sub_left (show quadBump g z₀ ≤ quadBump g z from hmin hz) 1) _
  have hnone := half_lt_sq_sub_discMap hzi (lt_ovalSq_of_high hy).le (hle.trans_lt hN)
  have hc : Continuous planePoint := Complex.equivRealProdCLM.symm.continuous
  have eW : planePoint ((discMap g N z).re, (discMap g N z).im) = discMap g N z := Complex.eta _
  have hhole := lt_sq_norm_discMap_sub (N := N) hzq hy
  rw [← eW] at hnone hhole
  filter_upwards [(continuous_const.sub (hc.norm.pow 2)).continuousAt.eventually_const_lt hnone,
    eventually_all.2 fun k => (((hc.sub continuous_const).norm.pow 2).continuousAt
      |>.eventually_const_lt (hhole k))] with u hu hu'
  simp only [Pi.sub_apply, Pi.pow_apply] at hu hu'
  rw [planeProfile_eq_of_far fun k => (hu' k).le,
    Canon.HandlebodyProfile.bump_of_nonpos (by linarith), sub_zero]

/-- **For a large exponent the middles are in the flat part.** -/
theorem eventually_flat (g : ℕ) : ∀ᶠ N in atTop, ∀ x : RegionIndex g,
    ∀ᶠ u in 𝓝 (referenceTriangle g N x stdSimplex.barycenter),
      planeProfile g u = Canon.HandlebodyProfile.edge := by
  set mid : RegionIndex g → ℂ := fun x => referencePoint g x stdSimplex.barycenter
  have hmid : ∀ x, mid x ∈ referenceDomain g := fun x =>
    referencePoint_mem_domain x fun l => by rw [barycenter_apply]; norm_num
  have hflat := eventually_planeProfile_eq_edge (finite_range mid).isCompact <|
    forall_mem_range.2 fun x => ⟨(hmid x).1, im_barycenter x⟩
  filter_upwards [hflat] with N hN x
  have hzq : mid x ∈ referenceQuad g := referencePoint_mem x _
  have hy := im_barycenter x
  have hfar : ∀ k : Fin g, 207 / 500 ≤ ‖mid x - k.val‖ := fun k => by
    have := Complex.abs_im_le_norm (mid x - k.val)
    simp [mid] at this ⊢
    linarith [(g.cast_nonneg : (0 : ℝ) ≤ g)]
  have hu : unfold g (regionUpper x) (mid x) = mid x := by
    obtain ⟨h, e⟩ := unfold_spec (regionUpper x) hzq
    refine (bijOn_holeShrink_holedQuad g).injOn h ⟨hzq, fun k => by linarith [hfar k]⟩ ?_
    rw [e, holeShrink_far hfar]
    exact push_of_far _ fun k => by simp only [slots]; linarith [hfar k]
  have h := hN _ (mem_range_self x)
  rw [← hu] at h
  exact h

/-- **The straight triangles are a pattern with the chart of the reference place** as soon as
their middles are in the flat part. -/
theorem isRegionReference_of_flat
    (hN : ∀ x : RegionIndex g, ∀ᶠ u in 𝓝 (referenceTriangle g N x stdSimplex.barycenter),
      planeProfile g u = Canon.HandlebodyProfile.edge) :
    IsRegionPattern g (fun x => ⟨referenceTriangle g N x, continuous_referenceTriangle x⟩) ∧
      IsRegionChart (reference_le g)
        (fun x => ⟨referenceTriangle g N x, continuous_referenceTriangle x⟩)
        (referenceChart g N) := by
  refine ⟨⟨?_, fun x q hq => ?_, fun x x' q q' hq e => ?_, fun _ => referenceTriangle_eq_iff, hN⟩,
    ?_⟩
  · refine Subset.antisymm (iUnion_subset fun x => ?_) fun u hu => ?_
    · rintro _ ⟨q, rfl⟩
      exact (planeProfile_referenceTriangle x q).1
    · obtain ⟨x, q, e⟩ := exists_referenceTriangle_eq (N := N) hu
      exact mem_iUnion.2 ⟨x, q, e⟩
  · exact (planeProfile_referenceTriangle x q).2.2 (referencePoint_mem_domain x hq)
  · obtain ⟨e', -⟩ := (referenceTriangle_eq_iff x x' q q').1 e
    obtain ⟨hi, hq'⟩ := eq_of_rowPoint_eq ([] : List (Fin (g + 2 - 1) × Bool)) hq
      (show rowPoint (regionTri (reference_le g) x) q = rowPoint (regionTri _ x') q' from e')
    exact ⟨regionTri_injective _ hi, hq'⟩
  refine ⟨?_, fun p hp => (referenceChart_smooth hp).1.contDiffWithinAt,
    fun p hp => (referenceChart_smooth hp).2, fun p hp p' hp' e => ?_,
    fun x q t _ => referenceChart_triangle x q t, fun x x' q q' e => ?_, fun x q => ?_, ?_,
    fun x => Eventually.of_forall fun u t _ => rfl⟩
  · have hc : Continuous planePoint := Complex.equivRealProdCLM.symm.continuous
    have hmem : ∀ p ∈ closedRounded g, discInverse g N (planePoint (p.1, p.2.1)) ∈ holedQuad g :=
      fun p hp => by
      obtain ⟨hR, hh⟩ := (planeProfile_iff (p.1, p.2.1)).1.1 ((sq_nonneg p.2.2).trans hp)
      obtain ⟨hv, ev⟩ := discInverse_spec (N := N) hR
      exact ⟨hv, fun k => (norm_discMap_sub_slot hv k).1.1 (by rw [ev]; exact hh k)⟩
    refine ((continuous_collapse (slots g)).comp_continuousOn ((continuousOn_holeShrink g).comp
      ((continuousOn_discInverse g N).comp (hc.comp (by fun_prop)).continuousOn fun p hp =>
        mem_closedBall_zero_iff.2 ?_) fun p hp => (hmem p hp).2)).add continuousOn_const
    exact ((planeProfile_iff (p.1, p.2.1)).1.1 ((sq_nonneg p.2.2).trans hp)).1
  · simp only [Prod.mk.injEq, referenceChart, add_left_inj, referenceFold] at e
    obtain ⟨hR, hv, hk⟩ := discInverse_inside (N := N) (u := (p.1, p.2.1))
      ((sq_nonneg p.2.2).trans_lt hp)
    obtain ⟨hR', hv', hk'⟩ := discInverse_inside (N := N) (u := (p'.1, p'.2.1))
      ((sq_nonneg p'.2.2).trans_lt hp')
    set w := holeShrink g (discInverse g N (planePoint (p.1, p.2.1)))
    set w' := holeShrink g (discInverse g N (planePoint (p'.1, p'.2.1)))
    have hw := lt_norm_holeShrink_sub hk
    have hw' := lt_norm_holeShrink_sub hk'
    have ew : w = w' := (push_sideOf fun k => (hw k).le).symm.trans
      (((push_eq_push_iff (isCentres_slots g) _ _ _ _).2 ⟨e.1, fun k h₀ h₁ =>
        absurd h₁ (collapse_notMem_slit hw k h₀).not_gt⟩).trans
        (push_sideOf fun k => (hw' k).le))
    have ev := (bijOn_holeShrink_holedQuad g).injOn hv hv' ew
    have eW := congrArg (discMap g N) ev
    rw [(discInverse_spec (N := N) hR.le).2, (discInverse_spec (N := N) hR'.le).2] at eW
    exact Prod.ext (congrArg Complex.re eW) (Prod.ext (congrArg Complex.im eW) e.2)
  · have e' : referencePoint g x q = referencePoint g x' q' := by
      simpa [regionPoint_reference] using e
    obtain ⟨h₀, h₁⟩ := planeProfile_referenceTriangle (N := N) x q
    obtain ⟨h₀', h₁'⟩ := planeProfile_referenceTriangle (N := N) x' q'
    by_cases hd : referencePoint g x q ∈ referenceDomain g
    · exact congrArg (planeProfile g) ((referenceTriangle_eq_iff_push x x' q q').2
        ((push_eq_push_iff (isCentres_slots g) _ _ _ _).2
          ⟨e', fun k k₀ k₁ => absurd k₁ (hd.2 k k₀).not_gt⟩))
    · show planeProfile g (referenceTriangle g N x q) = planeProfile g (referenceTriangle g N x' q')
      rw [le_antisymm (not_lt.1 fun hlt => hd (h₁.1 hlt)) h₀,
        le_antisymm (not_lt.1 fun hlt => hd (e' ▸ h₁'.1 hlt)) h₀']
  · show 0 < planeProfile g (referenceTriangle g N x q) ↔ _
    rw [(planeProfile_referenceTriangle x q).2, regionInside_reference, regionPoint_reference,
      mem_ofPred_eq, add_sub_cancel_right]
  · ext ⟨z, t⟩
    constructor
    · rintro ⟨p, hp, e⟩
      obtain ⟨x, q, ex⟩ := exists_referenceTriangle_eq (N := N) (u := (p.1, p.2.1))
        ((sq_nonneg p.2.2).trans hp.le)
      have h := referenceChart_triangle (N := N) x q p.2.2
      rw [ex] at h
      simp only [Prod.mk.injEq] at e
      refine ⟨x, q, h.symm.trans e.1, ?_⟩
      show t ^ 2 < planeProfile g (referenceTriangle g N x q)
      rw [ex, ← e.2]
      exact hp
    · rintro ⟨x, q, e, ht⟩
      exact ⟨((referenceTriangle g N x q).1, (referenceTriangle g N x q).2, t), ht,
        Prod.ext ((referenceChart_triangle x q t).trans e) rfl⟩

/-- **A decomposition of the disc with `g` holes and its chart at the reference place**: the region
of `g` slots from the slot `1` in the row of `g + 2`. -/
theorem exists_regionReference (g : ℕ) : ∃ (h₀ : 1 + g ≤ g + 2)
    (δ : RegionIndex g → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)) (K₀ : ℝ × ℝ × ℝ → ℂ),
    IsRegionPattern g δ ∧ IsRegionChart h₀ δ K₀ := by
  obtain ⟨N, hN⟩ := (eventually_flat g).exists
  exact ⟨reference_le g, _, _, isRegionReference_of_flat hN⟩

end FieldTheoryResults.Orbifold

end
