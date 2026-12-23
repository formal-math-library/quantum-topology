/-
Clearing the segment of a pair frame of upper circles.
-/
import Canon.Lemmas.FloerAnalysis.BP.PieceTools
import Canon.Lemmas.FloerAnalysis.BP.SlideClearing

/-!
# Clearing a pair frame

In a pair frame the upper circles that cross the segment are slid over the circle at `-1 / 2`
along the left half of the segment.  Then the segment meets the upper circles at `-1 / 2` only,
and the marked points stay in the pieces of their basepoints.

## Main results

* `FloerAnalysis.BP.IsPairFrame.exists_clear`.
-/

open Set Filter Topology Relation Function
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.BP

variable {D : PointedDiagram} {Z : Set D.Surface} {i : Fin D.d} {u v w : D.Surface}
  {Φ : ℂ → D.Surface} {O : Set ℂ}

/-- The left half of the segment of a frame, run from `-1 / 2` to `-1`, clears the upper
circles. -/
theorem IsPairFrame.exists_clearingArc (h : IsPairFrame D Z i u w Φ O)
    (hZ : IsFurtherPoints D Z) (hu : u ∈ Z) :
    ∃ η : ℝ → D.Surface, IsClearingArc (swap D) Z i η ∧ InjOn η (Icc (-3) 1) ∧
      ∀ t ∈ Icc (-3 : ℝ) 1, η t = Φ ((-(1 / 2) - t / 2 : ℝ) : ℂ) ∧
        curveVelocity η t = (-(1 / 2) : ℝ) •
          curveVelocity (fun x : ℝ => Φ x) (-(1 / 2) - t / 2) := by
  obtain ⟨σ, hσ, hσi, hσv, hσΦ⟩ := h.isDisc.exists_segmentCurve one_pos h.mem
  set η : ℝ → D.Surface := fun t => σ (-(1 / 2) + -(1 / 2) * t) with hη
  have hpar : ∀ t : ℝ, -(1 / 2 : ℝ) + -(1 / 2) * t = -(1 / 2) - t / 2 := fun t => by ring
  have hI : ∀ t ∈ Icc (-3 : ℝ) 1, -(1 / 2 : ℝ) - t / 2 ∈ Icc (-1 : ℝ) 1 := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hval : ∀ t ∈ Icc (-3 : ℝ) 1, η t = Φ ((-(1 / 2) - t / 2 : ℝ) : ℂ) := fun t ht => by
    simp only [hη, hpar]
    exact (hσΦ _ (hI t ht)).1
  have hvel : ∀ t, curveVelocity η t = (-(1 / 2) : ℝ) • curveVelocity σ (-(1 / 2) - t / 2) :=
    fun t => by rw [curveVelocity_affine (hσ.mdifferentiableAt (by simp)), hpar]
  have hvelΦ : ∀ t ∈ Icc (-3 : ℝ) 1, curveVelocity σ (-(1 / 2) - t / 2) =
      curveVelocity (fun x : ℝ => Φ x) (-(1 / 2) - t / 2) := fun t ht => by
    rw [(hσΦ _ (hI t ht)).2, h.isDisc.curveVelocity_axis (h.mem _ (hI t ht))]
  have hinj : Injective η := fun s t e => by
    have := hσi e
    linarith
  have h01 : ∀ t ∈ Icc (0 : ℝ) 1, t ∈ Icc (-3 : ℝ) 1 := fun t ht => ⟨by linarith [ht.1], ht.2⟩
  refine ⟨η, ⟨hσ.comp (contDiff_const.add (contDiff_const.mul contDiff_id)).contMDiff,
    hinj.injOn, fun t _ => ?_, ?_, fun t ht hm => ?_, ?_, fun t ht => ?_, fun t ht hm => ?_,
    fun l s t ht e => ?_⟩, hinj.injOn, fun t ht => ⟨hval t ht, by rw [hvel, hvelΦ t ht]⟩⟩
  · rw [hvel]
    exact smul_ne_zero (by norm_num) (hσv _)
  · show η 0 ∈ range (D.upper i)
    rw [hval 0 ⟨by norm_num, zero_le_one⟩]
    have := h.cross.self_of_nhds.2 (by norm_num)
    simpa using this
  · have ht' : t ∈ Icc (-3 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
    rw [hval t ht'] at hm
    linarith [h.only_cross _ (hI t ht') hm, ht.1]
  · show η 1 ∉ ⋃ l, range (D.upper l)
    rw [hval 1 ⟨by norm_num, le_rfl⟩,
      show ((-(1 / 2) - 1 / 2 : ℝ) : ℂ) = -1 by norm_num, h.left]
    exact fun hm => disjoint_left.1 hZ.disjoint hu (Or.inl (Or.inr hm))
  · show η t ∉ ⋃ l, range (D.lower l)
    rw [hval t (h01 t ht)]
    exact h.lower_notMem _ (hI t (h01 t ht))
  · have ht' := h01 t (Ico_subset_Icc_self ht)
    rw [hval t ht'] at hm
    rcases h.marked _ (hI t ht') hm with e | e <;> linarith [ht.1, ht.2]
  · show signedArea (HeegaardFloer.velocity (D.upper l) s) _ ≠ 0
    rw [hvel, hvelΦ t (h01 t ht), signedArea_smul_snd]
    exact mul_ne_zero (by norm_num)
      (h.transverse l s _ (hI t (h01 t ht)) (by rw [← hval t (h01 t ht)]; exact e))

/-- **Clearing a pair frame.**  Handleslides of the upper circles make the segment meet them at
`-1 / 2` only and keep the frame, the one point in each piece and the pieces of marked points. -/
theorem IsPairFrame.exists_clear (h : IsPairFrame D Z i u w Φ O) (hZ : IsFurtherPoints D Z)
    (hu : u ∈ Z) (hv : v ∈ Z) (hupper : HasPointEach D.upper Z) {m : Fin D.k}
    (hvm : v ∈ connectedComponentIn (⋃ l, range (D.upper l))ᶜ (D.w m)) :
    ∃ (γ : Fin D.d → Circle → D.Surface) (hγ : IsLowerFamily (BP.swap D) γ),
      let D' := BP.swap (withLower (BP.swap D) γ hγ)
      IsFurtherPoints D' Z ∧ HasPointEach γ Z ∧ IsPairFrame D' Z i u w Φ O ∧
        (∀ x ∈ Icc (-1 : ℝ) 1, Φ x ∈ ⋃ l, range (γ l) → x = -(1 / 2)) ∧
        v ∈ connectedComponentIn (⋃ l, range (γ l))ᶜ (D.w m) ∧
        ReflTransGen PlainStep ⟨D, Z⟩ ⟨D', Z⟩ := by
  obtain ⟨η, hη, hinj, hηΦ⟩ := h.exists_clearingArc hZ hu
  have hZu : Disjoint Z (⋃ l, range (D.upper l)) :=
    hZ.disjoint.mono_right fun x hx => Or.inl (Or.inr hx)
  -- behind its start the arc meets no upper circle
  have hback : ∀ t ∈ Ico (-3 : ℝ) 0, η t ∉ ⋃ l, range (D.upper l) := fun t ht => by
    rw [(hηΦ t ⟨ht.1, by linarith [ht.2]⟩).1]
    exact h.upper_notMem _ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  obtain ⟨γ, hγ, hγi, hZγ, hη', hb', hclear, hpc, -, hsteps⟩ :=
    exists_slides_clearing (D := BP.swap D) hZ.finite.isClosed hZu hη (by norm_num) hinj hback
  have honly : ∀ x ∈ Icc (-1 : ℝ) 1, Φ x ∈ ⋃ l, range (γ l) → x = -(1 / 2) := fun x hx hm => by
    have ht : -(2 * x) - 1 ∈ Icc (-3 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have e : η (-(2 * x) - 1) = Φ x := by
      rw [(hηΦ _ ht).1]; congr 2; ring
    rcases lt_trichotomy (-(2 * x) - 1) 0 with h0 | h0 | h0
    · exact absurd (e ▸ hm) (hb' _ ⟨ht.1, h0⟩)
    · linarith
    · exact absurd (e ▸ hm) (hclear _ ⟨h0, ht.2⟩)
  refine ⟨γ, hγ, ⟨hZ.finite, ?_⟩, hupper.of_pieces hZ.finite (fun x hx => Or.inr hx) hpc,
    ⟨h.isDisc, h.mem, h.left, h.centre, h.lower_notMem, fun x hx hm => ?_, h.marked, ?_,
      fun x hx hm => honly x hx (mem_iUnion.2 ⟨i, hm⟩), fun l s x hx e => ?_⟩, honly,
    mem_component_of_pieces (P := range D.w ∪ Z) (γ := D.upper) (γ' := γ) (w := D.w)
      (fun m => Or.inl (mem_range_self m)) hpc D.upper_component
      hγ.component hvm (Or.inr hv) (disjoint_left.1 hZγ hv),
    plainSteps_of_slideSteps (hsteps.lift
      (fun P => (⟨BP.swap P.1, P.2⟩ : Σ E : PointedDiagram, Set E.Surface))
      fun _ _ hs => isHandleslide_swap hs)⟩
  · refine disjoint_left.2 fun x hxZ hx => ?_
    rcases hx with (hl | hu') | hw'
    · exact disjoint_left.1 hZ.disjoint hxZ (Or.inl (Or.inl hl))
    · exact disjoint_left.1 hZγ hxZ hu'
    · exact disjoint_left.1 hZ.disjoint hxZ (Or.inr hw')
  · linarith [honly x ⟨by linarith [hx.1], hx.2⟩ hm, hx.1]
  · show ∀ᶠ z in 𝓝 (-(1 / 2) : ℂ), Φ z ∈ range (γ i) ↔ z.re = -(1 / 2)
    rw [hγi]
    exact h.cross
  · show signedArea (HeegaardFloer.velocity (γ l) s) _ ≠ 0
    have hx0 : x = -(1 / 2) := honly x hx (mem_iUnion.2 ⟨l, s, e⟩)
    have ht : (0 : ℝ) ∈ Icc (-3 : ℝ) 1 := ⟨by norm_num, zero_le_one⟩
    have e' : γ l s = η 0 := by
      rw [(hηΦ 0 ht).1, show (-(1 / 2) - 0 / 2 : ℝ) = x by rw [hx0]; norm_num]; exact e
    have h' := hη'.transverse l s 0 ⟨le_rfl, zero_le_one⟩ e'
    rw [(hηΦ 0 ht).2, signedArea_smul_snd] at h'
    have := right_ne_zero_of_mul h'
    rwa [show (-(1 / 2) - 0 / 2 : ℝ) = x by rw [hx0]; norm_num] at this

end FloerAnalysis.BP

end
