/-
An embedded diagram with more ends on a boundary circle than points on the parallel circle has an
arc in the collar.
-/
import Canon.Bridge.Proofs.Skein.Marked.Collar.Strip
import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.ArcPartition

/-!
# An arc that returns to the boundary inside a collar

The first point of an embedded diagram on the circle at depth one, seen from an end on the
boundary circle, determines the end unless the arc stays in the closed collar.  So if there are
fewer points on that circle than ends, some arc lies in the collar.

## Main results

* `Skein.MarkedBridge.IsBoundaryStrip.exists_arc_mem_closedCollar`
-/

noncomputable section

open Set Canon Canon.Skein
open scoped Manifold ContDiff

namespace Skein.MarkedBridge

variable {S : Canon.MarkedSurface} {π : ℝ × ℝ → S.carrier} {T : Tangle S.punctured}

/-- A point of the punctured surface is a boundary point exactly when it is on the boundary of
the surface. -/
lemma isBoundaryPoint_iff_mem_boundary {x : S.punctured} :
    (𝓡∂ 2).IsBoundaryPoint x ↔ (x : S.carrier) ∈ S.boundary :=
  (𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val

/-- The inner points of an arc are off the boundary of the surface. -/
lemma arcShadow_notMem_boundary (i : Fin T.numArcs) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    T.arcShadow i t ∉ S.boundary := fun h =>
  ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 (T.isTangleBand.arc_interior i t ht)
    (isBoundaryPoint_iff_mem_boundary.2 h)

/-- The ends of an arc are on the boundary of the surface. -/
lemma arcShadow_endTime_mem_boundary (i : Fin T.numArcs) (b : Bool) :
    T.arcShadow i (endTime b) ∈ S.boundary :=
  isBoundaryPoint_iff_mem_boundary.1 (T.isTangleBand.end_boundary i b)

/-- An arc of a tangle read from one of its ends. -/
def pathFromEnd (T : Tangle S.punctured) (p : T.End) (s : ℝ) : S.carrier :=
  T.arcShadow p.1 (cond p.2 (1 - s) s)

/-- The time on an arc that a time counted from one of its ends stands for. -/
lemma cond_mem_Icc {b : Bool} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    cond b (1 - s) s ∈ Icc (0 : ℝ) 1 := by
  cases b
  exacts [hs, ⟨by simp only [cond]; linarith [hs.2], by simp only [cond]; linarith [hs.1]⟩]

/-- An arc read from one of its ends is continuous. -/
lemma continuousOn_pathFromEnd (p : T.End) : ContinuousOn (pathFromEnd T p) (Icc 0 1) :=
  (T.continuousOn_arcShadow p.1).comp (by cases p.2 <;> simp only [cond] <;> fun_prop)
    fun _ hs => cond_mem_Icc hs

/-- A path that starts in the collar below depth one and avoids the circle at depth one stays in
the collar. -/
lemma IsBoundaryStrip.mapsTo_of_avoid (hπ : IsBoundaryStrip S π) {g : ℝ → S.carrier} {J : Set ℝ}
    (hJ : IsPreconnected J) (hg : ContinuousOn g J) (hav : ∀ t ∈ J, g t ∉ innerCircle π)
    {t₀ : ℝ} (ht₀ : t₀ ∈ J) (h₀ : g t₀ ∈ closedCollar π) :
    ∀ t ∈ J, g t ∈ closedCollar π := fun t ht => by
  have hsub : g '' J ⊆ π '' (univ ×ˢ Ico (0 : ℝ) 1) :=
    (hJ.image g hg).subset_left_of_subset_union (v := (closedCollar π)ᶜ) hπ.isOpen_collar_lt_one
      hπ.isClosed_closedCollar.isOpen_compl
      (disjoint_compl_right_iff_subset.2 (image_mono
        (prod_mono_right fun _ hr => ⟨hr.1, hr.2.le⟩)))
      (by
        rintro _ ⟨s, hs, rfl⟩
        by_cases hc : g s ∈ closedCollar π
        · exact .inl (hπ.closedCollar_sdiff_innerCircle ▸ ⟨hc, hav s hs⟩)
        · exact .inr hc)
      ⟨g t₀, mem_image_of_mem _ ht₀,
        hπ.closedCollar_sdiff_innerCircle ▸ ⟨h₀, hav t₀ ht₀⟩⟩
  exact image_mono (prod_mono_right Ico_subset_Icc_self) (hsub (mem_image_of_mem _ ht))

/-- **An arc that returns inside the collar.** If a diagram without double points has fewer points
on the circle at depth one than ends on the boundary circle, one of its arcs lies in the closed
collar. -/
theorem IsBoundaryStrip.exists_arc_mem_closedCollar (hπ : IsBoundaryStrip S π)
    (hd : T.IsEmbeddedDiagram) (hfin : (T.surfaceShadow ∩ innerCircle π).Finite)
    (hcard : (T.surfaceShadow ∩ innerCircle π).ncard <
      {p : T.End | ((T.endPoint p).proj.1 : S.carrier) ∈ outerCircle π}.ncard) :
    ∃ i, ∀ t ∈ Icc (0 : ℝ) 1, T.arcShadow i t ∈ closedCollar π := by
  by_contra hne
  push Not at hne
  set E := {p : T.End | ((T.endPoint p).proj.1 : S.carrier) ∈ outerCircle π}
  have h₀ : ∀ p ∈ E, pathFromEnd T p 0 ∈ closedCollar π := fun p hp => by
    have : pathFromEnd T p 0 = ((T.endPoint p).proj.1 : S.carrier) := by
      obtain ⟨i, b⟩ := p
      cases b <;> simp [pathFromEnd, Tangle.arcShadow, Tangle.endPoint, endTime]
    exact this ▸ (hπ.mem_outerCircle_iff.1 hp).1
  set H : T.End → Set ℝ := fun p => {s ∈ Icc (0 : ℝ) 1 | pathFromEnd T p s ∈ innerCircle π}
  have hHc : ∀ p, IsCompact (H p) := fun p => isCompact_Icc.of_isClosed_subset
    ((continuousOn_pathFromEnd p).preimage_isClosed_of_isClosed isClosed_Icc
      hπ.isClosed_innerCircle) inter_subset_left
  have hHne : ∀ p ∈ E, (H p).Nonempty := fun p hp => by
    by_contra hemp
    obtain ⟨t, ht, hout⟩ := hne p.1
    refine hout ?_
    have hall := hπ.mapsTo_of_avoid isPreconnected_Icc (continuousOn_pathFromEnd p)
      (fun s hs hs' => hemp ⟨s, hs, hs'⟩) (left_mem_Icc.2 zero_le_one) (h₀ p hp)
    obtain ⟨i, b⟩ := p
    cases b
    · exact hall t ht
    · simpa [pathFromEnd] using hall (1 - t) (cond_mem_Icc (b := true) ht)
  choose! τ hτ hmin using fun p hp => (hHc p).exists_isLeast (hHne p hp)
  -- before the first point on the circle the arc is in the collar
  have hbefore : ∀ p ∈ E, ∀ s ∈ Icc (0 : ℝ) (τ p), pathFromEnd T p s ∈ closedCollar π := by
    intro p hp s hs
    rcases hs.2.eq_or_lt with rfl | hlt
    · exact image_mono (prod_mono_right (singleton_subset_iff.2
        (right_mem_Icc.2 zero_le_one))) (hτ p hp).2
    · refine hπ.mapsTo_of_avoid isPreconnected_Icc ((continuousOn_pathFromEnd p).mono
        (Icc_subset_Icc le_rfl (hs.2.trans (hτ p hp).1.2))) (fun r hr hr' => ?_)
        (left_mem_Icc.2 hs.1) (h₀ p hp) s (right_mem_Icc.2 hs.1)
      exact ((hr.2.trans_lt hlt)).not_ge (hmin p hp
        ⟨⟨hr.1, (hr.2.trans hs.2).trans (hτ p hp).1.2⟩, hr'⟩)
  refine hcard.not_ge (ncard_le_ncard_of_injOn (fun p => pathFromEnd T p (τ p)) (fun p hp => ?_)
    (fun p hp q hq e => ?_) hfin)
  · exact ⟨T.arcShadow_mem p.1 (cond_mem_Icc (hτ p hp).1), (hτ p hp).2⟩
  obtain ⟨i, b⟩ := p
  obtain ⟨j, c⟩ := q
  obtain ⟨rfl, het⟩ := hd.2.2.2.2 i j _ (cond_mem_Icc (hτ _ hp).1) _ (cond_mem_Icc (hτ _ hq).1)
    (Subtype.ext e)
  -- two opposite ends with one first point leave the whole arc in the collar
  have key : ∀ i, (i, false) ∈ E → (i, true) ∈ E → τ (i, false) ≠ 1 - τ (i, true) := by
    intro i hf ht he
    obtain ⟨t, htI, hout⟩ := hne i
    refine hout ?_
    rcases le_total t (τ (i, false)) with hle | hle
    · exact hbefore _ hf t ⟨htI.1, hle⟩
    · simpa [pathFromEnd] using
        hbefore _ ht (1 - t) ⟨by linarith [htI.2], by linarith [he, hle]⟩
  cases b <;> cases c
  · rfl
  · exact absurd (by simpa using het) (key i hp hq)
  · exact absurd (by simpa using het.symm) (key i hq hp)
  · rfl

end Skein.MarkedBridge
