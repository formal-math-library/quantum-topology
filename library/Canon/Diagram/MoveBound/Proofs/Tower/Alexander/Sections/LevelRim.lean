/-
The horizontal piece at a level where polygons go round a window.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Alexander.Flips

/-!
# A level with a window

Of two families that make up the same set outside a convex window one avoids the open window, which
it encloses evenly.  Then the horizontal piece lies in the window and, with that family, makes up
there, off the other, the points that the other encloses oddly.

## Main results

* `LowDimensionalTopology.Tower.mem_oddInside_iff_rim`: the parity at a point of the rim.
* `LowDimensionalTopology.Tower.levelFill_subset_window`, `LowDimensionalTopology.Tower.mem_rim_iff`,
  `LowDimensionalTopology.Tower.mem_levelFill_union_iff`: the piece.

This file contains auxiliary lemmas only.
-/

open Set Jordan Filter Topology

namespace LowDimensionalTopology.Tower

variable {ι : Type*} {mid out : Finset ι} {J : ι → Set ℂ} {K : Set ℂ} {w z : ℂ}

/-- Off the curves the parity is constant on a preconnected set. -/
theorem mem_oddInside_iff_of_isPreconnected {s : Finset ι} {A : Set ℂ} (hA : IsPreconnected A)
    (hd : ∀ i ∈ s, Disjoint A (J i)) {x y : ℂ} (hx : x ∈ A) (hy : y ∈ A) :
    x ∈ oddInside s J ↔ y ∈ oddInside s J := by
  classical
  suffices h : ∀ i ∈ s, (x ∈ inside (J i) ↔ y ∈ inside (J i)) by
    rw [mem_oddInside, mem_oddInside, Finset.filter_congr h]
  intro i hi
  rcases subset_inside_or_subset_outside hA (hd i hi) with h | h
  · exact iff_of_true (h hx) (h hy)
  · exact iff_of_false (fun h' => (disjoint_inside_outside _).le_bot ⟨h', h hx⟩)
      fun h' => (disjoint_inside_outside _).le_bot ⟨h', h hy⟩

variable (hu : ∀ i, i ∈ mid ∨ i ∈ out → IsJordanCurve (J i))
  (hmid : ∀ i ∈ mid, ∀ j ∈ mid, i ≠ j → Disjoint (J i) (J j))
  (hout : ∀ i ∈ out, ∀ j ∈ out, i ≠ j → Disjoint (J i) (J j))
  (hK : IsCompact K) (hKc : Convex ℝ K) (hw : w ∈ interior K)
  (heq : ∀ y ∉ K, y ∈ ⋃ i ∈ mid, J i ↔ y ∈ ⋃ i ∈ out, J i)
  (hin : Disjoint (⋃ i ∈ mid, J i) (interior K))
  {F : Set ℂ} (hF : F.Finite)
  (hflat : ∀ y ∈ ⋃ i ∈ mid, J i, y ∉ F → ∃ d : ℂ, d ≠ 0 ∧
    ∀ᶠ x in 𝓝 y, (x ∈ ⋃ i ∈ mid, J i) ↔ ∃ r : ℝ, x - y = r • d)

include hu hmid hout hK hKc hw heq hin hF hflat

/-- **The parity at a point of the rim** flips exactly at the curves of the family inside. -/
theorem mem_oddInside_iff_rim (hz : z ∈ frontier K) (hzO : z ∉ ⋃ i ∈ out, J i) (hzF : z ∉ F) :
    z ∈ oddInside out J ↔ (z ∈ ⋃ i ∈ mid, J i ↔ w ∉ oddInside mid J) := by
  set U := ⋃ i ∈ mid, J i with hU
  have hzK : z ∈ K := hK.isClosed.frontier_subset hz
  have hzi : z ∉ interior K := hz.2
  have hzJ : ∀ i ∈ out, z ∉ J i := fun i hi h => hzO (mem_iUnion₂.2 ⟨i, hi, h⟩)
  -- points at both sides of the rim
  have hy : ∀ e ∈ Ioc (0 : ℝ) 1, z + e • (w - z) ∈ interior K := fun e he =>
    hKc.add_smul_sub_mem_interior hzK hw he
  have hy' : ∀ e : ℝ, 0 < e → z + (-e) • (w - z) ∉ K := fun e he h => hzi (by
    have := hKc.add_smul_sub_mem_interior h hw (t := e / (1 + e))
      ⟨by positivity, div_le_one_of_le₀ (by linarith) (by linarith)⟩
    convert this using 1
    simp only [Complex.real_smul]
    push_cast
    field_simp [show (1 + (e : ℂ)) ≠ 0 by exact_mod_cast (by linarith : (1 + e : ℝ) ≠ 0)]
    ring)
  have hinU : ∀ i ∈ mid, Disjoint (interior K) (J i) := fun i hi =>
    (hin.mono_left (subset_iUnion₂ (s := fun i _ => J i) i hi)).symm
  have hwin : ∀ x ∉ K, x ∉ U → (x ∈ oddInside mid J ↔ x ∈ oddInside out J) := fun x hx hxU => by
    have hsub := symmDiff_oddInside_diff_subset hu hmid hout hK hKc hF heq
      (fun y hy => hflat y hy.1 fun h => hy.2 (.inr h))
    have := fun h => hx (hsub ⟨h, hxU⟩)
    rw [mem_symmDiff] at this
    tauto
  have hinner : ∀ x ∈ interior K, (x ∈ oddInside mid J ↔ w ∈ oddInside mid J) := fun x hx =>
    mem_oddInside_iff_of_isPreconnected hKc.interior.isPreconnected hinU hx hw
  have htend : ∀ a : ℝ, Tendsto (fun e : ℝ => z + (a * e) • (w - z)) (𝓝[>] 0) (𝓝 z) := fun a =>
    ((Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds).trans (by simp)
  have hconst : ∀ᶠ x in 𝓝 z, (x ∈ oddInside out J ↔ z ∈ oddInside out J) :=
    eventually_mem_oddInside_iff (fun i hi => (hu i (.inr hi)).isCompact.isClosed) hzJ
  by_cases hzU : z ∈ U
  · obtain ⟨d, hd, hline⟩ := hflat z hzU hzF
    obtain ⟨ε, hε, hflip⟩ := eventually_oddInside_flips (fun i hi => hu i (.inl hi)) hmid hd hline
    have hball : ∀ᶠ x in 𝓝 z, x ∈ Metric.ball z ε := Metric.ball_mem_nhds z hε
    obtain ⟨e, ⟨⟨h1, h2⟩, h3, h4⟩, he⟩ := ((((htend 1).eventually (hball.and hline)).and
      ((htend (-1)).eventually (hball.and (hconst.and hline)))).and
        (Ioc_mem_nhdsGT (zero_lt_one (α := ℝ)))).exists
    rw [one_mul] at h1 h2
    rw [neg_one_mul] at h3 h4
    have hyi := hy e he
    have hyo := hy' e he.1
    have hne : ((w - z) / d).im ≠ 0 := fun h => by
      refine hin.le_bot ⟨h2.2 ⟨((w - z) / d).re * e, ?_⟩, hyi⟩
      rw [add_sub_cancel_left]
      conv_lhs => rw [show w - z = (((w - z) / d).re : ℂ) * d from by
        rw [show (((w - z) / d).re : ℂ) = (w - z) / d from Complex.ext (by simp) (by simp [h]),
          div_mul_cancel₀ _ hd]]
      simp only [Complex.real_smul]
      push_cast
      ring
    have him : ∀ a : ℝ, ((z + a • (w - z) - z) / d).im = a * ((w - z) / d).im := fun a => by
      rw [add_sub_cancel_left, Complex.real_smul, mul_div_assoc, Complex.im_ofReal_mul]
    have hyU : z + (-e) • (w - z) ∉ U := fun h => by
      obtain ⟨r, hr⟩ := h4.2.1 h
      have := him (-e)
      rw [hr, Complex.real_smul, mul_div_assoc, div_self hd] at this
      simp at this
      rcases this with h' | h'
      · linarith [he.1]
      · exact hne h'
    have key : z + e • (w - z) ∈ oddInside mid J ↔ z + (-e) • (w - z) ∉ oddInside mid J := by
      rcases lt_or_gt_of_ne hne with h | h
      · have := hflip _ h3 _ h1 (by rw [him]; nlinarith [he.1])
          (by rw [him]; nlinarith [he.1])
        tauto
      · exact hflip _ h1 _ h3 (by rw [him]; nlinarith [he.1])
          (by rw [him]; nlinarith [he.1])
    rw [hinner _ hyi, hwin _ hyo hyU, h4.1] at key
    tauto
  · have hzM : ∀ i ∈ mid, z ∉ J i := fun i hi h => hzU (mem_iUnion₂.2 ⟨i, hi, h⟩)
    have hm := eventually_mem_oddInside_iff (fun i hi => (hu i (.inl hi)).isCompact.isClosed) hzM
    have hU' : ∀ᶠ x in 𝓝 z, x ∉ U := (mid.isCompact_biUnion fun i hi =>
      (hu i (.inl hi)).isCompact).isClosed.isOpen_compl.mem_nhds hzU
    obtain ⟨e, ⟨h1, h2, h3, h4⟩, he⟩ := ((((htend 1).eventually hm).and
      ((htend (-1)).eventually (hm.and (hconst.and hU')))).and
        (Ioc_mem_nhdsGT (zero_lt_one (α := ℝ)))).exists
    rw [one_mul] at h1
    rw [neg_one_mul] at h2 h3 h4
    have a := hinner _ (hy e he)
    have b := hwin _ (hy' e he.1) h4
    tauto

omit hw hin in
/-- **The piece lies in the window.** -/
theorem levelFill_subset_window : levelFill mid out J ⊆ K := by
  refine closure_minimal (fun x hx => ?_) hK.isClosed
  exact symmDiff_oddInside_diff_subset hu hmid hout hK hKc hF heq
    (fun y hy => hflat y hy.1 fun h => hy.2 (.inr h))
    ⟨hx.1, fun h => hx.2 (iUnion₂_subset (fun i hi => subset_iUnion₂_of_subset i (.inl hi)
      subset_rfl) h)⟩

variable (hweven : w ∉ oddInside mid J)
  (hdense : ∀ y ∈ frontier K, ∀ G : Set ℂ, G.Finite → y ∈ closure (frontier K \ G))
  (hopen : ∀ y ∈ frontier K, y ∈ ⋃ i ∈ mid, J i → y ∉ ⋃ i ∈ out, J i →
    ∀ᶠ x in 𝓝 y, x ∈ frontier K → x ∈ ⋃ i ∈ mid, J i)

include hweven hdense hopen

/-- On the rim, off the other family, the family inside is where the other encloses oddly. -/
theorem mem_rim_iff (hz : z ∈ frontier K) (hzO : z ∉ ⋃ i ∈ out, J i) :
    z ∈ ⋃ i ∈ mid, J i ↔ z ∈ oddInside out J := by
  have hcl : ∀ s : Finset ι, (∀ i ∈ s, i ∈ mid ∨ i ∈ out) → IsClosed (⋃ i ∈ s, J i) := fun s hs =>
    (s.isCompact_biUnion fun i hi => (hu i (hs i hi)).isCompact).isClosed
  have hev : ∀ᶠ x in 𝓝 z, x ∈ frontier K →
      (x ∈ ⋃ i ∈ mid, J i ↔ z ∈ ⋃ i ∈ mid, J i) := by
    by_cases hzU : z ∈ ⋃ i ∈ mid, J i
    · exact (hopen z hz hzU hzO).mono fun x hx hxK => iff_of_true (hx hxK) hzU
    · exact ((hcl mid fun i hi => .inl hi).isOpen_compl.eventually_mem hzU).mono
        fun x hx _ => iff_of_false hx hzU
  obtain ⟨x, ⟨⟨h1, h2⟩, h3⟩, hxK, hxF⟩ := mem_closure_iff_nhds.1 (hdense z hz F hF) _
    ((hev.and (eventually_mem_oddInside_iff (fun i hi => (hu i (.inr hi)).isCompact.isClosed)
      (fun i hi h => hzO (mem_iUnion₂.2 ⟨i, hi, h⟩)))).and
      ((hcl out fun i hi => .inr hi).isOpen_compl.eventually_mem hzO))
  have := mem_oddInside_iff_rim hu hmid hout hK hKc hw heq hin hF hflat hxK h3 hxF
  have := h1 hxK
  tauto

/-- **The piece and the family inside.** -/
theorem mem_levelFill_union_iff (hz : z ∈ K) (hzO : z ∉ ⋃ i ∈ out, J i) :
    (z ∈ ⋃ i ∈ mid, J i) ∨ z ∈ levelFill mid out J ↔ z ∈ oddInside out J := by
  by_cases hzU : z ∈ ⋃ i ∈ mid, J i
  · refine iff_of_true (.inl hzU) ?_
    by_cases hzi : z ∈ interior K
    · exact (hin.le_bot ⟨hzU, hzi⟩).elim
    · exact (mem_rim_iff hu hmid hout hK hKc hw heq hin hF hflat hweven hdense hopen
        ⟨subset_closure hz, hzi⟩ hzO).1 hzU
  set C := ⋃ i, ⋃ (_ : i ∈ mid ∨ i ∈ out), J i with hC
  have hzC : ∀ i, i ∈ mid ∨ i ∈ out → z ∉ J i := fun i hi h =>
    hi.elim (fun hi => hzU (mem_iUnion₂.2 ⟨i, hi, h⟩)) fun hi => hzO (mem_iUnion₂.2 ⟨i, hi, h⟩)
  -- the family inside encloses the point evenly
  have hm := eventually_mem_oddInside_iff (fun i hi => (hu i (.inl hi)).isCompact.isClosed)
    (fun i hi => hzC i (.inl hi))
  have hcl : z ∈ closure (interior K) := by
    rw [hKc.closure_interior_eq_closure_of_nonempty_interior ⟨w, hw⟩]
    exact subset_closure hz
  have heven : z ∉ oddInside mid J := by
    obtain ⟨x, hx, hxi⟩ := mem_closure_iff_nhds.1 hcl _ hm
    rw [← show (x ∈ oddInside mid J ↔ z ∈ oddInside mid J) from hx,
      mem_oddInside_iff_of_isPreconnected hKc.interior.isPreconnected
      (fun i hi => (hin.mono_left (subset_iUnion₂ (s := fun i _ => J i) i hi)).symm) hxi hw]
    exact hweven
  have hsym := eventually_mem_symmDiff_iff (fun i hi => (hu i hi).isCompact.isClosed) hzC
  have hCev : ∀ᶠ x in 𝓝 z, x ∉ C :=
    (isCompact_fillCurves fun i hi => (hu i hi).isCompact).isClosed.isOpen_compl.mem_nhds
      (by simp only [mem_compl_iff, mem_iUnion]; push Not; exact hzC)
  have hiff : z ∈ symmDiff (oddInside mid J) (oddInside out J) ↔ z ∈ oddInside out J := by
    rw [mem_symmDiff]
    tauto
  rw [← hiff, or_iff_right hzU]
  refine ⟨fun h => ?_, fun h => subset_closure ⟨h, hCev.self_of_nhds⟩⟩
  obtain ⟨x, hx, hxP⟩ := mem_closure_iff_nhds.1 h _ hsym
  exact hx.1 hxP.1

end LowDimensionalTopology.Tower
