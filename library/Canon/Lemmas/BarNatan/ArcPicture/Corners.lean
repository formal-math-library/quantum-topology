/-
The values of a locally constant function next to the circles and the arcs of a picture.
-/
import Canon.Lemmas.BarNatan.ArcPicture.CirclePoints
import Canon.Lemmas.BarNatan.ArcPicture.ClosedArcs
import Canon.Lemmas.BarNatan.ArcPicture.ClosedSides
import Canon.Lemmas.BarNatan.ArcPicture.Sides

/-!
# Values next to the arcs of a picture

A function which is constant on the regions of a picture takes one value on each piece of a circle
between neighbouring marked points, and one value on each side of an arc.

## Main results

* `BarNatan.ArcPicture.exists_corners`: the values on the pieces of the circles.
* `BarNatan.ArcPicture.eventually_eq_or_eq`: the values on the sides of an arc.
* `BarNatan.ArcPicture.exists_loop_values`: the values on the sides of a closed arc.
-/

open Set Metric Filter Topology
open scoped Real

noncomputable section

namespace BarNatan.ArcPicture

/-- A function on an interval which is constant between neighbouring places has a value on each of
the pieces. -/
theorem exists_gap_values {Y : Type*} {N : ℕ} {α : Fin N → ℝ} (hα : StrictMono α)
    (h0 : ∀ p, α p ∈ Ioo 0 (2 * π)) {g : ℝ → Y}
    (hg : ∀ s s', 0 ≤ s → s ≤ s' → s' ≤ 2 * π → (∀ p, α p ∉ Icc s s') → g s = g s')
    (hp : g (2 * π) = g 0) :
    ∃ lo : Fin N → Y, (∀ p, ∀ᶠ t in 𝓝[>] (0 : ℝ), g (α p - t) = lo p ∧
      g (α p + t) = lo (finRotate N p)) ∧ ∀ p : Fin N, (p : ℕ) = 0 → lo p = g 0 := by
  rcases N with _ | m
  · exact ⟨Fin.elim0, fun p => p.elim0, fun p => p.elim0⟩
  set lo : Fin (m + 1) → Y := Fin.cases (g 0) fun j => g ((α j.castSucc + α j.succ) / 2) with hlo
  have e0 : lo 0 = g 0 := rfl
  have e1 : ∀ j : Fin m, lo j.succ = g ((α j.castSucc + α j.succ) / 2) := fun j => rfl
  refine ⟨lo, fun p => ?_, fun p hp' => ?_⟩
  · have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), g (α p - t) = lo p := by
      induction p using Fin.cases with
      | zero =>
        filter_upwards [Ioo_mem_nhdsGT (h0 0).1] with t ht
        rw [e0]
        exact (hg 0 (α 0 - t) le_rfl (by linarith [ht.2]) (by linarith [(h0 0).2, ht.1])
          fun q hq => by linarith [hq.2, hα.monotone (Fin.zero_le q), ht.1]).symm
      | succ j =>
        have hj := hα (Fin.castSucc_lt_succ (i := j))
        filter_upwards [Ioo_mem_nhdsGT (show 0 < (α j.succ - α j.castSucc) / 2 by linarith)]
          with t ht
        rw [e1]
        refine (hg _ _ (by linarith [(h0 j.castSucc).1, (h0 j.succ).1]) (by linarith [ht.2])
          (by linarith [(h0 j.succ).2, ht.1]) fun q hq => ?_).symm
        rcases lt_or_ge q j.succ with h | h
        · have := hα.monotone (Fin.le_castSucc_iff.2 h)
          linarith [hq.1]
        · have := hα.monotone h
          linarith [hq.2, ht.1]
    have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), g (α p + t) = lo (finRotate (m + 1) p) := by
      induction p using Fin.lastCases with
      | last =>
        filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 (h0 (Fin.last m)).2)] with t ht
        rw [finRotate_last, e0, ← hp]
        exact hg _ _ (by linarith [(h0 (Fin.last m)).1, ht.1]) (by linarith [ht.2]) le_rfl
          fun q hq => by linarith [hq.1, hα.monotone (Fin.le_last q), ht.1]
      | cast j =>
        have hj := hα (Fin.castSucc_lt_succ (i := j))
        filter_upwards [Ioo_mem_nhdsGT (show 0 < (α j.succ - α j.castSucc) / 2 by linarith)]
          with t ht
        rw [finRotate_succ_apply, Fin.coeSucc_eq_succ, e1]
        refine hg _ _ (by linarith [(h0 j.castSucc).1, ht.1]) (by linarith [ht.2])
          (by linarith [(h0 j.succ).2]) fun q hq => ?_
        rcases lt_or_ge q j.succ with h | h
        · have := hα.monotone (Fin.le_castSucc_iff.2 h)
          linarith [hq.1, ht.1]
        · have := hα.monotone h
          linarith [hq.2]
    exact h1.and h2
  · obtain rfl : p = 0 := Fin.ext hp'
    exact e0

variable {ι : Type} {ks : ι → ℕ} {k : ℕ} {P : ArcPicture ι ks k} {Y : Type*} {F : ℂ → Y}

/-- **The values on the pieces of the circles.** -/
theorem exists_corners (hF : ∀ S : Set ℂ, IsPreconnected S → S ⊆ P.surface \ ⋃₀ P.arcs →
      ∀ p ∈ S, ∀ q ∈ S, F p = F q) :
    ∃ r : ArcEnd ι ks k → Y, (∀ x, ∀ᶠ t in 𝓝[>] (0 : ℝ),
      F (P.point (ArcDiagram.circle x) (P.angle x - HoledDisc.sense (ArcDiagram.circle x) * t)) =
          r x ∧
        F (P.point (ArcDiagram.circle x) (P.angle x + HoledDisc.sense (ArcDiagram.circle x) * t)) =
          r (ArcDiagram.rotPerm ι ks k x)) ∧
      (∀ q : Fin k, (q : ℕ) + 1 = k → r (Sum.inl q) = F (P.point none 0)) ∧
      ∀ (i : ι) (p : Fin (ks i)), (p : ℕ) = 0 → r (Sum.inr ⟨i, p⟩) = F (P.point (some i) 0) := by
  have key : ∀ c : Option ι, ∃ lo : Fin (c.elim k ks) → Y, (∀ p, ∀ᶠ t in 𝓝[>] (0 : ℝ),
      F (P.point c (P.angle (endOn c p) - t)) = lo p ∧
      F (P.point c (P.angle (endOn c p) + t)) = lo (finRotate _ p)) ∧
      ∀ p : Fin (c.elim k ks), (p : ℕ) = 0 → lo p = F (P.point c 0) := by
    intro c
    refine exists_gap_values (g := fun θ => F (P.point c θ)) (P.strictMono_angle_endOn c)
      (fun p => P.angle_mem _) (fun s s' h1 h2 h3 h => ?_) ?_
    · refine hF (P.point c '' Icc s s') (isPreconnected_Icc.image _
        (P.continuous_point c).continuousOn) ?_ _ (mem_image_of_mem _ ⟨le_rfl, h2⟩) _
        (mem_image_of_mem _ ⟨h2, le_rfl⟩)
      rintro _ ⟨u, hu, rfl⟩
      refine ⟨P.range_circleMap_subset_surface c (P.range_point c ▸ mem_range_self _), fun h' => ?_⟩
      obtain ⟨p, rfl⟩ := exists_angle_eq ⟨h1.trans hu.1, hu.2.trans h3⟩ h'
      exact h p hu
    · exact congrArg F ((P.point_eq_point_iff (θ' := 0)).2 ⟨1, by push_cast; ring⟩)
  choose lo h1 h2 using key
  refine ⟨Sum.elim (fun q => lo none (finRotate k q)) fun y => lo (some y.1) y.2, ?_, ?_, ?_⟩
  · rintro (q | ⟨i, p⟩)
    · filter_upwards [h1 none q] with t ht
      refine ⟨?_, ?_⟩
      · refine Eq.trans ?_ ht.2
        simp [HoledDisc.sense, ArcDiagram.circle, endOn]
      · refine Eq.trans ?_ (ht.1.trans ?_)
        · simp [HoledDisc.sense, ArcDiagram.circle, endOn, sub_eq_add_neg]
        · exact congrArg (lo none) ((finRotate k).apply_symm_apply q).symm
    · filter_upwards [h1 (some i) p] with t ht
      refine ⟨?_, ?_⟩
      · refine Eq.trans ?_ ht.1
        simp [HoledDisc.sense, ArcDiagram.circle, endOn]
      · refine Eq.trans ?_ ht.2
        simp [HoledDisc.sense, ArcDiagram.circle, endOn]
  · intro q hq
    refine h2 none _ ?_
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨q, hq.symm⟩
    obtain rfl : q = Fin.last m := Fin.ext (by simpa using hq)
    exact congrArg Fin.val finRotate_last
  · exact fun i p hp => h2 (some i) p hp

variable [Finite ι]

theorem isOpen_compl_other_arcs (A : Set ℂ) : IsOpen (⋃₀ (P.arcs \ {A}))ᶜ := by
  rw [isOpen_compl_iff, sUnion_eq_biUnion]
  exact (P.finite_arcs.subset sdiff_subset).isClosed_biUnion fun B hB =>
    (isCompact_of_mem_arcs hB.1).isClosed

omit [Finite ι] in
theorem subset_compl_other_arcs {A : Set ℂ} (hA : A ∈ P.arcs) : A ⊆ (⋃₀ (P.arcs \ {A}))ᶜ := by
  rintro z hz ⟨B, hB, hzB⟩
  exact hB.2 (P.disjoint_arcs.elim_set hB.1 hA z hzB hz)

omit [Finite ι] in
theorem sdiff_subset_of_compl_other_arcs {A : Set ℂ} :
    (P.surface ∩ (⋃₀ (P.arcs \ {A}))ᶜ) \ A ⊆ P.surface \ ⋃₀ P.arcs := by
  rintro z ⟨⟨hz, hzU⟩, hzA⟩
  refine ⟨hz, fun ⟨B, hB, hzB⟩ => hzU ⟨B, ⟨hB, ?_⟩, hzB⟩⟩
  rintro rfl
  exact hzA hzB

/-- **The values on the sides of an arc.** -/
theorem eventually_eq_or_eq (hF : ∀ S : Set ℂ, IsPreconnected S → S ⊆ P.surface \ ⋃₀ P.arcs →
      ∀ p ∈ S, ∀ q ∈ S, F p = F q) {r : ArcEnd ι ks k → Y} (hr : ∀ x, ∀ᶠ t in 𝓝[>] (0 : ℝ),
      F (P.point (ArcDiagram.circle x) (P.angle x - HoledDisc.sense (ArcDiagram.circle x) * t)) =
          r x ∧
        F (P.point (ArcDiagram.circle x) (P.angle x + HoledDisc.sense (ArcDiagram.circle x) * t)) =
          r (ArcDiagram.rotPerm ι ks k x))
    {A : Set ℂ} (hA : A ∈ P.arcs) {x y : ArcEnd ι ks k}
    (hxy : Jordan.IsArc A (P.mark x) (P.mark y)) (hin : A \ {P.mark x, P.mark y} ⊆ P.inner) :
    r (ArcDiagram.rotPerm ι ks k y) = r x ∧ r (ArcDiagram.rotPerm ι ks k x) = r y ∧
      ∀ z ∈ A, ∀ᶠ p in 𝓝 z, p ∈ P.surface \ ⋃₀ P.arcs → F p = r x ∨ F p = r y := by
  obtain ⟨R, R', hR, hR', hsub, hnear, hcov⟩ := P.toHoledDisc.exists_sides hxy hin
    (isOpen_compl_other_arcs A) (subset_compl_other_arcs hA)
  have hsub' := hsub.trans sdiff_subset_of_compl_other_arcs
  obtain ⟨t, ⟨h1, h2, h3, h4⟩, h5, h6⟩ := (hnear.and ((hr x).and (hr y))).exists
  have e1 := hF R hR (subset_union_left.trans hsub') _ h1 _ h3
  have e2 := hF R' hR' (subset_union_right.trans hsub') _ h2 _ h4
  rw [h5.1, h6.2] at e1
  rw [h5.2, h6.1] at e2
  refine ⟨e1.symm, e2, fun z hz => (hcov z hz).mono fun p hp hpG => ?_⟩
  rcases hp hpG.1 with (h | h) | h
  · exact absurd ⟨A, hA, h⟩ hpG.2
  · exact Or.inl ((hF R hR (subset_union_left.trans hsub') _ h _ h1).trans h5.1)
  · exact Or.inr ((hF R' hR' (subset_union_right.trans hsub') _ h _ h4).trans h6.1)

/-- **The values on the sides of a closed arc.** -/
theorem exists_loop_values (hF : ∀ S : Set ℂ, IsPreconnected S → S ⊆ P.surface \ ⋃₀ P.arcs →
      ∀ p ∈ S, ∀ q ∈ S, F p = F q) {B : Set ℂ} (hB : B ∈ P.arcs) (hBc : Jordan.IsJordanCurve B) :
    ∃ r r' : Y, ∀ z ∈ B,
      (∃ᶠ p in 𝓝 z, p ∈ P.surface \ ⋃₀ P.arcs ∧ p ∈ Jordan.inside B ∧ F p = r) ∧
      (∃ᶠ p in 𝓝 z, p ∈ P.surface \ ⋃₀ P.arcs ∧ p ∉ Jordan.inside B ∧ F p = r') ∧
      ∀ᶠ p in 𝓝 z, p ∈ P.surface \ ⋃₀ P.arcs → F p = r ∨ F p = r' := by
  have hBi := subset_inner_of_isJordanCurve hB hBc
  obtain ⟨R, R', hR, hR', hRs, hRs', hcov⟩ := P.toHoledDisc.exists_closed_sides hBc hBi
    (isOpen_compl_other_arcs B) (subset_compl_other_arcs hB)
  have hG : R ⊆ P.surface \ ⋃₀ P.arcs := fun z hz => sdiff_subset_of_compl_other_arcs
    ⟨⟨P.inner_subset_surface (hRs hz).1.1, (hRs hz).1.2⟩, fun h =>
      disjoint_left.1 (Jordan.disjoint_inside B) (hRs hz).2 h⟩
  have hG' : R' ⊆ P.surface \ ⋃₀ P.arcs := fun z hz => sdiff_subset_of_compl_other_arcs
    ⟨⟨P.inner_subset_surface (hRs' hz).1.1, (hRs' hz).1.2⟩, fun h => (hRs' hz).2.1 h⟩
  have hd : ∀ z ∈ Jordan.inside B, z ∉ Jordan.outside B := fun z hz =>
    disjoint_left.1 (Jordan.disjoint_inside_outside B) hz
  have hi : ∀ z ∈ B, ∃ᶠ p in 𝓝 z, p ∈ R := fun z hz => by
    have h1 : z ∈ closure (Jordan.inside B) :=
      frontier_subset_closure (hBc.frontier_inside.symm ▸ hz)
    refine ((mem_closure_iff_frequently.1 h1).and_eventually (hcov z hz)).mono ?_
    rintro p ⟨hp, (h | h) | h⟩
    exacts [absurd h (disjoint_left.1 (Jordan.disjoint_inside B) hp), h,
      absurd (hRs' h).2 (hd p hp)]
  have ho : ∀ z ∈ B, ∃ᶠ p in 𝓝 z, p ∈ R' := fun z hz => by
    have h1 : z ∈ closure (Jordan.outside B) :=
      frontier_subset_closure (hBc.frontier_outside.symm ▸ hz)
    refine ((mem_closure_iff_frequently.1 h1).and_eventually (hcov z hz)).mono ?_
    rintro p ⟨hp, (h | h) | h⟩
    exacts [absurd h hp.1, absurd hp (hd p (hRs h).2), h]
  obtain ⟨z₀, hz₀⟩ := hBc.nonempty
  obtain ⟨a, ha⟩ := (hi z₀ hz₀).exists
  obtain ⟨b, hb⟩ := (ho z₀ hz₀).exists
  refine ⟨F a, F b, fun z hz => ⟨(hi z hz).mono fun p hp =>
      ⟨hG hp, (hRs hp).2, hF R hR hG _ hp _ ha⟩,
    (ho z hz).mono fun p hp => ⟨hG' hp, fun h => hd p h (hRs' hp).2, hF R' hR' hG' _ hp _ hb⟩,
    (hcov z hz).mono fun p hp hpG => ?_⟩⟩
  rcases hp with (h | h) | h
  exacts [absurd ⟨B, hB, h⟩ hpG.2, Or.inl (hF R hR hG _ h _ ha), Or.inr (hF R' hR' hG' _ h _ hb)]

end BarNatan.ArcPicture
