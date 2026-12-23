import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Figure.Basic
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Figure.Discs
import Mathlib.Analysis.Complex.ReImTopology

/-!
# Bands in the domain of a Jordan curve

A band is a disc bounded by its two ends and its two sides.  Finitely many disjoint bands in the
closed domain of a Jordan curve, with their ends on the curve, are carried onto bands of another
by a homeomorphism of the domains that is given on the curve and on the bands.

## Main results

* `Canon.ShadowRow.isPlaneDisc_band`: a band is a disc;
* `Canon.ShadowRow.exists_homeomorph_cell_of_bands`: the extension.
-/

open Set Metric Topology
open Jordan

noncomputable section

namespace Canon.ShadowRow

/-- The points of the rectangle of a band on its four edges. -/
def bandEdge : Set (ℝ × ℝ) :=
  {x | x ∈ bandDomain ∧ (x.1 = 0 ∨ x.1 = 1 ∨ x.2 = -1 ∨ x.2 = 1)}

/-- **A band is a disc**, bounded by its edges. -/
theorem isPlaneDisc_band {r : ℝ × ℝ → ℂ} (hc : ContinuousOn r bandDomain)
    (hi : InjOn r bandDomain) :
    IsPlaneDisc (r '' bandDomain) ∧ frontier (r '' bandDomain) = r '' bandEdge := by
  set K : Set ℂ := Icc 0 1 ×ℂ Icc (-1) 1
  set e : ℂ → ℝ × ℝ := fun z => (z.re, z.im)
  have hK : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  have hconv : Convex ℝ K :=
    ((convex_Icc 0 1).linear_preimage Complex.reLm).inter
      ((convex_Icc (-1) 1).linear_preimage Complex.imLm)
  have hint : (interior K).Nonempty := ⟨⟨1 / 2, 0⟩, by
    rw [Complex.interior_reProdIm, interior_Icc, interior_Icc]
    exact ⟨by norm_num, by norm_num⟩⟩
  have hdisc : IsPlaneDisc K := by
    rw [← cell_frontier_of_convex hconv hK hint]
    exact isPlaneDisc_cell (isJordanCurve_frontier_of_convex hconv hK hint)
  have he : e '' K = bandDomain := by
    ext x
    exact ⟨fun ⟨z, hz, h⟩ => h ▸ hz, fun hx => ⟨⟨x.1, x.2⟩, hx, rfl⟩⟩
  have hfr : e '' frontier K = bandEdge := by
    rw [Complex.frontier_reProdIm, closure_Icc, closure_Icc, frontier_Icc zero_le_one,
      frontier_Icc (by norm_num : (-1 : ℝ) ≤ 1)]
    ext x
    constructor
    · rintro ⟨z, (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩), rfl⟩
      · rcases h₂ with h | h
        · exact ⟨⟨h₁, by simp [e, h]⟩, .inr (.inr (.inl h))⟩
        · exact ⟨⟨h₁, by simp [e, mem_singleton_iff.1 h]⟩, .inr (.inr (.inr h))⟩
      · rcases h₁ with h | h
        · exact ⟨⟨by simp [e, h], h₂⟩, .inl h⟩
        · exact ⟨⟨by simp [e, mem_singleton_iff.1 h], h₂⟩, .inr (.inl h)⟩
    · rintro ⟨⟨h₁, h₂⟩, h | h | h | h⟩
      · exact ⟨⟨x.1, x.2⟩, .inr ⟨.inl h, h₂⟩, rfl⟩
      · exact ⟨⟨x.1, x.2⟩, .inr ⟨.inr h, h₂⟩, rfl⟩
      · exact ⟨⟨x.1, x.2⟩, .inl ⟨h₁, .inl h⟩, rfl⟩
      · exact ⟨⟨x.1, x.2⟩, .inl ⟨h₁, .inr h⟩, rfl⟩
  have hec : Continuous e := Complex.continuous_re.prodMk Complex.continuous_im
  have hei : Function.Injective e := fun z w h =>
    Complex.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  obtain ⟨h₁, h₂⟩ := hdisc.image (f := r ∘ e)
    (hc.comp hec.continuousOn (mapsTo_image e K |>.mono_right he.subset))
    (hi.comp hei.injOn (mapsTo_image e K |>.mono_right he.subset))
  rw [image_comp, he] at h₁
  rw [image_comp, he, image_comp, hfr] at h₂
  exact ⟨h₁, h₂⟩

/-- A side of a band is an arc between its ends. -/
theorem isArc_side {X : Type*} [TopologicalSpace X] {r : ℝ × ℝ → X}
    (hc : ContinuousOn r bandDomain) (hi : InjOn r bandDomain) {a : ℝ}
    (ha : a ∈ Icc (-1 : ℝ) 1) :
    IsArc ((fun s => r (s, a)) '' Icc 0 1) (r (0, a)) (r (1, a)) :=
  IsArc.of_Icc zero_lt_one (hc.comp (Continuous.prodMk_left a).continuousOn fun _ hs => ⟨hs, ha⟩)
    fun _ hs _ ht h => congrArg Prod.fst (hi ⟨hs, ha⟩ ⟨ht, ha⟩ h)

/-- The height of a side of a band. -/
def sideHeight (b : Bool) : ℝ := cond b 1 (-1)

theorem sideHeight_mem (b : Bool) : sideHeight b ∈ Icc (-1 : ℝ) 1 := by
  cases b <;> simp [sideHeight]

variable {B : Type*} [Finite B]

/-- **Bands in a Jordan domain.**  A homeomorphism of two Jordan curves and bands between their
ends, compatible there, extend to a homeomorphism of the closed domains. -/
theorem exists_homeomorph_cell_of_bands {J J' : Set ℂ} (hJ : IsJordanCurve J)
    (hJ' : IsJordanCurve J') {h₀ : ℂ → ℂ} (hc : ContinuousOn h₀ J) (hinj : InjOn h₀ J)
    (himg : h₀ '' J = J') {r r' : B → ℝ × ℝ → ℂ}
    (hr : ∀ e, ContinuousOn (r e) bandDomain ∧ InjOn (r e) bandDomain)
    (hr' : ∀ e, ContinuousOn (r' e) bandDomain ∧ InjOn (r' e) bandDomain)
    (hrd : Pairwise fun e f => Disjoint (r e '' bandDomain) (r f '' bandDomain))
    (hrd' : Pairwise fun e f => Disjoint (r' e '' bandDomain) (r' f '' bandDomain))
    (hin : ∀ e, ∀ x ∈ bandDomain, r e x ∈ cell J ∧ (r e x ∈ J ↔ x.1 = 0 ∨ x.1 = 1))
    (hin' : ∀ e, ∀ x ∈ bandDomain, r' e x ∈ cell J' ∧ (r' e x ∈ J' ↔ x.1 = 0 ∨ x.1 = 1))
    (hend : ∀ e, ∀ x ∈ bandDomain, (x.1 = 0 ∨ x.1 = 1) → h₀ (r e x) = r' e x) :
    ∃ H : ℂ → ℂ, ContinuousOn H (cell J) ∧ InjOn H (cell J) ∧ H '' cell J = cell J' ∧
      EqOn H h₀ J ∧ ∀ e, ∀ x ∈ bandDomain, H (r e x) = r' e x := by
  classical
  have := Fintype.ofFinite B
  let f : B → ℂ → ℂ := fun e => r' e ∘ Function.invFunOn (r e) bandDomain
  have hf : ∀ e, ∀ x ∈ bandDomain, f e (r e x) = r' e x := fun e x hx =>
    congrArg (r' e) ((hr e).2.leftInvOn_invFunOn hx)
  have hfc : ∀ e, ContinuousOn (f e) (r e '' bandDomain) := fun e =>
    (hr' e).1.comp (continuousOn_invFunOn isCompact_bandDomain (hr e).1 (hr e).2)
      fun _ h => Function.invFunOn_mem h
  have hfi : ∀ e, InjOn (f e) (r e '' bandDomain) := by
    rintro e _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ h
    rw [hf e x hx, hf e y hy] at h
    rw [(hr' e).2 hx hy h]
  -- the sides are crosscuts
  let side : (B → ℝ × ℝ → ℂ) → B × Bool → Set ℂ := fun r i =>
    (fun s => r i.1 (s, sideHeight i.2)) '' Icc 0 1
  have hdom : ∀ (b : Bool) {s : ℝ}, s ∈ Icc (0 : ℝ) 1 → (s, sideHeight b) ∈ bandDomain :=
    fun b _ hs => ⟨hs, sideHeight_mem b⟩
  have hsub : ∀ (r : B → ℝ × ℝ → ℂ) (J : Set ℂ),
      (∀ e, ∀ x ∈ bandDomain, r e x ∈ cell J ∧ (r e x ∈ J ↔ x.1 = 0 ∨ x.1 = 1)) → ∀ i : B × Bool,
      side r i ⊆ inside J ∪ {r i.1 (0, sideHeight i.2), r i.1 (1, sideHeight i.2)} := by
    rintro r J hin i _ ⟨s, hs, rfl⟩
    obtain ⟨h₁, h₂⟩ := hin i.1 _ (hdom i.2 hs)
    rcases h₁ with h | h
    · exact .inl h
    · rcases h₂.1 h with h0 | h0 <;> simp only at h0 <;> subst h0
      exacts [.inr (.inl rfl), .inr (.inr rfl)]
  have hsd : ∀ (r : B → ℝ × ℝ → ℂ), (∀ e, InjOn (r e) bandDomain) →
      (Pairwise fun e f => Disjoint (r e '' bandDomain) (r f '' bandDomain)) →
      ∀ i j : B × Bool, i ≠ j → Disjoint (side r i) (side r j) := by
    intro r hi hd i j hij
    refine disjoint_left.2 ?_
    rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, h⟩
    rcases eq_or_ne i.1 j.1 with he | he
    · refine hij (Prod.ext he ?_)
      rw [← he] at h
      have := congrArg Prod.snd (hi i.1 (hdom j.2 ht) (hdom i.2 hs) h)
      revert this
      cases i.2 <;> cases j.2 <;> simp [sideHeight] <;> norm_num
    · exact disjoint_left.1 (hd he) ⟨_, hdom i.2 hs, rfl⟩ ⟨_, hdom j.2 ht, h⟩
  obtain ⟨H₁, hH₁c, hH₁i, hH₁img, hH₁J, hH₁L⟩ := exists_homeomorph_cell_extending_crosscuts
    (Finset.univ : Finset (B × Bool)) hJ hJ' hc hinj himg (side r) (side r')
    (fun i => r i.1 (0, sideHeight i.2)) (fun i => r i.1 (1, sideHeight i.2))
    (fun i _ => isArc_side (hr i.1).1 (hr i.1).2 (sideHeight_mem i.2))
    (fun i _ => hsub r J hin i)
    (fun i _ => (hin i.1 _ (hdom i.2 (left_mem_Icc.2 zero_le_one))).2.2 (.inl rfl))
    (fun i _ => (hin i.1 _ (hdom i.2 (right_mem_Icc.2 zero_le_one))).2.2 (.inr rfl))
    (fun i _ j _ hij => hsd r (fun e => (hr e).2) hrd i j hij)
    (fun i _ => by
      rw [hend i.1 _ (hdom i.2 (left_mem_Icc.2 zero_le_one)) (.inl rfl),
        hend i.1 _ (hdom i.2 (right_mem_Icc.2 zero_le_one)) (.inr rfl)]
      exact isArc_side (hr' i.1).1 (hr' i.1).2 (sideHeight_mem i.2))
    (fun i _ => by
      rw [hend i.1 _ (hdom i.2 (left_mem_Icc.2 zero_le_one)) (.inl rfl),
        hend i.1 _ (hdom i.2 (right_mem_Icc.2 zero_le_one)) (.inr rfl)]
      exact hsub r' J' hin' i)
    (fun i _ j _ hij => hsd r' (fun e => (hr' e).2) hrd' i j hij) (fun i => f i.1)
    (fun i _ => by
      have hm : side r i ⊆ r i.1 '' bandDomain := by
        rintro _ ⟨s, hs, rfl⟩
        exact ⟨_, hdom i.2 hs, rfl⟩
      refine ⟨(hfc i.1).mono hm, (hfi i.1).mono hm, ?_, ?_, ?_⟩
      · rw [← image_comp]
        exact image_congr fun s hs => hf i.1 _ (hdom i.2 hs)
      · rw [hf _ _ (hdom i.2 (left_mem_Icc.2 zero_le_one)),
          hend i.1 _ (hdom i.2 (left_mem_Icc.2 zero_le_one)) (.inl rfl)]
      · rw [hf _ _ (hdom i.2 (right_mem_Icc.2 zero_le_one)),
          hend i.1 _ (hdom i.2 (right_mem_Icc.2 zero_le_one)) (.inr rfl)])
  -- on the edges of a band it is already right
  have hedge : ∀ e, ∀ x ∈ bandEdge, H₁ (r e x) = r' e x := by
    intro e x hx
    obtain ⟨hx', h | h | h | h⟩ := hx
    · rw [hH₁J ((hin e x hx').2.2 (.inl h)), hend e x hx' (.inl h)]
    · rw [hH₁J ((hin e x hx').2.2 (.inr h)), hend e x hx' (.inr h)]
    · rw [hH₁L (e, false) (Finset.mem_univ _) ⟨x.1, hx'.1, by simp [sideHeight, ← h]⟩]
      exact hf e x hx'
    · rw [hH₁L (e, true) (Finset.mem_univ _) ⟨x.1, hx'.1, by simp [sideHeight, ← h]⟩]
      exact hf e x hx'
  have hcellb : ∀ e, r e '' bandDomain ⊆ cell J := fun e =>
    image_subset_iff.2 fun x hx => (hin e x hx).1
  have hband : ∀ e, H₁ '' (r e '' bandDomain) = r' e '' bandDomain := fun e => by
    obtain ⟨hd, hfr⟩ := isPlaneDisc_band (hr e).1 (hr e).2
    obtain ⟨hd', hfr'⟩ := isPlaneDisc_band (hr' e).1 (hr' e).2
    obtain ⟨hD, hDf⟩ := hd.image (hH₁c.mono (hcellb e)) (hH₁i.mono (hcellb e))
    rw [← hD.cell_frontier, ← hd'.cell_frontier, hDf, hfr, hfr', ← image_comp]
    exact congrArg cell (image_congr fun x hx => hedge e x hx)
  let H : ℂ → ℂ := fun z =>
    if h : ∃ e, z ∈ r e '' bandDomain then f h.choose z else H₁ z
  have hHb : ∀ e, ∀ z ∈ r e '' bandDomain, H z = f e z := fun e z hz => by
    have h : ∃ e, z ∈ r e '' bandDomain := ⟨e, hz⟩
    simp only [H, dif_pos h]
    congr 1
    by_contra hne
    exact disjoint_left.1 (hrd hne) h.choose_spec hz
  have hHn : ∀ z, (∀ e, z ∉ r e '' bandDomain) → H z = H₁ z := fun z hz => by
    simp only [H, dif_neg (not_exists.2 hz)]
  set N : Set ℂ := closure (cell J \ ⋃ e, r e '' bandDomain)
  have hN : EqOn H H₁ N := fun z hz => by
    by_cases h : ∃ e, z ∈ r e '' bandDomain
    · obtain ⟨e, hze⟩ := h
      have hfr : z ∈ frontier (r e '' bandDomain) := by
        refine ⟨subset_closure hze, fun hint => ?_⟩
        obtain ⟨w, hw, hw'⟩ := mem_closure_iff.1 hz _ isOpen_interior hint
        exact hw'.2 (mem_iUnion.2 ⟨e, interior_subset hw⟩)
      rw [(isPlaneDisc_band (hr e).1 (hr e).2).2] at hfr
      obtain ⟨x, hx, rfl⟩ := hfr
      rw [hHb e _ hze, hf e x hx.1, hedge e x hx]
    · exact hHn z (not_exists.1 h)
  have hNJ : N ⊆ cell J := closure_minimal sdiff_subset hJ.isCompact_cell.isClosed
  have hcover : cell J = ⋃ o : Option B, o.elim N fun e => r e '' bandDomain := by
    refine Subset.antisymm (fun z hz => ?_) (iUnion_subset fun o => ?_)
    · by_cases h : z ∈ ⋃ e, r e '' bandDomain
      · obtain ⟨e, he⟩ := mem_iUnion.1 h
        exact mem_iUnion.2 ⟨some e, he⟩
      · exact mem_iUnion.2 ⟨none, subset_closure ⟨hz, h⟩⟩
    · cases o
      exacts [hNJ, hcellb _]
  have hHc : ContinuousOn H (cell J) := by
    rw [hcover]
    refine (locallyFinite_of_finite _).continuousOn_iUnion (fun o => ?_) fun o => ?_
    · cases o
      exacts [isClosed_closure, (isCompact_bandDomain.image_of_continuousOn (hr _).1).isClosed]
    · cases o with
      | none => exact (hH₁c.mono hNJ).congr hN
      | some e => exact (hfc e).congr fun z hz => hHb e z hz
  have hsame : ∀ e, H '' (r e '' bandDomain) = H₁ '' (r e '' bandDomain) := fun e => by
    rw [hband e, ← image_comp]
    exact image_congr fun x hx => (hHb e _ ⟨x, hx, rfl⟩).trans (hf e x hx)
  have hkey : ∀ z ∈ cell J, ∃ w ∈ cell J, H z = H₁ w ∧ ∀ e, z ∈ r e '' bandDomain ↔
      w ∈ r e '' bandDomain := by
    intro z hz
    by_cases h : ∃ e, z ∈ r e '' bandDomain
    · obtain ⟨e, he⟩ := h
      obtain ⟨w, hw, hwz⟩ := (hsame e).subset ⟨z, he, rfl⟩
      refine ⟨w, hcellb e hw, hwz.symm, fun e' => ?_⟩
      rcases eq_or_ne e' e with rfl | hne
      · exact iff_of_true he hw
      · exact iff_of_false (fun h => disjoint_left.1 (hrd hne) h he)
          fun h => disjoint_left.1 (hrd hne) h hw
    · exact ⟨z, hz, hHn z (not_exists.1 h), fun _ => Iff.rfl⟩
  refine ⟨H, hHc, fun z hz z' hz' h => ?_, ?_, fun z hz => ?_,
    fun e x hx => (hHb e _ ⟨x, hx, rfl⟩).trans (hf e x hx)⟩
  · obtain ⟨w, hw, he, hb⟩ := hkey z hz
    obtain ⟨w', hw', he', hb'⟩ := hkey z' hz'
    have hww : w = w' := hH₁i hw hw' (he.symm.trans (h.trans he'))
    subst hww
    by_cases hz1 : ∃ e, z ∈ r e '' bandDomain
    · obtain ⟨e, hze⟩ := hz1
      have hze' : z' ∈ r e '' bandDomain := (hb' e).2 ((hb e).1 hze)
      rw [hHb e z hze, hHb e z' hze'] at h
      exact hfi e hze hze' h
    · have hz1' : ∀ e, z' ∉ r e '' bandDomain := fun e h1 =>
        hz1 ⟨e, (hb e).2 ((hb' e).1 h1)⟩
      rw [hHn z (not_exists.1 hz1), hHn z' hz1'] at h
      exact hH₁i hz hz' h
  · refine Subset.antisymm ?_ fun y hy => ?_
    · rintro _ ⟨z, hz, rfl⟩
      obtain ⟨w, hw, he, -⟩ := hkey z hz
      rw [he, ← hH₁img]
      exact mem_image_of_mem _ hw
    · obtain ⟨z, hz, rfl⟩ := hH₁img.symm.subset hy
      by_cases h : ∃ e, z ∈ r e '' bandDomain
      · obtain ⟨e, he⟩ := h
        obtain ⟨w, hw, hwz⟩ := (hsame e).symm.subset ⟨z, he, rfl⟩
        exact ⟨w, hcellb e hw, hwz⟩
      · exact ⟨z, hz, hHn z (not_exists.1 h)⟩
  · by_cases h : ∃ e, z ∈ r e '' bandDomain
    · obtain ⟨e, he⟩ := h
      obtain ⟨x, hx, rfl⟩ := he
      rw [hHb e _ ⟨x, hx, rfl⟩, hf e x hx, hend e x hx ((hin e x hx).2.1 hz)]
    · rw [hHn z (not_exists.1 h), hH₁J hz]

end Canon.ShadowRow

end
