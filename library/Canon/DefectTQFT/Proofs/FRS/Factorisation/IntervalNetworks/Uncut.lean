/-
The spliced layout of the uncut sheet.
-/
import Canon.DefectTQFT.Proofs.FRS.Existence.SplicedNetwork
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Band.FootSegments

/-!
# The layout of the uncut sheet

A layout of a sheet cut along an interval is spliced across the rest to the pieces and segments in
the strip and those at the ends of the interval.  This gives a layout of the uncut sheet, and as
no insertion is new its network needs no charts or drawings beyond those of the cut sheet.

## Main definitions

* `DefectTQFT.FRS.FootSegments.splice`: the splice.

## Main results

* `DefectTQFT.FRS.Layout.Splice.nonempty_newDrawing`: there is nothing new to draw.
-/

open CategoryTheory MonoidalCategory MonObj Set RibbonGraphB
open scoped Manifold ContDiff

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {f : ℝ × ℝ → X.carrier}
  {ε : ℝ} {M N : Mod C A} {U U' : C} {ψ : boundaryFields k M N U} {ψ' : boundaryFields k N M U'}
  {Y : IntervalCut X f ε M N U U' ψ ψ'} {cY : BoundaryCollar Y.sheet.carrier}
  {c : BoundaryCollar X.carrier} {G : Set X.carrier} {b φ₁ : ℝ} {e : ℝ → ℝ}

/-- An arc which runs out along a ray from the radius `a` has its greatest radius at its last
time. -/
theorem _root_.DefectTQFT.Net.IsStar.exists_radius_le {Z : Type*} [TopologicalSpace Z]
    [ChartedSpace (EuclideanHalfSpace 2) Z] {n : ℕ} {G : Set Z} {D : Net.Disc Z}
    {θ : Fin n → ℝ → ℝ} (h : Net.IsStar G D θ) {g : ℝ → Z} {l s : ℝ}
    (hg : ContinuousOn g (uIcc l s)) (hinj : InjOn g (uIcc l s)) {j : Fin n} {a : ℝ}
    (ha : a ∈ Icc 0 D.radius) (hl : g l = D.rayCurve θ j a)
    (hrun : ∀ s' ∈ uIcc l s, ∃ ρ ∈ Icc a D.radius, g s' = D.rayCurve θ j ρ) :
    ∃ ρ ∈ Icc a D.radius, g s = D.rayCurve θ j ρ ∧
      ∀ s' ∈ uIcc l s, ∃ ρ' ∈ Icc a ρ, g s' = D.rayCurve θ j ρ' := by
  set φ : ℝ → ℝ := fun u => dist (D.coord (g u)) D.centre
  have hφ : ∀ u ∈ uIcc l s, φ u ∈ Icc a D.radius ∧ g u = D.rayCurve θ j (φ u) := fun u hu => by
    obtain ⟨ρ, hρ, he⟩ := hrun u hu
    have : φ u = ρ := (congrArg (fun x => dist (D.coord x) D.centre) he).trans
      (h.dist_rayCurve ⟨ha.1.trans hρ.1, hρ.2⟩)
    exact this.symm ▸ ⟨hρ, he⟩
  have hc : ContinuousOn φ (uIcc l s) := continuous_dist.comp_continuousOn
    ((D.continuousOn_coord.comp hg fun u hu => (hφ u hu).2 ▸ (h.rayCurve_mem
      ⟨ha.1.trans (hφ u hu).1.1, (hφ u hu).1.2⟩).2).prodMk continuousOn_const)
  have h0 : φ l = a :=
    (congrArg (fun x => dist (D.coord x) D.centre) hl).trans (h.dist_rayCurve ha)
  refine ⟨φ s, (hφ s right_mem_uIcc).1, (hφ s right_mem_uIcc).2, fun s' hs' =>
    ⟨φ s', ⟨(hφ s' hs').1.1, not_lt.1 fun hlt => ?_⟩, (hφ s' hs').2⟩⟩
  have hsub : uIcc l s' ⊆ uIcc l s := uIcc_subset_uIcc_left hs'
  obtain ⟨u, hu, hue⟩ := intermediate_value_uIcc (hc.mono hsub) (show φ s ∈ uIcc (φ l) (φ s') from
    mem_uIcc_of_le (h0.symm ▸ (hφ s right_mem_uIcc).1.1) hlt.le)
  obtain rfl := hinj (hsub hu) right_mem_uIcc
    ((hφ u (hsub hu)).2.trans (hue ▸ (hφ s right_mem_uIcc).2.symm))
  obtain rfl : u = s' := by
    rcases mem_uIcc.1 hu with h1 | h1 <;> rcases mem_uIcc.1 hs' with h2 | h2 <;>
      linarith [h1.1, h1.2, h2.1, h2.2]
  exact hlt.false

omit [RightRigidCategory C] in
/-- A point of the rest over a thin strip lies in a half-disc with its margin. -/
theorem IntervalCut.mem_capRegion_of_apply_eq (hf : IsIntervalCollar X f ε M N)
    {P : SheetPatch Y.sheet X} (hPs : P.toPart.source = (⋃ b, Y.capRegion 0 b)ᶜ)
    (hP : ∀ x ∉ f '' chord, P.toPart (Y.rest x) = x) {c₀ : ℝ} (hc₀ : c₀ < ε)
    {y : Y.sheet.carrier} (hy : y ∈ P.toPart.source) {z : ℝ × ℝ} (hz : z ∈ unitDisc)
    (hz2 : |z.2| ≤ c₀) (he : P.toPart y = f z) : ∃ b, y ∈ Y.capRegion c₀ b := by
  rw [hPs, ← Y.image_rest_eq hf] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  obtain rfl : x = f z := (hP x hx).symm.trans he
  have hne : z.2 ≠ 0 := fun h => hx ⟨z, ⟨hz, h⟩, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, side b * z.2 < 0 := by
    rcases hne.lt_or_gt with h | h
    exacts [⟨true, by simpa [side] using h⟩, ⟨false, by simpa [side] using h⟩]
  have hmem : -c₀ ≤ side b * z.2 := by
    cases b <;> simp [side] <;> linarith [(abs_le.1 hz2).1, (abs_le.1 hz2).2]
  exact ⟨b, z, ⟨hz, hmem⟩,
    ((Y.overlap _ hx b z ⟨hz, (neg_lt_neg hc₀).trans_le hmem⟩).2 ⟨hb, rfl⟩).symm⟩

omit [RightRigidCategory C] in
/-- Off the half-discs with their margins the patch is defined and avoids a thin strip. -/
theorem IntervalCut.apply_notMem_strip (hf : IsIntervalCollar X f ε M N)
    {P : SheetPatch Y.sheet X} (hPs : P.toPart.source = (⋃ b, Y.capRegion 0 b)ᶜ)
    (hP : ∀ x ∉ f '' chord, P.toPart (Y.rest x) = x) {c₀ φ : ℝ} (hφ : φ ≤ c₀) (hc₀ : c₀ < ε)
    (h0 : 0 ≤ c₀) {y : Y.sheet.carrier} (hy : ∀ b, y ∉ Y.capRegion c₀ b) :
    y ∈ P.toPart.source ∧ P.toPart y ∉ f '' {z ∈ unitDisc | |z.2| ≤ φ} := by
  have hys : y ∈ P.toPart.source := hPs.symm ▸ fun h =>
    let ⟨b, p, hp, e⟩ := mem_iUnion.1 h
    hy b ⟨p, ⟨hp.1, by linarith [hp.2]⟩, e⟩
  refine ⟨hys, fun ⟨z, ⟨hz, hz2⟩, h⟩ => ?_⟩
  obtain ⟨b, hb⟩ := Y.mem_capRegion_of_apply_eq hf hPs hP hc₀ hys hz (hz2.trans hφ) h.symm
  exact hy b hb

omit [RightRigidCategory C] in
/-- Points of the strip with different grid coordinates are different. -/
theorem eq_of_stripPoint_eq (hf : IsIntervalCollar X f ε M N) (hb : 0 < b) (hbε : b ≤ ε)
    {p q : ℝ × ℝ} (hp : p ∈ Icc (10 : ℝ) 30 ×ˢ Icc 0 40) (hq : q ∈ Icc (10 : ℝ) 30 ×ˢ Icc 0 40)
    (h : f (stripPoint b p) = f (stripPoint b q)) : p = q := by
  have hmem : ∀ p ∈ Icc (10 : ℝ) 30 ×ˢ Icc (0 : ℝ) 40, stripPoint b p ∈ discStrip ε := by
    rintro ⟨u, v⟩ ⟨hu, hv⟩
    have h2 : |b * (20 - v) / 40| ≤ b / 2 :=
      abs_le.2 ⟨by nlinarith [hv.1, hv.2], by nlinarith [hv.1, hv.2]⟩
    refine ⟨show ((u - 20) / 25) ^ 2 + (b * (20 - v) / 40) ^ 2 ≤ 1 from ?_,
      h2.trans_lt (by linarith)⟩
    have h3 := sq_le_sq' (show -(1 / 2 : ℝ) ≤ b * (20 - v) / 40 by
      linarith [(abs_le.1 h2).1, hf.width.2]) (show b * (20 - v) / 40 ≤ 1 / 2 by
      linarith [(abs_le.1 h2).2, hf.width.2])
    nlinarith [hu.1, hu.2]
  have h' := hf.injOn (hmem p hp) (hmem q hq) h
  rw [Prod.ext_iff] at h'
  obtain ⟨h1, h2⟩ := h'
  simp only [stripPoint] at h1 h2
  refine Prod.ext (by linarith) (mul_left_cancel₀ hb.ne' (by linarith))

namespace StripPieces

variable (S : StripPieces f c b φ₁ e G)

omit [RightRigidCategory C] in
theorem point_mem_disc (i : Option Bool) : S.point i ∈ (S.disc i).carrier :=
  S.centre i ▸ (S.disc i).openPart_subset_carrier (S.disc i).centrePt_mem_openPart

omit [RightRigidCategory C] in
theorem seg_notMem_boundary (right : Bool) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    S.seg right s ∉ (𝓡∂ 2).boundary X.carrier := fun h => by
  have hi := (S.seg_mem right s hs).2
  rw [← (𝓡∂ 2).compl_boundary] at hi
  exact hi h

omit [RightRigidCategory C] in
/-- The collar moves a segment onto the edge, on its side of the middle. -/
theorem exists_push_seg (right : Bool) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ∃ u ∈ Icc (10 : ℝ) 30, (u < 20 ↔ right = false) ∧
      c.push (S.seg right s) = f (stripPoint b (u, e u)) := by
  obtain ⟨u, hu, h⟩ := (S.push_seg right).subset ⟨s, hs, rfl⟩
  cases right <;> simp at hu
  · exact ⟨u, ⟨by linarith [hu.1], by linarith [hu.2]⟩, iff_of_true (by linarith [hu.2]) rfl,
      h.symm⟩
  · exact ⟨u, ⟨by linarith [hu.1], by linarith [hu.2]⟩,
      iff_of_false (by linarith [hu.1]) Bool.noConfusion, h.symm⟩

omit [RightRigidCategory C] in
/-- The slot towards the middle is neither of those along the boundary line. -/
theorem arm_ne_foot (hf : IsIntervalCollar X f ε M N) (hb : 0 < b) (hbε : b ≤ ε)
    (right upper : Bool) : S.arm right ≠ S.foot right upper := fun h => by
  have h' := eq_of_stripPoint_eq (p := if right then (28, 21) else (11, 19))
    (q := (if right then 30 else 10, if upper then 21 else 19)) hf hb hbε
    (by cases right <;> norm_num) (by cases right <;> cases upper <;> norm_num)
    ((S.push_arm right).symm.trans ((congrArg (fun i => c.push
      ((S.disc (some right)).rayCurve (S.angle _) i ((S.piece (some right)).a i))) h).trans
      (S.push_foot right upper)))
  cases right <;> simp at h'

end StripPieces

namespace FootSegments

variable {L : Layout cY} {P : SheetPatch Y.sheet X} {site : Bool → L.Site} {c₀ : ℝ}
  {S : StripPieces f c b φ₁ e G} (F : FootSegments L P site c₀ S)

/-- The rays at the ends of the segments at the ends of the interval and of those between. -/
def spliceSlot (z : (F.Seg ⊕ Bool) × Bool) : (Σ i, Fin (L.size i)) ⊕ Σ i, Fin (S.size i) :=
  Sum.elim (fun τ => F.slot (τ, z.2)) (fun right => .inr
    (if z.2 then ⟨none, S.mid right⟩ else ⟨some right, S.arm right⟩)) z.1

omit [RightRigidCategory C] in
theorem spliceSlot_injective (hf : IsIntervalCollar X f ε M N) (hb : 0 < b) (hbε : b ≤ ε) :
    Function.Injective F.spliceSlot := by
  have hne : ∀ τ e₁ right (e₂ : Bool), F.slot (τ, e₁) ≠
      .inr (if e₂ then ⟨none, S.mid right⟩ else ⟨some right, S.arm right⟩) := by
    intro τ e₁ right e₂ h
    rcases F.range_slot.subset ⟨(τ, e₁), h⟩ with ⟨r, -, hr⟩ | ⟨r, ⟨⟨q, q'⟩, rfl⟩, hr⟩
    · cases hr
    cases e₂
    · rw [Sum.inr.injEq] at hr
      obtain rfl : q = right := Option.some_injective _ (congrArg Sigma.fst hr)
      have hr' := eq_of_heq (Sigma.mk.inj_iff.1 hr).2
      exact S.arm_ne_foot hf hb hbε q q' hr'.symm
    · exact Option.some_ne_none _ (congrArg Sigma.fst (Sum.inr.inj hr))
  rintro ⟨τ | right, e₁⟩ ⟨τ' | right', e₂⟩ h
  · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (F.slot_injective h)
    rfl
  · exact absurd h (hne τ e₁ right' e₂)
  · exact absurd h.symm (hne τ' e₂ right e₁)
  · have h' := Sum.inr.inj h
    cases e₁ <;> cases e₂ <;> simp at h'
    · obtain ⟨rfl, -⟩ := h'
      rfl
    · rw [S.mid_injective h']

omit [RightRigidCategory C] in
theorem range_spliceSlot (hf : IsIntervalCollar X f ε M N) {r : ℝ → ℝ} (hr : IsLineRadius r)
    {a : ℝ} (hc : IsChordCollar f c r a φ₁) (hφ₁ : φ₁ ∈ Ioo 0 ε) (hb : b ∈ Ioc 0 (φ₁ / 100)) :
    range F.spliceSlot = Sum.inl '' (L.ray '' {z | z.1 ∈ {σ | ∃ e', (L.ray (σ, e')).1 ∈
      range site}} ∩ {r | r.1 ∉ range site}) ∪ range Sum.inr := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨τ | right, e₁⟩, rfl⟩
    · rcases F.range_slot.subset ⟨(τ, e₁), rfl⟩ with ⟨r, hr, hr'⟩ | ⟨r, -, hr'⟩
      exacts [Or.inl ⟨r, hr, hr'⟩, Or.inr ⟨r, hr'⟩]
    · exact Or.inr (mem_range_self _)
  · rintro _ (⟨r', hr', rfl⟩ | ⟨⟨i, j⟩, rfl⟩)
    · obtain ⟨⟨τ, e₁⟩, h⟩ := F.range_slot.ge (Or.inl ⟨r', hr', rfl⟩)
      exact ⟨(.inl τ, e₁), h⟩
    rcases i with _ | right
    · obtain ⟨right, rfl⟩ := ((Fintype.bijective_iff_injective_and_card S.mid).2
        ⟨S.mid_injective, by simp [S.size_middle]⟩).2 j
      exact ⟨(.inr right, true), rfl⟩
    rcases S.eq_foot_or_arm hc hf hr hφ₁ hb right j with ⟨upper, rfl⟩ | rfl
    · obtain ⟨⟨τ, e₁⟩, h⟩ := F.range_slot.ge (Or.inr ⟨_, ⟨(right, upper), rfl⟩, rfl⟩)
      exact ⟨(.inl τ, e₁), h⟩
    · exact ⟨(.inr right, false), rfl⟩

omit [RightRigidCategory C] in
/-- The new segments are injective and disjoint. -/
theorem spliceCurve_injective (hf : IsIntervalCollar X f ε M N) (hb : 0 < b) (hbε : b ≤ ε)
    (he : IsEdgeHeight e) (σ σ' : F.Seg ⊕ Bool) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (s' : ℝ)
    (hs' : s' ∈ Icc (0 : ℝ) 1) (h : Sum.elim F.curve S.seg σ s = Sum.elim F.curve S.seg σ' s') :
    σ = σ' ∧ s = s' := by
  rcases σ with τ | right <;> rcases σ' with τ' | right' <;>
    simp only [Sum.elim_inl, Sum.elim_inr] at h
  · obtain ⟨rfl, h'⟩ := F.injective τ τ' s hs s' hs' h
    exact ⟨rfl, h'⟩
  · exact absurd (h ▸ (F.on_boundary τ s hs).1) (S.seg_notMem_boundary right' hs')
  · exact absurd (h.symm ▸ (F.on_boundary τ' s' hs').1) (S.seg_notMem_boundary right hs)
  · obtain ⟨u, hu1, hu2, h1⟩ := S.exists_push_seg right hs
    obtain ⟨u', hu1', hu2', h1'⟩ := S.exists_push_seg right' hs'
    obtain rfl : u = u' := congrArg Prod.fst (eq_of_stripPoint_eq (p := (u, e u))
      (q := (u', e u')) hf hb hbε
      ⟨hu1, ⟨by linarith [(he.mem u).1], by linarith [(he.mem u).2]⟩⟩
      ⟨hu1', ⟨by linarith [(he.mem u').1], by linarith [(he.mem u').2]⟩⟩
      (h1.symm.trans ((congrArg c.push h).trans h1')))
    obtain rfl : right = right' := by
      have := hu2.symm.trans hu2'
      revert this
      cases right <;> cases right' <;> simp
    exact ⟨rfl, S.seg_injOn right hs hs' h⟩

omit [RightRigidCategory C] in
/-- A segment is in a new disc only along the ray at one of its ends. -/
theorem spliceCurve_tail (n : Option Bool) (σ : F.Seg ⊕ Bool) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hm : Sum.elim F.curve S.seg σ s ∈ (S.disc n).carrier) :
    ∃ e' j, F.spliceSlot (σ, e') = .inr ⟨n, j⟩ ∧
      ∃ ρ ∈ Icc ((S.piece n).a j) (S.disc n).radius,
      Sum.elim F.curve S.seg σ s = (S.disc n).rayCurve (S.angle n) j ρ ∧
      ∀ s' ∈ uIcc (level e') s, ∃ ρ' ∈ Icc ((S.piece n).a j) ρ,
        Sum.elim F.curve S.seg σ s' = (S.disc n).rayCurve (S.angle n) j ρ' := by
  rcases σ with τ | right
  · exact F.tail n τ s hs hm
  rcases n with _ | right'
  · refine ⟨true, S.mid right, rfl, (S.star none).exists_radius_le
      ((S.seg_smooth right).continuousOn.mono ?_) ((S.seg_injOn right).mono ?_)
      (Ioo_subset_Icc_self ⟨((S.piece none).a_mem _).1, ((S.piece none).a_mem _).2⟩)
      (S.seg_one right) ?_⟩ <;>
    simp only [level, if_true, uIcc_of_ge hs.2]
    exacts [Icc_subset_Icc hs.1 le_rfl, Icc_subset_Icc hs.1 le_rfl,
      S.seg_tail_middle right s hs hm]
  · obtain ⟨rfl, h⟩ := S.seg_tail_end right right' s hs hm
    refine ⟨false, S.arm right', rfl, (S.star _).exists_radius_le
      ((S.seg_smooth right').continuousOn.mono ?_) ((S.seg_injOn right').mono ?_)
      (Ioo_subset_Icc_self ⟨((S.piece _).a_mem _).1, ((S.piece _).a_mem _).2⟩)
      (S.seg_zero right') ?_⟩ <;>
    simp only [level, Bool.false_eq_true, if_false, uIcc_of_le hs.1]
    exacts [Icc_subset_Icc le_rfl hs.2, Icc_subset_Icc le_rfl hs.2, h]

omit [RightRigidCategory C] in
/-- What is kept, the new pieces and the segments cover the new set. -/
theorem spliceCurve_cover (hPs : P.toPart.source = (⋃ b, Y.capRegion 0 b)ᶜ)
    (hG : G = P.toPart '' (L.carrier ∩ P.toPart.source) ∪ (𝓡∂ 2).boundary X.carrier ∪
      edgeArc f c b e)
    (hsite : ∀ b', L.point (site b') = Y.sheet.bdryPt (Y.bdryEquiv (Sum.inr b')) ∧
      L.region (site b') = Y.capRegion c₀ b' ∧ (L.disc (site b')).carrier ⊆ Y.capRegion 0 b' ∧
      ∀ j, (L.disc (site b')).rayCurve (L.angle (site b')) j ((L.piece (site b')).a j) ∈
        (𝓡∂ 2).boundary Y.sheet.carrier)
    {y : X.carrier} (hy : y ∈ G) :
    (∃ x ∈ P.toPart.source, P.toPart x = y ∧ ((∃ i ∉ range site, x = L.point i) ∨
      (∃ i ∉ range site, ∃ j, ∃ ρ ∈ Ioo 0 ((L.piece i).a j),
        x = (L.disc i).rayCurve (L.angle i) j ρ) ∨
      ∃ σ ∉ {σ | ∃ e', (L.ray (σ, e')).1 ∈ range site}, ∃ s ∈ Icc (0 : ℝ) 1,
        L.curve σ s = x)) ∨
    (∃ n, y = S.point n) ∨
    (∃ n j, ∃ ρ ∈ Ioo 0 ((S.piece n).a j), y = (S.disc n).rayCurve (S.angle n) j ρ) ∨
    ∃ σ, ∃ s ∈ Icc (0 : ℝ) 1, Sum.elim F.curve S.seg σ s = y := by
  by_cases hyb : y ∈ (𝓡∂ 2).boundary X.carrier
  · rcases F.cover y hyb with
      ⟨x, hx, hxy, h | h | ⟨σ, hσ, h⟩⟩ | ⟨right, h⟩ | ⟨right, h⟩ | ⟨τ, h⟩
    · exact .inl ⟨x, hx, hxy, .inl h⟩
    · exact .inl ⟨x, hx, hxy, .inr (.inl h)⟩
    · exact .inl ⟨x, hx, hxy, .inr (.inr ⟨σ, fun ⟨e', he'⟩ => hσ e' he', h⟩)⟩
    · exact .inr (.inl ⟨_, h⟩)
    · exact .inr (.inr (.inl ⟨_, h⟩))
    · exact .inr (.inr (.inr ⟨.inl τ, h⟩))
  rcases hG.subset hy with (⟨x, ⟨hxL, hxs⟩, rfl⟩ | h) | h
  · have hxn : ∀ b', x ∉ Y.capRegion 0 b' := fun b' h =>
      (hPs.subset hxs) (mem_iUnion.2 ⟨b', h⟩)
    refine .inl ⟨x, hxs, rfl, ?_⟩
    rcases L.cuts.cover x hxL with ⟨i, hi⟩ | ⟨i, j, ρ, hρ, hi⟩ | ⟨σ, s, hs, hσ⟩
    · refine .inl ⟨i, ?_, hi.trans (L.centre i)⟩
      rintro ⟨b', rfl⟩
      exact hxn b' ((hsite b').2.2.1 (hi ▸
        (L.disc _).openPart_subset_carrier (L.disc _).centrePt_mem_openPart))
    · refine .inr (.inl ⟨i, ?_, j, ρ, hρ, hi⟩)
      rintro ⟨b', rfl⟩
      exact hxn b' ((hsite b').2.2.1 (hi ▸ ((L.star _).rayCurve_mem
        ⟨hρ.1.le, hρ.2.le.trans ((L.piece _).a_mem j).2.le⟩).2))
    · refine .inr (.inr ⟨σ, ?_, s, hs, hσ⟩)
      rintro ⟨e', b', hb'⟩
      rcases L.sides σ with h | h
      · exact hyb ((P.boundary_iff x hxs).2 (hσ ▸ (h s hs).1))
      · refine h _ (Layout.level_mem e') ?_
        rw [L.cuts.point σ e']
        generalize L.ray (σ, e') = r at hb'
        obtain ⟨i, j⟩ := r
        subst hb'
        exact (hsite b').2.2.2 j
  · exact absurd h hyb
  · obtain ⟨u, hu, h⟩ := h
    rcases S.covered y ⟨(u, e u), Or.inl ⟨u, hu, rfl⟩, h⟩ with h | h | ⟨right, h⟩
    exacts [.inr (.inl h), .inr (.inr (.inl h)), .inr (.inr (.inr ⟨.inr right, h⟩))]

/-- **The spliced layout of the uncut sheet.** -/
def splice (hf : IsIntervalCollar X f ε M N) (hF : P.Follows cY c)
    (hPs : P.toPart.source = (⋃ b, Y.capRegion 0 b)ᶜ)
    (hP : ∀ x ∉ f '' chord, P.toPart (Y.rest x) = x)
    (hbulk : Function.Surjective P.bulk) {r : ℝ → ℝ} (hr : IsLineRadius r) {a : ℝ}
    (hc : IsChordCollar f c r a φ₁) (hφ₁ : 0 < φ₁) (hc₀ : φ₁ ≤ c₀) (hc₀ε : c₀ < ε)
    (hb : b ∈ Ioc 0 (φ₁ / 100)) (he : IsEdgeHeight e)
    (hG : G = P.toPart '' (L.carrier ∩ P.toPart.source) ∪ (𝓡∂ 2).boundary X.carrier ∪
      edgeArc f c b e)
    (hfaces : ∀ x ∉ G, Nonempty (connectedComponentIn Gᶜ x ≃ₜ ℝ × ℝ))
    (hsite : ∀ b', L.point (site b') = Y.sheet.bdryPt (Y.bdryEquiv (Sum.inr b')) ∧
      L.region (site b') = Y.capRegion c₀ b' ∧ (L.disc (site b')).carrier ⊆ Y.capRegion 0 b' ∧
      ∀ j, (L.disc (site b')).rayCurve (L.angle (site b')) j ((L.piece (site b')).a j) ∈
        (𝓡∂ 2).boundary Y.sheet.carrier)
    (hmarks : ∀ b', L.marks (site b') = ∅)
    (hapart : ∀ i i', i ≠ i' → Disjoint (L.disc i).carrier (L.region i'))
    (harc : edgeArc f c b e ⊆ f '' {z ∈ unitDisc | |z.2| ≤ φ₁ / 8}) :
    Layout.Splice L P c :=
  have hbε : b ≤ ε := by linarith [hb.2]
  have hoff := fun {x} hx => Y.apply_notMem_strip hf hPs hP (y := x)
    (show φ₁ / 8 ≤ c₀ by linarith) hc₀ε (hφ₁.le.trans hc₀) hx
  have hsrc : ∀ {x}, (∀ b', x ∉ Y.capRegion c₀ b') → x ∈ P.toPart.source := fun hx => (hoff hx).1
  have hstrip : ∀ {x}, (∀ b', x ∉ Y.capRegion c₀ b') →
      P.toPart x ∉ f '' {z ∈ unitDisc | |z.2| ≤ φ₁ / 8} := fun hx => (hoff hx).2
  have hold : ∀ i ∉ range site, ∀ x ∈ L.region i ∪ (L.disc i).carrier, ∀ b',
      x ∉ Y.capRegion c₀ b' := fun i hi x hx b' h => by
    rw [← (hsite b').2.1] at h
    have hne : i ≠ site b' := fun h => hi ⟨b', h.symm⟩
    exact hx.elim (fun hx => disjoint_left.1 (L.region_apart _ _ hne) hx h)
      fun hx => disjoint_left.1 (hapart _ _ hne) hx h
  have hkept : ∀ σ ∉ {σ | ∃ e', (L.ray (σ, e')).1 ∈ range site}, ∀ s ∈ Icc (0 : ℝ) 1, ∀ b',
      L.curve σ s ∉ Y.capRegion c₀ b' := fun σ hσ s hs =>
    F.kept_off σ (fun e' he' => hσ ⟨e', he'⟩) s hs
  have hptd : ∀ i, L.point i ∈ (L.disc i).carrier := fun i =>
    L.centre i ▸ (L.disc i).openPart_subset_carrier (L.disc i).centrePt_mem_openPart
  have hnew : ∀ n, S.point n ∈ f '' {z ∈ unitDisc | |z.2| ≤ φ₁ / 8} := fun n =>
    S.region_subset n (S.disc_subset n (S.point_mem_disc n))
  have hbG : (𝓡∂ 2).boundary X.carrier ⊆ G := fun x hx => hG.symm ▸ Or.inl (Or.inr hx)
  have hseg : ∀ right, ∀ s ∈ Icc (0 : ℝ) 1,
      S.seg right s ∈ f '' {z ∈ unitDisc | |z.2| ≤ φ₁ / 8} := fun right s hs =>
    let ⟨u, hu, _, h⟩ := S.exists_push_seg right hs
    harc ⟨u, hu, h.symm⟩
  have htail_old : ∀ i ∉ range site, ∀ σ, ∀ s ∈ Icc (0 : ℝ) 1,
      Sum.elim F.curve S.seg σ s ∈ P.toPart '' (L.disc i).carrier →
      ∃ e' j, F.spliceSlot (σ, e') = .inl ⟨i, j⟩ ∧
        ∃ ρ ∈ Icc ((L.piece i).a j) (L.disc i).radius,
        Sum.elim F.curve S.seg σ s = P.toPart ((L.disc i).rayCurve (L.angle i) j ρ) ∧
        ∀ s' ∈ uIcc (level e') s, ∃ ρ' ∈ Icc ((L.piece i).a j) ρ,
          Sum.elim F.curve S.seg σ s' = P.toPart ((L.disc i).rayCurve (L.angle i) j ρ') := by
    rintro i hi (τ | right) s hs hm
    · exact F.tail_old i hi τ s hs hm
    · obtain ⟨x, hx, h⟩ := hm
      exact absurd (show P.toPart x ∈ _ from h.symm ▸ hseg right s hs)
        (hstrip (hold i hi x (.inr hx)))
  { carrier := G
    dropped := range site
    removed := {σ | ∃ e', (L.ray (σ, e')).1 ∈ range site}
    NewSite := Option Bool
    size := S.size
    point := S.point
    disc := S.disc
    angle := S.angle
    region := S.region
    marks := fun _ => ∅
    piece := S.piece
    NewSeg := F.Seg ⊕ Bool
    fintypeNewSeg := letI := F.fintypeSeg; inferInstance
    curve := Sum.elim F.curve S.seg
    slot := F.spliceSlot
    follows := hF
    boundary_subset := hbG
    faces := hfaces
    dropped_marks := by
      rintro _ ⟨b', rfl⟩
      exact hmarks b'
    disc_subset := fun i hi x hx => hsrc (hold i hi x (.inr hx))
    region_subset := fun i hi x hx => hsrc (hold i hi x (.inl hx))
    mem_iff := fun i hi x hx => by
      have hxs := hsrc (hold i hi x hx)
      rw [hG]
      refine ⟨?_, fun h => Or.inl (Or.inl ⟨x, ⟨h, hxs⟩, rfl⟩)⟩
      rintro ((⟨x', ⟨hx', hxs'⟩, h⟩ | h) | h)
      · exact P.toPart.injOn hxs' hxs h ▸ hx'
      · exact L.boundary_subset ((P.boundary_iff x hxs).1 h)
      · exact absurd (harc h) (hstrip (hold i hi x hx))
    kept_ray := fun σ hσ e' h => hσ ⟨e', h⟩
    kept_subset := fun σ hσ s hs => hsrc (hkept σ hσ s hs)
    kept_mem := fun σ hσ s hs => hG.symm ▸
      Or.inl (Or.inl ⟨_, ⟨(L.curve_mem σ hs).1, hsrc (hkept σ hσ s hs)⟩, rfl⟩)
    centre := S.centre
    injective_point := fun n n' h => by
      by_contra hnn
      exact disjoint_left.1 (S.apart hnn) (S.disc_subset n (S.point_mem_disc n))
        (h ▸ S.disc_subset n' (S.point_mem_disc n'))
    point_ne := fun n i hi h => hstrip (hold i hi _ (.inr (hptd i))) (h ▸ hnew n)
    star := S.star
    region_apart := fun n n' h => S.apart h
    region_apart_old := fun n i hi => disjoint_left.2 fun y hy ⟨x, hx, hxy⟩ =>
      hstrip (hold i hi x (.inl hx)) (hxy ▸ S.region_subset n hy)
    bulk_iff := fun b' => iff_of_true (hbulk b') fun _ => notMem_empty b'
    bulk_unique := fun _ _ _ h => absurd h (notMem_empty _)
    bdry := fun β => by
      obtain ⟨i, hi⟩ := L.bdry (Y.bdryEquiv (Sum.inl β))
      refine Or.inl ⟨i, fun ⟨b', hb'⟩ => ?_, ?_⟩
      · rw [← hb', (hsite b').1] at hi
        exact absurd (Y.bdryEquiv.injective (Y.sheet.bdryPt_injective hi)) (by simp)
      · rw [hi, (Y.bdry_old β).1, hP _ (hf.bdry_notMem β)]
    slot_injective := F.spliceSlot_injective hf hb.1 hbε
    range_slot := F.range_spliceSlot hf hr hc ⟨hφ₁, by linarith⟩ hb
    smooth := Sum.rec F.smooth S.seg_smooth
    regular := Sum.rec F.regular S.seg_regular
    injective := F.spliceCurve_injective hf hb.1 hbε he
    curve_mem := fun σ s hs => by
      refine ⟨?_, ?_, fun i hi h => ?_⟩
      · rcases σ with τ | right
        exacts [hbG (F.on_boundary τ s hs).1, (S.seg_mem right s hs).1]
      · rintro ⟨n, h⟩
        obtain ⟨e', j, -, ρ, hρ, hρe, -⟩ :=
          F.spliceCurve_tail n σ hs (h ▸ S.point_mem_disc n)
        exact (S.star n).rayCurve_ne_centrePt ⟨((S.piece n).a_mem j).1.trans_le hρ.1, hρ.2⟩
          (hρe.symm.trans (h.symm.trans (S.centre n).symm))
      · obtain ⟨e', j, -, ρ, hρ, hρe, -⟩ := htail_old i hi σ s hs ⟨_, hptd i, h.symm⟩
        have hρ' : ρ ∈ Ioc 0 (L.disc i).radius :=
          ⟨((L.piece i).a_mem j).1.trans_le hρ.1, hρ.2⟩
        exact (L.star i).rayCurve_ne_centrePt hρ' ((P.toPart.injOn
          (hsrc (hold i hi _ (.inr ((L.star i).rayCurve_mem (Ioc_subset_Icc_self hρ')).2)))
          (hsrc (hold i hi _ (.inr (hptd i)))) (hρe.symm.trans h)).trans (L.centre i).symm)
    sides := Sum.rec (fun τ => Or.inl (F.on_boundary τ))
      fun right => Or.inr fun s hs => S.seg_notMem_boundary right hs
    kept_apart := fun σ hσ s hs => by
      refine ⟨?_, fun n h =>
        hstrip (hkept σ hσ s hs) (S.region_subset n (S.disc_subset n h))⟩
      rintro (τ | right) s' hs' h
      · obtain ⟨σ₀, hσ₀, m₁, -, n₁, hmap, -⟩ := F.along τ
        obtain ⟨hI, hsrc', hcv⟩ := hmap s' hs'
        exact hσ ((L.cuts.injective σ σ₀ s hs _ hI
          (P.toPart.injOn (hsrc (hkept σ hσ s hs)) hsrc' (h.trans hcv.symm))).1 ▸ hσ₀)
      · exact hstrip (hkept σ hσ s hs) (show P.toPart _ ∈ _ from h.symm ▸ hseg right s' hs')
    curve_point := by
      rintro (τ | right) e'
      · exact F.curve_point τ e'
      · cases e'
        exacts [S.seg_zero right, S.seg_one right]
    velocity := by
      rintro (τ | right) e'
      · exact F.velocity τ e'
      · obtain ⟨⟨t, ht, h⟩, ⟨t', ht', h'⟩⟩ := S.seg_velocity right
        cases e'
        · refine ⟨t, ht, Eq.trans ?_ h⟩
          simp only [outward, level, Bool.false_eq_true, if_false, neg_neg]
          exact one_smul ℝ _
        · refine ⟨t', ht', Eq.trans ?_ h'⟩
          simp only [outward, level, if_true]
          exact neg_one_smul ℝ _
    directed := by
      rintro (τ | right) e'
      · exact F.directed τ e'
      · cases e'
        exacts [(S.out_arm right).1, (S.out_arm right).2]
    colour := by
      rintro (τ | right) h
      exacts [F.colour τ, absurd h (S.seg_notMem_boundary right (left_mem_Icc.2 zero_le_one))]
    cover := fun y hy => F.spliceCurve_cover hPs hG hsite hy
    tail_old := htail_old
    tail := fun n σ _ hs => F.spliceCurve_tail n σ hs }

end FootSegments

omit [RightRigidCategory C] in
/-- Where the patch carries all insertions and the new pieces have no ribbons within, there is a
drawing of the new places. -/
theorem Layout.Splice.nonempty_newDrawing {P : SheetPatch Y.sheet X}
    {L : Layout cY} (T : Layout.Splice L P c) (hbulk : Function.Surjective P.bulk)
    (hin : ∀ n, IsEmpty (T.piece n).part.Inner) (D' : Double X) :
    Nonempty (T.NewDrawing D') :=
  let ⟨N, _⟩ := T.exists_newDrawing (D' := D') (Φ₁ := fun p _ => X.bulkPt p) (O₁ := fun _ => ∅)
    (fun p h => absurd (hbulk p) h) (fun p h => absurd (hbulk p) h)
    (fun p h => absurd (hbulk p) h)
    (fun n p hp => absurd (mem_range.2 (hbulk p)) fun hb => (T.bulk_iff p).1 hb n hp)
    fun n _ r => ((hin n).false r).elim
  ⟨N⟩

end DefectTQFT.FRS

end
