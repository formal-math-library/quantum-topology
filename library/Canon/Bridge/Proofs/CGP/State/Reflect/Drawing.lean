import Canon.Bridge.Proofs.CGP.State.Reflect.TurnedSlice
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.StackedWord
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.SweepBottom

/-!
# Drawings turned over

A drawing that can be turned over is, turned over, a drawing of its diagram turned over. The lowest
slice leaves room for vertical strands at its bottom, and at a height where two slices meet every
point is inside one of the monotone strands, so it shows an end there.

## Main results

* `Canon.Skein.IsTurnable.hasEnds_level`;
* `Canon.Skein.IsDrawing.turned`.
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon.Skein

open RibbonExamples (Space)
open SlicedTangle (Slice Generator IsPath)
open RibbonTangle (IsEnd HasEnds restrict_ribbonSet)

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {P : SpacePicture κ Coupon} {a b c : ℝ}

/-- The part of a part is the part in both regions when each coupon of the first part lies in the
second region or avoids it. -/
lemma RibbonPicture.restrict_restrict_of_coupons {U U' : Set Space}
    (h : ∀ q ∈ (P.restrict U).coupons, (∀ p, q.1 p ∈ U') ∨ ∀ p, q.1 p ∉ U') :
    (P.restrict U).restrict U' = P.restrict (U ∩ U') := by
  refine Prod.ext (Set.ext fun _ ↦ and_assoc) (Set.ext fun q ↦ ⟨?_, ?_⟩)
  · rintro ⟨hq, p', hp'⟩
    obtain ⟨p, hp⟩ := hq.2
    exact ⟨hq.1, p, hp, (h q hq).elim (· p) fun hn ↦ absurd hp' (hn p')⟩
  · rintro ⟨hq, p, hp, hp'⟩
    exact ⟨⟨hq, p, hp⟩, p, hp'⟩

/-- An elementary tangle has vertical strands at its bottom, below its coupon. -/
lemma IsElementary.trim_bottom {g : Generator κ Coupon} (h : IsElementary P a b g) :
    ∃ m ∈ Ioo a b, IsVertical (P.restrict {z | z 1 ∈ Icc a m}) g.src a m ∧
      IsElementary (P.restrict {z | z 1 ∈ Icc m b}) m b g ∧
      ∀ q ∈ P.coupons, ∀ p, q.1 p 1 ∈ Ioc m b := by
  cases g with
  | crossing x y o =>
    obtain ⟨m, hm, h1, h2⟩ := h.trim h.1
    exact ⟨m, hm, h1, h2, fun q hq ↦ absurd (h.1.subset hq) (notMem_empty q)⟩
  | cup x =>
    obtain ⟨m, hm, h1, h2⟩ := h.trim h.1
    exact ⟨m, hm, h1, h2, fun q hq ↦ absurd (h.1.subset hq) (notMem_empty q)⟩
  | cap x =>
    obtain ⟨m, hm, h1, h2⟩ := h.trim h.1
    exact ⟨m, hm, h1, h2, fun q hq ↦ absurd (h.1.subset hq) (notMem_empty q)⟩
  | @coupon s t box =>
    obtain ⟨o, w, k, γ, hw, hk, hao, hob, hQ, hγ, hbot, htop, hs, ht⟩ := h
    obtain ⟨m, ham, hmo⟩ := _root_.exists_between hao
    have hflat : ∀ p : Icc (0 : ℝ × ℝ) 1, flatCoupon o w k p 1 ∈ Icc (o 1) (o 1 + k) := fun p ↦ by
      obtain ⟨⟨-, h0⟩, -, h1⟩ := p.2
      simp at h0 h1
      simp only [flatCoupon, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply]
      constructor <;> simp <;> nlinarith
    have hq : ∀ q ∈ P.coupons, ∀ p, q.1 p 1 ∈ Ioc m b := fun q hq p ↦ by
      rw [hQ] at hq
      obtain rfl : q = _ := hq
      exact ⟨hmo.trans_le (hflat p).1, (hflat p).2.trans hob.le⟩
    have hlow : ∀ i, (Fin.append (fun _ : Fin s.length ↦ a) fun _ : Fin t.length ↦ o 1 + k) i ≤ b :=
      Fin.addCases (fun i ↦ by simp; linarith) fun j ↦ by simp; linarith
    refine ⟨m, ⟨ham, by linarith⟩, ⟨?_, fun i ↦ γ (Fin.castAdd _ i), hγ.restrict _
      (Fin.castAdd t.length) (e' := (Generator.coupon box).src.get) (a := fun _ ↦ a)
      (b := fun _ ↦ m) (fun i ↦ by simp [Generator.src]) (fun i ↦ by simp; linarith)
      (fun i y hy ↦ ?_) (fun i y hy hU ↦ ?_), fun i i' hii y hy ↦
        hs i i' hii y ⟨hy.1, hy.2.trans hmo.le⟩⟩, ?_, hq⟩
    · exact eq_empty_iff_forall_notMem.2 fun q ⟨hqm, p, hp⟩ ↦ (hq q hqm p).1.not_ge hp.2
    · show _ ∈ Icc a m
      rw [hγ.2.1 _ y (by simpa using And.intro hy.1 (hy.2.trans hmo.le))]
      exact hy
    · have hy' : y ∈ Icc a m := by rw [← hγ.2.1 i y hy]; exact hU
      revert hy
      refine Fin.addCases (fun i _ ↦ ⟨i, rfl, hy'⟩) (fun j hy ↦ ?_) i
      simp only [Fin.append_right, mem_Icc] at hy
      linarith [hy.1, hy'.2]
    · refine ⟨o, w, k, γ, hw, hk, hmo, hob, ?_, ?_, hbot, htop,
        fun i i' h y hy ↦ hs i i' h y ⟨ham.le.trans hy.1, hy.2⟩, ht⟩
      · refine Subset.antisymm (fun q hq ↦ hQ.subset hq.1) fun q hq' ↦ ⟨hQ.superset hq', ?_⟩
        exact ⟨⟨0, left_mem_Icc.2 zero_le_one⟩, (hq q (hQ.superset hq') _).1.le,
          (hq q (hQ.superset hq') _).2⟩
      · refine hγ.restrict _ id (fun _ ↦ rfl)
          (a := Fin.append (fun _ ↦ m) fun _ ↦ o 1 + k)
          (b := Fin.append (fun _ ↦ o 1) fun _ ↦ b)
          (Fin.addCases (fun i ↦ by simp; exact ham.le) fun j ↦ by simp) (fun i y hy ↦ ?_)
          fun i y hy hU ↦ ⟨i, rfl, ?_⟩
        · revert hy
          refine Fin.addCases (fun i hy ↦ ?_) (fun j hy ↦ ?_) i <;>
            simp only [Fin.append_left, Fin.append_right, mem_Icc] at hy <;>
            show _ ∈ Icc m b <;> simp only [id_eq]
          · rw [hγ.2.1 _ y (by simpa using And.intro (ham.le.trans hy.1) hy.2)]
            exact ⟨hy.1, by linarith [hy.2]⟩
          · rw [hγ.2.1 _ y (by simpa using And.intro hy.1 hy.2)]
            exact ⟨by linarith [hy.1], hy.2⟩
        · have hy' : y ∈ Icc m b := by rw [← hγ.2.1 i y hy]; exact hU
          revert hy
          refine Fin.addCases (fun i hy ↦ ?_) (fun j hy ↦ ?_) i <;>
            simp only [Fin.append_left, Fin.append_right, mem_Icc] at hy ⊢
          exacts [⟨hy'.1, hy.2⟩, hy]

/-- A slice has vertical strands at its bottom. -/
lemma IsSlice.trim_bottom {x : Slice κ Coupon} (h : IsSlice P x a b) : ∃ m ∈ Ioo a b,
    IsVertical (P.restrict {z | z 1 ∈ Icc a m}) x.src a m ∧ IsSlice P x m b := by
  obtain ⟨p, q, hp, hq, hpq, hz, hl, hm, hr⟩ := h
  obtain ⟨m, hmab, hlow, hhigh, hcp⟩ := hm.trim_bottom
  have hl₁ := hl.restrict_slab (c := a) (d := m) le_rfl hmab.2.le
  have hr₁ := hr.restrict_slab (c := a) (d := m) le_rfl hmab.2.le
  have hl₂ := hl.restrict_slab (c := m) (d := b) hmab.1.le le_rfl
  have hr₂ := hr.restrict_slab (c := m) (d := b) hmab.1.le le_rfl
  rw [RibbonPicture.restrict_restrict_of_coupons fun c hc ↦
    absurd (hl.1.subset hc) (notMem_empty c)] at hl₁ hl₂
  rw [RibbonPicture.restrict_restrict_of_coupons fun c hc ↦
    absurd (hr.1.subset hc) (notMem_empty c)] at hr₁ hr₂
  rw [RibbonPicture.restrict_restrict_of_coupons fun c hc ↦
    .inr fun u (hu : c.1 u 1 ∈ Icc a m) ↦ (hcp c hc u).1.not_ge hu.2] at hlow
  rw [RibbonPicture.restrict_restrict_of_coupons fun c hc ↦
    .inl fun u ↦ show c.1 u 1 ∈ Icc m b from ⟨(hcp c hc u).1.le, (hcp c hc u).2⟩] at hhigh
  refine ⟨m, hmab, ?_, p, q, hp.mono (Icc_subset_Icc_left hmab.1.le),
    hq.mono (Icc_subset_Icc_left hmab.1.le), fun y hy ↦ hpq y ⟨hmab.1.le.trans hy.1, hy.2⟩,
    fun z hz' hy ↦ hz z hz' ⟨hmab.1.le.trans hy.1, hy.2⟩, ?_, ?_, ?_⟩
  · refine (congrArg (IsVertical · _ _ _) (P.restrict_congr fun z hz' ↦ ?_)).mp
      (hl₁.append (hlow.append hr₁ ?_) ?_)
    · simp only [mem_union, mem_inter_iff, mem_ofPred_eq]
      constructor
      · rintro (⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩) <;> exact h
      · intro hy
        have hab : z 1 ∈ Icc a b := ⟨hy.1, hy.2.trans hmab.2.le⟩
        obtain ⟨h1, h2⟩ := hz z hz' hab
        rcases lt_or_gt_of_ne h1 with h' | h'
        · exact .inl ⟨⟨hab, h'⟩, hy⟩
        rcases lt_or_gt_of_ne h2 with h'' | h''
        · exact .inr (.inl ⟨⟨hab, h', h''⟩, hy⟩)
        · exact .inr (.inr ⟨⟨hab, h''⟩, hy⟩)
    · rintro u ⟨⟨-, -, hu⟩, -⟩ v ⟨⟨-, hv⟩, -⟩ he
      rw [← he] at hv
      linarith
    · rintro u ⟨⟨hu1, hu⟩, -⟩ v (⟨⟨-, hv, -⟩, -⟩ | ⟨⟨-, hv⟩, -⟩) he <;> rw [← he] at hv
      · linarith
      · linarith [hpq _ hu1]
  · rw [P.restrict_congr fun z _ ↦ ?_]
    exacts [hl₂, ⟨fun h ↦ ⟨⟨⟨hmab.1.le.trans h.1.1, h.1.2⟩, h.2⟩, h.1⟩, fun h ↦ ⟨h.2, h.1.2⟩⟩]
  · rw [P.restrict_congr fun z _ ↦ ?_]
    exacts [hhigh, ⟨fun h ↦ ⟨⟨⟨hmab.1.le.trans h.1.1, h.1.2⟩, h.2⟩, h.1⟩, fun h ↦ ⟨h.2, h.1.2⟩⟩]
  · rw [P.restrict_congr fun z _ ↦ ?_]
    exacts [hr₂, ⟨fun h ↦ ⟨⟨⟨hmab.1.le.trans h.1.1, h.1.2⟩, h.2⟩, h.1⟩, fun h ↦ ⟨h.2, h.1.2⟩⟩]

/-- A limit of points on finitely many strands is on one that comes arbitrarily close. -/
lemma IsStrands.exists_limit {n : ℕ} {e : Fin n → TangleEnd κ} {lo hi : Fin n → ℝ}
    {Γ : Fin n → ℝ → Space} (h : IsStrands P e lo hi Γ) {S : Set ℝ} (hc : c ∈ closure S)
    {g : ℝ → Space} (hg : ContinuousWithinAt g S c) (hmem : ∀ y ∈ S, g y ∈ P.ribbonSet)
    (hh : ∀ y ∈ S, g y 1 = y) :
    ∃ i, c ∈ Icc (lo i) (hi i) ∧ Γ i c = g c ∧ ∃ y ∈ S, y ∈ Icc (lo i) (hi i) ∧ Γ i y = g y := by
  set T : Fin n → Set ℝ := fun i ↦ {y ∈ S | y ∈ Icc (lo i) (hi i) ∧ Γ i y = g y}
  have hsub : S ⊆ ⋃ i, T i := fun y hy ↦ by
    obtain ⟨i, u, hu, e'⟩ := mem_iUnion.1 (h.2.2.1 ▸ hmem y hy)
    obtain rfl : u = y := by rw [← h.2.1 i u hu, e', hh y hy]
    exact mem_iUnion.2 ⟨i, hy, hu, e'⟩
  obtain ⟨i, hci⟩ := mem_iUnion.1 (closure_iUnion_of_finite (f := T) ▸ closure_mono hsub hc)
  have hcI : c ∈ Icc (lo i) (hi i) :=
    closure_minimal (fun y (hy : y ∈ T i) ↦ hy.2.1) isClosed_Icc hci
  obtain ⟨y, hyS, hyI, hyg⟩ := closure_nonempty_iff.1 ⟨c, hci⟩
  have := mem_closure_iff_nhdsWithin_neBot.1 hci
  refine ⟨i, hcI, tendsto_nhds_unique
    (((h.1 i) c hcI).mono fun u (hu : u ∈ T i) ↦ hu.2.1).tendsto
    ((hg.mono fun u (hu : u ∈ T i) ↦ hu.1).tendsto.congr' ?_), y, hyS, hyI, hyg⟩
  exact eventually_nhdsWithin_of_forall fun u hu ↦ hu.2.2.symm

/-- The strands of an elementary tangle begin below its top. -/
lemma IsElementary.exists_strands {g : Generator κ Coupon} (h : IsElementary P a b g) :
    ∃ (n : ℕ) (e : Fin n → TangleEnd κ) (lo hi : Fin n → ℝ) (γ : Fin n → ℝ → Space),
      IsStrands P e lo hi γ ∧ ∀ i, lo i < b := by
  cases g with
  | crossing x y o =>
    obtain ⟨-, γ, m, hm, hγ, -⟩ := h
    exact ⟨_, _, _, _, _, hγ, fun _ ↦ hm.1.trans hm.2⟩
  | cup x =>
    obtain ⟨-, γ, m, hm, hγ, -⟩ := h
    exact ⟨_, _, _, _, _, hγ, fun _ ↦ hm.2⟩
  | cap x =>
    obtain ⟨-, γ, m, hm, hγ, -⟩ := h
    exact ⟨_, _, _, _, _, hγ, fun _ ↦ hm.1.trans hm.2⟩
  | @coupon s t box =>
    obtain ⟨o, w, k, γ, -, hk, hao, hob, -, hγ, -⟩ := h
    exact ⟨_, _, _, _, _, hγ, Fin.addCases (fun i ↦ by simp; linarith) fun j ↦ by simp; linarith⟩

/-- A point on the top level of a slice is a limit from below. -/
lemma IsSlice.exists_below {x : Slice κ Coupon} (h : IsSlice P x a c) (hac : a < c) {z : Space}
    (hz : z ∈ P.ribbonSet) (hzc : z 1 = c) : ∃ (m : ℝ) (g : ℝ → Space), m < c ∧
      ContinuousOn g (Icc m c) ∧ (∀ y ∈ Icc m c, g y ∈ P.ribbonSet ∧ g y 1 = y) ∧ g c = z := by
  obtain ⟨p, q, -, -, -, havoid, ⟨-, γl, hl, -⟩, hm, ⟨-, γr, hr, -⟩⟩ := h
  have key : ∀ {n : ℕ} {e : Fin n → TangleEnd κ} {lo hi : Fin n → ℝ} {γ : Fin n → ℝ → Space}
      {U : Set Space}, IsStrands (P.restrict U) e lo hi γ → (∀ i, lo i < c) → z ∈ U →
      ∃ (m : ℝ) (g : ℝ → Space), m < c ∧ ContinuousOn g (Icc m c) ∧
        (∀ y ∈ Icc m c, g y ∈ P.ribbonSet ∧ g y 1 = y) ∧ g c = z := by
    intro n e lo hi γ U hγ hlt hzU
    have hz' : z ∈ (P.restrict U).ribbonSet := by rw [restrict_ribbonSet]; exact ⟨hz, hzU⟩
    rw [hγ.2.2.1, mem_iUnion] at hz'
    obtain ⟨i, u, hu, rfl⟩ := hz'
    obtain rfl : u = c := by rw [← hγ.2.1 i u hu, hzc]
    have hsub : Icc (lo i) u ⊆ Icc (lo i) (_ : ℝ) := Icc_subset_Icc_right hu.2
    refine ⟨lo i, γ i, hlt i, (hγ.1 i).mono hsub, fun y hy ↦ ⟨?_, hγ.2.1 i y (hsub hy)⟩, rfl⟩
    have : γ i y ∈ (P.restrict U).ribbonSet :=
      hγ.2.2.1 ▸ mem_iUnion.2 ⟨i, y, hsub hy, rfl⟩
    rw [restrict_ribbonSet] at this
    exact this.1
  have hzI : z 1 ∈ Icc a c := ⟨by linarith, hzc.le⟩
  obtain ⟨h1, h2⟩ := havoid z (.inl hz) hzI
  rcases lt_or_gt_of_ne h1 with h' | h'
  · exact key hl (fun _ ↦ hac) ⟨hzI, h'⟩
  rcases lt_or_gt_of_ne h2 with h'' | h''
  · obtain ⟨n, e, lo, hi, γ, hγ, hlt⟩ := hm.exists_strands
    exact key hγ hlt ⟨hzI, h', h''⟩
  · exact key hr (fun _ ↦ hac) ⟨hzI, h''⟩

/-- In a picture that can be turned, vertical strands above a slice show their ends on the level
where they begin. -/
theorem IsTurnable.hasEnds_level (hP : IsTurnable P) {x : Slice κ Coupon}
    {s : List (TangleEnd κ)} (hx : IsSlice P x a c)
    (hv : IsVertical (P.restrict {z | z 1 ∈ Icc c b}) s c b) (hac : a < c) (hcb : c < b) :
    HasEnds P {z ∈ P.ribbonSet | z 1 = c} s := by
  obtain ⟨n, e, lo, hi, Γ, hΓ, hne⟩ := hP
  obtain ⟨-, δ, hδ, hord⟩ := hv
  have hmem : ∀ k, ∀ y ∈ Icc c b, δ k y ∈ P.ribbonSet ∧ δ k y 1 = y := fun k y hy ↦ by
    have : δ k y ∈ (P.restrict {z | z 1 ∈ Icc c b}).ribbonSet :=
      hδ.2.2.1 ▸ mem_iUnion.2 ⟨k, y, hy, rfl⟩
    rw [restrict_ribbonSet] at this
    exact ⟨this.1, hδ.2.1 k y hy⟩
  have hlevel : ∀ z, z ∈ {z ∈ P.ribbonSet | z 1 = c} ↔ ∃ k, δ k c = z := fun z ↦ by
    refine ⟨fun ⟨hz, hzc⟩ ↦ ?_, ?_⟩
    · have hz' : z ∈ (P.restrict {z | z 1 ∈ Icc c b}).ribbonSet := by
        rw [restrict_ribbonSet]
        exact ⟨hz, show z 1 ∈ Icc c b from ⟨hzc.ge, by linarith⟩⟩
      rw [hδ.2.2.1, mem_iUnion] at hz'
      obtain ⟨k, u, hu, rfl⟩ := hz'
      rw [hδ.2.1 k u hu] at hzc
      exact ⟨k, hzc ▸ rfl⟩
    · rintro ⟨k, rfl⟩
      exact hmem k c (left_mem_Icc.2 hcb.le)
  refine ⟨List.ofFn fun k ↦ (s.get k, δ k c), by simp [List.map_ofFn, Function.comp_def],
    List.pairwise_ofFn.2 fun k k' h ↦ hord k k' h c (left_mem_Icc.2 hcb.le), fun z ↦ ?_,
    fun z hz ↦ hz.1, fun p hp d hd he ↦ ?_⟩
  · rw [hlevel z]
    simp [List.map_ofFn, List.mem_ofFn]
  obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hp
  have hkc : δ k c ∈ P.ribbonSet ∧ δ k c 1 = c := hmem k c (left_mem_Icc.2 hcb.le)
  -- one of the monotone strands runs through the point
  obtain ⟨i, hi', hic⟩ : ∃ i, c ∈ Ioo (lo i) (hi i) ∧ Γ i c = δ k c := by
    obtain ⟨m, g, hmc, hg, hgm, hgc⟩ := hx.exists_below hac hkc.1 hkc.2
    obtain ⟨i, hi₁, hi₂, y, hy, hyI, -⟩ := hΓ.exists_limit (S := Ioo m c)
      (by rw [closure_Ioo hmc.ne]; exact right_mem_Icc.2 hmc.le)
      ((hg c (right_mem_Icc.2 hmc.le)).mono Ioo_subset_Icc_self)
      (fun y hy ↦ (hgm y (Ioo_subset_Icc_self hy)).1) fun y hy ↦ (hgm y (Ioo_subset_Icc_self hy)).2
    obtain ⟨j, hj₁, hj₂, u, hu, huI, -⟩ := hΓ.exists_limit (S := Ioo c b)
      (by rw [closure_Ioo hcb.ne]; exact left_mem_Icc.2 hcb.le)
      ((hδ.1 k c (left_mem_Icc.2 hcb.le)).mono Ioo_subset_Icc_self)
      (fun y hy ↦ (hmem k y (Ioo_subset_Icc_self hy)).1)
      fun y hy ↦ (hmem k y (Ioo_subset_Icc_self hy)).2
    rcases hi₁.2.lt_or_eq with h | h
    · exact ⟨i, ⟨hyI.1.trans_lt hy.2, h⟩, hi₂.trans hgc⟩
    rcases hj₁.1.lt_or_eq with h' | h'
    · exact ⟨j, ⟨h', hu.1.trans_le huI.2⟩, hj₂⟩
    · exact absurd (h.symm.trans h'.symm) (hne i j)
  -- above the level it is that vertical strand
  set v := min (hi i) b
  have hcv : c < v := lt_min hi'.2 hcb
  have hsub : Ioo c v ⊆ Icc (lo i) (hi i) := fun y hy ↦
    ⟨hi'.1.le.trans hy.1.le, hy.2.le.trans (min_le_left _ _)⟩
  have hsub' : Ioo c v ⊆ Icc c b := fun y hy ↦ ⟨hy.1.le, hy.2.le.trans (min_le_right _ _)⟩
  obtain ⟨k', -, hk', y, hy, -, hyk⟩ := hδ.exists_limit (S := Ioo c v) (g := Γ i)
    (by rw [closure_Ioo hcv.ne]; exact left_mem_Icc.2 hcv.le)
    ((hΓ.1 i c (Ioo_subset_Icc_self hi')).mono hsub)
    (fun y hy ↦ by
      rw [restrict_ribbonSet]
      exact ⟨hΓ.2.2.1 ▸ mem_iUnion.2 ⟨i, y, hsub hy, rfl⟩,
        show Γ i y 1 ∈ Icc c b from (hΓ.2.1 i y (hsub hy)).symm ▸ hsub' hy⟩)
    fun y hy ↦ hΓ.2.1 i y (hsub hy)
  obtain rfl : k' = k := by
    by_contra hne'
    rcases lt_or_gt_of_ne hne' with h | h
    · exact (hord _ _ h c (left_mem_Icc.2 hcb.le)).ne (by rw [hk', hic])
    · exact (hord _ _ h c (left_mem_Icc.2 hcb.le)).ne' (by rw [hk', hic])
  have hends : e i = s.get k' := by
    obtain ⟨d', hd', he'⟩ := (hmem k' y (hsub' hy)).1
    have he₁ : d'.framed.proj = δ k' y := he'
    refine IsEnd.unique ((hΓ.2.2.2 d' hd').2 i y
      ⟨hi'.1.trans hy.1, hy.2.trans_le (min_le_left _ _)⟩ (he₁.trans hyk)) ?_
    refine (hδ.2.2.2 d' ⟨hd', ?_⟩).2 k' y ⟨hy.1, hy.2.trans_le (min_le_right _ _)⟩ he₁
    show d'.framed.proj 1 ∈ Icc c b
    rw [he₁, (hmem k' y (hsub' hy)).2]
    exact hsub' hy
  show IsEnd d (s.get k')
  rw [← hends]
  exact (hΓ.2.2.2 d hd).2 i c hi' ((he :).trans hic.symm)

section Turned

variable {r : ℕ} [r.AtLeastTwo]
  {P : SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))}

/-- Ends on a level, turned over. -/
lemma hasEnds_turned {s : List (TangleEnd (UnrolledWeightModule r))}
    (h : HasEnds P {z ∈ P.ribbonSet | z 1 = c} s) :
    HasEnds P.turned {z ∈ P.turned.ribbonSet | z 1 = -c} s.reverse := by
  obtain ⟨l, rfl, hp, hm, -, he⟩ := h
  refine ⟨(l.map fun p ↦ (p.1, -p.2)).reverse, ?_, ?_, fun z ↦ ?_, fun z hz ↦ hz.1,
    fun p hpl d hd e ↦ ?_⟩
  · simp [List.map_reverse, List.map_map, Function.comp_def]
  · rw [List.pairwise_reverse, List.pairwise_map]
    exact hp.imp fun h ↦ by simpa using h
  · simp only [P.ribbonSet_turned, List.map_reverse, List.mem_reverse, List.map_map,
      List.mem_map, comp_apply]
    constructor
    · rintro ⟨⟨u, hu, rfl⟩, hz⟩
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ((hm u).1 ⟨hu, by simpa using hz⟩)
      exact ⟨p, hp, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨h1, h2⟩ := (hm p.2).2 (List.mem_map.2 ⟨p, hp, rfl⟩)
      exact ⟨⟨_, h1, rfl⟩, by simpa using h2⟩
  · obtain ⟨p, hp', rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hpl)
    rw [P.ribbons_turned] at hd
    obtain ⟨d, hd, rfl⟩ := hd
    exact he p hp' d hd (neg_injective (e :))

/-- A word of slices turned over, below a turned word. -/
lemma IsWordPicture.turned (hP : IsTurnable P) :
    ∀ {w : List (Slice (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)))}
      {x : Slice (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))}
      {s t : List (TangleEnd (UnrolledWeightModule r))} {a b B : ℝ}
      {v : List (Slice (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)))},
      IsPath s (x :: w) t → IsWordPicture P (x :: w) s a b → -a < B →
      IsWordPicture P.turned v s.reverse (-a) B →
      IsWordPicture P.turned ((x :: w).reverse.map Slice.turnedOver ++ v) t.reverse (-b) B
  | [], x, s, t, a, b, B, v, hw, ⟨c, hc, hx, hv⟩, haB, hV => by
    have ht : x.tgt = t := hw.2
    have hs : x.src = s := hw.1
    subst ht hs
    have hends := hasEnds_turned (hP.hasEnds_level hx hv hc.1 hc.2)
    have hlow := (show IsVertical _ _ _ _ from hv).turned
    rw [← x.src_turned] at hends hlow
    have hvert : IsVertical (P.turned.restrict {z | z 1 ∈ Icc (-b) (-c)}) x.turnedOver.src
        (-b) (-c) := by
      rw [RibbonPicture.restrict_turned]
      convert hlow using 3
      ext z
      simp [and_comm, le_neg, neg_le]
    refine ⟨-a, ⟨neg_lt_neg (hc.1.trans hc.2), haB⟩,
      hx.turned.extend_below (neg_le_neg hc.2.le) (neg_lt_neg hc.1) hvert hends, ?_⟩
    show IsWordPicture P.turned v x.turnedOver.tgt (-a) B
    rw [x.tgt_turned]
    exact hV
  | y :: w, x, s, t, a, b, B, v, hw, ⟨c, hc, hx, hW⟩, haB, hV => by
    have hs : x.src = s := hw.1
    subst hs
    have hstep : IsWordPicture P.turned (x.turnedOver :: v) x.tgt.reverse (-c) B :=
      ⟨-a, ⟨neg_lt_neg hc.1, haB⟩, hx.turned, by rw [x.tgt_turned]; exact hV⟩
    have := IsWordPicture.turned hP hw.2 hW ((neg_lt_neg hc.1).trans haB) hstep
    rw [List.reverse_cons (a := x), List.map_append, List.append_assoc]
    exact this

/-- **A drawing that can be turned over draws, turned over, the diagram turned over.** -/
theorem IsDrawing.turned {s t : List (TangleEnd (UnrolledWeightModule r))}
    {d : SlicedTangle (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) s t}
    (h : IsDrawing P d) (hP : IsTurnable P) : IsDrawing P.turned d.turned := by
  obtain ⟨hbox, hw, harcs⟩ := h
  have harcs' : P.turned.IsOfArcs :=
    harcs.turnAround.map contDiff_neg.contMDiff neg_injective
  have hbox' : ∀ z ∈ P.turned.points, |z 0| < 1 ∧ |z 1| ≤ 1 ∧ |z 2| < 1 := by
    rw [P.points_turned]
    rintro _ ⟨z, hz, rfl⟩
    simpa using hbox z hz
  obtain ⟨w, hpath⟩ := d
  change IsWordPicture P w s (-1) 1 at hw
  refine ⟨hbox', ?_, harcs'⟩
  have hslab : ∀ {a b : ℝ} {l : List (TangleEnd (UnrolledWeightModule r))},
      IsVertical (P.restrict {z | z 1 ∈ Icc a b}) l a b →
        IsVertical (P.turned.restrict {z | z 1 ∈ Icc (-b) (-a)}) l.reverse (-b) (-a) := by
    intro a b l hv
    rw [RibbonPicture.restrict_turned]
    convert hv.turned using 3
    ext z
    simp [and_comm, le_neg, neg_le]
  cases w with
  | nil =>
    obtain rfl : s = t := hpath
    have := hslab (show IsVertical _ _ _ _ from hw)
    rw [neg_neg] at this
    exact this
  | cons x w =>
    obtain ⟨c, hc, hx, hW⟩ := hw
    obtain ⟨m, hm, hbot, hx'⟩ := hx.trim_bottom
    have hs : x.src = s := hpath.1
    subst hs
    have hV : IsWordPicture P.turned [] x.src.reverse (-m) 1 := by
      have := hslab hbot
      rw [neg_neg] at this
      exact this
    have := IsWordPicture.turned hP (w := w) (x := x) hpath ⟨c, ⟨hm.2, hc.2⟩, hx', hW⟩
      (by linarith [hm.1]) hV
    rw [List.append_nil] at this
    exact this

end Turned

end Canon.Skein

end
