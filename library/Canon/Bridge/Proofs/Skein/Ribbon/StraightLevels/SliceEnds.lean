import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.DrawingTrim
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.GluedStrands

/-!
# The ends of slices

A slice has a middle interval of heights that contains its event: slabs below and above it show
vertical strands with the ends of the slice, and every interval around it shows the slice. So a
word shows vertical strands just above the bottom. Vertical strands on both sides of a level run
through it as continuous graphs in one order.

## Main results

* `RibbonSkein.OtherBridge.exists_middle`, `RibbonSkein.OtherBridge.exists_bottom_vertical`.
* `RibbonSkein.OtherBridge.exists_joined`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology

namespace RibbonSkein.OtherBridge

open Canon (TangleEnd SlicedTangle)
open Canon.Skein (RibbonPicture RibbonPoint SpacePicture IsFramedLeft IsStrands IsVertical
  IsElementary IsSlice IsWordPicture eq_of_range_eq)
open Canon.Skein.RibbonTangle (restrict_ribbonSet IsEnd)

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {P : SpacePicture κ Coupon} {a b : ℝ}

/-- Some of the strands, ordered and alone in a slab, are vertical strands there. -/
theorem isVertical_inter_slab {U : Set (EuclideanSpace ℝ (Fin 3))} {n : ℕ} {e : Fin n → TangleEnd κ}
    {lo hi : Fin n → ℝ}
    {γ : Fin n → ℝ → (EuclideanSpace ℝ (Fin 3))} (hγ : IsStrands (P.restrict U) e lo hi γ) {c d : ℝ}
    (hnone : ∀ q ∈ (P.restrict U).coupons, ∀ p, q.1 p 1 ∉ Icc c d)
    {s : List (TangleEnd κ)} (g : Fin s.length → Fin n) (hget : ∀ j, s.get j = e (g j))
    (hrange : ∀ j, lo (g j) ≤ c ∧ d ≤ hi (g j))
    (hrest : ∀ i, i ∉ range g → hi i < c ∨ d < lo i)
    (hord : ∀ j j', j < j' → ∀ y ∈ Icc c d, γ (g j) y 0 < γ (g j') y 0) :
    IsVertical (P.restrict (U ∩ {z | z 1 ∈ Icc c d})) s c d := by
  have hU : ∀ i, ∀ y ∈ Icc (lo i) (hi i), γ i y ∈ U ∧ γ i y 1 = y := fun i y hy => by
    obtain ⟨r, hr, e⟩ : γ i y ∈ (P.restrict U).ribbonSet :=
      hγ.2.2.1.superset (mem_iUnion.2 ⟨i, y, hy, rfl⟩)
    exact ⟨e ▸ hr.2, hγ.2.1 i y hy⟩
  have h := hγ.restrict (U ∩ {z | z 1 ∈ Icc c d}) g hget (a := fun _ => c) (b := fun _ => d) hrange
    (fun j y hy => by
      obtain ⟨h1, h2⟩ := hU (g j) y ⟨(hrange j).1.trans hy.1, hy.2.trans (hrange j).2⟩
      exact ⟨h1, show γ (g j) y 1 ∈ Icc c d from h2.symm ▸ hy⟩)
    fun i y hy hin => by
      have hy' : y ∈ Icc c d := (hU i y hy).2 ▸ (hin.2 : γ i y 1 ∈ Icc c d)
      by_cases hr : i ∈ range g
      · obtain ⟨j, rfl⟩ := hr
        exact ⟨j, rfl, hy'⟩
      · rcases hrest i hr with h | h <;> linarith [hy.1, hy.2, hy'.1, hy'.2]
  rw [RibbonPicture.restrict_restrict P inter_subset_left] at h
  refine ⟨eq_empty_of_forall_notMem ?_, _, h, hord⟩
  rintro q ⟨hq, p, hp, hpy⟩
  exact hnone q ⟨hq, p, hp⟩ p hpy

/-- An elementary tangle has a middle interval of heights: below and above it there are vertical
strands, and around it the tangle. -/
theorem exists_elementary_middle {U : Set (EuclideanSpace ℝ (Fin 3))} {g : SlicedTangle.Generator κ
    Coupon}
    (h : IsElementary (P.restrict U) a b g) :
    ∃ m₁ m₂, a < m₁ ∧ m₁ ≤ m₂ ∧ m₂ < b ∧
      ∀ a' b', a ≤ a' → a' < m₁ → m₂ < b' → b' ≤ b →
        IsVertical (P.restrict (U ∩ {z | z 1 ∈ Icc a a'})) g.src a a' ∧
        IsElementary (P.restrict (U ∩ {z | z 1 ∈ Icc a' b'})) a' b' g ∧
        IsVertical (P.restrict (U ∩ {z | z 1 ∈ Icc b' b})) g.tgt b' b := by
  have hres : ∀ {n : ℕ} {e : Fin n → TangleEnd κ} {lo hi : Fin n → ℝ} {γ : Fin n → ℝ →
      (EuclideanSpace ℝ (Fin 3))},
      IsStrands (P.restrict U) e lo hi γ → ∀ (lo' hi' : Fin n → ℝ) (a' b' : ℝ),
      (∀ i, lo i ≤ lo' i ∧ hi' i ≤ hi i) → (∀ i, a' ≤ lo' i ∧ hi' i ≤ b') →
      (∀ i, ∀ y ∈ Icc (lo i) (hi i), y ∈ Icc a' b' → y ∈ Icc (lo' i) (hi' i)) →
      IsStrands (P.restrict (U ∩ {z | z 1 ∈ Icc a' b'})) e lo' hi' γ := by
    intro n e lo hi γ hγ lo' hi' a' b' h1 h2 h3
    have hU : ∀ i, ∀ y ∈ Icc (lo i) (hi i), γ i y ∈ U ∧ γ i y 1 = y := fun i y hy => by
      obtain ⟨r, hr, e⟩ : γ i y ∈ (P.restrict U).ribbonSet :=
        hγ.2.2.1.superset (mem_iUnion.2 ⟨i, y, hy, rfl⟩)
      exact ⟨e ▸ hr.2, hγ.2.1 i y hy⟩
    have h := hγ.restrict (U ∩ {z | z 1 ∈ Icc a' b'}) id (fun _ => rfl) h1
      (fun j y hy => by
        obtain ⟨k1, k2⟩ := hU j y ⟨(h1 j).1.trans hy.1, hy.2.trans (h1 j).2⟩
        exact ⟨k1, show γ j y 1 ∈ Icc a' b' from
          k2.symm ▸ ⟨(h2 j).1.trans hy.1, hy.2.trans (h2 j).2⟩⟩)
      fun i y hy hin => ⟨i, rfl, h3 i y hy ((hU i y hy).2 ▸ (hin.2 : γ i y 1 ∈ Icc a' b'))⟩
    rwa [RibbonPicture.restrict_restrict P inter_subset_left] at h
  have hfree : ∀ {q}, (P.restrict U).coupons = ∅ → q ∈ (P.restrict U).coupons → False :=
    fun hQ hq => (hQ.subset hq :)
  have hempty : (P.restrict U).coupons = ∅ → ∀ c d,
      (P.restrict (U ∩ {z | z 1 ∈ Icc c d})).coupons = ∅ := fun hQ c d =>
    eq_empty_of_forall_notMem fun q ⟨hq, p, hp⟩ => hfree hQ ⟨hq, p, hp.1⟩
  cases g with
  | crossing x y o =>
    obtain ⟨hQ, γ, m, hm, hγ, hlo, hhi, heq, hdepth⟩ := h
    refine ⟨m, m, hm.1, le_rfl, hm.2, fun a' b' ha ha' hb' hb => ⟨?_, ?_, ?_⟩⟩
    · exact isVertical_inter_slab hγ (fun q hq => (hfree hQ hq).elim)
        (s := (SlicedTangle.Generator.crossing (Coupon := Coupon) x y o).src) (fun j => j)
        (Fin.forall_fin_two.2 ⟨rfl, rfl⟩) (fun _ => ⟨le_rfl, by linarith⟩)
        (fun i hi => absurd ⟨i, rfl⟩ hi) (Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2
          ⟨fun h => absurd h (lt_irrefl _), fun _ t ht => hlo t ⟨ht.1, ht.2.trans_lt ha'⟩⟩,
          Fin.forall_fin_two.2 ⟨fun h => absurd h (not_lt.2 (Fin.zero_le _)),
            fun h => absurd h (lt_irrefl _)⟩⟩)
    · exact ⟨hempty hQ _ _, γ, m, ⟨ha', hb'⟩,
        hres hγ _ _ a' b' (fun _ => ⟨ha, hb⟩) (fun _ => ⟨le_rfl, le_rfl⟩) (fun _ _ _ h => h),
        fun t ht => hlo t ⟨ha.trans ht.1, ht.2⟩, fun t ht => hhi t ⟨ht.1, ht.2.trans hb⟩, heq,
        hdepth⟩
    · exact isVertical_inter_slab hγ (fun q hq => (hfree hQ hq).elim)
        (s := (SlicedTangle.Generator.crossing (Coupon := Coupon) x y o).tgt)
        (fun j => Fin.rev j)
        (Fin.forall_fin_two.2 ⟨rfl, rfl⟩) (fun _ => ⟨by linarith, le_rfl⟩)
        (fun i hi => absurd ⟨i.rev, Fin.rev_rev i⟩ hi) (Fin.forall_fin_two.2
          ⟨Fin.forall_fin_two.2 ⟨fun h => absurd h (lt_irrefl _),
            fun _ t ht => hhi t ⟨hb'.trans_le ht.1, ht.2⟩⟩,
          Fin.forall_fin_two.2 ⟨fun h => absurd h (not_lt.2 (Fin.zero_le _)),
            fun h => absurd h (lt_irrefl _)⟩⟩)
  | cup x =>
    obtain ⟨hQ, γ, m, hm, hγ, heq, hlt⟩ := h
    refine ⟨m, m, hm.1, le_rfl, hm.2, fun a' b' ha ha' hb' hb => ⟨?_, ?_, ?_⟩⟩
    · exact isVertical_inter_slab hγ (fun q hq => (hfree hQ hq).elim)
        (s := (SlicedTangle.Generator.cup (Coupon := Coupon) x).src) Fin.elim0
        (fun j => j.elim0) (fun j => j.elim0) (fun _ _ => Or.inr ha') (fun j => j.elim0)
    · exact ⟨hempty hQ _ _, γ, m, ⟨ha', hb'⟩,
        hres hγ _ _ a' b' (fun _ => ⟨le_rfl, hb⟩) (fun _ => ⟨ha'.le, le_rfl⟩)
          (fun _ _ h h' => ⟨h.1, h'.2⟩), heq, fun t ht => hlt t ⟨ht.1, ht.2.trans hb⟩⟩
    · exact isVertical_inter_slab hγ (fun q hq => (hfree hQ hq).elim)
        (s := (SlicedTangle.Generator.cup (Coupon := Coupon) x).tgt) (fun j => j)
        (Fin.forall_fin_two.2 ⟨rfl, rfl⟩) (fun _ => ⟨hb'.le, le_rfl⟩)
        (fun i hi => absurd ⟨i, rfl⟩ hi) (Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2
          ⟨fun h => absurd h (lt_irrefl _), fun _ t ht => hlt t ⟨hb'.trans_le ht.1, ht.2⟩⟩,
          Fin.forall_fin_two.2 ⟨fun h => absurd h (not_lt.2 (Fin.zero_le _)),
            fun h => absurd h (lt_irrefl _)⟩⟩)
  | cap x =>
    obtain ⟨hQ, γ, m, hm, hγ, heq, hlt⟩ := h
    refine ⟨m, m, hm.1, le_rfl, hm.2, fun a' b' ha ha' hb' hb => ⟨?_, ?_, ?_⟩⟩
    · exact isVertical_inter_slab hγ (fun q hq => (hfree hQ hq).elim)
        (s := (SlicedTangle.Generator.cap (Coupon := Coupon) x).src) (fun j => j)
        (Fin.forall_fin_two.2 ⟨rfl, rfl⟩) (fun _ => ⟨le_rfl, ha'.le⟩)
        (fun i hi => absurd ⟨i, rfl⟩ hi) (Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2
          ⟨fun h => absurd h (lt_irrefl _), fun _ t ht => hlt t ⟨ht.1, ht.2.trans_lt ha'⟩⟩,
          Fin.forall_fin_two.2 ⟨fun h => absurd h (not_lt.2 (Fin.zero_le _)),
            fun h => absurd h (lt_irrefl _)⟩⟩)
    · exact ⟨hempty hQ _ _, γ, m, ⟨ha', hb'⟩,
        hres hγ _ _ a' b' (fun _ => ⟨ha, le_rfl⟩) (fun _ => ⟨le_rfl, hb'.le⟩)
          (fun _ _ h h' => ⟨h'.1, h.2⟩), heq, fun t ht => hlt t ⟨ha.trans ht.1, ht.2⟩⟩
    · exact isVertical_inter_slab hγ (fun q hq => (hfree hQ hq).elim)
        (s := (SlicedTangle.Generator.cap (Coupon := Coupon) x).tgt) Fin.elim0
        (fun j => j.elim0) (fun j => j.elim0) (fun _ _ => Or.inl hb') (fun j => j.elim0)
  | @coupon s t box =>
    obtain ⟨c, r, k, γ, hr, hk, hac, hcb, hQ, hγ, hsp, htp, hsord, htord⟩ := h
    have hrange : ∀ q ∈ (P.restrict U).coupons, ∀ p,
        q.1 p 1 ∈ Icc (c 1) (c 1 + k) := fun q hq p => by
      rw [hQ] at hq
      obtain rfl := hq
      obtain ⟨⟨-, h1⟩, -, h2⟩ := p.2
      simp only [Prod.snd_zero, Prod.snd_one] at h1 h2
      simp [Canon.Skein.flatCoupon]
      constructor <;> nlinarith [mul_nonneg hk.le h1, mul_le_mul_of_nonneg_left h2 hk.le]
    refine ⟨c 1, c 1 + k, hac, by linarith, hcb, fun a' b' ha ha' hb' hb => ⟨?_, ?_, ?_⟩⟩
    · exact isVertical_inter_slab hγ
        (fun q hq p hp => by linarith [hp.2, (hrange q hq p).1])
        (s := (SlicedTangle.Generator.coupon box).src) (Fin.castAdd t.length)
        (fun j => (Fin.append_left _ _ j).symm) (fun j => ⟨(Fin.append_left (fun _ => a) _ j).le,
          ha'.le.trans (Fin.append_left (fun _ => c 1) _ j).ge⟩)
        (Fin.addCases (fun i hi => absurd ⟨i, rfl⟩ hi)
          fun i _ => Or.inr (by simp; linarith))
        fun j j' hj y hy => hsord j j' hj y ⟨hy.1, hy.2.trans ha'.le⟩
    · refine ⟨c, r, k, γ, hr, hk, ha', hb', ?_, hres hγ _ _ a' b' ?_ ?_ ?_, hsp, htp,
        fun i i' hii y hy => hsord i i' hii y ⟨ha.trans hy.1, hy.2⟩,
        fun j j' hjj y hy => htord j j' hjj y ⟨hy.1, hy.2.trans hb⟩⟩
      · refine Subset.antisymm (fun q hq => ?_) (singleton_subset_iff.2 ?_)
        · exact hQ.subset ⟨hq.1, hq.2.imp fun p hp => hp.1⟩
        · obtain ⟨hq, p, hp⟩ := hQ.superset (mem_singleton _)
          have := hrange _ ⟨hq, p, hp⟩ p
          exact ⟨hq, p, hp, ha'.le.trans this.1, this.2.trans hb'.le⟩
      · exact Fin.addCases (fun i => by simp [ha]) fun i => by simp [hb]
      · exact Fin.addCases (fun i => by simp; linarith) fun i => by simp; linarith
      · exact Fin.addCases (fun i y h h' => by
            simp only [Fin.append_left, mem_Icc] at h ⊢; exact ⟨h'.1, h.2⟩)
          fun i y h h' => by
            simp only [Fin.append_right, mem_Icc] at h ⊢; exact ⟨h.1, h'.2⟩
    · exact isVertical_inter_slab hγ
        (fun q hq p hp => by linarith [hp.1, (hrange q hq p).2])
        (s := (SlicedTangle.Generator.coupon box).tgt) (Fin.natAdd s.length)
        (fun j => (Fin.append_right _ _ j).symm)
        (fun j => ⟨(Fin.append_right _ (fun _ => c 1 + k) j).le.trans hb'.le,
          (Fin.append_right _ (fun _ => b) j).ge⟩)
        (Fin.addCases (fun i _ => Or.inl (by simp; linarith))
          fun i hi => absurd ⟨i, rfl⟩ hi)
        fun j j' hj y hy => htord j j' hj y ⟨hb'.le.trans hy.1, hy.2⟩

/-- **The middle of a slice.** Slabs below and above the middle interval show vertical strands with
the ends of the slice, and intervals around it show the slice. -/
theorem exists_middle {x : SlicedTangle.Slice κ Coupon} (h : IsSlice P x a b) :
    ∃ m₁ m₂, a < m₁ ∧ m₁ ≤ m₂ ∧ m₂ < b ∧
      ∀ a' b', a ≤ a' → a' < m₁ → m₂ < b' → b' ≤ b →
        IsVertical (P.restrict {z | z 1 ∈ Icc a a'}) x.src a a' ∧ IsSlice P x a' b' ∧
        IsVertical (P.restrict {z | z 1 ∈ Icc b' b}) x.tgt b' b := by
  obtain ⟨p, q, hp, hq, hpq, hz, hl, hmid, hr⟩ := h
  obtain ⟨m₁, m₂, h1, h12, h2, hm⟩ := exists_elementary_middle hmid
  refine ⟨m₁, m₂, h1, h12, h2, fun a' b' ha ha' hb' hb => ?_⟩
  obtain ⟨hlow, hin, hhigh⟩ := hm a' b' ha ha' hb' hb
  have hab' : a' ≤ b' := by linarith
  -- an outer part in a thinner slab
  have hside : ∀ {s : List (TangleEnd κ)} {U : Set (EuclideanSpace ℝ (Fin 3))} (c d : ℝ), a ≤ c → d
      ≤ b →
      IsVertical (P.restrict U) s a b →
      IsVertical (P.restrict (U ∩ {z | z 1 ∈ Icc c d})) s c d := fun {s U} c d hc hd hv => by
    obtain ⟨hQ, γ, hγ, hord⟩ := hv
    exact isVertical_inter_slab hγ (fun q hq => absurd (hQ.subset hq) (notMem_empty _)) id
      (fun _ => rfl) (fun _ => ⟨hc, hd⟩) (fun i hi => absurd ⟨i, rfl⟩ hi)
      fun i j hij y hy => hord i j hij y ⟨hc.trans hy.1, hy.2.trans hd⟩
  -- three parts side by side
  have hjoin : ∀ {l g r : List (TangleEnd κ)} (c d : ℝ), a ≤ c → d ≤ b →
      IsVertical (P.restrict ({z | z 1 ∈ Icc a b ∧ z 0 < p (z 1)} ∩ {z | z 1 ∈ Icc c d})) l c d →
      IsVertical (P.restrict ({z | z 1 ∈ Icc a b ∧ p (z 1) < z 0 ∧ z 0 < q (z 1)} ∩
        {z | z 1 ∈ Icc c d})) g c d →
      IsVertical (P.restrict ({z | z 1 ∈ Icc a b ∧ q (z 1) < z 0} ∩ {z | z 1 ∈ Icc c d})) r c d →
      IsVertical (P.restrict {z | z 1 ∈ Icc c d}) (l ++ (g ++ r)) c d := by
    intro l g r c d hc hd hl' hg' hr'
    refine (congrArg (IsVertical · _ _ _) (P.restrict_congr fun z hz' => ?_)).mp
      (hl'.append (hg'.append hr' ?_) ?_)
    · simp only [mem_union, mem_inter_iff, mem_ofPred_eq]
      constructor
      · rintro (⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩) <;> exact h
      · intro hy
        have hab : z 1 ∈ Icc a b := ⟨hc.trans hy.1, hy.2.trans hd⟩
        obtain ⟨k1, k2⟩ := hz z hz' hab
        rcases lt_or_gt_of_ne k1 with h' | h'
        · exact .inl ⟨⟨hab, h'⟩, hy⟩
        rcases lt_or_gt_of_ne k2 with h'' | h''
        · exact .inr (.inl ⟨⟨hab, h', h''⟩, hy⟩)
        · exact .inr (.inr ⟨⟨hab, h''⟩, hy⟩)
    · rintro u ⟨⟨-, -, hu⟩, -⟩ v ⟨⟨-, hv⟩, -⟩ he
      rw [← he] at hv
      linarith
    · rintro u ⟨⟨hu1, hu⟩, -⟩ v (⟨⟨-, hv, -⟩, -⟩ | ⟨⟨-, hv⟩, -⟩) he <;> rw [← he] at hv
      · linarith
      · linarith [hpq _ hu1]
  have hregion : ∀ (S : (EuclideanSpace ℝ (Fin 3)) → Prop), P.restrict ({z | z 1 ∈ Icc a b ∧ S z} ∩
      {z | z 1 ∈ Icc a' b'}) =
      P.restrict {z | z 1 ∈ Icc a' b' ∧ S z} := fun S =>
    congrArg P.restrict (Set.ext fun z => ⟨fun h => ⟨h.2, h.1.2⟩,
      fun h => ⟨⟨⟨ha.trans h.1.1, h.1.2.trans hb⟩, h.2⟩, h.1⟩⟩)
  refine ⟨hjoin a a' le_rfl (by linarith) (hside a a' le_rfl (by linarith) hl) hlow
      (hside a a' le_rfl (by linarith) hr),
    ⟨p, q, hp.mono (Icc_subset_Icc ha hb), hq.mono (Icc_subset_Icc ha hb),
      fun y hy => hpq y ⟨ha.trans hy.1, hy.2.trans hb⟩,
      fun z hz' hy => hz z hz' ⟨ha.trans hy.1, hy.2.trans hb⟩, ?_, ?_, ?_⟩,
    hjoin b' b (by linarith) le_rfl (hside b' b (by linarith) le_rfl hl) hhigh
      (hside b' b (by linarith) le_rfl hr)⟩
  · rw [← hregion fun z => z 0 < p (z 1)]
    exact hside a' b' ha hb hl
  · rw [← hregion fun z => p (z 1) < z 0 ∧ z 0 < q (z 1)]
    exact hin
  · rw [← hregion fun z => q (z 1) < z 0]
    exact hside a' b' ha hb hr

/-- A word shows vertical strands with its lower ends just above the bottom, and the word above
them. -/
theorem exists_bottom_vertical {w : List (SlicedTangle.Slice κ Coupon)}
    {s t : List (TangleEnd κ)} (hw : SlicedTangle.IsPath s w t) (h : IsWordPicture P w s a b)
    (hab : a < b) :
    ∃ m ∈ Ioc a b, ∀ a' ∈ Ioo a m,
      IsVertical (P.restrict {z | z 1 ∈ Icc a a'}) s a a' ∧ IsWordPicture P w s a' b := by
  cases w with
  | nil =>
    refine ⟨b, ⟨hab, le_rfl⟩, fun a' ha' => ?_⟩
    have hsub : ∀ c d, a ≤ c → d ≤ b → IsVertical (P.restrict {z | z 1 ∈ Icc c d}) s c d :=
      fun c d hc hd => by
        have h' := Canon.Skein.IsVertical.restrict_slab h hc hd
        rwa [RibbonPicture.restrict_restrict P (U := {z : (EuclideanSpace ℝ (Fin 3)) | z 1 ∈ Icc a
            b})
          fun z hz => ⟨hc.trans hz.1, hz.2.trans hd⟩] at h'
    exact ⟨hsub a a' le_rfl ha'.2.le, hsub a' b ha'.1.le le_rfl⟩
  | cons x w =>
    obtain ⟨c, hc, hx, hrest⟩ := h
    obtain ⟨m₁, m₂, h1, h12, h2, hm⟩ := exists_middle hx
    obtain ⟨rfl, -⟩ : x.src = s ∧ _ := hw
    refine ⟨m₁, ⟨h1, by linarith [hc.2]⟩, fun a' ha' => ?_⟩
    obtain ⟨hv, hs, -⟩ := hm a' c ha'.1.le ha'.2 h2 le_rfl
    exact ⟨hv, c, ⟨by linarith [ha'.2], hc.2⟩, hs, hrest⟩

/-- **Vertical strands through a level.** Vertical strands with one list of ends below and above a
level run through it as continuous graphs in one order. -/
theorem exists_joined {s : List (TangleEnd κ)} {r c r' : ℝ} (hrc : r ≤ c) (hcr : c ≤ r')
    (h₀ : IsVertical (P.restrict {z | z 1 ∈ Icc r c}) s r c)
    (h : IsVertical (P.restrict {z | z 1 ∈ Icc c r'}) s c r') :
    ∃ γ : Fin s.length → ℝ → (EuclideanSpace ℝ (Fin 3)), (∀ i, ContinuousOn (γ i) (Icc r r')) ∧
      (∀ i, ∀ y ∈ Icc r r', γ i y 1 = y) ∧
      (P.restrict {z | z 1 ∈ Icc r r'}).ribbonSet = ⋃ i, γ i '' Icc r r' ∧
      (P.restrict {z | z 1 ∈ Icc r r'}).coupons = ∅ ∧
      (∀ i j, i < j → ∀ y ∈ Icc r r', γ i y 0 < γ j y 0) ∧
      (∀ d ∈ (P.restrict {z | z 1 ∈ Icc r r'}).ribbons, IsFramedLeft d) ∧
      ∀ d ∈ (P.restrict {z | z 1 ∈ Icc r r'}).ribbons, ∀ i, ∀ y ∈ Ioo r c ∪ Ioo c r',
        d.framed.proj = γ i y → IsEnd d (s.get i) := by
  obtain ⟨hQ₀, δ, ⟨hδc, hδy, hδset, hδrib⟩, hδord⟩ := h₀
  obtain ⟨hQ, γ, ⟨hγc, hγy, hγset, hγrib⟩, hγord⟩ := h
  have hc₀ : c ∈ Icc r c := ⟨hrc, le_rfl⟩
  have hc₁ : c ∈ Icc c r' := ⟨le_rfl, hcr⟩
  have hmeet : ∀ i, δ i c = γ i c := by
    have key : ∀ {lo hi : ℝ} {ε : Fin s.length → ℝ → (EuclideanSpace ℝ (Fin 3))}, c ∈ Icc lo hi →
        (∀ i, ∀ y ∈ Icc lo hi, ε i y 1 = y) →
        (P.restrict {z | z 1 ∈ Icc lo hi}).ribbonSet = ⋃ i, ε i '' Icc lo hi →
        range (fun i => ε i c) = {z ∈ P.ribbonSet | z 1 = c} := fun {lo hi ε} hc hy hset => by
      rw [restrict_ribbonSet] at hset
      ext z
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨(hset.superset (mem_iUnion.2 ⟨i, c, hc, rfl⟩)).1, hy i c hc⟩
      · rintro ⟨hz, hzc⟩
        obtain ⟨i, y, hy', rfl⟩ := mem_iUnion.1
          (hset.subset ⟨hz, show z 1 ∈ Icc lo hi from hzc.symm ▸ hc⟩)
        rw [hy i y hy'] at hzc
        exact ⟨i, hzc ▸ rfl⟩
    exact congrFun (eq_of_range_eq (fun i j hij => hδord i j hij c hc₀)
      (fun i j hij => hγord i j hij c hc₁)
      ((key hc₀ hδy hδset).trans (key hc₁ hγy hγset).symm))
  set ε : Fin s.length → ℝ → (EuclideanSpace ℝ (Fin 3)) := fun i y => if y ≤ c then δ i y else γ i y
  have hlow : ∀ i, ∀ y ≤ c, ε i y = δ i y := fun i y hy => if_pos hy
  have hhigh : ∀ i, ∀ y, c ≤ y → ε i y = γ i y := fun i y hy => by
    rcases hy.eq_or_lt with rfl | hy
    · exact (if_pos le_rfl).trans (hmeet i)
    · exact if_neg (not_le.2 hy)
  have hsplit : Icc r r' = Icc r c ∪ Icc c r' := (Icc_union_Icc_eq_Icc hrc hcr).symm
  have hmem : ∀ {z : (EuclideanSpace ℝ (Fin 3))}, z 1 ∈ Icc r r' ↔ z 1 ∈ Icc r c ∨ z 1 ∈ Icc c r'
      := fun {z} => by
    rw [hsplit, mem_union]
  refine ⟨ε, fun i => ?_, fun i y hy => ?_, ?_, ?_, fun i j hij y hy => ?_, fun d hd => ?_,
    fun d hd i y hy hdy => ?_⟩
  · rw [hsplit]
    exact ((hδc i).congr fun y hy => hlow i y hy.2).union_of_isClosed
      ((hγc i).congr fun y hy => hhigh i y hy.1) isClosed_Icc isClosed_Icc
  · rcases (hsplit ▸ hy : y ∈ Icc r c ∪ Icc c r') with hy | hy
    · rw [hlow i y hy.2]; exact hδy i y hy
    · rw [hhigh i y hy.1]; exact hγy i y hy
  · rw [restrict_ribbonSet] at hδset hγset ⊢
    rw [show {z : (EuclideanSpace ℝ (Fin 3)) | z 1 ∈ Icc r r'} = {z | z 1 ∈ Icc r c} ∪ {z | z 1 ∈
        Icc c r'} from
      Set.ext fun z => hmem, inter_union_distrib_left, hδset, hγset, ← iUnion_union_distrib,
      hsplit]
    refine iUnion_congr fun i => ?_
    rw [image_union, image_congr fun y hy => (hlow i y (hy : y ∈ Icc r c).2).symm]
    exact congrArg _ (image_congr fun y hy => (hhigh i y (hy : y ∈ Icc c r').1).symm)
  · refine eq_empty_of_forall_notMem fun q hq => ?_
    obtain ⟨p, hp⟩ := hq.2
    rcases hmem.1 hp with hp | hp
    exacts [hQ₀.subset ⟨hq.1, p, hp⟩, hQ.subset ⟨hq.1, p, hp⟩]
  · rcases (hsplit ▸ hy : y ∈ Icc r c ∪ Icc c r') with hy | hy
    · rw [hlow i y hy.2, hlow j y hy.2]; exact hδord i j hij y hy
    · rw [hhigh i y hy.1, hhigh j y hy.1]; exact hγord i j hij y hy
  · rcases hmem.1 hd.2 with h' | h'
    exacts [(hδrib d ⟨hd.1, h'⟩).1, (hγrib d ⟨hd.1, h'⟩).1]
  · rcases hy with hy | hy
    · rw [hlow i y hy.2.le] at hdy
      exact (hδrib d ⟨hd.1, show d.framed.proj 1 ∈ Icc r c by
        rw [hdy, hδy i y (Ioo_subset_Icc_self hy)]; exact Ioo_subset_Icc_self hy⟩).2 i y hy hdy
    · rw [hhigh i y hy.1.le] at hdy
      exact (hγrib d ⟨hd.1, show d.framed.proj 1 ∈ Icc c r' by
        rw [hdy, hγy i y (Ioo_subset_Icc_self hy)]; exact Ioo_subset_Icc_self hy⟩).2 i y hy hdy

end RibbonSkein.OtherBridge
