/-
Surgery which lowers the crossings with one curve and keeps a single crossing with another.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Parallels
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.CutGraph
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Duals.DualSurgery

/-!
# Reducing the crossings of a dual curve

A curve crossing `a` once and a curve `b` at least twice is closed up along a part of `b` between
consecutive crossings so as to cross `a` once and a parallel of `b` fewer times.  Repeated, this
leaves at most one crossing with a parallel of `b`.

## Main results

* `Canon.exists_gap_avoiding`
* `Canon.exists_arc_ncard_eq_one`
* `Canon.exists_parallel_reduce`
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F]

/-- Of the gaps that at least two crossings leave on a curve one avoids a given point, or any set
with at most one point there, that is no crossing. -/
theorem exists_gap_avoiding (o : ManifoldOrientation (𝓡 2) F) {d b : SimpleClosedCurve (𝓡 2) F}
    (ht : d.IsTransverse b) (h2 : 2 ≤ (d.range ∩ b.range).ncard) {S : Set F}
    (hS : (b.range ∩ S).Subsingleton) (hSd : Disjoint d.range S) :
    ∃ φ₀ φ₁, φ₀ < φ₁ ∧ φ₁ < φ₀ + 1 ∧ b φ₀ ∈ d.range ∧ b φ₁ ∈ d.range ∧
      (∀ t ∈ Ioo φ₀ φ₁, b t ∉ d.range) ∧ Disjoint (b.toFun '' Ioo φ₀ φ₁) S := by
  obtain ⟨φ, hφI, hφ⟩ := (Ioo_infinite (show (0 : ℝ) < 1 by norm_num)).exists_notMem_finite
    (finite_crossings o ht 0 1)
  rcases (b.range ∩ S).eq_empty_or_nonempty with he | ⟨p, hp⟩
  · obtain ⟨φ₀, φ₁, h₀, h₁, h, hq₀, hq₁, hfree⟩ := exists_consecutive o ht h2 (φ := φ)
      fun h => hφ ⟨Ioo_subset_Icc_self hφI, h⟩
    exact ⟨φ₀, φ₁, h₀.trans h₁, h, hq₀, hq₁, hfree, disjoint_left.2 fun z hz hzS =>
      (eq_empty_iff_forall_notMem.1 he) z ⟨image_subset_range _ _ hz, hzS⟩⟩
  obtain ⟨θ, hθ⟩ := hp.1
  have hθd : b θ ∉ d.range := fun h => disjoint_left.1 hSd h (hθ ▸ hp.2)
  obtain ⟨φ₀, φ₁, h₀, h₁, h, hq₀, hq₁, hfree⟩ := exists_consecutive o ht h2 hθd
  obtain ⟨ψ, hψ, hψd⟩ := (Ioo_infinite (show φ₁ < φ₀ + 1 from h)).exists_notMem_finite
    (finite_crossings o ht φ₁ (φ₀ + 1))
  obtain ⟨ψ₀, ψ₁, k₀, k₁, k, kq₀, kq₁, kfree⟩ := exists_consecutive o ht h2 (φ := ψ)
    fun h => hψd ⟨Ioo_subset_Icc_self hψ, h⟩
  have hlo : φ₁ ≤ ψ₀ := not_lt.1 fun h => kfree φ₁ ⟨h, hψ.1.trans k₁⟩ hq₁
  have hhi : ψ₁ ≤ φ₀ + 1 := not_lt.1 fun h => kfree (φ₀ + 1) ⟨k₀.trans hψ.2, h⟩
    (by rwa [show b.toFun (φ₀ + 1) = b φ₀ from b.periodic φ₀])
  refine ⟨ψ₀, ψ₁, k₀.trans k₁, k, kq₀, kq₁, kfree, disjoint_left.2 ?_⟩
  rintro z ⟨t, ht', rfl⟩ hzS
  have hpz : b t = b θ := (hS ⟨⟨t, rfl⟩, hzS⟩ hp).trans hθ.symm
  refine b.notMem_image_arc h₀ h₁ h ?_
  rw [← hpz]
  exact ⟨t, ⟨hlo.trans_lt ht'.1, ht'.2.trans_le hhi⟩, rfl⟩

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- One of the two arcs of a curve between two of its points and an arc between them, met by `a`
at most once, is met by `a` just once in all, if the curve meets `a` once. -/
theorem exists_arc_ncard_eq_one {d a : SimpleClosedCurve (𝓡 2) F} {p q : F}
    (hda : (d.range ∩ a.range).ncard = 1) (hp : p ∈ d.range) (hq : q ∈ d.range) (hpq : p ≠ q)
    (hpa : p ∉ a.range) (hqa : q ∉ a.range) {S : Set F} (hS : (S ∩ a.range).Subsingleton) :
    ∃ x₀ x₁, x₀ < x₁ ∧ x₁ < x₀ + 1 ∧ (d x₀ = p ∧ d x₁ = q ∨ d x₀ = q ∧ d x₁ = p) ∧
      ((d.toFun '' Ioo x₀ x₁ ∪ S) ∩ a.range).ncard = 1 := by
  obtain ⟨w, hw⟩ := ncard_eq_one.1 hda
  have hwm : w ∈ d.range ∩ a.range := hw ▸ mem_singleton w
  obtain ⟨x₀, x, x₁, h₀, h₁, h, hxw, hends⟩ := d.exists_arc hp hq hwm.1 hpq
    (fun e => hpa (e ▸ hwm.2)) (fun e => hqa (e ▸ hwm.2))
  have hin : d.toFun '' Ioo x₀ x₁ ∩ a.range = {w} := subset_antisymm
    (fun z hz => hw ▸ ⟨image_subset_range _ _ hz.1, hz.2⟩)
    (singleton_subset_iff.2 ⟨⟨x, ⟨h₀, h₁⟩, hxw⟩, hwm.2⟩)
  have hout : d.toFun '' Ioo x₁ (x₀ + 1) ∩ a.range = ∅ := eq_empty_iff_forall_notMem.2
    fun z hz => by
      obtain rfl : z = w := (hw ▸ ⟨image_subset_range _ _ hz.1, hz.2⟩ : z ∈ ({w} : Set F))
      exact d.notMem_image_arc h₀ h₁ h (hxw.symm ▸ hz.1)
  rcases hS.eq_empty_or_singleton with he | ⟨v, hv⟩
  · exact ⟨x₀, x₁, h₀.trans h₁, h, hends, by
      rw [union_inter_distrib_right, hin, he, union_empty, ncard_singleton]⟩
  · refine ⟨x₁, x₀ + 1, h, by linarith, ?_, by
      rw [union_inter_distrib_right, hout, hv, empty_union, ncard_singleton]⟩
    rw [show d.toFun (x₀ + 1) = d x₀ from d.periodic x₀]
    rcases hends with ⟨e₀, e₁⟩ | ⟨e₀, e₁⟩
    exacts [.inr ⟨e₁, e₀⟩, .inl ⟨e₁, e₀⟩]

/-- A curve crossing `a` once is changed, keeping that, not crossing more often curves outside an
open set about `b` and still missing `E`, to one crossing at most once a curve isotopic to `b` in
that set, which crosses `a` and `E` as `b` does. -/
theorem exists_parallel_reduce (o : ManifoldOrientation (𝓡 2) F) {U O : Set F} (hU : IsOpen U)
    (hO : IsOpen O) (hOU : O ⊆ U) {d b a : SimpleClosedCurve (𝓡 2) F} {ι κ : Type*} [Finite ι]
    [Finite κ] {g : ι → SimpleClosedCurve (𝓡 2) F} {E : κ → SimpleClosedCurve (𝓡 2) F}
    (hd : d.range ⊆ U) (hb : b.range ⊆ O) (hda : d.MeetsOnce a) (hba : b.IsTransverse a)
    (hba1 : (b.range ∩ a.range).ncard ≤ 1) (hdg : ∀ i, d.IsTransverse (g i))
    (hgO : ∀ i, Disjoint (g i).range O) (hdE : ∀ j, Disjoint d.range (E j).range)
    (hbE : ∀ j, b.IsTransverse (E j)) (hbE1 : (b.range ∩ ⋃ j, (E j).range).Subsingleton)
    [Subsingleton κ] :
    ∃ (h : F → F) (b' d' : SimpleClosedCurve (𝓡 2) F), IsIsotopicToIdIn (𝓡 2) O h ∧
      h '' b.range = b'.range ∧ b'.range ⊆ O ∧ d'.range ⊆ U ∧ d'.MeetsOnce a ∧
      (∀ i, d'.IsTransverse (g i) ∧
        (d'.range ∩ (g i).range).ncard ≤ (d.range ∩ (g i).range).ncard) ∧
      (∀ j, Disjoint d'.range (E j).range) ∧ d'.IsTransverse b' ∧
      (d'.range ∩ b'.range).ncard ≤ 1 ∧ b'.IsTransverse a ∧
      (b'.range ∩ a.range).ncard = (b.range ∩ a.range).ncard ∧
      ∀ j, b'.IsTransverse (E j) ∧
        (b'.range ∩ (E j).range).ncard = (b.range ∩ (E j).range).ncard := by
  -- the near parallels cross the two fixed kinds of curve as the core does
  have hnear : ∀ {c : SimpleClosedCurve (𝓡 2) F} {f : ℝ × ℝ → F} (hf : IsAnnularBand (𝓡 2) f),
      hf.parallel 0 = c → c.IsTransverse a → (∀ j, c.IsTransverse (E j)) →
      ∀ᶠ s in 𝓝 0, ((hf.parallel s).IsTransverse a ∧
        ((hf.parallel s).range ∩ a.range).ncard = (c.range ∩ a.range).ncard) ∧
        ∀ j, (hf.parallel s).IsTransverse (E j) ∧
          ((hf.parallel s).range ∩ (E j).range).ncard = (c.range ∩ (E j).range).ncard := by
    intro c f hf hc hca hcE
    subst hc
    exact (hf.eventually_ncard_eq o hca).and
      (eventually_all.2 fun j => hf.eventually_ncard_eq o (hcE j))
  have hmove : ∀ {c : SimpleClosedCurve (𝓡 2) F} {f : ℝ × ℝ → F} (hf : IsAnnularBand (𝓡 2) f),
      hf.parallel 0 = c → range f ⊆ O → ∀ s,
      ∃ h, IsIsotopicToIdIn (𝓡 2) O h ∧ h '' c.range = (hf.parallel s).range := by
    intro c f hf hc hfO s
    obtain ⟨h, hh, hm⟩ := exists_isIsotopicToIdIn_parallel o hO hf hfO 0 s
    refine ⟨h, hh, ?_⟩
    subst hc
    rw [SimpleClosedCurve.range, SimpleClosedCurve.range, ← range_comp]
    exact congrArg Set.range (funext hm)
  suffices key : ∀ (k : ℕ) (d b : SimpleClosedCurve (𝓡 2) F),
      d.range ⊆ U → b.range ⊆ O → d.MeetsOnce a → b.IsTransverse a →
      (b.range ∩ a.range).ncard ≤ 1 → (∀ i, d.IsTransverse (g i)) →
      (∀ j, Disjoint d.range (E j).range) → (∀ j, b.IsTransverse (E j)) →
      (∀ j, (b.range ∩ (E j).range).ncard ≤ 1) → d.IsTransverse b →
      Disjoint (d.range ∩ a.range) b.range → (d.range ∩ b.range).ncard = k →
      ∃ (h' : F → F) (b' d' : SimpleClosedCurve (𝓡 2) F), IsIsotopicToIdIn (𝓡 2) O h' ∧
      h' '' b.range = b'.range ∧ b'.range ⊆ O ∧ d'.range ⊆ U ∧ d'.MeetsOnce a ∧
      (∀ i, d'.IsTransverse (g i) ∧
        (d'.range ∩ (g i).range).ncard ≤ (d.range ∩ (g i).range).ncard) ∧
      (∀ j, Disjoint d'.range (E j).range) ∧ d'.IsTransverse b' ∧
      (d'.range ∩ b'.range).ncard ≤ 1 ∧ b'.IsTransverse a ∧
      (b'.range ∩ a.range).ncard = (b.range ∩ a.range).ncard ∧
      ∀ j, b'.IsTransverse (E j) ∧
        (b'.range ∩ (E j).range).ncard = (b.range ∩ (E j).range).ncard by
    -- general position first
    obtain ⟨f, hf, hfb, hfO⟩ := exists_annularBand_subset o hO hb
    obtain ⟨δ, hδ, hev⟩ := Metric.eventually_nhds_iff.1 (hnear hf hfb hba hbE)
    obtain ⟨w, hw⟩ := ncard_eq_one.1 hda.2
    obtain ⟨s, hsI, hsw, hst⟩ := hf.exists_isTransverse_parallel (fun _ : Unit => d) hδ
      (finite_singleton (bandHeight f w))
    obtain ⟨hca, hcE⟩ := hev (show dist s 0 < δ by
      rw [Real.dist_eq, sub_zero, abs_of_pos hsI.1]; exact hsI.2)
    obtain ⟨h₁, hh₁, him⟩ := hmove hf hfb hfO s
    obtain ⟨h₂, b', d', hh₂, him', hb', hd', hd'a, hd'g, hd'E, ht', h1', hb'a, hb'a1, hb'E⟩ :=
      key _ d (hf.parallel s) hd
        ((range_subset_iff.2 fun t => ⟨(t, s), rfl⟩ : (hf.parallel s).range ⊆ range f).trans hfO)
        hda hca.1 (hca.2.trans_le hba1) hdg hdE (fun j => (hcE j).1)
        (fun j => (hcE j).2.trans_le ((ncard_le_ncard (inter_subset_inter_right _
          (subset_iUnion (fun j => (E j).range) j)) hbE1.finite).trans
          ((ncard_le_one hbE1.finite).2 fun y hy z hz => hbE1 hy hz)))
        (hst ()).symm (disjoint_left.2 fun z hz hzb => hsw <| by
          rw [hw, mem_singleton_iff] at hz
          rw [mem_singleton_iff, ← hz, (hf.mem_range_parallel_iff.1 hzb).2]) rfl
    exact ⟨_, b', d', hh₂.comp hh₁, by rw [image_comp, him, him'], hb', hd', hd'a, hd'g, hd'E, ht',
      h1', hb'a, hb'a1.trans hca.2, fun j => ⟨(hb'E j).1, (hb'E j).2.trans (hcE j).2⟩⟩
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro d b hd hb hda hba hba1 hdg hdE hbE hbE1 hdb hoff hk
    rcases Nat.lt_or_ge k 2 with h2 | h2
    · obtain ⟨f, hf, -, hfO⟩ := exists_annularBand_subset o hO hb
      obtain ⟨h, hh, -⟩ := hmove hf rfl hfO 0
      obtain ⟨h', hh', hl, -⟩ := hh.exists_inverse
      exact ⟨_, b, d, hh'.comp hh, by rw [image_comp, hl.image_image], hb, hd, hda,
        fun i => ⟨hdg i, le_rfl⟩, hdE, hdb, by omega, hba, rfl, fun j => ⟨hbE j, rfl⟩⟩
    have hfin := finite_inter_range o hdb
    have hS : (b.range ∩ ⋃ j, (E j).range).Subsingleton := fun y hy z hz => by
      obtain ⟨j, hj⟩ := mem_iUnion.1 hy.2
      obtain ⟨j', hj'⟩ := mem_iUnion.1 hz.2
      obtain rfl := Subsingleton.elim j j'
      exact (ncard_le_one (finite_inter_range o (hbE j))).1 (hbE1 j) y ⟨hy.1, hj⟩ z ⟨hz.1, hj'⟩
    obtain ⟨φ₀, φ₁, hlt, hlt', hp, hq, hfree, hgapE⟩ := exists_gap_avoiding o hdb (hk ▸ h2) hS
      (disjoint_iUnion_right.2 hdE)
    have hpq : b φ₀ ≠ b φ₁ := fun e => hlt.ne
      (b.injOn_Ico φ₀ ⟨le_rfl, by linarith⟩ ⟨hlt.le, hlt'⟩ e)
    have hpa : ∀ t, b t ∈ d.range → b t ∉ a.range := fun t h h' =>
      disjoint_left.1 hoff ⟨h, h'⟩ ⟨t, rfl⟩
    obtain ⟨x₀, x₁, hx, hx', hends, hone⟩ := exists_arc_ncard_eq_one hda.2 hp hq hpq (hpa _ hp)
      (hpa _ hq) (S := b.toFun '' Ioo φ₀ φ₁)
      (Set.Subsingleton.anti (fun y hy z hz => (ncard_le_one (finite_inter_range o hba)).1 hba1 y hy z hz)
        (inter_subset_inter_left _ (image_subset_range _ _)))
    obtain ⟨w, hw⟩ := ncard_eq_one.1 hone
    have hxb : d x₀ ∈ b.range ∧ d x₁ ∈ b.range := by
      rcases hends with ⟨e₀, e₁⟩ | ⟨e₀, e₁⟩ <;> exact ⟨⟨_, e₀.symm⟩, ⟨_, e₁.symm⟩⟩
    -- a parallel of the second curve, crossed less
    obtain ⟨f, hf, hfb, hfO⟩ := exists_annularBand_subset o hO hb
    have hwev : ∀ᶠ s in 𝓝 (0 : ℝ), s ≠ 0 → w ∉ (hf.parallel s).range := by
      by_cases hwb : w ∈ b.range
      · exact .of_forall fun s hs hws =>
          disjoint_left.1 (hf.disjoint_parallel hs) hws (hfb.symm ▸ hwb)
      · exact (hf.eventually_notMem_parallel (hfb.symm ▸ hwb)).mono fun s h _ => h
    obtain ⟨δ, hδ, hev⟩ := Metric.eventually_nhds_iff.1 ((hnear hf hfb hba hbE).and hwev)
    obtain ⟨r, hr, hrδ, hrd, hrcard⟩ := hf.exists_parallel_arc o (g := d) (hfb.symm ▸ hdb.symm) hx
      hx' (hfb.symm ▸ hxb.1) hδ
    obtain ⟨⟨hca, hcE⟩, hwr⟩ := hev (show dist r 0 < δ by rwa [Real.dist_eq, sub_zero])
    set b' := hf.parallel r
    have hb'O : b'.range ⊆ O :=
      (range_subset_iff.2 fun t => ⟨(t, r), rfl⟩ : b'.range ⊆ range f).trans hfO
    have hbd : Disjoint b.range b'.range := hfb ▸ hf.disjoint_parallel (Ne.symm hr)
    set K := a.range ∪ b'.range ∪ ((⋃ j, (E j).range) ∪ ⋃ i, (g i).range)
    have hK : IsClosed K := (a.isCompact_range.isClosed.union b'.isCompact_range.isClosed).union
      ((isClosed_iUnion_of_finite fun j => (E j).isCompact_range.isClosed).union
        (isClosed_iUnion_of_finite fun i => (g i).isCompact_range.isClosed))
    have hend : ∀ z ∈ d.range ∩ b.range, z ∉ K := by
      rintro z ⟨hzd, hzb⟩ ((h | h) | (h | h))
      · exact disjoint_left.1 hoff ⟨hzd, h⟩ hzb
      · exact disjoint_left.1 hbd hzb h
      · obtain ⟨j, hj⟩ := mem_iUnion.1 h
        exact disjoint_left.1 (hdE j) hzd hj
      · obtain ⟨i, hi⟩ := mem_iUnion.1 h
        exact disjoint_left.1 (hgO i) hi (hb hzb)
    obtain ⟨γ, hγU, hγK, hγt⟩ := exists_surgery_inter o hU hd (hb.trans hOU) hdb hx hx' hlt hlt'
      (hends.imp id id) hfree hK (hend _ ⟨⟨x₀, rfl⟩, hxb.1⟩) (hend _ ⟨⟨x₁, rfl⟩, hxb.2⟩)
    have hres : ∀ S ⊆ K, γ.range ∩ S =
        (d.toFun '' Ioo x₀ x₁ ∪ b.toFun '' Ioo φ₀ φ₁) ∩ S := fun S hS => by
      have hk := congrArg (· ∩ S) hγK
      simpa only [inter_assoc, inter_eq_right.2 hS] using hk
    have haK : a.range ⊆ K := subset_union_left.trans subset_union_left
    have hb'K : b'.range ⊆ K := subset_union_right.trans subset_union_left
    have hgK : ∀ i, (g i).range ⊆ K := fun i =>
      (subset_iUnion (fun i => (g i).range) i).trans
        (subset_union_right.trans subset_union_right)
    have hEK : ∀ j, (E j).range ⊆ K := fun j =>
      (subset_iUnion (fun j => (E j).range) j).trans
        (subset_union_left.trans subset_union_right)
    have hγa : γ.range ∩ a.range = {w} := (hres _ haK).trans hw
    have hγb' : (γ.range ∩ b'.range).ncard < k := by
      rw [hres _ hb'K, union_inter_distrib_right,
        (hbd.mono_left (image_subset_range b.toFun _)).inter_eq, union_empty, inter_comm, ← hk]
      refine hrcard.trans_lt ?_
      rw [hfb]
      refine ncard_lt_ncard ⟨fun z hz => ⟨image_subset_range _ _ hz.2, hz.1⟩, fun h => ?_⟩ hfin
      obtain ⟨t, htI, hta⟩ := (h ⟨⟨x₀, rfl⟩, hxb.1⟩).2
      obtain ⟨m, hm⟩ := d.injective_mod x₀ t hta.symm
      rw [int_eq_zero_of_abs_lt (m := m) (abs_lt.2 ⟨by linarith [htI.1], by linarith [htI.2]⟩),
        Int.cast_zero, add_zero] at hm
      linarith [htI.1]
    have hγE : ∀ j, Disjoint γ.range (E j).range := fun j => by
      rw [disjoint_iff_inter_eq_empty, hres _ (hEK j), union_inter_distrib_right,
        ((hdE j).mono_left (image_subset_range _ _)).inter_eq,
        (hgapE.mono_right (subset_iUnion (fun j => (E j).range) j)).inter_eq, union_empty]
    have hγg : ∀ i, γ.IsTransverse (g i) ∧
        (γ.range ∩ (g i).range).ncard ≤ (d.range ∩ (g i).range).ncard := fun i => by
      refine ⟨hγt _ (hgK i) (hdg i)
        (SimpleClosedCurve.isTransverse_of_disjoint ((hgO i).symm.mono_left hb)), ?_⟩
      rw [hres _ (hgK i), union_inter_distrib_right,
        (((hgO i).symm.mono_left hb).mono_left (image_subset_range b.toFun _)).inter_eq,
        union_empty]
      exact ncard_le_ncard (inter_subset_inter_left _ (image_subset_range _ _))
        (finite_inter_range o (hdg i))
    obtain ⟨h₁, hh₁, him⟩ := hmove hf hfb hfO r
    obtain ⟨h₂, b'', d'', hh₂, him', hb'', hd'', hd''a, hd''g, hd''E, ht'', h1'', hb''a, hb''a1,
      hb''E⟩ := ih _ hγb' γ b' hγU hb'O
        ⟨hγt a haK hda.1 hba, by rw [hγa, ncard_singleton]⟩ hca.1 (hca.2.trans_le hba1)
        (fun i => (hγg i).1) hγE (fun j => (hcE j).1) (fun j => (hcE j).2.trans_le (hbE1 j))
        (hγt b' hb'K hrd.symm (SimpleClosedCurve.isTransverse_of_disjoint hbd))
        (by rw [hγa, disjoint_singleton_left]; exact hwr hr) rfl
    exact ⟨_, b'', d'', hh₂.comp hh₁, by rw [image_comp, him, him'], hb'', hd'', hd''a,
      fun i => ⟨(hd''g i).1, (hd''g i).2.trans (hγg i).2⟩, hd''E, ht'', h1'', hb''a,
      hb''a1.trans hca.2, fun j => ⟨(hb''E j).1, (hb''E j).2.trans (hcE j).2⟩⟩

end Canon
