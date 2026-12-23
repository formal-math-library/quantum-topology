/-
The vertical segments of a string diagram as lists.
-/
import Canon.Lemmas.DefectTQFT.Gray.StringDiagram.Slice
import Canon.Lemmas.Tricategory.ProgressiveGraph
import Canon.Lemmas.DefectTQFT.Gray.StringDiagram.SquareLines

/-!
# The vertical segments of a string diagram

Every vertical segment of a string diagram meets finitely many lines and vertices, and is given by
their list.

* `StringDiagram.IsStringDiagram.exists_isSegment`
-/

open CategoryTheory Set Filter Topology
open scoped unitInterval

universe u

namespace DefectTQFT.StringDiagram

variable {D : DefectData₃.{u}} {a b c d : D.D3}
  {G : ∀ {c d : D.D3}, SurfaceWord D c d → SurfaceWord D c d → Type u}

/-- A segment with finitely many strata, each with the right regions beside it, is given by a
list. -/
theorem exists_list_of_segment {ψ : ℝ → StratumLabel G} (hfin : {x | (ψ x).dim < 2}.Finite)
    (hreg : ∀ x c, ψ x = .region c → ∀ᶠ t in 𝓝 x, ψ t = .region c)
    (hlt : ∀ x, (ψ x).dim < 2 → ∀ᶠ t in 𝓝[<] x, ψ t = .region (ψ x).start)
    (hgt : ∀ x, (ψ x).dim < 2 → ∀ᶠ t in 𝓝[>] x, ψ t = .region (ψ x).finish)
    (hend : ∀ᶠ t in atTop, ψ t = .region b) :
    ∀ (n : ℕ) (r : ℝ) (c : D.D3), ({x | (ψ x).dim < 2} ∩ Ioi r).ncard = n →
      (∀ᶠ t in 𝓝[>] r, ψ t = .region c) → ∃ l : List (ℝ × StratumLabel G),
        (l.Pairwise fun p q => p.1 < q.1) ∧ Joins c (l.map Prod.snd) b ∧
        (∀ p ∈ l, r < p.1 ∧ ψ p.1 = p.2 ∧ p.2.dim < 2) ∧ ∀ x, r < x → ψ x = paint c l x := by
  have hconst : ∀ {s : Set ℝ} {x y : ℝ}, _root_.IsPreconnected s → (∀ t ∈ s, ¬ (ψ t).dim < 2) →
      x ∈ s → y ∈ s → ψ x = ψ y := by
    intro s x y hs hs' hx hy
    refine hs.induction₂ (fun p q => ψ p = ψ q) (fun t ht => ?_) (fun _ _ _ _ _ _ => Eq.trans)
      (fun _ _ _ _ => Eq.symm) hx hy
    rcases hk : ψ t with c | c | v
    · exact nhdsWithin_le_nhds ((hreg t c hk).mono fun _ h => h.symm)
    · exact absurd (by rw [hk]; exact one_lt_two) (hs' t ht)
    · exact absurd (by rw [hk]; exact two_pos) (hs' t ht)
  intro n
  induction n with
  | zero =>
    intro r c hr hc
    have hr' : ∀ x ∈ Ioi r, ¬ (ψ x).dim < 2 := by
      have := (ncard_eq_zero (hfin.inter_of_left _)).1 hr
      exact fun x hx h => (this.subset ⟨h, hx⟩ : x ∈ (∅ : Set ℝ)).elim
    obtain ⟨t, ht, ht'⟩ := (hc.and self_mem_nhdsWithin).exists
    obtain ⟨s, hs, hs'⟩ := (hend.and (eventually_gt_atTop r)).exists
    refine ⟨[], .nil, ?_, by simp, fun x hx => (hconst isPreconnected_Ioi hr' hx ht').trans ht⟩
    have := ht.symm.trans ((hconst isPreconnected_Ioi hr' ht' hs').trans hs)
    exact StratumLabel.region.inj this
  | succ n ih =>
    intro r c hr hc
    set S := {x | (ψ x).dim < 2} ∩ Ioi r
    have hS : S.Finite := hfin.inter_of_left _
    have hne : S.Nonempty := nonempty_of_ncard_ne_zero (by rw [hr]; exact Nat.succ_ne_zero n)
    obtain ⟨x, hx, hmin⟩ := exists_min_image S id hS hne
    have hreg' : ∀ t ∈ Ioo r x, ψ t = .region c := by
      intro t ht
      obtain ⟨s, hs, hs'⟩ := (hc.and (Ioo_mem_nhdsGT hx.2)).exists
      refine (hconst isPreconnected_Ioo (fun t ht h => ?_) ht hs').trans hs
      exact ht.2.not_ge (hmin t ⟨h, ht.1⟩)
    have hst : (ψ x).start = c := by
      obtain ⟨s, hs, hs'⟩ := ((hlt x hx.1).and (Ioo_mem_nhdsLT hx.2)).exists
      exact StratumLabel.region.inj (hs.symm.trans (hreg' s hs'))
    have hS' : S = insert x ({x | (ψ x).dim < 2} ∩ Ioi x) := by
      ext t
      refine ⟨fun h => ?_, ?_⟩
      · rcases (hmin t h).eq_or_lt with h' | h'
        exacts [.inl h'.symm, .inr ⟨h.1, h'⟩]
      · rintro (rfl | h)
        exacts [hx, ⟨h.1, lt_trans (mem_Ioi.1 hx.2) h.2⟩]
    rw [hS', ncard_insert_of_notMem (fun h => lt_irrefl x (mem_Ioi.1 h.2))
      (hfin.inter_of_left _)] at hr
    obtain ⟨l, hs, hj, hl, hp⟩ := ih x _ (Nat.succ_injective hr) (hgt x hx.1)
    refine ⟨(x, ψ x) :: l, List.pairwise_cons.2 ⟨fun p hp => (hl p hp).1, hs⟩, ⟨hst, hj⟩,
      fun p hp => ?_, fun t ht => ?_⟩
    · rcases List.mem_cons.1 hp with rfl | hp
      exacts [⟨hx.2, rfl, hx.1⟩, ⟨hx.2.trans (hl p hp).1, (hl p hp).2⟩]
    · rcases lt_trichotomy t x with h | rfl | h
      · exact (hreg' t ⟨ht, h⟩).trans (if_pos h).symm
      · simp [paint]
      · simp only [paint, if_neg h.not_gt, if_neg h.ne', hp t h]

/-- The first piece of a segment that crosses lines is in the region where it starts. -/
theorem Crosses.exists_start {T : Type*} [LinearOrder T] {φ : T → StratumLabel G} {r s : T}
    (hrs : r < s) : ∀ {l : List (D.D2 × ℤˣ)}, Crosses φ c l r s →
      ∃ t ∈ Ioc r s, ∀ x ∈ Ioo r t, φ x = .region c
  | [], h => ⟨s, ⟨hrs, le_rfl⟩, h⟩
  | _ :: _, ⟨t, ht, h, _⟩ => ⟨t, ⟨ht.1, ht.2.le⟩, h⟩

/-- The last piece is in the region where the lines lead. -/
theorem Crosses.exists_finish {T : Type*} [LinearOrder T] {φ : T → StratumLabel G} {s : T} :
    ∀ {l : List (D.D2 × ℤˣ)} {r : T} {c : D.D3}, r < s → Joins (G := G) c (l.map .line) d →
      Crosses φ c l r s → ∃ t ∈ Ico r s, ∀ x ∈ Ioo t s, φ x = .region d
  | [], r, _, hrs, rfl, h => ⟨r, ⟨le_rfl, hrs⟩, h⟩
  | _ :: _, _, _, _, hj, ⟨_, ht, _, _, h⟩ =>
    let ⟨u, hu, h'⟩ := exists_finish ht.2 hj.2 h
    ⟨u, ⟨ht.1.le.trans hu.1, hu.2⟩, h'⟩

namespace IsStringDiagram

variable {f g : SurfaceWord D a b} {φ : (Fin 2 → I) → StratumLabel G} (h : IsStringDiagram f g φ)
include h

/-- The dimensions of the labels are those of a progressive stratification, and the labels are
constant on its strata. -/
theorem isGraphStratification : IsGraphStratification (fun q => (φ q).dim) ∧
    ∀ p, ∀ q ∈ dimStratum (fun q => (φ q).dim) p, φ q = φ p := by
  obtain ⟨S, hS, hφ⟩ := h.stratified
  have e : S.dimAt = fun q => (φ q).dim := funext fun p => by
    obtain ⟨i, hi⟩ := S.exists_mem p
    rw [CubeStratification.dimAt_eq hi, (hφ i p hi).1]
  rw [← e]
  refine ⟨S.isGraphStratification hS.1 hS.2, fun p q hq => ?_⟩
  obtain ⟨i, hi⟩ := S.exists_mem p
  rw [CubeStratification.dimStratum_dimAt hi] at hq
  exact (hφ i p hi).2 q hq

theorem isLocallyProgressiveSquare : IsLocallyProgressiveSquare fun q => (φ q).dim :=
  ⟨h.isGraphStratification.1.dim_le, h.isGraphStratification.1.isClosed_skeleton,
    h.isGraphStratification.1.exists_graph, h.isGraphStratification.1.boundary⟩

theorem eventually_eq (p : Fin 2 → I) : ∀ᶠ q in 𝓝 p, (φ q).dim = (φ p).dim → φ q = φ p :=
  (h.isGraphStratification.1.eventually_mem_dimStratum p).mono fun q hq hd =>
    h.isGraphStratification.2 p q (hq hd)

/-- Regions are open. -/
theorem eventually_region {p : Fin 2 → I} (hp : φ p = .region c) :
    ∀ᶠ q in 𝓝 p, φ q = .region c := by
  have h2 := h.isLocallyProgressiveSquare.eventually_two (p := p) (congrArg _ hp)
  filter_upwards [h.eventually_eq p, h2] with q hq hq2
  exact (hq (hq2.trans (by rw [hp]; rfl))).trans hp

/-- A vertical segment meets finitely many lines and vertices. -/
theorem finite_segment (y : I) : {x : I | (φ ![x, y]).dim < 2}.Finite := by
  refine Finite.of_injOn (fun x _ => mem_range_self ![x, y]) (fun x hx x' hx' e => ?_)
    h.isGraphStratification.1.finite_strata
  have hm : ![x', y] ∈ dimStratum (fun q => (φ q).dim) ![x, y] :=
    e ▸ IsGraphStratification.mem_dimStratum _
  have hd : (φ ![x', y]).dim = (φ ![x, y]).dim := IsGraphStratification.dim_eq_of_mem_dimStratum hm
  have : ![x, y] = ![x', y] := by
    have hx2 : (φ ![x, y]).dim < 2 := hx
    rcases Nat.lt_succ_iff_lt_or_eq.1 hx2 with h0 | h1
    · rw [Nat.lt_one_iff] at h0
      exact h.injOn h0 (hd.trans h0) rfl
    · exact injOn_height h.isLocallyProgressiveSquare h1 (IsGraphStratification.mem_dimStratum _) hm
        rfl
  exact congrFun this 0

omit h in
theorem tendsto_point (x y : I) :
    Tendsto (fun v : I × I => (![v.2, v.1] : Fin 2 → I)) (𝓝 (y, x)) (𝓝 ![x, y]) :=
  Continuous.tendsto' (by fun_prop) _ _ rfl

/-- At the height of a line or vertex the regions beside it are those of its label. -/
theorem eventually_beside {x y : I} (hp : (φ ![x, y]).dim < 2) :
    (∀ᶠ r in 𝓝[<] x, φ ![r, y] = .region (φ ![x, y]).start) ∧
      ∀ᶠ s in 𝓝[>] x, φ ![s, y] = .region (φ ![x, y]).finish := by
  have hx := h.isGraphStratification.1.boundary ![x, y] 0 (Nat.sub_pos_of_lt hp)
  have hreg : ∀ᶠ r in 𝓝[≠] x, ∃ c, φ ![r, y] = .region c := by
    have hfin := (h.finite_segment y).subset (sdiff_subset (t := {x}))
    filter_upwards [nhdsWithin_le_nhds (hfin.isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl),
      self_mem_nhdsWithin] with r hr hrx
    rcases hk : φ ![r, y] with c | c | v
    · exact ⟨c, rfl⟩
    · exact absurd ⟨by simp [hk, StratumLabel.dim], hrx⟩ hr
    · exact absurd ⟨by simp [hk, StratumLabel.dim], hrx⟩ hr
  obtain ⟨F, hF, hFy, w, hw, hrel⟩ : ∃ F : Filter I, F.NeBot ∧ F ≤ 𝓝 y ∧ ∃ w : List (D.D2 × ℤˣ),
      Joins (G := G) (φ ![x, y]).start (w.map .line) (φ ![x, y]).finish ∧
      ∀ᶠ r in 𝓝[<] x, ∀ᶠ s in 𝓝[>] x, ∀ᶠ z in F,
        Crosses (fun t => φ ![t, z]) (φ ![x, y]).start w r s := by
    have hrel := h.relations ![x, y]
    by_cases hy : ∃ z, y < z
    · exact ⟨𝓝[>] y, nhdsGT_neBot_of_exists_gt hy, nhdsWithin_le_nhds, _,
        StratumLabel.joins_source _, hrel.mono fun r hr => hr.mono fun s hs => hs.1⟩
    · refine ⟨𝓝[<] y, nhdsLT_neBot_of_exists_lt ⟨0, ?_⟩, nhdsWithin_le_nhds, _,
        StratumLabel.joins_target _, hrel.mono fun r hr => hr.mono fun s hs => hs.2⟩
      exact zero_lt_one.trans_le (not_lt.1 (not_exists.1 hy 1))
  have key : ∀ t c, φ ![t, y] = .region c → ∀ᶠ z in F, ∀ᶠ u in 𝓝 t, φ ![u, z] = .region c :=
    fun t c ht => hFy ((tendsto_point t y).eventually (h.eventually_region ht)).curry_nhds
  have hx0 : (𝓝[<] x).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hx.1⟩
  have hx1 : (𝓝[>] x).NeBot := nhdsGT_neBot_of_exists_gt ⟨1, hx.2⟩
  constructor
  · filter_upwards [hrel, hreg.filter_mono (nhdsWithin_mono _ fun _ => ne_of_lt),
      self_mem_nhdsWithin] with r hr ⟨c, hc⟩ hrx
    obtain ⟨s, hs, hxs⟩ := (hr.and self_mem_nhdsWithin).exists
    obtain ⟨z, hz, hz'⟩ := (hs.and (key r c hc)).exists
    obtain ⟨t, ht, ht'⟩ := hz.exists_start (lt_trans hrx hxs)
    have := nhdsGT_neBot_of_exists_gt ⟨t, ht.1⟩
    obtain ⟨u, hu, hu'⟩ := ((hz'.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT ht.1)).exists
    rw [hc, ← hu, ht' u hu']
  · obtain ⟨r, hr, hrx⟩ := (hrel.and self_mem_nhdsWithin).exists
    filter_upwards [hr, hreg.filter_mono (nhdsWithin_mono _ fun _ => ne_of_gt),
      self_mem_nhdsWithin] with s hs ⟨c, hc⟩ hxs
    obtain ⟨z, hz, hz'⟩ := (hs.and (key s c hc)).exists
    obtain ⟨t, ht, ht'⟩ := hz.exists_finish (lt_trans hrx hxs) hw
    have := nhdsLT_neBot_of_exists_lt ⟨t, ht.2⟩
    obtain ⟨u, hu, hu'⟩ := ((hz'.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsLT ht.2)).exists
    rw [hc, ← hu, ht' u hu']

/-- The lower side is in the region where the words start, the upper side where they end. -/
theorem sides (y : I) : φ ![0, y] = .region a ∧ φ ![1, y] = .region b := by
  have hreg : ∀ x : I, x = 0 ∨ x = 1 → ∀ y, ∃ c, φ ![x, y] = .region c := by
    intro x hx y
    rcases hk : φ ![x, y] with c | c | v
    · exact ⟨c, rfl⟩
    all_goals
      have := h.isGraphStratification.1.boundary ![x, y] 0 (by simp [hk, StratumLabel.dim])
      rcases hx with rfl | rfl <;> simp at this
  have hconst : ∀ x : I, x = 0 ∨ x = 1 → φ ![x, y] = φ ![x, 1] := by
    intro x hx
    refine isPreconnected_univ.induction₂ (fun y z => φ ![x, y] = φ ![x, z]) (fun y _ => ?_)
      (fun _ _ _ _ _ _ h h' => h.trans h') (fun _ _ _ _ h => h.symm) (mem_univ y) (mem_univ 1)
    obtain ⟨c, hc⟩ := hreg x hx y
    have : Continuous fun z : I => (![x, z] : Fin 2 → I) := by fun_prop
    exact nhdsWithin_le_nhds ((this.tendsto y).eventually (h.eventually_region hc) |>.mono
      fun z hz => hc.trans hz.symm)
  have hlim : ∀ x : I, x = 0 ∨ x = 1 → ∀ c, (∃ᶠ t in 𝓝 x, φ ![t, 1] = .region c) →
      φ ![x, 1] = .region c := by
    intro x hx c hc
    obtain ⟨d, hd⟩ := hreg x hx 1
    have : Continuous fun z : I => (![z, 1] : Fin 2 → I) := by fun_prop
    obtain ⟨t, ht, ht'⟩ := (hc.and_eventually ((this.tendsto x).eventually
      (h.eventually_region hd))).exists
    exact hd.trans (ht'.symm.trans ht)
  constructor
  · rw [hconst 0 (.inl rfl)]
    refine hlim 0 (.inl rfl) a ?_
    obtain ⟨t, ht, ht'⟩ := h.right.2.exists_start zero_lt_one
    have := nhdsGT_neBot_of_exists_gt ⟨t, ht.1⟩
    exact (Filter.Eventually.frequently ((Ioo_mem_nhdsGT ht.1))).filter_mono nhdsWithin_le_nhds
      |>.mono ht'
  · rw [hconst 1 (.inr rfl)]
    refine hlim 1 (.inr rfl) b ?_
    obtain ⟨t, ht, ht'⟩ := h.right.2.exists_finish zero_lt_one (joins_line_iff.2 f.isChain)
    have := nhdsLT_neBot_of_exists_lt ⟨t, ht.2⟩
    exact (Filter.Eventually.frequently ((Ioo_mem_nhdsLT ht.2))).filter_mono nhdsWithin_le_nhds
      |>.mono ht'

/-- **Every vertical segment is given by a list.** -/
theorem exists_isSegment (y : I) : ∃ l : List (ℝ × StratumLabel G), IsSegment a b l ∧
    ∀ x : ℝ, φ ![projIcc 0 1 zero_le_one x, y] = paint a l x := by
  set ψ : ℝ → StratumLabel G := fun x => φ ![projIcc 0 1 zero_le_one x, y]
  have h0 : ∀ x ≤ 0, ψ x = .region a := fun x hx => by
    simp only [ψ, projIcc_of_le_left _ hx]
    exact (h.sides y).1
  have h1 : ∀ x, 1 ≤ x → ψ x = .region b := fun x hx => by
    simp only [ψ, projIcc_of_right_le _ hx]
    exact (h.sides y).2
  have hIoo : ∀ x, (ψ x).dim < 2 → x ∈ Ioo (0 : ℝ) 1 := fun x hx => by
    constructor <;> by_contra hx'
    · rw [h0 x (not_lt.1 hx')] at hx
      exact lt_irrefl 2 hx
    · rw [h1 x (not_lt.1 hx')] at hx
      exact lt_irrefl 2 hx
  have hproj : Continuous fun x : ℝ => (![projIcc 0 1 zero_le_one x, y] : Fin 2 → I) := by
    have := continuous_projIcc (h := zero_le_one (α := ℝ))
    fun_prop
  have hreg : ∀ x c, ψ x = .region c → ∀ᶠ t in 𝓝 x, ψ t = .region c := fun x c hx =>
    (hproj.tendsto x).eventually (h.eventually_region hx)
  have hfin : {x | (ψ x).dim < 2}.Finite := ((h.finite_segment y).image Subtype.val).subset
    fun x hx => ⟨_, hx, congrArg Subtype.val (projIcc_of_mem _ (Ioo_subset_Icc_self (hIoo x hx)))⟩
  have hmono : StrictMonoOn (projIcc (0 : ℝ) 1 zero_le_one) (Icc 0 1) := strictMonoOn_projIcc _
  have hlt : ∀ x, (ψ x).dim < 2 → ∀ᶠ t in 𝓝[<] x, ψ t = .region (ψ x).start := fun x hx => by
    refine (tendsto_nhdsWithin_iff.2 ⟨((continuous_projIcc (h := zero_le_one (α := ℝ))).tendsto
      x).mono_left nhdsWithin_le_nhds, ?_⟩).eventually (h.eventually_beside hx).1
    filter_upwards [Ioo_mem_nhdsLT (hIoo x hx).1] with t ht
    exact hmono ⟨ht.1.le, (ht.2.trans (hIoo x hx).2).le⟩ (Ioo_subset_Icc_self (hIoo x hx)) ht.2
  have hgt : ∀ x, (ψ x).dim < 2 → ∀ᶠ t in 𝓝[>] x, ψ t = .region (ψ x).finish := fun x hx => by
    refine (tendsto_nhdsWithin_iff.2 ⟨((continuous_projIcc (h := zero_le_one (α := ℝ))).tendsto
      x).mono_left nhdsWithin_le_nhds, ?_⟩).eventually (h.eventually_beside hx).2
    filter_upwards [Ioo_mem_nhdsGT (hIoo x hx).2] with t ht
    exact hmono (Ioo_subset_Icc_self (hIoo x hx)) ⟨((hIoo x hx).1.trans ht.1).le, ht.2.le⟩ ht.1
  obtain ⟨l, hs, hj, hl, hp⟩ := exists_list_of_segment hfin hreg hlt hgt
    ((eventually_ge_atTop 1).mono h1) _ 0 a rfl (nhdsWithin_le_nhds (hreg 0 a (h0 0 le_rfl)))
  refine ⟨l, ⟨hs, hj, fun p hp => ⟨hIoo _ ?_, (hl p hp).2.2⟩⟩, fun x => ?_⟩
  · rw [(hl p hp).2.1]
    exact (hl p hp).2.2
  · rcases lt_or_ge 0 x with hx | hx
    · exact hp x hx
    · exact (h0 x hx).trans (paint_of_lt fun p hp => hx.trans_lt (hl p hp).1).symm

end IsStringDiagram

end DefectTQFT.StringDiagram
