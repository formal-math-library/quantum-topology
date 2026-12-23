/-
A function on the corners of a nice pair without jumps along one family vanishes.
-/
import Canon.Lemmas.FloerAnalysis.NICE.CellsDomain

/-!
# Functions without jumps along one family

A function on corners that is constant on regions gives one value to every unmarked region of a
nice pair, as the corners of such a region form one orbit.  If it takes the same value on the two
sides of every edge of one family, this value is locally constant on the complement of the other
family.  So it vanishes as soon as every component of that complement has a marked point and the
function vanishes on marked regions.

## Main result

* `FloerAnalysis.Cells.CurvePair.IsNice.eq_zero_of_no_jump`.
-/

noncomputable section

open Set Filter Metric Topology HeegaardFloer HeegaardFloer.CurveFamily

namespace FloerAnalysis.Cells

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}

namespace CurvePair

variable {P : CurvePair S d}

/-- The other end of an edge covers the other side. -/
theorem Covers.flip {e : P.Dart} {c : Bool} {i : Fin d} {θ : ℝ} {v : Bool}
    (h : P.Covers e c i θ v) : P.Covers (P.flipDart e) c i θ (!v) := by
  obtain ⟨rfl, rfl, rfl, u, hu, hθ⟩ := h
  obtain ⟨hc, hv, hi, he⟩ := P.flipDart_spec e
  refine ⟨hc, hv, hi, P.len e - u, ⟨by linarith [hu.2], ?_⟩, ?_⟩
  · rw [P.len_flipDart]
    linarith [hu.1]
  · rw [Circle.exp_add, he, ← hθ, ← Circle.exp_add, farAngle, sgn_not]
    congr 1
    ring

/-- A covered side lies in the region of the covering corner. -/
theorem Covers.side_eq {e : P.Dart} {c : Bool} {i : Fin d} {θ : ℝ} {v : Bool}
    (h : P.Covers e c i θ v) : P.side c i θ v = P.cornerRegion e := by
  obtain ⟨rfl, rfl, rfl, u, hu, hθ⟩ := h
  have h1 := P.side_edge e hu (P.forward e)
  rw [if_pos rfl] at h1
  rw [← h1]
  simp only [side, sidePoint, hθ]

/-- A function constant along `next` is constant on its orbits. -/
theorem apply_eq_of_sameCycle {g : P.Dart → ℤ} (hg : P.dartMap.IsFaceConstant g) {e e' : P.Dart}
    (h : P.dartMap.next.SameCycle e e') : g e' = g e := by
  obtain ⟨k, -, rfl⟩ := h.exists_pow_eq'
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, hg, ih (Equiv.Perm.SameCycle.pow_right
      (Equiv.Perm.SameCycle.refl _ _))]

variable (P)

open Classical in
/-- The value on a region of a function on corners that vanishes on the marked
regions. -/
def regionVal (W : Set S) (g : P.Dart → ℤ) (R : Set S) : ℤ :=
  if h : ∃ a, P.cornerRegion a = R ∧ ¬ P.IsMarked W a then g h.choose else 0

variable {P}

/-- In a nice pair the value on the region of a corner is the value at the corner. -/
theorem IsNice.regionVal_eq [CompactSpace S] {W : Set S} (hn : P.IsNice W) {g : P.Dart → ℤ}
    (hg : P.dartMap.IsFaceConstant g) (hgW : ∀ a, P.IsMarked W a → g a = 0) {q : S} {a : P.Dart}
    (ha : P.cornerRegion a = P.regionOf q) : P.regionVal W g (P.regionOf q) = g a := by
  by_cases hm : P.IsMarked W a
  · rw [regionVal, dif_neg, hgW a hm]
    rintro ⟨b, hb, hbm⟩
    exact hbm (by rwa [IsMarked, hb, ← ha])
  · have h : ∃ b, P.cornerRegion b = P.regionOf q ∧ ¬ P.IsMarked W b := ⟨a, ha, hm⟩
    rw [regionVal, dif_pos h]
    obtain ⟨n, -, -, hball, -⟩ := hn.pow_next_iff hm
    exact apply_eq_of_sameCycle hg
      (P.sameCycle_of_isDisc (x := P.cornerPoint a) hball rfl (h.choose_spec.1.trans ha.symm))

/-- A function without jumps along the family `c` has one value on the two sides of every point
of that family off the other. -/
theorem IsNice.regionVal_side_eq [CompactSpace S] {W : Set S} (hn : P.IsNice W)
    {g : P.Dart → ℤ} (hg : P.dartMap.IsFaceConstant g) (hgW : ∀ a, P.IsMarked W a → g a = 0)
    {c : Bool} (hjump : ∀ a, P.family a = c → g (P.flipDart a) = g a) {i : Fin d} {θ : ℝ}
    (hθ : P.path c i θ ∉ P.crossings) {v w : Bool} {q r : S} (hqo : q ∈ P.off) (hro : r ∈ P.off)
    (hq : P.side c i θ v = P.regionOf q) (hr : P.side c i θ w = P.regionOf r) :
    P.regionVal W g (P.regionOf q) = P.regionVal W g (P.regionOf r) := by
  have hnone : (∀ a u, ¬ P.Covers a c i θ u) → ∀ u z, z ∈ P.off → P.side c i θ u = P.regionOf z →
      P.regionVal W g (P.regionOf z) = 0 := by
    intro hcov u z hz hu
    rw [regionVal, dif_neg]
    rintro ⟨b, hb, hbm⟩
    obtain ⟨n, -, -, hball, -⟩ := hn.pow_next_iff hbm
    have hl := P.label_eq_face_of_isDisc (x := P.cornerPoint b) hball rfl hθ (hu.trans hb.symm)
    obtain ⟨a, ha, -⟩ : b ∈ P.label c i θ u := hl.symm ▸ Equiv.Perm.SameCycle.refl _ b
    exact hcov a u ha
  by_cases hex : ∃ a u, P.Covers a c i θ u
  · obtain ⟨a, u, ha⟩ := hex
    have key : ∀ u' z, P.side c i θ u' = P.regionOf z → P.regionVal W g (P.regionOf z) = g a := by
      intro u' z hz
      by_cases hu : u' = u
      · subst hu
        exact hn.regionVal_eq hg hgW (ha.side_eq.symm.trans hz)
      · obtain rfl : u' = !u := Bool.eq_not.2 hu
        rw [hn.regionVal_eq hg hgW (ha.flip.side_eq.symm.trans hz), hjump a ha.1]
    rw [key v q hq, key w r hr]
  · have hcov : ∀ a u, ¬ P.Covers a c i θ u := fun a u h => hex ⟨a, u, h⟩
    rw [hnone hcov v q hqo hq, hnone hcov w r hro hr]

/-- Near a point off one family a function without jumps along the other has one value, and
there are points off both nearby. -/
theorem IsNice.exists_value_near [CompactSpace S] {W : Set S} (hn : P.IsNice W)
    {g : P.Dart → ℤ} (hg : P.dartMap.IsFaceConstant g) (hgW : ∀ a, P.IsMarked W a → g a = 0)
    {c : Bool} (hjump : ∀ a, P.family a = c → g (P.flipDart a) = g a) {y : S}
    (hy : y ∉ P.union (!c)) :
    (∃ m, ∀ᶠ q in 𝓝 y, q ∈ P.off → P.regionVal W g (P.regionOf q) = m) ∧ y ∈ closure P.off := by
  by_cases hoff : y ∈ P.off
  · refine ⟨⟨P.regionVal W g (P.regionOf y), ?_⟩, subset_closure hoff⟩
    filter_upwards [(P.isOpen_regionOf y).mem_nhds (mem_connectedComponentIn hoff)] with q hq _
    rw [show P.regionOf q = P.regionOf y from (connectedComponentIn_eq hq).symm]
  · have hyc : y ∈ P.union c := by
      rw [P.mem_off_iff] at hoff
      push Not at hoff
      obtain ⟨c', hc'⟩ := hoff
      cases c <;> cases c' <;> simp_all
    have hcr : y ∉ P.crossings := fun h => hy (by cases c; exacts [h.2, h.1])
    obtain ⟨T⟩ := P.nonempty_star (y := y) (by cases c; exacts [Or.inl hyc, Or.inr hyc])
    -- every piece is in the region on a side of the point
    have hpiece : ∀ p ∈ T.pieces, ∀ z ∈ p.1, ∃ i θ v, P.path c i θ = y ∧
        P.side c i θ v = P.regionOf (T.chart.symm z) := by
      intro p hp z hz
      obtain ⟨c', i, θ, v, hθ, -, hev⟩ := T.side_of_not_crossing hcr p hp
      obtain rfl : c' = c := by
        by_contra hne
        exact hy (Bool.eq_not.2 hne ▸ hθ ▸ P.path_mem_union c' i θ)
      refine ⟨i, θ, v, hθ, P.side_eq ((T.convex_fst p hp).isPreconnected.image _
        (T.chart.continuousOn_symm.mono fun w hw => T.mem_target (T.subset_ball p hp hw))) ?_
        ⟨z, hz, rfl⟩ hev⟩
      rintro _ ⟨w, hw, rfl⟩
      exact (T.mem_off_iff w (T.subset_ball p hp hw)).2 ⟨p, hp, hw⟩
    have hsrc : ∀ q ∈ T.chart.source, q ∈ P.off →
        ∃ i θ v, P.path c i θ = y ∧ P.side c i θ v = P.regionOf q := by
      intro q hq hqo
      have hz : T.chart q ∈ ball (0 : ℂ) 1 := T.target_eq ▸ T.chart.map_source hq
      obtain ⟨p, hp, hzp⟩ := (T.mem_off_iff _ hz).1 (by rwa [T.chart.left_inv hq])
      obtain ⟨i, θ, v, hθ, hs⟩ := hpiece p hp _ hzp
      exact ⟨i, θ, v, hθ, by rwa [T.chart.left_inv hq] at hs⟩
    obtain ⟨i, θ, hθ⟩ := P.exists_path_eq hyc
    obtain ⟨p, hp, -, -⟩ := T.exists_side c i θ true (hθ.symm ▸ T.mem_source) (hθ.symm ▸ hcr)
    have hclos : y ∈ closure (T.chart.symm '' p.1) :=
      mem_of_eq_of_mem T.symm_zero.symm (mem_closure_image
        (T.chart.continuousAt_symm (T.mem_target (mem_ball_self one_pos)))
        (T.zero_mem_closure p hp))
    have hsub : T.chart.symm '' p.1 ⊆ P.off := by
      rintro _ ⟨w, hw, rfl⟩
      exact (T.mem_off_iff w (T.subset_ball p hp hw)).2 ⟨p, hp, hw⟩
    obtain ⟨r, hr, hro⟩ : ∃ r ∈ T.chart.source, r ∈ P.off := by
      obtain ⟨r, h1, h2⟩ := mem_closure_iff.1 hclos _ T.chart.open_source T.mem_source
      exact ⟨r, h1, hsub h2⟩
    refine ⟨⟨P.regionVal W g (P.regionOf r), ?_⟩, closure_mono hsub hclos⟩
    filter_upwards [T.chart.open_source.mem_nhds T.mem_source] with q hq hqo
    obtain ⟨i, θ, v, hθ, hs⟩ := hsrc q hq hqo
    obtain ⟨i', θ', w, hθ', hs'⟩ := hsrc r hr hro
    obtain ⟨rfl, hexp⟩ := P.eq_of_path_eq (hθ'.trans hθ.symm)
    have : P.side c i' θ' w = P.side c i' θ w := by simp only [side, sidePoint, hexp]
    exact hn.regionVal_side_eq hg hgW hjump (hθ ▸ hcr) hqo hro hs (this.symm.trans hs')

/-- **No jump along one family forces zero.**  In a nice pair in which every component of the
complement of the family `!c` has a marked point, a function on corners that is constant on
regions, vanishes on marked regions and does not jump along the family `c` is zero. -/
theorem IsNice.eq_zero_of_no_jump [CompactSpace S] {W : Set S} (hn : P.IsNice W) (hW : W ⊆ P.off)
    {c : Bool}
    (hcomp : ∀ q ∉ P.union (!c), ∃ w ∈ W, w ∈ connectedComponentIn (P.union (!c))ᶜ q)
    {g : P.Dart → ℤ} (hg : P.dartMap.IsFaceConstant g) (hgW : ∀ a, P.IsMarked W a → g a = 0)
    (hjump : ∀ a, P.family a = c → g (P.flipDart a) = g a) : g = 0 := by
  funext a
  set O := (P.union (!c))ᶜ
  have hoffO : P.off ⊆ O := fun q hq => (P.mem_off_iff.1 hq) (!c)
  set A : ℤ → Set S := fun m => {y | ∀ᶠ q in 𝓝 y, q ∈ P.off → P.regionVal W g (P.regionOf q) = m}
  have hA : ∀ m, IsOpen (A m) := fun m => isOpen_setOfPred_eventually_nhds
  have hdisj : ∀ m m' y, y ∈ O → y ∈ A m → y ∈ A m' → m = m' := fun m m' y hy hm hm' => by
    obtain ⟨q, h, hq⟩ :=
      mem_closure_iff_nhds.1 (hn.exists_value_near hg hgW hjump hy).2 _ (hm.and hm')
    exact (h.1 hq).symm.trans (h.2 hq)
  obtain ⟨w, hw, hwC⟩ := hcomp _ (hoffO (P.cornerPoint_mem_off a))
  set C := connectedComponentIn O (P.cornerPoint a)
  have hval : ∀ m, P.cornerPoint a ∈ A m → m = g a := fun m hm =>
    (hm.self_of_nhds (P.cornerPoint_mem_off a)).symm.trans (hn.regionVal_eq hg hgW rfl)
  have hwA : ∀ m, w ∈ A m → m = 0 := fun m hm => by
    rw [← hm.self_of_nhds (hW hw)]
    rw [regionVal, dif_neg]
    rintro ⟨b, hb, hbm⟩
    refine hbm (not_disjoint_iff.2 ⟨w, ?_, hw⟩)
    rw [hb]
    exact mem_connectedComponentIn (hW hw)
  show g a = 0
  by_contra hne
  have hmem : P.cornerPoint a ∈ C := mem_connectedComponentIn (hoffO (P.cornerPoint_mem_off a))
  have hCO : C ⊆ O := connectedComponentIn_subset _ _
  obtain ⟨m, hm⟩ := (hn.exists_value_near hg hgW hjump (hCO hmem)).1
  obtain rfl := hval m hm
  obtain ⟨m', hm'⟩ := (hn.exists_value_near hg hgW hjump (hCO hwC)).1
  obtain rfl := hwA m' hm'
  obtain ⟨y, hy, hy1, hy2⟩ :=
    isPreconnected_connectedComponentIn (A (g a)) (⋃ (m) (_ : m ≠ g a), A m) (hA _)
      (isOpen_iUnion fun m => isOpen_iUnion fun _ => hA m)
      (fun y hy => by
        obtain ⟨m, hm⟩ := (hn.exists_value_near hg hgW hjump (hCO hy)).1
        by_cases h : m = g a
        · exact Or.inl (h ▸ hm)
        · exact Or.inr (mem_iUnion₂.2 ⟨m, h, hm⟩))
      ⟨_, hmem, hm⟩ ⟨w, hwC, mem_iUnion₂.2 ⟨0, fun h => hne h.symm, hm'⟩⟩
  obtain ⟨m, hm0, hym⟩ := mem_iUnion₂.1 hy2
  exact hm0 (hdisj _ _ y (hCO hy) hym hy1)

end CurvePair

end FloerAnalysis.Cells
