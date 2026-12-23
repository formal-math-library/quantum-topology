/-
Space around a line with surfaces ending on it, as a decorated 3-manifold.
-/
import Canon.AlgebraicTopology.TQFT.Defect.Decorated
import Canon.DefectTQFT.Gray.Diagram
import Canon.Lemmas.TQFT.Defect.Examples
import Canon.Lemmas.TQFT.Defect.FoldingChain
import Canon.Lemmas.TQFT.Defect.StarCharts

/-!
# The surroundings of a line

Space with the last axis as a line and with half planes ending on it, the book
`OrientedStratified.BookSpace`, is the standard neighbourhood of a line in a stratified 3-manifold.
Here its bulk strata are found, and what the loop around the line reads if the pages carry the
surfaces of a closed word.

## Main results

* `Supplements.GrayDiagram.sourceTarget_page`: the bulk strata on the two sides of a page.
* `Supplements.GrayDiagram.foldingMap_labels`: the word read around the line.
* `Supplements.GrayDiagram.exists_labels`: the strata can be labelled compatibly.
-/

noncomputable section

namespace Supplements.GrayDiagram

open Set Filter Topology TopologicalSpace SignedModel DefectTQFT OrientedStratified
open OrientedStratified.Stratification OrientedStratified.Stratification.Book
open OrientedStratified.Sanity (bookPage bookSpine bookPage_injective)
open scoped Real

section Sectors

variable {p : ℕ} (ε : Fin p → ℤˣ) (η : ℤˣ)

/-- The chart `(x, y, exp z)` is a star chart at each point of the axis. -/
theorem isStarChart {x : Euc 3} (hx : x ∈ BookSpace.axis) :
    (BookSpace.strat ε η).toHalf.IsStarChart ε η x BookSpace.chart where
  positive := ⟨BookSpace.chart_mem ε η, BookSpace.mem_chart_source x, fun _ _ => rfl⟩
  mem_axis := hx
  line_iff _ _ := BookSpace.mem_stratum_one
  sheet_iff _ _ := BookSpace.mem_stratum_two
  bulk_iff _ _ := BookSpace.mem_stratum_three
  line_coords _ _ hy :=
    let ⟨c, hc, hyc, h⟩ := BookSpace.exists_line_coords ε η hy
    ⟨hy, c, hc, hyc, Eventually.of_forall h⟩
  sheet_coords _ _ α hy :=
    let ⟨hy2, c, hc, hyc, h⟩ := BookSpace.exists_page_coords ε η (α := α) hy
    ⟨hy2, c, hc, hyc, Eventually.of_forall h⟩
  bulk_coords _ _ hy :=
    let ⟨c, hc, hyc, h⟩ := BookSpace.exists_bulk_coords ε η hy
    ⟨hy, c, hc, hyc, Eventually.of_forall fun z => by rw [h z]; exact ⟨rfl, rfl⟩⟩

/-- Space with a book is admissible. -/
theorem isAdmissible : (BookSpace.strat ε η).toHalf.IsAdmissible :=
  isAdmissible_of_starCharts (BookSpace.stratum_zero ε η) fun y =>
    ⟨0, p, ε, η, _, isStarChart ε η ⟨rfl, rfl⟩, BookSpace.mem_chart_source y⟩

theorem coords_chart (y : Euc 3) : coords BookSpace.chart y = ![y 0, y 1, Real.exp (y 2)] := by
  ext i
  fin_cases i <;> rfl

theorem coords_point (a b c : ℝ) :
    coords BookSpace.chart (BookSpace.point a b c) = ![a, b, Real.exp c] := by
  simp [coords_chart, BookSpace.point]

/-- The region between two neighbouring pages is connected. -/
theorem isPreconnected_wedge (m : ℤ) :
    IsPreconnected {y : Euc 3 | InWedge p (sectorAt p m) (coords BookSpace.chart y)} := by
  have h : {y : Euc 3 | InWedge p (sectorAt p m) (coords BookSpace.chart y)} =
      (fun v : ℝ × ℝ × ℝ => BookSpace.point (v.1 * Real.cos (sectorAt p m + v.2.1))
        (v.1 * Real.sin (sectorAt p m + v.2.1)) v.2.2) ''
          (Ioi (0 : ℝ) ×ˢ (Ioo (-(π / p)) (π / p) ×ˢ univ)) := by
    ext y
    constructor
    · intro hy
      obtain ⟨r, hr, s, hs, e⟩ := InWedge.eq_polar hy
      refine ⟨(r, s, y 2), ⟨hr, hs, trivial⟩, PiLp.ext fun i => ?_⟩
      have e0 := congrFun e 0
      have e1 := congrFun e 1
      simp only [coords_chart, polar, Matrix.cons_val_zero, Matrix.cons_val_one] at e0 e1
      fin_cases i <;> simp [BookSpace.point, e0, e1]
    · rintro ⟨⟨r, s, z⟩, ⟨hr, hs, -⟩, rfl⟩
      show InWedge p _ (coords BookSpace.chart _)
      rw [coords_point]
      exact inWedge_polar hr (abs_lt.2 hs)
  rw [h]
  exact ((convex_Ioi (0 : ℝ)).isPreconnected.prod
    ((convex_Ioo _ _).isPreconnected.prod isPreconnected_univ)).image _
      (BookSpace.continuous_point (by fun_prop) (by fun_prop) (by fun_prop)).continuousOn

/-- A point in the middle of the region after page `m`. -/
def sectorPoint (p : ℕ) (m : ℤ) : Euc 3 :=
  BookSpace.point (1 * Real.cos (sectorAt p m + 0)) (1 * Real.sin (sectorAt p m + 0)) 0

theorem inWedge_sectorPoint (hp : 0 < p) (m : ℤ) :
    InWedge p (sectorAt p m) (coords BookSpace.chart (sectorPoint p m)) := by
  rw [sectorPoint, coords_point]
  exact inWedge_polar one_pos (by rw [abs_zero]; positivity)

theorem sectorPoint_mem_stratum (hp : 0 < p) (m : ℤ) :
    sectorPoint p m ∈ (BookSpace.strat ε η).toHalf.stratum 3 :=
  (isStarChart ε η (x := 0) ⟨rfl, rfl⟩).bulk_of_inWedge (BookSpace.mem_chart_source _)
    (inWedge_sectorPoint hp m)

/-- The region after page `m` as a bulk stratum. -/
def sector (hp : 0 < p) (m : ℤ) : (BookSpace.strat ε η).toHalf.strataOfDim 3 :=
  ⟨_, mem_strataOfDim (sectorPoint_mem_stratum ε η hp m)⟩

theorem mem_sector_iff (hp : 0 < p) (m : ℤ) (y : Euc 3) :
    y ∈ (sector ε η hp m).1 ↔ InWedge p (sectorAt p m) (coords BookSpace.chart y) := by
  have hstar := isStarChart ε η (x := 0) ⟨rfl, rfl⟩
  refine ⟨fun hy => ?_, fun hy => (isPreconnected_wedge m).subset_connectedComponentIn
    (inWedge_sectorPoint hp m) (fun z hz => hstar.bulk_of_inWedge (BookSpace.mem_chart_source z) hz)
    hy⟩
  have hshift (i : ℤ) : sectorAt p i = sectorAt p 0 + pageAt p i := by
    rw [sectorAt_eq p 0 i, sub_zero]
  have hc : Continuous (coords BookSpace.chart) := by
    rw [show coords BookSpace.chart = fun y : Euc 3 => ![y 0, y 1, Real.exp (y 2)] from
      funext coords_chart]
    refine continuous_pi fun i => ?_
    fin_cases i
    exacts [BookSpace.continuous_apply3 0, BookSpace.continuous_apply3 1,
      Real.continuous_exp.comp (BookSpace.continuous_apply3 2)]
  rw [hshift]
  refine subset_inWedge ((isPreconnected_of_mem_strataOfDim (sector ε η hp m).2).image _
    hc.continuousOn) (mem_image_of_mem _ (mem_connectedComponentIn
      (sectorPoint_mem_stratum ε η hp m))) (hshift m ▸ inWedge_sectorPoint hp m) ?_ _
      (mem_image_of_mem _ hy)
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨h1, h2⟩ := (hstar.bulk_iff_page (BookSpace.mem_chart_source z)).1
    (subset_stratum_of_mem_strataOfDim (sector ε η hp m).2 hz)
  obtain ⟨k, hk⟩ := exists_sector hp h1 (h2 hp)
  exact ⟨k, hshift k ▸ hk⟩

/-- The regions after different pages are different. -/
theorem dvd_of_sector_eq (hp : 0 < p) {m m' : ℤ} (h : sector ε η hp m = sector ε η hp m') :
    (p : ℤ) ∣ m' - m :=
  dvd_of_inWedge (inWedge_sectorPoint hp m) ((mem_sector_iff ε η hp m' _).1
    (h ▸ (mem_sector_iff ε η hp m _).2 (inWedge_sectorPoint hp m))) (sectorAt_eq p m m')

/-- A page taken with its sign leads from the region after it to the region before it. -/
theorem sourceTarget_page (hp : 0 < p) (m : ℤ) :
    sourceTarget (isAdmissible ε η) (bookPage ε η (index hp m), ε (index hp m)) =
      (sector ε η hp m, sector ε η hp (m - 1)) := by
  let y : Euc 3 := BookSpace.point (1 * Real.cos (pageAt p m)) (1 * Real.sin (pageAt p m)) 0
  have hy : OnPageAt p m (coords BookSpace.chart y) := by
    rw [coords_point]
    exact onPageAt_polar hp m one_pos _
  obtain ⟨e, he, hco⟩ := (isStarChart ε η (x := 0) ⟨rfl, rfl⟩).exists_wallChart hp m
    (BookSpace.mem_chart_source y) hy
  refine (sourceTarget_eq_iff _ _ _).2 ⟨(bookPage ε η _).2, (sector ε η hp m).2,
    (sector ε η hp (m - 1)).2, y, hy.onPage hp, e, he, ?_⟩
  filter_upwards [(continuousAt_coords (BookSpace.mem_chart_source y)).eventually
    ((isOpen_inWedge p _).mem_nhds hy.1)] with z hz
  rw [hco, toWall_apply_zero, neg_lt_zero, Left.neg_pos_iff]
  exact ⟨fun h => (mem_sector_iff ε η hp m z).2 (inWedge_next hz h),
    fun h => (mem_sector_iff ε η hp (m - 1) z).2 (inWedge_prev hz h)⟩

/-- Every surface stratum is a page. -/
theorem exists_eq_page (T : (BookSpace.strat ε η).toHalf.strataOfDim 2) :
    ∃ α, T = bookPage ε η α := by
  obtain ⟨x, hx, hT⟩ := T.2
  obtain ⟨α, hα⟩ := BookSpace.mem_stratum_two.1 hx
  exact ⟨α, Subtype.ext (eq_of_mem_strataOfDim T.2 (bookPage ε η α).2
    (hT ▸ mem_connectedComponentIn hx) hα)⟩

/-- The axis is the only line stratum. -/
theorem eq_spine (s : (BookSpace.strat ε η).toHalf.strataOfDim 1) : s = bookSpine ε η := by
  obtain ⟨x, hx, hs⟩ := s.2
  exact Subtype.ext (eq_of_mem_strataOfDim s.2 (bookSpine ε η).2
    (hs ▸ mem_connectedComponentIn hx) (BookSpace.mem_stratum_one.1 hx))

/-- The loop around the axis reads the pages, or a bulk stratum if there are none. -/
theorem foldingMap_spine :
    (p ≠ 0 → foldingMap (isAdmissible ε η) (bookSpine ε η) = .inr (loopWord ε η (bookPage ε η))) ∧
      (p = 0 → ∃ β, foldingMap (isAdmissible ε η) (bookSpine ε η) = .inl β) := by
  have hstar := isStarChart ε η (x := 0) ⟨rfl, rfl⟩
  refine ⟨fun hp => (foldingMap_eq_iff _ _ _).2 ⟨(bookSpine ε η).2, 0, ⟨rfl, rfl⟩, p, ε, η, _, hstar,
    .inr ⟨hp, fun α => BookSpace.page α, fun α => (bookPage ε η α).2, ?_,
      Eventually.of_forall fun y α h => h⟩⟩, fun hp => ?_⟩
  · rw [Sum.map_inr]
    refine congrArg Sum.inr ?_
    simp only [loopWord]
    split_ifs <;>
      simp [Cycle.map_coe, List.map_ofFn, List.map_reverse, Function.comp_def, bookPage]
  · obtain ⟨q, ε', η', e, he, ⟨-, β, -, hw, -⟩ | ⟨hq, -⟩⟩ :=
      (isFolding_foldingMap (isAdmissible ε η) (bookSpine ε η)).foldsAt (isAdmissible ε η)
        (show (0 : Euc 3) ∈ (bookSpine ε η).1 from ⟨rfl, rfl⟩)
    · cases h : foldingMap (isAdmissible ε η) (bookSpine ε η) with
      | inl β => exact ⟨β, rfl⟩
      | inr c => rw [h] at hw; exact absurd hw Sum.inr_ne_inl
    · exact absurd ((he.card_eq hstar).trans hp) hq

end Sectors

section Labels

variable {D : DefectData₃.{0}} {a : D.D3}

/-- The signs of pages that show the oriented surfaces of `w`, in coordinates (radius, height). -/
def pageSigns (w : SurfaceWord D a a) (α : Fin w.letters.length) : ℤˣ := -(w.letters.get α).2

/-- If the pages carry the surfaces of `w`, counterclockwise, the positive loop around the axis reads
`w` if the axis points up and `w` reversed if it points down. -/
theorem foldingMap_labels (w : SurfaceWord D a a) (η : ℤˣ)
    {bulk : (BookSpace.strat (pageSigns w) η).toHalf.strataOfDim 3 → D.D3}
    {surface : (BookSpace.strat (pageSigns w) η).toHalf.strataOfDim 2 → D.D2}
    (hs : ∀ α, surface (bookPage _ η α) = (w.letters.get α).1)
    (hb : w.letters = [] → ∀ β, bulk β = a) :
    (foldingMap (isAdmissible (pageSigns w) η) (bookSpine _ η)).map bulk
        (Cycle.map (Prod.map surface id)) = if η = 1 then w.around else w.reverse.around := by
  by_cases hne : w.letters = []
  · obtain ⟨β, h⟩ := (foldingMap_spine (pageSigns w) η).2 (by simp [hne])
    have h₁ : w.around = .inl a := if_pos (by simp [hne])
    have h₂ : w.reverse.around = .inl a := if_pos (by simp [SurfaceWord.reverse, hne])
    rw [h, Sum.map_inl, hb hne, h₁, h₂, ite_self]
  · have h₁ : w.around = .inr ↑w.letters := if_neg (by simpa using hne)
    have h₂ : w.reverse.around = .inr ↑(w.letters.map fun x => (x.1, -x.2)).reverse :=
      if_neg (by simpa [SurfaceWord.reverse] using hne)
    have e : (List.ofFn fun α => (bookPage (pageSigns w) η α, -(pageSigns w α * η))).map
        (Prod.map surface id) = w.letters.map fun x => (x.1, x.2 * η) := by
      rw [List.map_ofFn]
      conv_rhs => rw [← List.ofFn_get w.letters, List.map_ofFn]
      exact congrArg List.ofFn (funext fun α => Prod.ext (hs α) (by simp [pageSigns]))
    rw [(foldingMap_spine (pageSigns w) η).1 (by simpa using hne), Sum.map_inr, h₁, h₂, loopWord]
    rcases Int.units_eq_one_or η with rfl | rfl
    · simp only [if_true, Cycle.map_coe]
      rw [e]
      simp
    · simp only [show ¬(-1 : ℤˣ) = 1 by decide, if_false, Cycle.map_coe, List.map_reverse]
      rw [e]
      simp

/-- In a composable list of oriented surfaces each begins where the preceding one ends. -/
theorem signedEnd_getElem : ∀ {a b : D.D3} {l : List (D.D2 × ℤˣ)}, IsChainFrom D a l b →
    (∀ h : 0 < l.length, DefectData₃.signedEnd D.source D.target l[0] = a ∧
      DefectData₃.signedEnd D.target D.source (l[l.length - 1]) = b) ∧
    ∀ (i : ℕ) (h : i + 1 < l.length), DefectData₃.signedEnd D.source D.target l[i + 1] =
      DefectData₃.signedEnd D.target D.source l[i]
  | _, _, [], _ => ⟨fun h => absurd h (by simp), fun i h => absurd h (by simp)⟩
  | _, _, [x], h => ⟨fun _ => h, fun i h => absurd h (by simp)⟩
  | _, _, x :: y :: l, h => by
    obtain ⟨h₁, h₂⟩ := signedEnd_getElem h.2
    refine ⟨fun _ => ⟨h.1, by simpa using (h₁ (by simp)).2⟩, fun i hi => ?_⟩
    cases i with
    | zero => exact (h₁ (by simp)).1
    | succ i => exact h₂ i (by simpa using hi)

/-- In a closed word each surface begins where the preceding one ends, also around the circle. -/
theorem signedEnd_index (w : SurfaceWord D a a) (hp : 0 < w.letters.length) (m : ℤ) :
    DefectData₃.signedEnd D.source D.target (w.letters.get (index hp m)) =
      DefectData₃.signedEnd D.target D.source (w.letters.get (index hp (m - 1))) := by
  obtain ⟨h₁, h₂⟩ := signedEnd_getElem w.isChain
  have hr := Int.emod_nonneg m (show (w.letters.length : ℤ) ≠ 0 by omega)
  have hr' := Int.emod_lt_of_pos m (show (0 : ℤ) < w.letters.length by omega)
  have hm := Int.emod_add_mul_ediv m w.letters.length
  rcases eq_or_lt_of_le hr with h | h
  · have e : (m - 1) % (w.letters.length : ℤ) = w.letters.length - 1 := by
      rw [show m - 1 = ((w.letters.length : ℤ) - 1) + w.letters.length * (m / w.letters.length - 1) by
        linear_combination -h - hm, Int.add_mul_emod_self_left]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    have e₁ : (index hp m).1 = 0 := by simp [index, ← h]
    have e₂ : (index hp (m - 1)).1 = w.letters.length - 1 := by
      simp only [index, e]
      omega
    simp only [List.get_eq_getElem, e₁, e₂]
    exact (h₁ hp).1.trans (h₁ hp).2.symm
  · have e : (m - 1) % (w.letters.length : ℤ) = m % w.letters.length - 1 := by
      rw [show m - 1 = (m % w.letters.length - 1) + w.letters.length * (m / w.letters.length) by
        linear_combination -hm, Int.add_mul_emod_self_left]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    have e₁ : (index hp m).1 = (index hp (m - 1)).1 + 1 := by
      simp only [index, e]
      omega
    simp only [List.get_eq_getElem, e₁]
    exact h₂ _ (e₁ ▸ (index hp m).2)

open Classical in
/-- The bulk strata between the surfaces of a closed word can be labelled with their sources and
targets. -/
theorem exists_labels (w : SurfaceWord D a a) (η : ℤˣ) :
    ∃ (bulk : (BookSpace.strat (pageSigns w) η).toHalf.strataOfDim 3 → D.D3)
      (surface : (BookSpace.strat (pageSigns w) η).toHalf.strataOfDim 2 → D.D2),
      (∀ α, surface (bookPage _ η α) = (w.letters.get α).1) ∧
        (w.letters = [] → ∀ β, bulk β = a) ∧
        ∀ T, Prod.map bulk bulk (sourceTarget (isAdmissible (pageSigns w) η) (T, 1)) =
          (D.source (surface T), D.target (surface T)) := by
  choose page hpage using exists_eq_page (pageSigns w) η
  have hs (α : Fin w.letters.length) :
      (w.letters.get (page (bookPage _ η α))).1 = (w.letters.get α).1 := by
    rw [bookPage_injective _ _ (hpage _).symm]
  let bulk (β : (BookSpace.strat (pageSigns w) η).toHalf.strataOfDim 3) : D.D3 :=
    if h : ∃ (hp : 0 < w.letters.length) (m : ℤ), β = sector _ _ hp m then
      DefectData₃.signedEnd D.target D.source (w.letters.get (index h.choose h.choose_spec.choose))
    else a
  have hbulk (hp : 0 < w.letters.length) (m : ℤ) : bulk (sector _ _ hp m) =
      DefectData₃.signedEnd D.target D.source (w.letters.get (index hp m)) := by
    have h : ∃ (hp : 0 < w.letters.length) (m' : ℤ),
      sector (pageSigns w) η hp m = sector _ _ hp m' := ⟨hp, m, rfl⟩
    refine (dif_pos h).trans ?_
    rw [index_congr hp (dvd_of_sector_eq _ _ hp h.choose_spec.choose_spec)]
  refine ⟨bulk, fun T => (w.letters.get (page T)).1, hs,
    fun h β => dif_neg fun ⟨hp, _⟩ => by simp [h] at hp, fun T => ?_⟩
  obtain ⟨α, rfl⟩ := exists_eq_page _ _ T
  have hp : 0 < w.letters.length := Nat.zero_lt_of_lt α.2
  have h := sourceTarget_page (pageSigns w) η hp α
  have h₁ := hbulk hp α
  have h₂ := (hbulk hp (α - 1)).trans (signedEnd_index w hp α).symm
  rw [index_natCast] at h h₁ h₂
  simp only [hs, DefectData₃.signedEnd] at h₁ h₂ ⊢
  rcases Int.units_eq_one_or (w.letters.get α).2 with hx | hx
  · rw [pageSigns, hx, sourceTarget_neg] at h
    rw [Prod.swap_eq_iff_eq_swap.1 h, Prod.swap_prod_mk, Prod.map_apply, h₁, h₂, hx, if_pos rfl,
      if_pos rfl]
  · rw [pageSigns, hx, neg_neg] at h
    rw [h, Prod.map_apply, h₁, h₂, hx, if_neg (by decide), if_neg (by decide)]

end Labels

end Supplements.GrayDiagram
