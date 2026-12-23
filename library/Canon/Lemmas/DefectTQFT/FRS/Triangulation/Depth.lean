/-
The depths of the parts of a network whose boundary is shifted into a collar.
-/
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Basic
import Canon.Lemmas.DefectTQFT.FRS.Triangulation.Lines

/-!
# The depths of the parts of a network

The shadow of a network of the prescription meets the collar of depth `1` only in the ribbons of
boundary modules, which lie on its inner edge, in the ribbons of boundary fields, which lie outside
of it, and in the coupons of the boundary, which lie across.

## Main results

* `DefectTQFT.FRS.Network.IsShiftedBoundary.depth_boundaryLeg_lt_one`
* `DefectTQFT.FRS.Network.IsShiftedBoundary.one_lt_depth_plaque`
* `DefectTQFT.FRS.Network.IsShiftedBoundary.one_lt_depth_line`
-/

open CategoryTheory MonoidalCategory MonObj Set
open RibbonGraphB (level unitSquare)
open scoped ContDiff Manifold

noncomputable section

universe w v u

namespace DefectTQFT.FRS.Network

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {N : Network X}
  {c : Fin N.graph.coupons} {r : Fin N.graph.ribbons}

/-- Two neighbouring ribbons sit on their base from left to right. -/
theorem exists_places {top : Bool} {β β' : Fin N.graph.ribbons × Bool}
    {l : List (Fin N.graph.ribbons × Bool)} (h : N.graph.legs c top = β :: β' :: l) :
    ∃ x ∈ Ioo (0 : ℝ) 1, ∃ x' ∈ Ioo (0 : ℝ) 1, x < x' ∧
      (N.strand β.1 (level β.2)).1 = N.plaque c (x, level top) ∧
      (N.strand β'.1 (level β'.2)).1 = N.plaque c (x', level top) := by
  obtain ⟨xs, hs, hI, hF⟩ := N.legs_attached c top
  rw [h] at hF
  obtain ⟨x, _, h₁, hF₁, rfl⟩ := List.forall₂_cons_left_iff.1 hF
  obtain ⟨x', _, h₂, -, rfl⟩ := List.forall₂_cons_left_iff.1 hF₁
  rw [List.sortedLT_iff_pairwise] at hs
  exact ⟨x, hI x (by simp), x', hI x' (by simp), (List.pairwise_cons.1 hs).1 x' (by simp),
    congrArg Prod.fst h₁.1, congrArg Prod.fst h₂.1⟩

namespace IsShiftedBoundary

variable {d : X.carrier → ℝ} {π : X.carrier → X.carrier} (hS : N.IsShiftedBoundary d π)
  (hA : N.IsAssembled)

include hS

/-- The place where a coupon of the boundary crosses the edge of the collar is that of the ribbon
of the boundary module. -/
theorem depth_eq_one {x₀ x : ℝ} {top i : Bool} (hx₀ : CrossesAt d (N.plaque c) x₀)
    (hx : x ∈ Ioo (0 : ℝ) 1) (hr : N.EndsAsModule r)
    (h : (N.strand r (level i)).1 = N.plaque c (x, level top)) : x = x₀ := by
  have h1 := hS.2.1 r hr (level i) (by cases i <;> simp [level])
  rw [h] at h1
  exact (hx₀ (x, level top) ⟨Ioo_subset_Icc_self hx, by cases top <;> simp [level]⟩).1.1 h1

include hA

/-- **The ribbon of a boundary field is in the collar.** -/
theorem depth_boundaryLeg_lt_one {h : X.carrier → ℝ} (hP : N.IsPlacedIn h) (hc : IsCollar d π)
    {b : X.Bdry} (hr : N.IsBoundaryLeg b r) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    d (N.strand r s).1 < 1 := by
  have hsl := (hP.1 r hr.isPlanar).1
  obtain ⟨c, hk, hl⟩ := id hr
  obtain ⟨m, u, -, hl', -, hm, -, -⟩ := hA.legs_boundaryField hk
  obtain ⟨x₀, -, hx₀, -⟩ := hS.2.2.1 c (.inr ⟨b, hk⟩)
  obtain ⟨x, hx, x', hx', hlt, e, e'⟩ := exists_places hl'
  obtain rfl : r = u := by simpa [hl'] using hl.symm
  have hend : d (N.strand r 1).1 < 1 := by
    rw [show (1 : ℝ) = level true from rfl, e']
    exact (hx₀ _ ⟨Ioo_subset_Icc_self hx', by simp [level]⟩).2.2
      (hS.depth_eq_one hx₀ hx hm e ▸ hlt)
  have hne : ∀ t ∈ Icc (0 : ℝ) 1, d (N.strand r t).1 ≠ 1 := by
    intro t ht h1
    rcases hS.1 _ h1 with ⟨r', hr', t', ht', e⟩ | ⟨c', -, q, hq, e⟩
    · obtain rfl := (N.strand_injective r' r t' ht' t ht (Prod.ext e
        (((hP.1 r' hr'.isLine.1).1 t' ht').trans (hsl t ht).symm))).1
      exact hr'.isLine.2 b hr
    · obtain ⟨i, top, -, rfl, -⟩ := N.strand_plaque r c' t ht q hq (Prod.ext e.symm (hsl t ht))
      cases i
      · rw [show N.strand r (level false) = _ from (hP.2.2.1 b r hr).1,
          (hc.1.eq_zero_iff _).2 (X.bdryPt_boundary b)] at h1
        exact zero_ne_one h1
      · exact hend.ne h1
  have hcont : ContinuousOn (fun t => d (N.strand r t).1) (Icc 0 1) :=
    hc.1.contMDiff.continuous.comp_continuousOn
      (continuous_fst.comp_continuousOn (N.strand_contMDiffOn r).continuousOn)
  by_contra! hge
  obtain ⟨t, ht, e⟩ := isPreconnected_Icc.intermediate_value (right_mem_Icc.2 zero_le_one) hs
    hcont ⟨hend.le, hge⟩
  exact hne t ht e

/-- **The inner coupons are beyond the collar.** -/
theorem one_lt_depth_plaque {h : X.carrier → ℝ} (hP : N.IsPlacedIn h)
    (hk : ¬ N.IsOuter c)
    {q : ℝ × ℝ} (hq : q ∈ unitSquare) : 1 < d (N.plaque c q) := by
  by_contra! hd
  have hend : ∀ {r : Fin N.graph.ribbons}, N.IsPlanar r → N.plaque c q ∈
      (fun s => (N.strand r s).1) '' Icc 0 1 → ∃ i top, (r, i) ∈ N.graph.legs c top := by
    rintro r hr ⟨s, hs, e⟩
    obtain ⟨i, top, h, -⟩ := N.strand_plaque r c s hs q hq (Prod.ext e ((hP.1 r hr).1 s hs))
    exact ⟨i, top, h⟩
  rcases hS.2.2.2.2 _ ⟨.inl (mem_iUnion.2 ⟨c, mem_image_of_mem _ hq⟩), hd⟩ with
    (⟨r, hr, h⟩ | ⟨c', hc', q', hq', e⟩) | ⟨b, r, hr, h⟩
  · obtain ⟨i, top, h⟩ := hend hr.isLine.1 h
    have hi := hA.snd_eq h
    cases top
    · obtain rfl : i = true := hi
      exact hk (hr.isOuter h)
    · obtain rfl : i = false := hi
      exact hk (hA.isOuter_of_root hr h)
  · exact hk ((N.plaque_injective c' c q' hq' q hq e).1 ▸ hc')
  · obtain ⟨i, top, h⟩ := hend hr.isPlanar h
    have hi := hA.snd_eq h
    cases top
    · obtain rfl : i = true := hi
      obtain ⟨c', hk', hc'⟩ := hr
      exact hk (.inr ⟨b, (legs_eq_of_mem (List.mem_of_getElem? hc') h).1 ▸ hk'⟩)
    · obtain rfl : i = false := hi
      exact ((hA.2.2.2.2.2 r false).2 ⟨rfl, .inr ⟨b, hr⟩⟩).2 c true h

/-- **The inner ribbons are beyond the collar.** -/
theorem one_lt_depth_line {h : X.carrier → ℝ} (hP : N.IsPlacedIn h) (hr : N.IsLine r)
    (hm : ¬ N.EndsAsModule r) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 1 < d (N.strand r s).1 := by
  by_contra! hd
  have hsl := (hP.1 r hr.1).1
  have hne : ∀ {r'}, N.IsPlanar r' → (N.strand r s).1 ∈ (fun s => (N.strand r' s).1) '' Icc 0 1 →
      r' = r := by
    rintro r' hr' ⟨s', hs', e⟩
    exact (N.strand_injective r' r s' hs' s hs (Prod.ext e
      (((hP.1 r' hr').1 s' hs').trans (hsl s hs).symm))).1
  rcases hS.2.2.2.2 _ ⟨.inr (mem_iUnion₂.2 ⟨r, hr.1, mem_image_of_mem _ hs⟩), hd⟩ with
    (⟨r', hr', h⟩ | ⟨c, hc, q, hq, e⟩) | ⟨b, r', hr', h⟩
  · exact hm (hne hr'.isLine.1 h ▸ hr')
  · obtain ⟨i, top, h, rfl, -⟩ := N.strand_plaque r c s hs q hq (Prod.ext e.symm (hsl s hs))
    obtain ⟨x₀, -, hx₀, -⟩ := hS.2.2.1 c hc
    have hi := hA.snd_eq h
    rcases hc with ⟨y, hk⟩ | ⟨b, hk⟩
    · obtain ⟨m, a, m', hl, hl', hm₁, -, hm₂⟩ := hA.legs_boundaryVertex hk
      cases top
      · simp only [hl, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
        exact hm (h.1 ▸ hm₁)
      · simp only [hl', List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, -⟩
        · obtain ⟨x, hx, x', hx', hlt, e, e'⟩ := exists_places hl'
          rw [e] at hd
          have hq : (x, level true) ∈ unitSquare := ⟨Ioo_subset_Icc_self hx, by simp [level]⟩
          have hlt' := hS.depth_eq_one hx₀ hx' hm₂ e' ▸ hlt
          rcases hd.lt_or_eq with h | h
          · exact ((hx₀ _ hq).2.1 h).not_gt hlt'
          · exact hlt'.ne ((hx₀ _ hq).1.1 h)
        · exact hm hm₂
    · obtain ⟨m, u, m', hl, hl', hm₁, hu, hm₂⟩ := hA.legs_boundaryField hk
      cases top
      · simp only [hl, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
        rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩
        exacts [hm hm₁, hr.2 b hu]
      · simp only [hl', List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
        exact hm (h.1 ▸ hm₂)
  · exact hr.2 b (hne hr'.isPlanar h ▸ hr')

end IsShiftedBoundary

end DefectTQFT.FRS.Network

end
