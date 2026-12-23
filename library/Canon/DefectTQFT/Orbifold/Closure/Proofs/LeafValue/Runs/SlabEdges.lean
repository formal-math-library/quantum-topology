/-
Branches and points at the edges of a slab.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Shapes
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.PieceStretch

/-!
# The edges of a slab

A point of a ribbon at an edge of a slab at which the ribbon is not horizontal is a limit of its
points inside, or of its points just beyond.  So what covers the open slab covers such points of
its edges, and a branch that ends transversally at a level off the coupons goes on beyond it, and
down to a face when it ends near one.

## Main results

* `FurtherProofs.Orbifold.time_mem_Ioo_of_height`: passes off the faces and coupons are at
  inner times.
* `FurtherProofs.Orbifold.deriv_height_ne_zero_of_face`: a free end is not horizontal.
* `FurtherProofs.Orbifold.edge_point_mem`: the points of the edges.
* `FurtherProofs.Orbifold.exists_slabArc`: the arc to an edge or a coupon.
* `FurtherProofs.Orbifold.exists_branchBeyond`: a branch going on beyond both its ends.
-/

open CategoryTheory MonoidalCategory Set Filter Topology RibbonGraphB RibbonGraphB.Diagram
open FieldTheoryResults.Orbifold
open scoped ContDiff

universe v u

noncomputable section

namespace FurtherProofs.Orbifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C} {D : Diagram A B}

/-- An end of a ribbon that is no annulus is free or at a coupon. -/
theorem isFree_or_plaque {r : Fin D.graph.ribbons} (hann : D.graph.annular r = false) (e : Bool) :
    D.graph.IsFree (r, e) ∨ ∃ c, ∃ q ∈ unitSquare, D.plaque c q = D.strand r (level e) := by
  by_cases h : ∀ c top, (r, e) ∉ D.graph.legs c top
  · exact Or.inl ⟨hann, h⟩
  push Not at h
  obtain ⟨c, top, hm⟩ := h
  obtain ⟨xs, -, hxs, hl⟩ := D.legs_attached c top
  obtain ⟨n, hn, en⟩ := List.getElem_of_mem hm
  have hn' : n < xs.length := hl.length_eq ▸ hn
  have hat := List.Forall₂.get hl hn hn'
  rw [List.get_eq_getElem, List.get_eq_getElem, en] at hat
  have hx := hxs _ (List.getElem_mem hn')
  exact Or.inr ⟨c, (xs[n], level top), ⟨⟨hx.1.le, hx.2.le⟩, level_mem_Icc top⟩, hat.1.symm⟩

/-- **A pass off the faces and the coupons is at an inner time.** -/
theorem time_mem_Ioo_of_height {r : Fin D.graph.ribbons} (hann : D.graph.annular r = false)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hz : (D.strand r s).2.2 ∈ Ioo (0 : ℝ) 1)
    (hc : ∀ c, ∀ q ∈ unitSquare, (D.plaque c q).2.2 ≠ (D.strand r s).2.2) :
    s ∈ Ioo (0 : ℝ) 1 := by
  have key : ∀ e, s ≠ level e := by
    rintro e rfl
    rcases isFree_or_plaque hann e with he | ⟨c, q, hq, ep⟩
    · obtain ⟨top, a, -, -, -, hp, -⟩ := D.free_end _ he
      rw [hp] at hz
      cases top <;> simp [level] at hz
    · exact hc c q hq (by rw [ep])
  exact ⟨hs.1.lt_of_ne fun e => key false (by simp [level, ← e]),
    hs.2.lt_of_ne fun e => key true (by simp [level, e])⟩

/-- **A free end is not horizontal.** -/
theorem deriv_height_ne_zero_of_face {r : Fin D.graph.ribbons} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hz : (D.strand r s).2.2 ∉ Ioo (0 : ℝ) 1) : (deriv (D.strand r) s).2.2 ≠ 0 := by
  obtain ⟨e, he, rfl⟩ : ∃ e, D.graph.IsFree (r, e) ∧ s = level e := by
    by_contra h
    push Not at h
    obtain ⟨-, h'⟩ := D.strand_mem_openCube r s hs h
    exact hz h'
  obtain ⟨top, a, -, -, -, -, -, hev⟩ := D.free_end _ he
  intro h0
  refine (D.framing_independent r _ hs).ne_zero 0 ?_
  have hne : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1) (level e) :=
    uniqueDiffOn_Icc zero_lt_one _ hs
  have hd := ((D.strand_contDiff r).differentiable (by simp) (level e)).hasDerivAt
  have h₁ := hne.eq_deriv _ (hasFDerivAt_fst.comp_hasDerivAt (level e) hd).hasDerivWithinAt
    ((hasDerivWithinAt_const (level e) (Icc (0 : ℝ) 1) a.1.1).congr_of_eventuallyEq
      (hev.mono fun _ h => h.1) (hev.self_of_nhdsWithin hs).1)
  have h₂ := hne.eq_deriv _ (hasFDerivAt_fst.comp_hasDerivAt (level e)
    (hasFDerivAt_snd.comp_hasDerivAt (level e) hd)).hasDerivWithinAt
    ((hasDerivWithinAt_const (level e) (Icc (0 : ℝ) 1) a.1.2).congr_of_eventuallyEq
      (hev.mono fun _ h => h.2.1) (hev.self_of_nhdsWithin hs).2.1)
  simp only [Matrix.cons_val_zero]
  exact Prod.ext h₁ (Prod.ext h₂ h0)

/-- **The points at the edges of a slab.**  What covers the open slab covers, when closed, the
points at an edge where the ribbon is not horizontal or is at a face. -/
theorem edge_point_mem {p q : ℝ} (hpq : p < q) {K : Set (ℝ × ℝ × ℝ)} (hK : IsClosed K)
    (hcov : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (D.strand r s).2.2 ∈ Ioo p q → D.strand r s ∈ K)
    {r : Fin D.graph.ribbons} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hz : (D.strand r s).2.2 = p ∨ (D.strand r s).2.2 = q)
    (hin : s ∈ Ioo (0 : ℝ) 1 ∧ (deriv (D.strand r) s).2.2 ≠ 0 ∨
      (D.strand r s).2.2 = 0 ∧ p = 0 ∨ (D.strand r s).2.2 = 1 ∧ q = 1) :
    D.strand r s ∈ K := by
  set f := fun t => (D.strand r t).2.2
  have hf : Continuous f := (D.strand_contDiff r).continuous.snd.snd
  suffices h : ∃ᶠ t in 𝓝 s, t ∈ Icc (0 : ℝ) 1 ∧ f t ∈ Ioo p q from
    hK.mem_of_frequently_of_tendsto (h.mono fun t h => hcov r t h.1 h.2)
      (D.strand_contDiff r).continuous.continuousAt.tendsto
  rcases hin with ⟨hsi, hd⟩ | hface
  · have h01 : ∀ᶠ t in 𝓝 s, t ∈ Icc (0 : ℝ) 1 :=
      mem_of_superset (Ioo_mem_nhds hsi.1 hsi.2) Ioo_subset_Icc_self
    by_contra hn
    rw [not_frequently] at hn
    refine hd (IsLocalExtr.hasDerivAt_eq_zero ?_
      (hasFDerivAt_snd.comp_hasDerivAt s (hasFDerivAt_snd.comp_hasDerivAt s
        ((D.strand_contDiff r).differentiable (by simp) s).hasDerivAt)))
    rcases hz with hz | hz
    · refine Or.inr ?_
      filter_upwards [hn, h01, hf.continuousAt.eventually (eventually_lt_nhds
        (by rw [show f s = p from hz]; exact hpq))] with t h₁ h₂ h₃
      show f t ≤ f s
      rw [show f s = p from hz]
      exact not_lt.1 fun h₄ => h₁ ⟨h₂, h₄, h₃⟩
    · refine Or.inl ?_
      filter_upwards [hn, h01, hf.continuousAt.eventually (eventually_gt_nhds
        (by rw [show f s = q from hz]; exact hpq))] with t h₁ h₂ h₃
      show f s ≤ f t
      rw [show f s = q from hz]
      exact not_lt.1 fun h₄ => h₁ ⟨h₂, h₃, h₄⟩
  -- at a face the times inside have heights inside the cube
  have hne : (𝓝[Ioo (0 : ℝ) 1] s).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1 (by rw [closure_Ioo zero_ne_one]; exact hs)
  refine (Eventually.frequently ?_).filter_mono (nhdsWithin_le_nhds (s := Ioo (0 : ℝ) 1))
  have hcube : ∀ t ∈ Ioo (0 : ℝ) 1, f t ∈ Ioo (0 : ℝ) 1 := fun t ht =>
    (D.strand_mem_openCube r t (Ioo_subset_Icc_self ht) fun e _ he => by
      subst he
      cases e <;> simp [level] at ht).2
  rcases hface with ⟨h0, hp⟩ | ⟨h1, hq⟩
  · filter_upwards [self_mem_nhdsWithin, (hf.continuousAt.eventually (eventually_lt_nhds (a := f s)
      (by rw [show f s = 0 from h0]; exact hp ▸ hpq))).filter_mono nhdsWithin_le_nhds]
      with t ht htq
    exact ⟨Ioo_subset_Icc_self ht, hp ▸ (hcube t ht).1, htq⟩
  · filter_upwards [self_mem_nhdsWithin, (hf.continuousAt.eventually (eventually_gt_nhds (a := f s)
      (by rw [show f s = 1 from h1]; exact hq ▸ hpq))).filter_mono nhdsWithin_le_nhds]
      with t ht htp
    exact ⟨Ioo_subset_Icc_self ht, htp, hq ▸ (hcube t ht).2⟩

/-- **A ribbon that is no annulus leaves a slab at an edge or ends at a coupon in it.** -/
theorem exists_slabArc {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) {r : Fin D.graph.ribbons}
    (hann : D.graph.annular r = false) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hz : (D.strand r s).2.2 ∈ Icc a b) :
    ∃ t ∈ Icc (0 : ℝ) 1, (∀ u ∈ uIcc s t, (D.strand r u).2.2 ∈ Icc a b) ∧
      ((D.strand r t).2.2 = a ∨ (D.strand r t).2.2 = b ∨
        ∃ c, ∃ q ∈ unitSquare, D.plaque c q = D.strand r t) := by
  set f := fun u => (D.strand r u).2.2
  have hf : Continuous f := (D.strand_contDiff r).continuous.snd.snd
  by_cases hall : ∀ u ∈ Icc s 1, f u ∈ Icc a b
  · refine ⟨1, right_mem_Icc.2 zero_le_one, by rwa [uIcc_of_le hs.2], ?_⟩
    rcases isFree_or_plaque hann true with he | ⟨c, q, hq, e⟩
    · obtain ⟨top, x, -, -, -, hp, -⟩ := D.free_end _ he
      have h := hall 1 ⟨hs.2, le_rfl⟩
      simp only [f] at h
      simp only [level, if_true] at hp
      rw [hp] at h ⊢
      cases top
      · simp only [Bool.false_eq_true, if_false] at h ⊢
        exact Or.inl (le_antisymm ha h.1)
      · simp only [if_true] at h ⊢
        exact Or.inr (Or.inl (le_antisymm h.2 hb))
    · exact Or.inr (Or.inr ⟨c, q, hq, by simpa [level] using e⟩)
  push Not at hall
  obtain ⟨u₁, hu₁, hout⟩ := hall
  -- the first time at an edge
  set K := Icc s u₁ ∩ f ⁻¹' {a, b}
  have hne : K.Nonempty := by
    simp only [mem_Icc, not_and_or, not_le] at hout
    rcases hout with hout | hout
    · obtain ⟨v, hv, e⟩ := intermediate_value_Icc' hu₁.1 hf.continuousOn ⟨hout.le, hz.1⟩
      exact ⟨v, hv, Or.inl e⟩
    · obtain ⟨v, hv, e⟩ := intermediate_value_Icc hu₁.1 hf.continuousOn ⟨hz.2, hout.le⟩
      exact ⟨v, hv, Or.inr e⟩
  obtain ⟨t, ⟨ht, hedge⟩, hmin⟩ := (isCompact_Icc.inter_right
    ((toFinite ({a, b} : Set ℝ)).isClosed.preimage hf)).exists_isLeast hne
  refine ⟨t, ⟨hs.1.trans ht.1, ht.2.trans hu₁.2⟩, fun v hv => ?_, hedge.imp id Or.inl⟩
  rw [uIcc_of_le ht.1] at hv
  by_contra hv'
  simp only [mem_Icc, not_and_or, not_le] at hv'
  have hab : a ≤ b := hz.1.trans hz.2
  obtain ⟨w, hw, hwe⟩ : ∃ w ∈ Icc s v, f w ∈ ({a, b} : Set ℝ) := by
    rcases hv' with h | h
    · obtain ⟨w, hw, e⟩ := intermediate_value_Icc' hv.1 hf.continuousOn ⟨h.le, hz.1⟩
      exact ⟨w, hw, Or.inl e⟩
    · obtain ⟨w, hw, e⟩ := intermediate_value_Icc hv.1 hf.continuousOn ⟨hz.2, h.le⟩
      exact ⟨w, hw, Or.inr e⟩
  have hle := hmin ⟨⟨hw.1, hw.2.trans (hv.2.trans ht.2)⟩, hwe⟩
  obtain rfl : v = t := le_antisymm hv.2 (hle.trans hw.2)
  rcases hedge with e | e
  · change f v < a ∨ b < f v at hv'
    rw [show f v = a from e] at hv'
    rcases hv' with h | h <;> linarith
  · change f v < a ∨ b < f v at hv'
    rw [show f v = b from e] at hv'
    rcases hv' with h | h <;> linarith

/-- **A branch going on beyond both its ends.** -/
theorem exists_branchBeyond (β : Branch D) (h₀ : β.start ∈ Ioo (0 : ℝ) 1)
    (h₁ : β.stop ∈ Ioo (0 : ℝ) 1) (hd₀ : (deriv (D.strand β.ribbon) β.start).2.2 ≠ 0)
    (hd₁ : (deriv (D.strand β.ribbon) β.stop).2.2 ≠ 0) :
    ∃ γ : Branch D, γ.ribbon = β.ribbon ∧ γ.letter = β.letter ∧
      Icc β.start β.stop ⊆ Icc γ.start γ.stop ∧ γ.bottom < β.bottom ∧ β.top < γ.top := by
  set w := fun t => outward β.up * (deriv (D.strand β.ribbon) t).2.2
  have hw : Continuous w := continuous_const.mul
    ((D.strand_contDiff β.ribbon).continuous_deriv (by simp)).snd.snd
  have hle := β.start_lt_stop.le
  have hp₀ : 0 < w β.start := β.outward_mul_deriv_pos (left_mem_Icc.2 hle) hd₀
  have hp₁ : 0 < w β.stop := β.outward_mul_deriv_pos (right_mem_Icc.2 hle) hd₁
  obtain ⟨u, hu, hu'⟩ := exists_Ioc_subset_of_mem_nhds
    ((hw.continuousAt.eventually (lt_mem_nhds hp₀)).and (Ioi_mem_nhds h₀.1))
    ⟨-1, by linarith [h₀.1]⟩
  obtain ⟨v, hv, hv'⟩ := exists_Ico_subset_of_mem_nhds
    ((hw.continuousAt.eventually (lt_mem_nhds hp₁)).and (Iio_mem_nhds h₁.2))
    ⟨2, by linarith [h₁.2]⟩
  set a := (u + β.start) / 2 with ha
  set c := (β.stop + v) / 2 with hc
  have ha' : a ∈ Ioc u β.start := ⟨by linarith, by linarith⟩
  have hc' : c ∈ Ico β.stop v := ⟨by linarith, by linarith⟩
  have hsub : Icc a c ⊆ Icc (0 : ℝ) 1 :=
    Icc_subset_Icc (hu' ha').2.le (hv' hc').2.le
  let γ : Branch D :=
    { ribbon := β.ribbon
      start := a
      stop := c
      start_lt_stop := by linarith [β.start_lt_stop]
      subset := hsub
      up := β.up
      height_deriv := fun s hs => by
        rcases le_or_gt s β.start with hs₀ | hs₀
        · exact (hu' ⟨ha'.1.trans hs.1, hs₀⟩).1
        rcases le_or_gt β.stop s with hs₁ | hs₁
        · exact (hv' ⟨hs₁, hs.2.trans hc'.2⟩).1
        exact β.height_deriv s ⟨hs₀, hs₁⟩ }
  refine ⟨γ, rfl, rfl, Icc_subset_Icc ha'.2 hc'.1, ?_⟩
  have m₀ : β.start ∈ Icc γ.start γ.stop := ⟨ha'.2, by show β.start ≤ c; linarith [hle, hc'.1]⟩
  have m₁ : β.stop ∈ Icc γ.start γ.stop := ⟨by show a ≤ β.stop; linarith [hle, ha'.2], hc'.1⟩
  have k₀ := γ.strictMonoOn (left_mem_Icc.2 γ.start_lt_stop.le) m₀
    (show a < β.start by linarith [hu])
  have k₁ := γ.strictMonoOn m₁ (right_mem_Icc.2 γ.start_lt_stop.le)
    (show β.stop < c by linarith [hv])
  cases hup : β.up <;> simp [γ, hup, outward, Branch.height] at k₀ k₁ <;>
    simp [γ, hup, Branch.bottom, Branch.top, Branch.height, k₀, k₁]

end FurtherProofs.Orbifold

end
