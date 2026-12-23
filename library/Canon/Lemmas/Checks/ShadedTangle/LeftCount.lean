import Canon.Lemmas.Checks.ShadedTangle.Spread

/-!
# The strings on the left of a vertex

Near a vertex of a drawing, all points on the left of its rays have the same number of strings on
their left, which is the position of its disc in the list of slices
(`eventually_leftCount_vertex`).
-/

open Set Filter Topology ShadedPlanar FurtherNotions FurtherNotions.PlanarIsotopy

noncomputable section

namespace Checks.ShadedTangle

variable {ι : Type} {X : ι → Colour} {v : ι → ℂ} {s t r : ℝ} {A B : Set ℝ} {w : List (Slice ι)}
  {S : Set ℂ} {e : List ℂ} {a b : ℂ} {p : ℕ} {i : ι}

/-- Different events have different heights. -/
theorem eq_of_im_eq (he : e.Pairwise fun a b => a.im < b.im) (ha : a ∈ e) (hb : b ∈ e)
    (h : a.im = b.im) : a = b := by
  induction he with
  | nil => cases ha
  | cons h1 _ ih =>
    rcases List.mem_cons.1 ha with h2 | h2 <;> rcases List.mem_cons.1 hb with h3 | h3
    · exact h2.trans h3.symm
    · exact absurd h (h2 ▸ h1 _ h3).ne
    · exact absurd h (h3 ▸ h1 _ h2).ne'
    · exact ih h2 h3

/-- The vertex of a disc is an event. -/
theorem isEvent_disc (he : List.Forall₂ (IsEvent X v S) w e) (hi : Slice.disc p i ∈ w) :
    v i ∈ e ∧ IsEvent X v S (Slice.disc p i) (v i) := by
  induction he with
  | nil => cases hi
  | cons h1 _ ih =>
    rcases List.mem_cons.1 hi with rfl | hi
    · have h2 := h1.2.2.1
      rw [h2]
      exact ⟨List.mem_cons_self, h2 ▸ h1⟩
    · exact ⟨List.mem_cons_of_mem _ (ih hi).1, (ih hi).2⟩

/-- The points on the left of the rays of a vertex have the strings of its slice on their left. -/
theorem eventually_leftCount_vertex (h : IsDrawing X v s t r A w B S) (hi : Slice.disc p i ∈ w) :
    ∀ᶠ q in 𝓝 (v i), |q.im - (v i).im| < (v i).re - q.re → leftCount S q = p := by
  obtain ⟨e, hlt, he, hreg⟩ := h.events
  obtain ⟨hvi, hev⟩ := isEvent_disc he hi
  obtain ⟨hvS, hp, -, hver⟩ := hev
  have hp : leftCount S (v i) = p := hp
  have hreg' : ∀ a ∈ row S (v i).im, a ≠ (v i).re → IsRegularAt S ⟨a, (v i).im⟩ := fun a ha hne =>
    (hreg _ ha).resolve_left fun hae => hne (congrArg Complex.re (eq_of_im_eq hlt hae hvi rfl))
  have hfin : (row S (v i).im).Finite := h.finite_level _
  have hup := eventually_leftCount_event h.isClosed h.abs_re_lt nhdsWithin_le_nhds hfin
    hver.hasLegs_above hreg' hvS
  have hdown := eventually_leftCount_event h.isClosed h.abs_re_lt nhdsWithin_le_nhds hfin
    (hver.hasLegs_below fun _ _ => 0) hreg' hvS
  have hmid : ∀ᶠ x in 𝓝 (v i).re, x < (v i).re → leftCount S ⟨x, (v i).im⟩ = p := by
    have h1 : (row S (v i).im \ {(v i).re})ᶜ ∈ 𝓝 (v i).re :=
      (hfin.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
    obtain ⟨c, d, hcd, h2⟩ := mem_nhds_iff_exists_Ioo_subset.1 h1
    filter_upwards [Ioo_mem_nhds hcd.1 hcd.2] with x hx hlt
    rw [← hp, leftCount_eq, leftCount_eq]
    congr 1
    ext x'
    refine and_congr_right fun hx' => ⟨fun h3 => lt_trans h3 hlt, fun h3 => ?_⟩
    by_contra h4
    exact h2 ⟨hx.1.trans_le (not_lt.1 h4), (show x' < _ from h3).trans hcd.2⟩ ⟨hx', h3.ne⟩
  have hall : ∀ᶠ q in 𝓝 (v i).re ×ˢ 𝓝 (v i).im, |q.2 - (v i).im| < (v i).re - q.1 →
      leftCount S ⟨q.1, q.2⟩ = p := by
    rw [← nhdsLT_sup_nhdsGE (v i).im, ← nhdsGT_sup_nhdsWithin_singleton, nhdsWithin_singleton,
      prod_sup, prod_sup, eventually_sup, eventually_sup]
    refine ⟨?_, ?_, ?_⟩
    · filter_upwards [hdown] with q hq _
      simpa [hp] using hq
    · filter_upwards [hup, tendsto_snd.eventually self_mem_nhdsWithin] with q hq hq2 hlt
      rw [hq, show leftCount S ⟨(v i).re, (v i).im⟩ = p from hp, Nat.add_eq_left]
      convert ncard_empty ℕ
      refine eq_empty_of_forall_notMem fun j hj => ?_
      have h1 := abs_slope_le hj.1
      have h2 : 0 < q.2 - (v i).im := sub_pos.2 hq2
      rw [abs_of_pos h2] at hlt
      have h3 := hj.2
      rw [PlanarIsotopy.slope, abs_le] at h1
      nlinarith
    · rw [prod_pure, eventually_map]
      filter_upwards [hmid] with x hx hlt
      exact hx (by simpa using hlt)
  rw [← nhds_prod_eq] at hall
  exact (Complex.equivRealProdCLM.continuous.tendsto (v i)).eventually hall

end Checks.ShadedTangle

end
