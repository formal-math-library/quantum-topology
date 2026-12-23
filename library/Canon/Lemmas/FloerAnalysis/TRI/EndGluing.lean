/-
Parity of the ends of a one-manifold from gluing and breaking.
-/
import Canon.Lemmas.FloerAnalysis.TRI.EndRays

/-!
# Ends from gluing

A space of polygons of dimension one breaks along finitely many configurations.  Near each there
is a neck length, defined on the polygons close to it; gluing gives one polygon for each large
length, uniqueness says that it is the only one close by, and compactness says that a sequence
without a limit comes close to one of the configurations.  Then the configurations are evenly
many.  Polygons carry no translations, so no quotient is taken.

## Main results

* `FloerAnalysis.GluedEnds`: the hypotheses.
* `FloerAnalysis.GluedEnds.natCast_card_eq_zero`: the configurations are evenly many.
* `FloerAnalysis.GluedEnds.natCast_card_add_eq_zero`: the same with two kinds of configurations.
-/

open Set Filter Topology

noncomputable section

namespace FloerAnalysis

universe u v

/-- Neighbourhoods `N i ε` of broken configurations in the space `M` with neck lengths `L i`:
the lengths are continuous near the configurations and large very near them, every large length
occurs arbitrarily near, only once near, different configurations have disjoint neighbourhoods,
no point of `M` is a broken configuration, and every sequence has a limit point or breaks. -/
structure GluedEnds {M : Type u} [TopologicalSpace M] {ι : Type v} (N : ι → ℝ → Set M)
    (L : ι → M → ℝ) (ε₀ : ℝ) : Prop where
  pos : 0 < ε₀
  isOpen : ∀ i ε, IsOpen (N i ε)
  mono : ∀ i {ε ε'}, 0 < ε → ε ≤ ε' → N i ε ⊆ N i ε'
  disjoint : ∀ i j, i ≠ j → Disjoint (N i ε₀) (N j ε₀)
  continuousOn : ∀ i, ContinuousOn (L i) (N i ε₀)
  large : ∀ i T, ∃ ε > 0, ∀ u ∈ N i ε, T < L i u
  exists_glued : ∀ i ε, 0 < ε → ∃ T, ∀ g > T, ∃ u ∈ N i ε, L i u = g
  unique : ∀ i, ∃ ε > 0, InjOn (L i) (N i ε)
  no_limit : ∀ i (p : M), ∃ ε > 0, ∀ᶠ u in 𝓝 p, u ∉ N i ε
  breaking : ∀ x : ℕ → M, (∃ p, ∃ k : ℕ → ℕ, StrictMono k ∧ Tendsto (x ∘ k) atTop (𝓝 p)) ∨
    ∃ i, ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ ε > 0, ∀ᶠ n in atTop, x (k n) ∈ N i ε

namespace GluedEnds

variable {M : Type u} [TopologicalSpace M] {ι : Type v} {N : ι → ℝ → Set M} {L : ι → M → ℝ}
  {ε₀ : ℝ}

/-- **Parity from gluing and breaking.**  In a Hausdorff one-manifold finitely many glued ends
are evenly many. -/
theorem natCast_card_eq_zero (h : GluedEnds N L ε₀) [Finite ι] [T2Space M]
    [SecondCountableTopology M] (hM : ∀ p : M, ∃ Φ : OpenPartialHomeomorph M ℝ, p ∈ Φ.source) :
    (Nat.card ι : ZMod 2) = 0 := by
  -- one radius for all ends, below all radii of uniqueness
  choose εu hεu hinj using h.unique
  obtain ⟨ε, hε, hεle⟩ : ∃ ε > 0, ∀ i, ε ≤ ε₀ ∧ ε ≤ εu i := by
    have he : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioi (0 : ℝ) ∧ ∀ i, ε ≤ ε₀ ∧ ε ≤ εu i :=
      eventually_mem_nhdsWithin.and (eventually_all.2 fun i =>
        (eventually_nhdsWithin_of_eventually_nhds ((eventually_le_nhds h.pos))).and
          (eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds (hεu i))))
    exact he.exists.imp fun ε hε => ⟨hε.1, hε.2⟩
  -- beyond one length all lengths occur
  choose T hT using fun i => h.exists_glued i ε hε
  obtain ⟨T₀, hT₀⟩ := Finite.bddAbove_range T
  replace hT₀ : ∀ i, T i ≤ T₀ := fun i => hT₀ (mem_range_self i)
  have hsub : ∀ i, N i ε ⊆ N i ε₀ := fun i => h.mono i hε (hεle i).1
  have hinj' : ∀ i, InjOn (L i) (N i ε) := fun i => (hinj i).mono (h.mono i hε (hεle i).2)
  refine natCast_card_eq_zero_of_lengths hM (U := fun i => N i ε ∩ L i ⁻¹' Ioi T₀) (L := L)
    (T₀ := T₀) (fun i => ((h.continuousOn i).mono (hsub i)).isOpen_inter_preimage (h.isOpen i ε)
      isOpen_Ioi) (fun i j hij => (h.disjoint i j hij).mono
      (inter_subset_left.trans (hsub i)) (inter_subset_left.trans (hsub j)))
    (fun i => (h.continuousOn i).mono (inter_subset_left.trans (hsub i)))
    (fun i => (hinj' i).mono inter_subset_left) (fun i => ?_) (fun i x p hx hL hp => ?_)
    fun x => ?_
  · refine Subset.antisymm (image_subset_iff.2 fun u hu => hu.2) fun g hg => ?_
    obtain ⟨u, hu, rfl⟩ := hT i g ((hT₀ i).trans_lt hg)
    exact mem_image_of_mem _ ⟨hu, hg⟩
  · -- by uniqueness a long neck is very near the configuration
    obtain ⟨δ, hδ, hev⟩ := h.no_limit i p
    obtain ⟨T', hT'⟩ := h.exists_glued i (min δ ε) (lt_min hδ hε)
    obtain ⟨n, hn₁, hn₂⟩ := ((hp.eventually hev).and (hL.eventually_gt_atTop T')).exists
    obtain ⟨u, hu, hLu⟩ := hT' _ hn₂
    have hux : u = x n := hinj' i (h.mono i (lt_min hδ hε) (min_le_right _ _) hu) (hx n).1 hLu
    exact hn₁ (h.mono i (lt_min hδ hε) (min_le_left _ _) (hux ▸ hu))
  · rcases h.breaking x with hconv | ⟨i, k, hk, hnear⟩
    · exact Or.inl hconv
    · right
      obtain ⟨δ, hδ, hlarge⟩ := h.large i T₀
      obtain ⟨m, hm⟩ := eventually_atTop.1 ((hnear ε hε).and (hnear δ hδ))
      refine ⟨i, fun n => k (n + m), hk.comp (fun a b hab => Nat.add_lt_add_right hab m),
        fun n => ⟨(hm (n + m) (Nat.le_add_left m n)).1,
          hlarge _ (hm (n + m) (Nat.le_add_left m n)).2⟩,
        tendsto_atTop.2 fun T' => ?_⟩
      obtain ⟨η, hη, hlarge'⟩ := h.large i T'
      filter_upwards [(tendsto_add_atTop_nat m).eventually (hnear η hη)] with n hn
      exact (hlarge' _ hn).le

/-- The same with two kinds of configurations: the two numbers agree modulo two. -/
theorem natCast_card_add_eq_zero {κ₁ κ₂ : Type v} [Finite κ₁] [Finite κ₂]
    {N : κ₁ ⊕ κ₂ → ℝ → Set M} {L : κ₁ ⊕ κ₂ → M → ℝ} (h : GluedEnds N L ε₀) [T2Space M]
    [SecondCountableTopology M] (hM : ∀ p : M, ∃ Φ : OpenPartialHomeomorph M ℝ, p ∈ Φ.source) :
    (Nat.card κ₁ : ZMod 2) + Nat.card κ₂ = 0 := by
  rw [← Nat.cast_add, ← Nat.card_sum]
  exact h.natCast_card_eq_zero hM

end GluedEnds

end FloerAnalysis
