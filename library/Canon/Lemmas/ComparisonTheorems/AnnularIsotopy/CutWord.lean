/-
The word that a curve shows after the parts of it have slid.
-/
import Canon.Lemmas.ComparisonTheorems.AnnularIsotopy.CutRank

/-!
# The word after sliding

When the two parts of a cut curve slide, the slices keep their kinds. So two neighbouring slices on
different sides of the graph can exchange their heights.

## Main results

* `ComparisonTheorems.AnnularIsotopy.IsPlotted.exists_exchange_of_isCut`: the word with two neighbouring
  slices exchanged.
-/

open Set Filter Function PlanarAlgebra PlanarAlgebraB TangleB IsotopyExtension
open scoped ContDiff Topology

namespace ComparisonTheorems.AnnularIsotopy

variable {j k : ℕ} {T : Set ℂ} {c φ ψ : ℝ → ℝ} {H : ℝ → ℂ → ℂ}

/-- The hole does not move. -/
theorem IsCut.shift_hole (h : IsCut j k T c φ ψ) (σ : ℝ) :
    shift j k c φ ψ σ ⟨0, 1 / 2⟩ = ⟨0, 1 / 2⟩ := by
  have hI : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  refine h.shift_eq_self (fun h1 => ?_) (fun h1 => ?_) σ
  · by_contra hne
    exact lt_asymm h1 (h.neg_of_ne _ hI hne)
  · by_contra hne
    have h2 : c (1 / 2) ≤ 0 := h1
    linarith [h.lt_of_ne _ hI hne]

/-- **Slices after sliding.** The new curve shows a slice at the new place of its point; only the
number of points on the left can have changed. -/
theorem IsCut.showsAt (h : IsCut j k T c φ ψ) (hTA : T ⊆ annulus j k)
    (hH : IsAmbientIsotopyRel (annulus j k) H) (hHT : ∀ p ∈ T, H 1 p = shift j k c φ ψ 1 p)
    {p : ℂ} {g : Entry} (hg : ShowsAt j k T p g)
    (hφ : p.re < c p.im → ∀ᶠ y in 𝓝 p.im, φ y = φ p.im + (y - p.im))
    (hψ : c p.im < p.re → ∀ᶠ y in 𝓝 p.im, ψ y = ψ p.im + (y - p.im))
    (him : g.2.isLeft → (shift j k c φ ψ 1 p).im ∉ Icc (0 : ℝ) 1) {r : ℕ}
    (hr : rank (H 1 '' T) (shift j k c φ ψ 1 p) = r) :
    ShowsAt j k (H 1 '' T) (shift j k c φ ψ 1 p) (r, g.2) := by
  refine ⟨hr, ?_⟩
  rcases hg.2 with ⟨b, a, hb, hf, -, ha⟩ | ⟨hx, hp⟩
  · have hp : p ∈ T := ha.2.2.self_of_nhds.2 (by simp [ha.2.1])
    obtain ⟨a', ha'⟩ := h.exists_isParabolaAt hH hHT ha hφ hψ
    rw [hHT p hp] at ha'
    exact Or.inl ⟨b, a', hb, h.shift_notMem_frontier (hTA hp) hf ⟨zero_le_one, le_rfl⟩,
      him (by rw [hb]; rfl), ha'⟩
  · exact Or.inr ⟨hx, by rw [hp, h.shift_hole]⟩

/-- The curve after sliding is read as a word if it shows the slices of this word, in their order,
at points among which are the new places of all old ones. -/
theorem IsPlotted.image_shift {P P' : List ℂ} {w w' : List Entry} (h : IsPlotted j k T P w)
    (hc : IsCut j k T c φ ψ) (hH : IsAmbientIsotopyRel (annulus j k) H)
    (hHT : ∀ p ∈ T, H 1 p = shift j k c φ ψ 1 p) (hpair : P'.Pairwise fun p p' => p'.im < p.im)
    (hshow : List.Forall₂ (ShowsAt j k (H 1 '' T)) P' w')
    (hmem : ∀ p ∈ P, shift j k c φ ψ 1 p ∈ P') : IsPlotted j k (H 1 '' T) P' w' := by
  obtain ⟨⟨K, hK, hl, -⟩, hfix, hHA, -⟩ := hH.2.2 1
  have hH1 : Continuous (H 1) :=
    hH.1.continuous.comp (continuous_const.prodMk continuous_id)
  refine ⟨h.isCompact.image hH1, ?_, ?_, hpair, hshow, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact hHA (h.subset_annulus hp)
  · ext z
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, hf⟩
      have h1 : H 1 p = p := hl.injective (hfix _ hf)
      rw [← h.inter_frontier, h1]
      exact ⟨hp, h1 ▸ hf⟩
    · intro hz
      have h1 := h.inter_frontier.symm.subset hz
      exact ⟨⟨z, h1.1, hfix z h1.2⟩, h1.2⟩
  · rintro _ ⟨p, hp, rfl⟩ hpP
    obtain ⟨g, hg, hgp, hgT⟩ := h.exists_graph p hp fun h1 => hpP (hHT p hp ▸ hmem p h1)
    exact hc.exists_graph h.subset_annulus h.inter_frontier hH hHT hp hg hgp hgT

/-- A slice away from the heights that move is shown at the same point after sliding. -/
theorem IsCut.showsAt_of_fixed (h : IsCut j k T c φ ψ) (hTA : T ⊆ annulus j k)
    (hfin : ∀ y, (row T y).Finite) (hH : IsAmbientIsotopyRel (annulus j k) H)
    (hHT : ∀ p ∈ T, H 1 p = shift j k c φ ψ 1 p) {p : ℂ} {g : Entry} (hg : ShowsAt j k T p g)
    (hfix : ∀ᶠ y in 𝓝 p.im, φ y = y ∧ ψ y = y) :
    shift j k c φ ψ 1 p = p ∧ ShowsAt j k (H 1 '' T) p g := by
  obtain ⟨h1, h2⟩ := hfix.self_of_nhds
  have hp : shift j k c φ ψ 1 p = p := h.shift_eq_self (fun _ => h1) (fun _ => h2) 1
  refine ⟨hp, ?_⟩
  have hr : rank (H 1 '' T) (shift j k c φ ψ 1 p) = g.pos := by
    rw [← hg.1, image_congr hHT]
    by_cases hlt : p.re < c p.im
    · exact h.rank_shift_of_lt hlt
    · have h3 := h.rank_shift_of_le hfin (not_lt.1 hlt)
      have h4 : invFun φ (ψ p.im) = p.im := by rw [h2, ← h1, h.left.invFun_apply, h1]
      rw [h4] at h3
      omega
  have h3 := h.showsAt hTA hH hHT hg
    (fun _ => hfix.mono fun y hy => by rw [hy.1, h1]; ring)
    (fun _ => hfix.mono fun y hy => by rw [hy.2, h2]; ring) (fun hl => ?_) hr
  · rw [hp] at h3
    exact h3
  · rw [hp]
    exact hg.notMem_Icc hl

/-- **Exchanging two neighbouring slices.** Let the graph `c` run between the upper slice `g` on its
left and the lower slice `g'` on its right. If the two parts slide so that afterwards `g'` is above
`g`, and the other slices stay, then the curve is read as the word with `g` and `g'` exchanged. -/
theorem IsPlotted.exists_exchange_of_isCut {P₁ P₂ : List ℂ} {p p' : ℂ} {u v : List Entry}
    {g g' : Entry} (h : IsPlotted j k T (P₁ ++ p :: p' :: P₂) (u ++ g :: g' :: v))
    (hlen : P₁.length = u.length) (hc : IsCut j k T c φ ψ) (hp : p.re < c p.im)
    (hp' : c p'.im ≤ p'.re) (hfix : ∀ q ∈ P₁ ++ P₂, ∀ᶠ y in 𝓝 q.im, φ y = y ∧ ψ y = y)
    (hφ : ∀ᶠ y in 𝓝 p.im, φ y = φ p.im + (y - p.im))
    (hψ : ∀ᶠ y in 𝓝 p'.im, ψ y = ψ p'.im + (y - p'.im)) (hlt : φ p.im < ψ p'.im)
    (h₁ : ∀ q ∈ P₁, ψ p'.im < q.im) (h₂ : ∀ q ∈ P₂, q.im < φ p.im)
    (hg : g.2.isLeft → φ p.im ∉ Icc (0 : ℝ) 1) (hg' : g'.2.isLeft → ψ p'.im ∉ Icc (0 : ℝ) 1)
    {r : ℕ} (hr : r + (row T p'.im ∩ Iio (c p'.im)).ncard = g'.pos +
      (row T (invFun φ (ψ p'.im)) ∩ Iio (c (invFun φ (ψ p'.im)))).ncard) :
    ∃ H P', IsAmbientIsotopyRel (annulus j k) H ∧
      IsPlotted j k (H 1 '' T) P' (u ++ (r, g'.2) :: g :: v) := by
  obtain ⟨H, hH, hHT⟩ := h.exists_isAmbientIsotopyRel_shift hc
  obtain ⟨a, ha⟩ := h.exists_isDrawn
  have hfin : ∀ y, (row T y).Finite := fun y => (ha.finite_row y).subset fun x hx => Or.inl hx
  have hshow := h.showsAt
  have hu : List.Forall₂ (ShowsAt j k T) P₁ u := by
    have h1 := List.forall₂_take_append _ _ _ hshow
    rwa [List.take_left' hlen] at h1
  have hv := List.forall₂_drop_append _ _ _ hshow
  rw [List.drop_left' hlen, List.forall₂_cons, List.forall₂_cons] at hv
  obtain ⟨hpg, hpg', hv⟩ := hv
  have hkeep : ∀ {P : List ℂ} {w : List Entry}, (∀ q ∈ P, q ∈ P₁ ++ P₂) →
      List.Forall₂ (ShowsAt j k T) P w → List.Forall₂ (ShowsAt j k (H 1 '' T)) P w :=
    fun hP h1 => ((List.forall₂_and_left _ _).2 ⟨hP, h1⟩).imp fun q g hq =>
      (hc.showsAt_of_fixed h.subset_annulus hfin hH hHT hq.2 (hfix q hq.1)).2
  have him : (shift j k c φ ψ 1 p).im = φ p.im := IsCut.shift_im_of_lt hp
  have him' : (shift j k c φ ψ 1 p').im = ψ p'.im := IsCut.shift_im_of_le hp'
  obtain ⟨h3, h4, h5⟩ := List.pairwise_append.1 h.pairwise
  obtain ⟨h6, h7⟩ := List.pairwise_cons.1 (List.pairwise_cons.1 h4).2
  refine ⟨H, P₁ ++ shift j k c φ ψ 1 p' :: shift j k c φ ψ 1 p :: P₂, hH,
    h.image_shift hc hH hHT ?_ ?_ ?_⟩
  · refine List.pairwise_append.2 ⟨h3, List.pairwise_cons.2 ⟨fun q hq => ?_,
      List.pairwise_cons.2 ⟨fun q hq => him ▸ h₂ q hq, h7⟩⟩, fun q hq q' hq' => ?_⟩
    · rw [him']
      rcases List.mem_cons.1 hq with rfl | hq
      · exact him ▸ hlt
      · exact (h₂ q hq).trans hlt
    · rcases List.mem_cons.1 hq' with rfl | hq'
      · exact him' ▸ h₁ q hq
      rcases List.mem_cons.1 hq' with rfl | hq'
      · exact him ▸ hlt.trans (h₁ q hq)
      · exact h5 q hq q' (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hq'))
  · refine List.rel_append (hkeep (fun q hq => List.mem_append_left _ hq) hu)
      (List.Forall₂.cons ?_ (List.Forall₂.cons ?_
        (hkeep (fun q hq => List.mem_append_right _ hq) hv)))
    · refine hc.showsAt h.subset_annulus hH hHT hpg' (fun h8 => absurd h8 (not_lt.2 hp'))
        (fun _ => hψ) (fun h8 => him' ▸ hg' h8) ?_
      have h8 := hc.rank_shift_of_le hfin hp'
      rw [hpg'.1] at h8
      rw [image_congr hHT]
      omega
    · have h8 := hc.showsAt h.subset_annulus hH hHT hpg (fun _ => hφ)
        (fun h9 => absurd hp (not_lt.2 h9.le)) (fun h9 => him ▸ hg h9) (r := g.pos) (by
          rw [image_congr hHT, hc.rank_shift_of_lt hp, hpg.1])
      exact h8
  · have hself : ∀ q ∈ P₁ ++ P₂, shift j k c φ ψ 1 q = q := fun q hq =>
      hc.shift_eq_self (fun _ => (hfix q hq).self_of_nhds.1) (fun _ => (hfix q hq).self_of_nhds.2) 1
    simp only [List.mem_append, List.mem_cons] at hself ⊢
    rintro q (hq | rfl | rfl | hq)
    · exact Or.inl ((hself q (Or.inl hq)).symm ▸ hq)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr ((hself q (Or.inr hq)).symm ▸ hq)))

end ComparisonTheorems.AnnularIsotopy
