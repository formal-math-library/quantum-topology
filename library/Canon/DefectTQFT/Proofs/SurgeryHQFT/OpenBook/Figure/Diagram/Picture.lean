/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.Isotopy
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.Screen

/-!
# The open book on the screen

The open book in straight coordinates, the moves in the windows and the slant together are one
isotopy of space with compact support: it carries the book points near a compact set of straight
points to the slanted upright copy of their moved straight coordinates, the strands to the slanted
copy of the centres and short vertical segments at the strands to vertical segments.

## Main definitions

* `Coordinates.bookSpot`: the point of space of the open book with given straight coordinates.

## Main results

* `Coordinates.exists_screenPicture`: the isotopy.
-/

open Set Filter Function Manifold
open scoped ContDiff Topology Real

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Coordinates

open Model (centres)
open Cell (straightPoint straightDomain)

variable {n : ℕ} {l w : List (Fin (n - 1) × Bool)} {σ : ℝ → ℝ}

/-- The point of space of the open book of `w` with the straight coordinates `p`, the depths `σ`
being those of the word with excursions. -/
def bookSpot (l w : List (Fin (n - 1) × Bool)) (σ : ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  spot n (turn w (w.length * Int.fract p.2.2) (bookPos n
    (turnInv (Stages.excursion l ++ w) (σ (Int.fract p.2.2))
      (Cell.bookPoint (centres (Stages.excursion l ++ w) (σ (Int.fract p.2.2)))
        (straightPoint p))))) (Int.fract p.2.2)

theorem spot_fract (z : ℂ) (t : ℝ) : spot n z (Int.fract t) = spot n z t := by
  conv_rhs => rw [← Int.fract_add_floor t, spot_add_int]

/-- **The open book on the screen.** -/
theorem exists_screenPicture (hσ : ContDiff ℝ ∞ σ) {ε : ℝ} (hε : 0 < ε)
    (h₀ : ∀ t ≤ ε, σ t = 0)
    (h₁ : ∀ t, 1 - ε ≤ t → σ t = (Stages.excursion l ++ w).length)
    {P : Set (ℝ × ℝ × ℝ)} (hP : IsCompact P) (hPI : ∀ p ∈ P, p.2.2 ∈ Icc (0 : ℝ) 1)
    (hPd : ∀ p ∈ P,
      straightPoint p ∈ straightDomain (centres (Stages.excursion l ++ w) (σ p.2.2)))
    {M : ℕ} {g : Fin M → Fin n} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) M}
    (hL : Braid.IsClosedBraidFrom w g L)
    {α : Type*} [Finite α] {R O W V K : α → Set (ℝ × ℝ × ℝ)}
    {f : α → ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hR : Pairwise (Disjoint on R))
    (hRo : ∀ a, IsOpen (R a)) (hRu : ∀ a, R a ⊆ upright n)
    (hO : ∀ a, IsOpen (O a)) (hOR : ∀ a, O a ⊆ R a)
    (hOd : ∀ a, ∀ p ∈ O a,
      straightPoint p ∈ straightDomain (centres (Stages.excursion l ++ w) (σ p.2.2)))
    (hK : ∀ a, IsCompact (K a)) (hKR : ∀ a, K a ⊆ R a) (hKP : ∀ a, K a ⊆ P)
    (hW : ∀ a, IsOpen (W a)) (hKW : ∀ a, K a ⊆ W a) (hV : ∀ a, IsOpen (V a))
    (hf : ∀ a, ContDiffOn ℝ ∞ (uncurry (f a)) (univ ×ˢ W a))
    (h0 : ∀ a, ∀ p ∈ W a, f a 0 p = p) (hfix : ∀ a s, ∀ p ∈ V a ∩ W a, f a s p = p)
    (hinj : ∀ a, ∀ s ∈ Icc (0 : ℝ) 1, InjOn (f a s) (K a))
    (hder : ∀ a, ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ K a, Bijective (fderiv ℝ (f a s) p))
    (hmaps : ∀ a, ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ K a, f a s p ∈ O a ∨ p ∈ V a) :
    ∃ Φ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, IsSupportedFamily univ Φ ∧
      (∃ δ > 0, ∀ i s, ∀ u ∈ Icc (0 : ℝ) δ,
        Φ 1 (linkStrand L i s + (0, 0, u)) = Φ 1 (linkStrand L i s) + (0, 0, u)) ∧
      (∀ k : Fin n, ∀ t ∈ Icc (0 : ℝ) 1,
        Φ 1 (spot n (Braid.strand w k (w.length * t)) t) =
          spot n (slant (straightPos n (centres (Stages.excursion l ++ w) (σ t) k))) t) ∧
      (∀ a, ∀ p ∈ K a, ∀ᶠ q in 𝓝 p, Φ 1 (bookSpot l w σ q) =
        spot n (slant (straightPos n (straightPoint (f a 1 q)))) (f a 1 q).2.2) ∧
      ∀ p ∈ P, (∀ a, p ∉ O a) → ∀ᶠ q in 𝓝 p, Φ 1 (bookSpot l w σ q) =
        spot n (slant (straightPos n (straightPoint q))) q.2.2 := by
  set B := Stages.excursion l ++ w
  have hpt : Continuous straightPoint := contDiff_straightPoint.continuous
  set pair : ℝ × ℝ × ℝ → ℝ × ℂ := fun p => (p.2.2, straightPoint p)
  have hpair : Continuous pair := (continuous_snd.comp continuous_snd).prodMk hpt
  have hre : ∀ p : ℝ × ℝ × ℝ, straightPoint p ∈ straightDomain (centres B (σ p.2.2)) →
      (straightPos n (straightPoint p)).re < n := fun p hp =>
    re_straightPos_lt (offSlits_of_mem_straightDomain hp).2
  obtain ⟨Φ₁, hΦ₁, ⟨δ₁, hδ₁, hvert⟩, hstrand, hbook⟩ := exists_straightPicture hσ hε h₀ h₁
    (hP.image hpair) (by rintro _ ⟨p, hp, rfl⟩; exact hPI p hp)
    (by rintro _ ⟨p, hp, rfl⟩; exact hPd p hp) hL
  replace hstrand : ∀ k : Fin n, ∀ t ∈ Icc (0 : ℝ) 1,
      Φ₁ 1 (spot n (Braid.strand w k (w.length * t)) t) =
        spot n (straightPos n (centres B (σ t) k)) t := hstrand
  obtain ⟨Ξ, hΞ, hwin, -⟩ := exists_windowFamily hR hRo hRu hO hOR hK hKR hW hKW hV hf h0 hfix
    hinj hder hmaps
  -- the moved picture
  set P₂ : Set (ℝ × ℝ × ℝ) := (P ∩ (⋃ a, O a)ᶜ) ∪ ⋃ a, f a 1 '' K a with hP₂
  have hmoved : ∀ a, ∀ p ∈ K a, f a 1 p ∈ O a ∨ f a 1 p = p := fun a p hp =>
    (hmaps a 1 ⟨zero_le_one, le_rfl⟩ p hp).imp id fun hV' => hfix a 1 p ⟨hV', hKW a hp⟩
  have hP₂c : IsCompact P₂ := (hP.inter_right (isOpen_iUnion hO).isClosed_compl).union
    (isCompact_iUnion fun a => (hK a).image_of_continuousOn
      ((hf a).continuousOn.comp (Continuous.prodMk_right (1 : ℝ)).continuousOn
        fun p hp => ⟨mem_univ _, hKW a hp⟩))
  have hP₂d : ∀ p ∈ P₂, p.2.2 ∈ Icc (0 : ℝ) 1 ∧
      straightPoint p ∈ straightDomain (centres B (σ p.2.2)) := by
    rintro p (⟨hp, -⟩ | hp)
    · exact ⟨hPI p hp, hPd p hp⟩
    · obtain ⟨a, q, hq, rfl⟩ := mem_iUnion.1 hp
      rcases hmoved a q hq with h | h
      · exact ⟨Ioo_subset_Icc_self (hRu a (hOR a h)).1, hOd a _ h⟩
      · rw [h]
        exact ⟨hPI q (hKP a hq), hPd q (hKP a hq)⟩
  obtain ⟨Ψ, hΨ, ⟨δ₂, hδ₂, hseg⟩, hslant⟩ := exists_slantFamily hσ hε h₀ h₁
    (hP₂c.image hpair) (by rintro _ ⟨p, hp, rfl⟩; exact (hP₂d p hp).1)
    (by rintro _ ⟨p, hp, rfl⟩; exact (hP₂d p hp).2)
  -- the windows do not reach the strands
  obtain ⟨C, hC, hCO, hid⟩ := hΞ.2.2.2
  have hcentre : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1,
      spot n (straightPos n (centres B (σ t) k)) t ∉ straightSpot n '' ⋃ a, O a := by
    rintro k t ht ⟨q, hq, e⟩
    obtain ⟨a, ha⟩ := mem_iUnion.1 hq
    have hz := straightSpot_inj (hRu a (hOR a ha)) (p := Cell.toSpace (centres B (σ t) k) t) ht
      (re_straightPos_lt (mem_openHexagon_of_near (Model.isCentres_strand B (σ t)) (k := k)
        (by show ‖centres B (σ t) k - centres B (σ t) k‖ ≤ 1 / 10; simp))).le e.symm
    have hd := hOd a q ha
    rw [← hz] at hd
    have h := (offSlits_of_mem_straightDomain hd).1 k
      (by simp [Model.frame, straightPoint, Cell.toSpace])
    norm_num [Model.frame, straightPoint, Cell.toSpace] at h
  have hfixed : ∀ x, x ∉ straightSpot n '' ⋃ a, O a → ∀ᶠ y in 𝓝 x, Ξ 1 y = y := fun x hx => by
    filter_upwards [hC.isClosed.isOpen_compl.mem_nhds fun h => hx (hCO h)] with y hy
    exact hid 1 y hy
  have key : ∀ k, ∀ᶠ u : ℝ in 𝓝 (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1,
      Ξ 1 (spot n (straightPos n (centres B (σ t) k)) t + (0, 0, u)) =
        spot n (straightPos n (centres B (σ t) k)) t + (0, 0, u) := fun k => by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_
    have hc : Continuous fun x : ℝ × ℝ =>
        spot n (straightPos n (centres B (σ x.2) k)) x.2 + (0, 0, x.1) :=
      ((contDiff_spot n).continuous.comp (continuous_snd.prodMk
        ((contDiff_straightPos n).continuous.comp
          (((continuous_apply k).comp ((Model.continuous_centres B).comp hσ.continuous)).comp
            continuous_snd)))).add
        (continuous_const.prodMk (continuous_const.prodMk continuous_fst))
    exact (hc.continuousAt (x := (0, t))).eventually (by
      simpa [show ((0 : ℝ), (0 : ℝ), (0 : ℝ)) = 0 from rfl] using hfixed _ (hcentre k t ht))
  obtain ⟨δ₃, hδ₃, hΞseg⟩ := Metric.eventually_nhds_iff.1 (eventually_all.2 key)
  set δ := min δ₁ (min δ₂ (δ₃ / 2))
  have hδ : 0 < δ := lt_min hδ₁ (lt_min hδ₂ (half_pos hδ₃))
  have hat : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) δ,
      Ψ 1 (Ξ 1 (spot n (straightPos n (centres B (σ t) k)) t + (0, 0, u))) =
        spot n (slant (straightPos n (centres B (σ t) k))) t + (0, 0, u) := by
    intro k t ht u hu
    rw [hΞseg (show dist u 0 < δ₃ by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hu.1]
        linarith [hu.2, (min_le_right δ₁ (min δ₂ (δ₃ / 2))).trans (min_le_right _ _)]) k t ht,
      hseg k t ht u ⟨hu.1, hu.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩]
  have hat₀ : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1,
      Ψ 1 (Ξ 1 (spot n (straightPos n (centres B (σ t) k)) t)) =
        spot n (slant (straightPos n (centres B (σ t) k))) t := fun k t ht => by
    simpa [show ((0 : ℝ), (0 : ℝ), (0 : ℝ)) = 0 from rfl] using hat k t ht 0 ⟨le_rfl, hδ.le⟩
  refine ⟨fun r x => Ψ r (Ξ r (Φ₁ r x)), hΨ.comp ((hΞ.mono (subset_univ _)).comp hΦ₁),
    ⟨δ, hδ, fun i s u hu => ?_⟩, fun k t ht => ?_, fun a p hp => ?_, fun p hp hout => ?_⟩
  · obtain ⟨k, t, ht, e⟩ := exists_linkStrand_eq hL i s
    have h := hvert i s u ⟨hu.1, hu.2.trans (min_le_left _ _)⟩
    rw [e] at h ⊢
    simp only [h, hstrand k t ht, hat k t ht u hu, hat₀ k t ht]
  · simp only [hstrand k t ht, hat₀ k t ht]
  · have hfc : ContinuousAt (f a 1) p :=
      ((hf a).continuousOn.comp (Continuous.prodMk_right (1 : ℝ)).continuousOn
        fun q (hq : q ∈ W a) => ⟨mem_univ _, hq⟩).continuousAt ((hW a).mem_nhds (hKW a hp))
    filter_upwards [hpair.continuousAt.eventually (hbook _ ⟨p, hKP a hp, rfl⟩), hwin a p hp,
      (hfc.tendsto.eventually (hpair.continuousAt.eventually
        (hslant _ ⟨_, Or.inr (mem_iUnion.2 ⟨a, p, hp, rfl⟩), rfl⟩)))] with q hq hqw hqs
    simp only [pair] at hq hqs
    rw [bookSpot, hq, spot_fract, show spot n (straightPos n (straightPoint q)) q.2.2 =
      straightSpot n q from rfl, hqw]
    exact hqs
  · have hx : straightSpot n p ∉ straightSpot n '' ⋃ a, O a := by
      rintro ⟨q, hq, e⟩
      obtain ⟨a, ha⟩ := mem_iUnion.1 hq
      exact hout a (straightSpot_inj (hRu a (hOR a ha)) (hPI p hp) (hre p (hPd p hp)).le e.symm ▸ ha)
    filter_upwards [hpair.continuousAt.eventually (hbook _ ⟨p, hp, rfl⟩),
      (contDiff_straightSpot n).continuous.continuousAt.eventually (hfixed _ hx),
      hpair.continuousAt.eventually
        (hslant _ ⟨p, Or.inl ⟨hp, by simpa using hout⟩, rfl⟩)] with q hq hqw hqs
    simp only [pair] at hq hqs
    rw [bookSpot, hq, spot_fract, show spot n (straightPos n (straightPoint q)) q.2.2 =
      straightSpot n q from rfl, hqw]
    exact hqs

end DefectTQFT.SurgeryHQFT.OpenBook.Coordinates

end
