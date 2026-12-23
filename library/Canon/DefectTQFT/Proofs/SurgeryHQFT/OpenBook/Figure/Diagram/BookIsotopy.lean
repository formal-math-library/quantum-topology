/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.Column
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.Picture

/-!
# The isotopy of the open book to the box

The open book on the screen is flattened at the seam and then corrected in depth in the columns.
Together this is one isotopy of space: it keeps short vertical segments at the braid vertical and
carries the book points to the corrected slanted points.  Where the flattening at the seam stands
still, the screen changes by a shift of the depth that depends only on the place across and the
height, so the order in depth is kept.

## Main definitions

* `Coordinates.flatPage`: the flattened and corrected page.
* `Coordinates.columnScreen`: the correction on the screen.

## Main results

* `Coordinates.exists_bookIsotopy`: the isotopy.
* `Coordinates.flatPage_of_still`: off the seam it is the correction alone.
* `Coordinates.boxMap_columnScreen`: the round closure reads the corrected screen.
* `Coordinates.columnScreen_near`, `Coordinates.columnScreen_lt_iff`: the correction on the screen.
-/

open Set Filter Function Manifold
open scoped ContDiff Topology Real

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Coordinates

open Model (IsCentres centres mid)
open Cell (straightPoint straightDomain)

variable {n : ℕ}

/-! ### The composed map of the pages -/

section Page

variable {ι κ : Type*} [Fintype ι] [Fintype κ] (q : ι → ℂ) (m : ι → ℝ) (ε' ρ' η : ℝ)
  (qc : κ → ℂ) (t₀ : κ → ℝ) (a : κ → ℝ × ℝ) (ρ v : ℝ)

/-- **The page after the flattening at the seam and the correction in the columns.** -/
def flatPage (t : ℝ) (y : ℂ) : ℂ :=
  columnShift qc t₀ a ρ v 1 t (seamShift q m ε' ρ' η 1 t y)

theorem seamShift_add_int (r t : ℝ) (y : ℂ) (k : ℤ) :
    seamShift q m ε' ρ' η r (t + k) y = seamShift q m ε' ρ' η r t y := by
  simp only [seamShift, seamBump_add_int]

theorem contDiff_seamShift :
    ContDiff ℝ ∞ fun x : ℝ × ℂ => seamShift q m ε' ρ' η 1 x.1 x.2 := by
  have hre : ContDiff ℝ ∞ fun x : ℝ × ℂ => x.2.re := Complex.reCLM.contDiff.comp contDiff_snd
  have hh : ContDiff ℝ ∞ fun x : ℝ × ℂ =>
      x.2.im - 1 * seamBump ε' x.1 * plateauSum q (fun i => (q i).im) ρ' x.2.re :=
    (Complex.imCLM.contDiff.comp contDiff_snd).sub
      ((contDiff_const.mul ((contDiff_seamBump ε').comp contDiff_fst)).mul
        ((contDiff_plateauSum q _ ρ').comp hre))
  exact Complex.equivRealProdCLM.symm.contDiff.comp ((hre.sub
    (((contDiff_const.mul ((contDiff_seamBump _).comp contDiff_fst)).mul
      ((contDiff_plateauSum q m ρ').comp hre)).mul
        ((Real.smoothSaturation.contDiff η).comp hh))).prodMk hh)

/-- The flattening moves across little. -/
theorem abs_re_seamShift_sub_le (hη : 0 < η) (t : ℝ) (y : ℂ) :
    |(seamShift q m ε' ρ' η 1 t y).re - y.re| ≤ 2 * η * ∑ i, |m i| := by
  simp only [seamShift, one_mul, sub_sub_cancel_left, abs_neg, abs_mul]
  have hs : |plateauSum q m ρ' y.re| ≤ ∑ i, |m i| :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => by
      rw [abs_mul, plateau, abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.smoothTransition.le_one _))
  rw [abs_of_nonneg (seamBump_mem (ε' / 2) t).1]
  calc seamBump (ε' / 2) t * |plateauSum q m ρ' y.re| *
        |Real.smoothSaturation η (y.im - seamBump ε' t * plateauSum q (fun i => (q i).im) ρ' y.re)|
      ≤ 1 * (∑ i, |m i|) * (2 * η) :=
        mul_le_mul (mul_le_mul (seamBump_mem _ t).2 hs (abs_nonneg _) zero_le_one)
          (Real.smoothSaturation.abs_le hη _) (abs_nonneg _)
          (mul_nonneg zero_le_one (Finset.sum_nonneg fun i _ => abs_nonneg _))
    _ = 2 * η * ∑ i, |m i| := by ring

/-- Across the places of the seam the flattening stands still, whatever the depth. -/
theorem seamShift_of_still (hρ' : 0 < ρ') (hε : 0 < ε') (hε' : ε' ≤ 1 / 4) {t : ℝ} {y : ℂ}
    (h : t ∈ Icc (2 * ε') (1 - 2 * ε') ∨ ∀ i, 2 * ρ' ≤ |y.re - (q i).re|) (r : ℝ) :
    seamShift q m ε' ρ' η r t y = y := by
  rcases h with h | h
  · exact seamShift_of_far q m ρ' η r hε hε' h y
  · have h0 : ∀ u : ι → ℝ, plateauSum q u ρ' y.re = 0 := fun u =>
      Finset.sum_eq_zero fun i _ => by rw [plateau_eq_zero hρ' (h i), mul_zero]
    simp [seamShift, h0]

/-- **Off the seam the page is only corrected in the columns.** -/
theorem flatPage_of_still (hρ' : 0 < ρ') (hε : 0 < ε') (hε' : ε' ≤ 1 / 4) {t : ℝ} {y : ℂ}
    (h : t ∈ Icc (2 * ε') (1 - 2 * ε') ∨ ∀ i, 2 * ρ' ≤ |y.re - (q i).re|) :
    flatPage q m ε' ρ' η qc t₀ a ρ v t y = columnShift qc t₀ a ρ v 1 t y := by
  rw [flatPage, seamShift_of_still q m ε' ρ' η hρ' hε hε' h]

theorem columnShift_sub_mul_I (r t : ℝ) (y : ℂ) (u : ℝ) :
    columnShift qc t₀ a ρ v r t (y - u * Complex.I) =
      columnShift qc t₀ a ρ v r t y - u * Complex.I := by
  apply Complex.ext <;> simp [columnShift]
  ring

end Page

/-! ### The isotopy -/

/-- The points of a compact set in the interval moved by the integers are compact in the
interval. -/
theorem isCompact_periodic_inter {K : Set (ℝ × ℂ)} (hK : IsCompact K)
    (hKI : ∀ y ∈ K, y.1 ∈ Icc (0 : ℝ) 1) :
    IsCompact ({y : ℝ × ℂ | ∃ j : ℤ, (y.1 + j, y.2) ∈ K} ∩ Icc (0 : ℝ) 1 ×ˢ univ) := by
  have hset : {y : ℝ × ℂ | ∃ j : ℤ, (y.1 + j, y.2) ∈ K} ∩ Icc (0 : ℝ) 1 ×ˢ univ =
      (⋃ j : ({-1, 0, 1} : Finset ℤ), (fun y : ℝ × ℂ => (y.1 - ((j : ℤ) : ℝ), y.2)) '' K) ∩
        Icc (0 : ℝ) 1 ×ˢ univ := by
    ext ⟨t, z⟩
    refine ⟨fun ⟨⟨j, hj⟩, ht, _⟩ => ⟨mem_iUnion.2 ⟨⟨j, ?_⟩, _, hj, by simp⟩, ht, mem_univ _⟩,
      fun ⟨h, ht⟩ => ?_⟩
    · have h := hKI _ hj
      have h₁ : (-1 : ℝ) ≤ (j : ℝ) ∧ (j : ℝ) ≤ 1 :=
        ⟨by linarith [h.1, ht.2], by linarith [h.2, ht.1]⟩
      have h₂ : -1 ≤ j ∧ j ≤ 1 := ⟨by exact_mod_cast h₁.1, by exact_mod_cast h₁.2⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    · obtain ⟨⟨j, hj⟩, ⟨t', z'⟩, hy, e⟩ := mem_iUnion.1 h
      obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ e
      exact ⟨⟨j, by simpa using hy⟩, ht⟩
  rw [hset]
  exact (isCompact_iUnion fun j : ({-1, 0, 1} : Finset ℤ) => hK.image
    ((continuous_fst.sub continuous_const).prodMk continuous_snd)).inter_right
      (isClosed_Icc.prod isClosed_univ)

variable {l w : List (Fin (n - 1) × Bool)} {σ : ℝ → ℝ}

/-- **The isotopy of the open book to the box.**  For every small enough saturation of the
flattening at the seam there is one, given that the seam stands still at the slots. -/
theorem exists_bookIsotopy (hσ : ContDiff ℝ ∞ σ) {ε : ℝ} (hε : 0 < ε)
    (h₀ : ∀ t ≤ ε, σ t = 0)
    (h₁ : ∀ t, 1 - ε ≤ t → σ t = (Stages.excursion l ++ w).length)
    {P : Set (ℝ × ℝ × ℝ)} (hP : IsCompact P) (hPI : ∀ p ∈ P, p.2.2 ∈ Icc (0 : ℝ) 1)
    (hPd : ∀ p ∈ P,
      straightPoint p ∈ straightDomain (centres (Stages.excursion l ++ w) (σ p.2.2)))
    {M : ℕ} {g : Fin M → Fin n} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) M}
    (hL : Braid.IsClosedBraidFrom w g L)
    {α : Type*} [Finite α] {R O W V K : α → Set (ℝ × ℝ × ℝ)}
    {f : α → ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hR : Pairwise (Disjoint on R))
    (hRo : ∀ c, IsOpen (R c)) (hRu : ∀ c, R c ⊆ upright n)
    (hO : ∀ c, IsOpen (O c)) (hOR : ∀ c, O c ⊆ R c)
    (hOd : ∀ c, ∀ p ∈ O c,
      straightPoint p ∈ straightDomain (centres (Stages.excursion l ++ w) (σ p.2.2)))
    (hK : ∀ c, IsCompact (K c)) (hKR : ∀ c, K c ⊆ R c) (hKP : ∀ c, K c ⊆ P)
    (hW : ∀ c, IsOpen (W c)) (hKW : ∀ c, K c ⊆ W c) (hV : ∀ c, IsOpen (V c))
    (hf : ∀ c, ContDiffOn ℝ ∞ (uncurry (f c)) (univ ×ˢ W c))
    (h0 : ∀ c, ∀ p ∈ W c, f c 0 p = p) (hfix : ∀ c s, ∀ p ∈ V c ∩ W c, f c s p = p)
    (hinj : ∀ c, ∀ s ∈ Icc (0 : ℝ) 1, InjOn (f c s) (K c))
    (hder : ∀ c, ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ K c, Bijective (fderiv ℝ (f c s) p))
    (hmaps : ∀ c, ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ K c, f c s p ∈ O c ∨ p ∈ V c)
    {ι κ : Type*} [Fintype ι] [Fintype κ] (q : ι → ℂ) (m : ι → ℝ) {ε' ρ' : ℝ} (hρ' : 0 < ρ')
    (hε'₀ : 0 < ε') (hε' : ε' ≤ 1 / 4)
    (hslot : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, t ∈ Icc (2 * ε') (1 - 2 * ε') ∨ ∀ i, 2 * ρ' ≤
      |(slant (straightPos n (centres (Stages.excursion l ++ w) (σ t) k))).re - (q i).re|)
    (qc : κ → ℂ) (t₀ : κ → ℝ) (a : κ → ℝ × ℝ) (ρ : ℝ) {v : ℝ} (hv₀ : 0 < v) (hv : v < 1 / 4) :
    ∃ η₀ > 0, ∀ η ∈ Ioc (0 : ℝ) η₀,
    ∃ Φ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, IsSupportedFamily univ Φ ∧
      (∃ δ > 0, ∀ i s, ∀ u ∈ Icc (0 : ℝ) δ,
        Φ 1 (linkStrand L i s + (0, 0, u)) = Φ 1 (linkStrand L i s) + (0, 0, u)) ∧
      (∀ k : Fin n, ∀ t ∈ Icc (0 : ℝ) 1,
        Φ 1 (spot n (Braid.strand w k (w.length * t)) t) =
          spot n (columnShift qc t₀ a ρ v 1 t
            (slant (straightPos n (centres (Stages.excursion l ++ w) (σ t) k)))) t) ∧
      (∀ c, ∀ p ∈ K c, ∀ᶠ x in 𝓝 p, Φ 1 (bookSpot l w σ x) =
        spot n (flatPage q m ε' ρ' η qc t₀ a ρ v (f c 1 x).2.2
          (slant (straightPos n (straightPoint (f c 1 x))))) (f c 1 x).2.2) ∧
      ∀ p ∈ P, (∀ c, p ∉ O c) → ∀ᶠ x in 𝓝 p, Φ 1 (bookSpot l w σ x) =
        spot n (flatPage q m ε' ρ' η qc t₀ a ρ v x.2.2
          (slant (straightPos n (straightPoint x)))) x.2.2 := by
  classical
  set B := Stages.excursion l ++ w
  obtain ⟨Φ₀, hΦ₀, ⟨δ₁, hδ₁, hvert⟩, hstrand, hgermK, hgermP⟩ := exists_screenPicture hσ hε h₀ h₁
    hP hPI hPd hL hR hRo hRu hO hOR hOd hK hKR hKP hW hKW hV hf h0 hfix hinj hder hmaps
  -- the picture and the slots on the slanted page
  set P₂ : Set (ℝ × ℝ × ℝ) := P ∪ ⋃ c, f c 1 '' K c
  have hfc : ∀ c, ContinuousOn (f c 1) (W c) := fun c =>
    (hf c).continuousOn.comp (Continuous.prodMk_right (1 : ℝ)).continuousOn
      fun p hp => ⟨mem_univ _, hp⟩
  have hP₂c : IsCompact P₂ := hP.union
    (isCompact_iUnion fun c => (hK c).image_of_continuousOn ((hfc c).mono (hKW c)))
  have hP₂d : ∀ p ∈ P₂, p.2.2 ∈ Icc (0 : ℝ) 1 ∧ straightPoint p ∈ openHexagon n := by
    rintro p (hp | hp)
    · exact ⟨hPI p hp, (offSlits_of_mem_straightDomain (hPd p hp)).2⟩
    · obtain ⟨c, x, hx, rfl⟩ := mem_iUnion.1 hp
      rcases hmaps c 1 ⟨zero_le_one, le_rfl⟩ x hx with h | h
      · exact ⟨Ioo_subset_Icc_self (hRu c (hOR c h)).1,
          (offSlits_of_mem_straightDomain (hOd c _ h)).2⟩
      · rw [hfix c 1 x ⟨h, hKW c hx⟩]
        exact ⟨hPI x (hKP c hx), (offSlits_of_mem_straightDomain (hPd x (hKP c hx))).2⟩
  set pic : ℝ × ℝ × ℝ → ℝ × ℂ := fun p => (p.2.2, slant (straightPos n (straightPoint p)))
  set slot : Fin n → ℝ → ℝ × ℂ := fun k t => (t, slant (straightPos n (centres B (σ t) k)))
  have hslant : Continuous slant :=
    continuous_id.add (Complex.continuous_ofReal.comp (Complex.continuous_im.div_const _))
  have hpic : Continuous pic := (continuous_snd.comp continuous_snd).prodMk
    (hslant.comp ((contDiff_straightPos n).continuous.comp contDiff_straightPoint.continuous))
  have hslotc : ∀ k, Continuous (slot k) := fun k => continuous_id.prodMk
    (hslant.comp ((contDiff_straightPos n).continuous.comp
      ((continuous_apply k).comp ((Model.continuous_centres B).comp hσ.continuous))))
  set C : Set (ℝ × ℂ) := pic '' P₂ ∪ ⋃ k, slot k '' Icc (0 : ℝ) 1
  have hC : IsCompact C :=
    (hP₂c.image hpic).union (isCompact_iUnion fun k => isCompact_Icc.image (hslotc k))
  have hlt : ∀ {z : ℂ}, z ∈ openHexagon n → (slant (straightPos n z)).re < n := fun {z} hz => by
    have h := (abs_le.1 (abs_slanted_le hz (r := 1) ⟨zero_le_one, le_rfl⟩).1).2
    rw [mid] at h
    simp only [slant, Complex.add_re, Complex.ofReal_re]
    linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  have hCI : ∀ y ∈ C, y.1 ∈ Icc (0 : ℝ) 1 ∧ y.2.re < n := by
    rintro y (⟨p, hp, rfl⟩ | hy)
    · exact ⟨(hP₂d p hp).1, hlt (hP₂d p hp).2⟩
    · obtain ⟨k, t, ht, rfl⟩ := mem_iUnion.1 hy
      exact ⟨ht, hlt (mem_openHexagon_of_near (Model.isCentres_strand B (σ t)) (k := k)
        (by show ‖centres B (σ t) k - centres B (σ t) k‖ ≤ 1 / 10; simp))⟩
  set H : Set (ℝ × ℂ) := {y | ∃ j : ℤ, (y.1 + j, y.2) ∈ C}
  have hH : IsCompact (H ∩ Icc (0 : ℝ) 1 ×ˢ univ) :=
    isCompact_periodic_inter hC fun y hy => (hCI y hy).1
  have hHper : ∀ t z (k : ℤ), (t, z) ∈ H → (t + k, z) ∈ H := fun t z k ⟨j, hj⟩ =>
    ⟨j - k, by simpa [add_assoc] using hj⟩
  have hCH : C ⊆ H := fun y hy => ⟨0, by simpa using hy⟩
  have hHre : ∀ y ∈ H, y.2.re < n := fun y ⟨j, hj⟩ => (hCI _ hj).2
  -- the flattening
  obtain ⟨η₁, hη₁, hseam⟩ := exists_seamFamily (n := n) q m ε' ρ' hHper hH hHre
  have hroom : ∀ᶠ η : ℝ in 𝓝 0, ∀ y ∈ C, y.2.re + 2 * η * (∑ i, |m i|) < n := by
    refine hC.eventually_forall_of_forall_eventually fun y hy => ?_
    exact ((Complex.continuous_re.comp (continuous_snd.comp continuous_snd)).add
      ((continuous_const.mul continuous_fst).mul continuous_const)).continuousAt.eventually_lt
        continuousAt_const (by simpa using (hCI y hy).2)
  obtain ⟨η₂, hη₂, hroom⟩ := Metric.eventually_nhds_iff.1 hroom
  refine ⟨min η₁ (η₂ / 2), lt_min hη₁ (half_pos hη₂), fun η hη => ?_⟩
  obtain ⟨Θ, hΘ, hΘgerm⟩ := hseam η ⟨hη.1, hη.2.trans (min_le_left _ _)⟩
  set move : ℝ × ℂ → ℝ × ℂ := fun y => (y.1, seamShift q m ε' ρ' η 1 y.1 y.2)
  have hmove : Continuous move :=
    continuous_fst.prodMk (contDiff_seamShift q m ε' ρ' η).continuous
  have hH₂re : ∀ y ∈ move '' H, y.2.re < n := by
    rintro _ ⟨y, ⟨j, hj⟩, rfl⟩
    have h := (abs_le.1 (abs_re_seamShift_sub_le q m ε' ρ' η hη.1 y.1 y.2)).2
    have := hroom (show dist η 0 < η₂ by
      rw [Real.dist_eq, sub_zero, abs_of_pos hη.1]
      linarith [hη.2.trans (min_le_right η₁ (η₂ / 2))]) _ hj
    show (seamShift q m ε' ρ' η 1 y.1 y.2).re < n
    linarith
  -- the columns
  obtain ⟨Λ, hΛ, hΛgerm⟩ := exists_columnFamily (n := n) qc t₀ a ρ hv₀ hv (K := move '' H)
    (by
      rintro t z k ⟨y, hy, e⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ e
      exact ⟨(y.1 + k, y.2), hHper _ _ k hy,
        by simp only [move, seamShift_add_int]⟩)
    (by
      have e : move '' H ∩ Icc (0 : ℝ) 1 ×ˢ univ = move '' (H ∩ Icc (0 : ℝ) 1 ×ˢ univ) := by
        ext y
        constructor
        · rintro ⟨⟨x, hx, rfl⟩, ht, -⟩
          exact ⟨x, ⟨hx, ht, mem_univ _⟩, rfl⟩
        · rintro ⟨x, ⟨hx, ht, -⟩, rfl⟩
          exact ⟨⟨x, hx, rfl⟩, ht, mem_univ _⟩
      rw [e]
      exact hH.image hmove)
    hH₂re
  have hboth : ∀ y ∈ H, ∀ᶠ x in 𝓝 y, Λ 1 (Θ 1 (spot n x.2 x.1)) =
      spot n (flatPage q m ε' ρ' η qc t₀ a ρ v x.1 x.2) x.1 := fun y hy => by
    filter_upwards [hΘgerm y hy,
      hmove.continuousAt.eventually (hΛgerm _ ⟨y, hy, rfl⟩)] with x hx hx'
    rw [hx]
    exact hx'
  refine ⟨fun r x => Λ r (Θ r (Φ₀ r x)), hΛ.comp (hΘ.comp hΦ₀), ?_, ?_, fun c p hp => ?_,
    fun p hp hout => ?_⟩
  · -- short segments at the slots
    have hslotH : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, slot k t ∈ H := fun k t ht =>
      hCH (Or.inr (mem_iUnion.2 ⟨k, t, ht, rfl⟩))
    have key : ∀ k, ∀ᶠ u : ℝ in 𝓝 (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1, t ∈ Icc (0 : ℝ) 1 →
        Λ 1 (Θ 1 (spot n ((slot k t).2 - u * Complex.I) t)) =
          spot n (columnShift qc t₀ a ρ v 1 t (slot k t).2 - u * Complex.I) t := fun k => by
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_
      have hc : Continuous fun x : ℝ × ℝ => (x.2, (slot k x.2).2 - x.1 * Complex.I) :=
        continuous_snd.prodMk (((continuous_snd.comp (hslotc k)).comp continuous_snd).sub
          ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const))
      filter_upwards [(hc.continuousAt (x := (0, t))).tendsto.eventually
        (by simpa using hboth _ (hslotH k t ht))] with ⟨u, t'⟩ hx ht'
      rw [hx, flatPage_of_still q m ε' ρ' η qc t₀ a ρ v hρ' hε'₀ hε'
        (by simpa [slot] using hslot k t' ht'), columnShift_sub_mul_I]
    obtain ⟨δ₂, hδ₂, hkey⟩ := Metric.eventually_nhds_iff.1 (eventually_all.2 key)
    refine ⟨min δ₁ (δ₂ / 2), lt_min hδ₁ (half_pos hδ₂), fun i s u hu => ?_⟩
    obtain ⟨k, t, ht, e⟩ := exists_linkStrand_eq hL i s
    have h := hvert i s u ⟨hu.1, hu.2.trans (min_le_left _ _)⟩
    rw [e] at h ⊢
    have hz := hkey (show dist (0 : ℝ) 0 < δ₂ by simpa) k t ht ht
    simp only [Complex.ofReal_zero, zero_mul, sub_zero] at hz
    simp only [h]
    simp only [hstrand k t ht, ← spot_sub_mul_I]
    rw [hz, ← spot_sub_mul_I]
    exact hkey (show dist u 0 < δ₂ by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hu.1]
      linarith [hu.2, min_le_right δ₁ (δ₂ / 2)]) k t ht ht
  · intro k t ht
    have hz := (hboth (slot k t) (hCH (Or.inr (mem_iUnion.2 ⟨k, t, ht, rfl⟩)))).self_of_nhds
    simp only [hstrand k t ht]
    rw [hz, flatPage_of_still q m ε' ρ' η qc t₀ a ρ v hρ' hε'₀ hε' (hslot k t ht)]
  · filter_upwards [hgermK c p hp, ((hfc c).continuousAt ((hW c).mem_nhds (hKW c hp))).eventually
      (hpic.continuousAt.eventually (hboth _ (hCH (Or.inl ⟨_, Or.inr (mem_iUnion.2
        ⟨c, p, hp, rfl⟩), rfl⟩))))] with x hx hx'
    rw [hx]
    exact hx'
  · filter_upwards [hgermP p hp hout, hpic.continuousAt.eventually
      (hboth _ (hCH (Or.inl ⟨p, Or.inl hp, rfl⟩)))] with x hx hx'
    rw [hx]
    exact hx'

/-! ### The correction on the screen -/

section Screen

variable {κ : Type*} [Fintype κ] (n : ℕ) (ε : ℝ) (qc : κ → ℂ) (t₀ : κ → ℝ) (a : κ → ℝ × ℝ)
  (ρ v : ℝ)

/-- **The correction on the screen**: the depth grows by the correction at the place across and
the time of the height. -/
def columnScreen (x : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (x.1 + columnDepth qc t₀ a ρ v (1 - ε - (1 - 2 * ε) * x.2.2) (mid n + 3 / 4 * (x.2.1 - 1 / 2)),
    x.2.1, x.2.2)

/-- **It keeps the order in depth.** -/
theorem columnScreen_lt_iff {x x' : ℝ × ℝ × ℝ} (h : x.2 = x'.2) :
    (columnScreen n ε qc t₀ a ρ v x).1 < (columnScreen n ε qc t₀ a ρ v x').1 ↔ x.1 < x'.1 := by
  simp [columnScreen, h]

theorem contDiff_columnScreen (hv₀ : 0 < v) (hv : v < 1 / 4) :
    ContDiff ℝ ∞ (columnScreen n ε qc t₀ a ρ v) :=
  (contDiff_fst.add ((contDiff_columnDepth qc t₀ a ρ hv₀ hv).comp
    ((contDiff_const.sub (contDiff_const.mul (contDiff_snd.comp contDiff_snd))).prodMk
      (contDiff_const.add (contDiff_const.mul
        ((contDiff_fst.comp contDiff_snd).sub contDiff_const)))))).prodMk contDiff_snd

/-- **Inside a column it adds the affine function** of the place across and the height. -/
theorem columnScreen_near (hρ : 0 < ρ) (hv₀ : 0 < v) (hv : v ≤ 1 / 4)
    (hq : Pairwise fun i j =>
      3 * ρ ≤ |(qc i).re - (qc j).re| ∨ ∀ k : ℤ, 3 * v ≤ |t₀ i - t₀ j - k|)
    {i : κ} {k : ℤ} {x : ℝ × ℝ × ℝ} (hY : |mid n + 3 / 4 * (x.2.1 - 1 / 2) - (qc i).re| ≤ ρ)
    (hH : |1 - ε - (1 - 2 * ε) * x.2.2 - t₀ i - k| ≤ v) :
    columnScreen n ε qc t₀ a ρ v x = (x.1 + ((qc i).im +
      (a i).1 * (mid n + 3 / 4 * (x.2.1 - 1 / 2) - (qc i).re) +
      (a i).2 * (1 - ε - (1 - 2 * ε) * x.2.2 - t₀ i - k)), x.2.1, x.2.2) := by
  have h := congrArg Complex.im
    (columnShift_near a hρ hv₀ hv hq (y := ⟨mid n + 3 / 4 * (x.2.1 - 1 / 2), 0⟩) hY hH)
  simp only [columnShift] at h
  simp only [columnScreen, Prod.mk.injEq, and_true]
  linarith

/-- **Outside the columns it stands still.** -/
theorem columnScreen_of_far (hρ : 0 < ρ) (hv₀ : 0 < v) (hv : v ≤ 1 / 4) {x : ℝ × ℝ × ℝ}
    (h : ∀ i, 2 * ρ ≤ |mid n + 3 / 4 * (x.2.1 - 1 / 2) - (qc i).re| ∨
      ∀ k : ℤ, 2 * v ≤ |1 - ε - (1 - 2 * ε) * x.2.2 - t₀ i - k|) :
    columnScreen n ε qc t₀ a ρ v x = x := by
  have h' := congrArg Complex.im (columnShift_of_far a 1 hρ hv₀ hv
    (q := qc) (y := ⟨mid n + 3 / 4 * (x.2.1 - 1 / 2), 0⟩) h)
  simp only [columnShift] at h'
  simp only [columnScreen]
  exact Prod.ext (by simp only; linarith) rfl

/-- **The round closure reads the corrected screen.** -/
theorem boxMap_columnScreen {ε : ℝ} (hε : 1 - 2 * ε ≠ 0) {τ : ℝ → ℝ} {p : ℝ × ℝ × ℝ}
    (hτ : τ (screen n ε p).2.2 = p.2.2) :
    boxMap ((n : ℝ) / 2 + 7 / 8) (3 / 4) 1 τ (columnScreen n ε qc t₀ a ρ v (screen n ε p)) =
      spot n (columnShift qc t₀ a ρ v 1 p.2.2 (slant (straightPos n (straightPoint p)))) p.2.2 := by
  set u := slant (straightPos n (straightPoint p))
  have ht : 1 - ε - (1 - 2 * ε) * (screen n ε p).2.2 = p.2.2 := by
    simp only [screen]
    rw [mul_div_cancel₀ _ hε]
    ring
  have hY : mid n + 3 / 4 * ((screen n ε p).2.1 - 1 / 2) = u.re := by
    simp only [screen]
    ring
  rw [columnScreen, ht, hY, boxMap, spot_eq, hτ]
  have e : (n : ℝ) / 2 + 7 / 8 - 3 / 4 * (screen n ε p).2.1 = n - u.re := by
    simp only [screen, mid, u]
    ring
  rw [e]
  simp [screen, columnShift, u]
  ring

end Screen

end DefectTQFT.SurgeryHQFT.OpenBook.Coordinates

end
