/-
Closing bands in flat coordinates.
-/
import Canon.Lemmas.Analysis.ClosingTrack

/-!
# Closing bands in flat coordinates

Finitely many pairs of germs of bands leave the wall `x = x₀` of the space `ℝ × ℝ × ℝ` outwards
at points with pairwise distinct second coordinates.  Then the two germs of each pair are the two
ends of a band (`ClosingBand.exists_closing`): the bands are smooth and immersed along their
centre lines, which are embedded, pairwise disjoint, and outside the wall except for their end
points; their second coordinates stay in any open interval containing those of the germs.

The band of the `k`-th pair follows the straightened germs out to the plane `x = X k`, where it
is lifted to a common height, carried across and let down again
(`Canon.Lemmas.Analysis.ClosingTrack`); the planes are so far apart that each band crosses the
planes of the others before it is lifted.
-/

open Set Function Filter
open scoped ContDiff Topology

noncomputable section

namespace ClosingBand

/-- Two half centre lines of a system of closing bands meet only where they are the same half
at the same parameter, or the two halves of one band at their common end. -/
theorem half_eq_half {ι : Type*} {A : ι → Bool → ℝ × ℝ → ℝ × ℝ × ℝ} {X : ι → ℝ}
    {c M y z a : ι → Bool → ℝ} {x₀ κ u Z ζ : ℝ} (hκ : 0 < κ) (hu' : 6 * u ≤ 1 / 16)
    (hA : ∀ k β, IsArm (A k β) x₀ κ u (c k β) (M k β) (y k β) (z k β) (a k β))
    (hX : ∀ k β, c k β + M k β / 4 < X k) (hXX : ∀ k k', X k' < X k → X k' ≤ (x₀ + X k) / 2)
    (hXinj : Injective X) (hy : ∀ k β k' β', |y k β - y k' β'| < 2 * κ → k = k' ∧ β = β')
    (hζ : ∀ k β, z k β + κ ≤ ζ) (hZ : ∀ k β, ζ < (z k β + Z) / 2) {k k' : ι} {β β' : Bool}
    {s s' : ℝ} (hs : s ∈ Icc (0 : ℝ) (1 / 2)) (hs' : s' ∈ Icc (0 : ℝ) (1 / 2))
    (h : half (A k β) (X k) Z (c k β) (M k β) (y k β) (z k β) (y k !β) s =
      half (A k' β') (X k') Z (c k' β') (M k' β') (y k' β') (z k' β') (y k' !β') s') :
    k = k' ∧ (β = β' ∧ s = s' ∨ s = 1 / 2 ∧ s' = 1 / 2) := by
  have hzZ : ∀ k β, z k β < Z := fun k β => by linarith [hζ k β, hZ k β]
  have hyne : ∀ k β, y k β ≠ y k !β := fun k β he => by
    have h0 := (hy k β k (!β) (by rw [he, sub_self, abs_zero]; positivity)).2
    cases β <;> simp at h0
  -- a half before its plane does not meet a half in its plane
  have mixed : ∀ (k k' : ι) (β β' : Bool) (s s' : ℝ), 0 ≤ s → s < 1 / 4 → 1 / 4 ≤ s' →
      half (A k β) (X k) Z (c k β) (M k β) (y k β) (z k β) (y k !β) s =
        half (A k' β') (X k') Z (c k' β') (M k' β') (y k' β') (z k' β') (y k' !β') s' →
      False := by
    intro k k' β β' s s' h0 h4 h4' h
    obtain ⟨hlt, hnear⟩ := half_of_lt (Z := Z) (y' := y k !β) hu' (hA k β) (hX k β) h0 h4
    have hge := half_of_ge (X := X k') (Z := Z) (y' := y k' !β') hu' (hA k' β') h4'
    have hx : X k' < X k := by
      rw [h, hge] at hlt
      exact hlt
    have hlow := half_snd_snd_lt (Z := Z) (y' := y k !β) hu' (hA k β) (hX k β) h0 h4 (by
      rw [h, hge]
      exact hXX k k' hx)
    rcases half_snd_eq_or_le (X := X k') (y' := y k' !β') hu' (hA k' β') (hzZ k' β') h4' with
      h1 | h1
    · rw [h, h1] at hnear
      obtain ⟨rfl, -⟩ := hy k' β' k β (by linarith)
      exact lt_irrefl _ hx
    · rw [← h] at h1
      linarith [hζ k β, hZ k' β']
  rcases lt_or_ge s (1 / 4) with h4 | h4 <;> rcases lt_or_ge s' (1 / 4) with h4' | h4'
  · -- both before their planes: near the lines through their ports
    have n1 := (half_of_lt (Z := Z) (y' := y k !β) hu' (hA k β) (hX k β) hs.1 h4).2
    have n2 := (half_of_lt (Z := Z) (y' := y k' !β') hu' (hA k' β') (hX k' β') hs'.1 h4').2
    rw [h] at n1
    have hd : |y k β - y k' β'| < 2 * κ := by
      rw [abs_lt] at n1 n2 ⊢
      constructor <;> linarith
    obtain ⟨rfl, rfl⟩ := hy k β k' β' hd
    refine ⟨rfl, Or.inl ⟨rfl, ?_⟩⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hl | hl
    · exact (half_fst_lt hu' (hA k β) (hX k β) hs.1 hl h4'.le).ne (congrArg Prod.fst h)
    · exact (half_fst_lt hu' (hA k β) (hX k β) hs'.1 hl h4.le).ne (congrArg Prod.fst h.symm)
  · exact (mixed k k' β β' s s' hs.1 h4 h4' h).elim
  · exact (mixed k' k β' β s' s hs'.1 h4' h4 h.symm).elim
  · -- both in their planes
    have e1 := half_of_ge (X := X k) (Z := Z) (y' := y k !β) hu' (hA k β) h4
    have e2 := half_of_ge (X := X k') (Z := Z) (y' := y k' !β') hu' (hA k' β') h4'
    have hXeq : X k = X k' := by
      have := congrArg Prod.fst h
      rwa [e1, e2] at this
    obtain rfl := hXinj hXeq
    refine ⟨rfl, ?_⟩
    by_cases hβ : β = β'
    · subst hβ
      exact Or.inl ⟨rfl, half_inj hu' (hA k β) (hzZ k β) (hyne k β) h4 h4' hs.2 hs'.2 h⟩
    · have hβ' : β' = !β := Bool.eq_not_iff.2 (Ne.symm hβ)
      subst hβ'
      rw [Bool.not_not] at h
      exact Or.inr (eq_half_of_half_eq_half hu' (hA k β) (hA k !β) (hyne k β) h4 h4' hs.2 hs'.2 h)

/-- Arms leaving the wall `x = x₀` near pairwise distant lines are joined in pairs by closing
bands, which are smooth, immersed along their centre lines, with embedded and pairwise disjoint
centre lines outside the wall. -/
theorem exists_closing_of_isArm {K : ℕ} {x₀ κ u lo hi : ℝ} {A : Fin K → Bool → ℝ × ℝ → ℝ × ℝ × ℝ}
    {c M y z a : Fin K → Bool → ℝ} (hκ : 0 < κ) (hu' : 6 * u ≤ 1 / 16)
    (hA : ∀ k β, IsArm (A k β) x₀ κ u (c k β) (M k β) (y k β) (z k β) (a k β))
    (hy : ∀ k β k' β', |y k β - y k' β'| < 2 * κ → k = k' ∧ β = β')
    (hmem : ∀ k β, y k β ∈ Icc (lo + κ) (hi - κ)) :
    ∃ C : Fin K → ℝ × ℝ → ℝ × ℝ × ℝ, (∀ k, ContDiff ℝ ∞ (C k)) ∧
      (∀ k s t, s ≤ 1 / 8 → C k (s, t) = A k false (s, t)) ∧
      (∀ k s t, 7 / 8 ≤ s → C k (s, t) = A k true (1 - s, t)) ∧
      (∀ k, ∀ s ∈ Icc (0 : ℝ) 1, Injective (fderiv ℝ (C k) (s, 0))) ∧
      (∀ k k', ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, C k (s, 0) = C k' (s', 0) →
        k = k' ∧ s = s') ∧
      (∀ k, ∀ s ∈ Ioo (0 : ℝ) 1, x₀ < (C k (s, 0)).1) ∧
      ∀ k, ∀ s ∈ Icc (0 : ℝ) 1, (C k (s, 0)).2.1 ∈ Ioo lo hi := by
  have bdd : ∀ f : Fin K → Bool → ℝ, ∃ B, ∀ k β, f k β ≤ B := fun f => by
    obtain ⟨B, hB⟩ := (Set.finite_range fun p : Fin K × Bool => f p.1 p.2).bddAbove
    exact ⟨B, fun k β => hB ⟨(k, β), rfl⟩⟩
  -- the planes
  obtain ⟨B₀, hB₀⟩ := bdd fun k β => c k β + M k β / 4 - x₀
  obtain ⟨B, hB1, hB⟩ : ∃ B : ℝ, 1 ≤ B ∧ ∀ k β, c k β + M k β / 4 - x₀ ≤ B :=
    ⟨max B₀ 1, le_max_right _ _, fun k β => (hB₀ k β).trans (le_max_left _ _)⟩
  obtain ⟨X, hXdef⟩ : ∃ X : Fin K → ℝ, ∀ k, X k = x₀ + B * 2 ^ ((k : ℕ) + 1) :=
    ⟨_, fun _ => rfl⟩
  have hpow : ∀ k : Fin K, (2 : ℝ) ≤ 2 ^ ((k : ℕ) + 1) := fun k => by
    calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ ((k : ℕ) + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hX : ∀ k β, c k β + M k β / 4 < X k := fun k β => by
    have h1 := hB k β
    have h2 := hpow k
    rw [hXdef]
    nlinarith
  have hXX : ∀ k k', X k' < X k → X k' ≤ (x₀ + X k) / 2 := fun k k' h => by
    rw [hXdef, hXdef] at h
    have h2 : (2 : ℝ) ^ ((k' : ℕ) + 1) < 2 ^ ((k : ℕ) + 1) := by nlinarith
    have h3 := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 h2
    have h1 : (2 : ℝ) ^ ((k' : ℕ) + 1) ≤ 2 ^ (k : ℕ) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    rw [hXdef, hXdef, pow_succ 2 (k : ℕ)]
    nlinarith
  have hXinj : Injective X := fun k k' h => by
    rw [hXdef, hXdef] at h
    have h2 : (2 : ℝ) ^ ((k : ℕ) + 1) = 2 ^ ((k' : ℕ) + 1) :=
      mul_left_cancel₀ (by linarith : B ≠ 0) (add_left_cancel h)
    have h3 := pow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) h2
    exact Fin.ext (by omega)
  -- the height
  obtain ⟨ζ, hζ⟩ := bdd fun k β => z k β + κ
  obtain ⟨Z₀, hZ₀⟩ := bdd fun k β => 2 * ζ - z k β
  have hZ : ∀ k β, ζ < (z k β + (Z₀ + 1)) / 2 := fun k β => by linarith [hZ₀ k β]
  have hzZ : ∀ k β, z k β < Z₀ + 1 := fun k β => by linarith [hζ k β, hZ k β]
  have hyne : ∀ k, y k false ≠ y k true := fun k he => by
    have h0 := (hy k false k true (by rw [he, sub_self, abs_zero]; positivity)).2
    simp at h0
  -- every point of a centre line is a point of one of its two halves
  have rep : ∀ (k : Fin K) (σ : ℝ), σ ∈ Icc (0 : ℝ) 1 → ∃ (β : Bool) (s : ℝ),
      s ∈ Icc (0 : ℝ) (1 / 2) ∧ closing (A k false) (A k true) (X k) (Z₀ + 1) (c k false)
        (M k false) (y k false) (z k false) (a k false) (c k true) (M k true) (y k true)
        (z k true) (a k true) (σ, 0) = half (A k β) (X k) (Z₀ + 1) (c k β) (M k β) (y k β)
        (z k β) (y k !β) s ∧ σ = (if β then 1 - s else s) ∧ (0 < σ → σ < 1 → 0 < s) := by
    intro k σ hσ
    rcases le_total σ (1 / 2) with h | h
    · exact ⟨false, σ, ⟨hσ.1, h⟩, closing_zero hu' (hA k true) h, rfl, fun h0 _ => h0⟩
    · exact ⟨true, 1 - σ, ⟨by linarith [hσ.2], by linarith⟩,
        closing_zero_of_ge hu' (hA k false) h, by simp, fun _ h1 => by linarith⟩
  refine ⟨fun k => closing (A k false) (A k true) (X k) (Z₀ + 1) (c k false) (M k false)
    (y k false) (z k false) (a k false) (c k true) (M k true) (y k true) (z k true) (a k true),
    fun k => contDiff_closing (hA k false).1 (hA k true).1,
    fun k s t hs => closing_of_le hu' (hA k true) hs t,
    fun k s t hs => closing_of_ge hu' (hA k false) hs t,
    fun k s hs => injective_fderiv_closing hu' (hA k false) (hA k true) (hX k false) (hX k true)
      (hzZ k false) (hzZ k true) (hyne k) hs.1 hs.2, ?_, ?_, ?_⟩
  · intro k k' σ hσ σ' hσ' h
    beta_reduce at h
    obtain ⟨β, s, hs, e, rfl, -⟩ := rep k σ hσ
    obtain ⟨β', s', hs', e', rfl, -⟩ := rep k' σ' hσ'
    rw [e, e'] at h
    obtain ⟨rfl, h' | h'⟩ := half_eq_half hκ hu' hA hX hXX hXinj hy hζ hZ hs hs' h
    · obtain ⟨rfl, rfl⟩ := h'
      exact ⟨rfl, rfl⟩
    · obtain ⟨rfl, rfl⟩ := h'
      refine ⟨rfl, ?_⟩
      cases β <;> cases β' <;> norm_num
  · intro k σ hσ
    obtain ⟨β, s, hs, e, -, h0⟩ := rep k σ ⟨hσ.1.le, hσ.2.le⟩
    beta_reduce
    rw [e]
    exact lt_half_fst hu' (hA k β) (hX k β) (h0 hσ.1 hσ.2)
  · intro k σ hσ
    obtain ⟨β, s, hs, e, -, -⟩ := rep k σ hσ
    beta_reduce
    rw [e]
    exact half_snd_fst_mem hu' (hA k β) (hmem k β) (hmem k _) hs.1

/-- **Closing bands in flat coordinates.**  Finitely many pairs of germs of bands leave the wall
`x = x₀` outwards at points whose second coordinates are pairwise distinct and lie in the
interval `(lo, hi)`.  Then there are smooth bands `C k` that agree with the first germ of the
`k`-th pair near `s = 0` and with the second one, run backwards, near `s = 1`, are immersed along
their centre lines `s ↦ C k (s, 0)`, `s ∈ [0, 1]`, and whose centre lines are embedded, pairwise
disjoint, outside the wall for `0 < s < 1`, with second coordinates in `(lo, hi)`. -/
theorem exists_closing {K : ℕ} {x₀ lo hi : ℝ} (H : Fin K → Bool → ℝ × ℝ → ℝ × ℝ × ℝ)
    (hH : ∀ k β, ContDiff ℝ ∞ (H k β)) (hwall : ∀ k β, (H k β (0, 0)).1 = x₀)
    (hout : ∀ k β, 0 < (fderiv ℝ (H k β) (0, 0) (1, 0)).1)
    (himm : ∀ k β, Injective (fderiv ℝ (H k β) (0, 0)))
    (hne : ∀ k β k' β', (H k β (0, 0)).2.1 = (H k' β' (0, 0)).2.1 → k = k' ∧ β = β')
    (hmem : ∀ k β, (H k β (0, 0)).2.1 ∈ Ioo lo hi) :
    ∃ (C : Fin K → ℝ × ℝ → ℝ × ℝ × ℝ) (η : ℝ), 0 < η ∧ (∀ k, ContDiff ℝ ∞ (C k)) ∧
      (∀ k s t, s ≤ η → C k (s, t) = H k false (s, t)) ∧
      (∀ k s t, 1 - η ≤ s → C k (s, t) = H k true (1 - s, t)) ∧
      (∀ k, ∀ s ∈ Icc (0 : ℝ) 1, Injective (fderiv ℝ (C k) (s, 0))) ∧
      (∀ k k', ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, C k (s, 0) = C k' (s', 0) →
        k = k' ∧ s = s') ∧
      (∀ k, ∀ s ∈ Ioo (0 : ℝ) 1, x₀ < (C k (s, 0)).1) ∧
      ∀ k, ∀ s ∈ Icc (0 : ℝ) 1, (C k (s, 0)).2.1 ∈ Ioo lo hi := by
  have pos : ∀ {ι : Type} [Finite ι] (f : ι → ℝ), (∀ i, 0 < f i) → ∃ δ > 0, ∀ i, δ ≤ f i := by
    intro ι _ f hf
    rcases isEmpty_or_nonempty ι with hι | hι
    · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
    · obtain ⟨i₀, hi₀⟩ := Finite.exists_min f
      exact ⟨f i₀, hf i₀, hi₀⟩
  -- the distance of the lines through the ports, and their distance from the ends of the interval
  obtain ⟨κ₁, hκ₁, hgap⟩ := pos (fun p : {p : (Fin K × Bool) × (Fin K × Bool) // p.1 ≠ p.2} =>
      |(H p.1.1.1 p.1.1.2 (0, 0)).2.1 - (H p.1.2.1 p.1.2.2 (0, 0)).2.1| / 2) (fun p => by
    have hp : (H p.1.1.1 p.1.1.2 (0, 0)).2.1 ≠ (H p.1.2.1 p.1.2.2 (0, 0)).2.1 := fun he =>
      p.2 (Prod.ext (hne _ _ _ _ he).1 (hne _ _ _ _ he).2)
    exact half_pos (abs_pos.2 (sub_ne_zero.2 hp)))
  obtain ⟨κ₂, hκ₂, hwin⟩ := pos (fun p : Fin K × Bool =>
      min ((H p.1 p.2 (0, 0)).2.1 - lo) (hi - (H p.1 p.2 (0, 0)).2.1)) (fun p =>
    lt_min (sub_pos.2 (hmem p.1 p.2).1) (sub_pos.2 (hmem p.1 p.2).2))
  have hκ : 0 < min κ₁ κ₂ := lt_min hκ₁ hκ₂
  -- the common scale of the arms
  have hev : ∀ᶠ u in 𝓝[>] (0 : ℝ),
      (∀ k β, IsPortZone (H k β) (min κ₁ κ₂) u) ∧ 6 * u ≤ 1 / 16 ∧ 0 < u := by
    refine (eventually_all.2 fun k => eventually_all.2 fun β =>
      eventually_isPortZone (hH k β) (hout k β) (himm k β) hκ).and ?_
    have h96 : Iio (1 / 96 : ℝ) ∈ 𝓝[>] (0 : ℝ) :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num))
    filter_upwards [h96, self_mem_nhdsWithin] with u hu hu0
    have hu' : u < 1 / 96 := hu
    exact ⟨by linarith, hu0⟩
  obtain ⟨u, hz, hu', hu⟩ := hev.exists
  have hA : ∀ k β, IsArm (arm (H k β) u) x₀ (min κ₁ κ₂) u
      ((H k β (3 * u, 0)).1 - 2 * (tang (H k β) 0).1 * (3 * u)) (2 * (tang (H k β) 0).1)
      (H k β (0, 0)).2.1 (H k β (0, 0)).2.2 (armCoef (H k β) u) := fun k β => by
    have h := (hz k β).isArm (hout k β)
    rwa [hwall k β] at h
  have hy : ∀ k β k' β', |(H k β (0, 0)).2.1 - (H k' β' (0, 0)).2.1| < 2 * min κ₁ κ₂ →
      k = k' ∧ β = β' := by
    intro k β k' β' hlt
    by_contra hcon
    have hp : ((k, β), (k', β')).1 ≠ ((k, β), (k', β')).2 := fun he =>
      hcon ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩
    have h2 := hgap ⟨((k, β), (k', β')), hp⟩
    simp only at h2
    linarith [min_le_left κ₁ κ₂]
  have hmem' : ∀ k β, (H k β (0, 0)).2.1 ∈ Icc (lo + min κ₁ κ₂) (hi - min κ₁ κ₂) := by
    intro k β
    have h2 := hwin (k, β)
    have h3 := min_le_right κ₁ κ₂
    have h4 := min_le_left ((H k β (0, 0)).2.1 - lo) (hi - (H k β (0, 0)).2.1)
    have h5 := min_le_right ((H k β (0, 0)).2.1 - lo) (hi - (H k β (0, 0)).2.1)
    constructor <;> linarith
  obtain ⟨C, hC, h0, h1, himmC, hemb, hx, hwin'⟩ := exists_closing_of_isArm hκ hu' hA hy hmem'
  refine ⟨C, u, hu, hC, fun k s t hs => ?_, fun k s t hs => ?_, himmC, hemb, hx, hwin'⟩
  · rw [h0 k s t (by linarith), arm_of_le hu hs]
  · rw [h1 k s t (by linarith), arm_of_le hu (by linarith)]

end ClosingBand
