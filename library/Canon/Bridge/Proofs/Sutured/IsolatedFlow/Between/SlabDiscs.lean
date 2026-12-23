/-
The discs of the zeros in the slab and the fibres between them.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Between.Band
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Between.SlabZero
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Extension
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Reverse

/-!
# Discs in the slab

Where a side flow is the field between the edges in a band about the sheet, the disc out of a
middle zero of index one, the disc into one of index two and the lines at all the zeros of the
slab lie between the outer slices.  A middle zero is joined only to the two zeros of the other
index over its saddle, each time by the fibre between them.

## Main results

* `Canon.Sutured.slabRate_pos_outer`
* `Canon.Sutured.SheetTube.IsProductField.slab_sets`
* `Canon.Sutured.BetweenData.IsProduct.slab_discs`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff
open Sutured

namespace Canon.Sutured

/-- The speed is positive just outside the outer zeros. -/
theorem slabRate_pos_outer {r β : ℝ} (hr : 0 < r) (hr4 : 4 * r ≤ 1)
    (hβ : β ∈ Ioo (slabAngle r (-4)) (slabAngle r (-3)) ∨
      β ∈ Ioo (slabAngle r 3) (slabAngle r 4)) : 0 < slabRate r β := by
  have key : ∀ τ : ℝ, |τ| ≤ 4 → 0 < SlabProfile.speed τ →
      0 < slabRate r (slabAngle r τ) := fun τ hτ hs => by
    have h1 : |r * τ / 2| ≤ 1 / 2 := by
      rw [abs_div, abs_mul, abs_of_pos hr, abs_two]
      nlinarith [abs_nonneg τ]
    have hre := half_lt_cos_slabAngle h1
    rw [slabRate, SlabAngle.speedShift_inner (by rw [Complex.exp_ofReal_mul_I_re]; exact hre.le)
      (by rw [slope_exp τ hr.ne']; exact hτ), slope_exp τ hr.ne', Complex.exp_ofReal_mul_I_re,
      add_sub_cancel]
    exact mul_pos (mul_pos hs (SlabProfile.slowing_pos hr)) (by linarith)
  rcases hβ with hβ | hβ <;> obtain ⟨τ, ⟨hτ1, hτ2⟩, rfl⟩ := exists_slabAngle_eq hr hβ <;>
    refine key τ (abs_le.2 ⟨by linarith, by linarith⟩) ?_ <;> rw [SlabProfile.speed]
  · refine mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg ?_ ?_) ?_) ?_
    exacts [SlabProfile.kink_neg (by linarith), SlabProfile.kink_neg (by linarith),
      SlabProfile.kink_neg (by linarith), SlabProfile.kink_neg (by linarith)]
  · refine mul_pos (mul_pos (mul_pos ?_ ?_) ?_) ?_
    exacts [SlabProfile.kink_pos (by linarith), SlabProfile.kink_pos (by linarith),
      SlabProfile.kink_pos (by linarith), SlabProfile.kink_pos (by linarith)]

namespace SheetTube.IsProductField

variable {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {h : N → ℝ} {φ : N → ℂ} {T : SheetTube h φ} {Z X : N → EuclideanSpace ℝ (Fin 3)}

/-- **The sets at the zeros of the slab** over a point of the open sheet: the set out of the middle
zero of index one and that into the one of index two are bands between their neighbours, and the
other sets that stay next to the sheet are single angles. -/
theorem slab_sets {r : ℝ} (hP : T.IsProductField Z X (slabRate r) (slabAngle r 4)) (hr : 0 < r)
    (hr4 : 4 * r ≤ 1) {x₀ : N} (hx₀ : 0 < h x₀) (hx₁ : φ x₀ = 1) :
    unstableIn h Z (T.flow (slabAngle r (-1)) x₀) =
        T.over (Ioo (slabAngle r (-3)) (slabAngle r 1)) (unstableIn h X x₀) ∧
      stableIn h Z (T.flow (slabAngle r 1) x₀) =
        T.over (Ioo (slabAngle r (-1)) (slabAngle r 3)) (stableIn h X x₀) ∧
      stableIn h Z (T.flow (slabAngle r (-1)) x₀) =
        T.over {slabAngle r (-1)} (stableIn h X x₀) ∧
      unstableIn h Z (T.flow (slabAngle r 1) x₀) =
        T.over {slabAngle r 1} (unstableIn h X x₀) ∧
      stableIn h Z (T.flow (slabAngle r 3) x₀) =
        T.over {slabAngle r 3} (stableIn h X x₀) ∧
      unstableIn h Z (T.flow (slabAngle r (-3)) x₀) =
        T.over {slabAngle r (-3)} (unstableIn h X x₀) := by
  set a : ℝ → ℝ := slabAngle r with had
  have hmono : StrictMono a := strictMono_slabAngle hr
  have hr3 : 3 * r ≤ 1 := by linarith
  have l : ∀ {p q : ℝ}, p < q → a p < a q := fun hpq => hmono hpq
  have inb : ∀ {τ : ℝ}, |τ| < 4 → -a 4 < a τ ∧ a τ < a 4 := fun hτ =>
    ⟨slabAngle_neg r 4 ▸ l (abs_lt.1 hτ).1, l (abs_lt.1 hτ).2⟩
  have hz : ∀ τ, τ = -3 ∨ τ = -1 ∨ τ = 1 ∨ τ = 3 → slabRate r (a τ) = 0 := fun τ hτ =>
    slabRate_slabAngle hr.ne' (by
      rcases hτ with rfl | rfl | rfl | rfl <;> exact abs_le.2 ⟨by linarith, by linarith⟩) hτ
  have z3n : slabRate r (a (-3)) = 0 := hz (-3) (by norm_num)
  have z1n : slabRate r (a (-1)) = 0 := hz (-1) (by norm_num)
  have z1 : slabRate r (a 1) = 0 := hz 1 (by norm_num)
  have z3 : slabRate r (a 3) = 0 := hz 3 (by norm_num)
  have pmid : ∀ β ∈ Ioo (a (-1)) (a 1), 0 < slabRate r β := fun β hβ => slabRate_pos hr hr3 hβ
  have nlow : ∀ β ∈ Ioo (a (-3)) (a (-1)), slabRate r β < 0 := fun β hβ =>
    slabRate_neg hr hr3 (Or.inl hβ)
  have nup : ∀ β ∈ Ioo (a 1) (a 3), slabRate r β < 0 := fun β hβ =>
    slabRate_neg hr hr3 (Or.inr hβ)
  have pbot : ∀ β ∈ Ioo (a (-(7 / 2))) (a (-3)), 0 < slabRate r β := fun β hβ =>
    slabRate_pos_outer hr hr4 (Or.inl ⟨(l (by norm_num)).trans hβ.1, hβ.2⟩)
  have ptop : ∀ β ∈ Ioo (a 3) (a (7 / 2)), 0 < slabRate r β := fun β hβ =>
    slabRate_pos_outer hr hr4 (Or.inr ⟨hβ.1, hβ.2.trans (l (by norm_num))⟩)
  have hN := hP.neg
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hP.unstableIn_eq_of_repelling hx₀ hx₁ (inb (by norm_num)).1
      (inb (by norm_num)).2 (l (by norm_num)) (l (by norm_num)) z3n z1 z1n nlow pmid
  · rw [← unstableIn_neg, ← unstableIn_neg h X]
    exact hN.unstableIn_eq_of_repelling hx₀ hx₁ (inb (by norm_num)).1
      (inb (by norm_num)).2 (l (by norm_num)) (l (by norm_num)) (by simp [z1n]) (by simp [z3])
      (by simp [z1]) (fun β hβ => neg_neg_of_pos (pmid β hβ)) fun β hβ => neg_pos.2 (nup β hβ)
  · rw [← unstableIn_neg, ← unstableIn_neg h X]
    exact hN.unstableIn_eq_of_attracting (α := a (-3)) (β := a 1) hx₀ hx₁
      (inb (by norm_num)).1 (inb (by norm_num)).2 (l (by norm_num)) (l (by norm_num))
      (by simp [z1n]) (fun β hβ => neg_pos.2 (nlow β hβ)) fun β hβ => neg_neg_of_pos (pmid β hβ)
  · exact hP.unstableIn_eq_of_attracting hx₀ hx₁ (inb (by norm_num)).1
      (inb (by norm_num)).2 (l (by norm_num)) (l (by norm_num)) z1 pmid nup
  · rw [← unstableIn_neg, ← unstableIn_neg h X]
    exact hN.unstableIn_eq_of_attracting (α := a 1) (β := a (7 / 2)) hx₀ hx₁
      (inb (by norm_num)).1 (inb (by norm_num)).2 (l (by norm_num)) (l (by norm_num))
      (by simp [z3]) (fun β hβ => neg_pos.2 (nup β hβ)) fun β hβ => neg_neg_of_pos (ptop β hβ)
  · exact hP.unstableIn_eq_of_attracting hx₀ hx₁ (inb (by norm_num)).1
      (inb (by norm_num)).2 (l (by norm_num)) (l (by norm_num)) z3n pbot nlow

end SheetTube.IsProductField

namespace BetweenData.IsProduct

variable {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {o : Manifold.Orientation (𝓡 3) N} {h s : N → ℝ} {φ : N → ℂ}

/-- **The discs of the slab.** -/
theorem slab_discs {B : BetweenData h s φ} {T : SheetTube h φ} {G : SheetFlow o h s φ}
    (hB : B.IsProduct T G.field) {F : SideFlow o h s} {d : ℕ}
    {lo hi : SideFlow.SlabIndex d G.size ≃ Fin F.size} {r : ℝ} (hr : 0 < r) (hr8 : r ≤ 1 / 8)
    (hb : slabAngle r 4 ≤ T.width)
    (hZ : ∀ y, 0 ≤ h y → |(φ y).arg| ≤ slabAngle r 4 → F.field y = B.field r y)
    (hlm : ∀ z, F.low (lo (SideFlow.mid z)) = T.flow (slabAngle r (-1)) (G.saddle z))
    (hlo : ∀ z, F.low (lo (SideFlow.outer z)) = T.flow (slabAngle r 3) (G.saddle z))
    (hhm : ∀ z, F.high (hi (SideFlow.mid z)) = T.flow (slabAngle r 1) (G.saddle z))
    (hho : ∀ z, F.high (hi (SideFlow.outer z)) = T.flow (slabAngle r (-3)) (G.saddle z)) :
    (∀ z : Fin G.size, ∀ x,
      x ∈ unstableIn h F.field (F.low (lo (SideFlow.mid z))) ∪
          stableIn h F.field (F.high (hi (SideFlow.mid z))) ∪
          stableIn h F.field (F.low (lo (SideFlow.mid z))) ∪
          unstableIn h F.field (F.high (hi (SideFlow.mid z))) ∪
          stableIn h F.field (F.low (lo (SideFlow.outer z))) ∪
          unstableIn h F.field (F.high (hi (SideFlow.outer z))) →
        0 ≤ h x ∧ (φ x).arg ∈ Icc (slabAngle r (-3)) (slabAngle r 3)) ∧
    (∀ z, unstableIn h F.field (F.low (lo (SideFlow.mid z))) ⊆ B.middle r) ∧
    (∀ z, stableIn h F.field (F.high (hi (SideFlow.mid z))) ⊆ B.middle r) ∧
    (∀ z j, (F.connection (lo (SideFlow.mid z)) (hi j)).Nonempty →
      j = SideFlow.mid z ∨ j = SideFlow.outer z) ∧
    (∀ z i, (F.connection (lo i) (hi (SideFlow.mid z))).Nonempty →
      i = SideFlow.mid z ∨ i = SideFlow.outer z) ∧
    (∀ z, IsConnected (F.connection (lo (SideFlow.mid z)) (hi (SideFlow.mid z)))) ∧
    (∀ z, IsConnected (F.connection (lo (SideFlow.mid z)) (hi (SideFlow.outer z)))) ∧
    ∀ z, IsConnected (F.connection (lo (SideFlow.outer z)) (hi (SideFlow.mid z))) := by
  set a : ℝ → ℝ := slabAngle r with had
  have hmono : StrictMono a := strictMono_slabAngle hr
  have hneg : ∀ τ, a (-τ) = -a τ := slabAngle_neg r
  have hr3 : 3 * r ≤ 1 := by linarith
  have hr4 : 4 * r ≤ 1 := by linarith
  have l : ∀ {p q : ℝ}, p < q → a p < a q := fun hpq => hmono hpq
  have hz : ∀ τ, τ = -3 ∨ τ = -1 ∨ τ = 1 ∨ τ = 3 → slabRate r (a τ) = 0 := fun τ hτ =>
    slabRate_slabAngle hr.ne' (abs_mul_root_le hr (by linarith) hτ) hτ
  have z3n : slabRate r (a (-3)) = 0 := hz (-3) (by norm_num)
  have z1n : slabRate r (a (-1)) = 0 := hz (-1) (by norm_num)
  have z1 : slabRate r (a 1) = 0 := hz 1 (by norm_num)
  have z3 : slabRate r (a 3) = 0 := hz 3 (by norm_num)
  have pmid : ∀ β ∈ Ioo (a (-1)) (a 1), 0 < slabRate r β := fun β hβ => slabRate_pos hr hr3 hβ
  have nlow : ∀ β ∈ Ioo (a (-3)) (a (-1)), slabRate r β < 0 := fun β hβ =>
    slabRate_neg hr hr3 (Or.inl hβ)
  have nup : ∀ β ∈ Ioo (a 1) (a 3), slabRate r β < 0 := fun β hβ =>
    slabRate_neg hr hr3 (Or.inr hβ)
  have pbot : ∀ β ∈ Ioo (a (-(7 / 2))) (a (-3)), 0 < slabRate r β := fun β hβ =>
    slabRate_pos_outer hr hr4 (Or.inl ⟨(l (by norm_num)).trans hβ.1, hβ.2⟩)
  have ptop : ∀ β ∈ Ioo (a 3) (a (7 / 2)), 0 < slabRate r β := fun β hβ =>
    slabRate_pos_outer hr hr4 (Or.inr ⟨hβ.1, hβ.2.trans (l (by norm_num))⟩)
  have sbot : 0 ≤ slabRate r (a (-(7 / 2))) :=
    (slabRate_pos_outer hr hr4 (Or.inl ⟨l (by norm_num), l (by norm_num)⟩)).le
  have stop : 0 ≤ slabRate r (a (7 / 2)) :=
    (slabRate_pos_outer hr hr4 (Or.inr ⟨l (by norm_num), l (by norm_num)⟩)).le
  -- angles strictly in the band
  have inb : ∀ {τ : ℝ}, |τ| < 4 → -a 4 < a τ ∧ a τ < a 4 := fun hτ =>
    ⟨hneg 4 ▸ l (abs_lt.1 hτ).1, l (abs_lt.1 hτ).2⟩
  have hP := hB.isProductField G.contMDiff_field F.contMDiff_field hr.ne' hb hZ
  have hN := hP.neg
  have hsd : ∀ z : Fin G.size, 0 < h (G.saddle z) ∧ φ (G.saddle z) = 1 := fun z =>
    ⟨(G.saddle_mem z).1, (G.saddle_mem z).2.1⟩
  -- the discs
  have hsets := fun z => hP.slab_sets hr hr4 (hsd z).1 (hsd z).2
  have hU : ∀ z, unstableIn h F.field (F.low (lo (SideFlow.mid z))) =
      T.over (Ioo (a (-3)) (a 1)) (unstableIn h G.field (G.saddle z)) := fun z => by
    rw [hlm z]; exact (hsets z).1
  have hS : ∀ z, stableIn h F.field (F.high (hi (SideFlow.mid z))) =
      T.over (Ioo (a (-1)) (a 3)) (stableIn h G.field (G.saddle z)) := fun z => by
    rw [hhm z]; exact (hsets z).2.1
  have hLm : ∀ z, stableIn h F.field (F.low (lo (SideFlow.mid z))) =
      T.over {a (-1)} (stableIn h G.field (G.saddle z)) := fun z => by
    rw [hlm z]; exact (hsets z).2.2.1
  have hHm : ∀ z, unstableIn h F.field (F.high (hi (SideFlow.mid z))) =
      T.over {a 1} (unstableIn h G.field (G.saddle z)) := fun z => by
    rw [hhm z]; exact (hsets z).2.2.2.1
  have hLo : ∀ z, stableIn h F.field (F.low (lo (SideFlow.outer z))) =
      T.over {a 3} (stableIn h G.field (G.saddle z)) := fun z => by
    rw [hlo z]; exact (hsets z).2.2.2.2.1
  have hHo : ∀ z, unstableIn h F.field (F.high (hi (SideFlow.outer z))) =
      T.over {a (-3)} (unstableIn h G.field (G.saddle z)) := fun z => by
    rw [hho z]; exact (hsets z).2.2.2.2.2
  have hwid : ∀ {y : N}, (φ y).arg ∈ Icc (a (-3)) (a 3) → |(φ y).arg| ≤ T.width := fun hy => by
    have := l (show (3 : ℝ) < 4 by norm_num)
    rw [hneg] at hy
    exact (abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩ : _ ≤ a 4).trans hb
  -- a foot over separatrices into and out of saddles is a saddle
  have hfoot : ∀ {z z'} {y : N}, 0 < h y → |(φ y).arg| ≤ T.width →
      T.foot y ∈ unstableIn h G.field (G.saddle z) →
      T.foot y ∈ stableIn h G.field (G.saddle z') → T.foot y = G.saddle z ∧ z' = z := by
    intro z z' y hy ha hu hs
    have he := G.no_connection z z' _ ⟨hu, hs⟩ (T.foot_spec hy.le ha).2.1
    obtain ⟨Θ, hΘ⟩ := exists_isFlowOf G.contMDiff_field
    obtain ⟨-, hl⟩ := (mem_stableIn_iff G.contMDiff_field hΘ).1 hs
    rw [he] at hl
    exact ⟨he, (G.injective (tendsto_nhds_unique (tendsto_const_nhds.congr fun t =>
      (hΘ.eq_self_of_field_eq_zero G.contMDiff_field (G.saddle_mem z).2.2 t).symm) hl)).symm⟩
  have hline : ∀ (z : Fin G.size) {p q : ℝ} {y : N}, 0 < h y →
      (φ y).arg ∈ Icc (a (-3)) (a 3) → (φ y).arg ∈ Ioo (a p) (a q) →
      T.foot y = G.saddle z → y ∈ (fun β => T.flow β (G.saddle z)) '' Ioo (a p) (a q) :=
    fun z p q y hy hya hyI he => ⟨_, hyI, by
      show T.flow (φ y).arg (G.saddle z) = y
      rw [← he]; exact (T.foot_spec hy.le (hwid hya)).2.2⟩
  have hconn : ∀ (z : Fin G.size) (p q : ℝ), p < q →
      IsConnected ((fun β => T.flow β (G.saddle z)) '' Ioo (a p) (a q)) := fun z p q hpq =>
    (isConnected_Ioo (hmono hpq)).image _
      (T.isFlow.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
  have hpt : ∀ (z : Fin G.size) {β : ℝ}, β ∈ Icc (a (-3)) (a 3) →
      0 < h (T.flow β (G.saddle z)) ∧ (φ (T.flow β (G.saddle z))).arg = β ∧
        T.foot (T.flow β (G.saddle z)) = G.saddle z := fun z β hβ => by
    refine hP.flow_spec (hsd z).1 (hsd z).2 ?_
    rw [abs_le]
    constructor <;>
      linarith [hβ.1, hβ.2, hneg 3, l (show (3 : ℝ) < 4 by norm_num)]
  have hself : ∀ z, G.saddle z ∈ unstableIn h G.field (G.saddle z) ∧
      G.saddle z ∈ stableIn h G.field (G.saddle z) := fun z =>
    mem_unstableIn_self (hsd z).1 (G.saddle_mem z).2.2
  -- the zeros of the speed between the outer ones
  have hroot : ∀ β ∈ Icc (a (-3)) (a 3), slabRate r β = 0 →
      β = a (-3) ∨ β = a (-1) ∨ β = a 1 ∨ β = a 3 := by
    intro β hβ h0
    rcases lt_trichotomy β (a (-1)) with h1 | h1 | h1
    · rcases hβ.1.lt_or_eq with h2 | h2
      · exact absurd h0 (nlow β ⟨h2, h1⟩).ne
      · exact Or.inl h2.symm
    · exact Or.inr (Or.inl h1)
    rcases lt_trichotomy β (a 1) with h2 | h2 | h2
    · exact absurd h0 (pmid β ⟨h1, h2⟩).ne'
    · exact Or.inr (Or.inr (Or.inl h2))
    rcases hβ.2.lt_or_eq with h3 | h3
    · exact absurd h0 (nup β ⟨h2, h3⟩).ne
    · exact Or.inr (Or.inr (Or.inr h3))
  have hsaddle : ∀ {x : N}, 0 ≤ h x → |(φ x).arg| ≤ T.width → G.field (T.foot x) = 0 →
      ∃ z, T.foot x = G.saddle z := fun {x} hx ha h0 => by
    obtain ⟨hfx, hf1, -⟩ := T.foot_spec hx ha
    by_contra! hn
    have := G.increases _ hfx hf1 (by rintro ⟨z, hz⟩; exact hn z hz.symm)
    rw [rateAlong, h0] at this
    exact this.ne' (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) G.height (T.foot x)).map_zero
  have hin3 : ∀ {p q : ℝ}, -3 ≤ p → q ≤ 3 → Icc (a p) (a q) ⊆ Icc (a (-3)) (a 3) :=
    fun hp hq => Icc_subset_Icc (hmono.monotone hp) (hmono.monotone hq)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z x hx
    simp only [mem_union, hU, hS, hLm, hHm, hLo, hHo] at hx
    rcases hx with (((((⟨h1, h2, -⟩ | ⟨h1, h2, -⟩) | ⟨h1, h2, -⟩) | ⟨h1, h2, -⟩) | ⟨h1, h2, -⟩) |
      ⟨h1, h2, -⟩) <;> refine ⟨h1.le, ?_⟩
    · exact hin3 le_rfl (by norm_num) (Ioo_subset_Icc_self h2)
    · exact hin3 (by norm_num) le_rfl (Ioo_subset_Icc_self h2)
    all_goals
      rw [show (φ x).arg = _ from h2]
      exact ⟨hmono.monotone (by norm_num), hmono.monotone (by norm_num)⟩
  · intro z x hx
    rw [hU] at hx
    exact B.mem_middle_of_arg hr (by linarith) hx.1.le
      ⟨hx.2.1.1, hx.2.1.2.trans (l (by norm_num))⟩
  · intro z x hx
    rw [hS] at hx
    exact B.mem_middle_of_arg hr (by linarith) hx.1.le
      ⟨(l (by norm_num)).trans hx.2.1.1, hx.2.1.2⟩
  · rintro z k ⟨x, hu, hs⟩
    rw [hU] at hu
    obtain ⟨hx, hxa, hxu⟩ := hu
    have hs' : x ∈ unstableIn h (fun y => -F.field y) (F.high (hi k)) := by rwa [unstableIn_neg]
    obtain ⟨hw0, hwa, hwz, hwX, hwfl, hxs⟩ := hN.limit_of_mem_unstableIn
      (α := a (-3)) (β := a 1) (inb (by norm_num)).1 (inb (by norm_num)).2 (by simp [z3n])
      (by simp [z1]) hs' (Ioo_subset_Icc_self hxa)
    have hwa3 := hin3 le_rfl (by norm_num) hwa
    obtain ⟨z', hz'⟩ := hsaddle hw0 (hwid hwa3) (neg_eq_zero.1 hwX)
    rw [unstableIn_neg, hz'] at hxs
    obtain ⟨-, rfl⟩ := hfoot hx (hwid (hin3 le_rfl (by norm_num) (Ioo_subset_Icc_self hxa))) hxu hxs
    rw [hz'] at hwfl
    rcases hroot _ hwa3 (by simpa using hwz) with e | e | e | e
    · exact Or.inr (hi.injective (F.injective.comp Sum.inr_injective
        ((hwfl ▸ e ▸ hho z').symm) : hi k = hi (SideFlow.outer z')))
    · have := F.injective (a₁ := Sum.inl (lo (SideFlow.mid z'))) (a₂ := Sum.inr (hi k))
        (show F.low _ = F.high _ by rw [hlm, ← hwfl, e])
      exact absurd this Sum.inl_ne_inr
    · exact Or.inl (hi.injective (F.injective.comp Sum.inr_injective
        ((hwfl ▸ e ▸ hhm z').symm) : hi k = hi (SideFlow.mid z')))
    · linarith [hwa.2, e, l (show (1 : ℝ) < 3 by norm_num)]
  · rintro z k ⟨x, hu, hs⟩
    rw [hS] at hs
    obtain ⟨hx, hxa, hxs⟩ := hs
    obtain ⟨hw0, hwa, hwz, hwX, hwfl, hxu⟩ := hP.limit_of_mem_unstableIn
      (α := a (-1)) (β := a 3) (inb (by norm_num)).1 (inb (by norm_num)).2 z1n.le z3.ge hu
      (Ioo_subset_Icc_self hxa)
    have hwa3 := hin3 (by norm_num) le_rfl hwa
    obtain ⟨z', hz'⟩ := hsaddle hw0 (hwid hwa3) hwX
    rw [hz'] at hxu
    obtain ⟨-, rfl⟩ := hfoot hx (hwid (hin3 (by norm_num) le_rfl (Ioo_subset_Icc_self hxa))) hxu hxs
    rw [hz'] at hwfl
    rcases hroot _ hwa3 hwz with e | e | e | e
    · linarith [hwa.1, e, l (show (-3 : ℝ) < -1 by norm_num)]
    · exact Or.inl (lo.injective (F.injective.comp Sum.inl_injective
        ((hwfl ▸ e ▸ hlm z).symm) : lo k = lo (SideFlow.mid z)))
    · have := F.injective (a₁ := Sum.inl (lo k)) (a₂ := Sum.inr (hi (SideFlow.mid z)))
        (show F.low _ = F.high _ by rw [hhm, ← hwfl, e])
      exact absurd this Sum.inl_ne_inr
    · exact Or.inr (lo.injective (F.injective.comp Sum.inl_injective
        ((hwfl ▸ e ▸ hlo z).symm) : lo k = lo (SideFlow.outer z)))
  · intro z
    rw [show F.connection (lo (SideFlow.mid z)) (hi (SideFlow.mid z)) =
      (fun β => T.flow β (G.saddle z)) '' Ioo (a (-1)) (a 1) from ?_]
    · exact hconn z _ _ (by norm_num)
    rw [SideFlow.connection, hU, hS]
    refine Subset.antisymm (fun y hy => ?_) ?_
    · obtain ⟨⟨hy0, ⟨h1, h2⟩, hu⟩, -, ⟨h3, -⟩, hs⟩ := hy
      have hya := hin3 le_rfl (by norm_num) ⟨h1.le, h2.le⟩
      exact hline z hy0 hya ⟨h3, h2⟩ (hfoot hy0 (hwid hya) hu hs).1
    · rintro _ ⟨β, hβ, rfl⟩
      obtain ⟨g1, g2, g3⟩ := hpt z (hin3 (by norm_num) (by norm_num) (Ioo_subset_Icc_self hβ))
      refine ⟨⟨g1, ?_, ?_⟩, g1, ?_, ?_⟩ <;> simp only [g2, g3]
      exacts [⟨(l (by norm_num)).trans hβ.1, hβ.2⟩, (hself z).1,
        ⟨hβ.1, hβ.2.trans (l (by norm_num))⟩, (hself z).2]
  · intro z
    rw [show F.connection (lo (SideFlow.mid z)) (hi (SideFlow.outer z)) =
      (fun β => T.flow β (G.saddle z)) '' Ioo (a (-3)) (a (-1)) from ?_]
    · exact hconn z _ _ (by norm_num)
    rw [SideFlow.connection, hU, hho, ← unstableIn_neg h F.field]
    refine Subset.antisymm (fun y hy => ?_) ?_
    · obtain ⟨⟨hy0, ⟨h1, h2⟩, hu⟩, hs⟩ := hy
      have hya := hin3 le_rfl (by norm_num) ⟨h1.le, h2.le⟩
      obtain ⟨hs', -⟩ := hN.of_mem_unstableIn_repelling (α := a (-3)) (β := a 1) (hsd z).1 (hsd z).2
        (inb (by norm_num)).1 (inb (by norm_num)).2 (by simp [z3n]) (by simp [z1])
        (abs_le.2 ⟨(inb (by norm_num)).1.le, (inb (by norm_num)).2.le⟩) hs ⟨h1.le, h2.le⟩
      rw [unstableIn_neg] at hs'
      refine hline z hy0 hya ⟨h1, ?_⟩ (hfoot hy0 (hwid hya) hu hs').1
      by_contra! hge
      obtain ⟨-, hwa, -⟩ := hN.limit_of_mem_unstableIn (α := a (-1)) (β := a 1)
        (inb (by norm_num)).1 (inb (by norm_num)).2 (by simp [z1n]) (by simp [z1]) hs ⟨hge, h2.le⟩
      rw [(hpt z ⟨le_rfl, hmono.monotone (by norm_num)⟩).2.1] at hwa
      linarith [hwa.1, l (show (-3 : ℝ) < -1 by norm_num)]
    · rintro _ ⟨β, hβ, rfl⟩
      obtain ⟨g1, g2, g3⟩ := hpt z (hin3 le_rfl (by norm_num) (Ioo_subset_Icc_self hβ))
      refine ⟨⟨g1, by rw [g2]; exact ⟨hβ.1, hβ.2.trans (l (by norm_num))⟩,
        by rw [g3]; exact (hself z).1⟩, ?_⟩
      refine hN.mem_unstableIn_of_repelling (α := a (-(7 / 2))) (β := a (-1))
        (inb (by norm_num)).1 (inb (by norm_num)).2 (neg_nonpos.2 sbot) (by simp [z1n])
        (by simp [z3n]) (fun b hb' => neg_neg_of_pos (pbot b hb'))
        (fun b hb' => neg_pos.2 (nlow b hb')) ⟨g1, ?_, ?_⟩
      · rw [g2]; exact ⟨(l (by norm_num)).trans hβ.1, hβ.2⟩
      · rw [g3, unstableIn_neg]; exact (hself z).2
  · intro z
    rw [show F.connection (lo (SideFlow.outer z)) (hi (SideFlow.mid z)) =
      (fun β => T.flow β (G.saddle z)) '' Ioo (a 1) (a 3) from ?_]
    · exact hconn z _ _ (by norm_num)
    rw [SideFlow.connection, hS, hlo]
    refine Subset.antisymm (fun y hy => ?_) ?_
    · obtain ⟨hu, hy0, ⟨h1, h2⟩, hs⟩ := hy
      have hya := hin3 (by norm_num) le_rfl ⟨h1.le, h2.le⟩
      obtain ⟨hu', -⟩ := hP.of_mem_unstableIn_repelling (α := a (-1)) (β := a 3) (hsd z).1 (hsd z).2
        (inb (by norm_num)).1 (inb (by norm_num)).2 z1n.le z3.ge
        (abs_le.2 ⟨(inb (by norm_num)).1.le, (inb (by norm_num)).2.le⟩) hu ⟨h1.le, h2.le⟩
      refine hline z hy0 hya ⟨?_, h2⟩ (hfoot hy0 (hwid hya) hu' hs).1
      by_contra! hle
      obtain ⟨-, hwa, -⟩ := hP.limit_of_mem_unstableIn (α := a (-1)) (β := a 1)
        (inb (by norm_num)).1 (inb (by norm_num)).2 z1n.le z1.ge hu ⟨h1.le, hle⟩
      rw [(hpt z ⟨hmono.monotone (by norm_num), le_rfl⟩).2.1] at hwa
      linarith [hwa.2, l (show (1 : ℝ) < 3 by norm_num)]
    · rintro _ ⟨β, hβ, rfl⟩
      obtain ⟨g1, g2, g3⟩ := hpt z (hin3 (by norm_num) le_rfl (Ioo_subset_Icc_self hβ))
      refine ⟨?_, g1, by rw [g2]; exact ⟨(l (by norm_num)).trans hβ.1, hβ.2⟩,
        by rw [g3]; exact (hself z).2⟩
      refine hP.mem_unstableIn_of_repelling (α := a 1) (β := a (7 / 2))
        (inb (by norm_num)).1 (inb (by norm_num)).2 z1.le stop z3 nup ptop ⟨g1, ?_, ?_⟩
      · rw [g2]; exact ⟨hβ.1, hβ.2.trans (l (by norm_num))⟩
      · rw [g3]; exact (hself z).1

end BetweenData.IsProduct

end Canon.Sutured

end
