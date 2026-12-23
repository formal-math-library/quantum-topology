import Canon.Bridge.Proofs.Waldhausen.Crossing
import Canon.Bridge.Proofs.Waldhausen.Returns

/-!
# Coordinates about the discs

The heights in thin slabs about the discs are circle-valued maps of the surface with the discs.
Their crossings along the boundary of a disc there give returns of curves to rims.

## Main results

* `WaldhausenSphere.DiscSystem.exists_height_spoke`: the surface and discs in a thin slab.
* `WaldhausenSphere.DiscSystem.exists_discCoordinate`: the maps to the circle.
-/

open Set Metric Filter Function Topology Canon Canon.Chartwise
open scoped Manifold ContDiff Real

noncomputable section

namespace WaldhausenSphere

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {h k : N → ℝ}

namespace DiscSystem

/-- The shape of the surface and disc in a thin slab: the disc and the cylinder through its
rim. -/
def spoke (τ : ℝ) : Set (ℂ × ℝ) := {p ∈ slab τ | ‖p.1‖ = 1 ∨ (p.2 = 0 ∧ ‖p.1‖ ≤ 1)}

/-- In a thin slab about a disc the surface and the discs are a spoke. -/
theorem exists_height_spoke (D : DiscSystem h) (hkpos : ∀ x, 0 < h x → 0 < k x)
    (hkh : ∀ x ∈ D.rims, ∀ᶠ y in 𝓝 x, (0 < k y ↔ 0 < h y) ∧ (k y = 0 ↔ h y = 0))
    (j : Fin D.card) :
    ∃ τ, 0 < τ ∧ τ ≤ D.height j ∧ ∀ p ∈ slab τ,
      (D.chart j p ∈ {x | k x = 0} ∪ D.discs ↔ p ∈ spoke τ) := by
  set e := D.chart j
  set V : Set N := interior {y | k y = 0 ↔ h y = 0}
  set U : Set (ℂ × ℝ) := (e.source ∩ {p | ‖p.1‖ < 1}) ∪ (e.source ∩ e ⁻¹' V)
  have hU : IsOpen U := (e.open_source.inter (isOpen_lt (continuous_norm.comp continuous_fst)
    continuous_const)).union (e.isOpen_inter_preimage isOpen_interior)
  have hDU : closedBall (0 : ℂ) 1 ×ˢ {(0 : ℝ)} ⊆ U := by
    rintro ⟨z, t⟩ ⟨hz, rfl : t = 0⟩
    have hs : (z, (0 : ℝ)) ∈ e.source := D.disc_subset_source (mem_closedBall_zero_iff.1 hz)
    rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with h' | h'
    · exact Or.inl ⟨hs, h'⟩
    · exact Or.inr ⟨hs, mem_interior_iff_mem_nhds.2 ((hkh _ (mem_iUnion.2
        ⟨j, z, mem_sphere_zero_iff_norm.2 h', rfl⟩)).mono fun y hy => hy.2)⟩
  obtain ⟨τ₀, hτ₀, hsub⟩ := exists_slab_subset hU hDU
  refine ⟨min τ₀ (D.height j), lt_min hτ₀ (D.height_pos j), min_le_right _ _, fun p hp => ?_⟩
  have hpU := hsub _ (min_le_left _ _) hp
  have hps : p ∈ e.source := hpU.elim And.left And.left
  have hph : p ∈ slab (D.height j) :=
    ⟨closedBall_subset_closedBall (by linarith [min_le_right τ₀ (D.height j)]) hp.1,
      Icc_subset_Icc (by linarith [min_le_right τ₀ (D.height j)]) (min_le_right _ _) hp.2⟩
  have hz : h (e p) = 0 ↔ ‖p.1‖ = 1 := (D.isMeridianChart j).eq_zero_iff _ hps
  constructor
  · rintro (h0 | hd)
    · refine ⟨hp, Or.inl ?_⟩
      rcases hpU with ⟨-, hlt⟩ | ⟨-, hV⟩
      · exact absurd h0 (hkpos _ (((D.isMeridianChart j).pos_iff _ hps).2 hlt)).ne'
      · exact hz.1 ((interior_subset (s := {y | k y = 0 ↔ h y = 0}) hV :
          k (e p) = 0 ↔ h (e p) = 0).1 h0)
    · obtain ⟨i, z, hz', he⟩ := mem_iUnion.1 hd
      have hzs : ((z, 0) : ℂ × ℝ) ∈ slab (D.height i) :=
        ⟨closedBall_subset_closedBall (by linarith [D.height_pos i]) hz',
          by simp [(D.height_pos i).le]⟩
      obtain ⟨rfl, rfl⟩ := D.chart_eq hzs hph he
      exact ⟨hp, Or.inr ⟨rfl, mem_closedBall_zero_iff.1 hz'⟩⟩
  · rintro ⟨-, h1 | ⟨h2, h3⟩⟩
    · rcases hpU with ⟨-, hlt⟩ | ⟨-, hV⟩
      · exact absurd h1 hlt.ne
      · exact Or.inl ((interior_subset (s := {y | k y = 0 ↔ h y = 0}) hV :
          k (e p) = 0 ↔ h (e p) = 0).2 (hz.2 h1))
    · exact Or.inr (mem_iUnion.2 ⟨j, p.1, mem_closedBall_zero_iff.2 h3,
        congrArg e (Prod.ext rfl h2.symm)⟩)

/-- Thin slabs give circle-valued maps of the surface and the discs with disjoint supports, each
the middle value on its disc alone and a height elsewhere in its support. -/
theorem exists_discCoordinate [T2Space N] (D : DiscSystem h) (hkpos : ∀ x, 0 < h x → 0 < k x)
    (hkh : ∀ x ∈ D.rims, ∀ᶠ y in 𝓝 x, (0 < k y ↔ 0 < h y) ∧ (k y = 0 ↔ h y = 0)) :
    ∃ (τ : Fin D.card → ℝ) (θ : Fin D.card → ↥({x | k x = 0} ∪ D.discs) → ℝ),
      (∀ j, 0 < τ j ∧ τ j ≤ D.height j) ∧
      (∀ j, ∀ p ∈ spoke (τ j),
        p ∈ (D.chart j).source ∧ D.chart j p ∈ {x | k x = 0} ∪ D.discs) ∧
      (∀ j y, θ j y ∈ Ico (0 : ℝ) 1) ∧
      (∀ j, Continuous fun y => (θ j y : AddCircle (1 : ℝ))) ∧
      Pairwise (Disjoint on fun i => {y | θ i y ≠ 0}) ∧
      (∀ j y, θ j y = 1 / 2 ↔ (y : N) ∈ D.disc j) ∧
      (∀ j y, θ j y ≠ 0 → (∀ᶠ y' in 𝓝 y, θ j y' ≠ 0) ∧
        ∃ p ∈ spoke (τ j), D.chart j p = y ∧ θ j y = (p.2 / τ j + 1) / 2) := by
  classical
  set Y : Set N := {x | k x = 0} ∪ D.discs
  choose τ hτ0 hτh hspoke using D.exists_height_spoke hkpos hkh
  set e := D.chart
  have hsl : ∀ j, slab (τ j) ⊆ slab (D.height j) := fun j p hp =>
    ⟨closedBall_subset_closedBall (by linarith [hτh j]) hp.1,
      Icc_subset_Icc (by linarith [hτh j]) (hτh j) hp.2⟩
  have hsrc : ∀ j, slab (τ j) ⊆ (e j).source := fun j => (hsl j).trans (D.slab_subset j)
  set O : Fin D.card → Set (ℂ × ℝ) := fun j => ball 0 (1 + τ j) ×ˢ Ioo (-τ j) (τ j)
  have hOs : ∀ j, O j ⊆ slab (τ j) := fun j => prod_mono ball_subset_closedBall Ioo_subset_Icc_self
  have hOopen : ∀ j, IsOpen (e j '' O j) := fun j =>
    (e j).isOpen_image_of_subset_source (isOpen_ball.prod isOpen_Ioo) ((hOs j).trans (hsrc j))
  -- a point of the spoke of height less than `τ` is in the open slab
  have hin : ∀ j, ∀ p ∈ slab (τ j), e j p ∈ Y → |p.2| < τ j → p ∈ O j := fun j p hp hy ht => by
    refine ⟨mem_ball_zero_iff.2 ?_, abs_lt.1 ht⟩
    rcases ((hspoke j p hp).1 hy).2 with h' | ⟨-, h'⟩ <;> linarith [hτ0 j]
  set θ : Fin D.card → Y → ℝ := fun j y =>
    if (y : N) ∈ e j '' O j then (((e j).symm y).2 / τ j + 1) / 2 else 0
  have hθmem : ∀ j y, θ j y ≠ 0 → (y : N) ∈ e j '' O j := fun j y => by
    intro h'; by_contra hc; exact h' (if_neg hc)
  have hθeq : ∀ j, ∀ p ∈ O j, ∀ y : Y, e j p = y → θ j y = (p.2 / τ j + 1) / 2 :=
    fun j p hp y hy => by
      simp only [θ, ← hy, if_pos (mem_image_of_mem _ hp), (e j).left_inv (hsrc j (hOs j hp))]
  have hrange : ∀ j y, θ j y ∈ Ico (0 : ℝ) 1 := fun j y => by
    by_cases hy : (y : N) ∈ e j '' O j
    · obtain ⟨p, hp, hpy⟩ := hy
      rw [hθeq j p hp y hpy]
      have h1 : -1 < p.2 / τ j ∧ p.2 / τ j < 1 :=
        ⟨by rw [lt_div_iff₀ (hτ0 j)]; linarith [hp.2.1], by rw [div_lt_one (hτ0 j)]; exact hp.2.2⟩
      constructor <;> linarith
    · simp only [θ, if_neg hy]
      norm_num
  have hθc : ∀ j, Continuous fun y => (θ j y : AddCircle (1 : ℝ)) := fun j => by
    set X : Set Y := Subtype.val ⁻¹' (e j '' slab (τ j))
    set Z : Set Y := Subtype.val ⁻¹' (e j '' O j)ᶜ
    have hcompact : IsCompact (e j '' slab (τ j)) :=
      (isCompact_slab _).image_of_continuousOn ((e j).continuousOn.mono (hsrc j))
    rw [← continuousOn_univ, show (univ : Set Y) = X ∪ Z from (eq_univ_of_forall fun y => by
      by_cases hy : (y : N) ∈ e j '' O j
      · exact Or.inl (image_mono (hOs j) hy)
      · exact Or.inr hy).symm]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (hcompact.isClosed.preimage continuous_subtype_val)
      ((hOopen j).isClosed_compl.preimage continuous_subtype_val)
    · have hc : ContinuousOn
          (fun y : Y => (((((e j).symm y).2 / τ j + 1) / 2 : ℝ) : AddCircle (1 : ℝ))) X := by
        refine (AddCircle.continuous_mk' (1 : ℝ)).comp_continuousOn ?_
        exact (((continuous_snd.comp_continuousOn ((e j).continuousOn_symm.comp
          continuous_subtype_val.continuousOn fun y hy => by
            obtain ⟨p, hp, hpy⟩ := hy
            exact hpy ▸ (e j).map_source (hsrc j hp))).div_const _).add
              continuousOn_const).div_const _
      refine hc.congr fun y hy => ?_
      obtain ⟨p, hp, hpy⟩ := hy
      by_cases hy' : (y : N) ∈ e j '' O j
      · simp only [θ, if_pos hy']
      simp only [θ, if_neg hy', ← hpy, (e j).left_inv (hsrc j hp)]
      rcases (abs_le.2 hp.2 : |p.2| ≤ τ j).lt_or_eq with ht | ht
      · exact absurd ⟨p, hin j p hp (hpy ▸ y.2) ht, hpy⟩ hy'
      · rcases eq_or_eq_neg_of_abs_eq ht with h' | h'
        · rw [h', div_self (hτ0 j).ne', AddCircle.coe_zero]
          norm_num
          exact (AddCircle.coe_period 1).symm
        · rw [h', neg_div, div_self (hτ0 j).ne', AddCircle.coe_zero]
          norm_num
    · exact continuousOn_const.congr fun y hy => by simp only [θ, if_neg hy]; rfl
  have hdisj : Pairwise (Disjoint on fun i => {y | θ i y ≠ 0}) := fun i j hij =>
    disjoint_left.2 fun y hi hj => disjoint_left.1 (D.pairwise_disjoint hij)
      (image_mono ((hOs i).trans (hsl i)) (hθmem i y hi))
      (image_mono ((hOs j).trans (hsl j)) (hθmem j y hj))
  have hθhalf : ∀ j y, θ j y = 1 / 2 ↔ (y : N) ∈ D.disc j := fun j y => by
    constructor
    · intro h'
      obtain ⟨p, hp, hpy⟩ := hθmem j y (by rw [h']; norm_num)
      rw [hθeq j p hp y hpy] at h'
      rw [← hpy]
      have h0 : p.2 = 0 := by
        have : p.2 / τ j = 0 := by linarith
        simpa [(hτ0 j).ne'] using this
      obtain ⟨-, h1 | ⟨-, h1⟩⟩ := (hspoke j p (hOs j hp)).1 (hpy ▸ y.2)
      · exact ⟨p.1, mem_closedBall_zero_iff.2 h1.le, congrArg (e j) (Prod.ext rfl h0.symm)⟩
      · exact ⟨p.1, mem_closedBall_zero_iff.2 h1, congrArg (e j) (Prod.ext rfl h0.symm)⟩
    · rintro ⟨z, hz, hzy⟩
      have hp : ((z, 0) : ℂ × ℝ) ∈ O j :=
        ⟨mem_ball_zero_iff.2 (by linarith [mem_closedBall_zero_iff.1 hz, hτ0 j]),
          by simp [hτ0 j]⟩
      rw [hθeq j _ hp y hzy]
      simp
  refine ⟨τ, θ, fun j => ⟨hτ0 j, hτh j⟩, fun j p hp => ⟨hsrc j hp.1, (hspoke j p hp.1).2 hp⟩,
    hrange, hθc, hdisj,
    hθhalf, fun j y hy => ?_⟩
  obtain ⟨p, hp, hpy⟩ := hθmem j y hy
  refine ⟨?_, p, (hspoke j p (hOs j hp)).1 (hpy ▸ y.2), hpy, hθeq j p hp y hpy⟩
  filter_upwards [continuous_subtype_val.continuousAt.eventually_mem
    ((hOopen j).mem_nhds (hpy ▸ mem_image_of_mem _ hp))] with y' hy'
  obtain ⟨p', hp', hpy'⟩ := hy'
  rw [hθeq j p' hp' y' hpy']
  have h1 : -1 < p'.2 / τ j := by rw [lt_div_iff₀ (hτ0 j)]; linarith [hp'.2.1]
  intro h0
  linarith

end DiscSystem

end WaldhausenSphere
