/-
The region left below a surface surgered along a system of discs, as a thin collar with slabs.
-/
import Canon.Bridge.Proofs.Waldhausen.BandMoves
import Canon.Bridge.Proofs.Waldhausen.DiscSystem
import Canon.Bridge.Proofs.Waldhausen.Layer
import Canon.Bridge.Proofs.Waldhausen.SystemSide
import Canon.Other.Proofs.Lemmas.Manifold.FlowCollar

/-!
# The collar with slabs below a surgered surface

When `g` cuts the side `0 ≤ k` along a system of discs and `ε` is small, the layer part
`g ≤ 0 ≤ k + ε` is a thin collar of the surface `k = 0` on its negative side with the slabs left
below `g`.  It retracts to the surface with the discs: the collar is flowed back to the surface,
and each slab is projected onto its round side and middle disc from two points beyond its ends.
The flow also carries the surface and its bands onto the level `k = -ε`.

## Main results

* `WaldhausenSphere.DiscSystem.IsCut.nonpos_of_nonpos`: the other side lies in the other side
  of the cut.
* `WaldhausenSphere.DiscSystem.exists_collarModel`: the collar with slabs.
-/

open Set Metric Filter Function Topology Canon Canon.Chartwise
open scoped Manifold ContDiff

noncomputable section

namespace WaldhausenSphere

/-- The solid cylinder of height `τ` retracts onto its round side with its middle disc: each half
is projected from the point of the axis at twice the height. -/
private theorem exists_cylinderRetraction {τ : ℝ} (hτ : 0 < τ) :
    ∃ ρ : ℂ × ℝ → ℂ × ℝ, ContinuousOn ρ (closedBall 0 1 ×ˢ Icc (-τ) τ) ∧
      (∀ p ∈ closedBall (0 : ℂ) 1 ×ˢ Icc (-τ) τ,
        ρ p ∈ closedBall (0 : ℂ) 1 ×ˢ Icc (-τ) τ ∧ (‖(ρ p).1‖ = 1 ∨ (ρ p).2 = 0)) ∧
      ∀ p ∈ closedBall (0 : ℂ) 1 ×ˢ Icc (-τ) τ, (‖p.1‖ = 1 ∨ p.2 = 0) → ρ p = p := by
  set m : ℂ × ℝ → ℝ := fun p => max ‖p.1‖ (1 - |p.2| / (2 * τ))
  have hmc : Continuous m := by fun_prop
  have hm : ∀ p ∈ closedBall (0 : ℂ) 1 ×ˢ Icc (-τ) τ,
      0 < m p ∧ m p ≤ 1 ∧ |p.2| ≤ τ := fun p hp => by
    have h1 := mem_closedBall_zero_iff.1 hp.1
    have h2 : |p.2| ≤ τ := abs_le.2 hp.2
    have h3 : |p.2| / (2 * τ) ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; linarith
    have h4 : 0 ≤ |p.2| / (2 * τ) := by positivity
    exact ⟨lt_max_of_lt_right (by linarith), max_le h1 (by linarith), h2⟩
  set s : ℂ × ℝ → ℝ := fun p =>
    max (p.2 - 2 * τ * (1 - m p)) 0 + min (p.2 + 2 * τ * (1 - m p)) 0
  refine ⟨fun p => ((m p)⁻¹ • p.1, s p / m p), ?_, fun p hp => ?_, fun p hp hpS => ?_⟩
  · have hs : Continuous s := by fun_prop
    exact ((hmc.continuousOn.inv₀ fun p hp => (hm p hp).1.ne').smul continuousOn_fst).prodMk
      (hs.continuousOn.div hmc.continuousOn fun p hp => (hm p hp).1.ne')
  · obtain ⟨h0, h1, h2⟩ := hm p hp
    have hn : ‖(m p)⁻¹ • p.1‖ = ‖p.1‖ / m p := by
      rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos h0, inv_mul_eq_div]
    have hs2 : |s p / m p| ≤ τ := by
      rw [abs_div, abs_of_pos h0, div_le_iff₀ h0, abs_le]
      have h5 : 0 ≤ (2 * τ - |p.2|) * (1 - m p) := mul_nonneg (by linarith) (by linarith)
      have h6 : 0 ≤ (τ - |p.2|) * m p := mul_nonneg (by linarith) h0.le
      have h7 : 0 ≤ τ * m p := mul_nonneg hτ.le h0.le
      obtain ⟨h8, h9⟩ := abs_le.1 h2
      rcases abs_cases p.2 with ⟨ha, ha'⟩ | ⟨ha, ha'⟩ <;> rw [ha] at h5 h6 <;>
        simp only [s, max_def, min_def] <;> split_ifs <;> constructor <;> nlinarith
    refine ⟨⟨?_, abs_le.1 hs2⟩, ?_⟩
    · rw [mem_closedBall_zero_iff, hn, div_le_one h0]
      exact le_max_left _ _
    · rcases le_total (1 - |p.2| / (2 * τ)) ‖p.1‖ with h | h
      · left
        rw [hn, show m p = ‖p.1‖ from max_eq_left h, div_self]
        rw [← show m p = ‖p.1‖ from max_eq_left h]
        exact h0.ne'
      · right
        have he : 2 * τ * (1 - m p) = |p.2| := by
          simp only [m, max_eq_right h]
          field_simp
          ring
        show s p / m p = 0
        simp only [s, he, max_eq_right (sub_nonpos.2 (le_abs_self p.2)),
          min_eq_right (neg_le_iff_add_nonneg.1 (neg_abs_le p.2)), add_zero, zero_div]
  · have hn := mem_closedBall_zero_iff.1 hp.1
    have hm1 : m p = 1 := by
      rcases hpS with h | h
      · exact max_eq_left (by rw [h]; linarith [show 0 ≤ |p.2| / (2 * τ) by positivity]) |>.trans h
      · simp only [m, h, abs_zero, zero_div, sub_zero]
        exact max_eq_right hn
    show ((m p)⁻¹ • p.1, s p / m p) = p
    rw [hm1, inv_one, one_smul, div_one]
    refine Prod.ext rfl ?_
    simp [s, hm1, max_add_min]

namespace DiscSystem

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {k g f₂ : N → ℝ} {D : DiscSystem k}

/-- The other side lies in the other side of the cut. -/
theorem IsCut.nonpos_of_nonpos (hg : D.IsCut g) {x : N} (hx : k x ≤ 0) : g x ≤ 0 := by
  refine not_lt.1 fun h0 => hx.not_gt ?_
  rcases D.notMem_slabs_or x with hn | ⟨i, p, hp, rfl⟩
  · exact (hg.pos_iff x hn).1 h0
  · refine ((D.isMeridianChart i).pos_iff p (D.slab_subset i hp)).2 ?_
    nlinarith [handleModel_le (D.height i) p, (hg.pos_iff_chart i p hp).1 h0, norm_nonneg p.1]

/-- A cutting function is negative on the discs. -/
theorem IsCut.neg_on_discs (hg : D.IsCut g) {x : N} (hx : x ∈ D.discs) : g x < 0 := by
  obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.1 hx
  have hp : ((z, (0 : ℝ)) : ℂ × ℝ) ∈ slab (D.height i) :=
    ⟨closedBall_subset_closedBall (by linarith [D.height_pos i]) hz,
      by simp [(D.height_pos i).le]⟩
  have h1 := handleModel_neg (τ := D.height i) z
  exact lt_of_le_of_ne (not_lt.1 fun h => h1.not_gt ((hg.pos_iff_chart i _ hp).1 h))
    fun h => h1.ne ((hg.eq_zero_iff_chart i _ hp).1 h)

variable [T2Space N]

/-- What is left of the side below a cutting function retracts to the surface with the discs. -/
private theorem exists_sideRetraction (hk : Continuous k) (hg : D.IsCut g) :
    ∃ r : N → N, ContinuousOn r {x | g x ≤ 0 ∧ 0 ≤ k x} ∧
      MapsTo r {x | g x ≤ 0 ∧ 0 ≤ k x} ({x | k x = 0} ∪ D.discs) ∧
      EqOn r id ({x | k x = 0} ∪ D.discs) := by
  classical
  choose ρ hρc hρ hρid using fun i => exists_cylinderRetraction (D.height_pos i)
  let r : N → N := fun x =>
    if hx : ∃ i, x ∈ D.chart i '' slab (D.height i) then
      D.chart hx.choose (ρ hx.choose ((D.chart hx.choose).symm x))
    else x
  have hcyl : ∀ i, ∀ p ∈ closedBall (0 : ℂ) 1 ×ˢ Icc (-D.height i) (D.height i),
      p ∈ slab (D.height i) := fun i p hp =>
    ⟨closedBall_subset_closedBall (by linarith [D.height_pos i]) hp.1, hp.2⟩
  have hr : ∀ i, ∀ p ∈ slab (D.height i), r (D.chart i p) = D.chart i (ρ i p) := fun i p hp => by
    have hx : ∃ j, D.chart i p ∈ D.chart j '' slab (D.height j) := ⟨i, p, hp, rfl⟩
    obtain ⟨q, hq, he⟩ := hx.choose_spec
    obtain ⟨hij, -⟩ := D.chart_eq hq hp he
    simp only [r, dif_pos hx, hij, (D.chart i).left_inv (D.slab_subset i hp)]
  have hmem : ∀ i, ∀ p ∈ slab (D.height i), 0 ≤ k (D.chart i p) →
      p ∈ closedBall (0 : ℂ) 1 ×ˢ Icc (-D.height i) (D.height i) := fun i p hp hp0 =>
    ⟨mem_closedBall_zero_iff.2
      (((D.isMeridianChart i).nonneg_iff (D.slab_subset i hp)).1 hp0), hp.2⟩
  have hid : ∀ x ∈ {x | k x = 0} ∪ D.discs, r x = x := fun x hx => by
    rcases D.notMem_slabs_or x with hn | ⟨i, p, hp, rfl⟩
    · exact dif_neg fun ⟨i, hi⟩ => hn (mem_iUnion.2 ⟨i, hi⟩)
    · rw [hr i p hp]
      congr 1
      rcases hx with h0 | hd
      · exact hρid i p (hmem i p hp (le_of_eq h0.symm))
          (.inl (((D.isMeridianChart i).eq_zero_iff p (D.slab_subset i hp)).1 h0))
      · obtain ⟨j, z, hz, he⟩ := mem_iUnion.1 hd
        obtain ⟨rfl, rfl⟩ := D.chart_eq (hcyl j (z, 0) ⟨hz, by simp [(D.height_pos j).le]⟩) hp he
        exact hρid j _ ⟨hz, hp.2⟩ (.inr rfl)
  set M : Set N := {x | g x ≤ 0 ∧ 0 ≤ k x}
  have hM : IsClosed M := (isClosed_le hg.contMDiff.continuous continuous_const).inter
    (isClosed_le continuous_const hk)
  have hcover : M ⊆ {x | k x = 0} ∪ ⋃ i, M ∩ D.chart i '' slab (D.height i) := fun x hx => by
    rcases D.notMem_slabs_or x with hn | ⟨i, p, hp, rfl⟩
    · exact .inl (hx.2.antisymm (not_lt.1 fun h => ((hg.pos_iff x hn).2 h).not_ge hx.1)).symm
    · exact .inr (mem_iUnion.2 ⟨i, hx, p, hp, rfl⟩)
  refine ⟨r, (ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_eq hk continuous_const)
    (isClosed_iUnion_of_finite fun i => hM.inter (D.isClosed_slab i))).mono hcover,
    fun x hx => ?_, hid⟩
  · exact continuousOn_id.congr fun x hx => hid x (.inl hx)
  · refine (locallyFinite_of_finite _).continuousOn_iUnion (fun i => hM.inter (D.isClosed_slab i))
      fun i => ?_
    have hsym : MapsTo (D.chart i).symm (M ∩ D.chart i '' slab (D.height i))
        (closedBall 0 1 ×ˢ Icc (-D.height i) (D.height i)) := by
      rintro _ ⟨hpM, p, hp, rfl⟩
      rw [(D.chart i).left_inv (D.slab_subset i hp)]
      exact hmem i p hp hpM.2
    refine (((D.chart i).continuousOn.comp (hρc i) fun p hp =>
      D.slab_subset i (hcyl i _ (hρ i p hp).1)).comp ((D.chart i).continuousOn_symm.mono ?_)
        hsym).congr ?_
    · rintro _ ⟨-, p, hp, rfl⟩
      exact (D.chart i).map_source (D.slab_subset i hp)
    · rintro _ ⟨-, p, hp, rfl⟩
      simp only [comp_apply, hr i p hp, (D.chart i).left_inv (D.slab_subset i hp)]
  · rcases hcover hx with h0 | h
    · exact (hid x (.inl h0)).symm ▸ .inl h0
    · obtain ⟨i, hxM, p, hp, rfl⟩ := mem_iUnion.1 h
      rw [hr i p hp]
      obtain ⟨hρp, hρS⟩ := hρ i p (hmem i p hp hxM.2)
      rcases hρS with h1 | h1
      · exact .inl (((D.isMeridianChart i).eq_zero_iff _ (D.slab_subset i (hcyl i _ hρp))).2 h1)
      · exact .inr (mem_iUnion.2 ⟨i, (ρ i p).1, hρp.1, congrArg _ (Prod.ext rfl h1.symm)⟩)

variable [CompactSpace N] [IsManifold (𝓡 3) ∞ N] (D)

/-- Below a surface surgered along a system of discs a thin collar of the surface with the slabs
is the lower part of a layer; it retracts to the surface with the discs, its bottom level is an
isotopic copy of the surface, and the other side is pushed below that level. -/
theorem exists_collarModel (hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k)
    (hreg : ∀ x, k x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k x ≠ 0) (hg : D.IsCut g)
    (hf₂ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f₂)
    (hreg₂ : ∀ x, f₂ x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f₂ x ≠ 0)
    (hpos : ∀ x, 0 ≤ k x → 0 < f₂ x) {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ε ≤ η ∧ IsLayer g (fun x => k x + ε) f₂ ∧
      {x | k x = 0} ∪ D.discs ⊆ lower g (fun x => k x + ε) ∧
      (∃ r : N → N, ContinuousOn r (lower g (fun x => k x + ε)) ∧
        MapsTo r (lower g (fun x => k x + ε)) ({x | k x = 0} ∪ D.discs) ∧
        EqOn r id ({x | k x = 0} ∪ D.discs)) ∧
      ∃ H : ℝ × N → N, Continuous H ∧ (∀ x, H (0, x) = x) ∧
        (∀ s ∈ Icc (0 : ℝ) 1, ∀ x, k x = 0 → k (H (s, x)) = -(s * ε)) ∧
        BijOn (fun x => H (1, x)) {x | k x = 0} {x | k x + ε = 0} ∧
        (∀ a : Band k, ∃ b : Band (fun x => k x + ε),
          ∀ z : ℂ, ‖z‖ ∈ Ioo (1 / 2 : ℝ) 2 → b.toFun z = H (1, a.toFun z)) ∧
        (∀ b : Band (fun x => k x + ε), ∃ a : Band k,
          ∀ z : ℂ, ‖z‖ ∈ Ioo (1 / 2 : ℝ) 2 → b.toFun z = H (1, a.toFun z)) ∧
        (∀ s ∈ Icc (0 : ℝ) 1, ∀ x, k x = 0 → H (s, x) ∈ lower g (fun x => k x + ε)) ∧
        ∃ P : N → N, Continuous P ∧ MapsTo P {x | k x ≤ 0} {x | k x + ε ≤ 0} ∧
          MapsTo P (upper k f₂) (upper (fun x => k x + ε) f₂) ∧
          EqOn P id {x | k x + ε ≤ 0} ∧ ∀ x, k x = 0 → P x = H (1, x) := by
  obtain ⟨Φ, X, δ, Ω, hcol, hzΩ, -, hδ⟩ := Canon.exists_isFlowCollar isOpen_univ hk.contMDiffOn
    (isClosed_eq hk.continuous continuous_const).isCompact (subset_univ _)
    (fun x (hx : k x = 0) => hreg x hx) fun _ hx => hx
  have hΦ : Continuous fun p : ℝ × N => Φ p.1 p.2 := hcol.continuous_flow
  set O : Set N := Ω ∩ interior {x | mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k x ≠ 0}
  obtain ⟨η₁, hη₁, hnear⟩ : ∃ η > (0 : ℝ), ∀ x, |k x| < η → x ∈ O := by
    have hzO : ∀ x, k x = 0 → x ∈ O := fun x hx => ⟨hzΩ hx,
      mem_interior_iff_mem_nhds.2 (eventually_mfderiv_ne_zero hk (hreg x hx))⟩
    obtain ⟨m, hm, hle⟩ := (hcol.isOpen.inter isOpen_interior).isClosed_compl.isCompact
      |>.exists_forall_le' hk.continuous.abs.continuousOn (a := 0)
        fun x (hx : x ∈ Oᶜ) => abs_pos.2 fun h0 => hx (hzO x h0)
    exact ⟨m, hm, fun x hx => by_contra fun hn => (hle x hn).not_gt hx⟩
  obtain ⟨η₂, hη₂, hneg⟩ : ∃ η > (0 : ℝ), ∀ x, -η < k x → 0 < f₂ x := by
    obtain ⟨m, hm, hle⟩ := (isClosed_le hf₂.continuous continuous_const).isCompact
      |>.exists_forall_le' (s := {x | f₂ x ≤ 0}) hk.continuous.neg.continuousOn (a := 0)
        fun x (hx : f₂ x ≤ 0) => neg_pos.2 (not_le.1 fun h => (hpos x h).not_ge hx)
    exact ⟨m, hm, fun x hx => not_le.1 fun h => by linarith [show m ≤ -k x from hle x h]⟩
  obtain ⟨ε, hε, hεη, hε₁, hε₂, hεδ⟩ :
      ∃ ε > (0 : ℝ), ε ≤ η ∧ ε < η₁ ∧ ε < η₂ ∧ ε < δ := by
    set m := min (min η η₁) (min η₂ δ)
    have hm : 0 < m := lt_min (lt_min hη hη₁) (lt_min hη₂ hδ)
    obtain ⟨h1, h2⟩ := le_min_iff.1 (min_le_left (min η η₁) (min η₂ δ))
    obtain ⟨h3, h4⟩ := le_min_iff.1 (min_le_right (min η η₁) (min η₂ δ))
    exact ⟨m / 2, half_pos hm, by linarith, by linarith, by linarith, by linarith⟩
  have hstrip : ∀ x, -ε ≤ k x → k x ≤ 0 → x ∈ Ω := fun x h1 h2 =>
    (hnear x (abs_lt.2 ⟨by linarith, by linarith⟩)).1
  have hdiscs : D.discs ⊆ {x | 0 ≤ k x} := iUnion_subset D.disc_subset_nonneg
  refine ⟨ε, hε, hεη, ⟨hg.contMDiff, hk.add contMDiff_const, hf₂, hg.regular, fun x hx hd => ?_,
    hreg₂, fun x hx => by linarith [hg.nonneg_of_nonneg hx], fun x hx => hneg x (by linarith)⟩,
    ?_, ?_, fun p => Φ (-(p.1 * ε)) p.2, ?_⟩
  · have hx' : k x = -ε := by linarith
    refine interior_subset (hnear x (by rw [hx', abs_neg, abs_of_pos hε]; exact hε₁)).2 ?_
    have h1 := ((hk x).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)).hasMFDerivAt
    have h2 := ((hasFDerivAt_id (k x)).add_const ε).hasMFDerivAt.comp x h1
    exact (ContinuousLinearMap.id_comp _).symm.trans (h2.mfderiv.symm.trans hd)
  · rintro x (h0 | hd)
    · exact ⟨hg.nonpos_of_nonpos (le_of_eq h0), by linarith [show k x = 0 from h0]⟩
    · exact ⟨(hg.neg_on_discs hd).le, by linarith [show 0 ≤ k x from hdiscs hd]⟩
  · obtain ⟨r, hrc, hrm, hrid⟩ := exists_sideRetraction hk.continuous hg
    set c : N → N := fun x => Φ (max (-k x) 0) x
    have hc : Continuous c :=
      hΦ.comp ((hk.continuous.neg.max continuous_const).prodMk continuous_id)
    have hcfix : ∀ x, 0 ≤ k x → c x = x := fun x hx => by
      simp only [c, max_eq_right (neg_nonpos.2 hx), hcol.zero]
    have hcM : MapsTo c (lower g (fun x => k x + ε)) {x | g x ≤ 0 ∧ 0 ≤ k x} := fun x hx => by
      rcases le_total 0 (k x) with h | h
      · rw [hcfix x h]
        exact ⟨hx.1, h⟩
      · have h0 : k (c x) = 0 := by
          have := (hcol.move x (hstrip x (by linarith [hx.2]) h) (-k x)
            (by simpa using hδ)).2
          simp only [c, max_eq_left (neg_nonneg.2 h), this, add_neg_cancel]
        exact ⟨hg.nonpos_of_nonpos h0.le, h0.ge⟩
    refine ⟨r ∘ c, hrc.comp hc.continuousOn hcM, hrm.comp hcM, fun x hx => ?_⟩
    rw [comp_apply, hcfix x (hx.elim (fun h0 => le_of_eq h0.symm) fun hd => hdiscs hd)]
    exact hrid hx
  · let G : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N :=
      ⟨⟨Φ (-ε), Φ ε, fun x => by rw [← hcol.add, add_neg_cancel, hcol.zero],
        fun x => by rw [← hcol.add, neg_add_cancel, hcol.zero]⟩,
        hcol.contMDiff_time _, hcol.contMDiff_time _⟩
    have hmove : ∀ x, k x = 0 → ∀ t, |t| < δ → k (Φ t x) = t := fun x hx t ht =>
      (hcol.flow_mem (hzΩ hx) hx ht).2.1
    have hdown : ∀ x, k x = 0 → k (Φ (-ε) x) + ε = 0 := fun x hx => by
      rw [hmove x hx _ (by rwa [abs_neg, abs_of_pos hε]), neg_add_cancel]
    have hup : ∀ x, k x + ε = 0 → k (Φ ε x) = 0 := fun x hx => by
      have hx' : k x = -ε := by linarith
      rw [(hcol.move x (hstrip x hx'.ge (by linarith)) ε (by simpa [hx'] using hδ)).2, hx',
        neg_add_cancel]
    have hlev : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, k x = 0 → k (Φ (-(s * ε)) x) = -(s * ε) :=
      fun s hs x hx => hmove x hx _ (by
        rw [abs_neg, abs_of_nonneg (by nlinarith [hs.1])]
        nlinarith [hs.2])
    refine ⟨hΦ.comp ((continuous_fst.mul continuous_const).neg.prodMk continuous_snd),
      fun x => by simp [hcol.zero], hlev, ?_,
      fun a => ⟨a.map G hdown, fun z _ => by simp [Band.map, G]; rfl⟩,
      fun b => ⟨b.map G.symm hup, fun z _ => ?_⟩, fun s hs x hx => ?_,
      fun x => Φ (min 0 (-ε - k x)) x,
      hΦ.comp ((continuous_const.min (continuous_const.sub hk.continuous)).prodMk continuous_id),
      fun x (hx : k x ≤ 0) => ?_, fun x hx => ?_, fun x (hx : k x + ε ≤ 0) => ?_, fun x hx => ?_⟩
    · simp only [one_mul]
      exact BijOn.mk hdown G.injective.injOn fun y hy => ⟨Φ ε y, hup y hy, G.apply_symm_apply y⟩
    · show b.toFun z = Φ (-(1 * ε)) (Φ ε (b.toFun z))
      rw [one_mul, ← hcol.add, neg_add_cancel, hcol.zero]
    · exact ⟨hg.nonpos_of_nonpos (by rw [hlev s hs x hx]; nlinarith [hs.1]),
        show 0 ≤ k _ + ε by rw [hlev s hs x hx]; nlinarith [hs.2]⟩
    · show k (Φ (min 0 (-ε - k x)) x) + ε ≤ 0
      rcases le_total (-ε) (k x) with h | h
      · rw [min_eq_right (by linarith),
          (hcol.move x (hstrip x h hx) _ (by simpa [abs_of_pos hε] using hεδ)).2]
        linarith
      · rw [min_eq_left (by linarith), hcol.zero]
        linarith
    · obtain ⟨hx₁, hx₂⟩ := hx
      rcases le_total (-ε) (k x) with h | h
      · have hm : k (Φ (min 0 (-ε - k x)) x) = -ε := by
          rw [min_eq_right (by linarith),
            (hcol.move x (hstrip x h hx₁) _ (by simpa [abs_of_pos hε] using hεδ)).2]
          ring
        exact ⟨by simp [hm], (hneg _ (by rw [hm]; linarith)).le⟩
      · simp only [min_eq_left (by linarith : (0 : ℝ) ≤ -ε - k x), hcol.zero]
        exact ⟨by linarith, hx₂⟩
    · simp only [id_eq, min_eq_left (by linarith : (0 : ℝ) ≤ -ε - k x), hcol.zero]
    · simp only [hx, sub_zero, one_mul, min_eq_right (neg_nonpos.2 hε.le)]

end DiscSystem

end WaldhausenSphere
