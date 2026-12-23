import Canon.CobordismGeneral.Generation.Proofs.Legs.MorseSqueeze.Member

/-!
# Rows with fold points above the level

In a family with a Morse form the rows over which there is a fold point above the lower end of the
window form an open set in the parameters and rows, by the persistence of least points, and it
contains the rows of the centres.  So the zooms of the spans of the rows about the centres into it
form, at each parameter, an interval starting at zero, open in the parameter and the factor.

## Main results

* `CobordismGeneral.Generation.eventually_exists_foldOver`: rows above the level are open.
* `CobordismGeneral.Generation.AllowsRows.mono`, `isOpen_allowsRows`, `eventually_allowsRows`.
-/

open Set Filter Canon Canon.Bordism CobordismLow
open scoped Topology

noncomputable section

namespace CobordismGeneral.Generation

variable {n m k : ℕ} {k₀ : Fin (n + 1) → ℕ} {a : SimplexCategory} {D : FieldType (n + 1)}
  {σ : StructuredFamily (fieldStructure D) m k₀ a}

/-- A centre is a fold point. -/
theorem IsCentre.isFoldPoint {e : Ambient (n + 1)} {s : Canon.TopologicalSimplex a.len}
    (h : IsCentre σ e s) : IsFoldPoint σ s k e :=
  ⟨h.1, fun hs ↦ h.2 fun w ↦
    let ⟨v, hv, hvw⟩ := hs w
    ⟨v, hv, fun j hj ↦ hvw j ((Fin.le_last _).trans hj)⟩⟩

/-- The times of a point of a member lie in the box. -/
theorem time_mem_box {e : Ambient (n + 1)} {s : Canon.TopologicalSimplex a.len}
    (h : (e, s) ∈ σ.family.total) (i : Fin (n + 1)) :
    e.2 i ∈ Ioo ((σ.family.intervals i).lo 0 s) ((σ.family.intervals i).hi (Fin.last _) s) :=
  σ.family.isBordismFamily_total.mem_box _ h i

variable (σ k) in
/-- The lower end of the signed window moves continuously. -/
theorem continuous_lowerLevel : Continuous fun s ↦ lowerLevel σ s k := by
  unfold lowerLevel
  split_ifs
  · exact (σ.family.intervals _).continuous_lo 0
  · exact ((σ.family.intervals _).continuous_hi _).neg

/-- Smaller zooms of rows above the level are above it. -/
theorem AllowsRows.mono {c : Ambient (n + 1)} {s : Canon.TopologicalSimplex a.len}
    (hc : (c, s) ∈ σ.family.total) {r r' : ℝ} (hr' : r' ≤ r)
    (h : AllowsRows σ s k c.2 r) : AllowsRows σ s k c.2 r' := by
  refine fun t ht ↦ h t fun i hi hi' ↦ ?_
  obtain ⟨h₁, h₂⟩ := ht i hi hi'
  obtain ⟨b₁, b₂⟩ := time_mem_box hc i
  exact ⟨le_trans (add_le_add le_rfl (mul_le_mul_of_nonpos_right hr' (by linarith))) h₁,
    h₂.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hr' (by linarith)))⟩

section Family

variable {c : Canon.TopologicalSimplex a.len → Ambient (n + 1)}
  (hform : IsMorseForm k σ.family.total univ) (hc : ∀ s, IsCentre σ (c s) s)
include hform hc

/-- **Rows with a fold point above the level form an open set.** -/
theorem eventually_exists_foldOver {s₀ : Canon.TopologicalSimplex a.len} {t₀ : Coord (n + 1)}
    {e₀ : Ambient (n + 1)} (he : IsFoldPoint σ s₀ k e₀)
    (hlev : lowerLevel σ s₀ k < signedLast n k e₀.2)
    (ht : ∀ i, foldDir n k ≤ i → i < Fin.last n → e₀.2 i = t₀ i) :
    ∀ᶠ z in 𝓝 (s₀, t₀), ∃ e, IsFoldPoint σ z.1 k e ∧
      lowerLevel σ z.1 k < signedLast n k e.2 ∧
      ∀ i, foldDir n k ≤ i → i < Fin.last n → e.2 i = z.2 i := by
  obtain ⟨C, hC, hdom⟩ := hform.exists_morseCoords hc
  obtain ⟨u₀, hu₀, rfl⟩ := (C s₀).image_eq.symm.subset he.1
  set π : Canon.TopologicalSimplex a.len × Coord (n + 1) → Fin (rowCount n k) → ℝ :=
    fun z i ↦ z.2 (rowAxis n k i)
  have hp₀ : π (s₀, t₀) = u₀.1 := funext fun i ↦ by
    rw [← (C s₀).time_row u₀ hu₀ i, ht _ (rowAxis_mem i).1 (rowAxis_mem i).2]
  have hmap : Continuous fun z : (Canon.TopologicalSimplex a.len × Coord (n + 1)) ×
      (Fin (n + 1 - rowCount n k) → ℝ) ↦ (z.1.1, (π z.1, z.2)) :=
    (continuous_fst.comp continuous_fst).prodMk
      ((((continuous_pi fun i ↦ (continuous_apply _).comp continuous_snd) :
        Continuous π).comp continuous_fst).prodMk continuous_snd)
  have hmin := ((C s₀).fold_iff u₀ hu₀).1 he
  have hh₀ := (C s₀).time_last u₀ hu₀
  have hev := eventually_exists_isMinOn (x₀ := (s₀, t₀)) (y₀ := u₀.2)
    (G := fun z : (Canon.TopologicalSimplex a.len × Coord (n + 1)) × _ ↦
      (C z.1.1).height (π z.1, z.2)) (hC.comp hmap)
    (fun z ↦ (C z.1).boxMember.strictConvex (π z))
    (fun q ↦ by rw [hp₀]; exact hmin q)
    (V := (fun z ↦ (z.1.1, (π z.1, z.2))) ⁻¹'
      ({z | z.2 ∈ (C z.1).dom} ∩ {z | lowerLevel σ z.1 k < (C z.1).height z.2})) (by
      refine ((hdom.inter ((isOpen_lt ((continuous_lowerLevel k σ).comp continuous_fst)
        hC))).preimage hmap).mem_nhds ?_
      change (π (s₀, t₀), u₀.2) ∈ (C s₀).dom ∧
        lowerLevel σ s₀ k < (C s₀).height (π (s₀, t₀), u₀.2)
      rw [hp₀]
      exact ⟨hu₀, hh₀ ▸ hlev⟩)
  filter_upwards [hev] with z ⟨q, ⟨hd, hl⟩, hm⟩
  refine ⟨(C z.1).point (π z, q), ((C z.1).fold_iff _ hd).2 hm, ?_, fun i hi hi' ↦ ?_⟩
  · rwa [(C z.1).time_last _ hd]
  · obtain ⟨j, rfl⟩ := exists_rowAxis hi hi'.ne
    exact (C z.1).time_row _ hd j

/-- **The zooms of the rows above the level form an open set.** -/
theorem isOpen_allowsRows (hcont : Continuous c) :
    IsOpen {z : Canon.TopologicalSimplex a.len × ℝ |
      0 < z.2 ∧ AllowsRows σ z.1 k (c z.1).2 z.2} := by
  refine isOpen_iff_mem_nhds.2 fun z ⟨hz, hA⟩ ↦ ?_
  -- the zoomed rows as images of a cube
  set pt : (Canon.TopologicalSimplex a.len × ℝ) × Coord (n + 1) → Coord (n + 1) := fun y i ↦
    (c y.1.1).2 i + y.1.2 * ((1 - y.2 i) * (σ.family.intervals i).lo 0 y.1.1 +
      y.2 i * (σ.family.intervals i).hi (Fin.last _) y.1.1 - (c y.1.1).2 i)
  have hpt : Continuous pt := continuous_pi fun i ↦ by
    have h₁ := (σ.family.intervals i).continuous_lo 0
    have h₂ := (σ.family.intervals i).continuous_hi (Fin.last _)
    have h₃ := (continuous_apply i).comp hcont.snd
    fun_prop
  set W : Set (Coord (n + 1)) := univ.pi fun _ ↦ Icc 0 1
  have hpA : ∀ w ∈ W, ∀ᶠ y in 𝓝 (z, w), ∃ e, IsFoldPoint σ y.1.1 k e ∧
      lowerLevel σ y.1.1 k < signedLast n k e.2 ∧
      ∀ i, foldDir n k ≤ i → i < Fin.last n → e.2 i = pt y i := fun w hw ↦ by
    have hmem : pt (z, w) ∈ zoomedRows σ z.1 k (c z.1).2 z.2 := fun i _ _ ↦ by
      obtain ⟨hw₀, hw₁⟩ := hw i trivial
      have hlt := (σ.family.intervals i).lo_lt_hi 0 z.1
      have hle : (σ.family.intervals i).hi 0 z.1 ≤ (σ.family.intervals i).hi (Fin.last _) z.1 :=
        (σ.family.intervals i).monotone_hi z.1 (Fin.zero_le _)
      constructor <;> refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hz.le) <;> nlinarith
    obtain ⟨e, he, hlev, ht⟩ := hA _ hmem
    exact ((continuous_fst.fst.prodMk hpt).continuousAt (x := (z, w))).eventually
      (eventually_exists_foldOver hform hc he hlev ht)
  filter_upwards [continuousAt_snd.eventually (lt_mem_nhds hz),
    (isCompact_univ_pi fun _ ↦ isCompact_Icc : IsCompact W).eventually_forall_of_forall_eventually
      (P := fun y w ↦ ∃ e, IsFoldPoint σ y.1 k e ∧ lowerLevel σ y.1 k < signedLast n k e.2 ∧
        ∀ i, foldDir n k ≤ i → i < Fin.last n → e.2 i = pt (y, w) i) hpA]
    with y hy hy'
  refine ⟨hy, fun t ht ↦ ?_⟩
  have hw : ∀ i, ∃ w ∈ Icc (0 : ℝ) 1, foldDir n k ≤ i → i < Fin.last n →
      t i = pt (y, fun _ ↦ w) i := fun i ↦ by
    by_cases hi : foldDir n k ≤ i ∧ i < Fin.last n
    · obtain ⟨h₁, h₂⟩ := ht i hi.1 hi.2
      obtain ⟨u, v, hu, hv, huv, he⟩ := (Convex.mem_Icc (h₁.trans h₂)).1 ⟨h₁, h₂⟩
      refine ⟨v, ⟨hv, by linarith⟩, fun _ _ ↦ ?_⟩
      rw [← he, show u = 1 - v by linarith]
      simp only [pt]
      ring
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, fun h h' ↦ absurd ⟨h, h'⟩ hi⟩
  choose w hwW hwt using hw
  obtain ⟨e, he, hlev, het⟩ := hy' w fun i _ ↦ hwW i
  exact ⟨e, he, hlev, fun i hi hi' ↦ (het i hi hi').trans (hwt i hi hi').symm⟩

/-- **Small zooms of the rows are above the level.** -/
theorem eventually_allowsRows (s : Canon.TopologicalSimplex a.len) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), AllowsRows σ s k (c s).2 r := by
  have hlev : lowerLevel σ s k < signedLast n k (c s).2 :=
    (signedLast_mem_window σ s (time_mem_box (hc s).1 _)).1
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1
    (eventually_exists_foldOver hform hc (hc s).isFoldPoint hlev fun _ _ _ ↦ rfl)
  obtain ⟨δ, hδ, hδV⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hV
  have hsmall : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i, r * ((σ.family.intervals i).hi (Fin.last _) s -
      (σ.family.intervals i).lo 0 s) ≤ δ := by
    refine eventually_all.2 fun i ↦ nhdsWithin_le_nhds ?_
    exact (by fun_prop : Continuous fun r : ℝ ↦ r * ((σ.family.intervals i).hi (Fin.last _) s -
      (σ.family.intervals i).lo 0 s)).continuousAt.eventually (ge_mem_nhds (by simpa using hδ))
  filter_upwards [hsmall, self_mem_nhdsWithin] with r hr (hr₀ : 0 < r) t ht
  set t' : Coord (n + 1) := fun i ↦
    if foldDir n k ≤ i ∧ i < Fin.last n then t i else (c s).2 i
  have ht' : t' ∈ Metric.closedBall (c s).2 δ := by
    refine (dist_pi_le_iff hδ.le).2 fun i ↦ ?_
    simp only [t']
    split_ifs with hi
    · obtain ⟨h₁, h₂⟩ := ht i hi.1 hi.2
      obtain ⟨b₁, b₂⟩ := time_mem_box (hc s).1 i
      have := hr i
      rw [Real.dist_eq, abs_le]
      constructor <;>
        nlinarith [mul_pos hr₀ (sub_pos.2 b₁), mul_pos hr₀ (sub_pos.2 b₂)]
    · simpa using hδ.le
  obtain ⟨e, he, hlev, het⟩ := hUV (mk_mem_prod (mem_of_mem_nhds hU) (hδV ht'))
  exact ⟨e, he, hlev, fun i hi hi' ↦ (het i hi hi').trans (if_pos ⟨hi, hi'⟩)⟩

end Family

end CobordismGeneral.Generation
