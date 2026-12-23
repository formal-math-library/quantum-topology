/-
Rectangles over a half disc and the band below it, and linking in them.
-/
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Half.HalfLink
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Half.HalfMap

/-!
# Rectangles over half discs

The properties of the rectangle over a half disc are gathered.  A closed set of the half plane
which contains the line is linked in the left part of such a rectangle as it is in the half disc:
each point is linked to a place of the top, and two places as their retractions onto the circle.

## Main definitions

* `DefectTQFT.FRS.IsHalfRect c F r r₁ R rb θ τ U Q a ℓ β u₁ ε`: the rectangle.

## Main results

* `DefectTQFT.FRS.exists_halfRect`: rectangles of both orientations.
* `DefectTQFT.FRS.IsHalfRect.exists_linked_top`, `DefectTQFT.FRS.IsHalfRect.linked_top_iff`:
  linking.
-/

open Set Filter Metric RibbonGraphB
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace DefectTQFT.FRS

open Net (Plane upper)

/-- An embedded rectangle in which the line through `c` is the vertical `ℓ`, the set `F` of the
half plane is met in verticals near the edges and otherwise inside, and below the line the band
and the perpendicular through `c` lie inside down to the bottom. -/
structure IsHalfRect (c : Plane) (F : Set Plane) (r r₁ R rb θ τ : ℝ) (U : Set (ℝ × ℝ))
    (Q : ℝ × ℝ → Plane) {n : ℕ} (a : Fin n → ℝ) (ℓ β u₁ ε : ℝ) : Prop where
  isOpen : IsOpen U
  rect_subset : columnRect ⊆ U
  contDiffOn : ContDiffOn ℝ ∞ Q U
  injOn : InjOn Q U
  mapsTo : MapsTo Q U (foldDomain c R τ)
  mem_line : ℓ ∈ Ioo (0 : ℝ) 1
  mem_leg : β ∈ Ioo ℓ 1
  strictMono : StrictMono a
  mem_top : ∀ i, a i ∈ Ioo (0 : ℝ) ℓ
  pos : 0 < ε
  bottom_lt : u₁ < -(θ * τ)
  side : ∀ q ∈ U, (q.1 < ℓ → 0 < Q q 0) ∧ (q.1 = ℓ → Q q 0 = 0) ∧ (ℓ < q.1 → Q q 0 < 0)
  inside : ∀ q ∈ columnRect, ((0 ≤ Q q 0 ∧ Q q ∈ F) ∨ Q q ∈ foldBand c rb θ τ) →
    q.1 ∈ Ioo (0 : ℝ) 1
  near_top : ∀ q ∈ columnRect, 1 - ε ≤ q.2 →
    (q.1 < ℓ → r < dist (Q q) c ∧ (Q q ∈ F ↔ q.1 ∈ range a)) ∧
      (ℓ < q.1 → Q q ∉ foldBand c rb θ τ)
  near_bottom : ∀ q ∈ columnRect, q.2 ≤ ε →
    (q.1 < ℓ → Q q ∉ F) ∧ (q.1 = β → Q q 1 = c 1 ∧ Q q 0 < -(θ * τ)) ∧
      (ℓ < q.1 → Q q ∈ foldBand c rb θ τ → q.1 = β)
  mapsTo_left : MapsTo Q {q ∈ unitSquare | q.1 ≤ ℓ} (closedBall c r₁)
  mapsTo_ball : ∀ q ∈ openSquare, q.1 ≤ ℓ → Q q ∈ ball c r₁
  top_sphere : ∀ i, Q (a i, 1) ∈ sphere c r₁
  line_sphere : Q (ℓ, 1) ∈ sphere c r₁
  subset_image : F ∩ closedBall c r₁ ∩ {z | 0 < z 0} ⊆ Q '' (Ioo 0 ℓ ×ˢ Ioc 0 1)
  subset_image_open : F ∩ ball c r₁ ∩ {z | 0 < z 0} ⊆ Q '' (Ioo 0 ℓ ×ˢ Ioo 0 1)
  line_subset : ∀ z : Plane, z 0 = 0 → |z 1 - c 1| ≤ rb → z ∈ Q '' ({ℓ} ×ˢ Ioo 0 1)
  band_subset : ∀ z : Plane, z 0 ∈ Ico (-(θ * τ)) 0 → |z 1 - c 1| ≤ rb →
    z ∈ Q '' (Ioo ℓ 1 ×ˢ Ioo 0 1)
  leg : ∀ z : Plane, z 1 = c 1 → z 0 < 0 →
    (z ∈ Q '' unitSquare ↔ u₁ ≤ z 0) ∧ (u₁ < z 0 → z ∈ Q '' (Ioo ℓ 1 ×ˢ Ioo 0 1))

/-- **Rectangles of both orientations over half discs.** -/
theorem exists_halfRect {F : Set Plane} (hF : IsClosed F) {c : Plane} (hc : c 0 = 0)
    {rb r r₁ R θ : ℝ} (hrb : 0 < rb) (hrb₁ : rb < r₁) (hr : r < r₁) (hR : r₁ < R)
    (hθ : θ ∈ Ioo (0 : ℝ) 1) (hfin : (F ∩ sphere c r₁ ∩ {z | 0 < z 0}).Finite)
    (hcross : ∀ p ∈ F ∩ sphere c r₁ ∩ {z | 0 < z 0}, ∃ γ : ℝ → Plane, γ 0 = p ∧
      (∀ᶠ s in 𝓝 0, ContDiffAt ℝ ∞ γ s) ∧ 0 < ⟪deriv γ 0, p - c⟫ ∧
      ∃ η₀ > 0, ∀ η ∈ Ioo 0 η₀, ∀ᶠ z in 𝓝 p, z ∈ F ↔ ∃ s, |s| < η ∧ γ s = z)
    (hends : ∀ e ∈ sphere c r₁, e 0 = 0 → ∀ᶠ z in 𝓝 e, 0 ≤ z 0 → z ∈ F → z 0 = 0) :
    ∃ τ₀ > 0, ∀ τ ∈ Ioo 0 τ₀, ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
      ∃ (U : Set (ℝ × ℝ)) (Q : ℝ × ℝ → Plane) (n : ℕ) (a : Fin n → ℝ) (ℓ β u₁ ε : ℝ),
        IsHalfRect c F r r₁ R rb θ τ U Q a ℓ β u₁ ε ∧
          ∀ q ∈ U, 0 < σ * area (fderiv ℝ Q q (1, 0)) (fderiv ℝ Q q (0, 1)) := by
  obtain ⟨t, ht, hmap⟩ := exists_halfMap hF hc hrb hrb₁ hr hR hθ (σ := 1) (one_pow 2)
    hfin hcross hends
  obtain ⟨t', ht', hmap'⟩ := exists_halfMap hF hc hrb hrb₁ hr hR hθ (σ := -1) neg_one_sq
    hfin hcross hends
  refine ⟨min t t', lt_min ht ht', fun τ hτ σ hσ => ?_⟩
  rcases hσ with rfl | rfl
  · obtain ⟨U, Q, n, a, ℓ, β, u₁, ε, h1, h2, h3, h4, harea, h5, h6, h7, h8, h9, h10, h11, h12,
      h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, -, h24⟩ :=
        hmap τ ⟨hτ.1, hτ.2.trans_le (min_le_left _ _)⟩
    exact ⟨U, Q, n, a, ℓ, β, u₁, ε, ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
      h15, h16, h17, h18, h19, h20, h21, h22, h23, h24⟩, harea⟩
  · obtain ⟨U, Q, n, a, ℓ, β, u₁, ε, h1, h2, h3, h4, harea, h5, h6, h7, h8, h9, h10, h11, h12,
      h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, -, h24⟩ :=
        hmap' τ ⟨hτ.1, hτ.2.trans_le (min_le_right _ _)⟩
    exact ⟨U, Q, n, a, ℓ, β, u₁, ε, ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
      h15, h16, h17, h18, h19, h20, h21, h22, h23, h24⟩, harea⟩

namespace IsHalfRect

variable {c : Plane} {F G H : Set Plane} {r r₁ R rb θ τ : ℝ} {U : Set (ℝ × ℝ)}
  {Q : ℝ × ℝ → Plane} {n : ℕ} {a : Fin n → ℝ} {ℓ β u₁ ε : ℝ}
  (hQ : IsHalfRect c F r r₁ R rb θ τ U Q a ℓ β u₁ ε)
include hQ

theorem leftSquare_subset : leftSquare ℓ ⊆ U := fun _ hx =>
  hQ.rect_subset (unitSquare_subset_columnRect hx.1)

/-- Left of the vertical one is above the line, on the vertical on it. -/
theorem zero_iff {x : ℝ × ℝ} (hx : x ∈ leftSquare ℓ) :
    (Q x 0 = 0 ↔ x.1 = ℓ) ∧ 0 ≤ Q x 0 := by
  obtain ⟨h1, h2, -⟩ := hQ.side x (hQ.leftSquare_subset hx)
  rcases hx.2.lt_or_eq with hlt | heq
  · exact ⟨iff_of_false (h1 hlt).ne' hlt.ne, (h1 hlt).le⟩
  · exact ⟨iff_of_true (h2 heq) heq, (h2 heq).ge⟩

/-- A point left of the vertical over the larger circle and in the set is a place of the top. -/
theorem eq_top {x : ℝ × ℝ} (hx : x ∈ leftSquare ℓ) (hlt : x.1 < ℓ) (hF : Q x ∈ F)
    (hs : Q x ∈ sphere c r₁) : ∃ i, x = (a i, 1) := by
  have hrect := unitSquare_subset_columnRect hx.1
  have h0 : 0 < x.1 := (hQ.inside x hrect (Or.inl ⟨(hQ.zero_iff hx).2, hF⟩)).1
  have hbot : 0 < x.2 := lt_of_le_of_ne hx.1.2.1 fun e =>
    (hQ.near_bottom x hrect (e ▸ hQ.pos.le)).1 hlt hF
  have htop : x.2 = 1 := le_antisymm hx.1.2.2 (le_of_not_gt fun h =>
    (mem_sphere.1 hs).not_lt (mem_ball.1
      (hQ.mapsTo_ball x ⟨⟨h0, hlt.trans hQ.mem_line.2⟩, hbot, h⟩ hx.2)))
  obtain ⟨i, hi⟩ := ((hQ.near_top x hrect (by rw [htop]; linarith [hQ.pos])).1 hlt).2.1 hF
  exact ⟨i, Prod.ext hi.symm htop⟩

variable (hr : r < r₁) (hH : IsClosed H) (hHF : H ⊆ F) (hHup : H ⊆ upper)
  (hline : ∀ z ∈ closedBall c r₁, z 0 = 0 → z ∈ H) (hHG : H \ ball c r = G \ ball c r)
  {K : Set (ℝ × ℝ)} (hKsq : K ⊆ unitSquare) (hK : ∀ x ∈ leftSquare ℓ, x ∈ K ↔ Q x ∈ H)
  {ρ : Plane → Plane} (hρ : IsRingRetraction G c r r₁ ρ)

include hline hK in
/-- The vertical is in the set. -/
theorem line_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : (ℓ, t) ∈ K := by
  have hx : (ℓ, t) ∈ leftSquare ℓ := ⟨⟨Ioo_subset_Icc_self hQ.mem_line, ht⟩, le_rfl⟩
  exact (hK _ hx).2 (hline _ (hQ.mapsTo_left hx) ((hQ.zero_iff hx).1.2 rfl))

include hline hK hH hHF hHup in
/-- The left part in the half disc of radius `r₁`. -/
theorem retract_data :
    ContinuousOn Q (leftSquare ℓ) ∧ InjOn Q (leftSquare ℓ) ∧ ℓ ∈ Icc (0 : ℝ) 1 ∧
      (∀ x ∈ leftSquare ℓ, Q x 0 = 0 ↔ x.1 = ℓ) ∧ IsClosed (H ∩ closedBall c r₁) ∧
      (∀ x ∈ leftSquare ℓ, x ∈ K ↔ Q x ∈ H ∩ closedBall c r₁) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, (ℓ, t) ∈ K) ∧
      ∀ z ∈ H ∩ closedBall c r₁, z 0 ≠ 0 → z ∈ Q '' leftSquare ℓ := by
  refine ⟨hQ.contDiffOn.continuousOn.mono hQ.leftSquare_subset,
    hQ.injOn.mono hQ.leftSquare_subset, Ioo_subset_Icc_self hQ.mem_line,
    fun x hx => (hQ.zero_iff hx).1, hH.inter isClosed_closedBall,
    fun x hx => (hK x hx).trans (and_iff_left (hQ.mapsTo_left hx)).symm,
    fun t ht => hQ.line_mem hline hK ht, fun z hz hz0 => ?_⟩
  obtain ⟨q, hq, rfl⟩ := hQ.subset_image
    ⟨⟨hHF hz.1, hz.2⟩, lt_of_le_of_ne (hHup hz.1) (Ne.symm hz0)⟩
  exact mem_image_of_mem _
    ⟨⟨⟨hq.1.1.le, (hq.1.2.trans hQ.mem_line.2).le⟩, hq.2.1.le, hq.2.2⟩, hq.1.2.le⟩

include hline hHG hK hr in
/-- The places of the top. -/
theorem top_mem (hFG : F \ ball c r ⊆ G) (i : Fin (n + 1)) :
    ((Fin.snoc a ℓ : Fin (n + 1) → ℝ) i, (1 : ℝ)) ∈ K ∩ leftSquare ℓ ∧
      Q ((Fin.snoc a ℓ : Fin (n + 1) → ℝ) i, 1) ∈ G ∩ sphere c r₁ := by
  have hout : ∀ {z}, z ∈ sphere c r₁ → z ∉ ball c r := fun hz hb =>
    (hr.trans_eq (mem_sphere.1 hz).symm).not_gt (mem_ball.1 hb)
  refine Fin.lastCases ?_ (fun i => ?_) i
  · rw [Fin.snoc_last]
    have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
    have hx : (ℓ, (1 : ℝ)) ∈ leftSquare ℓ := ⟨⟨Ioo_subset_Icc_self hQ.mem_line, h1⟩, le_rfl⟩
    exact ⟨⟨hQ.line_mem hline hK h1, hx⟩, ((Set.ext_iff.1 hHG _).1
      ⟨hline _ (hQ.mapsTo_left hx) ((hQ.zero_iff hx).1.2 rfl), hout hQ.line_sphere⟩).1,
      hQ.line_sphere⟩
  · rw [Fin.snoc_castSucc]
    have hx : (a i, (1 : ℝ)) ∈ leftSquare ℓ :=
      ⟨⟨⟨(hQ.mem_top i).1.le, ((hQ.mem_top i).2.trans hQ.mem_line.2).le⟩,
        right_mem_Icc.2 zero_le_one⟩, (hQ.mem_top i).2.le⟩
    obtain ⟨hd, hiff⟩ := (hQ.near_top _ (unitSquare_subset_columnRect hx.1)
      (by simpa using hQ.pos.le)).1 (hQ.mem_top i).2
    have hG : Q (a i, 1) ∈ G := hFG ⟨hiff.2 ⟨i, rfl⟩, hout (hQ.top_sphere i)⟩
    exact ⟨⟨(hK _ hx).2 ((Set.ext_iff.1 hHG _).2 ⟨hG, hout (hQ.top_sphere i)⟩).1, hx⟩, hG,
      hQ.top_sphere i⟩

include hH hHF hHup hline hHG hK hρ in
/-- **Each point left of the vertical is linked to a place of the top.** -/
theorem exists_linked_top
    (hlink : ∀ x ∈ H ∩ closedBall c r,
      ∃ p ∈ H ∩ sphere c r, p ∈ connectedComponentIn (H ∩ closedBall c r) x)
    {x : ℝ × ℝ} (hx : x ∈ K ∩ leftSquare ℓ) :
    ∃ i, x ∈ connectedComponentIn K ((Fin.snoc a ℓ : Fin (n + 1) → ℝ) i, 1) := by
  obtain ⟨hQc, hQi, hℓ, h0, hHc, hKH, hKℓ, hcover⟩ := hQ.retract_data hH hHF hHup hline hK
  obtain ⟨π, hπc, hπm, hπ, hπs⟩ := exists_halfRetract hQc hQi hℓ h0 hHc hKH hKℓ hcover
  obtain ⟨e, he, hxe⟩ := hρ.exists_linked_outer hHG hlink ((hKH x hx.2).1 hx.1)
  have he' : e ∈ H ∩ closedBall c r₁ := ⟨he.1, sphere_subset_closedBall he.2⟩
  have hcomp := mem_connectedComponentIn_image hπc (hπm.mono_right inter_subset_left) hxe
  rw [hπ x hx] at hcomp
  obtain ⟨hπK, hπL⟩ := hπm he'
  by_cases hz : e 0 = 0
  · refine ⟨Fin.last n, ?_⟩
    have hv : (π e) = (ℓ, (π e).2) := Prod.ext ((hπs e he').1 hz) rfl
    have h1 := (isPreconnected_Icc.image (fun u => ((ℓ, u) : ℝ × ℝ))
      (continuous_const.prodMk continuous_id).continuousOn).subset_connectedComponentIn
      (mem_image_of_mem _ hπL.1.2) (image_subset_iff.2 fun u hu => hKℓ u hu)
      (mem_image_of_mem _ (right_mem_Icc.2 zero_le_one))
    rw [← hv, ← connectedComponentIn_eq hcomp] at h1
    rw [Fin.snoc_last, ← connectedComponentIn_eq h1]
    exact mem_connectedComponentIn hx.1
  · have hQe := (hπs e he').2 hz
    have hlt : (π e).1 < ℓ := lt_of_le_of_ne hπL.2 fun h =>
      hz (hQe ▸ (hQ.zero_iff hπL).1.2 h)
    obtain ⟨i, hi⟩ := hQ.eq_top hπL hlt (hQe.symm ▸ hHF he.1) (hQe.symm ▸ he.2)
    refine ⟨i.castSucc, ?_⟩
    rw [hi] at hcomp
    rw [Fin.snoc_castSucc, ← connectedComponentIn_eq hcomp]
    exact mem_connectedComponentIn hx.1

include hr hH hHF hHup hline hHG hKsq hK hρ in
/-- **Two places of the top are linked as their retractions.** -/
theorem linked_top_iff (hG : IsClosed G) (hFG : F \ ball c r ⊆ G) (i j : Fin (n + 1)) :
    ((Fin.snoc a ℓ : Fin (n + 1) → ℝ) j, (1 : ℝ)) ∈
        connectedComponentIn K ((Fin.snoc a ℓ : Fin (n + 1) → ℝ) i, 1) ↔
      ρ (Q ((Fin.snoc a ℓ : Fin (n + 1) → ℝ) j, 1)) ∈ connectedComponentIn (H ∩ closedBall c r)
        (ρ (Q ((Fin.snoc a ℓ : Fin (n + 1) → ℝ) i, 1))) := by
  obtain ⟨hQc, hQi, hℓ, h0, hHc, hKH, hKℓ, hcover⟩ := hQ.retract_data hH hHF hHup hline hK
  have hi := hQ.top_mem hr hline hHG hK hFG i
  have hj := hQ.top_mem hr hline hHG hK hFG j
  rw [mem_connectedComponentIn_halfLink hQc hQi hℓ h0 hHc hKH hKℓ hcover hKsq hi.1 hj.1]
  exact hρ.linked_outer_iff hH hG hHG hi.2 hj.2

end IsHalfRect

end DefectTQFT.FRS

end
