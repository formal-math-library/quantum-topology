/-
The cube of a coupon can be pressed into every neighbourhood of its figure.
-/
import Canon.DGGPR.Proofs.Local.CouponLines
import Canon.Lemmas.RibbonDiagram.Compressible
import Canon.Lemmas.RibbonGraph.RectanglePress

/-!
# Diagrams with a coupon are compressible

The cube without a thin layer at its boundary is pressed into a neighbourhood of a rectangle in the
middle plane, and the straight ribbons in the layer go to the legs of the coupon.  For two coupons
joined by one ribbon the rectangle is pinched to this ribbon between the coupons.

## Main results

* `RibbonDiagramB.isCompressible_coupon`: a diagram with one coupon is compressible.
* `RibbonDiagramB.isCompressible_coupons`: so is one with two coupons joined by a ribbon.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB DGGPR.Spanning Filter
open scoped Manifold ContDiff Topology

noncomputable section

universe v u

namespace RibbonDiagramB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- Outside the inner cube a press carries to the bent lines exactly the straight lines. -/
theorem mem_bentLines_iff {X : FreeMonoidalCategory (C × Bool)} {k : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hk : Function.Injective k)
    (hdet : ∀ x, 0 < det3 (fderiv ℝ k x (1, 0, 0)) (fderiv ℝ k x (0, 1, 0))
      (fderiv ℝ k x (0, 0, 1)))
    {τ L G : ℝ → ℝ} {η : ℝ} (hη : 0 < η)
    (hb : BendsLines k τ (fun a u => 1 / 2 + G u * (a - 1 / 2)) (Icc η (1 - η)))
    (hX : ∀ a ∈ (boundary X).pts, a.1.2 ∈ Ioo (2 * η) (1 - 2 * η)) (hL : ∀ u, 0 < L u)
    (hLG : ∀ u, L u ≤ G u) {S I : Set ℝ} (hS : ∀ t ∈ S, τ t ∈ I ∧ G =ᶠ[𝓝 (τ t)] L)
    (hI : I ⊆ τ '' (S ∪ Ioo (2 * η) (1 - 2 * η)))
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C}
    (hz : z.1 ∉ Ioo (2 * η) (1 - 2 * η) ×ˢ Ioo (2 * η) (1 - 2 * η) ×ˢ Ioo (2 * η) (1 - 2 * η)) :
    (k z.1, fderiv ℝ k z.1 z.2.1, fderiv ℝ k z.1 z.2.2.1, z.2.2.2) ∈
        rowLines X (fun a u => 1 / 2 + L u * (a - 1 / 2)) I ↔
      z ∈ rowLines X (fun a _ => a) S := by
  have hX' : ∀ a ∈ (boundary X).pts, a.1.2 ∈ Icc η (1 - η) := fun a ha =>
    ⟨by linarith [(hX a ha).1], by linarith [(hX a ha).2]⟩
  have hinj : Function.Injective fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C =>
      (k z.1, fderiv ℝ k z.1 z.2.1, fderiv ℝ k z.1 z.2.2.1, z.2.2.2) := by
    rintro ⟨p, v, w, c⟩ ⟨p', v', w', c'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3, rfl⟩ := h
    obtain rfl := hk h1
    obtain rfl := injective_of_det3_pos _ (hdet p) h2
    obtain rfl := injective_of_det3_pos _ (hdet p) h3
    rfl
  constructor
  · intro h
    obtain ⟨a, ha, u, hu, x, hx, y, hy, c, e⟩ := h
    obtain ⟨t, ht | ht, rfl⟩ := hI hu
    · have h1 : (k z.1, fderiv ℝ k z.1 z.2.1, fderiv ℝ k z.1 z.2.2.1, z.2.2.2) ∈
          rowLines X (fun a u => 1 / 2 + G u * (a - 1 / 2)) (τ '' {t}) := by
        refine rowLines_subset (S := {τ t}) (γ := fun a u => 1 / 2 + L u * (a - 1 / 2)) ?_
          ⟨a, ha, τ t, rfl, x, hx, y, hy, c, e⟩
        rintro _ rfl
        refine ⟨mem_image_of_mem τ rfl, fun a => ?_⟩
        filter_upwards [(hS t ht).2] with u hu
        rw [hu]
      rw [← image_rowLines hb hX'] at h1
      obtain ⟨z', ⟨a', ha', t', rfl, h'⟩, hz'⟩ := h1
      rw [← hinj hz']
      exact ⟨a', ha', t', ht, h'⟩
    · exfalso
      apply hz
      have hG : 0 < G (τ t) := (hL _).trans_le (hLG _)
      set a' := 1 / 2 + L (τ t) / G (τ t) * (a.1.2 - 1 / 2) with ha'
      have hq0 : 0 < L (τ t) / G (τ t) := div_pos (hL _) hG
      have hq1 : L (τ t) / G (τ t) ≤ 1 := (div_le_one hG).2 (hLG _)
      obtain ⟨h1, h2⟩ := hX a ha
      have h3 : a' ∈ Ioo (2 * η) (1 - 2 * η) := by
        rw [ha']
        generalize L (τ t) / G (τ t) = q at hq0 hq1
        constructor <;> nlinarith
      have h4 := (hb a' ⟨by linarith [h3.1], by linarith [h3.2]⟩ t).1
      have h5 : k z.1 = k (1 / 2, a', t) := by
        have h6 : G (τ t) * (a' - 1 / 2) = L (τ t) * (a.1.2 - 1 / 2) := by
          rw [ha', add_sub_cancel_left, ← mul_assoc, mul_div_cancel₀ _ hG.ne']
        rw [h4, show k z.1 = _ from congrArg Prod.fst e]
        simp only [h6]
      rw [hk h5]
      exact ⟨⟨by linarith, by linarith⟩, h3, ht⟩
  · intro h
    have h1 : (k z.1, fderiv ℝ k z.1 z.2.1, fderiv ℝ k z.1 z.2.2.1, z.2.2.2) ∈
        rowLines X (fun a u => 1 / 2 + G u * (a - 1 / 2)) (τ '' S) := by
      rw [← image_rowLines hb hX']
      exact ⟨z, h, rfl⟩
    refine rowLines_subset ?_ h1
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨(hS t ht).1, fun a => ?_⟩
    filter_upwards [(hS t ht).2] with u hu
    rw [hu]

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The lines of a cylinder near one of its ends. -/
theorem mem_cylinder_iff {X : FreeMonoidalCategory (C × Bool)} {η : ℝ} (hη : η < 1 / 2) (top : Bool)
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} :
    |z.1.2.2 - level top| ≤ 2 * η ∧ z ∈ (boundary X).cylinder.1 ↔
      z ∈ rowLines X (fun a _ => a) (if top then Icc (1 - 2 * η) 1 else Icc 0 (2 * η)) := by
  rw [mem_rowLines_straight]
  constructor
  · rintro ⟨h, a, ha, t, ht, x, hx, y, hy, w, rfl⟩
    refine ⟨a, ha, t, ?_, x, hx, y, hy, w, rfl⟩
    rw [abs_le] at h
    cases top
    · exact ⟨ht.1, by simpa [level] using h.2⟩
    · exact ⟨by simp only [level, if_true] at h; linarith [h.1], ht.2⟩
  · rintro ⟨a, ha, t, ht, x, hx, y, hy, w, rfl⟩
    rw [abs_le]
    cases top
    · simp only [Bool.false_eq_true, if_false, mem_Icc] at ht
      exact ⟨by constructor <;> simp only [level, Bool.false_eq_true, if_false] <;> linarith,
        a, ha, t, ⟨ht.1, by linarith⟩, x, hx, y, hy, w, rfl⟩
    · simp only [if_true, mem_Icc] at ht
      exact ⟨by constructor <;> simp only [level, if_true] <;> linarith,
        a, ha, t, ⟨by linarith, ht.2⟩, x, hx, y, hy, w, rfl⟩

/-- The points of a row lie over a compact part of the open interval. -/
theorem exists_rowMargin (X : FreeMonoidalCategory (C × Bool)) :
    ∃ m > (0 : ℝ), ∀ a ∈ (boundary X).pts, a.1.2 ∈ Ioo m (1 - m) := by
  obtain ⟨m, hm, -, h⟩ := exists_margin (RibbonDiagramB.id X)
  exact ⟨m, hm, fun a ha => (h (a.1.1, a.1.2, 0) (.inl ⟨_, ⟨a, ha, 0, by simp, 1, one_pos, 1,
    one_pos, 0, rfl⟩, rfl⟩)).2.1⟩

/-- **The press onto the rectangle.** -/
theorem exists_pressedLines (X Y : FreeMonoidalCategory (C × Bool)) {h₀ h₁ ρ c δ : ℝ}
    (h01 : h₀ ≤ h₁) (hρ : 0 < ρ) (hc : 0 < c) (hδ : 0 < δ) {L : ℝ → ℝ} (hLs : ContDiff ℝ ∞ L)
    (hL : ∀ u, L u ∈ Ioc (0 : ℝ) 1) (hLin : ∀ u ∈ Icc (h₀ - ρ) (h₁ + ρ), L u = 1 / 2)
    (hLout : ∀ u, u ≤ c ∨ 1 - c ≤ u → L u = 1) {V : Set (ℝ × ℝ × ℝ)} (hV : IsOpen V)
    (hR : midRectangle h₀ h₁ ⊆ V)
    {M : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C)}
    (hM : ∀ z ∈ M, z.1 ∈ midRectangle h₀ h₁) :
    ∃ η ∈ Ioo 0 δ, ∃ k : (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ),
      (∃ K, IsCompact K ∧ K ⊆ openCube ∧ ∀ x ∉ K, k x = x) ∧
      (∀ x, 0 < det3 (fderiv ℝ k x (1, 0, 0)) (fderiv ℝ k x (0, 1, 0)) (fderiv ℝ k x (0, 0, 1))) ∧
      (∀ p ∈ Icc η (1 - η) ×ˢ Icc η (1 - η) ×ˢ Icc η (1 - η), k p ∈ V) ∧
      (∀ z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C,
        z.1 ∉ Ioo (2 * η) (1 - 2 * η) ×ˢ Ioo (2 * η) (1 - 2 * η) ×ˢ Ioo (2 * η) (1 - 2 * η) →
        ((k z.1, fderiv ℝ k z.1 z.2.1, fderiv ℝ k z.1 z.2.2.1, z.2.2.2) ∈
            rowLines X (fun a u => 1 / 2 + L u * (a - 1 / 2)) (Icc 0 h₀) ∪ M ∪
              rowLines Y (fun a u => 1 / 2 + L u * (a - 1 / 2)) (Icc h₁ 1) ↔
          ∃ top, |z.1.2.2 - level top| ≤ 2 * η ∧
            z ∈ (boundary (if top then Y else X)).cylinder.1)) ∧
      midRectangle h₀ h₁ ⊆
        k '' (Ioo (2 * η) (1 - 2 * η) ×ˢ Ioo (2 * η) (1 - 2 * η) ×ˢ Ioo (2 * η) (1 - 2 * η)) := by
  have hc0 : c < h₀ - ρ := by
    by_contra h
    have := hLin (h₀ - ρ) ⟨le_rfl, by linarith⟩
    rw [hLout _ (.inl (not_lt.1 h))] at this
    norm_num at this
  have hc1 : h₁ + ρ < 1 - c := by
    by_contra h
    have := hLin (h₁ + ρ) ⟨by linarith, le_rfl⟩
    rw [hLout _ (.inr (not_lt.1 h))] at this
    norm_num at this
  obtain ⟨ρ₁, hρ₁, hρV⟩ := exists_wider_box_subset le_rfl (by norm_num) h01 hV hR
  obtain ⟨mX, hmX, hX⟩ := exists_rowMargin X
  obtain ⟨mY, hmY, hY⟩ := exists_rowMargin Y
  -- the size of the neighbourhood
  obtain ⟨r, hr, hr'⟩ := exists_between (show (0 : ℝ) < min (ρ / 4) (ρ₁ / 4) by positivity)
  obtain ⟨hrρ, hrρ₁⟩ := lt_min_iff.1 hr'
  obtain ⟨ε, hε, hε'⟩ := exists_between (show (0 : ℝ) < min r (1 / 4) by positivity)
  obtain ⟨hεr, hε4⟩ := lt_min_iff.1 hε'
  obtain ⟨η, hη, hη'⟩ := exists_between
    (show 0 < min (min δ (c / 2)) (min (ε / 8) (min (mX / 2) (mY / 2))) by positivity)
  simp only [lt_min_iff] at hη'
  obtain ⟨⟨hηδ, hηc⟩, hηε, hηX, hηY⟩ := hη'
  -- the lines are drawn together a little less near the rectangle
  set ζ : ℝ → ℝ := plateau (r / 2) (h₀ - r / 2) (h₁ + r / 2) with hζ
  set G : ℝ → ℝ := fun u => L u + ε * ζ u with hG
  have hGs : ContDiff ℝ ∞ G := hLs.add (contDiff_const.mul (contDiff_plateau _ _ _))
  have hGL : ∀ u, u ≤ h₀ - r ∨ h₁ + r ≤ u → G u = L u := fun u hu => by
    simp only [hG, hζ, plateau_eq_zero (half_pos hr)
      (hu.imp (fun h => by linarith) fun h => by linarith : u ≤ h₀ - r / 2 - r / 2 ∨
        h₁ + r / 2 + r / 2 ≤ u), mul_zero, add_zero]
  have hLG : ∀ u, L u ≤ G u := fun u =>
    le_add_of_nonneg_right (mul_nonneg hε.le (plateau_nonneg _ _ _ _))
  have hGle : ∀ u ∈ Icc (h₀ - ρ) (h₁ + ρ), G u ≤ 1 / 2 + ε := fun u hu => by
    simp only [hG, hLin u hu]
    linarith [mul_le_of_le_one_right hε.le (plateau_le_one (r / 2) (h₀ - r / 2) (h₁ + r / 2) u)]
  have hG1 : ∀ u, G u ∈ Ioc (0 : ℝ) 1 := fun u => by
    refine ⟨(hL u).1.trans_le (hLG u), ?_⟩
    by_cases hu : u ∈ Icc (h₀ - r) (h₁ + r)
    · exact (hGle u ⟨by linarith [hu.1], by linarith [hu.2]⟩).trans (by linarith)
    · rw [mem_Icc, not_and_or, not_le, not_le] at hu
      exact (hGL u (hu.imp le_of_lt le_of_lt)).trans_le (hL u).2
  obtain ⟨k, τ, hK, hdet, hval, hb, hmono, hcont, hτ0, hτ1, hτ⟩ :=
    exists_press (p₀ := h₀ - 2 * r) (p₁ := h₁ + 2 * r) (e := ε) hη (by linarith) (by linarith)
      (by linarith) (by linarith) hε (by linarith) hGs hG1 fun u hu => by
        rw [hGL u (hu.imp (fun h => by linarith) fun h => by linarith),
          hLout u (hu.imp (fun h => by linarith) fun h => by linarith)]
  set σ := (h₁ + 2 * r - (h₀ - 2 * r)) / (1 - 2 * η) with hσ
  have hσ0 : 0 < σ := div_pos (by linarith) (by linarith)
  have hσ1 : σ < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have hση : σ * (1 - 2 * η) = h₁ + 2 * r - (h₀ - 2 * r) := div_mul_cancel₀ _ (by linarith)
  have hτl : τ (2 * η) < h₀ - r := by
    rw [hτ _ ⟨by linarith, by linarith⟩]
    linarith [mul_lt_mul_of_pos_right hσ1 hη]
  have hτr : h₁ + r < τ (1 - 2 * η) := by
    rw [hτ _ ⟨by linarith, by linarith⟩]
    linarith [mul_lt_mul_of_pos_right hσ1 hη]
  have hmem : ∀ u, τ (2 * η) < u → u < τ (1 - 2 * η) → ∃ t ∈ Ioo (2 * η) (1 - 2 * η), τ t = u :=
    fun u h1 h2 => intermediate_value_Ioo (by linarith) hcont.continuousOn ⟨h1, h2⟩
  have hR' : midRectangle h₀ h₁ ⊆
      k '' (Ioo (2 * η) (1 - 2 * η) ×ˢ Ioo (2 * η) (1 - 2 * η) ×ˢ Ioo (2 * η) (1 - 2 * η)) := by
    rintro ⟨x, y, u⟩ ⟨hx, hy, hu⟩
    obtain rfl : x = 1 / 2 := le_antisymm hx.2 hx.1
    obtain ⟨t, ht, rfl⟩ := hmem u (by linarith [hu.1]) (by linarith [hu.2])
    have hg : G (τ t) = 1 / 2 + ε := by
      simp only [hG, hζ, hLin (τ t) ⟨by linarith [hu.1], by linarith [hu.2]⟩,
        plateau_eq_one (half_pos hr) (by linarith [hu.1] : h₀ - r / 2 ≤ τ t)
          (by linarith [hu.2] : τ t ≤ h₁ + r / 2), mul_one]
    have hg0 : 0 < 1 / 2 + ε := by linarith
    have ha : 1 / 2 + (y - 1 / 2) / (1 / 2 + ε) ∈ Ioo (2 * η) (1 - 2 * η) := by
      have h1 := mul_lt_mul_of_pos_right hε4 hη
      have h2 : (y - 1 / 2) / (1 / 2 + ε) < 1 / 2 - 2 * η := by
        rw [div_lt_iff₀ hg0]
        linarith [hy.2]
      have h3 : -(1 / 2 - 2 * η) < (y - 1 / 2) / (1 / 2 + ε) := by
        rw [lt_div_iff₀ hg0]
        linarith [hy.1]
      constructor <;> linarith
    refine ⟨(1 / 2, 1 / 2 + (y - 1 / 2) / (1 / 2 + ε), t),
      ⟨⟨by linarith, by linarith⟩, ha, ht⟩, ?_⟩
    rw [(hb _ ⟨by linarith [ha.1], by linarith [ha.2]⟩ t).1]
    simp only [hg, add_sub_cancel_left, mul_div_cancel₀ _ hg0.ne']
    simp
  refine ⟨η, ⟨hη, hηδ⟩, k, hK, hdet, fun p hp => hρV ?_, fun z hz => ?_, hR'⟩
  · obtain ⟨h1, h2, h3⟩ := hp
    have h4 := hτ p.2.2 h3
    have h5 : 0 ≤ σ * (p.2.2 - η) := mul_nonneg hσ0.le (by linarith [h3.1])
    have h6 : σ * (p.2.2 - η) ≤ σ * (1 - 2 * η) :=
      mul_le_mul_of_nonneg_left (by linarith [h3.2]) hσ0.le
    have h7 := hGle (τ p.2.2) ⟨by linarith, by linarith⟩
    have h01 : Icc η (1 - η) ⊆ Icc 0 1 := Icc_subset_Icc hη.le (by linarith)
    rw [show k p = _ from hval p.1 h1 p.2.1 h2 p.2.2 h3]
    refine ⟨half_add_mul_mem_Icc hε.le (by linarith) (h01 h1), ?_, by simp only; linarith,
      by simp only; linarith⟩
    have h8 := half_add_mul_mem_Icc (hG1 (τ p.2.2)).1.le (d := 1 / 4 + ρ₁) (by linarith) (h01 h2)
    exact ⟨by linarith [h8.1], by linarith [h8.2]⟩
  · have hX' := mem_bentLines_iff (X := X) (L := L) (S := Icc 0 (2 * η)) (I := Icc 0 h₀)
      k.injective hdet hη hb (fun a ha => ⟨by linarith [(hX a ha).1], by linarith [(hX a ha).2]⟩)
      (fun u => (hL u).1) hLG (fun t ht => ?_) (fun u hu => ?_) hz
    have hY' := mem_bentLines_iff (X := Y) (L := L) (S := Icc (1 - 2 * η) 1) (I := Icc h₁ 1)
      k.injective hdet hη hb (fun a ha => ⟨by linarith [(hY a ha).1], by linarith [(hY a ha).2]⟩)
      (fun u => (hL u).1) hLG (fun t ht => ?_) (fun u hu => ?_) hz
    · constructor
      · rintro ((h | h) | h)
        · exact ⟨false, (mem_cylinder_iff (by linarith) false).2 (hX'.1 h)⟩
        · obtain ⟨q, hq, hqz⟩ := hR' (hM _ h)
          exact absurd (k.injective hqz ▸ hq) hz
        · exact ⟨true, (mem_cylinder_iff (by linarith) true).2 (hY'.1 h)⟩
      · rintro ⟨_ | _, h⟩
        · exact .inl (.inl (hX'.2 ((mem_cylinder_iff (by linarith) false).1 h)))
        · exact .inr (hY'.2 ((mem_cylinder_iff (by linarith) true).1 h))
    · have h1 : h₁ + r < τ t := hτr.trans_le (hmono.monotone ht.1)
      refine ⟨⟨by linarith, hτ1 ▸ hmono.monotone ht.2⟩, ?_⟩
      filter_upwards [Ioi_mem_nhds h1] with u hu using hGL u (.inr (le_of_lt hu))
    · obtain ⟨t, ht, rfl⟩ := intermediate_value_Ioc (by linarith : 2 * η ≤ 1) hcont.continuousOn
        (⟨by linarith [hu.1], by rw [hτ1]; exact hu.2⟩ : u ∈ Ioc (τ (2 * η)) (τ 1))
      rcases lt_or_ge t (1 - 2 * η) with h | h
      · exact ⟨t, .inr ⟨ht.1, h⟩, rfl⟩
      · exact ⟨t, .inl ⟨h, ht.2⟩, rfl⟩
    · have h1 : τ t < h₀ - r := (hmono.monotone ht.2).trans_lt hτl
      refine ⟨⟨hτ0 ▸ hmono.monotone ht.1, by linarith⟩, ?_⟩
      filter_upwards [Iio_mem_nhds h1] with u hu using hGL u (.inl (le_of_lt hu))
    · obtain ⟨t, ht, rfl⟩ := intermediate_value_Ico (by linarith : 0 ≤ 1 - 2 * η)
        hcont.continuousOn
        (⟨by rw [hτ0]; exact hu.1, by linarith [hu.2]⟩ : u ∈ Ico (τ 0) (τ (1 - 2 * η)))
      rcases lt_or_ge (2 * η) t with h | h
      · exact ⟨t, .inr ⟨h, ht.2⟩, rfl⟩
      · exact ⟨t, .inl ⟨ht.1, h⟩, rfl⟩

/-- A coupon between vertical ribbons is compressible. -/
theorem isCompressible_coupon (X Y : FreeMonoidalCategory (C × Bool)) (f : obj X ⟶ obj Y) :
    ((RibbonDiagramB.id X).comp ((coupon X Y f).comp (RibbonDiagramB.id Y))).IsCompressible := by
  intro V hV hV1 hV2 δ hδ
  have hR : midRectangle (7 / 12) (2 / 3) ⊆ V := by
    intro p hp
    obtain ⟨h1, h2, h3⟩ := mem_midRectangle_iff.1 hp
    have h := hV2 _ (by
      rw [figure_comp_snd, figure_comp_snd, figure_coupon_snd]
      exact .inr ⟨_, .inl ⟨_, rfl, rfl⟩, rfl⟩) ⟨(2 * p.2.1 - 1 / 2, 12 * p.2.2 - 7),
        ⟨by linarith [h2.1], by linarith [h2.2]⟩, ⟨by linarith [h3.1], by linarith [h3.2]⟩⟩
    convert h using 1
    simp only [Function.comp_apply, Set.domRestrict_apply, square, squeeze, level, if_true,
      Bool.false_eq_true, if_false]
    refine Prod.ext h1 (Prod.ext ?_ ?_) <;> simp only <;> ring
  obtain ⟨η, hη, k, hK, hdet, hkV, hfig, hR'⟩ := exists_pressedLines X Y (h₀ := 7 / 12)
    (h₁ := 2 / 3) (ρ := 1 / 36) (c := 1 / 4) (by norm_num) (by norm_num) (by norm_num) hδ
    (L := fun u => couponWidth (4 * u - 2))
    (contDiff_couponWidth.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))
    (fun u => couponWidth_mem _)
    (fun u hu => couponWidth_of_inner (by linarith [hu.1]) (by linarith [hu.2]))
    (fun u hu => couponWidth_of_outer (hu.imp (fun h => by linarith) fun h => by linarith)) hV hR
    (M := ∅) (fun z hz => absurd hz (notMem_empty z))
  refine ⟨η, hη, k, hK, hdet, hkV, fun z _ hz => ?_, fun w hw q => hR' ?_⟩
  · rw [figure_coupon_between]
    exact hfig z hz
  · rw [figure_comp_snd, figure_comp_snd, figure_coupon_snd, figure_id_snd, figure_id_snd] at hw
    simp only [image_empty, empty_union, union_empty, image_singleton, mem_singleton_iff] at hw
    subst hw
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := q.2
    refine mem_midRectangle_iff.2 ⟨rfl, ?_⟩
    simp only [Function.comp_apply, Set.domRestrict_apply, square, squeeze, level, if_true,
      Bool.false_eq_true, if_false, mem_Icc]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- A map that fixes the framed points of a set carries no other framed point into it. -/
theorem mem_iff_of_fixes {N : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hN : Function.Injective N)
    (hdet : ∀ x, 0 < det3 (fderiv ℝ N x (1, 0, 0)) (fderiv ℝ N x (0, 1, 0))
      (fderiv ℝ N x (0, 0, 1)))
    {S : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C)}
    (h : ∀ z ∈ S, N z.1 = z.1 ∧ fderiv ℝ N z.1 z.2.1 = z.2.1 ∧ fderiv ℝ N z.1 z.2.2.1 = z.2.2.1)
    (z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :
    (N z.1, fderiv ℝ N z.1 z.2.1, fderiv ℝ N z.1 z.2.2.1, z.2.2.2) ∈ S ↔ z ∈ S := by
  constructor
  · intro hz
    obtain ⟨h1, h2, h3⟩ := h _ hz
    have e1 : N z.1 = z.1 := hN h1
    simp only [e1] at h2 h3
    have e2 := injective_of_det3_pos _ (hdet _) h2
    have e3 := injective_of_det3_pos _ (hdet _) h3
    rwa [e1, e2, e3] at hz
  · intro hz
    obtain ⟨h1, h2, h3⟩ := h z hz
    rwa [h1, h2, h3]

/-- Two coupons joined by one ribbon are compressible. -/
theorem isCompressible_coupons (X Y : FreeMonoidalCategory (C × Bool)) (a : C × Bool)
    (f : obj X ⟶ obj (.of a)) (g : obj (.of a) ⟶ obj Y) :
    ((coupon X (.of a) f).comp
      ((RibbonDiagramB.id (.of a)).comp (coupon (.of a) Y g))).IsCompressible := by
  intro V hV hV1 hV2 δ hδ
  set E := (coupon X (.of a) f).comp ((RibbonDiagramB.id (.of a)).comp (coupon (.of a) Y g)) with hE
  have hfig := figure_coupons_fst X Y a f g
  have hE2 : E.figure.2 = {(squeeze false ∘ unitSquare.domRestrict square,
        Arrow.mk ((rowIso X).hom ≫ f ≫ (rowIso (.of a)).inv)),
      (squeeze true ∘ squeeze true ∘ unitSquare.domRestrict square,
        Arrow.mk ((rowIso (.of a)).hom ≫ g ≫ (rowIso Y).inv))} := by
    rw [hE, figure_comp_snd, figure_comp_snd, figure_coupon_snd, figure_coupon_snd, figure_id_snd]
    simp only [image_empty, empty_union, image_singleton]
    rfl
  have hsq : ∀ w ∈ E.figure.2, ∀ q, w.1 q ∈ midRectangle (1 / 6) (1 / 3) ∪
      midRectangle (5 / 6) (11 / 12) := by
    rw [hE2]
    rintro w (rfl | rfl) ⟨q, ⟨h1, h2⟩, h3, h4⟩
    · refine .inl (mem_midRectangle_iff.2 ⟨rfl, ?_⟩)
      simp only [Function.comp_apply, Set.domRestrict_apply, square, squeeze, level,
        Bool.false_eq_true, if_false, mem_Icc]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
    · refine .inr (mem_midRectangle_iff.2 ⟨rfl, ?_⟩)
      simp only [Function.comp_apply, Set.domRestrict_apply, square, squeeze, level, if_true,
        mem_Icc]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  have hl : midRectangle (1 / 6) (1 / 3) ⊆ V := by
    intro p hp
    obtain ⟨h1, h2, h3⟩ := mem_midRectangle_iff.1 hp
    have h := hV2 _ (by rw [hE2]; exact .inl rfl) ⟨(2 * p.2.1 - 1 / 2, 6 * p.2.2 - 1),
        ⟨by linarith [h2.1], by linarith [h2.2]⟩, ⟨by linarith [h3.1], by linarith [h3.2]⟩⟩
    convert h using 1
    simp only [Function.comp_apply, Set.domRestrict_apply, square, squeeze, level,
      Bool.false_eq_true, if_false]
    refine Prod.ext h1 (Prod.ext ?_ ?_) <;> simp only <;> ring
  have hu : midRectangle (5 / 6) (11 / 12) ⊆ V := by
    intro p hp
    obtain ⟨h1, h2, h3⟩ := mem_midRectangle_iff.1 hp
    have h := hV2 _ (by rw [hE2]; exact .inr rfl) ⟨(2 * p.2.1 - 1 / 2, 12 * p.2.2 - 10),
        ⟨by linarith [h2.1], by linarith [h2.2]⟩, ⟨by linarith [h3.1], by linarith [h3.2]⟩⟩
    convert h using 1
    simp only [Function.comp_apply, Set.domRestrict_apply, square, squeeze, level, if_true]
    refine Prod.ext h1 (Prod.ext ?_ ?_) <;> simp only <;> ring
  have hm : ∀ u ∈ Icc (1 / 3 : ℝ) (5 / 6), ((1 / 2, 1 / 2, u) : ℝ × ℝ × ℝ) ∈ V := fun u hu => by
    have h : (((1 / 2, 1 / 2, u) : ℝ × ℝ × ℝ),
        (1 * outward a.2) • ((0, deriv (fun _ : ℝ => (1 / 2 : ℝ)) u, 1) : ℝ × ℝ × ℝ),
        (1 : ℝ) • ((1, 0, 0) : ℝ × ℝ × ℝ) +
          (0 : ℝ) • ((0, deriv (fun _ : ℝ => (1 / 2 : ℝ)) u, 1) : ℝ × ℝ × ℝ), a.1) ∈
        E.figure.1 := by
      rw [hfig]
      exact .inl (.inr ⟨_, rfl, u, hu, 1, one_pos, 1, one_pos, 0, rfl⟩)
    exact hV1 _ h
  obtain ⟨N, ⟨K, hKc, hK, hKN⟩, hNdet, hNV, hNid, hNm⟩ := exists_pinch (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hV hl hu hm
  obtain ⟨η, hη, k, ⟨K', hKc', hK', hKk⟩, hdet, hkV, hk, hR⟩ := exists_pressedLines X Y
    (h₀ := 1 / 6) (h₁ := 11 / 12) (ρ := 1 / 36) (c := 1 / 36) (by norm_num) (by norm_num)
    (by norm_num) hδ contDiff_couponsWidth couponsWidth_mem
    (fun u hu => couponsWidth_of_inner (by linarith [hu.1]) (by linarith [hu.2]))
    (fun u hu => couponsWidth_of_outer hu) (hV.preimage N.continuous) hNV
    (M := rowLines (.of a) (fun a _ => a) (Icc (1 / 3) (5 / 6))) (by
      rintro _ ⟨_, rfl, u, hu, x, -, y, -, c, rfl⟩
      exact mem_midRectangle_iff.2 ⟨rfl, ⟨by norm_num, by norm_num⟩, by linarith [hu.1],
        by linarith [hu.2]⟩)
  have hNd : ∀ p, DifferentiableAt ℝ N p := fun p =>
    (N.contMDiff.contDiff.differentiable (by simp)) p
  have hkd : ∀ p, DifferentiableAt ℝ k p := fun p =>
    (k.contMDiff.contDiff.differentiable (by simp)) p
  have hcomp : ∀ p v, fderiv ℝ (k.trans N) p v = fderiv ℝ N (k p) (fderiv ℝ k p v) := fun p v => by
    rw [Diffeomorph.coe_trans, fderiv_comp p (hNd _) (hkd p)]
    rfl
  refine ⟨η, hη, k.trans N, ⟨K ∪ K', hKc.union hKc', union_subset hK hK', fun x hx => ?_⟩,
    fun x => ?_, hkV, fun z _ hz => ?_, fun w hw q => ?_⟩
  · rw [Diffeomorph.coe_trans, Function.comp_apply, hKk x fun h => hx (.inr h),
      hKN x fun h => hx (.inl h)]
  · rw [hcomp, hcomp, hcomp, det3_map]
    exact mul_pos (hNdet _) (hdet x)
  · rw [hcomp, hcomp, Diffeomorph.coe_trans, Function.comp_apply]
    refine (mem_iff_of_fixes (N := N) N.injective hNdet (fun z hz => ?_) (k z.1, _, _, _)).trans
      (by rw [hfig]; exact hk z hz)
    rw [hfig] at hz
    have hid : z.1.2.2 ≤ 1 / 3 ∨ 5 / 6 ≤ z.1.2.2 → N z.1 = z.1 ∧
        fderiv ℝ N z.1 = ContinuousLinearMap.id ℝ _ := fun h =>
      ⟨(hNid z.1 h).self_of_nhds, by rw [(hNid z.1 h).fderiv_eq, fderiv_id]⟩
    rcases hz with (⟨b, -, u, hu, x, -, y, -, c, rfl⟩ | ⟨_, rfl, u, hu, x, -, y, -, c, rfl⟩) |
      ⟨b, -, u, hu, x, -, y, -, c, rfl⟩
    · obtain ⟨h1, h2⟩ := hid (.inl (by simp only; linarith [hu.2]))
      exact ⟨h1, by rw [h2]; rfl, by rw [h2]; rfl⟩
    · have hv : ∀ v : ℝ × ℝ × ℝ, v.2.1 = 0 → fderiv ℝ N (1 / 2, 1 / 2, u) v = v := fun v hv => by
        have h1 : HasDerivAt (fun t : ℝ => ((1 / 2, 1 / 2, u) : ℝ × ℝ × ℝ) + t • v) v 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add
            ((1 / 2, 1 / 2, u) : ℝ × ℝ × ℝ)
        have h2 : HasDerivAt (fun t : ℝ => N (((1 / 2, 1 / 2, u) : ℝ × ℝ × ℝ) + t • v))
            (fderiv ℝ N (1 / 2, 1 / 2, u) v) 0 := by
          have h3 : HasFDerivAt N (fderiv ℝ N (1 / 2, 1 / 2, u))
              (((1 / 2, 1 / 2, u) : ℝ × ℝ × ℝ) + (0 : ℝ) • v) := by
            rw [zero_smul, add_zero]
            exact (hNd _).hasFDerivAt
          exact h3.comp_hasDerivAt (0 : ℝ) h1
        have h5 : (fun t : ℝ => N (((1 / 2, 1 / 2, u) : ℝ × ℝ × ℝ) + t • v)) =
            fun t : ℝ => ((1 / 2, 1 / 2, u) : ℝ × ℝ × ℝ) + t • v := funext fun t => by
          have h6 : ((1 / 2, 1 / 2, u) : ℝ × ℝ × ℝ) + t • v =
              (1 / 2 + t * v.1, 1 / 2, u + t * v.2.2) := by
            ext <;> simp [hv]
          rw [h6, hNm]
        exact h2.unique (h5 ▸ h1)
      exact ⟨hNm _ _, hv _ (by simp), hv _ (by simp)⟩
    · obtain ⟨h1, h2⟩ := hid (.inr (by simp only; linarith [hu.1]))
      exact ⟨h1, by rw [h2]; rfl, by rw [h2]; rfl⟩
  · obtain ⟨p, hp, hpw⟩ := hR (show w.1 q ∈ midRectangle (1 / 6) (11 / 12) by
      rcases hsq w hw q with h | h <;> obtain ⟨h1, h2, h3⟩ := mem_midRectangle_iff.1 h
      · exact mem_midRectangle_iff.2 ⟨h1, h2, h3.1, by linarith [h3.2]⟩
      · exact mem_midRectangle_iff.2 ⟨h1, h2, by linarith [h3.1], h3.2⟩)
    refine ⟨p, hp, ?_⟩
    rw [Diffeomorph.coe_trans, Function.comp_apply, hpw]
    refine (hNid (w.1 q) ?_).self_of_nhds
    rcases hsq w hw q with h | h
    · exact .inl (mem_midRectangle_iff.1 h).2.2.2
    · exact .inr (mem_midRectangle_iff.1 h).2.2.1

end RibbonDiagramB

end
