/-
A picture prepared along lines across the annuli.
-/
import Canon.Bridge.Proofs.Sutured.GoodSurface.Decomposition.FreePoints
import Canon.Bridge.Proofs.Sutured.GoodSurface.Decomposition.Straighten

/-!
# Pictures along lines

On a strip of lines each line crosses, upwards, a copy, a segment of length `L` and a copy; the
annulus is what `[top - 2, top]` leaves of the segment, below it is `R₋`, above it `R₊`.  A picture
is prepared there by freeing the ends of the annulus from the band over `|u| ≤ 1` and straightening
the band at the corners that have one over `|u| ≤ 2`.

## Main definitions

* `Sutured.GoodSurface.Lines`: the strips of lines.
* `Sutured.GoodSurface.Lines.corner`: the coordinates about either end of the segment.

## Main results

* `Sutured.GoodSurface.Lines.exists_prepared`
-/

open Set Function Topology Filter

noncomputable section

namespace Sutured.GoodSurface

/-- The top of what the segment `[0, L]` has of the part below the annulus with top `α`. -/
def lowerEnd (L α : ℝ) : ℝ :=
  max 0 (min L (α - 2))

/-- The bottom of what the segment `[0, L]` has of the part above the annulus with top `α`. -/
def upperEnd (L α : ℝ) : ℝ :=
  max 0 (min L α)

theorem lowerEnd_lt_upperEnd {L α : ℝ} (hL : 0 < L) (h₀ : 0 < α) (h₂ : α < L + 2) :
    lowerEnd L α < upperEnd L α := by
  refine max_lt ((lt_min hL h₀).trans_le (le_max_right _ _)) ?_
  exact (lt_min ((min_le_right _ _).trans_lt (by linarith))
    ((min_le_right _ _).trans_lt (by linarith))).trans_le (le_max_right _ _)

/-- The segment beyond both ends is a curve point at a corner. -/
theorem eq_of_upperEnd_le_lowerEnd {L α s : ℝ} (hL : 0 < L) (h₁ : upperEnd L α ≤ s)
    (h₂ : s ≤ lowerEnd L α) : (s = 0 ∧ α ≤ 0) ∨ (s = L ∧ L + 2 ≤ α) := by
  rcases le_or_gt α 0 with h | h
  · refine Or.inl ⟨?_, h⟩
    have e₁ : upperEnd L α = 0 := max_eq_left ((min_le_right _ _).trans h)
    have e₂ : lowerEnd L α = 0 := max_eq_left ((min_le_right _ _).trans (by linarith))
    linarith
  rcases le_or_gt (L + 2) α with h' | h'
  · refine Or.inr ⟨?_, h'⟩
    have e₁ : upperEnd L α = L := by rw [upperEnd, min_eq_left (by linarith), max_eq_right hL.le]
    have e₂ : lowerEnd L α = L := by rw [lowerEnd, min_eq_left (by linarith), max_eq_right hL.le]
    linarith
  exact absurd (h₁.trans h₂) (lowerEnd_lt_upperEnd hL h h').not_ge

/-- A horizontal stretch of a short interval over a segment of heights, keeping heights. -/
theorem exists_widen {δ L : ℝ} (hδ : 0 < δ) :
    ∃ (r : ℝ × ℝ ≃ₜ ℝ × ℝ) (C : Set (ℝ × ℝ)), IsCompact C ∧ (∀ x ∉ C, r x = x) ∧
      (∀ x, (r x).2 = x.2) ∧ ∀ s ∈ Icc 0 L, ∀ u, |u| ≤ 1 → ∃ u₀, |u₀| ≤ δ ∧ r (u₀, s) = (u, s) := by
  let w : ℝ → ℝ := fun s => max 0 (min 1 (min (1 + s) (1 + L - s)))
  have hwc : Continuous w := continuous_const.max (continuous_const.min
    ((continuous_const.add continuous_id).min (continuous_const.sub continuous_id)))
  have hw01 : ∀ s, 0 ≤ w s ∧ w s ≤ 1 := fun s =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  set m := max δ 1
  have hm : δ ≤ m ∧ 1 ≤ m := ⟨le_max_left _ _, le_max_right _ _⟩
  let b : ℝ → ℝ := fun s => δ + w s * (m - δ)
  have hb : ∀ s, δ ≤ b s ∧ b s ≤ m := fun s =>
    ⟨le_add_of_nonneg_right (mul_nonneg (hw01 s).1 (by linarith [hm.1])), by
      nlinarith [hw01 s, hm.1]⟩
  have hbc : Continuous b := continuous_const.add (hwc.mul continuous_const)
  obtain ⟨Φ, hout, hfst, -, hΦ⟩ := exists_lineMove (a := fun _ => -δ) (b := fun _ => δ)
    (a' := fun s => -b s) (b' := b) continuous_const continuous_const hbc.neg hbc
    (fun _ => by linarith) (fun s => by linarith [hb s]) (I := Icc (-1) (L + 1)) (R := m + 1)
    (fun s => ⟨by linarith [hm.1], by linarith [hm.1], by linarith [hb s], by linarith [hb s]⟩)
    (fun s hs => by
      have h : w s = 0 := max_eq_left <| (min_le_right _ _).trans <| by
        by_contra h
        have h := not_le.1 h
        rw [lt_min_iff] at h
        exact hs ⟨by linarith, by linarith⟩
      simp [b, h])
  let σ : ℝ × ℝ ≃ₜ ℝ × ℝ := Homeomorph.prodComm ℝ ℝ
  refine ⟨(σ.trans Φ).trans σ, Icc (-(m + 1)) (m + 1) ×ˢ Icc (-1) (L + 1),
    isCompact_Icc.prod isCompact_Icc, fun x hx => ?_, fun x => ?_, fun s hs u hu => ?_⟩
  · have h := hout x.swap fun h' => hx ⟨h'.2, h'.1⟩
    simp [σ, h]
  · simp [σ, hfst]
  have hbs : b s = m := by
    have : w s = 1 := by
      simp only [w, min_eq_left (le_min (by linarith [hs.1]) (by linarith [hs.2]) :
        (1 : ℝ) ≤ min (1 + s) (1 + L - s)), max_eq_right zero_le_one]
    simp [b, this]
  refine ⟨u * δ / m, ?_, ?_⟩
  · rw [abs_div, abs_mul, abs_of_pos hδ, abs_of_pos (by linarith : 0 < m),
      div_le_iff₀ (by linarith)]
    nlinarith [hm.2]
  · have hmem : u * δ / m ∈ Icc (-δ) δ := by
      rw [mem_Icc, le_div_iff₀ (by linarith), div_le_iff₀ (by linarith)]
      constructor <;> nlinarith [abs_le.1 hu, hm.2]
    have h := (hΦ s).2.2 _ hmem
    rw [hbs] at h
    simp only [Homeomorph.trans_apply, σ, Homeomorph.coe_prodComm, Prod.swap_prod_mk, h, Prod.mk.injEq,
      and_true]
    have hm0 : m ≠ 0 := by linarith [hm.2]
    field_simp
    ring

variable {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]

/-- Strips of lines across the annuli of a picture. -/
structure Lines (p : Picture X E) (J : Type) where
  /-- The coordinates: position and height. -/
  chart : J → ℝ × ℝ → X
  /-- The length of the segment. -/
  length : J → ℝ
  /-- The top of the annulus. -/
  top : J → ℝ
  isOpenEmbedding : ∀ j, IsOpenEmbedding (chart j)
  disjoint : Pairwise fun i j => Disjoint (range (chart i)) (range (chart j))
  length_pos : ∀ j, 0 < length j
  top_ne_zero : ∀ j, top j ≠ 0
  top_ne_length : ∀ j, top j ≠ length j + 2
  mem_annuli_iff : ∀ j q, chart j q ∈ p.annuli ↔
    q.2 ∈ Icc 0 (length j) ∧ q.2 ∈ Icc (top j - 2) (top j)
  mem_plus_iff : ∀ j q, chart j q ∈ p.part 1 ↔ upperEnd (length j) (top j) ≤ q.2
  mem_minus_iff : ∀ j q, chart j q ∈ p.part (-1) ↔ q.2 ≤ lowerEnd (length j) (top j)

namespace Lines

variable {p : Picture X E} {J : Type} (Λ : Lines p J)

theorem mem_part_congr (σ : ℤˣ) (j : J) {q q' : ℝ × ℝ} (h : q.2 = q'.2) :
    Λ.chart j q ∈ p.part σ ↔ Λ.chart j q' ∈ p.part σ := by
  rcases Int.units_eq_one_or σ with rfl | rfl
  · rw [Λ.mem_plus_iff, Λ.mem_plus_iff, h]
  · rw [Λ.mem_minus_iff, Λ.mem_minus_iff, h]

theorem mem_curves_iff (j : J) (q : ℝ × ℝ) : Λ.chart j q ∈ p.curves ↔
    upperEnd (Λ.length j) (Λ.top j) ≤ q.2 ∧ q.2 ≤ lowerEnd (Λ.length j) (Λ.top j) :=
  and_congr (Λ.mem_plus_iff j q) (Λ.mem_minus_iff j q)

/-- The reflection of a strip that exchanges the ends of the segment, or none. -/
def flip (j : J) (b : Bool) : ℝ × ℝ ≃ₜ ℝ × ℝ :=
  (Homeomorph.refl ℝ).prodCongr
    (if b then (Homeomorph.neg ℝ).trans (Homeomorph.addLeft (Λ.length j)) else Homeomorph.refl ℝ)

theorem flip_apply (j : J) (b : Bool) (q : ℝ × ℝ) :
    Λ.flip j b q = (q.1, if b then Λ.length j - q.2 else q.2) := by
  cases b <;> refine Prod.ext ?_ ?_ <;> simp [flip, sub_eq_add_neg]

/-- The coordinates about an end of the segment. -/
def corner (j : J) (b : Bool) : ℝ × ℝ → X :=
  Λ.chart j ∘ Λ.flip j b

theorem isOpenEmbedding_corner (j : J) (b : Bool) : IsOpenEmbedding (Λ.corner j b) :=
  (Λ.isOpenEmbedding j).comp (Λ.flip j b).isOpenEmbedding

/-- The top of the annulus seen from an end of the segment. -/
def cornerTop (j : J) (b : Bool) : ℝ :=
  if b then Λ.length j + 2 - Λ.top j else Λ.top j

theorem corner_mem_annuli_iff (j : J) (b : Bool) (q : ℝ × ℝ) : Λ.corner j b q ∈ p.annuli ↔
    q.2 ∈ Icc 0 (Λ.length j) ∧ q.2 ∈ Icc (Λ.cornerTop j b - 2) (Λ.cornerTop j b) := by
  rw [corner, comp_apply, Λ.mem_annuli_iff, Λ.flip_apply]
  cases b
  · rfl
  · simp only [cornerTop, if_true, mem_Icc]
    constructor <;> rintro ⟨⟨a, b⟩, c, d⟩ <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- Next to a corner with a band the curves are the axis and there is no annulus. -/
theorem near_banded {j : J} {b : Bool} (h : Λ.cornerTop j b < 0) {q : ℝ × ℝ}
    (hq : |q.2| < Λ.length j) :
    (Λ.corner j b q ∈ p.curves ↔ q.2 = 0) ∧ Λ.corner j b q ∉ p.annuli := by
  refine ⟨?_, fun hA => ?_⟩
  · rw [corner, comp_apply, Λ.mem_curves_iff, Λ.flip_apply]
    have hL := Λ.length_pos j
    obtain ⟨h₁, h₂⟩ := abs_lt.1 hq
    cases b
    · simp only [cornerTop, Bool.false_eq_true, if_false] at h ⊢
      rw [upperEnd, lowerEnd, max_eq_left ((min_le_right _ _).trans h.le),
        max_eq_left ((min_le_right _ _).trans (by linarith : Λ.top j - 2 ≤ 0))]
      exact ⟨fun e => le_antisymm e.2 e.1, fun e => ⟨e.ge, e.le⟩⟩
    · simp only [cornerTop, if_true] at h ⊢
      rw [upperEnd, lowerEnd, min_eq_left (by linarith), min_eq_left (by linarith),
        max_eq_right hL.le]
      constructor
      · intro e; linarith [e.1, e.2]
      · intro e; rw [e, sub_zero]; exact ⟨le_rfl, le_rfl⟩
  · obtain ⟨⟨h1, -⟩, -, h4⟩ := (Λ.corner_mem_annuli_iff j b q).1 hA
    linarith

theorem corner_axis_mem {j : J} {b : Bool} (h : Λ.cornerTop j b < 0) (u : ℝ) :
    Λ.corner j b (u, 0) ∈ p.curves :=
  (Λ.near_banded h (q := (u, 0)) (by simpa using Λ.length_pos j)).1.2 rfl

/-- Distinct banded corners have distinct axes. -/
theorem corner_axis_injective {j j' : J} {b b' : Bool} (h : Λ.cornerTop j b < 0)
    (h' : Λ.cornerTop j' b' < 0) {u u' : ℝ} (he : Λ.corner j b (u, 0) = Λ.corner j' b' (u', 0)) :
    j = j' ∧ b = b' ∧ u = u' := by
  obtain rfl : j = j' := by
    by_contra hne
    exact disjoint_left.1 (Λ.disjoint hne) (mem_range_self (Λ.flip j b (u, 0))) ⟨_, he.symm⟩
  have hb : b = b' := by
    have hL := Λ.length_pos j
    cases b <;> cases b' <;> simp [cornerTop] at h h' ⊢ <;> linarith
  subst hb
  exact ⟨rfl, rfl, congrArg Prod.fst ((Λ.isOpenEmbedding_corner j b).injective he)⟩

/-- The ends of an annulus that is met. -/
def ends : Set X :=
  {x | ∃ j, 0 < Λ.top j ∧ Λ.top j < Λ.length j + 2 ∧
    (x = Λ.chart j (0, lowerEnd (Λ.length j) (Λ.top j)) ∨
      x = Λ.chart j (0, upperEnd (Λ.length j) (Λ.top j)))}

variable [CompactSpace X] [T2Space X] [Finite J]

theorem exists_expanded (hM : p.HasModels) (hfin : (p.annuli ∩ p.curves).Finite) :
    ∃ ψ, p.Keeps ψ ∧ ∀ j, 0 < Λ.top j → Λ.top j < Λ.length j + 2 → ∀ u, |u| ≤ 1 →
      Λ.chart j (u, lowerEnd (Λ.length j) (Λ.top j)) ∉ range (ψ ∘ p.band) ∧
        Λ.chart j (u, upperEnd (Λ.length j) (Λ.top j)) ∉ range (ψ ∘ p.band) := by
  classical
  cases nonempty_fintype J
  have hends : ∀ j, 0 < Λ.top j → Λ.top j < Λ.length j + 2 →
      ∀ s, s = lowerEnd (Λ.length j) (Λ.top j) ∨ s = upperEnd (Λ.length j) (Λ.top j) → ∀ u,
        Λ.chart j (u, s) ∈ p.annuli ∧ Λ.chart j (u, s) ∉ p.curves ∧
          ∃ σ, Λ.chart j (u, s) ∈ p.part σ := by
    intro j h₀ h₂ s hs u
    have hlt := lowerEnd_lt_upperEnd (Λ.length_pos j) h₀ h₂
    have hL := Λ.length_pos j
    refine ⟨(Λ.mem_annuli_iff j _).2 ?_, fun h => ?_, ?_⟩
    · rcases hs with rfl | rfl
      · refine ⟨⟨le_max_left _ _, max_le hL.le (min_le_left _ _)⟩, ?_, max_le h₀.le
          ((min_le_right _ _).trans (by linarith))⟩
        exact (le_min (by linarith) le_rfl).trans (le_max_right _ _)
      · refine ⟨⟨le_max_left _ _, max_le hL.le (min_le_left _ _)⟩, ?_, max_le h₀.le (min_le_right _ _)⟩
        exact (le_min (by linarith) (by linarith)).trans (le_max_right _ _)
    · have := (Λ.mem_curves_iff j _).1 h
      linarith [this.1, this.2]
    · rcases hs with rfl | rfl
      exacts [⟨-1, (Λ.mem_minus_iff j _).2 le_rfl⟩, ⟨1, (Λ.mem_plus_iff j _).2 le_rfl⟩]
  have hfe : Λ.ends.Finite := by
    refine ((finite_range fun j => Λ.chart j (0, lowerEnd (Λ.length j) (Λ.top j))).union
      (finite_range fun j => Λ.chart j (0, upperEnd (Λ.length j) (Λ.top j)))).subset ?_
    rintro x ⟨j, -, -, rfl | rfl⟩
    exacts [Or.inl ⟨j, rfl⟩, Or.inr ⟨j, rfl⟩]
  obtain ⟨ψ₁, hψ₁, -, hfree⟩ := p.exists_free hM hfin (W := ∅) isClosed_empty (by simp) hfe
    (by
      rintro x ⟨j, h₀, h₂, rfl | rfl⟩
      exacts [hends j h₀ h₂ _ (Or.inl rfl) 0, hends j h₀ h₂ _ (Or.inr rfl) 0])
  suffices ∀ S : Finset J, ∃ φ, p.Keeps φ ∧ (∀ j ∉ S, ∀ q, φ (Λ.chart j q) = Λ.chart j q) ∧
      ∀ j ∈ S, 0 < Λ.top j → Λ.top j < Λ.length j + 2 → ∀ u, |u| ≤ 1 →
        Λ.chart j (u, lowerEnd (Λ.length j) (Λ.top j)) ∉ range (φ ∘ ψ₁ ∘ p.band) ∧
          Λ.chart j (u, upperEnd (Λ.length j) (Λ.top j)) ∉ range (φ ∘ ψ₁ ∘ p.band) by
    obtain ⟨φ, hφ, -, hφe⟩ := this Finset.univ
    exact ⟨ψ₁.trans φ, hψ₁.trans hφ, fun j => hφe j (Finset.mem_univ j)⟩
  intro S
  induction S using Finset.induction with
  | empty => exact ⟨Homeomorph.refl X, p.keeps_refl, fun _ _ _ => rfl, by simp⟩
  | @insert j S hjS ih =>
    obtain ⟨φ, hφ, hφo, hφe⟩ := ih
    by_cases hmet : 0 < Λ.top j ∧ Λ.top j < Λ.length j + 2
    swap
    · exact ⟨φ, hφ, fun i hi => hφo i fun h => hi (Finset.mem_insert_of_mem h), fun i hi h₀ h₂ =>
        (Finset.mem_insert.1 hi).elim (fun e => absurd ⟨e ▸ h₀, e ▸ h₂⟩ hmet) fun h => hφe i h h₀ h₂⟩
    -- a short interval at both ends is free
    have hclosed : IsClosed (range (φ ∘ ψ₁ ∘ p.band)) := by
      have : CompactSpace ↥(p.part 1 ∩ p.part (-1)) :=
        isCompact_iff_compactSpace.1 p.isClosed_curves.isCompact
      exact (isCompact_range (φ.continuous.comp (ψ₁.continuous.comp
        p.isEmbedding_band.continuous))).isClosed
    have hzero : ∀ s, s = lowerEnd (Λ.length j) (Λ.top j) ∨ s = upperEnd (Λ.length j) (Λ.top j) →
        ∃ δ > 0, ∀ u, |u| ≤ δ → Λ.chart j (u, s) ∉ range (φ ∘ ψ₁ ∘ p.band) := by
      intro s hs
      have h0 : Λ.chart j (0, s) ∉ range (φ ∘ ψ₁ ∘ p.band) := by
        rintro ⟨a, ha⟩
        rw [comp_apply, ← hφo j hjS, φ.injective.eq_iff] at ha
        exact hfree _ ⟨j, hmet.1, hmet.2, hs.imp (fun e => by rw [e]) fun e => by rw [e]⟩ ⟨a, ha⟩
      obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.1 (((Λ.isOpenEmbedding j).continuous.comp
        (continuous_id.prodMk continuous_const)).continuousAt.preimage_mem_nhds
          (hclosed.isOpen_compl.mem_nhds h0))
      refine ⟨δ / 2, half_pos hδ, fun u hu => hsub ?_⟩
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
      linarith
    obtain ⟨δ₁, hδ₁, hlo⟩ := hzero _ (Or.inl rfl)
    obtain ⟨δ₂, hδ₂, hhi⟩ := hzero _ (Or.inr rfl)
    obtain ⟨r, C, hC, hout, hsnd, hwide⟩ :=
      exists_widen (L := Λ.length j) (lt_min hδ₁ hδ₂)
    have hlt := lowerEnd_lt_upperEnd (Λ.length_pos j) hmet.1 hmet.2
    obtain ⟨χ, hχ, hχin, hχfix⟩ := p.exists_keeps_chart (Λ.isOpenEmbedding j) r hC hout
      (fun q => by rw [Λ.mem_annuli_iff, Λ.mem_annuli_iff, hsnd])
      (fun σ q => Λ.mem_part_congr σ j (hsnd q))
      (fun q hq => absurd ((Λ.mem_curves_iff j q).1 hq) fun h => by linarith [h.1, h.2])
    have hχo : ∀ i ≠ j, ∀ q, χ (Λ.chart i q) = Λ.chart i q := fun i hi q => hχfix _ fun h =>
      disjoint_left.1 (Λ.disjoint hi) (mem_range_self q) (image_subset_range _ _ h)
    refine ⟨φ.trans χ, hφ.trans hχ, fun i hi q => ?_, fun i hi h₀ h₂ u hu => ?_⟩
    · show χ (φ _) = _
      rw [hφo i (fun h => hi (Finset.mem_insert_of_mem h)),
        hχo i fun h => hi (h ▸ Finset.mem_insert_self _ _)]
    rcases Finset.mem_insert.1 hi with rfl | hi
    · have hL := Λ.length_pos i
      obtain ⟨u₁, hu₁, e₁⟩ := hwide (lowerEnd (Λ.length i) (Λ.top i))
        ⟨le_max_left _ _, max_le hL.le (min_le_left _ _)⟩ u hu
      obtain ⟨u₂, hu₂, e₂⟩ := hwide (upperEnd (Λ.length i) (Λ.top i))
        ⟨le_max_left _ _, max_le hL.le (min_le_left _ _)⟩ u hu
      rw [← e₁, ← e₂, ← hχin, ← hχin]
      constructor <;> rintro ⟨a, ha⟩
      · exact hlo u₁ (hu₁.trans (min_le_left _ _)) ⟨a, χ.injective ha⟩
      · exact hhi u₂ (hu₂.trans (min_le_right _ _)) ⟨a, χ.injective ha⟩
    · obtain ⟨h1, h2⟩ := hφe i hi h₀ h₂ u hu
      have hne : i ≠ j := fun h => hjS (h ▸ hi)
      constructor <;> rintro ⟨a, ha⟩
      exacts [h1 ⟨a, χ.injective (ha.trans (hχo i hne _).symm)⟩,
        h2 ⟨a, χ.injective (ha.trans (hχo i hne _).symm)⟩]

/-- **Prepared pictures.**  The ends of the annulus are free of the band over `|u| ≤ 1` and the
band is straight at the corners that have one over `|u| ≤ 2`. -/
theorem exists_prepared (hM : p.HasModels) (hfin : (p.annuli ∩ p.curves).Finite)
    (hX : ∀ f : ℝ × ℝ → X, Continuous f → Injective f → IsOpenEmbedding f)
    (hchart : ∀ x : X, ∃ f : ℝ × ℝ → X, IsOpenEmbedding f ∧ f 0 = x) :
    ∃ ψ, p.Keeps ψ ∧
      (∀ j, 0 < Λ.top j → Λ.top j < Λ.length j + 2 → ∀ u, |u| ≤ 1 →
        Λ.chart j (u, lowerEnd (Λ.length j) (Λ.top j)) ∉ range (ψ ∘ p.band) ∧
          Λ.chart j (u, upperEnd (Λ.length j) (Λ.top j)) ∉ range (ψ ∘ p.band)) ∧
      ∃ κ e : J → Bool → ℝ, (∀ j b, 0 < κ j b ∧ κ j b < Λ.length j ∧ (e j b = 1 ∨ e j b = -1)) ∧
        ∀ j b, Λ.cornerTop j b < 0 → ∀ (z : ↥(p.part 1 ∩ p.part (-1))) (u : ℝ), |u| ≤ 2 →
          (z : X) = Λ.corner j b (u, 0) → ∀ t : Icc (-1 : ℝ) 1,
            ψ (p.band (z, t)) = Λ.corner j b (u, e j b * κ j b * t) := by
  classical
  cases nonempty_fintype J
  obtain ⟨ψ₁, hψ₁, hfree⟩ := Λ.exists_expanded hM hfin
  suffices ∀ S : Finset (J × Bool), ∃ φ, p.Keeps φ ∧ (∀ x ∈ p.annuli, φ x = x) ∧
      (∀ a : ↥(p.part 1 ∩ p.part (-1)) × Icc (-1 : ℝ) 1,
        (∀ c ∈ S, Λ.cornerTop c.1 c.2 < 0 →
          (a.1 : X) ∉ Λ.corner c.1 c.2 '' (univ ×ˢ {0})) → φ (ψ₁ (p.band a)) = ψ₁ (p.band a)) ∧
      ∃ κ e : J → Bool → ℝ, (∀ j b, 0 < κ j b ∧ κ j b < Λ.length j ∧ (e j b = 1 ∨ e j b = -1)) ∧
        ∀ j b, (j, b) ∈ S → Λ.cornerTop j b < 0 → ∀ (z : ↥(p.part 1 ∩ p.part (-1))) (u : ℝ),
          |u| ≤ 2 → (z : X) = Λ.corner j b (u, 0) → ∀ t : Icc (-1 : ℝ) 1,
            φ (ψ₁ (p.band (z, t))) = Λ.corner j b (u, e j b * κ j b * t) by
    obtain ⟨φ, hφ, hφA, -, κ, e, hκe, hstr⟩ := this Finset.univ
    refine ⟨ψ₁.trans φ, hψ₁.trans hφ, fun j h₀ h₂ u hu => ?_, κ, e, hκe,
      fun j b => hstr j b (Finset.mem_univ _)⟩
    obtain ⟨h1, h2⟩ := hfree j h₀ h₂ u hu
    have hA : ∀ s, s = lowerEnd (Λ.length j) (Λ.top j) ∨ s = upperEnd (Λ.length j) (Λ.top j) →
        ∀ a, Λ.chart j (u, s) ∉ range (ψ₁ ∘ p.band) → Λ.chart j (u, s) ∈ p.annuli →
          φ (ψ₁ (p.band a)) ≠ Λ.chart j (u, s) := fun s _ a hs hmem he =>
      hs ⟨a, φ.injective (he.trans (hφA _ hmem).symm)⟩
    have hL := Λ.length_pos j
    constructor <;> rintro ⟨a, ha⟩
    · refine hA _ (Or.inl rfl) a h1 ((Λ.mem_annuli_iff j _).2 ⟨⟨le_max_left _ _,
        max_le hL.le (min_le_left _ _)⟩, (le_min (by linarith) le_rfl).trans (le_max_right _ _),
        max_le h₀.le ((min_le_right _ _).trans (by linarith))⟩) ha
    · refine hA _ (Or.inr rfl) a h2 ((Λ.mem_annuli_iff j _).2 ⟨⟨le_max_left _ _,
        max_le hL.le (min_le_left _ _)⟩, (le_min (by linarith) (by linarith)).trans (le_max_right _ _),
        max_le h₀.le (min_le_right _ _)⟩) ha
  intro S
  induction S using Finset.induction with
  | empty =>
    exact ⟨Homeomorph.refl X, p.keeps_refl, fun _ _ => rfl, fun _ _ => rfl,
      fun j _ => Λ.length j / 2, fun _ _ => 1,
      fun j b => ⟨half_pos (Λ.length_pos j), half_lt_self (Λ.length_pos j), Or.inl rfl⟩,
      fun j b h => absurd h (Finset.notMem_empty _)⟩
  | @insert c S hcS ih =>
    obtain ⟨φ, hφ, hφA, hφo, κ, e, hκe, hstr⟩ := ih
    obtain ⟨j₀, b₀⟩ := c
    by_cases hc : Λ.cornerTop j₀ b₀ < 0
    swap
    · exact ⟨φ, hφ, hφA, fun a ha => hφo a fun c hc' => ha c (Finset.mem_insert_of_mem hc'), κ, e,
        hκe, fun j b hjb h => hstr j b ((Finset.mem_insert.1 hjb).resolve_left fun e' => hc (by
          cases e'; exact h)) h⟩
    let q := p.map (hψ₁.trans hφ)
    obtain ⟨κ₀, e₀, hκ₀, hκ₀', he₀, χ, hχ, hχA, hχo, hχs⟩ := q.exists_straighten
      (Λ.isOpenEmbedding_corner j₀ b₀) (Λ.length_pos j₀)
      (fun v hv => (Λ.near_banded hc hv).1) (fun v hv => (Λ.near_banded hc hv).2) hX hchart
    have hother : ∀ a : ↥(p.part 1 ∩ p.part (-1)) × Icc (-1 : ℝ) 1,
        (a.1 : X) ∉ Λ.corner j₀ b₀ '' (univ ×ˢ {0}) →
          χ (φ (ψ₁ (p.band a))) = φ (ψ₁ (p.band a)) := fun a ha =>
      hχo a fun h => ha (image_mono (prod_mono (subset_univ _) subset_rfl) h)
    refine ⟨φ.trans χ, hφ.trans ⟨hχ.isPlaneMotion, hχ.mem_annuli_iff, hχ.mem_part_iff, hχ.apply_eq⟩,
      fun x hx => ?_, fun a ha => ?_,
      fun j b => if (j, b) = (j₀, b₀) then κ₀ else κ j b,
      fun j b => if (j, b) = (j₀, b₀) then e₀ else e j b, fun j b => ?_, ?_⟩
    · show χ (φ x) = x
      rw [hφA x hx]
      exact hχA x hx
    · show χ (φ (ψ₁ (p.band a))) = ψ₁ (p.band a)
      rw [hother a (ha (j₀, b₀) (Finset.mem_insert_self _ _) hc),
        hφo a fun c hc' => ha c (Finset.mem_insert_of_mem hc')]
    · by_cases h : (j, b) = (j₀, b₀)
      · cases h
        simp only [if_true]
        exact ⟨hκ₀, hκ₀', he₀⟩
      · simp only [if_neg h]
        exact hκe j b
    · intro j b hjb hneg z u hu hz t
      show χ (φ (ψ₁ (p.band (z, t)))) = _
      by_cases h : (j, b) = (j₀, b₀)
      · cases h
        simp only [if_true]
        exact hχs z u hu hz t
      · simp only [if_neg h]
        rw [hother (z, t) ?_, hstr j b ((Finset.mem_insert.1 hjb).resolve_left h) hneg z u hu hz t]
        rintro ⟨⟨u', _⟩, ⟨-, rfl : _ = (0 : ℝ)⟩, e'⟩
        obtain ⟨rfl, rfl, -⟩ := Λ.corner_axis_injective hneg hc (hz.symm.trans e'.symm)
        exact h rfl

end Lines

end Sutured.GoodSurface
