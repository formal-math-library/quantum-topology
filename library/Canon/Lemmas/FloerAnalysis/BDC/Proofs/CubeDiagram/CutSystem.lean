/-
Bridge data from polygons which run straight through strips.
-/
import Canon.Lemmas.FloerAnalysis.BDC.CubeDiagram.CutGaps
import Canon.Lemmas.FloerAnalysis.BDC.CubeDiagram.StripCore
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.StripLayout

/-!
# Cutting paths in strips

Paths between crossings, any two meeting only at crossings, pass through the strips of the
crossings along the axes and the levels and are nowhere else in them.  Cutting them at the lower
arcs of the strips gives bridge data laid out in these strips.

## Main definitions

* `FloerAnalysis.BDC.CutSystem`: the paths with their strips.

## Main results

* `FloerAnalysis.BDC.CutSystem.exists_stripLayout`.
-/

open Set

noncomputable section

namespace FloerAnalysis.BDC

open StripModel

/-- Paths `path d` on `[0, len d]`, `d` and `flip d` being one path run both ways, which in the
strips of the crossings `X` run along the axes and the levels. -/
structure CutSystem (X Δ : Type) where
  /-- The same path run backwards. -/
  flip : Δ → Δ
  flip_flip : ∀ d, flip (flip d) = d
  flip_ne : ∀ d, flip d ≠ d
  /-- The path which leaves on a leg. -/
  dart : X × Fin 4 ≃ Δ
  /-- The diagonal of a strip. -/
  turn : X → ℤˣ
  /-- The number of levels of a strip. -/
  num : X → ℕ
  /-- The coordinates of a strip. -/
  place : X → ℂ ≃ₜ ℂ
  disjoint_strip : Pairwise fun x y =>
    Disjoint (place x '' strip (turn x) (num x)) (place y '' strip (turn y) (num y))
  /-- The length of the parameter interval of a path. -/
  len : Δ → ℝ
  len_flip : ∀ d, len (flip d) = len d
  /-- The paths. -/
  path : Δ → ℝ → ℂ
  continuous_path : ∀ d, Continuous (path d)
  path_flip : ∀ d, ∀ τ ∈ Icc 0 (len d), path (flip d) τ = path d (len d - τ)
  path_eq : ∀ d d', ∀ τ ∈ Ioo 0 (len d), ∀ τ' ∈ Icc 0 (len d'), path d τ = path d' τ' →
    d' = d ∧ τ' = τ ∨ d' = flip d ∧ τ' = len d - τ
  /-- The parameter of a path at the distance one along its leg. -/
  rate : Δ → ℝ
  rate_pos : ∀ d, 0 < rate d
  rate_le : ∀ d, 20 * rate d ≤ len d
  place_leg : ∀ x (i : Fin 4), ∀ s ∈ Icc (0 : ℝ) 10,
    place x ((s : ℂ) * Complex.I ^ (i : ℕ)) = path (dart (x, i)) (rate (dart (x, i)) * s)
  exists_level : ∀ x (j : Fin (num x)), ∃ d u κ, κ ≠ 0 ∧ ∀ t ∈ Icc (-10 : ℝ) 10,
    u + κ * t ∈ Ioo 0 (len d) ∧
      place x (linePoint (turn x) (.level j) t) = path d (u + κ * t)
  strip_drawn : ∀ x, place x ⁻¹' (⋃ d, path d '' Icc 0 (len d)) ∩ strip (turn x) (num x) ⊆
    drawn (turn x) (num x) 10

theorem exists_axis (e : ℤˣ) {n : ℕ} (i : Fin 4) (s : ℝ) : ∃ v t, |t| = |s| ∧
    linePoint e (.axis v : Line n) t = (s : ℂ) * Complex.I ^ (i : ℕ) := by
  fin_cases i
  · exact ⟨false, s, rfl, by simp [linePoint, Complex.ext_iff]⟩
  · exact ⟨true, s, rfl, by simp [linePoint, Complex.ext_iff]⟩
  · exact ⟨false, -s, abs_neg s, by simp [linePoint, pow_succ, Complex.ext_iff]⟩
  · exact ⟨true, -s, abs_neg s, by simp [linePoint, pow_succ, Complex.ext_iff]⟩

theorem isArc_segment {p q : ℂ} (h : p ≠ q) : Jordan.IsArc (segment ℝ p q) p q :=
  ⟨AffineMap.lineMap p q, AffineMap.lineMap_continuous.continuousOn,
    (AffineMap.lineMap_injective ℝ h).injOn, (segment_eq_image_lineMap ℝ p q).symm,
    AffineMap.lineMap_apply_zero _ _, AffineMap.lineMap_apply_one _ _⟩

theorem isArc_image_homeomorph (f : ℂ ≃ₜ ℂ) {A : Set ℂ} {p q : ℂ} (h : Jordan.IsArc A p q) :
    Jordan.IsArc (f '' A) (f p) (f q) := by
  obtain ⟨γ, hγ, hinj, rfl, rfl, rfl⟩ := h
  exact ⟨f ∘ γ, f.continuous.comp_continuousOn hγ, f.injective.comp_injOn hinj,
    image_comp _ _ _, rfl, rfl⟩

theorem card_lowerRole (n : ℕ) : Fintype.card (LowerRole n) = 2 * n + 6 := by
  rw [← Fintype.card_congr (proxy_equiv% (LowerRole n))]
  simp
  omega

theorem card_upperRole (n : ℕ) : Fintype.card (UpperRole n) = n + 4 := by
  rw [← Fintype.card_congr (proxy_equiv% (UpperRole n))]
  simp
  omega

namespace CutSystem

variable {X Δ : Type} (S : CutSystem X Δ)

/-- Where a path has left the core of the strip at its start. -/
def lo (d : Δ) : ℝ :=
  8 * S.rate d

/-- Where a path enters the core of the strip at its end. -/
def hi (d : Δ) : ℝ :=
  S.len d - 8 * S.rate (S.flip d)

theorem len_sub_hi (d : Δ) : S.len d - S.hi d = S.lo (S.flip d) := by
  simp [hi, lo]

theorem len_sub_lo (d : Δ) : S.len d - S.lo d = S.hi (S.flip d) := by
  simp [hi, lo, S.flip_flip, S.len_flip]

theorem lo_lt_hi (d : Δ) : S.lo d < S.hi d := by
  have h := S.rate_le (S.flip d)
  rw [S.len_flip] at h
  simp only [lo, hi]
  linarith [S.rate_le d, S.rate_pos d]

theorem Icc_subset_Ioo (d : Δ) : Icc (S.lo d) (S.hi d) ⊆ Ioo 0 (S.len d) := fun τ hτ => by
  have h1 := S.rate_pos d
  have h2 := S.rate_pos (S.flip d)
  simp only [lo, hi] at hτ
  exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩

theorem path_sub (d : Δ) {τ : ℝ} (hτ : τ ∈ Icc 0 (S.len d)) :
    S.path (S.flip d) (S.len d - τ) = S.path d τ := by
  rw [S.path_flip d _ ⟨by linarith [hτ.2], by linarith [hτ.1]⟩, sub_sub_cancel]

theorem eq_of_place_eq {x y : X} {z w : ℂ} (hz : z ∈ drawn (S.turn x) (S.num x) 10)
    (hw : w ∈ drawn (S.turn y) (S.num y) 10) (h : S.place x z = S.place y w) : x = y := by
  by_contra hne
  exact Set.disjoint_left.1 (S.disjoint_strip hne) (mem_image_of_mem _ (drawn_subset_strip _ hz))
    (h ▸ mem_image_of_mem _ (drawn_subset_strip _ hw))

/-- A point of a path before `lo` is on a leg. -/
theorem exists_leg_param (d : Δ) {τ : ℝ} (hτ : τ ∈ Icc 0 (S.lo d)) :
    ∃ x v t, |t| ≤ 8 ∧ (0 < τ → t ≠ 0) ∧
      S.place x (linePoint (S.turn x) (.axis v : Line (S.num x)) t) = S.path d τ := by
  obtain ⟨⟨x, i⟩, rfl⟩ := S.dart.surjective d
  have hr := S.rate_pos (S.dart (x, i))
  set s := τ / S.rate (S.dart (x, i)) with hs
  have h0 : 0 ≤ s := div_nonneg hτ.1 hr.le
  have h8 : s ≤ 8 := by
    rw [hs, div_le_iff₀ hr]
    exact hτ.2
  obtain ⟨v, t, ht, hp⟩ := exists_axis (S.turn x) (n := S.num x) i s
  refine ⟨x, v, t, by rw [ht, abs_of_nonneg h0]; exact h8, fun hpos ht0 => ?_, ?_⟩
  · rw [ht0, abs_zero, abs_of_nonneg h0] at ht
    exact (div_pos hpos hr).ne' (ht.symm.trans rfl)
  · rw [hp, S.place_leg x i s ⟨h0, by linarith⟩, hs, mul_div_cancel₀ _ hr.ne']

/-- A level avoids the legs. -/
theorem level_mem {x : X} {j : Fin (S.num x)} {d : Δ} {τ t : ℝ} (hτ : τ ∈ Ioo 0 (S.len d))
    (ht : |t| ≤ 10) (h : S.place x (linePoint (S.turn x) (.level j) t) = S.path d τ) :
    τ ∈ Ioo (S.lo d) (S.hi d) := by
  have key : ∀ d, ∀ τ ∈ Ioo 0 (S.len d),
      S.place x (linePoint (S.turn x) (.level j) t) = S.path d τ → S.lo d < τ := by
    intro d τ hτ h
    by_contra! hle
    obtain ⟨y, v, t', ht', -, hy⟩ := S.exists_leg_param d ⟨hτ.1.le, hle⟩
    have hm : linePoint (S.turn y) (.axis v : Line (S.num y)) t' ∈
        drawn (S.turn y) (S.num y) 10 := ⟨_, t', ht'.trans (by norm_num), rfl⟩
    obtain rfl := S.eq_of_place_eq ⟨_, t, ht, rfl⟩ hm (h.trans hy.symm)
    rcases linePoint_eq _ ht (ht'.trans (by norm_num))
      ((S.place x).injective (h.trans hy.symm)) with ⟨e, -⟩ | ⟨-, -, v₁, v₂, e, -⟩ <;> cases e
  refine ⟨key d τ hτ h, ?_⟩
  have h2 := key (S.flip d) (S.len d - τ) ⟨by linarith [hτ.2], by
    rw [S.len_flip]; linarith [hτ.1]⟩ (h.trans (S.path_sub d (Ioo_subset_Icc_self hτ)).symm)
  linarith [S.len_sub_hi d]

variable [Fintype Δ]

/-- One direction of each path. -/
def Rep : Type :=
  {d : Δ // Fintype.equivFin Δ d < Fintype.equivFin Δ (S.flip d)}

instance : Fintype S.Rep :=
  inferInstanceAs (Fintype {d : Δ // Fintype.equivFin Δ d < Fintype.equivFin Δ (S.flip d)})

theorem exists_rep (d : Δ) : ∃ r : S.Rep, r.1 = d ∨ r.1 = S.flip d := by
  rcases lt_trichotomy (Fintype.equivFin Δ d) (Fintype.equivFin Δ (S.flip d)) with h | h | h
  · exact ⟨⟨d, h⟩, Or.inl rfl⟩
  · exact absurd ((Fintype.equivFin Δ).injective h).symm (S.flip_ne d)
  · exact ⟨⟨S.flip d, by rwa [S.flip_flip]⟩, Or.inr rfl⟩

theorem rep_ne_flip (r r' : S.Rep) : r'.1 ≠ S.flip r.1 := fun h => by
  have h1 := r.2
  have h2 := r'.2
  rw [h, S.flip_flip] at h2
  exact lt_asymm h1 h2

theorem rep_eq {r r' : S.Rep} {τ τ' : ℝ} (hτ : τ ∈ Ioo 0 (S.len r.1))
    (hτ' : τ' ∈ Icc 0 (S.len r'.1)) (h : S.path r.1 τ = S.path r'.1 τ') : r' = r ∧ τ' = τ := by
  rcases S.path_eq _ _ τ hτ τ' hτ' h with ⟨h1, h2⟩ | ⟨h1, -⟩
  · exact ⟨Subtype.ext h1, h2⟩
  · exact absurd h1 (S.rep_ne_flip r r')

theorem exists_level_rep (k : Σ x, Fin (S.num x)) : ∃ (r : S.Rep) (u κ : ℝ), κ ≠ 0 ∧
    ∀ t ∈ Icc (-10 : ℝ) 10, u + κ * t ∈ Ioo (S.lo r.1) (S.hi r.1) ∧
      S.place k.1 (linePoint (S.turn k.1) (.level k.2) t) = S.path r.1 (u + κ * t) := by
  obtain ⟨d, u, κ, hκ, h⟩ := S.exists_level k.1 k.2
  obtain ⟨r, hr | hr⟩ := S.exists_rep d
  · refine ⟨r, u, κ, hκ, fun t ht => ⟨?_, hr.symm ▸ (h t ht).2⟩⟩
    exact hr.symm ▸ S.level_mem (h t ht).1 (abs_le.2 ht) (h t ht).2
  · refine ⟨r, S.len d - u, -κ, neg_ne_zero.2 hκ, fun t ht => ?_⟩
    obtain ⟨h1, h2⟩ := h t ht
    have e : S.len d - u + -κ * t = S.len d - (u + κ * t) := by ring
    have h3 := S.level_mem h1 (abs_le.2 ht) h2
    rw [hr, e, S.path_sub d (Ioo_subset_Icc_self h1)]
    exact ⟨⟨by linarith [h3.2, S.len_sub_hi d], by linarith [h3.1, S.len_sub_lo d]⟩, h2⟩

/-- The path on which a level lies. -/
def levelRep (k : Σ x, Fin (S.num x)) : S.Rep :=
  (S.exists_level_rep k).choose

/-- The parameter of the middle of a level. -/
def levelMid (k : Σ x, Fin (S.num x)) : ℝ :=
  (S.exists_level_rep k).choose_spec.choose

/-- The speed of the parameter along a level. -/
def levelRate (k : Σ x, Fin (S.num x)) : ℝ :=
  (S.exists_level_rep k).choose_spec.choose_spec.choose

theorem levelRate_ne (k : Σ x, Fin (S.num x)) : S.levelRate k ≠ 0 :=
  (S.exists_level_rep k).choose_spec.choose_spec.choose_spec.1

theorem level_spec (k : Σ x, Fin (S.num x)) {t : ℝ} (ht : |t| ≤ 10) :
    S.levelMid k + S.levelRate k * t ∈ Ioo (S.lo (S.levelRep k).1) (S.hi (S.levelRep k).1) ∧
      S.place k.1 (linePoint (S.turn k.1) (.level k.2) t) =
        S.path (S.levelRep k).1 (S.levelMid k + S.levelRate k * t) :=
  (S.exists_level_rep k).choose_spec.choose_spec.choose_spec.2 t (abs_le.1 ht)

/-- Where a cut starts. -/
def cutL (k : Σ x, Fin (S.num x)) : ℝ :=
  S.levelMid k - 8 * |S.levelRate k|

/-- Where a cut stops. -/
def cutR (k : Σ x, Fin (S.num x)) : ℝ :=
  S.levelMid k + 8 * |S.levelRate k|

theorem cut_param (k : Σ x, Fin (S.num x)) (τ : ℝ) : ∃ t,
    S.levelMid k + S.levelRate k * t = τ ∧ (τ ∈ Icc (S.cutL k) (S.cutR k) → |t| ≤ 8) ∧
      (|t| < 8 ↔ τ ∈ Ioo (S.cutL k) (S.cutR k)) := by
  have hκ := S.levelRate_ne k
  have hpos : 0 < |S.levelRate k| := abs_pos.2 hκ
  refine ⟨(τ - S.levelMid k) / S.levelRate k, by field_simp; ring, fun h => ?_, ?_⟩
  · rw [abs_div, div_le_iff₀ hpos, abs_le]
    simp only [cutL, cutR, mem_Icc] at h
    constructor <;> linarith
  · rw [abs_div, div_lt_iff₀ hpos, abs_lt]
    simp only [cutL, cutR, mem_Ioo]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- The cuts of a path. -/
def cutsOn (r : S.Rep) : Type :=
  {k : Σ x, Fin (S.num x) // S.levelRep k = r}

variable [Fintype X]

instance (r : S.Rep) : Fintype (S.cutsOn r) := by
  classical
  exact inferInstanceAs (Fintype {k : Σ x, Fin (S.num x) // S.levelRep k = r})

omit [Fintype X] in
theorem isCuts (r : S.Rep) : IsCuts (S.lo r.1) (S.hi r.1) (fun k : S.cutsOn r => S.cutL k.1)
    (fun k => S.cutR k.1) where
  lt := S.lo_lt_hi r.1
  lt_left := by
    rintro ⟨k, rfl⟩
    have hle : S.cutL k ≤ S.cutR k := by
      simp only [cutL, cutR]
      linarith [abs_nonneg (S.levelRate k)]
    obtain ⟨t, ht, h8, -⟩ := S.cut_param k (S.cutL k)
    have h := (S.level_spec k ((h8 ⟨le_rfl, hle⟩).trans (by norm_num))).1.1
    rwa [ht] at h
  lt_cut := fun k => by
    simp only [cutL, cutR]
    linarith [abs_pos.2 (S.levelRate_ne k.1)]
  lt_right := by
    rintro ⟨k, rfl⟩
    have hle : S.cutL k ≤ S.cutR k := by
      simp only [cutL, cutR]
      linarith [abs_nonneg (S.levelRate k)]
    obtain ⟨t, ht, h8, -⟩ := S.cut_param k (S.cutR k)
    have h := (S.level_spec k ((h8 ⟨hle, le_rfl⟩).trans (by norm_num))).1.2
    rwa [ht] at h
  disjoint := by
    rintro ⟨k, hk⟩ ⟨k', hk'⟩ hne
    refine Set.disjoint_left.2 fun τ hτ hτ' => hne (Subtype.ext ?_)
    obtain ⟨t, ht, h8, -⟩ := S.cut_param k τ
    obtain ⟨t', ht', h8', -⟩ := S.cut_param k' τ
    have a : |t| ≤ 10 := (h8 hτ).trans (by norm_num)
    have b : |t'| ≤ 10 := (h8' hτ').trans (by norm_num)
    have e : S.place k.1 (linePoint (S.turn k.1) (.level k.2) t) =
        S.place k'.1 (linePoint (S.turn k'.1) (.level k'.2) t') := by
      rw [(S.level_spec k a).2, (S.level_spec k' b).2, ht, ht', hk, hk']
    obtain ⟨x, j⟩ := k
    obtain ⟨x', j'⟩ := k'
    obtain rfl := S.eq_of_place_eq ⟨_, t, a, rfl⟩ ⟨_, t', b, rfl⟩ e
    rcases linePoint_eq _ a b ((S.place x).injective e) with ⟨e', -⟩ | ⟨-, -, v, v', e', -⟩
    · cases e'; rfl
    · cases e'

omit [Fintype X] in
/-- A point of a path between the legs is in the inside of a core only in a cut. -/
theorem notMem_openCore (r : S.Rep) {τ : ℝ} (hτ : τ ∈ Icc (S.lo r.1) (S.hi r.1))
    (hcut : ∀ k : S.cutsOn r, τ ∉ Ioo (S.cutL k.1) (S.cutR k.1)) (x : X) :
    S.path r.1 τ ∉ S.place x '' openCore (S.turn x) (S.num x) := by
  rintro ⟨z, ⟨l, t, ht, rfl⟩, h⟩
  rcases l with v | j
  · obtain ⟨i, hi⟩ := exists_leg (S.turn x) (n := S.num x) (v := v) (t := t)
    rw [hi, S.place_leg x i |t| ⟨abs_nonneg t, ht.le.trans (by norm_num)⟩] at h
    have hr := S.rate_pos (S.dart (x, i))
    have hlt : S.rate (S.dart (x, i)) * |t| < S.lo (S.dart (x, i)) := by
      simp only [lo]
      nlinarith
    rcases S.path_eq _ _ τ (S.Icc_subset_Ioo _ hτ) _ ⟨mul_nonneg hr.le (abs_nonneg t), by
      linarith [S.lo_lt_hi (S.dart (x, i)), show S.hi (S.dart (x, i)) ≤ S.len (S.dart (x, i)) from
        sub_le_self _ (by linarith [S.rate_pos (S.flip (S.dart (x, i)))])]⟩ h.symm with
      ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] at h2 hlt <;>
      linarith [hτ.1, hτ.2, S.len_sub_hi r.1]
  · have h' := S.level_spec ⟨x, j⟩ (ht.le.trans (by norm_num) : |t| ≤ 10)
    obtain ⟨h1, h2⟩ := S.rep_eq (S.Icc_subset_Ioo _ hτ)
      (Ioo_subset_Icc_self (S.Icc_subset_Ioo _ (Ioo_subset_Icc_self h'.1))) (h.symm.trans h'.2)
    refine hcut ⟨⟨x, j⟩, h1⟩ ?_
    obtain ⟨t', ht', -, hiff⟩ := S.cut_param ⟨x, j⟩ τ
    refine hiff.1 ?_
    rw [show t' = t from mul_left_cancel₀ (S.levelRate_ne ⟨x, j⟩) (by linarith)]
    exact ht

omit [Fintype X] in
theorem cut_mem_openCore {r : S.Rep} (k : S.cutsOn r) {τ : ℝ}
    (hτ : τ ∈ Ioo (S.cutL k.1) (S.cutR k.1)) :
    S.path r.1 τ ∈ S.place k.1.1 '' openCore (S.turn k.1.1) (S.num k.1.1) := by
  obtain ⟨k, rfl⟩ := k
  obtain ⟨t, ht, -, hiff⟩ := S.cut_param k τ
  have h8 := hiff.2 hτ
  exact ⟨_, ⟨.level k.2, t, h8, rfl⟩,
    (S.level_spec k (h8.le.trans (by norm_num))).2.trans (by rw [ht])⟩

/-- The long upper arcs are numbered by their starts. -/
def Long : Type :=
  Σ r : S.Rep, Option (S.cutsOn r)

instance : Fintype S.Long :=
  inferInstanceAs (Fintype (Σ r : S.Rep, Option (S.cutsOn r)))

/-- The parameters of the ends of a long upper arc. -/
def longParam (o : S.Long) : Bool → ℝ
  | false => gapStart (S.lo o.1.1) (fun k : S.cutsOn o.1 => S.cutR k.1) o.2
  | true => gapEnd (S.lo o.1.1) (S.hi o.1.1) (fun k : S.cutsOn o.1 => S.cutL k.1)
      (fun k => S.cutR k.1) o.2

/-- A long upper arc. -/
def longArc (o : S.Long) : Set ℂ :=
  S.path o.1.1 '' Icc (S.longParam o false) (S.longParam o true)

theorem longArc_notMem (o : S.Long) (x : X) {z : ℂ} (hz : z ∈ S.longArc o) :
    z ∉ S.place x '' openCore (S.turn x) (S.num x) := by
  obtain ⟨τ, hτ, rfl⟩ := hz
  exact S.notMem_openCore o.1 ((S.isCuts o.1).Icc_subset o.2 hτ)
    ((S.isCuts o.1).notMem_cut hτ) x

theorem disjoint_longArc {o o' : S.Long} (hne : o ≠ o') :
    Disjoint (S.longArc o) (S.longArc o') := by
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨τ, hτ, rfl⟩ ⟨τ', hτ', h⟩
  obtain ⟨r, o⟩ := o
  obtain ⟨r', o'⟩ := o'
  obtain ⟨e1, e2⟩ := S.rep_eq (S.Icc_subset_Ioo _ ((S.isCuts r).Icc_subset o hτ))
    (Ioo_subset_Icc_self (S.Icc_subset_Ioo _ ((S.isCuts r').Icc_subset o' hτ'))) h.symm
  subst e1 e2
  exact Set.disjoint_left.1 ((S.isCuts r').disjoint_gap fun e : o = o' => hne (by rw [e])) hτ hτ'

theorem isArc_longArc (o : S.Long) : Jordan.IsArc (S.longArc o)
    (S.path o.1.1 (S.longParam o false)) (S.path o.1.1 (S.longParam o true)) := by
  refine Jordan.IsArc.of_Icc ((S.isCuts o.1).start_lt_end o.2)
    (S.continuous_path _).continuousOn fun τ hτ τ' hτ' h => ?_
  exact (S.rep_eq (S.Icc_subset_Ioo _ ((S.isCuts o.1).Icc_subset o.2 hτ))
    (Ioo_subset_Icc_self (S.Icc_subset_Ioo _ ((S.isCuts o.1).Icc_subset o.2 hτ'))) h).2.symm

/-- A piece of a path outside the cores lies in one long upper arc. -/
theorem exists_longArc {d : Δ} {u v : ℝ} (hu : S.lo d ≤ u) (huv : u ≤ v) (hv : v ≤ S.hi d)
    (hcore : ∀ τ ∈ Icc u v, ∀ x, S.path d τ ∉ S.place x '' openCore (S.turn x) (S.num x)) :
    ∃ o : S.Long, S.path d '' Icc u v ⊆ S.longArc o := by
  have key : ∀ (r : S.Rep) (u v : ℝ), S.lo r.1 ≤ u → u ≤ v → v ≤ S.hi r.1 →
      (∀ τ ∈ Icc u v, ∀ x, S.path r.1 τ ∉ S.place x '' openCore (S.turn x) (S.num x)) →
      ∃ o : S.Long, S.path r.1 '' Icc u v ⊆ S.longArc o := by
    intro r u v hu huv hv hcore
    obtain ⟨o, ho⟩ := (S.isCuts r).exists_gap_supset hu huv hv fun τ hτ k hk =>
      hcore τ hτ k.1.1 (S.cut_mem_openCore k hk)
    exact ⟨⟨r, o⟩, image_mono ho⟩
  obtain ⟨r, hr | hr⟩ := S.exists_rep d
  · subst hr
    exact key r u v hu huv hv hcore
  · have hsub : ∀ τ ∈ Icc u v, τ ∈ Icc 0 (S.len d) := fun τ hτ => Ioo_subset_Icc_self
      (S.Icc_subset_Ioo d ⟨hu.trans hτ.1, hτ.2.trans hv⟩)
    obtain ⟨o, ho⟩ := key r (S.len d - v) (S.len d - u)
      (by rw [hr]; linarith [S.len_sub_hi d]) (by linarith)
      (by rw [hr]; linarith [S.len_sub_lo d]) fun τ hτ x => by
        have h' : S.len d - τ ∈ Icc u v := ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
        rw [hr, ← sub_sub_cancel (S.len d) τ, S.path_sub d (hsub _ h')]
        exact hcore _ h' x
    refine ⟨o, ?_⟩
    rintro _ ⟨τ, hτ, rfl⟩
    rw [← S.path_sub d (hsub τ hτ), ← hr]
    exact ho ⟨_, ⟨by linarith [hτ.2], by linarith [hτ.1]⟩, rfl⟩

omit [Fintype X] in
/-- A stem is a piece of a path between the legs. -/
theorem exists_stem_param (x : X) (r : OuterRole (S.num x)) : ∃ d u v, S.lo d ≤ u ∧ u ≤ v ∧
    v ≤ S.hi d ∧ S.place x '' stem (S.turn x) r = S.path d '' Icc u v := by
  rcases r with i | ⟨j, side⟩
  · set d := S.dart (x, i)
    have hr := S.rate_pos d
    refine ⟨d, S.rate d * 8, S.rate d * 10, by simp [lo, mul_comm], by linarith, ?_, ?_⟩
    · have := S.rate_le (S.flip d)
      rw [S.len_flip] at this
      simp only [hi]
      linarith [S.rate_le d]
    · have h : stem (S.turn x) (OuterRole.leg i : OuterRole (S.num x)) =
          (fun s : ℝ => (s : ℂ) * Complex.I ^ (i : ℕ)) '' Icc 8 10 := by
        rw [← segment_eq_Icc (by norm_num : (8 : ℝ) ≤ 10), stem, stemEnd, stemEnd]
        have hf : (fun s : ℝ => (s : ℂ) * Complex.I ^ (i : ℕ)) =
            ⇑(((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight (Complex.I ^ (i : ℕ))).toAffineMap) := by
          funext s
          simp [Complex.real_smul]
        rw [hf, image_segment, ← hf]
        simp
      rw [h, image_image, ← Set.image_mul_left_Icc hr.le (by norm_num : (8 : ℝ) ≤ 10),
        image_image]
      exact image_congr fun s hs => S.place_leg x i s ⟨by linarith [hs.1], hs.2⟩
  · set k : Σ x, Fin (S.num x) := ⟨x, j⟩
    set a := (stemSpan (OuterRole.hit j side)).2.1 with ha
    set b := (stemSpan (OuterRole.hit j side)).2.2 with hb
    have hab : a ≤ b := by cases side <;> norm_num [ha, hb, stemSpan]
    have hspan : ∀ t ∈ Icc a b, |t| ≤ 10 := fun t ht => (stemSpan_abs (.hit j side) ht).1
    set f : ℝ → ℝ := fun t => S.levelMid k + S.levelRate k * t
    have hf : f '' Icc a b = uIcc (f a) (f b) := by
      rw [← uIcc_of_le hab, show f = (S.levelMid k + ·) ∘ (S.levelRate k * ·) from rfl,
        image_comp, image_const_mul_uIcc, image_const_add_uIcc]
      rfl
    refine ⟨(S.levelRep k).1, min (f a) (f b), max (f a) (f b),
      le_min (S.level_spec k (hspan a (left_mem_Icc.2 hab))).1.1.le
        (S.level_spec k (hspan b (right_mem_Icc.2 hab))).1.1.le, min_le_max,
      max_le (S.level_spec k (hspan a (left_mem_Icc.2 hab))).1.2.le
        (S.level_spec k (hspan b (right_mem_Icc.2 hab))).1.2.le, ?_⟩
    rw [stem_eq, image_image, show Icc (min (f a) (f b)) (max (f a) (f b)) = uIcc (f a) (f b)
      from rfl, ← hf, image_image]
    refine image_congr fun t ht => ?_
    have hline : (stemSpan (OuterRole.hit j side)).1 = .level j := by cases side <;> rfl
    rw [hline]
    exact (S.level_spec k (hspan t ht)).2

omit [Fintype Δ] [Fintype X] in
theorem stem_notMem_openCore {x y : X} {r : OuterRole (S.num x)} {z : ℂ}
    (hz : z ∈ S.place x '' stem (S.turn x) r) :
    z ∉ S.place y '' openCore (S.turn y) (S.num y) := by
  rintro ⟨w, hw, rfl⟩
  obtain ⟨w', hw', h⟩ := hz
  obtain rfl := S.eq_of_place_eq (stem_subset_drawn _ r hw')
    (drawn_mono _ (by norm_num) (openCore_subset_drawn _ hw)) h
  exact Set.disjoint_left.1 (disjoint_stem_openCore _ r) hw' ((S.place x).injective h ▸ hw)

theorem exists_longArc_stem (x : X) (r : OuterRole (S.num x)) :
    ∃ o, S.place x '' stem (S.turn x) r ⊆ S.longArc o := by
  obtain ⟨d, u, v, hu, huv, hv, h⟩ := S.exists_stem_param x r
  rw [h]
  exact S.exists_longArc hu huv hv fun τ hτ y =>
    S.stem_notMem_openCore (x := x) (r := r) (h ▸ ⟨τ, hτ, rfl⟩)

/-- The points of a path are those of long arcs and of cores. -/
theorem shadow_subset : (⋃ d, S.path d '' Icc 0 (S.len d)) ⊆
    (⋃ o, S.longArc o) ∪ ⋃ x, S.place x '' drawn (S.turn x) (S.num x) 8 := by
  refine iUnion_subset fun d => ?_
  rintro _ ⟨τ, hτ, rfl⟩
  have legs : ∀ d, ∀ τ ∈ Icc 0 (S.lo d),
      S.path d τ ∈ ⋃ x, S.place x '' drawn (S.turn x) (S.num x) 8 := fun d τ hτ => by
    obtain ⟨x, v, t, ht, -, h⟩ := S.exists_leg_param d hτ
    exact mem_iUnion.2 ⟨x, _, ⟨_, t, ht, rfl⟩, h⟩
  rcases le_total τ (S.lo d) with h1 | h1
  · exact Or.inr (legs d τ ⟨hτ.1, h1⟩)
  rcases le_total (S.hi d) τ with h2 | h2
  · refine Or.inr ?_
    rw [← S.path_sub d hτ]
    exact legs _ _ ⟨by linarith [hτ.2], by linarith [S.len_sub_hi d]⟩
  by_cases hc : ∃ x, S.path d τ ∈ S.place x '' openCore (S.turn x) (S.num x)
  · obtain ⟨x, z, hz, h⟩ := hc
    exact Or.inr (mem_iUnion.2 ⟨x, z, openCore_subset_drawn _ hz, h⟩)
  · obtain ⟨o, ho⟩ := S.exists_longArc h1 le_rfl h2 fun σ hσ x => by
      rw [le_antisymm hσ.2 hσ.1]
      exact fun h => hc ⟨x, h⟩
    exact Or.inl (mem_iUnion.2 ⟨o, ho (mem_image_of_mem _ (left_mem_Icc.2 le_rfl))⟩)

omit [Fintype X] in
theorem drawn_subset_shadow (x : X) : S.place x '' drawn (S.turn x) (S.num x) 10 ⊆
    ⋃ d, S.path d '' Icc 0 (S.len d) := by
  rintro _ ⟨_, ⟨l, t, ht, rfl⟩, rfl⟩
  rcases l with v | j
  · obtain ⟨i, hi⟩ := exists_leg (S.turn x) (n := S.num x) (v := v) (t := t)
    rw [hi, S.place_leg x i |t| ⟨abs_nonneg t, ht⟩]
    have hr := S.rate_pos (S.dart (x, i))
    exact mem_iUnion.2 ⟨_, _, ⟨mul_nonneg hr.le (abs_nonneg t), by
      nlinarith [S.rate_le (S.dart (x, i))]⟩, rfl⟩
  · obtain ⟨h1, h2⟩ := S.level_spec ⟨x, j⟩ ht
    exact mem_iUnion.2 ⟨_, _,
      Ioo_subset_Icc_self (S.Icc_subset_Ioo _ (Ioo_subset_Icc_self h1)), h2.symm⟩

/-- The ends of the long arcs are the inner ends of the stems. -/
theorem range_long_ends :
    (range fun p : S.Long × Bool => S.path p.1.1.1 (S.longParam p.1 p.2)) =
      range fun p : Σ x, OuterRole (S.num x) => S.place p.1 (stemEnd (S.turn p.1) p.2 false) := by
  have leg : ∀ x i, S.place x (stemEnd (S.turn x) (OuterRole.leg i : OuterRole (S.num x)) false) =
      S.path (S.dart (x, i)) (S.lo (S.dart (x, i))) := fun x i => by
    simpa [stemEnd, lo, mul_comm] using S.place_leg x i 8 ⟨by norm_num, by norm_num⟩
  have hit : ∀ (k : Σ x, Fin (S.num x)) side,
      S.place k.1 (stemEnd (S.turn k.1) (OuterRole.hit k.2 side) false) =
        S.path (S.levelRep k).1 (S.levelMid k + S.levelRate k * (sideSign side * 8)) :=
    fun k side => (S.level_spec k (by cases side <;> norm_num [sideSign])).2
  have hit' : ∀ k, ∃ s₁ s₂,
      S.levelMid k + S.levelRate k * (sideSign s₁ * 8) = S.cutL k ∧
      S.levelMid k + S.levelRate k * (sideSign s₂ * 8) = S.cutR k ∧ s₁ ≠ s₂ := fun k => by
    rcases abs_cases (S.levelRate k) with ⟨e, -⟩ | ⟨e, -⟩
    · exact ⟨false, true, by simp [cutL, sideSign, e]; ring, by simp [cutR, sideSign, e]; ring,
        by decide⟩
    · exact ⟨true, false, by simp [cutL, sideSign, e]; ring, by simp [cutR, sideSign, e]; ring,
        by decide⟩
  apply Subset.antisymm
  · rintro _ ⟨⟨⟨r, o⟩, b⟩, rfl⟩
    dsimp only
    have cut : ∀ (k : S.cutsOn r), (∃ p : Σ x, OuterRole (S.num x),
        S.place p.1 (stemEnd (S.turn p.1) p.2 false) = S.path r.1 (S.cutL k.1)) ∧
        ∃ p : Σ x, OuterRole (S.num x),
        S.place p.1 (stemEnd (S.turn p.1) p.2 false) = S.path r.1 (S.cutR k.1) := by
      rintro ⟨k, rfl⟩
      obtain ⟨s₁, s₂, e₁, e₂, -⟩ := hit' k
      exact ⟨⟨⟨k.1, .hit k.2 s₁⟩, by rw [hit, e₁]⟩, ⟨k.1, .hit k.2 s₂⟩, by rw [hit, e₂]⟩
    cases b
    · cases o with
      | none =>
        obtain ⟨⟨x, i⟩, hd⟩ := S.dart.surjective r.1
        exact ⟨⟨x, .leg i⟩, by dsimp only; rw [leg, hd]; rfl⟩
      | some k => exact (cut k).2
    · rcases gapEnd_cases (a := S.lo r.1) (b := S.hi r.1)
        (l := fun k : S.cutsOn r => S.cutL k.1) (r := fun k => S.cutR k.1) o with e | ⟨k, -, e⟩
      · obtain ⟨⟨x, i⟩, hd⟩ := S.dart.surjective (S.flip r.1)
        refine ⟨⟨x, .leg i⟩, ?_⟩
        dsimp only [longParam]
        rw [leg, hd, e, ← S.len_sub_hi, S.path_sub _
          (Ioo_subset_Icc_self (S.Icc_subset_Ioo _ (right_mem_Icc.2 (S.lo_lt_hi _).le)))]
      · simp only [longParam, e]
        exact (cut k).1
  · rintro _ ⟨⟨x, r⟩, rfl⟩
    dsimp only
    rcases r with i | ⟨j, side⟩
    · rw [leg]
      obtain ⟨r, hr | hr⟩ := S.exists_rep (S.dart (x, i))
      · exact ⟨(⟨r, none⟩, false), by rw [← hr]; rfl⟩
      · obtain ⟨o, ho⟩ := (S.isCuts r).exists_gapEnd_eq_right
        refine ⟨(⟨r, o⟩, true), ?_⟩
        simp only [longParam]
        rw [ho, hr, ← S.len_sub_lo, S.path_sub _ (Ioo_subset_Icc_self
          (S.Icc_subset_Ioo _ (left_mem_Icc.2 (S.lo_lt_hi _).le)))]
    · obtain ⟨s₁, s₂, e₁, e₂, hne⟩ := hit' ⟨x, j⟩
      rw [hit ⟨x, j⟩ side]
      obtain rfl | rfl : side = s₁ ∨ side = s₂ := by
        revert hne; cases side <;> cases s₁ <;> cases s₂ <;> simp
      · obtain ⟨o, ho⟩ := (S.isCuts (S.levelRep ⟨x, j⟩)).exists_gapEnd_eq ⟨⟨x, j⟩, rfl⟩
        exact ⟨(⟨_, o⟩, true), by simp only [longParam]; rw [ho, e₁]⟩
      · exact ⟨(⟨_, some ⟨⟨x, j⟩, rfl⟩⟩, false), by simp only [longParam, gapStart]; rw [e₂]⟩

theorem card_long :
    Fintype.card (Σ x, LowerRole (S.num x)) =
      Fintype.card ((Σ x, UpperRole (S.num x)) ⊕ S.Long) := by
  classical
  have hR : Fintype.card Δ = 2 * Fintype.card S.Rep := by
    rw [mul_comm, ← Fintype.card_bool, ← Fintype.card_prod]
    refine (Fintype.card_congr (Equiv.ofBijective
      (fun p : S.Rep × Bool => bif p.2 then S.flip p.1.1 else p.1.1) ⟨?_, ?_⟩)).symm
    · rintro ⟨r, b⟩ ⟨r', b'⟩ h
      cases b <;> cases b' <;> simp at h
      · rw [Subtype.ext h]
      · exact absurd h (S.rep_ne_flip r' r)
      · exact absurd h.symm (S.rep_ne_flip r r')
      · rw [Subtype.ext ((S.flip_flip r.1).symm.trans ((congrArg S.flip h).trans
          (S.flip_flip r'.1)))]
    · intro d
      obtain ⟨r, hr | hr⟩ := S.exists_rep d
      · exact ⟨(r, false), hr⟩
      · exact ⟨(r, true), by simp [hr, S.flip_flip]⟩
  have hX : Fintype.card Δ = Fintype.card X * 4 := by
    rw [← Fintype.card_congr S.dart]
    simp
  have hL : Fintype.card S.Long = Fintype.card S.Rep + ∑ x, S.num x := by
    rw [show ∑ x, S.num x = Fintype.card (Σ x, Fin (S.num x)) by simp,
      ← Fintype.card_congr (Equiv.sigmaFiberEquiv S.levelRep), Fintype.card_sigma,
      show Fintype.card S.Rep = ∑ _r : S.Rep, 1 by simp, ← Finset.sum_add_distrib]
    refine (Fintype.card_sigma).trans (Finset.sum_congr rfl fun r _ => ?_)
    rw [Fintype.card_option, add_comm]
    congr 1
  simp only [Fintype.card_sum, Fintype.card_sigma, card_lowerRole, card_upperRole,
    Finset.sum_add_distrib, hL, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Finset.mul_sum]
  omega

/-- Cutting the paths gives bridge data laid out in the strips. -/
theorem exists_stripLayout [Nonempty X] : ∃ (g : ℕ) (L : StripLayout g X),
    L.turn = S.turn ∧ L.num = S.num ∧ L.place = S.place ∧
    (⋃ i, L.data.upper i) ∪ (⋃ i, L.data.lower i) = (⋃ d, S.path d '' Icc 0 (S.len d)) ∧
    (⋃ i, L.data.upper i) ∩ (⋃ i, L.data.lower i) =
      (range fun p : Fin (g + 1) × Bool => L.data.upperEnd p.1 p.2) ∪
        range fun x => S.place x 0 := by
  classical
  obtain ⟨g, hg⟩ : ∃ g, Fintype.card (Σ x, LowerRole (S.num x)) = g + 1 :=
    Nat.exists_eq_succ_of_ne_zero
      (Fintype.card_pos_iff.2 ⟨⟨Classical.arbitrary X, .cross⟩⟩).ne'
  set eL := Fintype.equivFinOfCardEq hg
  set eU := Fintype.equivFinOfCardEq (S.card_long.symm.trans hg)
  let low : (Σ x, LowerRole (S.num x)) → Set ℂ := fun p =>
    S.place p.1 '' lowerArc (S.turn p.1) p.2
  let up : (Σ x, UpperRole (S.num x)) ⊕ S.Long → Set ℂ :=
    Sum.elim (fun p => S.place p.1 '' upperArc (S.turn p.1) p.2) S.longArc
  let upE : (Σ x, UpperRole (S.num x)) ⊕ S.Long → Bool → ℂ :=
    Sum.elim (fun p b => S.place p.1 (upperEnd (S.turn p.1) p.2 b))
      fun o b => S.path o.1.1 (S.longParam o b)
  let lowE : (Σ x, LowerRole (S.num x)) → Bool → ℂ := fun p b =>
    S.place p.1 (lowerEnd (S.turn p.1) p.2 b)
  have hd8 : ∀ (x : X), drawn (S.turn x) (S.num x) 8 ⊆ drawn (S.turn x) (S.num x) 10 :=
    fun x => drawn_mono _ (by norm_num)
  have hstem : ∀ p : Σ x, OuterRole (S.num x),
      ∃ o, S.place p.1 '' stem (S.turn p.1) p.2 ⊆ S.longArc o :=
    fun p => S.exists_longArc_stem p.1 p.2
  choose outer houter using hstem
  have hlong_core : ∀ o x, ∀ z ∈ drawn (S.turn x) (S.num x) 8, S.place x z ∈ S.longArc o →
      ∃ r, z = stemEnd (S.turn x) r false := fun o x z hz h =>
    exists_stemEnd _ hz fun hc => S.longArc_notMem o x h (mem_image_of_mem _ hc)
  have hends : range (fun p : ((Σ x, UpperRole (S.num x)) ⊕ S.Long) × Bool => upE p.1 p.2) =
      range fun p : (Σ x, LowerRole (S.num x)) × Bool => lowE p.1 p.2 := by
    apply Subset.antisymm
    · rintro _ ⟨⟨p | o, b⟩, rfl⟩
      · obtain ⟨q, hq⟩ := upperEnd_mem_ends (S.turn p.1) p.2 b
        exact ⟨(⟨p.1, q.1⟩, q.2), congrArg (S.place p.1) hq⟩
      · obtain ⟨⟨x, r⟩, hr⟩ := S.range_long_ends.subset ⟨(o, b), rfl⟩
        exact ⟨(⟨x, r.lowerRole⟩, true),
          (congrArg (S.place x) (stemEnd_false (S.turn x) r)).symm.trans hr⟩
    · rintro _ ⟨⟨⟨x, r⟩, b⟩, rfl⟩
      rcases lowerEnd_cases (S.turn x) r b with ⟨r', b', h⟩ | ⟨r', h⟩
      · exact ⟨(Sum.inl ⟨x, r'⟩, b'), congrArg (S.place x) h⟩
      · obtain ⟨⟨o, b'⟩, ho⟩ := S.range_long_ends.superset ⟨⟨x, r'⟩, rfl⟩
        exact ⟨(Sum.inr o, b'), ho.trans (congrArg (S.place x) h)⟩
  have hUU : ⋃ i, up (eU.symm i) = ⋃ p, up p := eU.symm.surjective.iUnion_comp up
  have hLU : ⋃ i, low (eL.symm i) = ⋃ p, low p := eL.symm.surjective.iUnion_comp low
  let data : BranchedCover.BridgeModel.BridgeData (g + 1) :=
    { upper := fun i => up (eU.symm i)
      lower := fun i => low (eL.symm i)
      upperEnd := fun i => upE (eU.symm i)
      lowerEnd := fun i => lowE (eL.symm i)
      isArc_upper := fun i => by
        rcases eU.symm i with p | o
        · exact isArc_image_homeomorph _ (isArc_segment (upperEnd_ne _ _))
        · exact S.isArc_longArc o
      isArc_lower := fun i => isArc_image_homeomorph _ (isArc_segment (lowerEnd_ne _))
      disjoint_upper := fun i j hij => by
        have key : ∀ p q, p ≠ q → Disjoint (up p) (up q) := by
          have mixed : ∀ (p : Σ x, UpperRole (S.num x)) o,
              Disjoint (S.place p.1 '' upperArc (S.turn p.1) p.2) (S.longArc o) := fun p o =>
            Set.disjoint_left.2 fun z hz hz' => S.longArc_notMem o p.1 hz'
              (image_mono (upperArc_subset _ _) hz)
          rintro (⟨x, r⟩ | o) (⟨y, r'⟩ | o') hne
          · by_cases hxy : x = y
            · subst hxy
              exact disjoint_image_of_injective (S.place x).injective
                (disjoint_upperArc _ fun e : r = r' => hne (by rw [e]))
            · have hsub : ∀ {x} (r : UpperRole (S.num x)),
                  upperArc (S.turn x) r ⊆ strip (S.turn x) (S.num x) := fun r => fun z hz =>
                drawn_subset_strip _ (hd8 _ (openCore_subset_drawn _ (upperArc_subset _ r hz)))
              exact (S.disjoint_strip hxy).mono (image_mono (hsub r)) (image_mono (hsub r'))
          · exact mixed _ _
          · exact (mixed _ _).symm
          · exact S.disjoint_longArc fun e => hne (e ▸ rfl)
        exact key _ _ (eU.symm.injective.ne hij)
      disjoint_lower := fun i j hij => by
        have key : ∀ p q, p ≠ q → Disjoint (low p) (low q) := by
          rintro ⟨x, r⟩ ⟨y, r'⟩ hne
          by_cases hxy : x = y
          · subst hxy
            exact disjoint_image_of_injective (S.place x).injective
              (disjoint_lowerArc _ fun e : r = r' => hne (by rw [e]))
          · have hsub : ∀ {x} (r : LowerRole (S.num x)),
                lowerArc (S.turn x) r ⊆ strip (S.turn x) (S.num x) := fun r => fun z hz =>
              drawn_subset_strip _ (hd8 _ (lowerArc_subset _ r hz))
            exact (S.disjoint_strip hxy).mono (image_mono (hsub r)) (image_mono (hsub r'))
        exact key _ _ (eL.symm.injective.ne hij)
      ends_eq := by
        have h1 : range (fun e : Fin (g + 1) × Bool => upE (eU.symm e.1) e.2) =
            range fun p : ((Σ x, UpperRole (S.num x)) ⊕ S.Long) × Bool => upE p.1 p.2 :=
          (eU.symm.surjective.prodMap Function.surjective_id).range_comp
            fun p : ((Σ x, UpperRole (S.num x)) ⊕ S.Long) × Bool => upE p.1 p.2
        have h2 : range (fun e : Fin (g + 1) × Bool => lowE (eL.symm e.1) e.2) =
            range fun p : (Σ x, LowerRole (S.num x)) × Bool => lowE p.1 p.2 :=
          (eL.symm.surjective.prodMap Function.surjective_id).range_comp
            fun p : (Σ x, LowerRole (S.num x)) × Bool => lowE p.1 p.2
        exact h1.trans (hends.trans h2.symm) }
  refine ⟨g,
    { data := data
      turn := S.turn
      num := S.num
      place := S.place
      disjoint_strip := S.disjoint_strip
      lowerIdx := eL
      upperIdx := ⟨fun p => eU (Sum.inl p), eU.injective.comp Sum.inl_injective⟩
      outerIdx := fun p => eU (Sum.inr (outer p))
      lower_eq := fun x r => by simp [data, low]
      upper_eq := fun x r => by simp [data, up]
      outerIdx_notMem := by
        rintro p ⟨q, hq⟩
        exact Sum.inl_ne_inr (eU.injective hq)
      stem_subset := fun x r => by simpa [data, up] using houter ⟨x, r⟩
      upper_inter := ?_ }, rfl, rfl, rfl, ?_, ?_⟩
  · intro x
    refine Subset.antisymm ?_ ?_
    · rintro z ⟨hz, hzs⟩
      obtain ⟨i, hi⟩ := mem_iUnion.1 hz
      change S.place x z ∈ up (eU.symm i) at hi
      rcases hp : eU.symm i with p | o <;> rw [hp] at hi
      · obtain ⟨w, hw, h⟩ : S.place x z ∈ S.place p.1 '' upperArc (S.turn p.1) p.2 := hi
        obtain ⟨y, r⟩ := p
        have hy : y = x := by
          by_contra hne
          exact Set.disjoint_left.1 (S.disjoint_strip hne)
            (mem_image_of_mem _ (drawn_subset_strip _
              (hd8 _ (openCore_subset_drawn _ (upperArc_subset _ r hw)))))
            (h ▸ mem_image_of_mem _ hzs)
        subst hy
        exact Or.inl (mem_iUnion.2 ⟨r, (S.place y).injective h ▸ hw⟩)
      · have hsh : S.place x z ∈ ⋃ d, S.path d '' Icc 0 (S.len d) := by
          obtain ⟨τ, hτ, h⟩ := hi
          exact mem_iUnion.2 ⟨o.1.1, τ, Ioo_subset_Icc_self
            (S.Icc_subset_Ioo _ ((S.isCuts o.1).Icc_subset o.2 hτ)), h⟩
        exact Or.inr (mem_iUnion.2 (exists_stem _ (S.strip_drawn x ⟨hsh, hzs⟩)
          fun hc => S.longArc_notMem o x hi (mem_image_of_mem _ hc)))
    · rintro z (hz | hz) <;> obtain ⟨r, hr⟩ := mem_iUnion.1 hz
      · refine ⟨mem_iUnion.2 ⟨eU (Sum.inl ⟨x, r⟩), ?_⟩, drawn_subset_strip _
          (hd8 _ (openCore_subset_drawn _ (upperArc_subset _ r hr)))⟩
        change S.place x z ∈ up (eU.symm _)
        rw [eU.symm_apply_apply]
        exact mem_image_of_mem _ hr
      · refine ⟨mem_iUnion.2 ⟨eU (Sum.inr (outer ⟨x, r⟩)), ?_⟩, drawn_subset_strip _
          (stem_subset_drawn _ r hr)⟩
        change S.place x z ∈ up (eU.symm _)
        rw [eU.symm_apply_apply]
        exact houter ⟨x, r⟩ (mem_image_of_mem _ hr)
  · change (⋃ i, up (eU.symm i)) ∪ (⋃ i, low (eL.symm i)) = _
    rw [hUU, hLU]
    refine Subset.antisymm (union_subset (iUnion_subset ?_) (iUnion_subset ?_)) ?_
    · rintro (p | o)
      · exact (image_mono ((upperArc_subset _ _).trans ((openCore_subset_drawn _).trans
          (hd8 _)))).trans (S.drawn_subset_shadow p.1)
      · rintro _ ⟨τ, hτ, rfl⟩
        exact mem_iUnion.2 ⟨o.1.1, τ, Ioo_subset_Icc_self
          (S.Icc_subset_Ioo _ ((S.isCuts o.1).Icc_subset o.2 hτ)), rfl⟩
    · rintro p
      exact (image_mono ((lowerArc_subset _ _).trans (hd8 _))).trans (S.drawn_subset_shadow p.1)
    · intro z hz
      rcases S.shadow_subset hz with h | h
      · obtain ⟨o, ho⟩ := mem_iUnion.1 h
        exact Or.inl (mem_iUnion.2 ⟨Sum.inr o, ho⟩)
      · obtain ⟨x, w, hw, rfl⟩ := mem_iUnion.1 h
        rcases drawn_subset_arcs _ hw with h' | h' <;> obtain ⟨r, hr⟩ := mem_iUnion.1 h'
        · exact Or.inr (mem_iUnion.2 ⟨⟨x, r⟩, mem_image_of_mem _ hr⟩)
        · exact Or.inl (mem_iUnion.2 ⟨Sum.inl ⟨x, r⟩, mem_image_of_mem _ hr⟩)
  · refine Subset.antisymm ?_ (union_subset ?_ ?_)
    · rintro z ⟨hz, hz'⟩
      obtain ⟨i, hi⟩ := mem_iUnion.1 hz
      obtain ⟨j, hj⟩ := mem_iUnion.1 hz'
      have toEnds : ∀ (x : X) (w : ℂ), w ∈ ends (S.turn x) (S.num x) →
          S.place x w ∈ range fun p : Fin (g + 1) × Bool => upE (eU.symm p.1) p.2 := by
        rintro x _ ⟨q, rfl⟩
        obtain ⟨⟨p, b⟩, hp⟩ := hends.superset ⟨(⟨x, q.1⟩, q.2), rfl⟩
        exact ⟨(eU p, b), (congrArg (upE · b) (eU.symm_apply_apply p)).trans hp⟩
      change z ∈ up (eU.symm i) at hi
      change z ∈ low (eL.symm j) at hj
      obtain ⟨w, hw, rfl⟩ := hj
      set q := eL.symm j
      rcases hp : eU.symm i with p | o <;> rw [hp] at hi
      · obtain ⟨w', hw', h⟩ : S.place q.1 w ∈ S.place p.1 '' upperArc (S.turn p.1) p.2 := hi
        have hxy : p.1 = q.1 := S.eq_of_place_eq
          (hd8 _ (openCore_subset_drawn _ (upperArc_subset _ _ hw')))
          (hd8 _ (lowerArc_subset _ _ hw)) h
        obtain ⟨x, r⟩ := p
        obtain ⟨y, r'⟩ := q
        subst hxy
        obtain rfl := (S.place x).injective h
        rcases lowerArc_inter_upperArc _ r' r ⟨hw, hw'⟩ with h0 | h0
        · exact Or.inr ⟨x, congrArg (S.place x) h0.symm⟩
        · exact Or.inl (toEnds x _ h0)
      · obtain ⟨r, rfl⟩ := hlong_core o q.1 w (lowerArc_subset _ _ hw) hi
        exact Or.inl (toEnds _ _ (stemEnd_mem_ends _ r))
    · rintro _ ⟨⟨i, b⟩, rfl⟩
      refine ⟨mem_iUnion.2 ⟨i, ?_⟩, ?_⟩
      · cases b
        · exact (data.isArc_upper i).left_mem
        · exact (data.isArc_upper i).right_mem
      · obtain ⟨⟨j, b'⟩, hj⟩ := data.ends_eq.subset ⟨(i, b), rfl⟩
        refine mem_iUnion.2 ⟨j, ?_⟩
        change data.upperEnd i b ∈ data.lower j
        dsimp only at hj
        rw [← hj]
        cases b'
        · exact (data.isArc_lower j).left_mem
        · exact (data.isArc_lower j).right_mem
    · rintro _ ⟨x, rfl⟩
      refine ⟨mem_iUnion.2 ⟨eU (Sum.inl ⟨x, .east⟩), ?_⟩,
        mem_iUnion.2 ⟨eL ⟨x, .cross⟩, ?_⟩⟩
      · change S.place x 0 ∈ up (eU.symm _)
        rw [eU.symm_apply_apply]
        exact mem_image_of_mem _ (zero_mem_east _)
      · change S.place x 0 ∈ low (eL.symm _)
        rw [eL.symm_apply_apply]
        exact mem_image_of_mem _ (zero_mem_cross _)

end CutSystem

end FloerAnalysis.BDC
