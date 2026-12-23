import Canon.CobordismLow.DimensionTwo.Proofs.Generation.Filtration
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Model.ExchangeEdge
import Canon.Lemmas.CobordismLow.Sites.StrandLevels

/-!
# The sheets of the saddle passing a cusp

Two heights which do not occur over a box cut the member there into three sheets.  Some of them,
each with a label, make a labelled bordism of saddles only; label maps and index maps take it to
the bordism of the sheets over the smaller box.  The grids of the strands have their lines and
levels among three lines and two levels, or moving from some of them to others.

## Main definitions

* `CobordismLow.Sites.Exchange.band`, `kept`: the sheets, and those with a label.
* `CobordismLow.Sites.Exchange.IsStrip`: two heights which do not occur over a box.
* `CobordismLow.Sites.Exchange.strandGrid`: the grids of the strands.
* `CobordismLow.Sites.Exchange.keptMember`: the labelled bordism of some sheets.

## Main results

* `CobordismLow.Sites.Exchange.isAdmissible_kept`: the sheets are admissible.
* `CobordismLow.Sites.Exchange.map_keptMember`, `map_simplex_keptMember`: their images.
-/

open CategoryTheory Simplicial Opposite Set Function HigherCat Canon.Bordism
open CobordismLow.DimensionTwo CobordismLow.DimensionTwo.Framed

noncomputable section

namespace CobordismLow.Sites.Exchange

variable {P : Type} [TopologicalSpace P] {r s : C(P, ℝ)} {M : C(P, Fin 2 → Fin 2 → ℝ)}
  {k k' : Fin 2 → ℕ} {D : MovingGrid P k} {D' : MovingGrid P k'} {c c' : C(P, ℝ)}
  {lo hi lo' hi' : ℝ}

/-- The points whose turned height lies in one of the three parts of the cut line. -/
def band (c : C(P, ℝ)) (lo hi : ℝ) (i : Fin 3) : Set ((Fin 2 → ℝ) × P) :=
  {q | c q.2 * q.1 1 ∈ cutLine lo hi i}

/-- The turned height is continuous. -/
theorem continuous_turn (c : C(P, ℝ)) : Continuous fun q : (Fin 2 → ℝ) × P ↦ c q.2 * q.1 1 :=
  (c.continuous.comp continuous_snd).mul ((continuous_apply 1).comp continuous_fst)

/-- The sheets which have a label. -/
def kept {m : ℕ} (c : C(P, ℝ)) (lo hi : ℝ) (f : Fin 3 → Option (Fin m)) (i : Fin 3) :
    Set ((Fin 2 → ℝ) × P) :=
  {q | q ∈ band c lo hi i ∧ f i ≠ none}

variable (r s) in
/-- Two ordered heights which do not occur in a box in the strip between minus two and two. -/
structure IsStrip (D : MovingGrid P k) (c : C(P, ℝ)) (lo hi : ℝ) : Prop where
  /-- The heights are ordered. -/
  le : lo ≤ hi
  /-- The box lies between minus two and two, in the strip. -/
  box : ∀ q : (Fin 2 → ℝ) × P, times r s q ∈ D.span q.2 →
    |q.1 0| ≤ 2 ∧ |time (r q.2) (s q.2) (q.1 0) (q.1 1)| < 1 / 400
  /-- The heights do not occur. -/
  ne : ∀ q : (Fin 2 → ℝ) × P, times r s q ∈ D.span q.2 →
    c q.2 * q.1 1 ≠ lo ∧ c q.2 * q.1 1 ≠ hi

/-- In such a box every point lies in exactly one sheet. -/
theorem IsStrip.exists_mem_band (h : IsStrip r s D c lo hi) {q : (Fin 2 → ℝ) × P}
    (hq : times r s q ∈ D.span q.2) : ∃ i, q ∈ band c lo hi i :=
  exists_mem_cutLine (h.ne q hq).1 (h.ne q hq).2

/-- **Some of the sheets are admissible** when no fold point of them lies over the lines and, if
the origin is in one of them, its level lies over no interval of the last time. -/
theorem isAdmissible_kept {m : ℕ} {f : Fin 3 → Option (Fin m)}
    (hM : ∀ p, LinearIndependent ℝ (M p)) (hr : ∀ p, r p = 1) (hs : ∀ p, |s p| ≤ 1)
    (h : IsStrip r s D c lo hi)
    (hslope : ∀ q i, times r s q ∈ D.span q.2 → q ∈ band c lo hi i → f i ≠ none →
      ∀ j, q.1 0 ∈ Icc (D.lo 0 j q.2) (D.hi 0 j q.2) →
        slopeY 1 (s q.2) (q.1 0) (q.1 1) ≠ 0)
    (hzero : ∀ p i, times r s (0, p) ∈ D.span p → ((0 : Fin 2 → ℝ), p) ∈ kept c lo hi f i →
      ∀ j, (0 : ℝ) ∉ Icc (D.lo 1 j p) (D.hi 1 j p)) :
    IsAdmissible r s M D (kept c lo hi f) where
  frame_indep := hM
  isOpen i := by
    by_cases hf : f i = none
    · rw [show kept c lo hi f i = ∅ from Set.eq_empty_of_forall_notMem fun q hq ↦ hq.2 hf]
      exact isOpen_empty
    · rw [show kept c lo hi f i = band c lo hi i from Set.ext fun q ↦ and_iff_left hf]
      exact (isOpen_cutLine lo hi i).preimage (continuous_turn c)
  eq_of_mem hq hq' := eq_of_mem_cutLine h.le hq.1 hq'.1
  mem_of_closure {q i} hq hspan := by
    by_cases hf : f i = none
    · rw [show kept c lo hi f i = ∅ from Set.eq_empty_of_forall_notMem fun q hq ↦ hq.2 hf,
        closure_empty] at hq
      exact hq.elim
    · refine ⟨mem_cutLine_of_closure (h.ne q hspan).1 (h.ne q hspan).2 ?_, hf⟩
      exact (continuous_turn c).closure_preimage_subset _ (closure_mono (fun _ h ↦ h.1) hq)
  abs_le {q i} _ hq := by
    have h' := h.box q hq
    rw [hr] at h'
    exact abs_le_three (hs _) h'.1 h'.2
  slopeY_ne_zero {q i} hqi hq := by
    rw [hr]
    exact hslope q i hq hqi.1 hqi.2
  zero_notMem := hzero

/-- The box of a coarser grid is inside that of the finer one. -/
theorem span_subset_of_reindex {σ : ∀ d, Fin (k' d + 1) →o Fin (k d + 1)}
    (hI : ∀ d j p, D'.lo d j p = D.lo d (σ d j) p ∧ D'.hi d j p = D.hi d (σ d j) p) (p : P) :
    D'.span p ⊆ D.span p := fun t ht d ↦ by
  obtain ⟨h₁, h₂⟩ := ht d
  refine ⟨lt_of_le_of_lt ?_ h₁, lt_of_lt_of_le h₂ ?_⟩
  · rw [(hI d 0 p).1]
    exact D.monotone_lo d p (Fin.zero_le _)
  · rw [(hI d (Fin.last _) p).2]
    exact D.monotone_hi d p (Fin.le_last _)

/-- **The image of labelled sheets under maps of labels and intervals:** the sheets over the
coarser grid, each with the image of the label of the sheet it lies in. -/
theorem reindex_kept [T2Space P] {m m' : ℕ} [NeZero m] [NeZero m'] {f : Fin 3 → Option (Fin m)}
    {f' : Fin 3 → Option (Fin m')} (h : IsAdmissible r s M D (kept c lo hi f))
    (h' : IsAdmissible r s M D' (kept c' lo' hi' f')) (hS : IsStrip r s D c lo hi)
    (hS' : IsStrip r s D' c' lo' hi') {a : SimplexCategory}
    (g : C(Canon.TopologicalSimplex a.len, P)) (φ : Fin m → Option (Fin m'))
    (σ : ∀ d, Fin (k' d + 1) →o Fin (k d + 1))
    (hI : ∀ d j p, D'.lo d j p = D.lo d (σ d j) p ∧ D'.hi d j p = D.hi d (σ d j) p)
    (κ : Fin 3 → Fin 3)
    (hκ : ∀ q, times r s q ∈ D'.span q.2 → ∀ i, q ∈ band c' lo' hi' i →
      q ∈ band c lo hi (κ i) ∧ f' i = (f (κ i)).bind φ) :
    (h.labelled (fun i ↦ (f i).getD 0) g).reindex φ σ (𝟙 a) =
      h'.labelled (fun i ↦ (f' i).getD 0) g := by
  refine h.reindex_labelled h' _ _ _ g ?_ (span_subset_of_reindex hI) fun q hq β ↦ ?_
  · refine funext fun d ↦ IntervalFamily.ext (funext fun j ↦ funext fun x ↦ ?_)
      (funext fun j ↦ funext fun x ↦ ?_)
    · exact (hI d j (g x)).1.trans (by simp [IntervalGrid.reindex, IntervalFamily.reindex,
        Canon.TopologicalSimplex.map_id])
    · exact (hI d j (g x)).2.trans (by simp [IntervalGrid.reindex, IntervalFamily.reindex,
        Canon.TopologicalSimplex.map_id])
  constructor
  · rintro ⟨i, hφ, hi, hf⟩
    obtain ⟨i', hi'⟩ := hS'.exists_mem_band hq
    obtain ⟨hband, he⟩ := hκ q hq i' hi'
    obtain rfl := eq_of_mem_cutLine hS.le hi hband
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 hf
    have hβ : f' i' = some β := by
      rw [he, hx, Option.bind_some]
      simpa [hx] using hφ
    exact ⟨i', by simp [hβ], hi', by simp [hβ]⟩
  · rintro ⟨i', hβ, hi', hf⟩
    obtain ⟨hband, he⟩ := hκ q hq i' hi'
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 hf
    rw [hy] at he
    obtain ⟨x, hx, hxy⟩ := Option.bind_eq_some_iff.1 he.symm
    obtain rfl : y = β := by simpa [hy] using hβ
    exact ⟨κ i', by simpa [hx] using hxy, hband, by simp [hx]⟩

section Grid

variable {k : Fin 2 → ℕ} (s : C(P, ℝ)) (τ υ : C(P, unitInterval))

/-- The value part of the way from one number to another. -/
def between (t : C(P, unitInterval)) (u : ℝ) (w : C(P, ℝ)) : C(P, ℝ) :=
  ⟨fun p ↦ (1 - (t p : ℝ)) * u + (t p : ℝ) * w p, by fun_prop⟩

/-- Part of the way keeps the order. -/
theorem between_le {t : C(P, unitInterval)} {u u' : ℝ} {w w' : C(P, ℝ)} {p : P} (hu : u ≤ u')
    (hw : w p ≤ w' p) : between t u w p ≤ between t u' w' p :=
  add_le_add (mul_le_mul_of_nonneg_left hu (sub_nonneg.2 (t p).2.2))
    (mul_le_mul_of_nonneg_left hw (t p).2.1)

/-- The centre of a level part of the way to the level on the side of the sign. -/
def centre (i : Fin 2) : C(P, ℝ) :=
  between υ ((![-3 / 1600, 3 / 1600] : Fin 2 → ℝ) i) ((3 / 1600 : ℝ) • s)

/-- The grid of strands: lines part of the way from some to others, and levels part of the way to
the level on the side of the sign. -/
def strandGrid (l l' : Fin (k 0 + 1) →o Fin 3) (e : Fin (k 1 + 1) →o Fin 2) : MovingGrid P k where
  lo d := match d with
    | 0 => fun j ↦ between τ (lineLo (l j)) (ContinuousMap.const P (lineLo (l' j)))
    | 1 => fun j ↦ centre s υ (e j) - ContinuousMap.const P (1 / 1600)
  hi d := match d with
    | 0 => fun j ↦ between τ (lineHi (l j)) (ContinuousMap.const P (lineHi (l' j)))
    | 1 => fun j ↦ centre s υ (e j) + ContinuousMap.const P (1 / 1600)
  lo_lt_hi d := match d with
    | 0 => fun j p ↦ by
      obtain ⟨ht₀, ht₁⟩ := (τ p).2
      have h₁ := (monotone_lines.2.2 (l j)).1
      have h₂ := (monotone_lines.2.2 (l' j)).1
      rcases ht₀.lt_or_eq with ht | ht
      · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left h₁.le (sub_nonneg.2 ht₁))
          (mul_lt_mul_of_pos_left h₂ ht)
      · simp only [between, ContinuousMap.coe_mk, ← ht, zero_mul, add_zero, sub_zero, one_mul]
        exact h₁
    | 1 => fun j p ↦ by
      simp only [ContinuousMap.sub_apply, ContinuousMap.add_apply, ContinuousMap.const_apply]
      linarith
  monotone_lo d := match d with
    | 0 => fun p _ _ hj ↦ between_le (monotone_lines.1 (l.monotone hj))
      (monotone_lines.1 (l'.monotone hj))
    | 1 => fun p _ _ hj ↦ sub_le_sub_right (between_le
      (monotone_pair (by norm_num) (e.monotone hj)) le_rfl) _
  monotone_hi d := match d with
    | 0 => fun p _ _ hj ↦ between_le (monotone_lines.2.1 (l.monotone hj))
      (monotone_lines.2.1 (l'.monotone hj))
    | 1 => fun p _ _ hj ↦ add_le_add (between_le
      (monotone_pair (by norm_num) (e.monotone hj)) le_rfl) le_rfl

variable {s τ υ} {l l' : Fin (k 0 + 1) →o Fin 3} {e : Fin (k 1 + 1) →o Fin 2} {p : P}

/-- A number part of the way between bounded ones is bounded. -/
theorem between_mem_Icc {t : C(P, unitInterval)} {u a b : ℝ} {w : C(P, ℝ)} (hu : u ∈ Icc a b)
    (hw : w p ∈ Icc a b) : between t u w p ∈ Icc a b := by
  obtain ⟨h₀, h₁⟩ := (t p).2
  show (1 - (t p : ℝ)) * u + (t p : ℝ) * w p ∈ Icc a b
  exact ⟨by nlinarith [hu.1, hw.1], by nlinarith [hu.2, hw.2]⟩

/-- The lines of a strand grid lie within those it moves between. -/
theorem line_mem {a b : Fin 3} (hl : ∀ j, a ≤ l j ∧ l j ≤ b) (hl' : ∀ j, a ≤ l' j ∧ l' j ≤ b)
    (j : Fin (k 0 + 1)) : lineLo a ≤ (strandGrid s τ υ l l' e).lo 0 j p ∧
      (strandGrid s τ υ l l' e).hi 0 j p ≤ lineHi b := by
  obtain ⟨h₀, h₁⟩ := (τ p).2
  have a₁ := monotone_lines.1 (hl j).1
  have a₂ := monotone_lines.1 (hl' j).1
  have b₁ := monotone_lines.2.1 (hl j).2
  have b₂ := monotone_lines.2.1 (hl' j).2
  constructor
  · show lineLo a ≤ (1 - (τ p : ℝ)) * _ + (τ p : ℝ) * _
    simp only [ContinuousMap.const_apply]
    nlinarith
  · show (1 - (τ p : ℝ)) * _ + (τ p : ℝ) * _ ≤ lineHi b
    simp only [ContinuousMap.const_apply]
    nlinarith

/-- A line of a grid which does not move. -/
theorem line_eq (j : Fin (k 0 + 1)) : (strandGrid s τ υ l l e).lo 0 j p = lineLo (l j) ∧
    (strandGrid s τ υ l l e).hi 0 j p = lineHi (l j) := by
  constructor
  · show (1 - (τ p : ℝ)) * _ + (τ p : ℝ) * _ = lineLo (l j)
    simp only [ContinuousMap.const_apply]
    ring
  · show (1 - (τ p : ℝ)) * _ + (τ p : ℝ) * _ = lineHi (l j)
    simp only [ContinuousMap.const_apply]
    ring

/-- The centres of the levels stay between those far from zero. -/
theorem centre_mem (hs : |s p| ≤ 1) (i : Fin 2) :
    centre s υ i p ∈ Icc (-3 / 1600 : ℝ) (3 / 1600) := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 hs
  refine between_mem_Icc (by fin_cases i <;> norm_num) ?_
  simp only [ContinuousMap.smul_apply, smul_eq_mul]
  exact ⟨by linarith, by linarith⟩

/-- The times in the box of a strand grid. -/
theorem mem_span_strandGrid {t : Fin 2 → ℝ} {a b : Fin 3} (hl : ∀ j, a ≤ l j ∧ l j ≤ b)
    (hl' : ∀ j, a ≤ l' j ∧ l' j ≤ b) (hs : |s p| ≤ 1)
    (ht : t ∈ (strandGrid s τ υ l l' e).span p) :
    t 0 ∈ Ioo (lineLo a) (lineHi b) ∧ |t 0| ≤ 2 ∧ |t 1| < 1 / 400 := by
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := Fin.forall_fin_two.1 ht
  have hx : t 0 ∈ Ioo (lineLo a) (lineHi b) :=
    ⟨(line_mem hl hl' _).1.trans_lt h₁, h₂.trans_le (line_mem hl hl' _).2⟩
  have c₁ := (centre_mem (υ := υ) hs (e 0)).1
  have c₂ := (centre_mem (υ := υ) hs (e (Fin.last _))).2
  change centre s υ (e 0) p - 1 / 1600 < t 1 at h₃
  change t 1 < centre s υ (e (Fin.last _)) p + 1 / 1600 at h₄
  refine ⟨hx, abs_le.2 ⟨?_, ?_⟩, abs_lt.2 ⟨by linarith, by linarith⟩⟩
  · linarith [(monotone_lines.2.2 a).2.1, hx.1]
  · linarith [(monotone_lines.2.2 b).2.2, hx.2]

/-- When the levels do not move no interval of the last time contains zero. -/
theorem zero_notMem_strandGrid (hυ : (υ p : ℝ) = 0) (j : Fin (k 1 + 1)) :
    (0 : ℝ) ∉ Icc ((strandGrid s τ υ l l' e).lo 1 j p) ((strandGrid s τ υ l l' e).hi 1 j p) := by
  show (0 : ℝ) ∉ Icc (centre s υ (e j) p - 1 / 1600) (centre s υ (e j) p + 1 / 1600)
  have h : centre s υ (e j) p = (![-3 / 1600, 3 / 1600] : Fin 2 → ℝ) (e j) := by
    show (1 - (υ p : ℝ)) * _ + (υ p : ℝ) * _ = _
    rw [hυ]
    ring
  rw [h]
  generalize e j = i
  fin_cases i <;> norm_num

/-- At the end of the way the last time has the sign. -/
theorem pos_of_mem_span (hsign : s p = 1 ∨ s p = -1) (hυ : (υ p : ℝ) = 1) {t : Fin 2 → ℝ}
    (ht : t ∈ (strandGrid s τ υ l l' e).span p) : 1 / 800 < s p * t 1 := by
  obtain ⟨-, h₃, h₄⟩ := Fin.forall_fin_two.1 ht
  have h : ∀ i, centre s υ i p = 3 / 1600 * s p := fun i ↦ by
    show (1 - (υ p : ℝ)) * _ + (υ p : ℝ) * ((3 / 1600 : ℝ) • s) p = _
    rw [hυ]
    simp
  change centre s υ (e 0) p - 1 / 1600 < t 1 at h₃
  change t 1 < centre s υ (e (Fin.last _)) p + 1 / 1600 at h₄
  rw [h] at h₃ h₄
  rcases hsign with hp | hp <;> rw [hp] at h₃ h₄ ⊢ <;> linarith

end Grid

section Member

variable {n n' : ℕ} {K K' : Fin 2 → SimplexCategory} {v : Fin 2 → Fin 2 → ℝ}

/-- The labelled bordism of some sheets over the simplex, in the bordisms of saddles. -/
def keptMember {m : ℕ} [NeZero m] {s c : C(Canon.TopologicalSimplex n, ℝ)}
    {D : MovingGrid (Canon.TopologicalSimplex n) fun d ↦ (K d).len}
    {f : Fin 3 → Option (Fin m)}
    (h : IsAdmissible (ContinuousMap.const _ 1) s (ContinuousMap.const _ v) D (kept c lo hi f))
    (hs : ∀ x, |s x| ≤ 1) :
    (Generation.saddleSub.toDiagram.obj (Local.Index.mk m K)) _⦋n⦌ :=
  ⟨h.labelled (a := ⦋n⦌) (fun i ↦ (f i).getD 0) (ContinuousMap.id _),
    h.hasCriticalPointsIn _ fun x _ _ _ ↦ ⟨hs x, fun _ hJ ↦ Or.inr hJ⟩⟩

/-- The map of labels of a map of finite pointed sets. -/
def labelFun {m m' : ℕ} (φ : @Quiver.Hom SegalGamma _ m m') : Fin m → Option (Fin m') :=
  (Bridge.toCanonGamma.map φ).toFun

variable {m : ℕ} [NeZero m] {s c c' : C(Canon.TopologicalSimplex n, ℝ)}
  {D : MovingGrid (Canon.TopologicalSimplex n) fun d ↦ (K d).len} {f : Fin 3 → Option (Fin m)}
  {h : IsAdmissible (ContinuousMap.const _ 1) s (ContinuousMap.const _ v) D (kept c lo hi f)}
  {hs : ∀ x, |s x| ≤ 1}

/-- **Labelled sheets go to labelled sheets** under the maps of labels and of indices. -/
theorem map_keptMember {m' : ℕ} [NeZero m']
    {D' : MovingGrid (Canon.TopologicalSimplex n) fun d ↦ (K' d).len}
    {f' : Fin 3 → Option (Fin m')}
    (h' : IsAdmissible (ContinuousMap.const _ 1) s (ContinuousMap.const _ v) D'
      (kept c' lo' hi' f'))
    (hS : IsStrip (ContinuousMap.const _ 1) s D c lo hi)
    (hS' : IsStrip (ContinuousMap.const _ 1) s D' c' lo' hi')
    (φ : @Quiver.Hom SegalGamma _ m m') (σ : K' ⟶ K)
    (hI : ∀ d j p, D'.lo d j p = D.lo d ((σ d).toOrderHom j) p ∧
      D'.hi d j p = D.hi d ((σ d).toOrderHom j) p)
    (κ : Fin 3 → Fin 3)
    (hκ : ∀ q, times (ContinuousMap.const _ 1) s q ∈ D'.span q.2 → ∀ i,
      q ∈ band c' lo' hi' i → q ∈ band c lo hi (κ i) ∧ f' i = (f (κ i)).bind (labelFun φ)) :
    (Generation.saddleSub.toDiagram.map
        ((φ, σ.op) : Local.Index.mk m K ⟶ Local.Index.mk m' K')).app (op ⦋n⦌) (keptMember h hs) =
      keptMember h' hs :=
  Subtype.ext ((Opens.fieldBord_map_apply _ _).trans
    (reindex_kept h h' hS hS' _ (labelFun φ) _ hI κ hκ))

/-- Labelled sheets go to labelled sheets along maps of simplices of parameters. -/
theorem map_simplex_keptMember (θ : ⦋n'⦌ ⟶ ⦋n⦌) {s' c'' : C(Canon.TopologicalSimplex n', ℝ)}
    {D' : MovingGrid (Canon.TopologicalSimplex n') fun d ↦ (K d).len}
    (h' : IsAdmissible (ContinuousMap.const _ 1) s' (ContinuousMap.const _ v) D'
      (kept c'' lo hi f))
    (hs' : ∀ x, |s' x| ≤ 1)
    (es : ∀ x, s (Canon.TopologicalSimplex.map θ x) = s' x)
    (ec : ∀ x, c (Canon.TopologicalSimplex.map θ x) = c'' x)
    (hI : ∀ d j x, D.lo d j (Canon.TopologicalSimplex.map θ x) = D'.lo d j x ∧
      D.hi d j (Canon.TopologicalSimplex.map θ x) = D'.hi d j x) :
    (Generation.saddleSub.toDiagram.obj (Local.Index.mk m K)).map θ.op (keptMember h hs) =
      keptMember h' hs' := by
  refine Subtype.ext ((h.isPlaced.labelled_comp_map (fun _ ↦ (continuous_tag _).continuousOn)
    (ContinuousMap.id _) θ).symm.trans ?_)
  refine h.labelled_congr h' _ _ _ (fun _ ↦ rfl) es (fun _ ↦ rfl) ?_ (fun x ↦ ?_) fun i u x ↦ ?_
  · exact funext fun d ↦ IntervalFamily.ext (funext fun j ↦ funext fun x ↦ (hI d j x).1)
      (funext fun j ↦ funext fun x ↦ (hI d j x).2)
  · refine Set.ext fun t ↦ forall_congr' fun d ↦ ?_
    simp only [ContinuousMap.comp_apply, ContinuousMap.id_apply, (hI d 0 x).1,
      (hI d (Fin.last _) x).2]
  · simp only [kept, band, mem_ofPred_eq, ContinuousMap.comp_apply, ContinuousMap.id_apply, ec]

end Member

end CobordismLow.Sites.Exchange
