import Canon.CobordismGeneral.Generation.Proofs.Configuration.PairGrid
import Canon.CobordismGeneral.Values.Proofs.Forced.MirroredMember
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.Configuration

/-!
# Plane grids across which a zigzag is transverse

A grid in a plane of two times is transverse to a curve, the graph of a function of the first
time, when the curve stays away from the intervals of the first time over the box and its critical
values from those of the second.  Faces and the reflection in the first time keep this.  All faces
of the configuration of a cancelling pair are transverse to the standard cubic, so are those of
the long box while the cubic loses its turns and those of the corner while it moves to one which
is its own reflection.

## Main definitions

* `CobordismGeneral.Values.IsTransverse D f`: transversality, with `reflectGrid`, `wholeGrid`.
* `CobordismGeneral.Values.bendingCubic`, `centredGrid`, `centredProfile`: the two paths.

## Main results

* `CobordismGeneral.Values.IsTransverse.reflect`.
* `CobordismGeneral.Values.isTransverse_pairRegion`, `isTransverse_mirrorRegion`,
  `isTransverse_bending`, `isTransverse_centred`: the instances.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism CobordismLow
open CobordismLow.Sites (pairGrid pairProfile)
open CobordismGeneral.Generation (colour faceGrid isSome_colour_iff pairGrid_bounds)
open scoped ContDiff

noncomputable section

namespace CobordismGeneral.Values

variable {P : Type} [TopologicalSpace P] {k k' : Fin 2 → ℕ}

/-- Over the box of the grid the graph of `f` stays away from the intervals of the first time and
its critical values from those of the second, and it is near the box. -/
structure IsTransverse (D : MovingGrid P k) (f : ℝ × P → ℝ) : Prop where
  /-- Away from the intervals of the first time. -/
  first : ∀ y p t, t ∈ D.span p → t 0 ∈ Icc (D.lo 0 y p) (D.hi 0 y p) →
    1 / 100 ≤ |t 1 - f (t 0, p)|
  /-- Critical values away from the intervals of the second time. -/
  second : ∀ y p t, t ∈ D.span p → t 1 ∈ Icc (D.lo 1 y p) (D.hi 1 y p) →
    deriv (fun X ↦ f (X, p)) (t 0) = 0 → 1 / 100 ≤ |t 1 - f (t 0, p)|
  /-- Near the box. -/
  bound : ∀ p t, t ∈ D.span p → |t 1 - f (t 0, p)| ≤ 45

/-- The reflection of the first time, reversing its intervals. -/
def reflectGrid (D : MovingGrid P k) : MovingGrid P k where
  lo
    | 0, y => -D.hi 0 y.rev
    | 1, y => D.lo 1 y
  hi
    | 0, y => -D.lo 0 y.rev
    | 1, y => D.hi 1 y
  lo_lt_hi
    | 0, y, s => neg_lt_neg (D.lo_lt_hi 0 y.rev s)
    | 1, y, s => D.lo_lt_hi 1 y s
  monotone_lo
    | 0, s => fun _ _ h ↦ neg_le_neg (D.monotone_hi 0 s (Fin.rev_le_rev.2 h))
    | 1, s => D.monotone_lo 1 s
  monotone_hi
    | 0, s => fun _ _ h ↦ neg_le_neg (D.monotone_lo 0 s (Fin.rev_le_rev.2 h))
    | 1, s => D.monotone_hi 1 s

/-- Grids with equal intervals are equal. -/
theorem movingGrid_ext {D D' : MovingGrid P k}
    (h : ∀ r y, D.lo r y = D'.lo r y ∧ D.hi r y = D'.hi r y) : D = D' := by
  obtain ⟨lo, hi, _, _, _⟩ := D
  obtain ⟨lo', hi', _, _, _⟩ := D'
  obtain rfl : lo = lo' := funext fun r ↦ funext fun y ↦ (h r y).1
  obtain rfl : hi = hi' := funext fun r ↦ funext fun y ↦ (h r y).2
  rfl

/-- A face of a reflected grid is the reflected face with reversed vertices. -/
theorem reindex_reflectGrid (D : MovingGrid P k) (θ θ' : ∀ r, Fin (k' r + 1) →o Fin (k r + 1))
    (h₀ : ∀ y, θ' 0 y.rev = (θ 0 y).rev) (h₁ : θ' 1 = θ 1) :
    (reflectGrid D).reindex θ = reflectGrid (D.reindex θ') := by
  refine movingGrid_ext (Fin.forall_fin_two.2 ⟨fun y ↦ ?_, fun y ↦ ?_⟩)
  · exact ⟨congrArg (fun i ↦ -D.hi 0 i) (h₀ y).symm, congrArg (fun i ↦ -D.lo 0 i) (h₀ y).symm⟩
  · exact ⟨congrArg (fun φ : Fin _ →o Fin _ ↦ D.lo 1 (φ y)) h₁.symm,
      congrArg (fun φ : Fin _ →o Fin _ ↦ D.hi 1 (φ y)) h₁.symm⟩

/-- **The reflection keeps transversality.** -/
theorem IsTransverse.reflect {D : MovingGrid P k} {f : ℝ × P → ℝ} (h : IsTransverse D f) :
    IsTransverse (reflectGrid D) fun x ↦ f (-x.1, x.2) := by
  have key : ∀ (p : P) (t : Fin 2 → ℝ), t ∈ (reflectGrid D).span p →
      (![-t 0, t 1] : Fin 2 → ℝ) ∈ D.span p := fun p t ht ↦ Fin.forall_fin_two.2
    ⟨⟨lt_neg.1 (show t 0 < -D.lo 0 (Fin.last (k 0)).rev p from (ht 0).2) |>.trans_le'
        (by simp), (neg_lt.1 (show -D.hi 0 (0 : Fin (k 0 + 1)).rev p < t 0 from
          (ht 0).1)).trans_le (by simp)⟩, ht 1⟩
  refine ⟨fun y p t ht hy ↦ ?_, fun y p t ht hy hd ↦ ?_, fun p t ht ↦ h.bound p _ (key p t ht)⟩
  · refine h.first y.rev p _ (key p t ht) ⟨?_, ?_⟩
    · exact le_neg.1 (show t 0 ≤ -D.lo 0 y.rev p from hy.2)
    · exact neg_le.1 (show -D.hi 0 y.rev p ≤ t 0 from hy.1)
  · refine h.second y p _ (key p t ht) hy ?_
    have e := deriv_comp_neg (f := fun X ↦ f (X, p)) (x := t 0)
    rw [hd] at e
    exact neg_eq_zero.1 e.symm

/-- The intervals of one direction made the whole span, the others kept. -/
def wholeGrid (D : MovingGrid P k) (s : Fin 2) : MovingGrid P k where
  lo r y := if r = s then D.lo r 0 else D.lo r y
  hi r y := if r = s then D.hi r (Fin.last _) else D.hi r y
  lo_lt_hi r y p := by
    split_ifs
    · exact ((D.lo_lt_hi r 0 p).trans_le (D.monotone_hi r p (Fin.le_last _)))
    · exact D.lo_lt_hi r y p
  monotone_lo r p _ _ h := by
    dsimp only
    split_ifs
    exacts [le_rfl, D.monotone_lo r p h]
  monotone_hi r p _ _ h := by
    dsimp only
    split_ifs
    exacts [le_rfl, D.monotone_hi r p h]

/-- Whole intervals have the same ends. -/
theorem wholeGrid_ends (D : MovingGrid P k) (s r : Fin 2) (p : P) :
    D.lo r 0 p = (wholeGrid D s).lo r 0 p ∧
      D.hi r (Fin.last _) p = (wholeGrid D s).hi r (Fin.last _) p := by
  simp only [wholeGrid]
  split_ifs <;> exact ⟨rfl, rfl⟩

/-- Whole intervals have the same span. -/
theorem span_wholeGrid (D : MovingGrid P k) (s : Fin 2) (p : P) :
    (wholeGrid D s).span p = D.span p := by
  ext t
  refine forall_congr' fun r ↦ ?_
  rw [← (wholeGrid_ends D s r p).1, ← (wholeGrid_ends D s r p).2]

/-- A transverse grid with the second intervals whole is transverse where the curve has no turn
near the box. -/
theorem IsTransverse.wholeSecond {D : MovingGrid P k} {f : ℝ × P → ℝ} (h : IsTransverse D f)
    (hturn : ∀ p t, t ∈ D.span p → deriv (fun X ↦ f (X, p)) (t 0) = 0 →
      1 / 100 ≤ |t 1 - f (t 0, p)|) : IsTransverse (wholeGrid D 1) f where
  first y p t ht hy := h.first y p t (span_wholeGrid D 1 p ▸ ht) hy
  second _ p t ht _ := hturn p t (span_wholeGrid D 1 p ▸ ht)
  bound p t ht := h.bound p t (span_wholeGrid D 1 p ▸ ht)

/-- A grid whose box the curve misses is transverse with either intervals whole. -/
theorem isTransverse_wholeGrid_of_missed {D : MovingGrid P k} {f : ℝ × P → ℝ} (s : Fin 2)
    (h : IsTransverse D f) (hmiss : ∀ p t, t ∈ D.span p → 1 / 100 ≤ |t 1 - f (t 0, p)|) :
    IsTransverse (wholeGrid D s) f where
  first _ p t ht _ := hmiss p t (span_wholeGrid D s p ▸ ht)
  second _ p t ht _ _ := hmiss p t (span_wholeGrid D s p ▸ ht)
  bound p t ht := h.bound p t (span_wholeGrid D s p ▸ ht)

/-! ### The standard cubic -/

/-- The standard cubic as a curve. -/
def cubic {Q : Type} (x : ℝ × Q) : ℝ := pairProfile 0 x.1

/-- The straightening of the cubic. -/
def bendingCubic (x : ℝ × unitInterval) : ℝ := pairProfile x.2 x.1

/-- Far on the left the profiles are far below the box. -/
theorem pairProfile_le_of_le {t X : ℝ} (h0 : 0 ≤ t) (hX : X ≤ -3) : pairProfile t X ≤ -4 := by
  rw [pairProfile]
  nlinarith [mul_nonneg h0 (neg_nonneg.2 (hX.trans (by norm_num : (-3 : ℝ) ≤ 0))),
    mul_nonneg (sub_nonneg.2 hX) (sq_nonneg X)]

/-- Far on the right the profiles are far above the box. -/
theorem le_pairProfile_of_le {t X : ℝ} (h0 : 0 ≤ t) (hX : 3 ≤ X) : 4 ≤ pairProfile t X := by
  rw [pairProfile]
  nlinarith [mul_nonneg h0 (le_trans (by norm_num : (0 : ℝ) ≤ 3) hX),
    mul_nonneg (sub_nonneg.2 hX) (sq_nonneg X)]

/-- Right of minus two the standard cubic is at least minus one. -/
theorem neg_one_le_pairProfile {X : ℝ} (hX : -2 ≤ X) : -1 ≤ pairProfile 0 X := by
  rw [pairProfile]
  nlinarith [mul_nonneg (sq_nonneg (X - 1)) (neg_le_iff_add_nonneg.1 hX)]

/-- Left of two the standard cubic is at most one. -/
theorem pairProfile_le_one {X : ℝ} (hX : X ≤ 2) : pairProfile 0 X ≤ 1 := by
  rw [pairProfile]
  nlinarith [mul_nonneg (sq_nonneg (X + 1)) (sub_nonneg.2 hX)]

/-- Over the first cut the standard cubic is at least one half. -/
theorem half_le_pairProfile {X : ℝ} (h₁ : -1 ≤ X) (h₂ : X ≤ -3 / 8) :
    1 / 2 ≤ pairProfile 0 X := by
  rw [pairProfile]
  nlinarith [mul_nonneg (sub_nonneg.2 h₂) (neg_le_iff_add_nonneg.1 h₁)]

/-- From the second cut to just right of one the standard cubic is at most one twentieth. -/
theorem pairProfile_le_twentieth {X : ℝ} (h₁ : -1 / 32 ≤ X) (h₂ : X ≤ 65 / 64) :
    pairProfile 0 X ≤ 1 / 20 := by
  rw [pairProfile]
  nlinarith [mul_nonneg (sub_nonneg.2 h₁) (sub_nonneg.2 h₂)]

/-- Over the box a profile is near it. -/
theorem abs_pairProfile_le {t X : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hX : |X| ≤ 4) :
    |pairProfile t X| ≤ 38 := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 hX
  rw [pairProfile, abs_le]
  constructor <;>
    nlinarith [mul_nonneg (sub_nonneg.2 h₁) (sub_nonneg.2 h₂),
      mul_nonneg (mul_nonneg (sub_nonneg.2 h₁) (sub_nonneg.2 h₂)) (sub_nonneg.2 h₁),
      mul_nonneg (mul_nonneg (sub_nonneg.2 h₁) (sub_nonneg.2 h₂)) (sub_nonneg.2 h₂),
      mul_nonneg ht.1 (sub_nonneg.2 h₁), mul_nonneg ht.1 (sub_nonneg.2 h₂),
      mul_nonneg (sub_nonneg.2 ht.2) (sub_nonneg.2 h₁),
      mul_nonneg (sub_nonneg.2 ht.2) (sub_nonneg.2 h₂)]

/-- Right of two the standard cubic is at least one. -/
theorem one_le_pairProfile {X : ℝ} (hX : 2 ≤ X) : 1 ≤ pairProfile 0 X := by
  rw [pairProfile]
  nlinarith [mul_nonneg (sq_nonneg (X + 1)) (sub_nonneg.2 hX)]

/-- The standard cubic is smooth, at every parameter. -/
theorem isSmoothAlongFibres_pairProfile {Q : Type} [TopologicalSpace Q] {t : Q → ℝ}
    (ht : Continuous t) :
    IsSmoothAlongFibres (fun x : ℝ × Q ↦ pairProfile (t x.2) x.1) univ :=
  IsSmoothAlongFibres.of_contDiff_param (g := fun z : ℝ × ℝ ↦ pairProfile z.2 z.1)
    (by unfold pairProfile; fun_prop) ht _

/-- The turns of the cubic are at plus and minus one. -/
theorem cubic_critical {Q : Type} {p : Q} {X : ℝ}
    (h : deriv (fun Y ↦ cubic (Y, p)) X = 0) :
    (X = 1 ∧ pairProfile 0 X = -1) ∨ (X = -1 ∧ pairProfile 0 X = 1) :=
  CobordismLow.Sites.pairProfile_zero_critical h

/-- Over the box the profiles are near it. -/
theorem abs_sub_pairProfile_le {t X T : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hX : X ∈ Icc (-4 : ℝ) 4)
    (hT : T ∈ Icc (-3 : ℝ) 3) : |T - pairProfile t X| ≤ 45 := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 (abs_pairProfile_le ht (abs_le.2 hX))
  exact abs_le.2 ⟨by linarith [hT.1], by linarith [hT.2]⟩

/-- The critical values of the cubic. -/
theorem cubic_critical_value {Q : Type} {p : Q} {X : ℝ}
    (h : deriv (fun Y ↦ cubic (Y, p)) X = 0) : cubic (X, p) = -1 ∨ cubic (X, p) = 1 :=
  (cubic_critical h).imp And.right And.right

/-! ### The configuration -/

/-- **The faces of the configuration are transverse to the cubic.** -/
theorem isTransverse_pairRegion {d : Local.Index 2}
    (z : Local.Index.mk 1 Local.pairIndex ⟶ d) (hz : Local.face z ∈ Local.pairRegion)
    (hl : (colour z).isSome) : IsTransverse (faceGrid (pairGrid P) z) cubic := by
  obtain ⟨⟨⟨g₁, g₂⟩, g₃⟩, g₄⟩ := hz
  have hlab := (isSome_colour_iff z).1 hl
  have hmem : ∀ r x, Local.vertexMap z r x ∈ (Local.face z).1 r := fun r x ↦
    Finset.mem_image_of_mem _ (Finset.mem_univ x)
  refine ⟨fun y p t ht hy ↦ ?_, fun y p t _ hy hd ↦ ?_, fun p t ht ↦ ?_⟩
  · have hT : t 1 ∈ Ioo ((![-3, 1 / 16, 2] : Fin 3 → ℝ) (Local.vertexMap z 1 0))
        ((![-2, 1 / 8, 3] : Fin 3 → ℝ) (Local.vertexMap z 1 (Fin.last _))) := ht 1
    have hX : t 0 ∈ Icc ((![-4, -5 / 8, -1 / 32, 3] : Fin 4 → ℝ) (Local.vertexMap z 0 y))
        ((![-3, -3 / 8, -1 / 64, 4] : Fin 4 → ℝ) (Local.vertexMap z 0 y)) := hy
    have hc := hmem 0 y
    have ha := hmem 1 0
    have hb := hmem 1 (Fin.last _)
    have hab := (Local.vertexMap z 1).monotone (Fin.zero_le (Fin.last _))
    generalize Local.vertexMap z 0 y = c at hX hc
    generalize Local.vertexMap z 1 0 = a at hT ha hab
    generalize Local.vertexMap z 1 (Fin.last _) = b at hT hb hab
    have no : ∀ {u : Fin 4} {v w : Fin 3}, c = u → a = v → b = w →
        Local.face z ∈ Local.avoiding (k := Local.pairIndex) ({u} : Finset (Fin 4))
          ({v, w} : Finset (Fin 3)) → False := by
      rintro u v w rfl rfl rfl h
      exact h ⟨hlab, Finset.singleton_subset_iff.2 hc,
        Finset.insert_subset ha (Finset.singleton_subset_iff.2 hb)⟩
    change Fin 4 at c
    change Fin 3 at a b
    simp only [cubic]
    fin_cases c
    · have hv := pairProfile_le_of_le (X := t 0) le_rfl hX.2
      fin_cases a <;> simp at hT <;> exact le_abs.2 (Or.inl (by linarith [hT.1]))
    · simp at hX
      have hv := half_le_pairProfile (X := t 0) (by linarith [hX.1]) (by linarith [hX.2])
      have hv' := pairProfile_le_one (X := t 0) (by linarith [hX.2])
      fin_cases a <;> fin_cases b <;> simp at hT <;>
        first
          | exact absurd hab (by decide)
          | exact (no rfl rfl rfl g₃).elim
          | exact (no rfl rfl rfl g₄).elim
          | exact le_abs.2 (Or.inl (by linarith [hT.1]))
          | exact le_abs.2 (Or.inr (by linarith [hT.2]))
    · simp at hX
      have hv := pairProfile_le_twentieth (X := t 0) (by linarith [hX.1]) (by linarith [hX.2])
      have hv' := neg_one_le_pairProfile (X := t 0) (by linarith [hX.1])
      fin_cases a <;> fin_cases b <;> simp at hT <;>
        first
          | exact absurd hab (by decide)
          | exact (no rfl rfl rfl g₁).elim
          | exact (no rfl rfl rfl g₂).elim
          | exact le_abs.2 (Or.inl (by linarith [hT.1]))
          | exact le_abs.2 (Or.inr (by linarith [hT.2]))
    · have hv := le_pairProfile_of_le (X := t 0) le_rfl hX.1
      fin_cases b <;> simp at hT <;> exact le_abs.2 (Or.inr (by linarith [hT.2]))
  · have hY : t 1 ∈ Icc ((![-3, 1 / 16, 2] : Fin 3 → ℝ) (Local.vertexMap z 1 y))
        ((![-2, 1 / 8, 3] : Fin 3 → ℝ) (Local.vertexMap z 1 y)) := hy
    generalize Local.vertexMap z 1 y = e at hY
    change Fin 3 at e
    rcases cubic_critical_value hd with hv | hv <;> rw [hv] <;> fin_cases e <;> simp at hY <;>
      first
        | exact le_abs.2 (Or.inl (by linarith [hY.1]))
        | exact le_abs.2 (Or.inr (by linarith [hY.2]))
  · exact abs_sub_pairProfile_le ⟨le_rfl, zero_le_one⟩
      ⟨((pairGrid_bounds _ (Local.vertexMap z 1 0) p).1.1.trans (ht 0).1.le),
        (ht 0).2.le.trans (pairGrid_bounds _ (Local.vertexMap z 1 0) p).1.2⟩
      ⟨((pairGrid_bounds (Local.vertexMap z 0 0) _ p).2.1.trans (ht 1).1.le),
        (ht 1).2.le.trans (pairGrid_bounds (Local.vertexMap z 0 0) _ p).2.2⟩

/-- **The faces of the mirrored configuration are transverse to the reflected cubic.** -/
theorem isTransverse_mirrorRegion {d : Local.Index 2}
    (z : Local.Index.mk 1 Local.pairIndex ⟶ d) (hz : Local.face z ∈ mirrorRegion)
    (hl : (colour z).isSome) :
    IsTransverse (faceGrid (reflectGrid (pairGrid P)) z) fun x ↦ cubic (-x.1, x.2) := by
  have h := (isTransverse_pairRegion (P := P) _ (face_revIndex_map_mem z hz) hl).reflect
  rwa [show faceGrid (reflectGrid (pairGrid P)) z = reflectGrid
    (faceGrid (pairGrid P) ((revIndex (0 : Fin 2)).map z :)) from
      reindex_reflectGrid _ _ _ (fun y ↦ ?_) rfl]
  change (Local.vertexMap z 0 y.rev.rev).rev = _
  rw [Fin.rev_rev]

/-- **The faces of the long box are transverse to the cubic while it straightens.** -/
theorem isTransverse_bending {k : Fin 2 → ℕ}
    (θ : ∀ r, Fin (k r + 1) →o Fin ((Local.pairIndex r).len + 1))
    (h₀ : ∀ y, θ 0 y = (0 : Fin 4) ∨ θ 0 y = (3 : Fin 4)) (h₁ : ∀ y, θ 1 y ≠ (1 : Fin 3)) :
    IsTransverse ((pairGrid unitInterval).reindex θ) bendingCubic := by
  have hspan : ∀ p : unitInterval, ∀ t ∈ ((pairGrid unitInterval).reindex θ).span p,
      t 0 ∈ Ioo (-4 : ℝ) 4 ∧ t 1 ∈ Ioo (-3 : ℝ) 3 := fun p t ht ↦ by
    obtain ⟨⟨g₁, -⟩, g₂, -⟩ := pairGrid_bounds (θ 0 0) (θ 1 0) p
    obtain ⟨⟨-, g₃⟩, -, g₄⟩ := pairGrid_bounds (θ 0 (Fin.last _)) (θ 1 (Fin.last _)) p
    exact ⟨⟨g₁.trans_lt (ht 0).1, (ht 0).2.trans_le g₃⟩,
      ⟨g₂.trans_lt (ht 1).1, (ht 1).2.trans_le g₄⟩⟩
  refine ⟨fun y p t ht hy ↦ ?_, fun y p t _ hy hd ↦ ?_, fun p t ht ↦ ?_⟩
  · obtain ⟨-, hb, hb'⟩ := hspan p t ht
    obtain ⟨hX, hX'⟩ : t 0 ∈ Icc ((![-4, -5 / 8, -1 / 32, 3] : Fin 4 → ℝ) (θ 0 y))
        ((![-3, -3 / 8, -1 / 64, 4] : Fin 4 → ℝ) (θ 0 y)) := hy
    simp only [bendingCubic]
    rcases h₀ y with e | e <;> rw [e] at hX hX' <;> simp at hX hX'
    · have hv := pairProfile_le_of_le (X := t 0) p.2.1 hX'
      exact le_abs.2 (Or.inl (by linarith))
    · have hv := le_pairProfile_of_le (X := t 0) p.2.1 hX
      exact le_abs.2 (Or.inr (by linarith))
  · obtain ⟨g₁, g₂⟩ := abs_le.1 (CobordismLow.Sites.pairProfile_critical (X := t 0) p.2.1 hd).1
    obtain ⟨hY, hY'⟩ : t 1 ∈ Icc ((![-3, 1 / 16, 2] : Fin 3 → ℝ) (θ 1 y))
        ((![-2, 1 / 8, 3] : Fin 3 → ℝ) (θ 1 y)) := hy
    have he := h₁ y
    generalize θ 1 y = e at hY hY' he
    change Fin 3 at e
    simp only [bendingCubic]
    fin_cases e <;> simp at hY hY' he
    · exact le_abs.2 (Or.inr (by linarith))
    · exact le_abs.2 (Or.inl (by linarith))
  · obtain ⟨hX, hT⟩ := hspan p t ht
    exact abs_sub_pairProfile_le p.2 ⟨hX.1.le, hX.2.le⟩ ⟨hT.1.le, hT.2.le⟩

/-- The straightened cubic has no turns. -/
theorem bendingCubic_one_not_critical {X : ℝ}
    (h : deriv (fun Y ↦ bendingCubic (Y, (1 : unitInterval))) X = 0) : False := by
  have h' : deriv (pairProfile 1) X = 0 := by simpa [bendingCubic] using h
  rw [(CobordismLow.Sites.iteratedDeriv_pairProfile 1 X).1] at h'
  nlinarith

/-! ### The corner -/

/-- The intervals of the symmetric corner, the first two cuts doubled. -/
def symmetricGrid : MovingGrid PUnit fun r ↦ (Local.pairIndex r).len :=
  Sites.Exchange.boxGrid PUnit
    (fun d ↦ match d with
      | 0 => (![-2, -2, -1 / 64, 3 / 2] : Fin 4 → ℝ)
      | 1 => (![-3, 1 / 16, 2] : Fin 3 → ℝ))
    (fun d ↦ match d with
      | 0 => (![-3 / 2, -3 / 2, 1 / 64, 2] : Fin 4 → ℝ)
      | 1 => (![-2, 1 / 8, 3] : Fin 3 → ℝ))
    (fun d ↦ match d with
      | 0 => fun j : Fin 4 ↦ by fin_cases j <;> norm_num
      | 1 => fun j : Fin 3 ↦ by fin_cases j <;> norm_num)
    (fun d ↦ match d with
      | 0 => CobordismLow.Sites.monotone_quad (by norm_num) (by norm_num) (by norm_num)
      | 1 => Sites.Exchange.monotone_triple (by norm_num) (by norm_num))
    (fun d ↦ match d with
      | 0 => CobordismLow.Sites.monotone_quad (by norm_num) (by norm_num) (by norm_num)
      | 1 => Sites.Exchange.monotone_triple (by norm_num) (by norm_num))

/-- The configuration moving to the symmetric corner. -/
def centredGrid : MovingGrid unitInterval fun r ↦ (Local.pairIndex r).len :=
  ((pairGrid PUnit).mix symmetricGrid).comap ⟨fun t ↦ (⟨⟩, t), by fun_prop⟩

/-- The cubic moving to the parabola with its minimum at zero. -/
def centredProfile (x : ℝ × unitInterval) : ℝ :=
  (1 - (x.2 : ℝ)) * pairProfile 0 (x.1 + x.2) +
    x.2 * ((x.1 + x.2 - 1) ^ 2 - 6 / 5)

/-- The centred profile is smooth. -/
theorem isSmoothAlongFibres_centredProfile : IsSmoothAlongFibres centredProfile univ :=
  IsSmoothAlongFibres.of_contDiff_param
    (g := fun z : ℝ × ℝ ↦ (1 - z.2) * pairProfile 0 (z.1 + z.2) +
      z.2 * ((z.1 + z.2 - 1) ^ 2 - 6 / 5))
    (by unfold pairProfile; fun_prop)
    (φ := fun p : unitInterval ↦ (p : ℝ)) continuous_subtype_val _

/-- On the way the centred profile turns only at the bottom of the corner. -/
theorem centredProfile_critical {p : unitInterval} {X : ℝ} (hX : -1 < X + p)
    (h : deriv (fun Y ↦ centredProfile (Y, p)) X = 0) :
    centredProfile (X, p) ∈ Icc (-6 / 5 : ℝ) (-1) := by
  obtain ⟨hs, hs'⟩ := p.2
  have hd : HasDerivAt (fun Y ↦ centredProfile (Y, p))
      ((1 - (p : ℝ)) * (3 * (X + p) ^ 2 / 2 - 3 * (1 - 2 * 0) / 2) +
        p * (2 * (X + p - 1))) X := by
    have h₁ := (CobordismLow.Sites.hasDerivAt_pairProfile 0 (X + p)).comp_add_const X (p : ℝ)
    have h₂ := ((((hasDerivAt_id X).add_const (p : ℝ)).sub_const 1).pow 2).sub_const (6 / 5)
    exact ((h₁.const_mul (1 - (p : ℝ))).add (h₂.const_mul (p : ℝ))).congr_deriv
      (by simp)
  rw [hd.deriv] at h
  have hpos : 0 < 3 * (1 - (p : ℝ)) * (X + p + 1) + 4 * p := by
    rcases hs.eq_or_lt with e | e
    · rw [← e] at hX ⊢
      nlinarith
    · nlinarith
  have hzero : X + (p : ℝ) - 1 = 0 := by
    refine (mul_eq_zero.1 (show (X + (p : ℝ) - 1) *
      (3 * (1 - (p : ℝ)) * (X + p + 1) + 4 * p) = 0 by linarith)).resolve_right hpos.ne'
  simp only [centredProfile, show X + (p : ℝ) = 1 by linarith, pairProfile]
  constructor <;> linarith

/-- **The faces of the corner are transverse while it moves.** -/
theorem isTransverse_centred {k : Fin 2 → ℕ}
    (θ : ∀ r, Fin (k r + 1) →o Fin ((Local.pairIndex r).len + 1))
    (h₀ : ∀ y, θ 0 y ≠ (0 : Fin 4)) (h₁ : ∀ y, θ 1 y ≠ (2 : Fin 3))
    (h₂ : (∀ y, θ 0 y ≠ (2 : Fin 4)) ∨ ∀ y, θ 1 y ≠ (0 : Fin 3)) :
    IsTransverse (centredGrid.reindex θ) centredProfile := by
  have hlo : ∀ p : unitInterval, ∀ t ∈ (centredGrid.reindex θ).span p,
      -1 < t 0 + (p : ℝ) ∧ t 0 + (p : ℝ) < 4 := fun p t ht ↦ by
    obtain ⟨hs, hs'⟩ := p.2
    have ha : (1 - (p : ℝ)) * (![-4, -5 / 8, -1 / 32, 3] : Fin 4 → ℝ) (θ 0 0) +
        p * (![-2, -2, -1 / 64, 3 / 2] : Fin 4 → ℝ) (θ 0 0) < t 0 := (ht 0).1
    have hb : t 0 < (1 - (p : ℝ)) * (![-3, -3 / 8, -1 / 64, 4] : Fin 4 → ℝ) (θ 0 (Fin.last _)) +
        p * (![-3 / 2, -3 / 2, 1 / 64, 2] : Fin 4 → ℝ) (θ 0 (Fin.last _)) := (ht 0).2
    have hu := h₀ 0
    generalize θ 0 0 = u at ha hu
    generalize θ 0 (Fin.last _) = v at hb
    change Fin 4 at u v
    constructor
    · fin_cases u <;> simp at ha hu <;> linarith
    · fin_cases v <;> simp at hb <;> linarith
  have hT : ∀ p : unitInterval, ∀ t ∈ (centredGrid.reindex θ).span p,
      -3 < t 1 ∧ t 1 < 1 / 8 := fun p t ht ↦ by
    have ha : (1 - (p : ℝ)) * (![-3, 1 / 16, 2] : Fin 3 → ℝ) (θ 1 0) +
        p * (![-3, 1 / 16, 2] : Fin 3 → ℝ) (θ 1 0) < t 1 := (ht 1).1
    have hb : t 1 < (1 - (p : ℝ)) * (![-2, 1 / 8, 3] : Fin 3 → ℝ) (θ 1 (Fin.last _)) +
        p * (![-2, 1 / 8, 3] : Fin 3 → ℝ) (θ 1 (Fin.last _)) := (ht 1).2
    have hv := h₁ (Fin.last _)
    generalize θ 1 0 = u at ha
    generalize θ 1 (Fin.last _) = v at hb hv
    change Fin 3 at u v
    constructor
    · fin_cases u <;> simp at ha <;> linarith
    · fin_cases v <;> simp at hb hv <;> linarith
  refine ⟨fun y p t ht hy ↦ ?_, fun y p t ht hy hd ↦ ?_, fun p t ht ↦ ?_⟩
  · obtain ⟨hs, hs'⟩ := p.2
    obtain ⟨hX₁, hX₂⟩ : t 0 ∈ Icc ((1 - (p : ℝ)) * (![-4, -5 / 8, -1 / 32, 3] : Fin 4 → ℝ)
          (θ 0 y) + p * (![-2, -2, -1 / 64, 3 / 2] : Fin 4 → ℝ) (θ 0 y))
        ((1 - (p : ℝ)) * (![-3, -3 / 8, -1 / 64, 4] : Fin 4 → ℝ) (θ 0 y) +
          p * (![-3 / 2, -3 / 2, 1 / 64, 2] : Fin 4 → ℝ) (θ 0 y)) := hy
    obtain ⟨-, hb⟩ := hT p t ht
    have ha : (1 - (p : ℝ)) * (![-3, 1 / 16, 2] : Fin 3 → ℝ) (θ 1 0) +
        p * (![-3, 1 / 16, 2] : Fin 3 → ℝ) (θ 1 0) < t 1 := (ht 1).1
    have h₀' := h₀ y
    have h₂' : θ 0 y ≠ (2 : Fin 4) ∨ θ 1 0 ≠ (0 : Fin 3) :=
      h₂.imp (fun h ↦ h y) fun h ↦ h 0
    generalize θ 0 y = c at hX₁ hX₂ h₀' h₂'
    generalize θ 1 0 = a at ha h₂'
    change Fin 4 at c
    change Fin 3 at a
    simp only [centredProfile]
    fin_cases c <;> simp at hX₁ hX₂ h₀'
    · have hv := half_le_pairProfile (X := t 0 + p) (by linarith) (by linarith)
      have hw : (1 / 2 : ℝ) ≤ (t 0 + p - 1) ^ 2 - 6 / 5 := by nlinarith
      exact le_abs.2 (Or.inr (by nlinarith [mul_le_mul_of_nonneg_left hv (sub_nonneg.2 hs'),
        mul_le_mul_of_nonneg_left hw hs]))
    · have hv := pairProfile_le_twentieth (X := t 0 + p) (by linarith) (by linarith)
      have hw : (t 0 + p - 1) ^ 2 - 6 / 5 ≤ 1 / 20 := by nlinarith
      have hb' : 1 / 16 < t 1 := by fin_cases a <;> simp at ha h₂' <;> linarith
      exact le_abs.2 (Or.inl (by nlinarith [mul_le_mul_of_nonneg_left hv (sub_nonneg.2 hs'),
        mul_le_mul_of_nonneg_left hw hs]))
    · have hv := one_le_pairProfile (X := t 0 + p) (by linarith)
      have hw : (1 / 2 : ℝ) ≤ (t 0 + p - 1) ^ 2 - 6 / 5 := by nlinarith
      exact le_abs.2 (Or.inr (by nlinarith [mul_le_mul_of_nonneg_left hv (sub_nonneg.2 hs'),
        mul_le_mul_of_nonneg_left hw hs]))
  · obtain ⟨h, h'⟩ := centredProfile_critical (hlo p t ht).1 hd
    have hY : t 1 ∈ Icc ((1 - (p : ℝ)) * (![-3, 1 / 16, 2] : Fin 3 → ℝ) (θ 1 y) +
          p * (![-3, 1 / 16, 2] : Fin 3 → ℝ) (θ 1 y))
        ((1 - (p : ℝ)) * (![-2, 1 / 8, 3] : Fin 3 → ℝ) (θ 1 y) +
          p * (![-2, 1 / 8, 3] : Fin 3 → ℝ) (θ 1 y)) := hy
    generalize θ 1 y = e at hY
    change Fin 3 at e
    fin_cases e <;> simp at hY <;>
      first
        | exact le_abs.2 (Or.inl (by linarith [hY.1]))
        | exact le_abs.2 (Or.inr (by linarith [hY.2]))
  · obtain ⟨hs, hs'⟩ := p.2
    obtain ⟨h₁', h₂'⟩ := hlo p t ht
    obtain ⟨h₃', h₄'⟩ := hT p t ht
    obtain ⟨g₁, g₂⟩ := abs_le.1 (abs_pairProfile_le (t := 0) (X := t 0 + p)
      ⟨le_rfl, zero_le_one⟩ (abs_le.2 ⟨by linarith, by linarith⟩))
    have hw : (t 0 + p - 1) ^ 2 - 6 / 5 ≤ 38 := by nlinarith
    simp only [centredProfile]
    refine abs_le.2 ⟨?_, ?_⟩ <;>
      nlinarith [mul_le_mul_of_nonneg_left g₂ (sub_nonneg.2 hs'), mul_le_mul_of_nonneg_left hw hs,
        mul_le_mul_of_nonneg_left g₁ (sub_nonneg.2 hs'),
        mul_nonneg hs (sq_nonneg (t 0 + p - 1))]

end CobordismGeneral.Values
