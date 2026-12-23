/-
The vertices of the tower and of its steps.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.Cells
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.Margins

/-!
# The cells of the tower

The height of the tower, cut at a level below it and at its levels, is a cell with unit faces in
the first two directions, a composable chain of bordisms from the empty surface whose last end is
the standard surface. Between two consecutive levels the same graph, cut also at the ends of one
slab, is a vertex of multi-index `(1, 3, 1)`; its long face is that step of the chain.

## Main definitions

* `FusionFieldTheory.Handles.Tower.levelIntervals`: intervals of one radius round given values.
* `FusionFieldTheory.Handles.Tower.chainIntervals`,
  `FusionFieldTheory.Handles.Tower.stepIntervals`: those of the chain and of a step.
* `FusionFieldTheory.Handles.Tower.stepFace`: the long face of a step.

## Main results

* `FusionFieldTheory.Handles.Tower.exists_levelRadius`: the values and the radius of the
  intervals.
* `FusionFieldTheory.Handles.Tower.exists_chainCell`: the chain.
* `FusionFieldTheory.Handles.Tower.exists_stepVertex`: a step, with the long face in the chain.
* `FusionFieldTheory.Handles.Tower.exists_bandCell`,
  `FusionFieldTheory.Handles.Tower.exists_bandStep`: the same for any height on a band.
-/

open Bundle Module Set CategoryTheory Opposite Simplicial HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace Surface.StandardModel
open scoped ContDiff Topology

noncomputable section

namespace FusionFieldTheory.Handles.Tower

/-- The intervals of radius `r` round increasing values. -/
def levelIntervals {m : ℕ} (t : Fin (m + 1) → ℝ) (ht : Monotone t) {r : ℝ} (hr : 0 < r) :
    IntSimplex m 0 where
  a j _ := t j - r
  b j _ := t j + r
  smooth_a _ := ExtSimplex.isSmooth_const _
  smooth_b _ := ExtSimplex.isSmooth_const _
  lt j _ := by linarith
  a_mono i j hij _ := sub_le_sub_right (ht hij) r
  b_mono i j hij _ := add_le_add (ht hij) le_rfl

/-- The two outer values. -/
def outerValues : Fin 2 → ℝ := ![-4, 4]

/-- The outer values increase. -/
theorem monotone_outerValues : Monotone outerValues := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [outerValues]

/-- The intervals of the chain with the values `ts` in the last direction. -/
def chainIntervals {m : ℕ} (ts : Fin (m + 1) → ℝ) (hts : Monotone ts) {r : ℝ} (hr : 0 < r) :
    ∀ i : Fin 3,
      IntSimplex ((loopIndex 2 ((consFunctor 0).obj (⦋m⦌, zeroIndex 0))) i).len 0 := fun i =>
  match i with
  | 0 => levelIntervals outerValues monotone_outerValues hr
  | 1 => levelIntervals outerValues monotone_outerValues hr
  | 2 => levelIntervals ts hts hr

/-- The multi-index of a step. -/
abbrev stepIndex : Fin 3 → SimplexCategory :=
  ![⦋1⦌, ⦋3⦌, ⦋1⦌]

/-- The intervals of a step with the values `xs` in the second and `ts` in the last direction. -/
def stepIntervals (xs : Fin 4 → ℝ) (hxs : Monotone xs) (ts : Fin 2 → ℝ) (hts : Monotone ts)
    {r : ℝ} (hr : 0 < r) : ∀ i : Fin 3, IntSimplex (stepIndex i).len 0 := fun i =>
  match i with
  | 0 => levelIntervals outerValues monotone_outerValues hr
  | 1 => levelIntervals xs hxs hr
  | 2 => levelIntervals ts hts hr

/-- The long face of a step, between the outer ends of the second direction. -/
def stepFace : loopIndex 2 ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)) ⟶ stepIndex := fun i =>
  match i with
  | 0 => 𝟙 ⦋1⦌
  | 1 => SimplexCategory.mkOfLe (0 : Fin 4) 3 (by decide)
  | 2 => 𝟙 ⦋1⦌

variable {g : ℕ} {lam : Fin g → ℝ}

/-- The values of a slab increase. -/
theorem monotone_slabValues (i : Fin g) :
    Monotone ![-4, centre g i - halfWidth g, centre g i + halfWidth g, 4] := by
  have ha := halfWidth_pos i
  have h := abs_lt.1 (abs_centre_lt_one i)
  have hw : 2 * halfWidth g < 1 := by
    have hg : (1 : ℝ) ≤ g := Nat.one_le_cast.2 (Fin.pos i)
    rw [← radius_eq]
    show 1 / (3 * (g : ℝ)) < 1
    rw [div_lt_one (by linarith)]
    linarith
  refine (Fin.strictMono_iff_lt_succ.2 fun j => ?_).monotone
  fin_cases j
  · show -4 < centre g i - halfWidth g
    linarith [h.1]
  · show centre g i - halfWidth g < centre g i + halfWidth g
    linarith
  · show centre g i + halfWidth g < 4
    linarith [h.2]

/-- **The values and the radius.** Below all points and at the levels, with intervals of one
radius that is at most `η` and leaves gaps between them. -/
theorem exists_levelRadius (hlam : ∀ i, 0 ≤ lam i) {c : Fin (g + 1) → ℝ} (hc : StrictMono c)
    {η : ℝ} (hη : 0 < η) :
    ∃ (ts : Fin (g + 2) → ℝ) (r : ℝ), Monotone ts ∧ 0 < r ∧ r ≤ η ∧ r ≤ 1 ∧
      (∀ k, ts k.succ = c k) ∧ (∀ j : Fin (g + 1), ts j.castSucc + r < ts j.succ - r) ∧
      ∀ q, height g lam q ≤ c (Fin.last g) + η → ts 0 + r < height g lam q := by
  obtain ⟨C, hC⟩ := ((isCompact_height_le hlam (c (Fin.last g) + η)).image
    (contDiff_height hlam).continuous).bddBelow
  let t₀ : ℝ := min C (c 0) - 3
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ≤ min η 1 ∧ ∀ k : Fin g, 2 * r < c k.succ - c k.castSucc := by
    refine (eventually_nhdsWithin_of_eventually_nhds
      (eventually_le_nhds (lt_min hη one_pos))).and (Filter.eventually_all.2 fun k => ?_)
    refine eventually_nhdsWithin_of_eventually_nhds ?_
    filter_upwards [eventually_lt_nhds (half_pos (sub_pos.2 (hc k.castSucc_lt_succ)))] with r hr
    linarith
  obtain ⟨r, ⟨hrη, hgap⟩, hr⟩ := (hev.and self_mem_nhdsWithin).exists
  have h1 : r ≤ 1 := hrη.trans (min_le_right _ _)
  have h0 := min_le_left C (c 0)
  have h0' := min_le_right C (c 0)
  refine ⟨Fin.cons t₀ c, r, ?_, hr, hrη.trans (min_le_left _ _), h1,
    fun k => Fin.cons_succ _ _ _, fun j => ?_, fun q hq => ?_⟩
  · refine (Fin.strictMono_iff_lt_succ.2 fun j => ?_).monotone
    cases j using Fin.cases with
    | zero =>
      simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, t₀]
      linarith
    | succ k =>
      rw [Fin.castSucc_succ, Fin.cons_succ, Fin.cons_succ]
      exact hc k.castSucc_lt_succ
  · cases j using Fin.cases with
    | zero =>
      simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, t₀]
      linarith
    | succ k =>
      rw [Fin.castSucc_succ, Fin.cons_succ, Fin.cons_succ]
      linarith [hgap k]
  · have := hC ⟨q, hq, rfl⟩
    simp only [Fin.cons_zero, t₀]
    linarith

variable {X : Type} [TopologicalSpace X] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E]
  {c : Fin (g + 1) → ℝ} {η r : ℝ} {ts : Fin (g + 2) → ℝ}

/-- **A band of a height as a chain.** In the band the points have `x` and `y` of size less than
two, and the height is regular round the values: then its graph cut at the values is a cell with
unit faces. -/
theorem exists_bandCell {T : EuclideanSpace ℝ (Fin 3) → ℝ} (hT : ContDiff ℝ ∞ T) {m : ℕ}
    {ts : Fin (m + 1) → ℝ} (hts : Monotone ts) (hr : 0 < r) (hr1 : r ≤ 1)
    (hK : IsCompact {q | T q ∈ Icc (ts 0 - r) (ts (Fin.last m) + r)})
    (hregion : ∀ q, T q ∈ Icc (ts 0 - r) (ts (Fin.last m) + r) → |q 0| < 2 ∧ |q 1| < 2)
    (hreg : ∀ q j, |T q - ts j| ≤ r → fderiv ℝ T q ≠ 0)
    (e : C({q : EuclideanSpace ℝ (Fin 3) // ts 0 - r < T q ∧ T q < ts (Fin.last m) + r},
      OrthonormalFrameB 3 E)) :
    ∃ t : (((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).obj
        (op (loopIndex 2 ((consFunctor 0).obj (⦋m⦌, zeroIndex 0))))) _⦋0⦌,
      t.1.1 = chainIntervals ts hts hr ∧
      closedCells.HasUnitFaces 2 (n := 1) (PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3)
        ((consFunctor 0).obj (⦋m⦌, zeroIndex 0)) t ∧
      t.1.2 0 = heightGraph T e := by
  obtain ⟨t, hI, hu, -, hG⟩ := exists_loopedHeightCell hT ⦋m⦌ (chainIntervals ts hts hr) hK
    (fun q ha hb i hi => by
      obtain ⟨hx, hy⟩ := hregion q ⟨ha.le, hb.le⟩
      rw [abs_lt] at hx hy
      fin_cases i
      · refine ⟨⟨show -4 - r < q 1 by linarith [hy.1], show q 1 < 4 + r by linarith [hy.2]⟩,
          fun j => ?_⟩
        fin_cases j
        · exact Or.inr (show -4 + r < q 1 by linarith [hy.1])
        · exact Or.inl (show q 1 < 4 - r by linarith [hy.2])
      · refine ⟨⟨show -4 - r < q 0 by linarith [hx.1], show q 0 < 4 + r by linarith [hx.2]⟩,
          fun j => ?_⟩
        fin_cases j
        · exact Or.inr (show -4 + r < q 0 by linarith [hx.1])
        · exact Or.inl (show q 0 < 4 - r by linarith [hx.2])
      · exact absurd rfl hi)
    (fun q j h1 h2 => by
      change Fin (m + 1) at j
      change ts j - r ≤ T q at h1
      change T q ≤ ts j + r at h2
      exact hreg q j (abs_le.2 ⟨by linarith, by linarith⟩))
    e
  exact ⟨t, hI, hu, hG⟩

/-- **A step in a band of a height.** Between two of the values the graph cut also at the ends of a
slab is a vertex, and its long face is that step of the chain. -/
theorem exists_bandStep {T : EuclideanSpace ℝ (Fin 3) → ℝ} (hT : ContDiff ℝ ∞ T) {m : ℕ}
    {ts : Fin (m + 1) → ℝ} (hts : Monotone ts) (hr : 0 < r) (hr1 : r ≤ 1) {j j' : Fin (m + 1)}
    (hj : j ≤ j') (hK : IsCompact {q | T q ∈ Icc (ts j - r) (ts j' + r)})
    (hregion : ∀ q, T q ∈ Icc (ts j - r) (ts j' + r) → |q 0| < 2 ∧ |q 1| < 2) {i : Fin g}
    (hslice : ∀ q, T q ∈ Icc (ts j - r) (ts j' + r) →
      |(|q 0 - centre g i|) - halfWidth g| ≤ r →
      fderiv ℝ T q (EuclideanSpace.single 1 1) ≠ 0 ∨ fderiv ℝ T q (EuclideanSpace.single 2 1) ≠ 0)
    (hreg : ∀ q, |T q - ts j| ≤ r ∨ |T q - ts j'| ≤ r → fderiv ℝ T q ≠ 0)
    (e : C({q : EuclideanSpace ℝ (Fin 3) // ts 0 - r < T q ∧ T q < ts (Fin.last m) + r},
      OrthonormalFrameB 3 E))
    {t : (((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).obj
        (op (loopIndex 2 ((consFunctor 0).obj (⦋m⦌, zeroIndex 0))))) _⦋0⦌}
    (htI : t.1.1 = chainIntervals ts hts hr) (htG : t.1.2 0 = heightGraph T e)
    (hxs : Monotone ![-4, centre g i - halfWidth g, centre g i + halfWidth g, 4])
    (hks : Monotone ![ts j, ts j']) :
    ∃ (e' : C({q : EuclideanSpace ℝ (Fin 3) // ts j - r < T q ∧ T q < ts j' + r},
        OrthonormalFrameB 3 E))
      (s : (((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).obj
        (op stepIndex)) _⦋0⦌),
      s.1.1 = stepIntervals _ hxs _ hks hr ∧
      s.1.2 0 = heightGraph T e' ∧
      (∀ q h h', e ⟨q, h⟩ = e' ⟨q, h'⟩) ∧
      (∀ {L' : Fin 3 → SimplexCategory} (f : L' ⟶ stepIndex),
        GraphInf.support (EuclideanSpace ℝ (Fin 3)) E
          (((((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).map f.op).app
            (op ⦋0⦌) s).1.2 0) =
          (fun q => Total.toInf (heightPoint T q)) ''
            {q | (ts j - r < T q ∧ T q < ts j' + r) ∧
              (heightPoint T q).2 ∈ boxFamily fun l =>
                (stepIntervals _ hxs _ hks hr l).reindex (f l).toOrderHom}) ∧
      (((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).map stepFace.op).app
          (op ⦋0⦌) s =
        (((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).map
          (loopedMap (SimplexCategory.mkOfLe j j' hj)).op).app (op ⦋0⦌) t := by
  have hlo : ts 0 - r ≤ ts j - r := sub_le_sub_right (hts (Fin.zero_le _)) r
  have hhi : ts j' + r ≤ ts (Fin.last m) + r := add_le_add (hts (Fin.le_last _)) le_rfl
  let e' : C({q : EuclideanSpace ℝ (Fin 3) // ts j - r < T q ∧ T q < ts j' + r},
      OrthonormalFrameB 3 E) :=
    e.comp ⟨fun q => ⟨q.1, lt_of_le_of_lt hlo q.2.1, lt_of_lt_of_le q.2.2 hhi⟩,
      continuous_subtype_val.subtype_mk _⟩
  obtain ⟨s, hI, hS, hG⟩ := exists_slabVertex hT (stepIntervals _ hxs _ hks hr) hK
    (fun q ha hb l hl => by
      obtain ⟨hx, hy⟩ := hregion q ⟨ha.le, hb.le⟩
      rw [abs_lt] at hx hy
      fin_cases l
      · exact ⟨show -4 - r < q 1 by linarith [hy.1], show q 1 < 4 + r by linarith [hy.2]⟩
      · exact ⟨show -4 - r < q 0 by linarith [hx.1], show q 0 < 4 + r by linarith [hx.2]⟩
      · exact absurd rfl hl)
    (fun q ha hb l => by
      obtain ⟨-, hy⟩ := hregion q ⟨ha.le, hb.le⟩
      rw [abs_lt] at hy
      fin_cases l
      · exact Or.inr (show -4 + r < q 1 by linarith [hy.1])
      · exact Or.inl (show q 1 < 4 - r by linarith [hy.2]))
    (fun q ha hb l h1 h2 => by
      obtain ⟨hx, -⟩ := hregion q ⟨ha.le, hb.le⟩
      rw [abs_lt] at hx
      have h0 : 0 ≤ halfWidth g := (halfWidth_pos i).le
      fin_cases l
      · exact absurd (show q 0 ≤ -4 + r from h2) (by linarith [hx.1])
      · refine hslice q ⟨ha.le, hb.le⟩ (le_trans
          (b := |q 0 - (centre g i - halfWidth g)|) ?_ ?_)
        · have h := abs_abs_sub_abs_le_abs_sub (q 0 - centre g i) (-halfWidth g)
          rwa [abs_neg, abs_of_nonneg h0, show q 0 - centre g i - -halfWidth g =
            q 0 - (centre g i - halfWidth g) by ring] at h
        · exact abs_le.2 ⟨by linarith [show centre g i - halfWidth g - r ≤ q 0 from h1],
            by linarith [show q 0 ≤ centre g i - halfWidth g + r from h2]⟩
      · refine hslice q ⟨ha.le, hb.le⟩ (le_trans
          (b := |q 0 - (centre g i + halfWidth g)|) ?_ ?_)
        · have h := abs_abs_sub_abs_le_abs_sub (q 0 - centre g i) (halfWidth g)
          rwa [abs_of_nonneg h0, sub_sub] at h
        · exact abs_le.2 ⟨by linarith [show centre g i + halfWidth g - r ≤ q 0 from h1],
            by linarith [show q 0 ≤ centre g i + halfWidth g + r from h2]⟩
      · exact absurd (show 4 - r ≤ q 0 from h1) (by linarith [hx.2]))
    (fun q l h1 h2 => by
      fin_cases l
      · have h1' : ts j - r ≤ T q := h1
        have h2' : T q ≤ ts j + r := h2
        exact hreg q (Or.inl (abs_le.2 ⟨by linarith, by linarith⟩))
      · have h1' : ts j' - r ≤ T q := h1
        have h2' : T q ≤ ts j' + r := h2
        exact hreg q (Or.inr (abs_le.2 ⟨by linarith, by linarith⟩)))
    e'
  refine ⟨e', s, hI, hG, fun q h h' => rfl, hS, ?_⟩
  refine heightVertex_map_eq _ _ e' e ?_ (fun q hb => ?_) (fun q h h' => rfl) hG htG
  · rw [hI, htI]
    funext l
    fin_cases l <;>
      refine IntSimplex.ext (funext₂ fun b _ => ?_) (funext₂ fun b _ => ?_) <;>
      fin_cases b <;> rfl
  · have h := hb 2
    rw [hI] at h
    have h1 : ts j - r < T q := h.1
    have h2 : T q < ts j' + r := h.2
    exact iff_of_true ⟨h1, h2⟩ ⟨lt_of_le_of_lt hlo h1, lt_of_lt_of_le h2 hhi⟩

/-- **The chain of the tower**: the graph of the height cut below all its points and at the
levels, with the frames `e`. -/
theorem exists_chainCell (hlam : ∀ i, 0 ≤ lam i) (hlast : c (Fin.last g) = 0)
    (hreg : ∀ k q, height g lam q ≤ η → |height g lam q - c k| ≤ η →
      fderiv ℝ (height g lam) q ≠ 0)
    (hregion : ∀ q, height g lam q ≤ η → |q 0| < 2 ∧ |q 1| < 2)
    (hts : Monotone ts) (hr : 0 < r) (hrη : r ≤ η) (hr1 : r ≤ 1) (hsucc : ∀ k, ts k.succ = c k)
    (hlow : ∀ q, height g lam q ≤ c (Fin.last g) + η → ts 0 + r < height g lam q)
    (e : C({q : EuclideanSpace ℝ (Fin 3) // ts 0 - r < height g lam q ∧
      height g lam q < ts (Fin.last (g + 1)) + r}, OrthonormalFrameB 3 E)) :
    ∃ t : (((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).obj
        (op (loopIndex 2 ((consFunctor 0).obj (⦋g + 1⦌, zeroIndex 0))))) _⦋0⦌,
      t.1.1 = chainIntervals ts hts hr ∧
      closedCells.HasUnitFaces 2 (n := 1) (PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3)
        ((consFunctor 0).obj (⦋g + 1⦌, zeroIndex 0)) t ∧
      t.1.2 0 = heightGraph (height g lam) e := by
  have hlast' : ts (Fin.last (g + 1)) = 0 :=
    (congrArg ts (Fin.succ_last g)).symm.trans ((hsucc _).trans hlast)
  refine exists_bandCell (contDiff_height hlam) hts hr hr1
    ((isCompact_height_le hlam (ts (Fin.last (g + 1)) + r)).of_isClosed_subset
      (isClosed_Icc.preimage (contDiff_height hlam).continuous) fun q hq => hq.2)
    (fun q hq => hregion q (by linarith [hq.2])) (fun q j hq => ?_) e
  obtain ⟨h1, h2⟩ := abs_le.1 hq
  have hle : height g lam q ≤ η := by linarith [hts (Fin.le_last j)]
  cases j using Fin.cases with
  | zero => exact absurd (hlow q (by linarith)) (not_lt.2 (by linarith))
  | succ k =>
    rw [hsucc] at hq
    exact hreg k q hle (hq.trans hrη)

/-- **A step of the tower**: between the levels `k` and `k + 1` the graph cut also at the ends of
the slab `i` is a vertex, and its long face is the step of the chain. -/
theorem exists_stepVertex (hlam : ∀ i, 0 ≤ lam i) (hlast : c (Fin.last g) = 0)
    (hreg : ∀ k q, height g lam q ≤ η → |height g lam q - c k| ≤ η →
      fderiv ℝ (height g lam) q ≠ 0)
    (hslice : ∀ (i : Fin g) q, |(|q 0 - centre g i|) - halfWidth g| ≤ η →
      height g lam q ∈ Icc (c 0 - η) η →
      fderiv ℝ (height g lam) q (EuclideanSpace.single 1 1) ≠ 0 ∨
        fderiv ℝ (height g lam) q (EuclideanSpace.single 2 1) ≠ 0)
    (hregion : ∀ q, height g lam q ≤ η → |q 0| < 2 ∧ |q 1| < 2)
    (hts : Monotone ts) (hr : 0 < r) (hrη : r ≤ η) (hr1 : r ≤ 1) (hsucc : ∀ k, ts k.succ = c k)
    (e : C({q : EuclideanSpace ℝ (Fin 3) // ts 0 - r < height g lam q ∧
      height g lam q < ts (Fin.last (g + 1)) + r}, OrthonormalFrameB 3 E))
    {t : (((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).obj
        (op (loopIndex 2 ((consFunctor 0).obj (⦋g + 1⦌, zeroIndex 0))))) _⦋0⦌}
    (htI : t.1.1 = chainIntervals ts hts hr) (htG : t.1.2 0 = heightGraph (height g lam) e)
    (k i : Fin g) (hxs : Monotone ![-4, centre g i - halfWidth g, centre g i + halfWidth g, 4])
    (hks : Monotone ![ts k.castSucc.succ, ts k.succ.succ]) :
    ∃ (e' : C({q : EuclideanSpace ℝ (Fin 3) // ts k.castSucc.succ - r < height g lam q ∧
        height g lam q < ts k.succ.succ + r}, OrthonormalFrameB 3 E))
      (s : (((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).obj
        (op stepIndex)) _⦋0⦌),
      s.1.1 = stepIntervals _ hxs _ hks hr ∧
      s.1.2 0 = heightGraph (height g lam) e' ∧
      (∀ q h h', e ⟨q, h⟩ = e' ⟨q, h'⟩) ∧
      (∀ {L' : Fin 3 → SimplexCategory} (f : L' ⟶ stepIndex),
        GraphInf.support (EuclideanSpace ℝ (Fin 3)) E
          (((((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).map f.op).app
            (op ⦋0⦌) s).1.2 0) =
          (fun q => Total.toInf (heightPoint (height g lam) q)) ''
            {q | (ts k.castSucc.succ - r < height g lam q ∧
              height g lam q < ts k.succ.succ + r) ∧
              (heightPoint (height g lam) q).2 ∈ boxFamily fun j =>
                (stepIntervals _ hxs _ hks hr j).reindex (f j).toOrderHom}) ∧
      (((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).map stepFace.op).app
          (op ⦋0⦌) s =
        (((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).map
          (loopedMap (SimplexCategory.mkOfLe k.castSucc.succ k.succ.succ
            (Fin.succ_le_succ_iff.2 k.castSucc_le_succ))).op).app (op ⦋0⦌) t := by
  have hlast' : ts (Fin.last (g + 1)) = 0 :=
    (congrArg ts (Fin.succ_last g)).symm.trans ((hsucc _).trans hlast)
  have hle : ∀ q, height g lam q ≤ ts k.succ.succ + r → height g lam q ≤ η := fun q h => by
    linarith [hts (Fin.le_last k.succ.succ)]
  have hk0 : c 0 ≤ ts k.castSucc.succ := (hsucc 0).symm.le.trans
    (hts (Fin.succ_le_succ_iff.2 (Fin.zero_le _)))
  have hk : ts k.castSucc.succ ≤ ts k.succ.succ :=
    hts (Fin.succ_le_succ_iff.2 k.castSucc_le_succ)
  refine exists_bandStep (contDiff_height hlam) hts hr hr1
    (Fin.succ_le_succ_iff.2 k.castSucc_le_succ)
    ((isCompact_height_le hlam (ts k.succ.succ + r)).of_isClosed_subset
      (isClosed_Icc.preimage (contDiff_height hlam).continuous) fun q hq => hq.2)
    (fun q hq => hregion q (hle q hq.2))
    (fun q hq h => hslice i q (h.trans hrη) ⟨by linarith [hq.1], hle q hq.2⟩)
    (fun q h => ?_) e htI htG hxs hks
  rcases h with h | h <;> obtain ⟨h1, h2⟩ := abs_le.1 h <;> rw [hsucc] at h <;>
    exact hreg _ q (hle q (by linarith)) (h.trans hrη)

end FusionFieldTheory.Handles.Tower
