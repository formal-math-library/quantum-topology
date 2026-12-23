import Canon.Bridge.Proofs.Skein.Ribbon.StraightLevels.MovedPicture
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.PlaneMaps
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.ShowsInCube

/-!
# Shearing the strands that cross a slab

Strands that cross a slab inside the column as graphs over the height, in one order at all heights,
are moved onto any other such graphs with the same ends by a map that keeps the heights, is
increasing in the first coordinate on every horizontal line and keeps how framings turn directions.
So a slice is carried to a slice.

## Main results

* `RibbonSkein.OtherBridge.fibreIncreasing_spec`: interpolation by increasing functions.
* `RibbonSkein.OtherBridge.exists_shear`: the move, whose map `shearMap` depends at each height only
  on the points of the rows there.
-/

noncomputable section

open Set Function Filter Real
open scoped Manifold ContDiff Topology

namespace RibbonSkein.OtherBridge

open Canon (TangleEnd ClosedEmbeddedRibbonGraph ManifoldOrientation)
open Canon.Skein (RibbonPicture SpacePicture IsPositiveEmbedding columnBox
  evenCutoff)
open Canon.Skein.RibbonTangle (fderiv_apply_of_forall_apply_eq)

open Canon.Skein.RibbonExamples (Space)

universe u v w

section Interpolation

variable {n : ℕ} (g D : Fin (n + 1) → ℝ → ℝ)

/-- Between consecutive of the points `g k y` a smooth step from one of the values `D k y` to the
next. -/
def stepSum (y x : ℝ) : ℝ :=
  D 0 y + ∑ k : Fin n, (D k.succ y - D k.castSucc y) *
    smoothTransition ((x - g k.castSucc y) / (g k.succ y - g k.castSucc y))

/-- The heights at which the points are in increasing order. -/
def orderedHeights : Set ℝ :=
  {y | ∀ k : Fin n, g k.castSucc y < g k.succ y}

variable {g D}

/-- The steps take the values at the points. -/
theorem stepSum_apply {y : ℝ} (hy : y ∈ orderedHeights g) (j : Fin (n + 1)) :
    stepSum g D y (g j y) = D j y := by
  have hmono : StrictMono (g · y) := Fin.strictMono_iff_lt_succ.2 hy
  have hterm : ∀ k : Fin n,
      (D k.succ y - D k.castSucc y) *
          smoothTransition ((g j y - g k.castSucc y) / (g k.succ y - g k.castSucc y)) =
        if (k : ℕ) < j then D k.succ y - D k.castSucc y else 0 := fun k => by
    have h0 := sub_pos.2 (hy k)
    split_ifs with h
    · have : g k.succ y ≤ g j y := hmono.monotone (Fin.le_iff_val_le_val.2 (by simpa using h))
      rw [smoothTransition.one_of_one_le ((one_le_div h0).2 (by linarith)), mul_one]
    · have : g j y ≤ g k.castSucc y := hmono.monotone (Fin.le_iff_val_le_val.2 (by simpa using h))
      rw [smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) h0.le),
        mul_zero]
  have htel : ∀ j : Fin (n + 1),
      (∑ k : Fin n, if (k : ℕ) < j then D k.succ y - D k.castSucc y else 0) = D j y - D 0 y := by
    intro j
    induction j using Fin.induction with
    | zero => simp
    | succ i ih =>
      have hsplit : ∀ k : Fin n, (if (k : ℕ) < (i.succ : ℕ) then D k.succ y - D k.castSucc y
          else 0) = (if (k : ℕ) < (i.castSucc : ℕ) then D k.succ y - D k.castSucc y else 0) +
            if k = i then D k.succ y - D k.castSucc y else 0 := fun k => by
        rcases lt_trichotomy (k : ℕ) i with h | h | h
        · simp [Fin.ext_iff, h, h.ne, Nat.lt_succ_of_lt h]
        · simp [Fin.ext_iff, h]
        · simp [Fin.ext_iff, h.ne', not_lt.2 h.le, not_lt.2 (Nat.succ_le_of_lt h)]
      rw [Finset.sum_congr rfl fun k _ => hsplit k, Finset.sum_add_distrib, ih,
        Finset.sum_ite_eq' Finset.univ i]
      simp
  rw [stepSum, Finset.sum_congr rfl fun k _ => hterm k, htel]
  ring

/-- The steps are smooth where the points are ordered. -/
theorem contDiffAt_stepSum (hg : ∀ k, ContDiff ℝ ∞ (g k)) {x y : ℝ}
    (hD : ∀ k, ContDiffAt ℝ ∞ (D k) y) (hy : y ∈ orderedHeights g) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => stepSum g D p.1 p.2) (y, x) := by
  have hD' : ∀ k, ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => D k p.1) (y, x) := fun k =>
    (hD k).comp (y, x) contDiffAt_fst
  have hg' : ∀ k, ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => g k p.1) (y, x) := fun k =>
    (hg k).contDiffAt.comp (y, x) contDiffAt_fst
  refine (hD' 0).add (ContDiffAt.sum fun k _ => ((hD' _).sub (hD' _)).mul ?_)
  exact smoothTransition.contDiffAt.comp (y, x)
    ((contDiffAt_snd.sub (hg' _)).div ((hg' _).sub (hg' _)) (sub_ne_zero.2 (hy k).ne'))

/-- The derivative of the steps along a line. -/
theorem exists_hasDerivAt_stepSum {y : ℝ} (hy : y ∈ orderedHeights g) (x : ℝ)
    (hD : ∀ k : Fin n, D k.castSucc y ≤ D k.succ y) :
    ∃ r, 0 ≤ r ∧ HasDerivAt (stepSum g D y) r x := by
  refine ⟨∑ k : Fin n, (D k.succ y - D k.castSucc y) *
    (deriv smoothTransition ((x - g k.castSucc y) / (g k.succ y - g k.castSucc y)) *
      (1 / (g k.succ y - g k.castSucc y))), ?_, ?_⟩
  · exact Finset.sum_nonneg fun k _ => mul_nonneg (sub_nonneg.2 (hD k))
      (mul_nonneg smoothTransition.monotone.deriv_nonneg (one_div_nonneg.2 (sub_pos.2 (hy k)).le))
  · refine HasDerivAt.const_add _ (HasDerivAt.fun_sum fun k _ => HasDerivAt.const_mul _ ?_)
    exact ((smoothTransition.contDiff (n := ⊤)).differentiable (by simp) _).hasDerivAt.comp x
      (((hasDerivAt_id' x).sub_const _).div_const _)

/-- The least factor by which the steps between two rows stretch. -/
def stretch (g G : Fin (n + 1) → ℝ → ℝ) (y : ℝ) : ℝ :=
  ∏ k : Fin n, (G k.succ y - G k.castSucc y) / (g k.succ y - g k.castSucc y) /
    (1 + (G k.succ y - G k.castSucc y) / (g k.succ y - g k.castSucc y))

/-- At every height an increasing function that carries the points of the first row to those of
the second. -/
def fibreIncreasing (g G : Fin (n + 1) → ℝ → ℝ) (y x : ℝ) : ℝ :=
  stretch g G y * (x - g 0 y) + stepSum g (fun k y => G k y - stretch g G y * (g k y - g 0 y)) y x

/-- **Interpolation by increasing functions.** Where two rows of points move smoothly in increasing
order, smoothly varying increasing functions carry the first row to the second. -/
theorem fibreIncreasing_spec (g G : Fin (n + 1) → ℝ → ℝ) (hg : ∀ k, ContDiff ℝ ∞ (g k))
    (hG : ∀ k, ContDiff ℝ ∞ (G k)) {y : ℝ} (hy : y ∈ orderedHeights g ∩ orderedHeights G) :
    (∀ x, ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => fibreIncreasing g G p.1 p.2) (y, x)) ∧
      (∀ x, 0 < deriv (fibreIncreasing g G y) x) ∧ ∀ k, fibreIncreasing g G y (g k y) = G k y := by
  set r : Fin n → ℝ → ℝ := fun k y =>
    (G k.succ y - G k.castSucc y) / (g k.succ y - g k.castSucc y)
  set ε : ℝ → ℝ := fun y => ∏ k, r k y / (1 + r k y)
  set D : Fin (n + 1) → ℝ → ℝ := fun k y => G k y - ε y * (g k y - g 0 y)
  rw [show fibreIncreasing g G = fun y x => ε y * (x - g 0 y) + stepSum g D y x from rfl]
  have hr : ∀ k, 0 < r k y := fun k => div_pos (sub_pos.2 (hy.2 k)) (sub_pos.2 (hy.1 k))
  have hεpos : 0 < ε y := Finset.prod_pos fun k _ => div_pos (hr k) (by linarith [hr k])
  have hεle : ∀ k, ε y ≤ r k y := fun k => by
    refine le_trans ?_ (div_le_self (hr k).le (by linarith [hr k] : (1 : ℝ) ≤ 1 + r k y))
    show (∏ i, r i y / (1 + r i y)) ≤ _
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
    refine mul_le_of_le_one_right (div_pos (hr k) (by linarith [hr k])).le ?_
    exact Finset.prod_le_one (fun i _ => (div_pos (hr i) (by linarith [hr i])).le)
      fun i _ => (div_le_one (by linarith [hr i])).2 (by linarith)
  have hεs : ContDiffAt ℝ ∞ ε y := contDiffAt_prod fun k _ => by
    have hrs : ContDiffAt ℝ ∞ (r k) y := ((hG _).contDiffAt.sub (hG _).contDiffAt).div
      ((hg _).contDiffAt.sub (hg _).contDiffAt) (sub_ne_zero.2 (hy.1 k).ne')
    exact hrs.div (contDiffAt_const.add hrs) (by linarith [hr k])
  refine ⟨fun x => ?_, fun x => ?_, fun k => ?_⟩
  · refine ((hεs.comp (y, x) contDiffAt_fst).mul
      (contDiffAt_snd.sub ((hg 0).contDiffAt.comp (y, x) contDiffAt_fst))).add
      (contDiffAt_stepSum hg (fun k => ?_) hy.1)
    exact (hG k).contDiffAt.sub (hεs.mul ((hg k).contDiffAt.sub (hg 0).contDiffAt))
  · obtain ⟨s, hs, hd⟩ := exists_hasDerivAt_stepSum hy.1 x (D := D) fun k => by
      have := (le_div_iff₀ (sub_pos.2 (hy.1 k))).1 (hεle k)
      simp only [D]
      linarith
    have h : HasDerivAt (fun x => ε y * (x - g 0 y) + stepSum g D y x) (ε y + s) x := by
      simpa using (((hasDerivAt_id' x).sub_const (g 0 y)).const_mul (ε y)).fun_add hd
    rw [h.deriv]
    linarith
  · simp only [stepSum_apply hy.1 k, D]
    ring

end Interpolation

/-- The weight of a shear: one in the middle of the slab, zero near and beyond its ends. -/
def shearWeight (lo hi η y : ℝ) : ℝ :=
  smoothTransition ((y - lo - η / 2) / (η / 2)) * smoothTransition ((hi - η / 2 - y) / (η / 2))

/-- The map that shears a slab: at every height increasing in the first coordinate, it carries the
points `g k y` to the points `G k y`. -/
def shearMap {n : ℕ} (g G : Fin (n + 1) → ℝ → Space) (lo hi η : ℝ) (q : Space) : Space :=
  !₂[q 0 + shearWeight lo hi η (q 1) *
      (fibreIncreasing (fun k y => g k y 0) (fun k y => G k y 0) (q 1) (q 0) - q 0),
    q 1,
    q 2 + shearWeight lo hi η (q 1) *
      stepSum (fun k y => g k y 0) (fun k y => G k y 2 - g k y 2) (q 1) (q 0)]

/-- Shears of rows with the same points at a height act alike there. -/
theorem shearMap_congr {n : ℕ} {g g' G G' : Fin (n + 1) → ℝ → Space} {lo hi η : ℝ} {q : Space}
    (hg : ∀ k, g k (q 1) = g' k (q 1)) (hG : ∀ k, G k (q 1) = G' k (q 1)) :
    shearMap g G lo hi η q = shearMap g' G' lo hi η q := by
  simp [shearMap, fibreIncreasing, stretch, stepSum, hg, hG]

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M} {φ : Space → M}

/-- **Shearing a slab.** If inside the column over a slab the graph has only strands along the
graphs `g k`, ordered from left to right, then it is moved in this part of the column onto any
other such graphs `G k` that are equal to them near both ends, and there its picture is mapped by
a map that keeps heights and is increasing in the first coordinate. -/
theorem exists_shear [T2Space M] (hφ : IsPositiveEmbedding o φ)
    (T : ClosedEmbeddedRibbonGraph κ Coupon I M) {lo hi η : ℝ} (hη : 0 < η) {n : ℕ}
    (g G : Fin (n + 1) → ℝ → Space) (hg : ∀ k, ContDiff ℝ ∞ (g k)) (hG : ∀ k, ContDiff ℝ ∞ (G k))
    (hgy : ∀ k y, g k y 1 = y) (hGy : ∀ k y, G k y 1 = y)
    (hgm : ∀ y ∈ Icc lo hi, StrictMono fun k => g k y 0)
    (hGm : ∀ y ∈ Icc lo hi, StrictMono fun k => G k y 0)
    (hgi : ∀ k, ∀ y ∈ Icc lo hi, |g k y 0| < 1 ∧ |g k y 2| < 1)
    (hGi : ∀ k, ∀ y ∈ Icc lo hi, |G k y 0| < 1 ∧ |G k y 2| < 1)
    (hstrand : strandSet φ T ∩ columnBox lo hi = ⋃ k, g k '' Icc lo hi)
    (hcoupon : Disjoint (couponSet φ T) (columnBox lo hi))
    (hend : ∀ k, ∀ y ∈ Icc lo hi, y ≤ lo + η ∨ hi - η ≤ y → G k y = g k y) :
    ContDiff ℝ ∞ (shearMap g G lo hi η) ∧ (∀ q, shearMap g G lo hi η q 1 = q 1) ∧
      (∀ q, q 1 ∉ Ioo lo hi → shearMap g G lo hi η q = q) ∧
      (∀ q q', q 1 = q' 1 → q 0 < q' 0 →
        shearMap g G lo hi η q 0 < shearMap g G lo hi η q' 0) ∧
      (∀ q, ∃ a b, 0 < a ∧ ∀ v, fderiv ℝ (shearMap g G lo hi η) q v 0 = a * v 0 + b * v 1 ∧
        fderiv ℝ (shearMap g G lo hi η) q v 1 = v 1) ∧
      (∀ k, ∀ y ∈ Icc lo hi, shearMap g G lo hi η (g k y) = G k y) ∧
      ∃ T', IsMovedIn φ (columnBox lo hi) T T' ∧
        (spacePicture φ T').restrict (columnBox lo hi) =
          (movePoint (shearMap g G lo hi η) ''
              ((spacePicture φ T).restrict (columnBox lo hi)).ribbons,
            ∅) := by
  classical
  have hproj : ∀ i : Fin 3, ContDiff ℝ ∞ fun q : Space => q i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  set g₀ : Fin (n + 1) → ℝ → ℝ := fun k y => g k y 0
  set G₀ : Fin (n + 1) → ℝ → ℝ := fun k y => G k y 0
  set D : Fin (n + 1) → ℝ → ℝ := fun k y => G k y 2 - g k y 2
  have hg₀ : ∀ k, ContDiff ℝ ∞ (g₀ k) := fun k => (hproj 0).comp (hg k)
  have hG₀ : ∀ k, ContDiff ℝ ∞ (G₀ k) := fun k => (hproj 0).comp (hG k)
  have hD : ∀ k, ContDiff ℝ ∞ (D k) := fun k =>
    ((hproj 2).comp (hG k)).sub ((hproj 2).comp (hg k))
  have hU : ∀ y ∈ Icc lo hi, y ∈ orderedHeights g₀ ∩ orderedHeights G₀ := fun y hy =>
    ⟨Fin.strictMono_iff_lt_succ.1 (hgm y hy), Fin.strictMono_iff_lt_succ.1 (hGm y hy)⟩
  set Ψ := fibreIncreasing g₀ G₀
  have hΨ := fun y (hy : y ∈ orderedHeights g₀ ∩ orderedHeights G₀) =>
    fibreIncreasing_spec g₀ G₀ hg₀ hG₀ hy
  -- the weight: zero near and beyond the ends, one where the graphs differ
  set w : ℝ → ℝ := fun y =>
    smoothTransition ((y - lo - η / 2) / (η / 2)) * smoothTransition ((hi - η / 2 - y) / (η / 2))
  have hw : ContDiff ℝ ∞ w := by fun_prop
  have hw0 : ∀ y, y ≤ lo + η / 2 ∨ hi - η / 2 ≤ y → w y = 0 := fun y h => by
    rcases h with h | h
    · simp only [w, smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith : y - lo - η / 2 ≤ 0) (half_pos hη).le),
        zero_mul]
    · simp only [w, smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith : hi - η / 2 - y ≤ 0) (half_pos hη).le),
        mul_zero]
  have hw01 : ∀ y, 0 ≤ w y ∧ w y ≤ 1 := fun y =>
    ⟨mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _),
      mul_le_one₀ (smoothTransition.le_one _) (smoothTransition.nonneg _)
        (smoothTransition.le_one _)⟩
  have hw1 : ∀ y, lo + η ≤ y → y ≤ hi - η → w y = 1 := fun y h h' => by
    simp only [w, smoothTransition.one_of_one_le
      ((one_le_div (half_pos hη)).2 (by linarith : η / 2 ≤ y - lo - η / 2)),
      smoothTransition.one_of_one_le
        ((one_le_div (half_pos hη)).2 (by linarith : η / 2 ≤ hi - η / 2 - y)), one_mul]
  have hwmem : ∀ y, w y ≠ 0 → y ∈ Ioo lo hi := fun y h =>
    ⟨by by_contra hc; exact h (hw0 y (Or.inl (by linarith))),
      by by_contra hc; exact h (hw0 y (Or.inr (by linarith)))⟩
  set P : ℝ → ℝ → ℝ := fun y x => x + w y * (Ψ y x - x)
  set Z : ℝ → ℝ → ℝ := fun y x => w y * stepSum g₀ D y x
  set F : Space → Space := fun q => !₂[P (q 1) (q 0), q 1, q 2 + Z (q 1) (q 0)] with hFdef
  have hsm : ∀ (A : ℝ → ℝ → ℝ), (∀ y ∈ Icc lo hi, ∀ x,
      ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => A p.1 p.2) (y, x)) →
      ContDiff ℝ ∞ fun p : ℝ × ℝ => w p.1 * A p.1 p.2 := fun A hA => by
    refine contDiff_iff_contDiffAt.2 fun ⟨y, x⟩ => ?_
    by_cases hy : y ∈ Icc lo hi
    · exact (hw.contDiffAt.comp (y, x) contDiffAt_fst).mul (hA y hy x)
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [continuousAt_fst.preimage_mem_nhds (isClosed_Icc.isOpen_compl.mem_nhds hy)]
        with p hp
      rw [not_not.1 fun h => hp (Ioo_subset_Icc_self (hwmem _ h)), zero_mul]
  have hP : ContDiff ℝ ∞ fun p : ℝ × ℝ => P p.1 p.2 :=
    contDiff_snd.add (hsm (fun y x => Ψ y x - x) fun y hy x =>
      ((hΨ y (hU y hy)).1 x).sub contDiffAt_snd)
  have hZ : ContDiff ℝ ∞ fun p : ℝ × ℝ => Z p.1 p.2 :=
    hsm (stepSum g₀ D) fun y hy x => contDiffAt_stepSum hg₀ (fun k => (hD k).contDiffAt) (hU y hy).1
  have hq : ContDiff ℝ ∞ fun q : Space => (q 1, q 0) := (hproj 1).prodMk (hproj 0)
  have hF : ContDiff ℝ ∞ F := contDiff_euclidean.2 fun i => by
    fin_cases i
    · simp [hFdef]; exact hP.comp hq
    · simp [hFdef]; exact hproj 1
    · simp [hFdef]; exact (hproj 2).add (hZ.comp hq)
  have hF1 : ∀ q, F q 1 = q 1 := fun q => by simp [F]
  have hFout : ∀ q, w (q 1) = 0 → F q = q := fun q h => by
    ext i
    fin_cases i <;> simp [F, P, Z, h]
  have hFout' : ∀ q, q 1 ∉ Ioo lo hi → F q = q := fun q h =>
    hFout q (not_not.1 fun hn => h (hwmem _ hn))
  have hPd : ∀ y x, ∃ a, 0 < a ∧ HasDerivAt (P y) a x := fun y x => by
    by_cases hy : w y = 0
    · refine ⟨1, one_pos, (hasDerivAt_id' x).congr_of_eventuallyEq (.of_forall fun t => ?_)⟩
      simp [P, hy]
    · have hyU := hU y (Ioo_subset_Icc_self (hwmem y hy))
      have hpos := (hΨ y hyU).2.1 x
      have hd : DifferentiableAt ℝ (Ψ y) x :=
        (((hΨ y hyU).1 x).differentiableAt (by simp)).comp x
          ((differentiableAt_const y).prodMk differentiableAt_id)
      refine ⟨1 + w y * (deriv (Ψ y) x - 1), ?_,
        (hasDerivAt_id' x).fun_add ((hd.hasDerivAt.fun_sub (hasDerivAt_id' x)).const_mul (w y))⟩
      rcases (hw01 y).1.eq_or_lt with h | h
      · exact absurd h.symm hy
      · nlinarith [mul_pos h hpos, (hw01 y).2]
  have hFmono : ∀ q q', q 1 = q' 1 → q 0 < q' 0 → F q 0 < F q' 0 := fun q q' h1 h0 => by
    have hm : StrictMono (P (q 1)) := strictMono_of_deriv_pos fun x => by
      obtain ⟨a, ha, hd⟩ := hPd (q 1) x
      rwa [hd.deriv]
    simpa [F, h1] using (h1 ▸ hm) h0
  have hF0d : ∀ q, ∃ a b, 0 < a ∧ ∀ v, fderiv ℝ F q v 0 = a * v 0 + b * v 1 := fun q => by
    have hPq := (hP.differentiable (by simp) (q 1, q 0)).hasFDerivAt
    obtain ⟨a, ha, hda⟩ := hPd (q 1) (q 0)
    refine ⟨a, fderiv ℝ (fun p : ℝ × ℝ => P p.1 p.2) (q 1, q 0) (1, 0), ha, fun v => ?_⟩
    have ha' : fderiv ℝ (fun p : ℝ × ℝ => P p.1 p.2) (q 1, q 0) (0, 1) = a :=
      ((hPq.comp_hasDerivAt (q 0)
        ((hasDerivAt_const (q 0) (q 1)).prodMk (hasDerivAt_id' (q 0)))).unique hda :)
    have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp q
      (hF.differentiable (by simp) q).hasFDerivAt).unique
      ((hPq.comp q (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).prod
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3))).hasFDerivAt)).congr_of_eventuallyEq
          (Eventually.of_forall fun z => by simp [F]))
    have h2 := DFunLike.congr_fun h1 v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, PiLp.proj_apply]
      at h2
    rw [h2, show (v 1, v 0) = v 1 • ((1 : ℝ), (0 : ℝ)) + v 0 • ((0 : ℝ), (1 : ℝ)) by simp,
      map_add, map_smul, map_smul, ha', smul_eq_mul, smul_eq_mul]
    ring
  have hFg : ∀ k, ∀ y ∈ Icc lo hi, F (g k y) = G k y := fun k y hy => by
    have hyU := hU y hy
    have hΨk : Ψ y (g k y 0) = G k y 0 := (hΨ y hyU).2.2 k
    have hZk : stepSum g₀ D y (g k y 0) = G k y 2 - g k y 2 := stepSum_apply hyU.1 k
    by_cases hmid : lo + η ≤ y ∧ y ≤ hi - η
    · ext i
      fin_cases i <;> simp [F, P, Z, hgy, hGy, hΨk, hZk, hw1 y hmid.1 hmid.2]
    · have he : G k y = g k y := by
        refine hend k y hy ?_
        rcases not_and_or.1 hmid with h | h
        exacts [Or.inl (le_of_not_ge h), Or.inr (le_of_not_ge h)]
      ext i
      fin_cases i <;> simp [F, P, Z, hgy, hΨk, hZk, he]
  -- the cut-off
  set K : Set Space := (⋃ k, g k '' Icc lo hi) ∪ ⋃ k, G k '' Icc lo hi
  have hK : IsCompact K := (isCompact_iUnion fun k => isCompact_Icc.image (hg k).continuous).union
    (isCompact_iUnion fun k => isCompact_Icc.image (hG k).continuous)
  have hK1 : ∀ q ∈ K, |q 0| < 1 ∧ |q 2| < 1 := by
    rintro q (h | h) <;> obtain ⟨k, y, hy, rfl⟩ := mem_iUnion.1 h
    exacts [hgi k y hy, hGi k y hy]
  obtain ⟨ρ, hρ, hρK⟩ := hK.exists_forall_le' (a := 0)
    (f := fun q => 1 - max |q 0| |q 2|) (by fun_prop) fun q hq => by
      simpa using sub_pos.2 (max_lt (hK1 q hq).1 (hK1 q hq).2)
  set ρ' := min ρ 1
  have hρ' : 0 < ρ' ∧ ρ' ≤ 1 ∧ ρ' ≤ ρ := ⟨lt_min hρ one_pos, min_le_right _ _, min_le_left _ _⟩
  set χ : Space → ℝ := fun q =>
    evenCutoff (1 - ρ' / 2) (1 - ρ' / 4) (q 0) * evenCutoff (1 - ρ' / 2) (1 - ρ' / 4) (q 2)
  have hχ : ContDiff ℝ ∞ χ := ((Canon.Skein.contDiff_evenCutoff _ _).comp (hproj 0)).mul
    ((Canon.Skein.contDiff_evenCutoff _ _).comp (hproj 2))
  have hχ0 : ∀ q, ¬(|q 0| ≤ 1 ∧ |q 2| ≤ 1) → χ q = 0 := fun q hq => by
    rcases not_and_or.1 hq with h | h
    · simp [χ, Canon.Skein.evenCutoff_of_le_abs (c := 1 - ρ' / 2) (d := 1 - ρ' / 4) (by linarith)
        (by linarith) (show 1 - ρ' / 4 ≤ |q 0| by linarith)]
    · simp [χ, Canon.Skein.evenCutoff_of_le_abs (c := 1 - ρ' / 2) (d := 1 - ρ' / 4) (by linarith)
        (by linarith) (show 1 - ρ' / 4 ≤ |q 2| by linarith)]
  have hχ1 : ∀ q ∈ K, ∀ᶠ p in 𝓝 q, χ p = 1 := fun q hq => by
    have h0 : |q 0| < 1 - ρ' / 2 ∧ |q 2| < 1 - ρ' / 2 := by
      have := hρK q hq
      constructor <;> linarith [le_max_left |q 0| |q 2|, le_max_right |q 0| |q 2|]
    filter_upwards [(isOpen_lt (hproj 0).continuous.abs continuous_const).mem_nhds h0.1,
      (isOpen_lt (hproj 2).continuous.abs continuous_const).mem_nhds h0.2] with p hp hp'
    simp [χ, Canon.Skein.evenCutoff_of_abs_le (c := 1 - ρ' / 2) (d := 1 - ρ' / 4) (by linarith)
      (by linarith) (show |p 0| ≤ 1 - ρ' / 2 from le_of_lt hp),
      Canon.Skein.evenCutoff_of_abs_le (c := 1 - ρ' / 2) (d := 1 - ρ' / 4) (by linarith)
      (by linarith) (show |p 2| ≤ 1 - ρ' / 2 from le_of_lt hp')]
  -- the move
  set f : ℝ → Space → Space := fun s q => q + (s * χ q) • (F q - q)
  have hf : ContDiff ℝ ∞ fun p : ℝ × Space => f p.1 p.2 :=
    contDiff_snd.add ((contDiff_fst.mul (hχ.comp contDiff_snd)).smul
      ((hF.comp contDiff_snd).sub contDiff_snd))
  have hfC : ∀ s q, q ∉ columnBox lo hi → f s q = q := fun s q hq => by
    by_cases h : |q 0| ≤ 1 ∧ |q 2| ≤ 1
    · have : q 1 ∉ Ioo lo hi := fun hy => hq ⟨h.1, h.2, Ioo_subset_Icc_self hy⟩
      simp [f, hFout' q this]
    · simp [f, hχ0 q h]
  have hnear : ∀ q, q ∈ strandSet φ T → q ∉ columnBox lo hi ∨
      ∃ k, ∃ y ∈ Icc lo hi, q = g k y := fun q hq => by
    by_cases hb : q ∈ columnBox lo hi
    · obtain ⟨k, y, hy, he⟩ := mem_iUnion.1 (hstrand.subset ⟨hq, hb⟩)
      exact Or.inr ⟨k, y, hy, he.symm⟩
    · exact Or.inl hb
  have hclosed : IsClosed (columnBox lo hi) :=
    ((isClosed_le (hproj 0).continuous.abs continuous_const).inter
      ((isClosed_le (hproj 2).continuous.abs continuous_const).inter
        (isClosed_Icc.preimage (hproj 1).continuous)))
  have hcomp : IsCompact (columnBox lo hi) := Canon.Skein.isCompact_columnBox lo hi
  have hfk : ∀ s k, ∀ y ∈ Icc lo hi, f s (g k y) = g k y + s • (G k y - g k y) := fun s k y hy => by
    have := (hχ1 _ (Or.inl (mem_iUnion.2 ⟨k, y, hy, rfl⟩))).self_of_nhds
    simp [f, this, hFg k y hy]
  have hfbox : ∀ s ∈ Icc (0 : ℝ) 1, ∀ k, ∀ y ∈ Icc lo hi, f s (g k y) ∈ columnBox lo hi := by
    intro s hs k y hy
    rw [hfk s k y hy]
    have hb : ∀ i : Fin 3, |g k y i| < 1 → |G k y i| < 1 →
        |(g k y + s • (G k y - g k y)) i| ≤ 1 := fun i h h' => by
      rw [abs_lt] at h h'
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, abs_le]
      constructor <;> nlinarith [hs.1, hs.2]
    refine ⟨hb 0 (hgi k y hy).1 (hGi k y hy).1, hb 2 (hgi k y hy).2 (hGi k y hy).2, ?_⟩
    simpa [hgy, hGy] using hy
  have hinj : ∀ s ∈ Icc (0 : ℝ) 1, InjOn (f s) (strandSet φ T) := by
    intro s hs q hq q' hq' he
    rcases hnear q hq with hb | ⟨k, y, hy, rfl⟩ <;>
      rcases hnear q' hq' with hb' | ⟨k', y', hy', rfl⟩
    · rwa [hfC s q hb, hfC s q' hb'] at he
    · rw [hfC s q hb] at he
      exact absurd (he ▸ hfbox s hs k' y' hy') hb
    · rw [hfC s q' hb'] at he
      exact absurd (he ▸ hfbox s hs k y hy) hb'
    · rw [hfk s k y hy, hfk s k' y' hy'] at he
      have hy1 := congrArg (fun z : Space => z 1) he
      simp [hgy, hGy] at hy1
      subst hy1
      suffices k = k' by rw [this]
      have hm : StrictMono fun j => g j y 0 + s * (G j y 0 - g j y 0) := fun i j hij => by
        have h1 := hgm y hy hij
        have h2 := hGm y hy hij
        show g i y 0 + s * (G i y 0 - g i y 0) < g j y 0 + s * (G j y 0 - g j y 0)
        rcases hs.1.eq_or_lt with h | h
        · subst h; simpa using h1
        · nlinarith [mul_lt_mul_of_pos_left h2 h,
            mul_le_mul_of_nonneg_left h1.le (sub_nonneg.2 hs.2)]
      exact hm.injective (by simpa using congrArg (fun z : Space => z 0) he)
  have himm : ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ strandSet φ T, Injective (fderiv ℝ (f s) q) := by
    intro s hs q hq
    rcases hnear q hq with hb | ⟨k, y, hy, rfl⟩
    · have : f s =ᶠ[𝓝 q] id := by
        filter_upwards [hclosed.isOpen_compl.mem_nhds hb] with p hp using hfC s p hp
      rw [this.fderiv_eq, fderiv_id]
      exact fun _ _ h => h
    · set q := g k y
      have he : f s =ᶠ[𝓝 q] fun p => p + s • (F p - p) := by
        filter_upwards [hχ1 q (Or.inl (mem_iUnion.2 ⟨k, y, hy, rfl⟩))] with p hp
        simp [f, hp]
      have hd : HasFDerivAt (fun p => p + s • (F p - p))
          (ContinuousLinearMap.id ℝ Space + s • (fderiv ℝ F q - ContinuousLinearMap.id ℝ Space))
          q :=
        (hasFDerivAt_id q).fun_add
          (((hF.differentiable (by simp) q).hasFDerivAt.fun_sub (hasFDerivAt_id q)).const_smul s)
      rw [he.fderiv_eq, hd.fderiv]
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      obtain ⟨a, b, ha, hab⟩ := hF0d q
      have h1 : fderiv ℝ F q v 1 = v 1 :=
        fderiv_apply_of_forall_apply_eq (hF.differentiable (by simp) q) hF1 v
      have hc : ∀ i, v i + s * (fderiv ℝ F q v i - v i) = 0 := fun i => by
        simpa using congrArg (fun z : Space => z i) hv
      have v1 : v 1 = 0 := by simpa [h1] using hc 1
      have v0 : v 0 = 0 := by
        have := hc 0
        rw [hab v, v1] at this
        have hpos : 0 < 1 + s * (a - 1) := by
          rcases hs.1.eq_or_lt with h | h
          · subst h; simp
          · nlinarith [mul_pos h ha, hs.2]
        nlinarith
      have hz : fderiv ℝ F q v 2 = v 2 := by
        have := ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp q
          (hF.differentiable (by simp) q).hasFDerivAt).unique
          (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.add
            ((hZ.differentiable (by simp) (q 1, q 0)).hasFDerivAt.comp q
              ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).prod
                (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3))).hasFDerivAt)).congr_of_eventuallyEq
              (Eventually.of_forall fun z => by simp [F]))
        simpa [v0, v1, Prod.mk_zero_zero] using DFunLike.congr_fun this v
      have v2 : v 2 = 0 := by simpa [hz] using hc 2
      ext i
      fin_cases i
      exacts [v0, v1, v2]
  let m : SpaceMove φ T :=
    { strandFamily := f
      couponFamily := fun _ q => q
      supp := columnBox lo hi
      isCompact_supp := hcomp
      smooth_strandFamily := hf
      smooth_couponFamily := contDiff_snd
      strandFamily_zero := fun q => by simp [f]
      couponFamily_zero := fun _ => rfl
      strandFamily_of_notMem := hfC
      couponFamily_of_notMem := fun _ _ _ => rfl
      immersed_strand := himm
      immersed_coupon := fun _ _ q _ => by
        rw [show (fun q : Space => q) = id from rfl, fderiv_id]
        exact fun _ _ h => h
      injOn_strand := hinj
      injOn_coupon := fun _ _ _ _ _ _ h => h
      eq_of_eq := fun s hs q hq q' hq' h => by
        rcases hnear q hq with hb | ⟨k, y, hy, rfl⟩
        · rwa [hfC s q hb] at h
        · exact absurd (h ▸ hfbox s hs k y hy) (disjoint_left.1 hcoupon hq')
      agree := fun s _ q c p hpq => by
        have hb : q ∉ columnBox lo hi := disjoint_left.1 hcoupon
          (mem_iUnion.2 ⟨c, _, (T.1.label c).portPoint_mem p, hpq.symm⟩)
        have he : f s =ᶠ[𝓝 q] id := by
          filter_upwards [hclosed.isOpen_compl.mem_nhds hb] with p hp using hfC s p hp
        refine ⟨he.self_of_nhds, fun w _ => ⟨1, one_pos, ?_⟩⟩
        rw [he.fderiv_eq, one_smul]
        rfl }
  have hF0d' : ∀ q, ∃ a b, 0 < a ∧ ∀ v, fderiv ℝ F q v 0 = a * v 0 + b * v 1 ∧
      fderiv ℝ F q v 1 = v 1 := fun q => by
    obtain ⟨a, b, ha, hab⟩ := hF0d q
    exact ⟨a, b, ha, fun v =>
      ⟨hab v, fderiv_apply_of_forall_apply_eq (hF.differentiable (by simp) q) hF1 v⟩⟩
  obtain ⟨T', hmov, -, hrest⟩ := m.exists_isMovedIn hφ (C := columnBox lo hi) subset_rfl
    (fun q hq hC => by
      obtain ⟨k, y, hy, rfl⟩ := (hnear q hq).resolve_left (not_not.2 hC)
      exact hfbox 1 (by simp) k y hy)
    (fun c ⟨p, hp, q, hq, he⟩ => absurd hq
      (disjoint_left.1 hcoupon (mem_iUnion.2 ⟨c, p, hp, he.symm⟩)))
  refine ⟨hF, hF1, hFout', hFmono, hF0d', hFg, T', hmov, hrest.trans ?_⟩
  refine Prod.ext (image_congr fun d hd => movePoint_congr ?_
    (direction_proj_of_mem_ribbons hφ.1.injective hd.1)) ?_
  · obtain ⟨k, y, hy, he⟩ :=
        (hnear _ ((ribbonSet_spacePicture hφ).subset ⟨d, hd.1, rfl⟩)).resolve_left
      (not_not.2 hd.2)
    filter_upwards [hχ1 _ (Or.inl (mem_iUnion.2 ⟨k, y, hy, he.symm⟩))] with p hp
    simp [m, f, hp, F, P, Z, w, Ψ, shearMap, shearWeight, g₀, G₀, D]
  · refine eq_empty_of_forall_notMem ?_
    rintro _ ⟨c, ⟨⟨i, hi⟩, p, hp⟩, -⟩
    exact disjoint_left.1 hcoupon (mem_iUnion.2 ⟨i, p.1, p.2,
      (congrFun (congrArg Prod.fst hi) p :)⟩) hp

end RibbonSkein.OtherBridge
