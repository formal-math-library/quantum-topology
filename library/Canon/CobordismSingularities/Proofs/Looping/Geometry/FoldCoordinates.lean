import Canon.CobordismSingularities.Proofs.Looping.Geometry.Gaps
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Coordinates for the fold of the first direction

The first time `t` becomes the coordinate `arctan (t - 1/2)` of `ℝ^∞`, put in at a given place
`p`: the first one, or the second one to keep the half-space of a free boundary.

## Main definitions

* `CobordismSingularities.Looping.squash`: the new coordinate as a function of the time.
* `CobordismSingularities.Looping.insertInf p a v`: the sequence `v` with `a` in place `p`.
* `CobordismSingularities.Looping.foldGraph p`: the map of graph spaces.
* `CobordismSingularities.Looping.foldPoint`, `unfoldAmbient q T`: the map in coordinates and a
  map undoing it where the smooth function `T` is the inverse of `squash`.
-/

open HigherBord Bundle Real
open scoped ContDiff Topology

noncomputable section

namespace CobordismSingularities.Looping

variable {r d l m : ℕ}

/-- The coordinate that replaces the time `t`. -/
def squash (t : ℝ) : ℝ :=
  arctan (t - 1 / 2)

/-- It vanishes in the middle of the unit interval. -/
@[simp]
theorem squash_half : squash (1 / 2) = 0 := by
  simp [squash]

/-- It is injective. -/
theorem squash_injective : Function.Injective squash :=
  fun _ _ h => sub_left_injective (arctan_injective h)

/-- It is continuous. -/
theorem continuous_squash : Continuous squash :=
  continuous_arctan.comp (continuous_id.sub continuous_const)

/-- The sequence `v` with `a` put in at the place `p`. -/
def insertInf (p : ℕ) (a : ℝ) (v : ℕ → ℝ) : ℕ → ℝ :=
  fun i => if i < p then v i else if i = p then a else v (i - 1)

/-- The terms before the new one. -/
theorem insertInf_lt {p i : ℕ} (h : i < p) (a : ℝ) (v : ℕ → ℝ) : insertInf p a v i = v i :=
  if_pos h

/-- The new term. -/
@[simp]
theorem insertInf_self (p : ℕ) (a : ℝ) (v : ℕ → ℝ) : insertInf p a v p = a :=
  (if_neg (lt_irrefl p)).trans (if_pos rfl)

/-- The terms after the new one are moved on by one place. -/
theorem insertInf_succ {p i : ℕ} (h : p ≤ i) (a : ℝ) (v : ℕ → ℝ) :
    insertInf p a v (i + 1) = v i :=
  (if_neg (by omega)).trans (if_neg (by omega))

/-- The new term and the sequence are determined. -/
theorem insertInf_inj {p : ℕ} {a b : ℝ} {v w : ℕ → ℝ} (h : insertInf p a v = insertInf p b w) :
    a = b ∧ v = w := by
  refine ⟨by simpa using congrFun h p, funext fun i => ?_⟩
  rcases lt_or_ge i p with hi | hi
  · simpa only [insertInf_lt hi] using congrFun h i
  · simpa only [insertInf_succ hi] using congrFun h (i + 1)

/-- The map on positions and times of `ℝ^∞`. -/
def foldInfPoint (p : ℕ) (y : TotalInf (d + 1) l) : TotalInf d l :=
  (insertInf p (squash (y.2.1 0)) y.1, Fin.tail y.2.1, y.2.2)

/-- It is injective. -/
theorem foldInfPoint_injective (p : ℕ) :
    Function.Injective (foldInfPoint (d := d) (l := l) p) := by
  intro y y' h
  obtain ⟨h0, h1⟩ := insertInf_inj (congrArg Prod.fst h)
  have h2 : Fin.tail y.2.1 = Fin.tail y'.2.1 := congrArg (fun z => z.2.1) h
  refine Prod.ext h1 (Prod.ext ?_ (congrArg (fun z => z.2.2) h))
  rw [← Fin.cons_self_tail y.2.1, ← Fin.cons_self_tail y'.2.1, h2, squash_injective h0]

variable {X : Type} {F : Type} {E : X → Type}

/-- The map of graph spaces: the derivative on vectors, the values kept. -/
def foldGraph (p : ℕ) (z : GraphInf F E (d + 1) l) : GraphInf F E d l :=
  ((foldInfPoint p z.1.1,
    (insertInf p (z.1.2.2 0 / (1 + (z.1.1.2.1 0 - 1 / 2) ^ 2)) z.1.2.1, Fin.tail z.1.2.2)), z.2)

/-- It commutes with the maps of parameters. -/
theorem map_foldGraph (p : ℕ) (f : Fin (m + 1) → Fin (l + 1)) (z : GraphInf F E (d + 1) m) :
    GraphInf.map f (foldGraph p z) = foldGraph p (GraphInf.map f z) :=
  rfl

/-- The triples with the first time in a given gap. -/
def gapSet {k : ℕ} (I : IntSimplex k l) (a : Fin k) : Set (GraphInf F E (d + 1) l) :=
  {z | Gap I a (z.1.1.2.1 0) z.1.1.2.2}

/-- Positions with a new coordinate, in coordinates. -/
theorem extendZero_insertNth (q : Fin (r + 1)) (a : ℝ) (v : Fin r → ℝ) :
    extendZero (r + 1) (Fin.insertNth (α := fun _ => ℝ) q a v) =
      insertInf q a (extendZero r v) := by
  funext i
  rcases lt_trichotomy i q.1 with hi | rfl | hi
  · rw [insertInf_lt hi]
    have hir : i < r := by omega
    simp only [extendZero, show i < r + 1 by omega, hir, dite_true]
    have h : q.succAbove ⟨i, hir⟩ = ⟨i, by omega⟩ :=
      Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.2 hi)
    rw [← h, Fin.insertNth_apply_succAbove]
  · rw [insertInf_self]
    simp only [extendZero, q.isLt, dite_true, Fin.eta, Fin.insertNth_apply_same]
  · obtain ⟨i, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rw [insertInf_succ (by omega)]
    unfold extendZero
    by_cases hir : i < r
    · rw [dif_pos (show i + 1 < r + 1 by omega), dif_pos hir]
      have h : q.succAbove ⟨i, hir⟩ = ⟨i + 1, by omega⟩ :=
        Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.2 (by simp; omega))
      rw [← h, Fin.insertNth_apply_succAbove]
    · rw [dif_neg (show ¬i + 1 < r + 1 by omega), dif_neg hir]

/-- The map in coordinates. -/
def foldPoint (q : Fin (r + 1)) (x : Total r (d + 1) l) : Total (r + 1) d l :=
  (Fin.insertNth (α := fun _ => ℝ) q (squash (x.2.1 0)) x.1, Fin.tail x.2.1, x.2.2)

/-- In `ℝ^∞` it is the map on positions and times. -/
theorem toInf_foldPoint (q : Fin (r + 1)) (x : Total r (d + 1) l) :
    (foldPoint q x).toInf = foldInfPoint q x.toInf :=
  Prod.ext (extendZero_insertNth _ _ _) rfl

/-- It is continuous. -/
theorem continuous_foldPoint (q : Fin (r + 1)) :
    Continuous (foldPoint (d := d) (l := l) q) := by
  have ht : Continuous fun x : Total r (d + 1) l => x.2.1 :=
    continuous_fst.comp continuous_snd
  refine (Continuous.finInsertNth (A := fun _ => ℝ) q
    (continuous_squash.comp ((continuous_apply (0 : Fin (d + 1))).comp ht))
    continuous_fst).prodMk (Continuous.prodMk ?_ (continuous_snd.comp continuous_snd))
  exact continuous_pi fun i => (continuous_apply i.succ).comp ht

/-- The positions without the coordinate `q`. -/
def removeCoord (q : Fin (r + 1)) : (Fin (r + 1) → ℝ) →L[ℝ] Fin r → ℝ :=
  ContinuousLinearMap.pi fun j =>
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (r + 1) => ℝ) (q.succAbove j)

/-- Taking out what was put in. -/
@[simp]
theorem removeCoord_insertNth (q : Fin (r + 1)) (a : ℝ) (v : Fin r → ℝ) :
    removeCoord q (Fin.insertNth (α := fun _ => ℝ) q a v) = v :=
  funext fun j => Fin.insertNth_apply_succAbove (α := fun _ => ℝ) q a v j

/-- Putting back what was taken out. -/
theorem insertNth_removeCoord (q : Fin (r + 1)) (v : Fin (r + 1) → ℝ) :
    Fin.insertNth (α := fun _ => ℝ) q (v q) (removeCoord q v) = v :=
  Fin.insertNth_eq_iff.2 ⟨rfl, rfl⟩

/-- The ambient map undoing the fold where `T` is the inverse of `squash`. -/
def unfoldAmbient (q : Fin (r + 1)) (T : ℝ → ℝ) (e : Ambient (r + 1) d l) :
    Ambient r (d + 1) l :=
  (removeCoord q e.1, Fin.cons (T (e.1 q)) e.2.1, e.2.2)

/-- It is smooth. -/
theorem contDiff_unfoldAmbient (q : Fin (r + 1)) {T : ℝ → ℝ} (hT : ContDiff ℝ ∞ T) :
    ContDiff ℝ ∞ (unfoldAmbient (d := d) (l := l) q T) := by
  refine ((removeCoord q).contDiff.comp contDiff_fst).prodMk (ContDiff.prodMk ?_
    (contDiff_snd.comp contDiff_snd))
  refine contDiff_pi.2 fun i => ?_
  refine Fin.cases ?_ (fun i => ?_) i
  · simpa [Function.comp_def] using
      hT.comp ((contDiff_apply ℝ ℝ q).comp contDiff_fst)
  · simpa [Function.comp_def] using
      (contDiff_apply ℝ ℝ i).comp (contDiff_fst.comp contDiff_snd)

/-- Its derivative. -/
theorem fderiv_unfoldAmbient (q : Fin (r + 1)) {T : ℝ → ℝ} {c : ℝ} (e e' : Ambient (r + 1) d l)
    (hT : HasDerivAt T c (e.1 q)) :
    fderiv ℝ (unfoldAmbient (d := d) (l := l) q T) e e' =
      (removeCoord q e'.1, Fin.cons (c * e'.1 q) e'.2.1, e'.2.2) := by
  let p₁ : Ambient (r + 1) d l →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (r + 1) => ℝ) q).comp
      (ContinuousLinearMap.fst ℝ _ _)
  let p₂ : Ambient (r + 1) d l →L[ℝ] (Fin d → ℝ) :=
    (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  have h1 : HasFDerivAt (fun e : Ambient (r + 1) d l => T (e.1 q)) (c • p₁) e :=
    hT.comp_hasFDerivAt e p₁.hasFDerivAt
  have h : HasFDerivAt (unfoldAmbient (d := d) (l := l) q T)
      (((removeCoord q).comp (ContinuousLinearMap.fst ℝ _ _)).prod
        (((c • p₁).finCons p₂).prod
          ((ContinuousLinearMap.snd ℝ (Fin d → ℝ) (Fin (l + 1) → ℝ)).comp
            (ContinuousLinearMap.snd ℝ _ _)))) e :=
    ((removeCoord q).hasFDerivAt.comp e hasFDerivAt_fst).prodMk
      ((HasFDerivAt.finCons h1 p₂.hasFDerivAt).prodMk (hasFDerivAt_snd.comp e hasFDerivAt_snd))
  rw [h.fderiv]
  rfl

/-- A smooth function that is the tangent moved by a half near a given point of
`(-π/2, π/2)`: there it is the inverse of `squash`. -/
theorem exists_contDiff_eq_tan {u : ℝ} (hu : u ∈ Set.Ioo (-(π / 2)) (π / 2)) :
    ∃ T : ℝ → ℝ, ContDiff ℝ ∞ T ∧ HasDerivAt T (1 + tan u ^ 2) u ∧
      ∃ V : Set ℝ, IsOpen V ∧ u ∈ V ∧ V ⊆ Set.Ioo (-(π / 2)) (π / 2) ∧
        ∀ y ∈ V, squash (T y) = y ∧ T y = tan y + 1 / 2 := by
  obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (isOpen_Ioo.mem_nhds hu)
  let χ : ContDiffBump u := ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩
  have hV : Set.EqOn (fun y => χ y * tan y) tan (Metric.ball u (ε / 2)) := fun y hy => by
    show χ y * tan y = tan y
    rw [χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy), one_mul]
  have hcos : cos u ≠ 0 := (cos_pos_of_mem_Ioo hu).ne'
  have hsub : Metric.ball u (ε / 2) ⊆ Set.Ioo (-(π / 2)) (π / 2) :=
    Metric.ball_subset_closedBall.trans ((Metric.closedBall_subset_closedBall
      (half_le_self hε.le)).trans hball)
  refine ⟨fun y => χ y * tan y + 1 / 2,
    (contDiff_iff_contDiffAt.2 fun y => ?_).add contDiff_const, ?_,
    Metric.ball u (ε / 2), Metric.isOpen_ball, Metric.mem_ball_self (half_pos hε), hsub,
    fun y hy => ⟨?_, congrArg (· + 1 / 2) (hV hy)⟩⟩
  · by_cases hy : y ∈ tsupport χ
    · rw [χ.tsupport_eq] at hy
      exact χ.contDiffAt.mul (contDiffAt_tan.2 (cos_pos_of_mem_Ioo (hball hy)).ne')
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hy] with x hx
      simp [image_eq_zero_of_notMem_tsupport hx]
  · have h := hasDerivAt_tan hcos
    rw [show 1 / cos u ^ 2 = 1 + tan u ^ 2 by
      rw [← inv_one_add_tan_sq hcos, one_div, inv_inv]] at h
    exact (h.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds u (half_pos hε)) hV)).add_const _
  · rw [show squash (χ y * tan y + 1 / 2) = arctan (χ y * tan y) by simp [squash]]
    exact (congrArg arctan (hV hy)).trans (arctan_tan (hsub hy).1 (hsub hy).2)

end CobordismSingularities.Looping
