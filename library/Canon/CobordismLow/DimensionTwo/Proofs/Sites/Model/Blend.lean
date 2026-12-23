import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Model.Patches
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.GraphSubmanifold
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Blending two positions of patches with one model

Patches placed in a grid are moved, with domains, times and grid fixed, to any second position of
the same domains: the positions move linearly while the number of the patch and a bounded copy of
the point of the domain appear in spare coordinates with weight `w (1 - w) χ`, so the patches stay
jointly injective immersions.  Where the weight `χ` vanishes the two positions are asked to agree,
and there nothing moves: a closed set where two families agree is kept exactly.  With a standard
second position this moves any member of a normal form to its model.

## Main definitions

* `CobordismLow.Patches.padCoords`, `CobordismLow.Patches.markCoords`: the coordinates used.
* `CobordismLow.Patches.blend`: the patches over the parameters and the interval.

## Main results

* `CobordismLow.Patches.IsPlaced.blend`: they are placed.
* `CobordismLow.Patches.point_blend_zero`, `point_blend_one`: their ends; `deriv_congr`:
  derivatives follow points.
-/

open Set Filter Topology Function Canon.Bordism
open scoped ContDiff unitInterval

noncomputable section

namespace CobordismLow.Patches

/-- The coordinates of `ℝ^N` among `K`, the others zero. -/
def padCoords (N K : ℕ) : (Fin N → ℝ) →L[ℝ] (Fin K → ℝ) :=
  ContinuousLinearMap.pi fun j ↦
    if h : (j : ℕ) < N then ContinuousLinearMap.proj ⟨j, h⟩ else 0

/-- A padded coordinate below `N`. -/
theorem padCoords_apply_of_lt {N K : ℕ} (x : Fin N → ℝ) (j : Fin K) (h : (j : ℕ) < N) :
    padCoords N K x j = x ⟨j, h⟩ := by
  simp [padCoords, h]

/-- The padded coordinates from `N` on vanish. -/
theorem padCoords_apply_of_le {N K : ℕ} (x : Fin N → ℝ) (j : Fin K) (h : N ≤ (j : ℕ)) :
    padCoords N K x j = 0 := by
  simp [padCoords, not_lt.2 h]

/-- Padding into more coordinates loses nothing. -/
theorem padCoords_injective {N K : ℕ} (h : N ≤ K) : Injective (padCoords N K) := fun x y e ↦
  funext fun j ↦ by
    simpa [padCoords_apply_of_lt _ (⟨j, by omega⟩ : Fin K) j.2] using
      congrFun e ⟨j, by omega⟩

/-- Padding does not change the point of the ambient space. -/
theorem inclLinear_padCoords {n N K : ℕ} (h : N ≤ K) (x : Fin N → ℝ) (t : Fin n → ℝ) :
    inclLinear n K (padCoords N K x, t) = inclLinear n N (x, t) := by
  refine Prod.ext (funext fun j ↦ ?_) rfl
  by_cases hj : j < N
  · simp [inclLinear, hj, show j < K by omega, padCoords_apply_of_lt]
  · by_cases hj' : j < K
    · simp [inclLinear, hj, hj',
        padCoords_apply_of_le x (⟨j, hj'⟩ : Fin K) (not_lt.1 hj : N ≤ j)]
    · simp [inclLinear, hj, hj']

/-- The coordinates of `ℝ^(n+1)` placed after the first `K`. -/
def markCoords (K n : ℕ) : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (K + (n + 1)) → ℝ) :=
  ContinuousLinearMap.pi fun j ↦
    if h : K ≤ (j : ℕ) then ContinuousLinearMap.proj ⟨(j : ℕ) - K, by omega⟩ else 0

/-- The placed coordinates are found after the first `K`. -/
theorem markCoords_natAdd {K n : ℕ} (x : Fin (n + 1) → ℝ) (r : Fin (n + 1)) :
    markCoords K n x (Fin.natAdd K r) = x r := by
  simp [markCoords]

/-- The mark of a point of a patch: its number and a bounded copy of the point. -/
def markPoint {n : ℕ} (i : ℕ) (u : Fin n → ℝ) : Fin (n + 1) → ℝ :=
  Fin.cons (i : ℝ) fun r ↦ Real.arctan (u r)

/-- The mark is smooth in the point. -/
theorem contDiff_markPoint {n : ℕ} (i : ℕ) : ContDiff ℝ ∞ (markPoint (n := n) i) :=
  contDiff_pi.2 fun r ↦ Fin.cases
    (by simpa [markPoint] using contDiff_const)
    (fun r ↦ by
      simp only [markPoint, Fin.cons_succ]
      exact Real.contDiff_arctan.comp (contDiff_apply ℝ ℝ r)) r

/-- The mark determines the number and the point. -/
theorem markPoint_eq_iff {n : ℕ} {i j : ℕ} {u v : Fin n → ℝ} :
    markPoint i u = markPoint j v ↔ i = j ∧ u = v := by
  refine ⟨fun h ↦ ⟨Nat.cast_injective (R := ℝ) (by simpa [markPoint] using congrFun h 0),
    funext fun r ↦ ?_⟩, fun ⟨hi, hu⟩ ↦ hi ▸ hu ▸ rfl⟩
  exact Real.arctan_strictMono.injective (by simpa [markPoint] using congrFun h r.succ)

/-- The derivative of the mark is injective. -/
theorem injective_fderiv_markPoint {n : ℕ} (i : ℕ) (u : Fin n → ℝ) :
    Injective (fderiv ℝ (markPoint (n := n) i) u) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv ↦ funext fun r ↦ ?_
  have hp : HasFDerivAt (fun x : Fin n → ℝ ↦ x r)
      (ContinuousLinearMap.proj r : (Fin n → ℝ) →L[ℝ] ℝ) u := hasFDerivAt_apply r u
  have h' : HasFDerivAt (fun x : Fin n → ℝ ↦ markPoint i x r.succ)
      ((1 / (1 + u r ^ 2)) • (ContinuousLinearMap.proj r : (Fin n → ℝ) →L[ℝ] ℝ)) u := by
    simp only [markPoint, Fin.cons_succ]
    exact (Real.hasDerivAt_arctan (u r)).comp_hasFDerivAt u hp
  have hr := congrArg (fun L ↦ L v) (h'.unique
    ((hasFDerivAt_pi'.1 ((contDiff_markPoint i).differentiable (by simp) u).hasFDerivAt) r.succ))
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, hv, map_zero,
    FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul, mul_eq_zero] at hr
  exact hr.resolve_left (by positivity)

/-- The mark stays in a bounded set. -/
theorem norm_markPoint_le {n : ℕ} (i : ℕ) (u : Fin n → ℝ) :
    ‖markPoint i u‖ ≤ i + Real.pi := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun r ↦ ?_
  cases r using Fin.cases with
  | zero => simp [markPoint, Real.pi_pos.le]
  | succ r =>
    have h₁ := Real.neg_pi_div_two_lt_arctan (u r)
    have h₂ := Real.arctan_lt_pi_div_two (u r)
    have h₃ : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    simp only [markPoint, Fin.cons_succ, Real.norm_eq_abs]
    rw [abs_le]
    constructor <;> linarith [Real.pi_pos]

variable {P : Type*} [TopologicalSpace P] {n m : ℕ} (A : Patches P n m) {N : ℕ}
  (y : Fin A.num → (Fin n → ℝ) × P → Fin N → ℝ) (χ : C(P, I))
  (F : Fin A.num → (Fin n → ℝ) × P × I → Fin n → Fin n → ℝ)

/-- The number of coordinates below the marks. -/
abbrev blendBase (N : ℕ) : ℕ := max A.coords N

/-- The position of a point of a blended patch. -/
def blendPosition (i : Fin A.num) (q : (Fin n → ℝ) × P × I) :
    Fin (A.blendBase N + (n + 1)) → ℝ :=
  (1 - (q.2.2 : ℝ)) • padCoords A.coords _ (A.param i (q.1, q.2.1)).1 +
    (q.2.2 : ℝ) • padCoords N _ (y i (q.1, q.2.1)) +
      ((q.2.2 : ℝ) * (1 - (q.2.2 : ℝ)) * (χ q.2.1 : ℝ)) •
        markCoords _ n (markPoint i q.1)

/-- The patches moving from their position to a second one, marked in spare coordinates. -/
abbrev blend : Patches (P × I) n m where
  num := A.num
  coords := A.blendBase N + (n + 1)
  label := A.label
  dom i := {q | (q.1, q.2.1) ∈ A.dom i}
  param i q := (A.blendPosition y χ i q, A.time i (q.1, q.2.1))
  frame := F

/-- The spare coordinates of a blended position. -/
theorem blendPosition_natAdd (i : Fin A.num) (q : (Fin n → ℝ) × P × I) (r : Fin (n + 1)) :
    A.blendPosition y χ i q (Fin.natAdd _ r) =
      (q.2.2 : ℝ) * (1 - (q.2.2 : ℝ)) * (χ q.2.1 : ℝ) * markPoint i q.1 r := by
  simp only [blendPosition, Pi.add_apply, Pi.smul_apply, markCoords_natAdd, smul_eq_mul]
  rw [padCoords_apply_of_le _ _ (show A.coords ≤ (Fin.natAdd (A.blendBase N) r : ℕ) from
      (le_max_left _ _).trans (Nat.le_add_right _ _)),
    padCoords_apply_of_le _ _ (show N ≤ (Fin.natAdd (A.blendBase N) r : ℕ) from
      (le_max_right _ _).trans (Nat.le_add_right _ _))]
  ring

/-- Where the weight of the marks vanishes, the position is one of the two given ones. -/
theorem blendPosition_cases (i : Fin A.num) {p : P} {w : I}
    (hw : (w : ℝ) * (1 - (w : ℝ)) * (χ p : ℝ) = 0)
    (hagree : χ p = 0 → ∀ u, (u, p) ∈ A.dom i →
      padCoords A.coords (A.blendBase N + (n + 1)) (A.param i (u, p)).1 =
        padCoords N _ (y i (u, p))) :
    (∀ u, (u, p) ∈ A.dom i → A.blendPosition y χ i (u, p, w) =
      padCoords A.coords _ (A.param i (u, p)).1) ∨
    (∀ u, (u, p) ∈ A.dom i → A.blendPosition y χ i (u, p, w) = padCoords N _ (y i (u, p))) := by
  rcases mul_eq_zero.1 hw with h | h
  · rcases mul_eq_zero.1 h with h | h
    · exact Or.inl fun u _ ↦ by simp [blendPosition, h]
    · have hw1 : (w : ℝ) = 1 := by linarith
      exact Or.inr fun u _ ↦ by simp [blendPosition, hw1]
  · refine Or.inl fun u hu ↦ ?_
    simp only [blendPosition, h, mul_zero, zero_smul, add_zero,
      ← hagree (Subtype.ext h) u hu, ← add_smul, sub_add_cancel, one_smul]

variable {A y χ F} {k : Fin n → ℕ} {D : MovingGrid P k}

/-- The blended position is smooth along the fibres. -/
theorem isSmoothAlongFibres_blendPosition (hA : A.IsPlaced D)
    (hy : ∀ i, IsSmoothAlongFibres (y i) (A.dom i)) (i : Fin A.num) :
    IsSmoothAlongFibres (A.blendPosition y χ i) {q | (q.1, q.2.1) ∈ A.dom i} := by
  let φ : C(P × I, P) := ⟨Prod.fst, continuous_fst⟩
  have h₁ : IsSmoothAlongFibres (fun q : (Fin n → ℝ) × P × I ↦ (A.param i (q.1, q.2.1)).1)
      {q | (q.1, q.2.1) ∈ A.dom i} :=
    (((hA.smooth i).pullback φ.continuous).mono fun _ hq ↦ hq).comp_left
      (ContinuousLinearMap.fst ℝ (Fin A.coords → ℝ) (Fin n → ℝ))
  have h₂ : IsSmoothAlongFibres (fun q : (Fin n → ℝ) × P × I ↦ y i (q.1, q.2.1))
      {q | (q.1, q.2.1) ∈ A.dom i} := ((hy i).pullback φ.continuous).mono fun _ hq ↦ hq
  have h₃ : IsSmoothAlongFibres
      (fun q : (Fin n → ℝ) × P × I ↦ ((q.2.2 : ℝ), (χ q.2.1 : ℝ), markPoint i q.1))
      {q | (q.1, q.2.1) ∈ A.dom i} :=
    IsSmoothAlongFibres.of_contDiff_param
      (g := fun x : (Fin n → ℝ) × ℝ × ℝ ↦ (x.2.1, x.2.2, markPoint i x.1))
      (contDiff_snd.fst.prodMk (contDiff_snd.snd.prodMk
        ((contDiff_markPoint i).comp contDiff_fst)))
      (φ := fun p : P × I ↦ ((p.2 : ℝ), (χ p.1 : ℝ))) (by fun_prop) _
  exact IsSmoothAlongFibres.comp_contDiff
    (g := fun x : (Fin A.coords → ℝ) × (Fin N → ℝ) × ℝ × ℝ × (Fin (n + 1) → ℝ) ↦
      (1 - x.2.2.1) • padCoords A.coords (A.blendBase N + (n + 1)) x.1 +
        x.2.2.1 • padCoords N (A.blendBase N + (n + 1)) x.2.1 +
          (x.2.2.1 * (1 - x.2.2.1) * x.2.2.2.1) • markCoords (A.blendBase N) n x.2.2.2.2)
    (by fun_prop) (h₁.prodMk (h₂.prodMk h₃)) ((hA.isOpen i).preimage (by fun_prop))

/-- Blended positions with equal times come from one point of one patch: at a positive weight of
the marks by the mark, otherwise by one of the two positions. -/
theorem eq_of_blendPosition_eq (hA : A.IsPlaced D)
    (hinj : ∀ {s i i' u u'}, (u, s) ∈ A.dom i → (u', s) ∈ A.dom i' →
      y i (u, s) = y i' (u', s) → A.time i (u, s) = A.time i' (u', s) → i = i' ∧ u = u')
    {p : P} {w : I} (hagree : χ p = 0 → ∀ i u, (u, p) ∈ A.dom i →
      padCoords A.coords (A.blendBase N + (n + 1)) (A.param i (u, p)).1 =
        padCoords N _ (y i (u, p)))
    {i i' : Fin A.num} {u u' : Fin n → ℝ} (hu : (u, p) ∈ A.dom i) (hu' : (u', p) ∈ A.dom i')
    (e : A.blendPosition y χ i (u, p, w) = A.blendPosition y χ i' (u', p, w))
    (ht : A.time i (u, p) = A.time i' (u', p)) : i = i' ∧ u = u' := by
  have hinjA : padCoords A.coords (A.blendBase N + (n + 1)) (A.param i (u, p)).1 =
      padCoords A.coords _ (A.param i' (u', p)).1 → i = i' ∧ u = u' := fun h ↦
    hA.inj hu hu' (Prod.ext
      (padCoords_injective ((le_max_left _ _).trans (Nat.le_add_right _ _)) h) ht)
  rcases eq_or_ne ((w : ℝ) * (1 - (w : ℝ)) * (χ p : ℝ)) 0 with hb | hb
  · rcases mul_eq_zero.1 hb with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact hinjA (by simpa [blendPosition, h] using e)
      · have hw : (w : ℝ) = 1 := by linarith
        refine hinj hu hu' (padCoords_injective
          ((le_max_right A.coords N).trans (Nat.le_add_right _ (n + 1))) ?_) ht
        simpa [blendPosition, hw] using e
    · simp only [blendPosition, h, mul_zero, zero_smul, add_zero] at e
      rw [← hagree (Subtype.ext h) i u hu, ← hagree (Subtype.ext h) i' u' hu', ← add_smul,
        ← add_smul, sub_add_cancel, one_smul, one_smul] at e
      exact hinjA e
  · obtain ⟨hi, hu⟩ := markPoint_eq_iff.1 <| funext fun r ↦ mul_left_cancel₀ hb <|
      (A.blendPosition_natAdd y χ i (u, p, w) r).symm.trans
        ((congrFun e _).trans (A.blendPosition_natAdd y χ i' (u', p, w) r))
    exact ⟨Fin.ext hi, hu⟩

/-- A vector killed by a blended position and by the time is zero. -/
theorem eq_zero_of_fderiv_blendPosition (hA : A.IsPlaced D)
    (hy : ∀ i, IsSmoothAlongFibres (y i) (A.dom i))
    (himm : ∀ {i q}, q ∈ A.dom i →
      Injective fun v ↦ (fibreDeriv (y i) q v, (A.deriv i q v).2))
    {p : P} {w : I} (hagree : χ p = 0 → ∀ i u, (u, p) ∈ A.dom i →
      padCoords A.coords (A.blendBase N + (n + 1)) (A.param i (u, p)).1 =
        padCoords N _ (y i (u, p)))
    {i : Fin A.num} {u : Fin n → ℝ} (hu : (u, p) ∈ A.dom i) {v : Fin n → ℝ}
    (hv : fderiv ℝ (fun x ↦ A.blendPosition y χ i (x, p, w)) u v = 0)
    (ht : (A.deriv i (u, p) v).2 = 0) : v = 0 := by
  set K := A.blendBase N + (n + 1)
  have hnhds : {x : Fin n → ℝ | (x, p) ∈ A.dom i} ∈ 𝓝 u :=
    ((hA.isOpen i).preimage (Continuous.prodMk_left p)).mem_nhds hu
  rcases eq_or_ne ((w : ℝ) * (1 - (w : ℝ)) * (χ p : ℝ)) 0 with hb | hb
  · rcases A.blendPosition_cases y χ i hb (fun h ↦ hagree h i) with hc | hc
    · rw [(((padCoords A.coords K).hasFDerivAt.comp u
        ((hA.smooth i).hasFDerivAt hu).fst).congr_of_eventuallyEq
          (eventually_of_mem hnhds hc)).fderiv] at hv
      exact (injective_iff_map_eq_zero _).1 (hA.injective_deriv hu) v (Prod.ext
        ((injective_iff_map_eq_zero _).1
          (padCoords_injective ((le_max_left _ _).trans (Nat.le_add_right _ _))) _ hv) ht)
    · rw [(((padCoords N K).hasFDerivAt.comp u
        ((hy i).hasFDerivAt hu)).congr_of_eventuallyEq (eventually_of_mem hnhds hc)).fderiv] at hv
      refine himm hu (Prod.ext ?_ ?_)
      · exact ((injective_iff_map_eq_zero _).1 (padCoords_injective
          ((le_max_right A.coords N).trans (Nat.le_add_right _ (n + 1)))) _ hv).trans
            (map_zero _).symm
      · simp [ht]
  · refine (injective_iff_map_eq_zero _).1 (injective_fderiv_markPoint i u) v
      (funext fun r ↦ ?_)
    have hd := (isSmoothAlongFibres_blendPosition (χ := χ) hA hy i).hasFDerivAt
      (q := (u, p, w)) hu
    have h₂ : HasFDerivAt (fun x ↦ A.blendPosition y χ i (x, p, w) (Fin.natAdd _ r))
        (((w : ℝ) * (1 - (w : ℝ)) * (χ p : ℝ)) •
          (ContinuousLinearMap.proj r).comp (fderiv ℝ (markPoint (n := n) i) u)) u := by
      rw [show (fun x ↦ A.blendPosition y χ i (x, p, w) (Fin.natAdd _ r)) = fun x ↦
        (w : ℝ) * (1 - (w : ℝ)) * (χ p : ℝ) * markPoint i x r from
        funext fun x ↦ A.blendPosition_natAdd y χ i (x, p, w) r]
      exact ((hasFDerivAt_pi'.1 ((contDiff_markPoint i).differentiable (by simp) u).hasFDerivAt)
        r).const_mul _
    rw [hd.fderiv] at hv
    have h₁ := hasFDerivAt_pi'.1 hd (Fin.natAdd (A.blendBase N) r)
    exact (mul_eq_zero.1 ((congrArg (fun L : (Fin n → ℝ) →L[ℝ] ℝ ↦ L v) (h₂.unique h₁)).trans
      (congrFun hv (Fin.natAdd (A.blendBase N) r)))).resolve_left hb

/-- The blended positions of bounded positions are bounded. -/
theorem isBounded_blendPosition (hA : A.IsPlaced D)
    (hbdd : ∀ i, Bornology.IsBounded (y i '' A.dom i)) (i : Fin A.num) :
    Bornology.IsBounded (A.blendPosition y χ i '' {q | (q.1, q.2.1) ∈ A.dom i}) := by
  obtain ⟨C₁, hC₁⟩ := (hA.bounded i).exists_norm_le
  obtain ⟨C₂, hC₂⟩ := (hbdd i).exists_norm_le
  set K := A.blendBase N + (n + 1)
  refine (Metric.isBounded_closedBall (x := (0 : Fin K → ℝ))
    (r := ‖padCoords A.coords K‖ * max C₁ 0 + ‖padCoords N K‖ * max C₂ 0 +
      ‖markCoords (A.blendBase N) n‖ * ((i : ℕ) + Real.pi))).subset ?_
  rintro _ ⟨⟨u, p, w⟩, hq, rfl⟩
  rw [mem_closedBall_zero_iff]
  obtain ⟨hw₀, hw₁⟩ := w.2
  obtain ⟨hc₀, hc₁⟩ := (χ p).2
  refine (norm_add₃_le).trans (add_le_add (add_le_add ?_ ?_) ?_)
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hw₁)]
    refine le_trans (mul_le_of_le_one_left (norm_nonneg _) (by linarith)) ?_
    exact ((padCoords A.coords K).le_opNorm _).trans <| mul_le_mul_of_nonneg_left
      ((hC₁ _ ⟨(u, p), hq, rfl⟩).trans (le_max_left _ _)) (norm_nonneg _)
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hw₀]
    refine le_trans (mul_le_of_le_one_left (norm_nonneg _) hw₁) ?_
    exact ((padCoords N K).le_opNorm _).trans <| mul_le_mul_of_nonneg_left
      ((hC₂ _ ⟨(u, p), hq, rfl⟩).trans (le_max_left _ _)) (norm_nonneg _)
  · have h₀ : 0 ≤ (w : ℝ) * (1 - (w : ℝ)) := mul_nonneg hw₀ (by linarith)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h₀ hc₀)]
    refine le_trans (mul_le_of_le_one_left (norm_nonneg _) ?_) ?_
    · exact mul_le_one₀ (mul_le_one₀ hw₁ (by linarith) (by linarith)) hc₀ hc₁
    · exact ((markCoords (A.blendBase N) n).le_opNorm _).trans <|
        mul_le_mul_of_nonneg_left (norm_markPoint_le _ _) (norm_nonneg _)

/-- The blended patches are placed, given a placed second position and independent frames, when
the two positions agree where the weight vanishes. -/
theorem IsPlaced.blend [T2Space P] (hA : A.IsPlaced D)
    (hy : ∀ i, IsSmoothAlongFibres (y i) (A.dom i))
    (hinj : ∀ {s i i' u u'}, (u, s) ∈ A.dom i → (u', s) ∈ A.dom i' →
      y i (u, s) = y i' (u', s) → A.time i (u, s) = A.time i' (u', s) → i = i' ∧ u = u')
    (himm : ∀ {i q}, q ∈ A.dom i →
      Injective fun v ↦ (fibreDeriv (y i) q v, (A.deriv i q v).2))
    (hbdd : ∀ i, Bornology.IsBounded (y i '' A.dom i))
    (hF : ∀ i, ContinuousOn (F i) {q | (q.1, q.2.1) ∈ A.dom i})
    (hFind : ∀ {i q}, (q.1, q.2.1) ∈ A.dom i → LinearIndependent ℝ (F i q))
    (hagree : ∀ p, χ p = 0 → ∀ i u, (u, p) ∈ A.dom i →
      padCoords A.coords (A.blendBase N + (n + 1)) (A.param i (u, p)).1 =
        padCoords N _ (y i (u, p))) :
    (A.blend y χ F).IsPlaced (D.comap ⟨Prod.fst, continuous_fst⟩) := by
  let φ : C(P × I, P) := ⟨Prod.fst, continuous_fst⟩
  have hsmooth : ∀ i, IsSmoothAlongFibres ((A.blend y χ F).param i)
      {q | (q.1, q.2.1) ∈ A.dom i} := fun i ↦
    (isSmoothAlongFibres_blendPosition hA hy i).prodMk
      ((((hA.smooth i).pullback φ.continuous).mono fun _ hq ↦ hq).comp_left
        (ContinuousLinearMap.snd ℝ (Fin A.coords → ℝ) (Fin n → ℝ)))
  have htime : ∀ i q v, (q.1, q.2.1) ∈ A.dom i →
      ((A.blend y χ F).deriv i q v).2 = (A.deriv i (q.1, q.2.1) v).2 := fun i q v hq ↦
    congrArg (fun L : (Fin n → ℝ) →L[ℝ] Fin n → ℝ ↦ L v)
      (((hsmooth i).hasFDerivAt hq).snd.unique ((hA.smooth i).hasFDerivAt hq).snd)
  refine
    { isOpen := fun i ↦ (hA.isOpen i).preimage (by fun_prop)
      smooth := hsmooth
      continuousOn_frame := hF
      inj := fun {s} {i} {i'} {u} {u'} hu hu' e ↦ eq_of_blendPosition_eq hA hinj
        (fun h ↦ hagree s.1 h) hu hu' (congrArg Prod.fst e :) (congrArg Prod.snd e :)
      injective_deriv := fun {i} {q} hq ↦ (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
      frame_indep := hFind
      mem_span := fun hq ↦ hA.mem_span hq
      proper := fun i L hL hLbox ↦ hA.isCompact_comap_time φ i hL fun q hq ↦ hLbox q hq
      bounded := fun i ↦ isBounded_blendPosition hA hbdd i
      regular := fun {i q} hq r j hj w ↦ ?_ }
  · refine eq_zero_of_fderiv_blendPosition hA hy himm (w := q.2.2) (fun h ↦ hagree q.2.1 h) hq
      ?_ (by rw [← htime i q v hq, hv]; rfl)
    rw [((hsmooth i).hasFDerivAt (q := q) hq).fst.fderiv]
    exact congrArg Prod.fst hv
  · obtain ⟨v, hv⟩ := hA.regular (i := i) (q := (q.1, q.2.1)) hq r j hj w
    exact ⟨v, fun r' hr ↦ by rw [htime i q v hq]; exact hv r' hr⟩

variable (A y χ F)

/-- The blended patches start at the given points. -/
theorem point_blend_zero (i : Fin A.num) (u : Fin n → ℝ) (p : P) :
    (A.blend y χ F).point i (u, p, 0) = A.point i (u, p) := by
  show inclLinear n (A.blendBase N + (n + 1)) (A.blendPosition y χ i (u, p, 0), _) = _
  rw [show A.blendPosition y χ i (u, p, 0) = padCoords A.coords _ (A.param i (u, p)).1 by
    simp [blendPosition]]
  exact inclLinear_padCoords ((le_max_left _ _).trans (Nat.le_add_right _ _)) _ _

/-- The blended patches end at the second position. -/
theorem point_blend_one (i : Fin A.num) (u : Fin n → ℝ) (p : P) :
    (A.blend y χ F).point i (u, p, 1) = inclLinear n N (y i (u, p), A.time i (u, p)) := by
  show inclLinear n (A.blendBase N + (n + 1)) (A.blendPosition y χ i (u, p, 1), _) = _
  rw [show A.blendPosition y χ i (u, p, 1) = padCoords N _ (y i (u, p)) by simp [blendPosition]]
  exact inclLinear_padCoords ((le_max_right _ _).trans (Nat.le_add_right _ _)) _ _

variable {A}

/-- Two patches with the same points on a slice have the same pushed vectors there. -/
theorem deriv_congr {Q : Type*} [TopologicalSpace Q] {B : Patches Q n m} {i : Fin A.num}
    {j : Fin B.num} {u : Fin n → ℝ} {p : P} {q : Q} (hu : (u, p) ∈ A.dom i)
    (hA : IsOpen (A.dom i)) (hAs : IsSmoothAlongFibres (A.param i) (A.dom i))
    (hBs : IsSmoothAlongFibres (B.param j) (B.dom j)) (hu' : (u, q) ∈ B.dom j)
    (hpoint : ∀ x, (x, p) ∈ A.dom i → B.point j (x, q) = A.point i (x, p)) (v : Fin n → ℝ) :
    inclLinear n B.coords (B.deriv j (u, q) v) = inclLinear n A.coords (A.deriv i (u, p) v) := by
  let L : ℕ := max A.coords B.coords
  let πA : (Fin A.coords → ℝ) × (Fin n → ℝ) →L[ℝ] (Fin L → ℝ) × (Fin n → ℝ) :=
    (padCoords A.coords L).prodMap (ContinuousLinearMap.id ℝ _)
  let πB : (Fin B.coords → ℝ) × (Fin n → ℝ) →L[ℝ] (Fin L → ℝ) × (Fin n → ℝ) :=
    (padCoords B.coords L).prodMap (ContinuousLinearMap.id ℝ _)
  have hA' : ∀ z, inclLinear n L (πA z) = inclLinear n A.coords z := fun z ↦
    inclLinear_padCoords (le_max_left _ _) z.1 z.2
  have hB' : ∀ z, inclLinear n L (πB z) = inclLinear n B.coords z := fun z ↦
    inclLinear_padCoords (le_max_right _ _) z.1 z.2
  have heq : (fun x ↦ πB (B.param j (x, q))) =ᶠ[𝓝 u] fun x ↦ πA (A.param i (x, p)) := by
    refine eventually_of_mem ((hA.preimage (Continuous.prodMk_left p)).mem_nhds hu) fun x hx ↦ ?_
    refine LeftInverse.injective (projLinear_inclLinear (n := n) (N := L)) ?_
    rw [hA', hB']
    exact hpoint x hx
  have h := ((πB.hasFDerivAt.comp u (hBs.hasFDerivAt hu')).congr_of_eventuallyEq heq.symm).unique
    (πA.hasFDerivAt.comp u (hAs.hasFDerivAt hu))
  rw [← hA', ← hB']
  exact congrArg (inclLinear n L) (congrArg (fun Λ ↦ Λ v) h)

end CobordismLow.Patches
