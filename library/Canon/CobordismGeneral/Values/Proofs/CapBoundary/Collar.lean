import Canon.CobordismGeneral.Values.Proofs.CapBoundary.Stereographic
import Canon.CobordismGeneral.Values.Proofs.Hemispheres.Tilt

/-!
# The collar of the standard minimum

Over the last intervals the standard minimum in `n + 2` coordinates is a collar without critical
points, here cut about the middle of the time before the last, the earlier times being zero.  It
is the start of a family of such collars over the interval, during which the two last coordinates
turn, the spheres on the middle level becoming the cut unit sphere of the first `n + 1` positions
and that time.

## Main definitions

* `CobordismGeneral.Values.collarPatches`, `collarGrid`: the moving collar.
* `CobordismGeneral.Values.collarMember`: its framed families.
* `CobordismGeneral.Values.frameFraming`: a family with a frame as field, as a framed one.

## Main results

* `CobordismGeneral.Values.isPlaced_collar`: it is placed.
* `CobordismGeneral.Values.isRegular_collarMember`: it has no critical point of the last time.
-/

open CategoryTheory Set Function Canon.Bordism Matrix
open CobordismLow (Patches MovingGrid)
open CobordismLow.Slices (IsRegular)
open scoped ContDiff unitInterval

noncomputable section

namespace CobordismGeneral.Values

variable {n : ℕ}

/-- The entries of an index with unit boxes, one cut edge and a last level. -/
def collarLen (n : ℕ) : Fin (n + 1 + 1) → ℕ :=
  Fin.lastCases 0 (Fin.lastCases 2 fun _ ↦ 1)

/-- The direction of the cut. -/
abbrev cutDir (n : ℕ) : Fin (n + 1 + 1) := (Fin.last n).castSucc

/-- The direction of the level. -/
abbrev levelDir (n : ℕ) : Fin (n + 1 + 1) := Fin.last (n + 1)

/-- The two directions differ. -/
theorem cutDir_ne_levelDir : cutDir n ≠ levelDir n :=
  Fin.castSucc_ne_last _

/-- The left ends of the intervals at a stage. -/
def collarLo (u : ℝ) : Fin (n + 1 + 1) → ℕ → ℝ :=
  Fin.lastCases (fun _ ↦ 2 - 7 / 4 * u)
    (Fin.lastCases (fun j ↦ u - 4 + j * (3 - u / 2)) fun _ j ↦ 3 * j - 2)

/-- The right ends of the intervals at a stage. -/
def collarHi (u : ℝ) : Fin (n + 1 + 1) → ℕ → ℝ :=
  Fin.lastCases (fun _ ↦ 4 - 13 / 4 * u)
    (Fin.lastCases (fun j ↦ -2 + j * (3 - u / 2)) fun _ j ↦ 3 * j - 1)

/-- The ends are in order. -/
theorem collarLo_lt_collarHi (u : I) (r : Fin (n + 1 + 1)) (j : ℕ) :
    collarLo (u : ℝ) r j < collarHi (u : ℝ) r j := by
  induction r using Fin.lastCases with
  | last => simp [collarLo, collarHi]; linarith [u.2.1, u.2.2]
  | cast r =>
    induction r using Fin.lastCases with
    | last => simp [collarLo, collarHi]; linarith [u.2.1, u.2.2]
    | cast r => simp [collarLo, collarHi]

/-- The intervals of the collar. -/
def collarGrid (n : ℕ) : MovingGrid I (collarLen n) where
  lo r j := ⟨fun u ↦ collarLo (u : ℝ) r j, by
    induction r using Fin.lastCases with
    | last => simp only [collarLo, Fin.lastCases_last]; fun_prop
    | cast r =>
      induction r using Fin.lastCases with
      | last => simp only [collarLo, Fin.lastCases_castSucc, Fin.lastCases_last]; fun_prop
      | cast r => simp only [collarLo, Fin.lastCases_castSucc]; fun_prop⟩
  hi r j := ⟨fun u ↦ collarHi (u : ℝ) r j, by
    induction r using Fin.lastCases with
    | last => simp only [collarHi, Fin.lastCases_last]; fun_prop
    | cast r =>
      induction r using Fin.lastCases with
      | last => simp only [collarHi, Fin.lastCases_castSucc, Fin.lastCases_last]; fun_prop
      | cast r => simp only [collarHi, Fin.lastCases_castSucc]; fun_prop⟩
  lo_lt_hi r j u := collarLo_lt_collarHi u r j
  monotone_lo r u j j' h := by
    have h' : ((j : ℕ) : ℝ) ≤ (j' : ℕ) := Nat.cast_le.2 h
    change collarLo (u : ℝ) r j ≤ collarLo (u : ℝ) r j'
    have : 0 ≤ 3 - (u : ℝ) / 2 := by linarith [u.2.2]
    induction r using Fin.lastCases with
    | last => simp [collarLo]
    | cast r =>
      induction r using Fin.lastCases with
      | last => simpa [collarLo] using mul_le_mul_of_nonneg_right h' this
      | cast r => simpa [collarLo] using h
  monotone_hi r u j j' h := by
    have h' : ((j : ℕ) : ℝ) ≤ (j' : ℕ) := Nat.cast_le.2 h
    change collarHi (u : ℝ) r j ≤ collarHi (u : ℝ) r j'
    have : 0 ≤ 3 - (u : ℝ) / 2 := by linarith [u.2.2]
    induction r using Fin.lastCases with
    | last => simp [collarHi]
    | cast r =>
      induction r using Fin.lastCases with
      | last => simpa [collarHi] using mul_le_mul_of_nonneg_right h' this
      | cast r => simpa [collarHi] using h

/-- The move of the positions at a stage. -/
def collarShift (u : ℝ) (x : Fin (n + 1 + 1) → ℝ) : Fin (n + 1 + 1) → ℝ :=
  x - u • (Pi.single (cutDir n) (x (cutDir n) + x (levelDir n)) +
    Pi.single (levelDir n) (x (levelDir n)))

/-- The times of a point of the collar. -/
def collarTimes (q : (Fin (n + 1 + 1) → ℝ) × I) : Fin (n + 1 + 1) → ℝ :=
  Pi.single (cutDir n) (q.1 (cutDir n)) +
    Pi.single (levelDir n) ((1 - (q.2 : ℝ) / 2) * (q.1 ⬝ᵥ q.1))

/-- The frame of the coordinates at a stage, turning in the plane of the two last ones. -/
def collarTurn (u : ℝ) (j : Fin (n + 1 + 1)) : Fin (n + 1 + 1) → ℝ :=
  if j = cutDir n then (1 - u) • Pi.single (cutDir n) 1 - u • Pi.single (levelDir n) 1
  else if j = levelDir n then u • Pi.single (cutDir n) 1 + (1 - u) • Pi.single (levelDir n) 1
  else Pi.single j 1

/-- The collar as a patch. -/
abbrev collarPatches (n : ℕ) : Patches I (n + 1 + 1) 1 where
  num := 1
  coords := n + 1 + 1
  label _ := 0
  dom _ := {q | collarTimes q ∈ (collarGrid n).span q.2}
  param _ q := (collarShift (q.2 : ℝ) q.1, collarTimes q)
  frame _ q := collarTurn (q.2 : ℝ)

/-- The time of the cut. -/
@[simp]
theorem collarTimes_cutDir (q : (Fin (n + 1 + 1) → ℝ) × I) :
    collarTimes q (cutDir n) = q.1 (cutDir n) := by
  simp [collarTimes]

/-- The last time. -/
@[simp]
theorem collarTimes_levelDir (q : (Fin (n + 1 + 1) → ℝ) × I) :
    collarTimes q (levelDir n) = (1 - (q.2 : ℝ) / 2) * (q.1 ⬝ᵥ q.1) := by
  simp [collarTimes, cutDir_ne_levelDir.symm]

/-- The times of the cube vanish. -/
theorem collarTimes_cube (q : (Fin (n + 1 + 1) → ℝ) × I) (i : Fin n) :
    collarTimes q i.castSucc.castSucc = 0 := by
  simp [collarTimes]

/-- The points over the span. -/
theorem mem_span_collar {q : (Fin (n + 1 + 1) → ℝ) × I} :
    collarTimes q ∈ (collarGrid n).span q.2 ↔
      q.1 (cutDir n) ∈ Ioo ((q.2 : ℝ) - 4) (4 - (q.2 : ℝ)) ∧
        (1 - (q.2 : ℝ) / 2) * (q.1 ⬝ᵥ q.1) ∈
          Ioo (2 - 7 / 4 * (q.2 : ℝ)) (4 - 13 / 4 * (q.2 : ℝ)) := by
  simp only [MovingGrid.span, mem_ofPred_eq, Fin.forall_fin_succ', collarTimes_levelDir,
    collarTimes_cutDir, collarTimes_cube]
  norm_num [collarGrid, collarLo, collarHi, collarLen, cutDir, levelDir, Fin.val_last]
  intros
  constructor <;> intro <;> linarith

/-- On the collar the point is not zero and bounded. -/
theorem collar_bounds {q : (Fin (n + 1 + 1) → ℝ) × I}
    (hq : collarTimes q ∈ (collarGrid n).span q.2) :
    0 < q.1 ⬝ᵥ q.1 ∧ q.1 ⬝ᵥ q.1 < 4 := by
  obtain ⟨-, h₁, h₂⟩ := mem_span_collar.1 hq
  have hu := q.2.2
  constructor <;> nlinarith [hu.1, hu.2]

/-- The points of the collar lie in the ball of radius two. -/
theorem norm_le_of_mem_collar {q : (Fin (n + 1 + 1) → ℝ) × I}
    (hq : collarTimes q ∈ (collarGrid n).span q.2) : ‖q.1‖ ≤ 2 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_two).2 fun i ↦ ?_
  have hi : q.1 i * q.1 i ≤ q.1 ⬝ᵥ q.1 :=
    Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (q.1 j)) (Finset.mem_univ i)
  have := (collar_bounds hq).2
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> nlinarith

/-- The derivative of the collar. -/
theorem deriv_collar (q : (Fin (n + 1 + 1) → ℝ) × I) (v : Fin (n + 1 + 1) → ℝ) :
    (collarPatches n).deriv (0 : Fin 1) q v = (collarShift (q.2 : ℝ) v,
      Pi.single (cutDir n) (v (cutDir n)) +
        Pi.single (levelDir n) ((1 - (q.2 : ℝ) / 2) * (2 * (q.1 ⬝ᵥ v)))) := by
  obtain ⟨y, u⟩ := q
  let A : ∀ i : Fin (n + 1 + 1), (Fin (n + 1 + 1) → ℝ) →L[ℝ] ℝ := fun i ↦
    ContinuousLinearMap.proj i
  let E : ∀ i : Fin (n + 1 + 1), ℝ →L[ℝ] (Fin (n + 1 + 1) → ℝ) := fun i ↦
    ContinuousLinearMap.single ℝ (fun _ : Fin (n + 1 + 1) ↦ ℝ) i
  let Sh : (Fin (n + 1 + 1) → ℝ) →L[ℝ] (Fin (n + 1 + 1) → ℝ) :=
    ContinuousLinearMap.id ℝ _ - (u : ℝ) •
      ((E (cutDir n)).comp (A (cutDir n) + A (levelDir n)) +
        (E (levelDir n)).comp (A (levelDir n)))
  have hp : HasFDerivAt (fun w ↦ collarShift (u : ℝ) w) Sh y := by
    refine Sh.hasFDerivAt.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ ?_)
    simp [Sh, E, A, collarShift, Pi.single_add]
  let S : (Fin (n + 1 + 1) → ℝ) →L[ℝ] ℝ := ∑ i, (y i • A i + y i • A i)
  have hS : HasFDerivAt (fun w : Fin (n + 1 + 1) → ℝ ↦ w ⬝ᵥ w) S y :=
    (HasFDerivAt.sum fun i _ ↦ (hasFDerivAt_apply (𝕜 := ℝ) i y).mul
      (hasFDerivAt_apply (𝕜 := ℝ) i y)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun w ↦ by simp [dotProduct, Finset.sum_apply])
  have hSv : S v = 2 * (y ⬝ᵥ v) := by
    simp [S, A, dotProduct, Finset.mul_sum, two_mul]
  have ht : HasFDerivAt (fun w ↦ collarTimes (w, u))
      ((E (cutDir n)).comp (A (cutDir n)) +
        (E (levelDir n)).comp ((1 - (u : ℝ) / 2) • S)) y :=
    ((E (cutDir n)).hasFDerivAt.comp y (hasFDerivAt_apply (𝕜 := ℝ) (cutDir n) y)).add
      ((E (levelDir n)).hasFDerivAt.comp y (hS.const_mul (1 - (u : ℝ) / 2)) :)
  change fibreDeriv ((collarPatches n).param (0 : Fin 1)) (y, u) v = _
  rw [show fibreDeriv ((collarPatches n).param (0 : Fin 1)) (y, u) = _ from (hp.prodMk ht).fderiv]
  refine Prod.ext ?_ ?_
  · simp [Sh, E, A, collarShift, Pi.single_add]
  · simp [E, A, hSv, ← Pi.single_smul]

/-- The positions and the time of the cut determine a vector. -/
theorem eq_of_collarShift_eq {u : ℝ} {v v' : Fin (n + 1 + 1) → ℝ}
    (h : collarShift u v = collarShift u v') (h' : v (cutDir n) = v' (cutDir n)) : v = v' := by
  have hl : v (levelDir n) = v' (levelDir n) := by
    have h₁ := congrFun h (levelDir n)
    have h₂ := congrFun h (cutDir n)
    simp [collarShift, cutDir_ne_levelDir.symm, h'] at h₁ h₂
    rcases h₂ with h₂ | h₂
    · exact h₂
    · simpa [h₂] using h₁
  have := h
  simpa [collarShift, h', hl] using this

/-- The last time moves. -/
theorem exists_deriv_collar {q : (Fin (n + 1 + 1) → ℝ) × I}
    (hq : collarTimes q ∈ (collarGrid n).span q.2) (w : Fin (n + 1 + 1) → ℝ) :
    ∃ v, ∀ r', levelDir n ≤ r' → ((collarPatches n).deriv (0 : Fin 1) q v).2 r' = w r' := by
  have h := (collar_bounds hq).1
  have hc : 0 < 1 - (q.2 : ℝ) / 2 := by linarith [q.2.2.2]
  refine ⟨(w (levelDir n) / ((1 - (q.2 : ℝ) / 2) * (2 * (q.1 ⬝ᵥ q.1)))) • q.1,
    fun r' hr' ↦ ?_⟩
  obtain rfl : r' = levelDir n := le_antisymm (Fin.le_last r') hr'
  rw [map_smul, deriv_collar]
  simp only [Prod.smul_snd, Pi.smul_apply, Pi.add_apply, Pi.single_eq_same,
    Pi.single_eq_of_ne cutDir_ne_levelDir.symm, zero_add, smul_eq_mul]
  rw [div_mul_cancel₀]
  exact mul_ne_zero hc.ne' (by linarith)

/-- Over the intervals of the cut both times move. -/
theorem exists_deriv_collar_cut {q : (Fin (n + 1 + 1) → ℝ) × I}
    (hq : collarTimes q ∈ (collarGrid n).span q.2)
    {j : Fin (collarLen n (cutDir n) + 1)}
    (hj : q.1 (cutDir n) ∈ Icc ((collarGrid n).lo (cutDir n) j q.2)
      ((collarGrid n).hi (cutDir n) j q.2)) (w : Fin (n + 1 + 1) → ℝ) :
    ∃ v, ∀ r', cutDir n ≤ r' → ((collarPatches n).deriv (0 : Fin 1) q v).2 r' = w r' := by
  have hu := q.2.2
  have hb := (collar_bounds hq).2
  set c := q.1 (cutDir n) with hcdef
  obtain ⟨-, hlo, -⟩ := mem_span_collar.1 hq
  have hsq : c * c ≤ q.1 ⬝ᵥ q.1 :=
    Finset.single_le_sum (fun i _ ↦ mul_self_nonneg (q.1 i)) (Finset.mem_univ (cutDir n))
  have hne : q.1 ⬝ᵥ q.1 - c * c ≠ 0 := fun h0 ↦ by
    have hj' : (j : ℕ) < 3 := by
      have := j.2
      simpa [collarLen, cutDir] using this
    obtain ⟨h₀, h₁⟩ := hj
    change collarLo (q.2 : ℝ) (cutDir n) j ≤ c at h₀
    change c ≤ collarHi (q.2 : ℝ) (cutDir n) j at h₁
    simp only [collarLo, collarHi, cutDir, Fin.lastCases_castSucc, Fin.lastCases_last] at h₀ h₁
    have he : q.1 ⬝ᵥ q.1 = c * c := by linarith
    rw [he] at hlo hb
    interval_cases (j : ℕ) <;> norm_num at h₀ h₁
    · nlinarith
    · have h2 : c * c ≤ 1 - 3 / 4 * (q.2 : ℝ) := by
        have : c * c ≤ (1 - (q.2 : ℝ) / 2) ^ 2 := by nlinarith
        nlinarith [hu.1, hu.2]
      have := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ 1 - (q.2 : ℝ) / 2)
      nlinarith [hu.1, hu.2]
    · nlinarith
  set a := (w (levelDir n) / ((1 - (q.2 : ℝ) / 2) * 2) - c * w (cutDir n)) /
    (q.1 ⬝ᵥ q.1 - c * c)
  refine ⟨a • (q.1 - Pi.single (cutDir n) c) + Pi.single (cutDir n) (w (cutDir n)),
    fun r' hr' ↦ ?_⟩
  rw [deriv_collar]
  rcases eq_or_lt_of_le hr' with rfl | hlt
  · simp [hcdef]
  · obtain rfl : r' = levelDir n := Fin.ext (by
      have h₁ : n < (r' : ℕ) := hlt
      have h₂ := r'.2
      change (r' : ℕ) = n + 1
      omega)
    have hd : q.1 ⬝ᵥ (a • (q.1 - Pi.single (cutDir n) c) +
        Pi.single (cutDir n) (w (cutDir n))) = a * (q.1 ⬝ᵥ q.1 - c * c) + c * w (cutDir n) := by
      rw [dotProduct_add, dotProduct_smul, dotProduct_sub, dotProduct_single, dotProduct_single,
        smul_eq_mul]
    simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne cutDir_ne_levelDir.symm,
      zero_add, hd]
    simp only [a, div_mul_cancel₀ _ hne, sub_add_cancel]
    rw [← mul_assoc, mul_comm ((1 - (q.2 : ℝ) / 2) * 2),
      div_mul_cancel₀ _ (by linarith [hu.2])]

/-- The times of the collar are continuous. -/
theorem continuous_collarTimes : Continuous (collarTimes (n := n)) :=
  ((continuous_single (A := fun _ : Fin (n + 1 + 1) ↦ ℝ) (cutDir n)).comp (by fun_prop)).add
    ((continuous_single (A := fun _ : Fin (n + 1 + 1) ↦ ℝ) (levelDir n)).comp
      (by unfold dotProduct; fun_prop))

/-- The move of the positions is continuous. -/
theorem continuous_collarShift :
    Continuous fun q : (Fin (n + 1 + 1) → ℝ) × I ↦ collarShift (q.2 : ℝ) q.1 :=
  continuous_fst.sub ((continuous_subtype_val.comp continuous_snd).smul
    (((continuous_single (A := fun _ : Fin (n + 1 + 1) ↦ ℝ) (cutDir n)).comp (by fun_prop)).add
      ((continuous_single (A := fun _ : Fin (n + 1 + 1) ↦ ℝ) (levelDir n)).comp (by fun_prop))))

/-- The turned axes are independent. -/
theorem linearIndependent_collarTurn (u : ℝ) :
    LinearIndependent ℝ (collarTurn (n := n) u) := by
  refine Fintype.linearIndependent_iff.2 fun c hc ↦ ?_
  have hoff : ∀ r, r ≠ cutDir n → r ≠ levelDir n → c r = 0 := fun r h₁ h₂ ↦ by
    have := congrFun hc r
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    rw [Finset.sum_eq_single r] at this
    · simpa [collarTurn, h₁, h₂] using this
    · intro j _ hj
      simp only [collarTurn]
      split_ifs <;> simp [h₁, h₂, hj.symm]
    · simp
  have hsum : ∀ f : Fin (n + 1 + 1) → ℝ,
      (∀ j, j ≠ cutDir n → j ≠ levelDir n → f j = 0) →
      ∑ j, f j = f (cutDir n) + f (levelDir n) := fun f hf ↦ by
    rw [← Finset.sum_pair cutDir_ne_levelDir]
    refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_).symm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    exact hf j hj.1 hj.2
  have e₁ := congrFun hc (cutDir n)
  have e₂ := congrFun hc (levelDir n)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at e₁ e₂
  rw [hsum _ (fun j h₁ h₂ ↦ by simp [hoff j h₁ h₂])] at e₁ e₂
  simp [collarTurn, cutDir_ne_levelDir.symm] at e₁ e₂
  have hd : (1 - u) * (1 - u) + u * u ≠ 0 := by
    nlinarith [sq_nonneg (1 - 2 * u)]
  have h₁ : c (cutDir n) = 0 :=
    (mul_eq_zero.1 (show c (cutDir n) * _ = 0 by
      linear_combination (1 - u) * e₁ - u * e₂)).resolve_right hd
  have h₂ : c (levelDir n) = 0 :=
    (mul_eq_zero.1 (show c (levelDir n) * _ = 0 by
      linear_combination u * e₁ + (1 - u) * e₂)).resolve_right hd
  intro r
  by_cases hr : r = cutDir n
  · rw [hr, h₁]
  by_cases hr' : r = levelDir n
  · rw [hr', h₂]
  exact hoff r hr hr'

/-- The collar is placed. -/
theorem isPlaced_collar (n : ℕ) : (collarPatches n).IsPlaced (collarGrid n) where
  isOpen _ := by
    change IsOpen {q : (Fin (n + 1 + 1) → ℝ) × I | collarTimes q ∈ (collarGrid n).span q.2}
    rw [show {q : (Fin (n + 1 + 1) → ℝ) × I | collarTimes q ∈ (collarGrid n).span q.2} =
      ⋂ r, {q | (collarGrid n).lo r 0 q.2 < collarTimes q r} ∩
        {q | collarTimes q r < (collarGrid n).hi r (Fin.last _) q.2} by
      ext q; simp [MovingGrid.span]]
    refine isOpen_iInter_of_finite fun r ↦ ?_
    exact (isOpen_lt (by fun_prop) ((continuous_apply r).comp continuous_collarTimes)).inter
      (isOpen_lt ((continuous_apply r).comp continuous_collarTimes) (by fun_prop))
  smooth i := by
    let g : (Fin (n + 1 + 1) → ℝ) × ℝ →
        (Fin (n + 1 + 1) → ℝ) × (Fin (n + 1 + 1) → ℝ) := fun z ↦
      (collarShift z.2 z.1, Pi.single (cutDir n) (z.1 (cutDir n)) +
        Pi.single (levelDir n) ((1 - z.2 / 2) * (z.1 ⬝ᵥ z.1)))
    have hs : ∀ r : Fin (n + 1 + 1), ContDiff ℝ ∞ fun z : ℝ ↦
        (Pi.single r z : Fin (n + 1 + 1) → ℝ) := fun r ↦
      (ContinuousLinearMap.single ℝ (fun _ : Fin (n + 1 + 1) ↦ ℝ) r).contDiff
    have hg : ContDiff ℝ ∞ g :=
      (contDiff_fst.sub (contDiff_snd.smul (((hs _).comp (by fun_prop)).add
        ((hs _).comp (by fun_prop))))).prodMk (((hs _).comp (by fun_prop)).add
          ((hs _).comp (by unfold dotProduct; fun_prop)))
    exact IsSmoothAlongFibres.of_contDiff_param hg continuous_subtype_val _
  continuousOn_frame _ := by
    refine (continuous_pi fun j ↦ ?_).continuousOn
    change Continuous fun q : (Fin (n + 1 + 1) → ℝ) × I ↦ collarTurn (q.2 : ℝ) j
    unfold collarTurn
    split_ifs <;> fun_prop
  inj {s i i' v v'} _ _ e := by
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    obtain rfl : i' = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    refine ⟨rfl, eq_of_collarShift_eq (congrArg Prod.fst e) ?_⟩
    simpa using congrFun (congrArg Prod.snd e) (cutDir n)
  injective_deriv {i q} _ v v' e := by
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    rw [deriv_collar, deriv_collar] at e
    refine eq_of_collarShift_eq (congrArg Prod.fst e) ?_
    simpa [cutDir_ne_levelDir] using congrFun (congrArg Prod.snd e) (cutDir n)
  frame_indep {i q} _ := linearIndependent_collarTurn (q.2 : ℝ)
  mem_span hq := hq
  proper i K hK hKD := by
    have hc : Continuous fun q : (Fin (n + 1 + 1) → ℝ) × I ↦ (collarTimes q, q.2) :=
      continuous_collarTimes.prodMk continuous_snd
    refine ((isCompact_closedBall (0 : Fin (n + 1 + 1) → ℝ) 2).prod
      isCompact_univ).of_isClosed_subset ?_ fun q hq ↦
        ⟨mem_closedBall_zero_iff.2 (norm_le_of_mem_collar hq.1), mem_univ _⟩
    convert hK.isClosed.preimage hc using 1
    ext q
    exact ⟨fun hq ↦ hq.2, fun hq ↦ ⟨hKD _ hq, hq⟩⟩
  bounded _ := by
    refine (((isCompact_closedBall (0 : Fin (n + 1 + 1) → ℝ) 2).prod
      (isCompact_univ (X := I))).image continuous_collarShift).isBounded.subset ?_
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨q, ⟨mem_closedBall_zero_iff.2 (norm_le_of_mem_collar hq), mem_univ _⟩, rfl⟩
  regular {i q} hq r j hj w := by
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    induction r using Fin.lastCases with
    | last => exact exists_deriv_collar hq w
    | cast r =>
      induction r using Fin.lastCases with
      | last =>
        refine exists_deriv_collar_cut hq (j := j) ?_ w
        rw [← collarTimes_cutDir q]
        exact hj
      | cast r =>
        exfalso
        obtain ⟨h₁, h₂⟩ : collarLo (q.2 : ℝ) r.castSucc.castSucc j ≤
            collarTimes q r.castSucc.castSucc ∧ collarTimes q r.castSucc.castSucc ≤
              collarHi (q.2 : ℝ) r.castSucc.castSucc j := hj
        simp [collarLo, collarHi, collarTimes_cube] at h₁ h₂
        have hj' : (j : ℕ) < 2 := by
          have := j.2
          simpa [collarLen] using this
        interval_cases (j : ℕ)
        all_goals first | linarith | (norm_num at h₁; done) | norm_num at h₂

/-- The value of the collar at a point: the turned frame. -/
def collarFrame (q : (Fin (n + 1 + 1) → ℝ) × I) (j : Fin (n + 1 + 1)) : Ambient (n + 1 + 1) :=
  inclLinear (n + 1 + 1) (n + 1 + 1)
    ((collarPatches n).deriv (0 : Fin 1) q (collarTurn (q.2 : ℝ) j))

/-- The frame is continuous. -/
theorem continuousOn_collarFrame :
    ContinuousOn (collarFrame (n := n)) ((collarPatches n).dom (0 : Fin 1)) :=
  continuousOn_pi.2 fun j ↦ (inclLinear (n + 1 + 1) (n + 1 + 1)).continuous.comp_continuousOn
    ((((isPlaced_collar n).smooth (0 : Fin 1)).fibreDeriv
      ((isPlaced_collar n).isOpen (0 : Fin 1))).continuousOn.clm_apply
        ((continuous_apply j).comp_continuousOn
          ((isPlaced_collar n).continuousOn_frame (0 : Fin 1))))

/-- The frame is admissible. -/
theorem isAdmissible_collarFrame {q : (Fin (n + 1 + 1) → ℝ) × I}
    (hq : q ∈ (collarPatches n).dom (0 : Fin 1)) :
    (frameType (n + 1 + 1) (n + 1 + 1)).IsAdmissible
      ((LinearMap.range ((collarPatches n).deriv (0 : Fin 1) q).toLinearMap).map
        (inclLinear (n + 1 + 1) (n + 1 + 1)).toLinearMap) (collarFrame q) := by
  refine ⟨?_, fun j ↦ Submodule.mem_map_of_mem ⟨collarTurn (q.2 : ℝ) j, rfl⟩⟩
  refine ((isPlaced_collar n).frame_indep (i := (0 : Fin 1)) hq).map'
    ((inclLinear (n + 1 + 1) (n + 1 + 1)).toLinearMap.comp
      ((collarPatches n).deriv (0 : Fin 1) q).toLinearMap) (LinearMap.ker_eq_bot.2 ?_)
  exact (LeftInverse.injective projLinear_inclLinear).comp
    ((isPlaced_collar n).injective_deriv hq)

/-- The moving collar as families with a frame as field. -/
def collarField {a : SimplexCategory} (g : C(Canon.TopologicalSimplex a.len, I)) :
    StructuredFamily (fieldStructure (frameType (n + 1 + 1) (n + 1 + 1))) 1 (collarLen n) a :=
  patchField (isPlaced_collar n) (v := fun _ ↦ collarFrame) (fun i ↦ by
      obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      exact continuousOn_collarFrame)
    (fun i q hq ↦ by
      obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      exact isAdmissible_collarFrame hq) g

/-- A family with a frame as field, as a framed family. -/
def frameFraming {N m : ℕ} {k : Fin N → ℕ} {a : SimplexCategory}
    (z : StructuredFamily (fieldStructure (frameType N N)) m k a) :
    StructuredFamily (framingStructure N) m k a :=
  ⟨z.family, ({
    vec := CobordismLow.Opens.value z
    continuous_vec := (z.str : TangentField (frameType N N) z.family.total).continuous_value
    linearIndependent := fun p ↦
      ((z.str : TangentField (frameType N N) z.family.total).isAdmissible p).1
    span_eq := fun p ↦ span_value_frame z p } : Framing z.family.total)⟩

/-- **The moving collar as framed families.** -/
def collarMember {a : SimplexCategory} (g : C(Canon.TopologicalSimplex a.len, I)) :
    StructuredFamily (framingStructure (n + 1 + 1)) 1 (collarLen n) a :=
  frameFraming (collarField g)

/-- **The collar has no critical point of the last time.** -/
theorem isRegular_collarMember {a : SimplexCategory} (g : C(Canon.TopologicalSimplex a.len, I)) :
    IsRegular (collarMember (n := n) g).family := by
  intro p hp w
  obtain ⟨i, v, hv, he⟩ := ((isPlaced_collar n).mem_total_family_iff g p).1 hp
  obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  obtain ⟨x, hx⟩ := exists_deriv_collar hv w
  refine ⟨inclLinear (n + 1 + 1) (n + 1 + 1) ((collarPatches n).deriv (0 : Fin 1) (v, g p.2) x),
    ?_, fun r hr ↦ hx r hr⟩
  change _ ∈ verticalTangent ((isPlaced_collar n).family g).total p
  rw [(isPlaced_collar n).total_family,
    (isPlaced_collar n).verticalTangent_piece g _ trivial hv he]
  exact Submodule.mem_map_of_mem (LinearMap.mem_range_self _ x)

end CobordismGeneral.Values
