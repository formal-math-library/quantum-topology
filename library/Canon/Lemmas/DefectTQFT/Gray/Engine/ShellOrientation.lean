/-
Orientations in shells.
-/
import Canon.Lemmas.DefectTQFT.Gray.Engine.PictureChart
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Orientations in shells

A map of the boundary of the cube times an interval that moves every coordinate monotonically by
itself and pushes every face outwards as the height grows sends a frame of a stratum of the
boundary followed by the height to a frame of the same sign as that frame followed by the outward
normal: the cylinder on a sphere drawn in such a shell has the orientation of the product.

## Main results

* `DefectTQFT.exists_slope`, `DefectTQFT.exists_facet_of_cubeBoundary`.
* `DefectTQFT.markVolume_shell_pos`.
-/

open Set

noncomputable section

universe u

namespace DefectTQFT

/-- A function of one coordinate, affine on the hull of a tuple and increasing in this coordinate,
stretches all differences of the coordinate by one positive factor. -/
theorem exists_slope {k : ℕ} {y : Fin (k + 1) → ℝ} {g : ℝ → ℝ} (hg : StrictMono g)
    (haff : ∀ w ∈ stdSimplex ℝ (Fin (k + 1)), g (∑ a, w a * y a) = ∑ a, w a * g (y a)) :
    ∃ c : ℝ, 0 < c ∧ ∀ a, g (y a) - g (y 0) = c * (y a - y 0) := by
  classical
  by_cases h : ∀ a, y a = y 0
  · exact ⟨1, one_pos, fun a => by rw [h a]; simp⟩
  obtain ⟨b, hb⟩ := not_forall.1 h
  refine ⟨(g (y b) - g (y 0)) / (y b - y 0), ?_, fun a => ?_⟩
  · rcases lt_or_gt_of_ne hb with hlt | hlt
    · exact div_pos_of_neg_of_neg (sub_neg.2 (hg hlt)) (sub_neg.2 hlt)
    · exact div_pos (sub_pos.2 (hg hlt)) (sub_pos.2 hlt)
  -- a change of weights that does not move the coordinate does not move the value
  set β : Fin (k + 1) → ℝ := fun i => (y b - y 0) * ((if i = a then 1 else 0) -
    if i = 0 then 1 else 0) - (y a - y 0) * ((if i = b then 1 else 0) - if i = 0 then 1 else 0)
  have hβ : ∀ F : Fin (k + 1) → ℝ, ∑ i, β i * F i =
      (y b - y 0) * (F a - F 0) - (y a - y 0) * (F b - F 0) := fun F => by
    simp [β, sub_mul, mul_sub, Finset.sum_sub_distrib]
  set t : ℝ := ((k : ℝ) + 1)⁻¹ / (∑ i, |β i| + 1)
  have hS : (0 : ℝ) < ∑ i, |β i| + 1 :=
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ => abs_nonneg (β i)) one_pos
  have ht : 0 < t := div_pos (by positivity) hS
  have he : (fun _ : Fin (k + 1) => ((k : ℝ) + 1)⁻¹) ∈ stdSimplex ℝ (Fin (k + 1)) :=
    ⟨fun _ => by positivity, by simp; field_simp⟩
  have hβ0 : ∑ i, β i = 0 := by simpa using hβ fun _ => 1
  have he' : (fun i => ((k : ℝ) + 1)⁻¹ + t * β i) ∈ stdSimplex ℝ (Fin (k + 1)) := by
    refine ⟨fun i => ?_, by simp [Finset.sum_add_distrib, ← Finset.mul_sum, hβ0]; field_simp⟩
    have h1 : |β i| ≤ ∑ i, |β i| + 1 := (Finset.single_le_sum (fun j _ => abs_nonneg (β j))
      (Finset.mem_univ i)).trans (le_add_of_nonneg_right zero_le_one)
    have h2 : t * |β i| ≤ ((k : ℝ) + 1)⁻¹ :=
      (mul_le_mul_of_nonneg_left h1 ht.le).trans_eq (div_mul_cancel₀ _ hS.ne')
    nlinarith [neg_abs_le (β i)]
  have e1 := haff _ he
  have e2 := haff _ he'
  simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, hβ] at e1 e2
  rw [show (y b - y 0) * (y a - y 0) - (y a - y 0) * (y b - y 0) = 0 by ring, mul_zero, add_zero,
    e1] at e2
  have hne : y b - y 0 ≠ 0 := sub_ne_zero.2 hb
  have := (mul_eq_zero.1 (by linarith : t * ((y b - y 0) * (g (y a) - g (y 0)) -
    (y a - y 0) * (g (y b) - g (y 0))) = 0)).resolve_left ht.ne'
  field_simp
  linarith

/-- The outward normal at a point of the boundary of the cube belongs to a face through it. -/
theorem exists_facet_of_cubeBoundary {q : Fin 3 → ℝ} (hq : q ∈ cubeBoundary) :
    ∃ (i : Fin 3) (one : Bool), q i = (if one then 1 else 0) ∧
      cubeOutward q = (if one then (1 : ℝ) else -1) • Pi.single i 1 := by
  obtain ⟨-, j, hj⟩ := hq
  unfold cubeOutward
  split_ifs with h1 h2 h3 h4 h5
  · exact ⟨2, true, h1, by simp⟩
  · exact ⟨2, false, h2, by simp⟩
  · exact ⟨1, true, h3, by simp⟩
  · exact ⟨1, false, h4, by simp⟩
  · exact ⟨0, true, h5, by simp⟩
  · refine ⟨0, false, ?_, by simp⟩
    fin_cases j <;> simp_all

/-- A coordinate that stays in an interval and reaches an end of it at a mean with positive
weights is at that end at every point of the tuple. -/
theorem eq_of_mean_eq {k : ℕ} {x : Fin k → ℝ} {w : Fin k → ℝ} (hw : ∀ a, 0 < w a)
    (hw1 : ∑ a, w a = 1) (one : Bool) (hx : ∀ a, x a ∈ Icc (0 : ℝ) 1)
    (h : ∑ a, w a * x a = if one then 1 else 0) (a : Fin k) : x a = if one then 1 else 0 := by
  cases one
  · exact (mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg
      (fun b _ => mul_nonneg (hw b).le (hx b).1)).1 h a (Finset.mem_univ a))).resolve_left
          (hw a).ne'
  · have h' : ∑ b, w b * (1 - x b) = 0 := by
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hw1, h]
      simp
    have := (mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg
      (fun b _ => mul_nonneg (hw b).le (sub_nonneg.2 (hx b).2))).1 h' a
        (Finset.mem_univ a))).resolve_left (hw a).ne'
    simp only [if_true]
    linarith

variable {L : Fin 4 → Type u}

/-- A frame inside a face followed by the outward normal and its image followed by a vector
pointing out of the face have values of the same sign. -/
theorem Mark.orientValue_shell_pos (m : Mark L) {k : ℕ} {i : Fin 3} {ε : ℝ} (hε : ε ≠ 0)
    {a a' : Fin k → Fin 3 → ℝ} {d : Fin 3 → ℝ} {c : Fin 3 → ℝ} (hc : ∀ l, 0 < c l)
    (ha : ∀ j l, a' j l = c l * a j l) (hi : ∀ j, a j i = 0) (hd : 0 < ε * d i)
    (h : m.orientValue (List.ofFn a ++ [ε • Pi.single i 1]) ≠ 0) :
    0 < m.orientValue (List.ofFn a ++ [ε • Pi.single i 1]) *
      m.orientValue (List.ofFn a' ++ [d]) := by
  have hsq : ∀ {x r : ℝ}, x ≠ 0 → 0 < r → 0 < x * (r * x) := fun hx hr => by
    rw [mul_left_comm]; exact mul_pos hr (mul_self_pos.2 hx)
  have hr : 0 < d i / ε := by
    rcases lt_or_gt_of_ne hε with h' | h'
    · exact div_pos_of_neg_of_neg (neg_of_mul_pos_right hd h'.le) h'
    · exact div_pos (pos_of_mul_pos_right hd h'.le) h'
  have hdi : d i = d i / ε * ε := (div_mul_cancel₀ _ hε).symm
  set r := d i / ε
  rcases k with _ | _ | _ | k
  · cases m with
    | line X σ =>
      simp only [List.ofFn_zero, List.nil_append, Mark.orientValue] at h ⊢
      obtain rfl : i = 2 := by
        by_contra hi2
        simp [hi2] at h
      simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at h ⊢
      rw [hdi, show ((σ : ℤ) : ℝ) * (r * ε) = r * (((σ : ℤ) : ℝ) * ε) by ring]
      exact hsq h hr
    | _ => simp [Mark.orientValue] at h
  · cases m with
    | surface x =>
      simp only [List.ofFn_succ, List.ofFn_zero, List.cons_append, List.nil_append,
        Mark.orientValue, ha] at h ⊢
      fin_cases i
      · simp at h
      · simp only [Fin.mk_one, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at h ⊢ hi hdi
        simp only [hi, zero_mul, mul_zero, sub_zero, Pi.single_eq_of_ne (show (2 : Fin 3) ≠ 1 by
          decide)] at h ⊢
        rw [hdi, show ((x.2 : ℤ) : ℝ) * (c 2 * a 0 2 * (r * ε)) =
          c 2 * r * (((x.2 : ℤ) : ℝ) * (a 0 2 * ε)) by ring]
        exact hsq h (mul_pos (hc 2) hr)
      · simp only [Fin.reduceFinMk, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
          at h ⊢ hi hdi
        simp only [hi, zero_mul, mul_zero, zero_sub, Pi.single_eq_of_ne (show (1 : Fin 3) ≠ 2 by
          decide)] at h ⊢
        rw [hdi, show ((x.2 : ℤ) : ℝ) * (-(c 1 * a 0 1 * (r * ε))) =
          c 1 * r * (((x.2 : ℤ) : ℝ) * (-(a 0 1 * ε))) by ring]
        exact hsq h (mul_pos (hc 1) hr)
    | _ => simp [Mark.orientValue] at h
  · cases m with
    | bulk u =>
      simp only [List.ofFn_succ, List.ofFn_zero, List.cons_append, List.nil_append,
        Mark.orientValue] at h ⊢
      have key : ∀ (b₀ b₁ e : Fin 3 → ℝ), b₀ i = 0 → b₁ i = 0 →
          (Matrix.of ![b₀, b₁, e]).det = (Matrix.of ![b₀, b₁, e i • Pi.single i 1]).det := by
        intro b₀ b₁ e h₀ h₁
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.smul_apply, smul_eq_mul]
        fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at h₀ h₁ ⊢ <;>
          rw [h₀, h₁] <;> simp
      rw [key (a' 0) (a' (Fin.succ 0)) d (by simp [ha, hi]) (by simp [ha, hi])]
      set D := (Matrix.of ![a 0, a (Fin.succ 0), ε • Pi.single i 1]).det
      have : ∃ t : ℝ, 0 < t ∧
          (Matrix.of ![a' 0, a' (Fin.succ 0), d i • Pi.single i 1]).det = t * D := by
        refine ⟨r * (c 0 * c 1 * c 2 / c i), mul_pos hr (div_pos
          (mul_pos (mul_pos (hc 0) (hc 1)) (hc 2)) (hc i)), ?_⟩
        have h₀ := hi 0
        have h₁ := hi (Fin.succ 0)
        simp only [D, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.smul_apply, smul_eq_mul, ha, hdi]
        have := hc i
        fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at h₀ h₁ this ⊢ <;>
          rw [h₀, h₁] <;> simp <;> field_simp
      obtain ⟨t, ht, e⟩ := this
      rw [e]
      exact hsq h ht
    | _ => simp [Mark.orientValue] at h
  · cases m <;> simp [Mark.orientValue, List.ofFn_succ] at h

/-- The cylinder on a sphere drawn by monotone coordinates, outwards with the height, has the
orientation of the product at every prism. -/
theorem markVolume_shell_pos {μ μ' : (Fin 3 → ℝ) → Mark L} {g : Fin 3 → ℝ → ℝ → ℝ}
    {G : (Fin 3 → ℝ) × ℝ → Fin 3 → ℝ} (hG : ∀ z i, G z i = g i (z.1 i) z.2)
    {a b : ℝ} (hg : ∀ i, ∀ s ∈ Icc a b, StrictMono fun x => g i x s)
    (hin : ∀ i, StrictAntiOn (g i 0) (Icc a b)) (hout : ∀ i, StrictMonoOn (g i 1) (Icc a b))
    {k : ℕ} {y : Fin (k + 1) → Fin 3 → ℝ} {t t' : ℝ} (hat : a ≤ t) (htt : t < t') (htb : t' ≤ b)
    (hy : ∀ w ∈ stdSimplex ℝ (Fin (k + 1)), (∀ l, 0 < w l) → ∑ l, w l • y l ∈ cubeBoundary)
    (hyc : ∀ l, ∀ i, y l i ∈ Icc (0 : ℝ) 1)
    (haff : ∀ w ∈ stdSimplex ℝ (Fin (k + 2)),
      G (∑ l, w l • (Fin.snoc (fun l => (y l, t)) (y 0, t') :
        Fin (k + 2) → (Fin 3 → ℝ) × ℝ) l) = ∑ l, w l • G ((Fin.snoc (fun l => (y l, t)) (y 0, t') :
          Fin (k + 2) → (Fin 3 → ℝ) × ℝ) l))
    (hμ : μ' (∑ l, (((k + 1 : ℕ) : ℝ) + 1)⁻¹ • G ((Fin.snoc (fun l => (y l, t)) (y 0, t') :
        Fin (k + 2) → (Fin 3 → ℝ) × ℝ) l)) = μ (∑ l, ((k : ℝ) + 1)⁻¹ • y l))
    (hne : markVolume μ (fun q => [cubeOutward q]) (k + 1) y ≠ 0) :
    0 < markVolume μ (fun q => [cubeOutward q]) (k + 1) y *
      markVolume μ' (fun _ => []) (k + 2) fun l =>
        G ((Fin.snoc (fun l => (y l, t)) (y 0, t') : Fin (k + 2) → (Fin 3 → ℝ) × ℝ) l) := by
  classical
  set P : Fin (k + 2) → (Fin 3 → ℝ) × ℝ := Fin.snoc (fun l => (y l, t)) (y 0, t')
  have he : (fun _ : Fin (k + 1) => ((k : ℝ) + 1)⁻¹) ∈ stdSimplex ℝ (Fin (k + 1)) :=
    ⟨fun _ => by positivity, by simp; field_simp⟩
  obtain ⟨i, one, hbi, hout'⟩ := exists_facet_of_cubeBoundary (hy _ he fun _ => by positivity)
  set bc := ∑ l, ((k : ℝ) + 1)⁻¹ • y l with hbc
  have hyi : ∀ l, y l i = if one then 1 else 0 := fun l => eq_of_mean_eq
    (w := fun _ => ((k : ℝ) + 1)⁻¹) (fun _ => by positivity) (by simp; field_simp) one
    (fun a => hyc a i) (by rw [← hbi]; simp [hbc, Finset.sum_apply]) l
  -- the slopes of the coordinates on the lower end of the prism
  have hslope : ∀ l, ∃ c : ℝ, 0 < c ∧
      ∀ p, g l (y p l) t - g l (y 0 l) t = c * (y p l - y 0 l) := by
    intro l
    refine exists_slope (hg l t ⟨hat, htt.le.trans htb⟩) fun w hw => ?_
    have h := congrFun (haff (Fin.snoc w 0) ⟨fun p => ?_, ?_⟩) l
    · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hG] at h
      simp only [Fin.sum_univ_castSucc (n := k + 1), P, Fin.snoc_castSucc, Fin.snoc_last,
          zero_smul, add_zero, Prod.fst_sum,
        Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, ← Finset.sum_mul, hw.2, one_mul, zero_mul] at h
      exact h
    · cases p using Fin.lastCases with
      | last => simp
      | cast q => simpa using hw.1 q
    · simp [Fin.sum_univ_castSucc, hw.2]
  choose c hc hca using hslope
  have hv' : markVolume μ' (fun _ => []) (k + 2) (fun l => G (P l)) =
      (μ bc).orientValue
        (List.ofFn (fun p : Fin k => G (y p.succ, t) - G (y 0, t)) ++
          [G (y 0, t') - G (y 0, t)]) := by
    show (μ' _).orientValue _ = _
    rw [hμ, List.append_nil, List.ofFn_succ', List.concat_eq_append]
    have h0 : P 0 = (y 0, t) := by
      rw [show (0 : Fin (k + 2)) = Fin.castSucc 0 from rfl]
      exact Fin.snoc_castSucc _ _ _
    congr 2
    · refine congrArg List.ofFn (funext fun p => ?_)
      show G (P _) - G (P 0) = _
      rw [h0, Fin.succ_castSucc]
      exact congrArg (fun z => G z - _) (Fin.snoc_castSucc _ _ _)
    · show [G (P _) - G (P 0)] = _
      rw [h0, show (Fin.last k).succ = Fin.last (k + 1) from rfl]
      exact congrArg (fun z => [G z - _]) (Fin.snoc_last _ _)
  have hv : markVolume μ (fun q => [cubeOutward q]) (k + 1) y =
      (μ bc).orientValue (List.ofFn (fun p : Fin k => y p.succ - y 0) ++
        [(if one then (1 : ℝ) else -1) • Pi.single i 1]) := by
    show (μ bc).orientValue (_ ++ [cubeOutward bc]) = _
    rw [hout']
  rw [hv'] ; rw [hv] at hne ⊢
  refine Mark.orientValue_shell_pos _ (by split <;> norm_num) hc (fun p l => ?_)
    (fun p => by simp [hyi]) ?_ hne
  · simp only [Pi.sub_apply, hG]
    exact hca l p.succ
  · simp only [Pi.sub_apply, hG, hyi]
    have h1 := hin i ⟨hat, htt.le.trans htb⟩ ⟨hat.trans htt.le, htb⟩ htt
    have h2 := hout i ⟨hat, htt.le.trans htb⟩ ⟨hat.trans htt.le, htb⟩ htt
    cases one <;> simp <;> linarith

end DefectTQFT

end
