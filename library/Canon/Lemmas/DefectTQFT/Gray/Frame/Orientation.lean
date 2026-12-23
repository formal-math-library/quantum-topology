import Canon.DefectTQFT.Gray.Picture
import Canon.Lemmas.DefectTQFT.Gray.AxisOrientation
import Canon.Lemmas.DefectTQFT.Gray.Engine.Orientation
import Canon.Lemmas.DefectTQFT.Gray.Frame.Master
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Maps between frames keep orientations

A map between frames is triangular in the height and the last two coordinates: it moves the level
increasingly and, at each height, the middle coordinate increasingly. So it keeps the orientation
of space and of lines that rise or fall, and, inside a lane, of surfaces that are graphs over the
last two coordinates.

## Main results

* `DefectTQFT.exists_affine_eqOn_open`: a piecewise affine map is affine somewhere in every open
  set.
* `DefectTQFT.det_edges_pos`, `DefectTQFT.orientValue_frameMap_pos`.
-/

noncomputable section

open Function Set Filter Topology Matrix

namespace DefectTQFT

universe u

/-- A piecewise affine map follows one affine map on some open piece of every open set. -/
theorem exists_affine_eqOn_open {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (Fin m → ℝ) → E} (hf : IsPiecewiseAffine f) {W : Set (Fin m → ℝ)} (hW : IsOpen W)
    (hne : W.Nonempty) :
    ∃ (a : (Fin m → ℝ) →ᵃ[ℝ] E) (V : Set (Fin m → ℝ)),
      V ⊆ W ∧ IsOpen V ∧ V.Nonempty ∧ EqOn f a V := by
  classical
  obtain ⟨A, hA⟩ := hf.exists_finset
  suffices H : ∀ (A : Finset ((Fin m → ℝ) →ᵃ[ℝ] E)) {W : Set (Fin m → ℝ)}, IsOpen W →
      W.Nonempty → (∀ x ∈ W, ∃ a ∈ A, f x = a x) → ∃ (a : (Fin m → ℝ) →ᵃ[ℝ] E)
        (V : Set (Fin m → ℝ)), V ⊆ W ∧ IsOpen V ∧ V.Nonempty ∧ EqOn f a V from
    H A hW hne fun x _ => hA x
  intro A
  induction A using Finset.induction with
  | empty => exact fun _ ⟨x, hx⟩ h => absurd (h x hx) (by simp)
  | @insert a A _ ih =>
    intro W hW hne h
    by_cases hall : ∀ x ∈ W, f x = a x
    · exact ⟨a, W, subset_rfl, hW, hne, hall⟩
    simp only [not_forall] at hall
    obtain ⟨x, hx, hxa⟩ := hall
    obtain ⟨b, V, hVW, hV, hVne, hb⟩ := ih
      (W := W ∩ {y | f y ≠ a y}) (hW.inter (isClosed_eq hf.continuous
        a.continuous_of_finiteDimensional).isOpen_compl) ⟨x, hx, hxa⟩ fun y hy => by
        obtain ⟨b, hb, e⟩ := h y hy.1
        rcases Finset.mem_insert.1 hb with rfl | hb
        · exact absurd e hy.2
        · exact ⟨b, hb, e⟩
    exact ⟨b, V, hVW.trans inter_subset_left, hV, hVne, hb⟩

variable {L : Fin 4 → Type u} {y₁ d₁ : ℝ} {a a' B : ℝ × ℝ × ℝ → ℝ} {c : ℝ → ℝ}
  {T : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)}

/-- A map between frames follows maps of positive determinant. -/
theorem det_frameMap_pos (hT : IsPiecewiseAffine T)
    (hma : ∀ y z, StrictMono fun x => a (x, y, z))
    (hma' : ∀ y z, StrictMono fun x => a' (x, y, z)) (hc : StrictMono c)
    (hTq : ∀ q, a' (T q 0, T q 1, T q 2) = a (q 0, q 1, q 2) ∧
      T q 1 = B (a (q 0, q 1, q 2), q 1, q 2) ∧ T q 2 = c (q 2))
    (hB₁ : ∀ u z y, y₁ ≤ y → B (u, y, z) = y + d₁) {A : (Fin 3 → ℝ) →ᵃ[ℝ] Fin 3 → ℝ}
    {U : Set (Fin 3 → ℝ)} (hU : IsOpen U) (hne : U.Nonempty) (hA : EqOn T A U) :
    0 < LinearMap.det A.linear := by
  have hfar : IsOpen {q : Fin 3 → ℝ | y₁ < q 1} := isOpen_lt continuous_const (continuous_apply 1)
  obtain ⟨R, V, hVW, hV, ⟨x, hx⟩, hR⟩ := exists_affine_eqOn_open hT hfar ⟨fun _ => y₁ + 1, by simp⟩
  have hsame := det_mul_det_pos hT T.injective hU hne hA hV ⟨x, hx⟩ hR
  suffices hpos : 0 < LinearMap.det R.linear from pos_of_mul_pos_left hsame hpos.le
  obtain ⟨t, ht0, ht⟩ := exists_pos_of_eventually_nhds ((((tendsto_ray x (Pi.single 0 1)).eventually
    (hV.mem_nhds hx)).and ((tendsto_ray x (Pi.single 1 1)).eventually (hV.mem_nhds hx))).and
    ((tendsto_ray x (Pi.single 2 1)).eventually (hV.mem_nhds hx)))
  have key : ∀ j : Fin 3, x + t • Pi.single j 1 ∈ V →
      t • R.linear (Pi.single j 1) = T (x + t • Pi.single j 1) - T x := fun j hj => by
    rw [hR hj, hR hx, add_comm x, ← vadd_eq_add, R.map_vadd, map_smul, vadd_eq_add,
      add_sub_cancel_right]
  have e : ∀ j i, x + t • Pi.single j 1 ∈ V → t * R.linear (Pi.single j 1) i =
      T (x + t • Pi.single j 1) i - T x i := fun j i hj => congrFun (key j hj) i
  have h1 : ∀ q ∈ V, T q 1 = q 1 + d₁ := fun q hq => by
    rw [(hTq q).2.1, hB₁ _ _ _ (show y₁ < q 1 from hVW hq).le]
  have h00 : 0 < R.linear (Pi.single 0 1) 0 := by
    refine pos_of_mul_pos_right ?_ ht0.le
    rw [e 0 0 ht.1.1, sub_pos]
    have hlt : a (x 0, x 1, x 2) < a (x 0 + t, x 1, x 2) := hma _ _ (lt_add_of_pos_right _ ht0)
    refine (hma' (x 1 + d₁) (c (x 2))).lt_iff_lt.1 ?_
    show a' (T x 0, x 1 + d₁, c (x 2)) < a' (_, x 1 + d₁, c (x 2))
    have p := (hTq x).1
    have p' := (hTq (x + t • Pi.single 0 1)).1
    rw [h1 x hx, (hTq x).2.2] at p
    rw [h1 _ ht.1.1, (hTq _).2.2] at p'
    simp at p'
    rw [p, p']
    exact hlt
  have h10 : R.linear (Pi.single 0 1) 1 = 0 := by
    have := e 0 1 ht.1.1
    rw [h1 _ ht.1.1, h1 x hx] at this
    simpa [ht0.ne'] using this
  have h20 : R.linear (Pi.single 0 1) 2 = 0 := by
    have := e 0 2 ht.1.1
    rw [(hTq _).2.2, (hTq _).2.2] at this
    simpa [ht0.ne'] using this
  have h11 : R.linear (Pi.single 1 1) 1 = 1 := by
    have := e 1 1 ht.1.2
    rw [h1 _ ht.1.2, h1 x hx] at this
    simp at this
    field_simp [ht0.ne'] at this ⊢
    nlinarith
  have h21 : R.linear (Pi.single 1 1) 2 = 0 := by
    have := e 1 2 ht.1.2
    rw [(hTq _).2.2, (hTq _).2.2] at this
    simpa [ht0.ne'] using this
  have h12 : R.linear (Pi.single 2 1) 1 = 0 := by
    have := e 2 1 ht.2
    rw [h1 _ ht.2, h1 x hx] at this
    simpa [ht0.ne'] using this
  have h22 : 0 < R.linear (Pi.single 2 1) 2 := by
    refine pos_of_mul_pos_right ?_ ht0.le
    rw [e 2 2 ht.2, (hTq _).2.2, (hTq _).2.2, sub_pos]
    simpa using hc (lt_add_of_pos_right (x 2) ht0)
  rw [← LinearMap.det_toMatrix', det_fin_three]
  simp only [LinearMap.toMatrix'_apply, h10, h20, h11, h21, h12]
  nlinarith [mul_pos h00 h22]

/-- The open hull of a nondegenerate tuple is open. -/
theorem isOpen_openHull (q : Fin 4 → Fin 3 → ℝ)
    (h : (Matrix.of fun i : Fin 3 => q i.succ - q 0).det ≠ 0) :
    IsOpen {p | ∃ w ∈ stdSimplex ℝ (Fin 4), (∀ a, 0 < w a) ∧ p = ∑ a, w a • q a} := by
  set M := Matrix.of fun i : Fin 3 => q i.succ - q 0
  have hu : IsUnit M.det := h.isUnit
  have hset : {p | ∃ w ∈ stdSimplex ℝ (Fin 4), (∀ a, 0 < w a) ∧ p = ∑ a, w a • q a} =
      (fun p => (p - q 0) ᵥ* M⁻¹) ⁻¹' {v | (∀ i, 0 < v i) ∧ ∑ i, v i < 1} := by
    ext p
    constructor
    · rintro ⟨w, hw, hpos, rfl⟩
      have e : ∑ a, w a • q a - q 0 = (fun i : Fin 3 => w i.succ) ᵥ* M := by
        funext j
        have hsum := hw.2
        rw [Fin.sum_univ_four] at hsum
        simp only [Fin.sum_univ_four, Fin.sum_univ_three, Pi.add_apply, Pi.sub_apply,
          Pi.smul_apply, smul_eq_mul, vecMul, dotProduct, M, Matrix.of_apply]
        simp only [show (0 : Fin 3).succ = (1 : Fin 4) from rfl,
          show (1 : Fin 3).succ = (2 : Fin 4) from rfl,
          show (2 : Fin 3).succ = (3 : Fin 4) from rfl]
        linear_combination (q 0 j) * hsum
      simp only [mem_preimage, mem_ofPred_eq, e, vecMul_vecMul, mul_nonsing_inv _ hu, vecMul_one]
      refine ⟨fun i => hpos _, ?_⟩
      have hsum := hw.2
      rw [Fin.sum_univ_succ] at hsum
      linarith [hpos 0]
    · rintro ⟨hpos, hlt⟩
      set v := (p - q 0) ᵥ* M⁻¹
      refine ⟨Fin.cons (1 - ∑ i, v i) v, ⟨fun a => ?_, by simp [Fin.sum_univ_succ]⟩,
        fun a => ?_, ?_⟩
      · cases a using Fin.cases with
        | zero => simpa using hlt.le
        | succ i => simpa using (hpos i).le
      · cases a using Fin.cases with
        | zero => simpa using hlt
        | succ i => simpa using hpos i
      · have e : v ᵥ* M = p - q 0 := by rw [vecMul_vecMul, nonsing_inv_mul _ hu, vecMul_one]
        funext j
        have ej := congrFun e j
        simp only [vecMul, dotProduct, M, Matrix.of_apply, Pi.sub_apply, Fin.sum_univ_three,
          Fin.sum_univ_four, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.cons_zero,
          show (0 : Fin 3).succ = (1 : Fin 4) from rfl,
          show (1 : Fin 3).succ = (2 : Fin 4) from rfl,
          show (2 : Fin 3).succ = (3 : Fin 4) from rfl] at ej ⊢
        rw [show (1 : Fin 4) = (0 : Fin 3).succ from rfl,
          show (2 : Fin 4) = (1 : Fin 3).succ from rfl,
          show (3 : Fin 4) = (2 : Fin 3).succ from rfl] at ej ⊢
        simp only [Fin.cons_succ]
        linear_combination -ej
  rw [hset]
  refine IsOpen.preimage ?_ (IsOpen.inter ?_ ?_)
  · refine continuous_pi fun j => ?_
    simp only [vecMul, dotProduct]
    fun_prop
  · show IsOpen {v : Fin 3 → ℝ | ∀ i, 0 < v i}
    rw [show {v : Fin 3 → ℝ | ∀ i, 0 < v i} = univ.pi fun _ => Ioi 0 by ext; simp]
    exact isOpen_set_pi finite_univ fun _ _ => isOpen_Ioi
  · show IsOpen {v : Fin 3 → ℝ | ∑ i, v i < 1}
    exact isOpen_lt (by fun_prop) continuous_const

/-- The edges of an affinely mapped nondegenerate tuple are turned by a linear map of positive
determinant, if all the linear maps that the homeomorphism follows are of positive determinant. -/
theorem det_edges_pos (hT : IsPiecewiseAffine T)
    (hdetT : ∀ (A : (Fin 3 → ℝ) →ᵃ[ℝ] Fin 3 → ℝ) (U : Set (Fin 3 → ℝ)), IsOpen U → U.Nonempty →
      EqOn T A U → 0 < LinearMap.det A.linear) (q : Fin 4 → Fin 3 → ℝ)
    (haff : ∀ w ∈ stdSimplex ℝ (Fin 4), T (∑ a, w a • q a) = ∑ a, w a • T (q a))
    (h : (Matrix.of fun i : Fin 3 => q i.succ - q 0).det ≠ 0) :
    0 < (Matrix.of fun i : Fin 3 => q i.succ - q 0).det *
      (Matrix.of fun i : Fin 3 => T (q i.succ) - T (q 0)).det := by
  have hopen := isOpen_openHull q h
  obtain ⟨A, V, hVW, hV, ⟨p, hp⟩, hA⟩ := exists_affine_eqOn_open hT hopen
    ⟨_, fun _ => (4 : ℝ)⁻¹, ⟨fun _ => by norm_num, by simp⟩, fun _ => by norm_num, rfl⟩
  obtain ⟨w, hw, hpos, rfl⟩ := hVW hp
  have hlin : ∀ i : Fin 3, A.linear (q i.succ - q 0) = T (q i.succ) - T (q 0) := fun i => by
    obtain ⟨t, ht0, ⟨hw0, hV'⟩⟩ := exists_pos_of_eventually_nhds
      ((eventually_lt_nhds (hpos 0)).and
        ((tendsto_ray (∑ a, w a • q a) (q i.succ - q 0)).eventually (hV.mem_nhds hp)))
    set w' : Fin 4 → ℝ := w + t • (Pi.single i.succ 1 - Pi.single 0 1)
    have hsum : ∀ g : Fin 4 → Fin 3 → ℝ, ∑ a, w' a • g a =
        ∑ a, w a • g a + t • (g i.succ - g 0) := fun g => by
      simp [w', add_smul, sub_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum,
        Finset.sum_sub_distrib, Pi.single_apply]
    have hw' : w' ∈ stdSimplex ℝ (Fin 4) := by
      refine ⟨fun a => ?_, by
        simp [w', Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hw.2]⟩
      have := hw.1 a
      by_cases h0 : a = 0
      · subst h0
        simpa [w', (Fin.succ_ne_zero i).symm] using hw0.le
      · simp [w', Pi.single_apply, h0]
        split_ifs <;> nlinarith
    have e1 := haff _ hw'
    rw [hsum q, hsum fun a => T (q a), hA hV', add_comm (∑ a, w a • q a), ← vadd_eq_add,
      A.map_vadd, ← hA hp, haff w hw, map_smul, vadd_eq_add, add_comm] at e1
    exact smul_right_injective _ ht0.ne' (add_left_cancel e1)
  have hdet : (Matrix.of fun i : Fin 3 => T (q i.succ) - T (q 0)).det =
      (Matrix.of fun i : Fin 3 => q i.succ - q 0).det * LinearMap.det A.linear := by
    rw [← LinearMap.det_toMatrix', ← det_transpose (LinearMap.toMatrix' A.linear), ← det_mul]
    congr 1
    ext i j
    rw [Matrix.of_apply, ← hlin, ← LinearMap.toMatrix'_mulVec A.linear]
    simp [Matrix.mul_apply, mulVec, dotProduct, mul_comm]
  rw [hdet, ← mul_assoc]
  exact mul_pos (mul_self_pos.2 h) (hdetT A V hV ⟨_, hp⟩ hA)

/-- A hull on which the height stays in the lanes stays in one lane, so there the middle
coordinate moves by the reparametrisation of that lane. -/
theorem exists_lane_of_hull {n : ℕ} {b : ℕ → ℝ × ℝ → ℝ} (ha : Continuous a)
    (hTq : ∀ q, a' (T q 0, T q 1, T q 2) = a (q 0, q 1, q 2) ∧
      T q 1 = B (a (q 0, q 1, q 2), q 1, q 2) ∧ T q 2 = c (q 2))
    (hlane : ∀ l ≤ n, ∀ u ∈ Icc (2 * (l : ℝ)) (2 * l + 1), ∀ y z, B (u, y, z) = b l (y, z))
    {k : ℕ} (q : Fin (k + 1) → Fin 3 → ℝ)
    (hmem : ∀ w ∈ stdSimplex ℝ (Fin (k + 1)), ∃ l ≤ n,
      a ((∑ i, w i • q i) 0, (∑ i, w i • q i) 1, (∑ i, w i • q i) 2) ∈
        Icc (2 * (l : ℝ)) (2 * l + 1)) :
    ∃ l ≤ n, ∀ w ∈ stdSimplex ℝ (Fin (k + 1)),
      T (∑ i, w i • q i) 1 = b l ((∑ i, w i • q i) 1, (∑ i, w i • q i) 2) := by
  set P : (Fin (k + 1) → ℝ) → ℝ := fun w =>
    a ((∑ i, w i • q i) 0, (∑ i, w i • q i) 1, (∑ i, w i • q i) 2) with hP
  have hPc : Continuous P := ha.comp (by fun_prop)
  obtain ⟨l, hl, hl'⟩ := hmem _ (single_mem_stdSimplex ℝ 0)
  have : PreconnectedSpace (stdSimplex ℝ (Fin (k + 1))) :=
    Subtype.preconnectedSpace (convex_stdSimplex ℝ _).isPreconnected
  have hlc : IsLocallyConstant fun w : stdSimplex ℝ (Fin (k + 1)) =>
      decide (P w.1 ∈ Icc (2 * (l : ℝ)) (2 * l + 1)) := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
    obtain ⟨m, hm, hm'⟩ : ∃ m ≤ n, P x.1 ∈ Icc (2 * (m : ℝ)) (2 * m + 1) := hmem x.1 x.2
    have hnear : ∀ᶠ y in 𝓝 x, P y.1 ∈ Ioo (2 * (m : ℝ) - 1) (2 * m + 2) :=
      (hPc.comp continuous_subtype_val).continuousAt.eventually
        (isOpen_Ioo.mem_nhds
          (show P x.1 ∈ Ioo _ _ from ⟨by linarith [hm'.1], by linarith [hm'.2]⟩))
    filter_upwards [hnear] with y hy
    obtain ⟨j, hj, hj'⟩ : ∃ j ≤ n, P y.1 ∈ Icc (2 * (j : ℝ)) (2 * j + 1) := hmem y.1 y.2
    have hjm : j = m := by
      rcases lt_trichotomy j m with h | h | h
      · have : (j : ℝ) + 1 ≤ m := by exact_mod_cast h
        linarith [hy.1, hj'.2]
      · exact h
      · have : (m : ℝ) + 1 ≤ j := by exact_mod_cast h
        linarith [hy.2, hj'.1]
    subst hjm
    simp only [decide_eq_decide]
    constructor <;> intro h
    all_goals
      rcases lt_trichotomy l j with h' | rfl | h'
      · have : (l : ℝ) + 1 ≤ j := by exact_mod_cast h'
        linarith [h.2, hj'.1, hm'.1]
      · assumption
      · have : (j : ℝ) + 1 ≤ l := by exact_mod_cast h'
        linarith [h.1, hj'.2, hm'.2]
  refine ⟨l, hl, fun w hw => ?_⟩
  have h := hlc.apply_eq_of_preconnectedSpace ⟨w, hw⟩ ⟨_, single_mem_stdSimplex ℝ 0⟩
  simp only [decide_eq_decide] at h
  rw [(hTq _).2.1, hlane l hl _ (h.2 hl')]

/-- A map between frames keeps the orientation that a mark gives to an affinely mapped tuple, for
surfaces inside a lane. -/
theorem orientValue_frameMap_pos (hT : IsPiecewiseAffine T)
    (hma : ∀ y z, StrictMono fun x => a (x, y, z))
    (hma' : ∀ y z, StrictMono fun x => a' (x, y, z)) (hc : StrictMono c)
    (hTq : ∀ q, a' (T q 0, T q 1, T q 2) = a (q 0, q 1, q 2) ∧
      T q 1 = B (a (q 0, q 1, q 2), q 1, q 2) ∧ T q 2 = c (q 2))
    (hB₁ : ∀ u z y, y₁ ≤ y → B (u, y, z) = y + d₁) (μ : Mark L) {k : ℕ}
    (q : Fin (k + 1) → Fin 3 → ℝ)
    (haff : ∀ w ∈ stdSimplex ℝ (Fin (k + 1)), T (∑ a, w a • q a) = ∑ a, w a • T (q a))
    (hlane : ∀ x, μ = .surface x → ∃ (b : ℝ × ℝ → ℝ), (∀ z, StrictMono fun y => b (y, z)) ∧
      ∀ w ∈ stdSimplex ℝ (Fin (k + 1)),
        T (∑ a, w a • q a) 1 = b ((∑ a, w a • q a) 1, (∑ a, w a • q a) 2))
    (h0 : μ.orientValue (List.ofFn fun i : Fin k => q i.succ - q 0) ≠ 0) :
    0 < μ.orientValue (List.ofFn fun i : Fin k => q i.succ - q 0) *
      μ.orientValue (List.ofFn fun i : Fin k => T (q i.succ) - T (q 0)) := by
  rcases k with _ | _ | _ | _ | k
  · cases μ <;> simp [Mark.orientValue] at h0 ⊢
  · cases μ <;> simp [Mark.orientValue] at h0 ⊢
    rw [(hTq (q 1)).2.2, (hTq (q 0)).2.2, mul_mul_mul_comm]
    refine mul_pos (mul_self_pos.2 (by simp)) ?_
    rcases lt_or_gt_of_ne h0 with h | h
    · exact mul_pos_of_neg_of_neg h (sub_neg.2 (hc (sub_neg.1 h)))
    · exact mul_pos h (sub_pos.2 (hc (sub_pos.1 h)))
  · cases μ with
    | surface x =>
      obtain ⟨b, hb, hlane⟩ := hlane x rfl
      set p : Fin 3 → Fin 2 → ℝ := fun a => ![q a 1, q a 2]
      set p' : Fin 3 → Fin 2 → ℝ := fun a => ![b (q a 1, q a 2), q a 2]
      have hsingle : ∀ a, T (q a) 1 = b (q a 1, q a 2) := fun a => by
        have h := hlane _ (single_mem_stdSimplex ℝ a)
        rwa [Finset.sum_eq_single a (fun i _ hi => by simp [Pi.single_eq_of_ne hi])
          (by simp), Pi.single_eq_same, one_smul] at h
      have hv : ∀ r : Fin 3 → Fin 3 → ℝ,
          Mark.orientValue (L := L) (.surface x) (List.ofFn fun i : Fin 2 => r i.succ - r 0) =
            -((x.2 : ℤ) : ℝ) *
              (Matrix.of fun i : Fin 2 => ![r i.succ 1, r i.succ 2] - ![r 0 1, r 0 2]).det := by
        intro r
        simp [Mark.orientValue, det_fin_two]
        ring
      rw [hv q] at h0 ⊢
      rw [hv fun a => T (q a)]
      obtain ⟨hx, hd⟩ := mul_ne_zero_iff.1 h0
      have step₁ := det_updateCol_pos p 0 (f := fun r => b (r 0, r 1))
        (fun w hw => by
          have := hlane w hw
          rw [haff w hw] at this
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hsingle] at this
          simpa [p, Finset.sum_apply] using this.symm)
        (fun r y y' hy => by simpa using hb _ (by linarith : r 0 + y < r 0 + y')) hd
      have hc' : ∀ w ∈ stdSimplex ℝ (Fin 3), c (∑ a, w a * q a 2) = ∑ a, w a * c (q a 2) := by
        intro w hw
        have := congrFun (haff w hw) 2
        simpa [(hTq _).2.2] using this
      have h1 : (Matrix.of fun i : Fin 2 => p i.succ - p 0).updateCol 0
          (fun i => b (p i.succ 0, p i.succ 1) - b (p 0 0, p 0 1)) =
          Matrix.of fun i : Fin 2 => p' i.succ - p' 0 := by
        ext i j; fin_cases j <;> simp [p, p']
      rw [h1] at step₁
      have step₂ := det_updateCol_pos p' 1 (f := fun r => c (r 1))
        (fun w hw => by simpa [p', Finset.sum_apply] using hc' w hw)
        (fun r y y' hy => hc (by simpa using hy))
        (right_ne_zero_of_mul step₁.ne')
      have h2 : (Matrix.of fun i : Fin 2 => p' i.succ - p' 0).updateCol 1
          (fun i => c (p' i.succ 1) - c (p' 0 1)) =
          Matrix.of fun i : Fin 2 =>
            ![T (q i.succ) 1, T (q i.succ) 2] - ![T (q 0) 1, T (q 0) 2] := by
        ext i j; fin_cases j <;> simp [p', hsingle, (hTq _).2.2]
      rw [h2] at step₂
      rw [mul_mul_mul_comm]
      refine mul_pos (mul_self_pos.2 hx) ?_
      rcases lt_or_gt_of_ne hd with h | h
      · exact mul_pos_of_neg_of_neg h (by nlinarith [step₁, step₂])
      · exact mul_pos h (by nlinarith [step₁, step₂])
    | _ => simp [Mark.orientValue] at h0
  · cases μ with
    | bulk v =>
      have hv : ∀ r : Fin 4 → Fin 3 → ℝ,
          Mark.orientValue (L := L) (.bulk v) (List.ofFn fun i : Fin 3 => r i.succ - r 0) =
            (Matrix.of fun i : Fin 3 => r i.succ - r 0).det := by
        intro r
        simp only [List.ofFn_succ, List.ofFn_zero, Mark.orientValue]
        congr 1
        ext i j
        fin_cases i <;> rfl
      rw [hv q] at h0 ⊢
      rw [hv fun a => T (q a)]
      exact det_edges_pos hT
        (fun _ _ hU hne hA => det_frameMap_pos hT hma hma' hc hTq hB₁ hU hne hA)
        q haff h0
    | _ => simp [Mark.orientValue] at h0
  · cases μ <;> simp [Mark.orientValue] at h0

end DefectTQFT

end
