import Canon.Lemmas.BordismPresentation.StringNet.Planar.Octahedron
import Mathlib.Topology.Order.Compact

/-!
# Discs of the octahedral sphere

The closed halves are discs, and so is the complement of any small neighbourhood of the southern
point: the northern half is continued by a folding of a larger diamond over the southern faces,
two triangles to each of them.

## Main definitions and results

* `BordismPresentation.StringNets.Octahedron.south`: the southern point.
* `BordismPresentation.StringNets.Octahedron.fold`: the folding.
* `BordismPresentation.StringNets.Octahedron.exists_disc_compl_south`: the sphere without the
  southern point is exhausted by discs.
-/

namespace BordismPresentation.StringNets.Octahedron

open Set Filter Topology
open _root_.BordismPresentation.StringNet
open scoped Manifold

/-- The southern point. -/
noncomputable def south : Octahedron :=
  liftPoint (2, false) 0

theorem south_val : south.1 2 = -1 := by
  rw [south, liftPoint_val _ (by simp)]
  simp [lift, sgn]

/-- A point above the southern one is not the southern one. -/
theorem ne_south {v : Octahedron} (h : -1 < v.1 2) : v ≠ south := fun e =>
  lt_irrefl (-1 : ℝ) (by rwa [e, south_val] at h)

/-- Only the southern point is lowest. -/
theorem eq_south {v : Octahedron} (h : v.1 2 ≤ -1) : v = south := by
  have hv := v.2
  have h2 : |v.1 2| = -v.1 2 := abs_of_nonpos (by linarith)
  have h0 : v.1 0 = 0 := abs_eq_zero.1 (by linarith [abs_nonneg (v.1 0), abs_nonneg (v.1 1)])
  have h1 : v.1 1 = 0 := abs_eq_zero.1 (by linarith [abs_nonneg (v.1 0), abs_nonneg (v.1 1)])
  simp only [h0, h1, abs_zero, h2] at hv
  refine Subtype.ext ((funext (forall_cyclic 0 ?_ ?_ ?_)).trans (liftPoint_val _ (by simp)).symm)
  · simp [lift, h0]
  · simp [lift, h1]
  · simp [lift, sgn]
    linarith

/-- The size of a point of the plane in the diamond norm. -/
noncomputable def size (z : ℂ) : ℝ :=
  |z.re| + |z.im|

theorem size_nonneg (z : ℂ) : 0 ≤ size z :=
  add_nonneg (abs_nonneg _) (abs_nonneg _)

theorem continuous_size : Continuous size := by
  unfold size
  fun_prop

/-- A number clamped to an interval round zero. -/
noncomputable def clampAbs (f a : ℝ) : ℝ :=
  max (-f) (min a f)

theorem clampAbs_eq {q : Bool} {a f : ℝ} (hq : sgn q * a = |a|) (hf : 0 ≤ f) :
    clampAbs f a = sgn q * min |a| f := by
  cases q
  · simp only [sgn, cond_false, neg_one_mul] at hq ⊢
    have ha : a ≤ 0 := by linarith [abs_nonneg a]
    rw [clampAbs, min_eq_left (ha.trans hf), ← hq]
    rcases max_cases (-f) a with ⟨e, h⟩ | ⟨e, h⟩ <;> rw [e] <;>
      rcases min_cases (-a) f with ⟨e', h'⟩ | ⟨e', h'⟩ <;> rw [e'] <;> linarith
  · simp only [sgn, cond_true, one_mul] at hq ⊢
    rw [← hq]
    exact max_eq_right (le_min (by linarith [abs_nonneg a]) (by linarith))

/-- The height of the folding. -/
noncomputable def height (e : ℝ) (z : ℂ) : ℝ :=
  max (1 - size z) (e * (1 - size z))

/-- The second coordinate of the folding. -/
noncomputable def foldY (e : ℝ) (z : ℂ) : ℝ :=
  clampAbs (1 - |height e z| - e * e * |z.re|) z.im

/-- The first coordinate of the folding. -/
noncomputable def foldX (e : ℝ) (z : ℂ) : ℝ :=
  clampAbs (1 - |height e z| - |foldY e z|) z.re

/-- The coordinates of the folding. -/
noncomputable def foldVal (e : ℝ) (z : ℂ) : Fin 3 → ℝ :=
  ![foldX e z, foldY e z, height e z]

theorem continuous_foldVal (e : ℝ) : Continuous (foldVal e) := by
  have hh : Continuous (height e) := by
    unfold height size
    fun_prop
  have hy : Continuous (foldY e) := by
    unfold foldY clampAbs
    fun_prop
  have hx : Continuous (foldX e) := by
    unfold foldX clampAbs
    fun_prop
  refine continuous_pi fun j => ?_
  fin_cases j <;> simpa [foldVal]

section

variable {e : ℝ} (he : 0 < e) (he1 : e < 1) {z : ℂ}

include he he1

/-- Inside the first diamond the folding is the northern half. -/
theorem foldVal_of_le (hz : size z ≤ 1) : foldVal e z = ![z.re, z.im, 1 - size z] := by
  have hh : height e z = 1 - size z :=
    max_eq_left (mul_le_of_le_one_left (by linarith) he1.le)
  have he2 : e * e ≤ 1 := mul_le_one₀ he1.le he.le he1.le
  obtain ⟨q₁, h₁⟩ := exists_sgn_mul_eq_abs z.re
  obtain ⟨q₂, h₂⟩ := exists_sgn_mul_eq_abs z.im
  have hb : |z.im| ≤ 1 - |height e z| - e * e * |z.re| := by
    rw [hh, abs_of_nonneg (sub_nonneg.2 hz), size]
    nlinarith [abs_nonneg z.re]
  have hy : foldY e z = z.im := by
    rw [foldY, clampAbs_eq h₂ ((abs_nonneg _).trans hb), min_eq_left hb, ← h₂, ← mul_assoc,
      sgn_mul_self, one_mul]
  have ha : |z.re| = 1 - |height e z| - |foldY e z| := by
    rw [hy, hh, abs_of_nonneg (sub_nonneg.2 hz), size]
    ring
  have hx : foldX e z = z.re := by
    rw [foldX, clampAbs_eq h₁ (ha ▸ abs_nonneg _), ← ha, min_self, ← h₁, ← mul_assoc, sgn_mul_self,
      one_mul]
  rw [foldVal, hx, hy, hh]

/-- Outside it the folding runs down the southern faces. -/
theorem foldVal_of_ge (hz1 : 1 ≤ size z) (hz : size z * e ≤ 1) {q₁ q₂ : Bool}
    (h₁ : sgn q₁ * z.re = |z.re|) (h₂ : sgn q₂ * z.im = |z.im|) {ρ m : ℝ}
    (hρ : ρ = 1 + e * (1 - size z)) (hm : m = min |z.im| (ρ - e * e * |z.re|)) :
    foldVal e z = ![sgn q₁ * (ρ - m), sgn q₂ * m, e * (1 - size z)] ∧
      0 ≤ m ∧ e * e * |z.re| ≤ ρ - m ∧ 0 ≤ ρ ∧ e * e * size z ≤ ρ := by
  have hh : height e z = e * (1 - size z) := max_eq_right (by nlinarith)
  have ht : height e z ≤ 0 := by rw [hh]; nlinarith
  have hρ' : 1 - |height e z| = ρ := by rw [abs_of_nonpos ht, hρ, hh]; ring
  have hlow : e * e * size z ≤ ρ := by rw [hρ]; nlinarith
  have hg : 0 ≤ ρ - e * e * |z.re| := by
    have : e * e * |z.re| ≤ e * e * size z :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg _)) (by positivity)
    linarith
  have hρ0 : 0 ≤ ρ := by nlinarith [size_nonneg z, mul_self_nonneg e]
  have hy : foldY e z = sgn q₂ * m := by rw [foldY, hρ', clampAbs_eq h₂ hg, hm]
  have hm0 : 0 ≤ m := hm ▸ le_min (abs_nonneg _) hg
  have hf : e * e * |z.re| ≤ ρ - m := by linarith [min_le_right |z.im| (ρ - e * e * |z.re|)]
  have hx : foldX e z = sgn q₁ * (ρ - m) := by
    rw [foldX, hρ', hy, abs_mul, abs_sgn, one_mul, abs_of_nonneg hm0,
      clampAbs_eq h₁ (le_trans (by positivity) hf), min_eq_right]
    have he2 : e * e ≤ 1 := mul_le_one₀ he1.le he.le he1.le
    rcases min_choice |z.im| (ρ - e * e * |z.re|) with h | h <;> rw [hm, h]
    · rw [hρ]
      unfold size at hz1 ⊢
      nlinarith
    · nlinarith [abs_nonneg z.re]
  exact ⟨by rw [foldVal, hx, hy, hh], hm0, hf, hρ0, hlow⟩

/-- The folding lands in the sphere. -/
theorem sum_abs_foldVal (hz : size z * e ≤ 1) :
    |foldVal e z 0| + |foldVal e z 1| + |foldVal e z 2| = 1 := by
  rcases le_total (size z) 1 with h | h
  · rw [foldVal_of_le he he1 h]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      abs_of_nonneg (sub_nonneg.2 h)]
    unfold size
    ring
  · obtain ⟨q₁, h₁⟩ := exists_sgn_mul_eq_abs z.re
    obtain ⟨q₂, h₂⟩ := exists_sgn_mul_eq_abs z.im
    obtain ⟨hv, hm, hf, -, -⟩ := foldVal_of_ge he he1 h hz h₁ h₂ rfl rfl
    rw [hv]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, abs_mul, abs_sgn,
      one_mul, abs_of_nonneg hm, abs_of_nonneg (le_trans (by positivity) hf),
      abs_of_pos he, abs_of_nonpos (sub_nonpos.2 h)]
    ring

end

/-- The point over a point of the large diamond, and the point of the first axis outside it. -/
noncomputable def fold (e : ℝ) (z : ℂ) : Octahedron :=
  if h : |foldVal e z 0| + |foldVal e z 1| + |foldVal e z 2| = 1 then ⟨foldVal e z, h⟩
  else firstPoint

variable {e : ℝ} {z w : ℂ}

theorem fold_val (he : 0 < e) (he1 : e < 1) (hz : size z * e ≤ 1) :
    (fold e z).1 = foldVal e z :=
  congrArg Subtype.val (dif_pos (sum_abs_foldVal he he1 hz))

/-- The folding is injective. -/
theorem fold_injOn (he : 0 < e) (he1 : e < 1) : InjOn (fold e) {z | size z * e ≤ 1} := by
  intro z hz w hw hzw
  have hv : foldVal e z = foldVal e w := by rw [← fold_val he he1 hz, hzw, fold_val he he1 hw]
  have hh : height e z = height e w := congrFun hv 2
  have hsz : size z = size w := by
    have hmono : ∀ {a b : ℝ}, a < b → max a (e * a) < max b (e * b) := fun {a b} h =>
      max_lt (h.trans_le (le_max_left _ _))
        ((mul_lt_mul_of_pos_left h he).trans_le (le_max_right _ _))
    rcases lt_trichotomy (1 - size z) (1 - size w) with h | h | h
    · exact absurd hh (hmono h).ne
    · linarith
    · exact absurd hh (hmono h).ne'
  rcases le_or_gt (size z) 1 with h | h
  · rw [foldVal_of_le he he1 h, foldVal_of_le he he1 (hsz ▸ h)] at hv
    exact Complex.ext (congrFun hv 0) (congrFun hv 1)
  obtain ⟨a₁, g₁⟩ := exists_sgn_mul_eq_abs z.re
  obtain ⟨a₂, g₂⟩ := exists_sgn_mul_eq_abs z.im
  obtain ⟨b₁, k₁⟩ := exists_sgn_mul_eq_abs w.re
  obtain ⟨b₂, k₂⟩ := exists_sgn_mul_eq_abs w.im
  obtain ⟨hvz, hmz, hfz, -, hlow⟩ := foldVal_of_ge he he1 h.le hz g₁ g₂ rfl rfl
  obtain ⟨hvw, hmw, hfw, -, -⟩ := foldVal_of_ge he he1 (hsz ▸ h.le) hw k₁ k₂ rfl rfl
  rw [hvz, hvw] at hv
  have hv₁ := congrFun hv 1
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero, ← hsz] at hv₁
  set ρ := 1 + e * (1 - size z) with hρ
  have hzr : |z.re| = size z - |z.im| := by unfold size; ring
  have hwr : |w.re| = size z - |w.im| := by rw [hsz]; unfold size; ring
  have habs := congrArg (|·|) hv₁
  simp only [abs_mul, abs_sgn, one_mul] at habs
  rw [← hsz] at hmw
  rw [abs_of_nonneg hmz, abs_of_nonneg hmw, hzr, hwr] at habs
  have he2 : 0 < e * e := mul_pos he he
  have him : |z.im| = |w.im| := by
    have hmono : ∀ {x y : ℝ}, x < y →
        min x (ρ - e * e * (size z - x)) < min y (ρ - e * e * (size z - y)) := fun {x y} h =>
      lt_min ((min_le_left _ _).trans_lt h) ((min_le_right _ _).trans_lt (by
        linarith [mul_lt_mul_of_pos_left h he2]))
    rcases lt_trichotomy |z.im| |w.im| with h | h | h
    exacts [absurd habs (hmono h).ne, h, absurd habs (hmono h).ne']
  have hre : |z.re| = |w.re| := by rw [hzr, hwr, him]
  have hm : min |z.im| (ρ - e * e * |z.re|) = min |w.im| (ρ - e * e * |w.re|) := by rw [him, hre]
  have hv₀ := congrFun hv 0
  simp only [Matrix.cons_val_zero, ← hsz, ← hρ, ← hm] at hv₀ hv₁
  have hc : ∀ {a b : Bool} {x : ℝ}, sgn a * x = sgn b * x → x ≠ 0 → a = b := fun {a b x} h hx => by
    have := mul_right_cancel₀ hx h
    cases a <;> cases b <;> simp [sgn] at this ⊢ <;> linarith
  refine Complex.ext ?_ ?_
  · by_cases h0 : z.re = 0
    · rw [h0, abs_zero, eq_comm, abs_eq_zero] at hre
      rw [h0, hre]
    have hpos : 0 < ρ - min |z.im| (ρ - e * e * |z.re|) :=
      lt_of_lt_of_le (mul_pos he2 (abs_pos.2 h0)) (by simpa [← hρ] using hfz)
    obtain rfl := hc hv₀ hpos.ne'
    have := g₁.trans (hre.trans k₁.symm)
    exact mul_left_cancel₀ (fun h => by simpa [h] using sgn_mul_self a₁) this
  · by_cases h0 : z.im = 0
    · rw [h0, abs_zero, eq_comm, abs_eq_zero] at him
      rw [h0, him]
    have hb := abs_pos.2 h0
    have hpos : 0 < min |z.im| (ρ - e * e * |z.re|) := lt_min hb (by
      rw [hzr]
      nlinarith [mul_pos he2 hb])
    obtain rfl := hc hv₁ hpos.ne'
    have := g₂.trans (him.trans k₂.symm)
    exact mul_left_cancel₀ (fun h => by simpa [h] using sgn_mul_self a₂) this

/-- The folding covers what is above its lowest height. -/
theorem exists_fold_eq (he : 0 < e) (he1 : e < 1) {v : Octahedron} (hv : e - 1 < v.1 2) :
    ∃ z, size z * e < 1 ∧ fold e z = v := by
  have hsum := v.2
  have h0 := abs_nonneg (v.1 0)
  have h1 := abs_nonneg (v.1 1)
  rcases le_or_gt 0 (v.1 2) with h | h
  · rw [abs_of_nonneg h] at hsum
    have hz : size ⟨v.1 0, v.1 1⟩ = 1 - v.1 2 := by
      show |v.1 0| + |v.1 1| = _
      linarith
    have hlt : size ⟨v.1 0, v.1 1⟩ * e < 1 := by rw [hz]; nlinarith
    refine ⟨⟨v.1 0, v.1 1⟩, hlt, Subtype.ext ?_⟩
    rw [fold_val he he1 hlt.le, foldVal_of_le he he1 (by linarith [hz]), hz]
    refine funext (forall_cyclic 0 ?_ ?_ ?_) <;> simp
  · rw [abs_of_neg h] at hsum
    obtain ⟨q₁, g₁⟩ := exists_sgn_mul_eq_abs (v.1 0)
    obtain ⟨q₂, g₂⟩ := exists_sgn_mul_eq_abs (v.1 1)
    set r := 1 - v.1 2 / e with hr
    have her : e * r = e - v.1 2 := by rw [hr]; field_simp
    have hr1 : 1 < r := by rw [hr]; have := div_neg_of_neg_of_pos h he; linarith
    have he2 : 0 < e * e := mul_pos he he
    have hlow : e * e * r ≤ 1 + v.1 2 := by nlinarith
    set ρ := |v.1 0| + |v.1 1| with hρ
    set B := max |v.1 1| (r - |v.1 0| / (e * e)) with hB
    have hdiv : e * e * (|v.1 0| / (e * e)) = |v.1 0| := by field_simp
    have hBr : B ≤ r :=
      max_le (by linarith) (sub_le_self _ (by positivity))
    have hB0 : 0 ≤ B := h1.trans (le_max_left _ _)
    set z : ℂ := ⟨sgn q₁ * (r - B), sgn q₂ * B⟩
    have hre : |z.re| = r - B := by simp [z, abs_mul, abs_sgn, abs_of_nonneg (sub_nonneg.2 hBr)]
    have him : |z.im| = B := by simp [z, abs_mul, abs_sgn, abs_of_nonneg hB0]
    have hz : size z = r := by rw [size, hre, him]; ring
    have hlt : size z * e < 1 := by rw [hz]; nlinarith
    refine ⟨z, hlt, Subtype.ext ?_⟩
    have hm : min |z.im| (ρ - e * e * |z.re|) = |v.1 1| := by
      rw [him, hre]
      rcases max_cases |v.1 1| (r - |v.1 0| / (e * e)) with ⟨c, c'⟩ | ⟨c, c'⟩ <;> rw [hB, c]
      · refine min_eq_left ?_
        nlinarith
      · rw [sub_sub_cancel, hdiv, hρ, add_sub_cancel_left]
        exact min_eq_right c'.le
    obtain ⟨hfv, -, -, -, -⟩ := foldVal_of_ge he he1 (hz.symm ▸ hr1.le) hlt.le (q₁ := q₁)
      (q₂ := q₂) (by rw [hre]; simp [z, ← mul_assoc, sgn_mul_self])
      (by rw [him]; simp [z, ← mul_assoc, sgn_mul_self])
      (show ρ = 1 + e * (1 - size z) by rw [hz, hρ]; linarith) rfl
    rw [fold_val he he1 hlt.le, hfv, hm, hz]
    refine funext (forall_cyclic 0 ?_ ?_ ?_) <;> simp
    · rw [hρ, add_sub_cancel_right, ← g₁, ← mul_assoc, sgn_mul_self, one_mul]
    · rw [← g₂, ← mul_assoc, sgn_mul_self, one_mul]
    · linarith

/-- The two triangles of the folding over a southern face. -/
noncomputable def foldPiece (e : ℝ) (q : Bool × Bool × Bool) :
    (Fin 3 → ℝ) × (ℂ →ᵃ[ℝ] (Fin 3 → ℝ)) :=
  (![sgn q.1, sgn q.2.1, -1],
    cond q.2.2
      (affineOf ![sgn q.1 * (1 + e), 0, e] ![-e, 0, -(e * sgn q.1)]
        ![-(sgn q.1 * sgn q.2.1 * (1 + e)), 1, -(e * sgn q.2.1)])
      (affineOf ![0, sgn q.2.1 * (1 + e), e]
        ![e * e, -(sgn q.2.1 * sgn q.1 * (e + e * e)), -(e * sgn q.1)]
        ![0, -e, -(e * sgn q.2.1)]))

theorem isFaceMap_foldPiece (he : 0 < e) (q : Bool × Bool × Bool) :
    IsFaceMap (foldPiece e q).1 (foldPiece e q).2 := by
  obtain ⟨q₁, q₂, b⟩ := q
  refine ⟨fun j => ?_, cond b e (e * (e * e)), by cases b <;> simp <;> positivity, fun j => ?_⟩
  · fin_cases j <;> simp [foldPiece, abs_sgn]
  · have s₁ := sgn_mul_self q₁
    have s₂ := sgn_mul_self q₂
    cases b <;> fin_cases j <;> simp [foldPiece, affineOf_linear_one, affineOf_linear_I]
    all_goals grind

/-- Over the large diamond the folding is affine along faces. -/
theorem exists_foldPiece_eq (he : 0 < e) (he1 : e < 1) (hz : size z * e ≤ 1) :
    ∃ p, ((∃ q, faceLift (2, true) q = p) ∨ ∃ q, foldPiece e q = p) ∧
      (fold e z).1 = p.2 z ∧ ∀ j, 0 ≤ p.1 j * (fold e z).1 j := by
  rcases le_or_gt (size z) 1 with h | h
  · obtain ⟨q, hq⟩ := exists_faceLift_eq (2, true) (y := z) h
    refine ⟨_, .inl ⟨q, rfl⟩, ?_⟩
    have : (fold e z).1 = (liftPoint (2, true) z).1 := by
      rw [fold_val he he1 hz, foldVal_of_le he he1 h, liftPoint_val _ h]
      refine funext (forall_cyclic 0 ?_ ?_ ?_) <;> simp [lift, sgn, size, sub_sub]
    rwa [this]
  · obtain ⟨q₁, g₁⟩ := exists_sgn_mul_eq_abs z.re
    obtain ⟨q₂, g₂⟩ := exists_sgn_mul_eq_abs z.im
    obtain ⟨hv, hm, hf, -, -⟩ := foldVal_of_ge he he1 h.le hz g₁ g₂ rfl rfl
    set ρ := 1 + e * (1 - size z) with hρ
    obtain ⟨b, hb⟩ : ∃ b : Bool, min |z.im| (ρ - e * e * |z.re|) =
        cond b |z.im| (ρ - e * e * |z.re|) :=
      (min_choice |z.im| (ρ - e * e * |z.re|)).elim (⟨true, ·⟩) (⟨false, ·⟩)
    refine ⟨_, .inr ⟨(q₁, q₂, b), rfl⟩, ?_⟩
    rw [fold_val he he1 hz, hv]
    have s₁ := sgn_mul_self q₁
    have s₂ := sgn_mul_self q₂
    refine ⟨funext (forall_cyclic 0 ?_ ?_ ?_), forall_cyclic 0 ?_ ?_ ?_⟩
    · cases b <;> simp [foldPiece, affineOf_apply, hb] <;>
        simp only [hρ, size, ← g₁, ← g₂]
      · linear_combination (e * e * z.re) * s₁
      · linear_combination -(e * z.re) * s₁
    · cases b <;> simp [foldPiece, affineOf_apply, hb] <;>
        simp only [hρ, size, ← g₁, ← g₂]
      · linear_combination -(e * z.im) * s₂
      · linear_combination z.im * s₂
    · cases b <;> simp [foldPiece, affineOf_apply] <;>
        simp only [size, ← g₁, ← g₂] <;> ring
    · simp only [foldPiece, Matrix.cons_val_zero, ← mul_assoc, s₁, one_mul]
      exact le_trans (by positivity) hf
    · simp only [foldPiece, zero_add, Matrix.cons_val_one, Matrix.cons_val_zero, ← mul_assoc, s₂,
        one_mul]
      exact hm
    · simp [foldPiece]
      nlinarith

/-- Composed with an affine map of positive determinant a map along a face still is one. -/
theorem IsFaceMap.comp {n : Fin 3 → ℝ} {a : ℂ →ᵃ[ℝ] (Fin 3 → ℝ)} (h : IsFaceMap n a)
    {A : ℂ →ᵃ[ℝ] ℂ} (hA : 0 < LinearMap.det A.linear) : IsFaceMap n (a.comp A) := by
  obtain ⟨κ, hκ, hcross⟩ := h.2
  refine ⟨h.1, LinearMap.det A.linear * κ, mul_pos hA hκ, fun j => ?_⟩
  have hlin : ∀ u : ℂ, a.linear u = u.re • a.linear 1 + u.im • a.linear Complex.I := fun u => by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    apply Complex.ext <;> simp
  rw [AffineMap.comp_linear, LinearMap.comp_apply, LinearMap.comp_apply, hlin (A.linear 1),
    hlin (A.linear Complex.I), ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  linear_combination ((A.linear 1).re * (A.linear Complex.I).im -
    (A.linear 1).im * (A.linear Complex.I).re) * hcross j

/-- An affine square in a set over which a map is affine along faces gives a disc. -/
theorem isEmbeddedDisc_comp {f : ℂ → Octahedron} {Z : Set ℂ} (hc : ContinuousOn f Z)
    (hinj : InjOn f Z) (B : Finset ((Fin 3 → ℝ) × (ℂ →ᵃ[ℝ] (Fin 3 → ℝ))))
    (hB : ∀ p ∈ B, IsFaceMap p.1 p.2)
    (hsel : ∀ y ∈ Z, ∃ p ∈ B, (f y).1 = p.2 y ∧ ∀ j, 0 ≤ p.1 j * (f y).1 j)
    (A : ℂ →ᵃ[ℝ] ℂ) (hA : 0 < LinearMap.det A.linear) (hAZ : MapsTo A unitSquare Z)
    {U : Set Octahedron} (hU : MapsTo (f ∘ A) unitSquare U) :
    IsEmbeddedDisc orientation U (f ∘ A) := by
  classical
  let B' : Finset ((Fin 3 → ℝ) × (ℂ →ᵃ[ℝ] (Fin 3 → ℝ))) := B.image fun p => (p.1, p.2.comp A)
  have hA' : ∀ p ∈ B', IsFaceMap p.1 p.2 := fun p hp => by
    obtain ⟨p, hp', rfl⟩ := Finset.mem_image.1 hp
    exact (hB p hp').comp hA
  have hsel' : ∀ y ∈ unitSquare, ∃ p ∈ B',
      (f (A y)).1 = p.2 y ∧ ∀ j, 0 ≤ p.1 j * (f (A y)).1 j := fun y hy => by
    obtain ⟨p, hp, he, hs⟩ := hsel _ (hAZ hy)
    exact ⟨_, Finset.mem_image_of_mem _ hp, he, hs⟩
  have hcA : ContinuousOn (f ∘ A) unitSquare :=
    hc.comp A.continuous_of_finiteDimensional.continuousOn hAZ
  refine ⟨isPLMap_of_isFaceSelection (continuousOn_iff_continuous_domRestrict.1 hcA) fun p =>
      ⟨univ, univ_mem, _, hA', fun y _ => hsel' y y.2⟩,
    hinj.comp (((AffineMap.linear_injective_iff A).1
      (LinearMap.equivOfDetNeZero A.linear hA.ne').injective).injOn) hAZ, hU, fun z hz => ?_⟩
  have hn : unitSquare ∈ 𝓝 z := mem_interior_iff_mem_nhds.1 (by
    rw [unitSquare, Complex.interior_reProdIm, interior_Icc]
    exact hz)
  exact isPositiveAt_of_isFaceSelection (hcA.continuousAt hn) ⟨_, hn, _, hA', hsel'⟩

/-- An affine square in the large diamond gives a disc by the folding. -/
theorem isEmbeddedDisc_fold (he : 0 < e) (he1 : e < 1) (A : ℂ →ᵃ[ℝ] ℂ)
    (hA : 0 < LinearMap.det A.linear) (hAz : ∀ y ∈ unitSquare, size (A y) * e ≤ 1) :
    IsEmbeddedDisc orientation {south}ᶜ (fold e ∘ A) := by
  classical
  refine isEmbeddedDisc_comp (Z := {z | size z * e ≤ 1}) ?_ (fold_injOn he he1)
    (Finset.univ.image (faceLift (2, true)) ∪ Finset.univ.image (foldPiece e)) (fun p hp => ?_)
    (fun y hy => ?_) A hA hAz fun y hy => ?_
  · refine continuousOn_iff_continuous_domRestrict.2 (continuous_induced_rng.2 ?_)
    exact ((continuous_foldVal e).comp continuous_subtype_val).congr
      fun z => (fold_val he he1 z.2).symm
  · rcases Finset.mem_union.1 hp with hp | hp <;> obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hp
    exacts [isFaceMap_faceLift _ q, isFaceMap_foldPiece he q]
  · obtain ⟨p, hp, hp'⟩ := exists_foldPiece_eq he he1 hy
    refine ⟨p, ?_, hp'⟩
    rcases hp with ⟨q, rfl⟩ | ⟨q, rfl⟩ <;> simp
  · refine ne_south ?_
    show -1 < (fold e (A y)).1 2
    rw [fold_val he he1 (hAz y hy)]
    show -1 < max (1 - size (A y)) (e * (1 - size (A y)))
    exact lt_max_of_lt_right (by nlinarith [hAz y hy])

/-- An affine square in the closed diamond gives a disc by the lift. -/
theorem isEmbeddedDisc_liftPoint (c : Fin 3 × Bool) (A : ℂ →ᵃ[ℝ] ℂ)
    (hA : 0 < LinearMap.det A.linear) (hAz : ∀ y ∈ unitSquare, size (A y) ≤ 1) :
    IsEmbeddedDisc orientation univ (liftPoint c ∘ A) := by
  classical
  refine isEmbeddedDisc_comp (Z := {z | size z ≤ 1}) ?_ (fun z hz w hw h => ?_)
    (Finset.univ.image (faceLift c)) (fun p hp => ?_) (fun y hy => ?_) A hA hAz (mapsTo_univ _ _)
  · refine continuousOn_iff_continuous_domRestrict.2 (continuous_induced_rng.2 ?_)
    have : Continuous fun z : ℂ => lift c z := by
      refine continuous_pi fun j => ?_
      unfold lift
      split_ifs <;> fun_prop
    exact (this.comp continuous_subtype_val).congr fun z => (liftPoint_val c z.2).symm
  · have h' : lift c z = lift c w := by
      rw [← liftPoint_val c hz, h, liftPoint_val c hw]
    have h₁ := congrFun h' (c.1 + 1)
    have h₂ := congrFun h' (c.1 + 2)
    rw [lift_succ, lift_succ] at h₁
    rw [lift_succ_succ, lift_succ_succ] at h₂
    exact Complex.ext h₁ (mul_left_cancel₀ (fun h => by simpa [h] using sgn_mul_self c.2) h₂)
  · obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hp
    exact isFaceMap_faceLift c q
  · obtain ⟨q, hq⟩ := exists_faceLift_eq c hy
    exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ q), hq⟩

/-- The square laid on the diamond of a size, its first corner below. -/
noncomputable def diamondMap (R : ℝ) : ℂ →ᵃ[ℝ] ℂ :=
  (R • LinearMap.mulLeft ℝ (⟨1, 1⟩ : ℂ)).toAffineMap + AffineMap.const ℝ ℂ (⟨0, -R⟩ : ℂ)

theorem diamondMap_apply (R : ℝ) (z : ℂ) :
    diamondMap R z = ⟨R * (z.re - z.im), R * (z.re + z.im - 1)⟩ := by
  apply Complex.ext <;> simp [diamondMap]
  ring

theorem det_diamondMap_pos {R : ℝ} (hR : R ≠ 0) :
    0 < LinearMap.det (diamondMap R).linear := by
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [diamondMap, LinearMap.toMatrix_apply, Complex.coe_basisOneI_repr]
  nlinarith [mul_self_pos.2 hR]

/-- **The sphere without the southern point is exhausted by discs.** -/
theorem exists_disc_compl_south (K : Set Octahedron) (hK : IsCompact K) (hKs : K ⊆ {south}ᶜ) :
    ∃ g, IsEmbeddedDisc orientation {south}ᶜ g ∧ K ⊆ g '' openUnitSquare := by
  obtain ⟨m, hm, hmK⟩ := hK.exists_forall_le' (a := -1) (f := fun v : Octahedron => v.1 2)
    (((continuous_apply 2).comp continuous_subtype_val).continuousOn)
    fun v hv => not_le.1 fun h => hKs hv (eq_south h)
  set e := min (1 / 2) ((m + 1) / 2) with he'
  have he : 0 < e := lt_min (by norm_num) (by linarith)
  have he1 : e < 1 := (min_le_left _ _).trans_lt (by norm_num)
  refine ⟨fold e ∘ diamondMap e⁻¹, isEmbeddedDisc_fold he he1 _
    (det_diamondMap_pos (inv_ne_zero he.ne')) fun y hy => ?_, fun v hv => ?_⟩
  · obtain ⟨⟨a, b⟩, c, d⟩ := hy
    rw [diamondMap_apply, size, abs_mul, abs_mul, abs_of_pos (inv_pos.2 he), ← mul_add,
      inv_mul_eq_div, div_mul_cancel₀ _ he.ne']
    rcases abs_cases (y.re - y.im) with ⟨p, _⟩ | ⟨p, _⟩ <;>
      rcases abs_cases (y.re + y.im - 1) with ⟨q, _⟩ | ⟨q, _⟩ <;> rw [p, q] <;> linarith
  · have hv' := hmK v hv
    obtain ⟨z, hz, rfl⟩ := exists_fold_eq he he1 (v := v)
      (by linarith [min_le_right (1 / 2 : ℝ) ((m + 1) / 2)])
    refine ⟨⟨(e * (z.re + z.im) + 1) / 2, (e * (z.im - z.re) + 1) / 2⟩, ?_, congrArg (fold e) ?_⟩
    · unfold size at hz
      have := le_abs_self z.re
      have := le_abs_self z.im
      have := neg_abs_le z.re
      have := neg_abs_le z.im
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only <;> nlinarith
    · rw [diamondMap_apply]
      apply Complex.ext <;> simp <;> field_simp <;> ring

end BordismPresentation.StringNets.Octahedron
