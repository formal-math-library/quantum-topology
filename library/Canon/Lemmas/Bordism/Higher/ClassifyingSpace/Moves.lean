/-
Isotopies between the reembeddings of a family of bordisms.
-/
import Canon.Lemmas.Bordism.Higher.ClassifyingSpace.Reembedding
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Isotopies of reembeddings

Any two reembeddings of a family of bordisms in `ℝ^∞ × ℝ^d` are isotopic: the coordinates of the
first one move to the odd places, those of the second one to the even places, and in between the
one is turned into the other along straight lines.  The heights take part in this, as their
arcus tangens, so that the maps stay embeddings while the heights change.

## Main definitions

* `HigherBord.PointInf.spread e p`: the coordinates of `p`, moved to the places `2 m + e`.
* `HigherBord.PointInf.move e u p`: the point `p` moved towards its spread coordinates.
* `HigherBord.PointInf.blend u p q`: the point between the spread coordinates of `p` and `q`.

## Main results

* `HigherBord.IsReembedding.move`, `HigherBord.IsReembedding.blend`: these are reembeddings.
-/

open scoped ContDiff

noncomputable section

namespace HigherBord

variable {r n d l : ℕ} {k : Fin d → ℕ}

namespace PointInf

/-- The coordinates of a point in one sequence: first the arcus tangens of the heights. -/
def coords (p : PointInf d) (i : ℕ) : ℝ :=
  if h : i < d then Real.arctan (p.2 ⟨i, h⟩) else p.1 (i - d)

/-- The derivative of `coords`. -/
def coordsDeriv (p v : PointInf d) (i : ℕ) : ℝ :=
  if h : i < d then v.2 ⟨i, h⟩ / (1 + p.2 ⟨i, h⟩ ^ 2) else v.1 (i - d)

/-- The sequence `w`, moved to the places `2 m + e`, with zeros between. -/
def spread (e : ℕ) (w : ℕ → ℝ) (i : ℕ) : ℝ :=
  if e ≤ i ∧ Even (i - e) then w ((i - e) / 2) else 0

/-- The point `p` moved towards its spread coordinates, at the time `u`. -/
def move (e : ℕ) (u : ℝ) (p : PointInf d) : PointInf d :=
  (fun i => (1 - u) * p.1 i + u * spread e p.coords i, p.2)

/-- The derivative of `move`. -/
def moveDeriv (e : ℕ) (u : ℝ) (p v : PointInf d) : PointInf d :=
  (fun i => (1 - u) * v.1 i + u * spread e (coordsDeriv p v) i, v.2)

/-- The point between the spread coordinates of `p` and of `q`, at the time `u`. -/
def blend (u : ℝ) (p q : PointInf d) : PointInf d :=
  (fun i => (1 - u) * spread 1 p.coords i + u * spread 2 q.coords i,
    fun a => (1 - u) * p.2 a + u * q.2 a)

/-- The derivative of `blend`. -/
def blendDeriv (u : ℝ) (p v q w : PointInf d) : PointInf d :=
  (fun i => (1 - u) * spread 1 (coordsDeriv p v) i + u * spread 2 (coordsDeriv q w) i,
    fun a => (1 - u) * v.2 a + u * w.2 a)

/-- The value of a spread sequence at one of its places. -/
theorem spread_place (e : ℕ) (w : ℕ → ℝ) (m : ℕ) : spread e w (2 * m + e) = w m := by
  have : 2 * m + e - e = 2 * m := Nat.add_sub_cancel _ _
  rw [spread, this, if_pos ⟨Nat.le_add_left _ _, even_two_mul m⟩, Nat.mul_div_cancel_left _ two_pos]

/-- Sequences spread to the odd and to the even places do not meet. -/
theorem spread_one_two (w : ℕ → ℝ) (m : ℕ) :
    spread 2 w (2 * m + 1) = 0 ∧ spread 1 w (2 * m + 2) = 0 := by
  refine ⟨if_neg fun h => ?_, if_neg fun h => ?_⟩
  · obtain ⟨h₁, c, hc⟩ := h
    omega
  · obtain ⟨h₁, c, hc⟩ := h
    omega

/-- Differences of spread sequences. -/
theorem spread_sub (e : ℕ) (w w' : ℕ → ℝ) (i : ℕ) :
    spread e w i - spread e w' i = spread e (fun j => w j - w' j) i := by
  unfold spread
  split_ifs
  · rfl
  · exact sub_zero 0

/-- A sequence is determined by the sequence moved towards its spread coordinates. -/
theorem eq_zero_of_spread {e : ℕ} (he : 0 < e) {u : ℝ} {a : ℕ → ℝ}
    (ha : ∀ i, (1 - u) * a i + u * spread e (fun j => if j < d then 0 else a (j - d)) i = 0)
    (i : ℕ) : a i = 0 := by
  by_cases hu : u = 1
  · have := ha (2 * (i + d) + e)
    rw [spread_place, hu, if_neg (by omega), Nat.add_sub_cancel] at this
    simpa using this
  · induction i using Nat.strong_induction_on with
    | _ i ih =>
      have h₀ : spread e (fun j => if j < d then 0 else a (j - d)) i = 0 := by
        unfold spread
        split_ifs with h₁
        · dsimp only
          split_ifs
          · rfl
          · exact ih _ (by omega)
        · rfl
      have := ha i
      rw [h₀, mul_zero, add_zero, mul_eq_zero, sub_eq_zero] at this
      exact this.resolve_left fun h => hu h.symm

/-- A point is determined by its coordinates. -/
theorem coords_injective : Function.Injective (coords : PointInf d → ℕ → ℝ) := fun p q h => by
  refine Prod.ext (funext fun i => ?_) (funext fun a => ?_)
  · have := congrFun h (i + d)
    rwa [coords, coords, dif_neg (by omega), dif_neg (by omega), Nat.add_sub_cancel] at this
  · have := congrFun h a
    rw [coords, coords, dif_pos a.2, dif_pos a.2] at this
    exact Real.arctan_injective this

/-- A vector is determined by the derivatives of the coordinates. -/
theorem eq_zero_of_coordsDeriv {p v : PointInf d} (h : ∀ i, coordsDeriv p v i = 0) : v = 0 := by
  refine Prod.ext (funext fun i => ?_) (funext fun a => ?_)
  · have := h (i + d)
    rwa [coordsDeriv, dif_neg (by omega), Nat.add_sub_cancel] at this
  · have := h a
    rw [coordsDeriv, dif_pos a.2, div_eq_zero_iff] at this
    exact this.resolve_right (by positivity)

/-- A point is determined by where it moves. -/
theorem move_injective {e : ℕ} (he : 0 < e) (u : ℝ) :
    Function.Injective (move e u : PointInf d → PointInf d) := fun p q h => by
  have h₂ : p.2 = q.2 := (congrArg Prod.snd h :)
  refine Prod.ext (funext fun i => sub_eq_zero.1 ?_) h₂
  refine eq_zero_of_spread (d := d) he (u := u) (a := fun i => p.1 i - q.1 i) (fun i => ?_) i
  have h₁ := congrFun (congrArg Prod.fst h) i
  have h₃ : (fun j => if j < d then 0 else p.1 (j - d) - q.1 (j - d)) =
      fun j => p.coords j - q.coords j := funext fun j => by
    unfold coords
    split_ifs
    · rw [h₂, sub_self]
    · rfl
  rw [h₃, ← spread_sub]
  change (1 - u) * p.1 i + u * spread e p.coords i = (1 - u) * q.1 i + u * spread e q.coords i at h₁
  linear_combination h₁

/-- The derivative of the motion is injective. -/
theorem eq_zero_of_moveDeriv {e : ℕ} (he : 0 < e) {u : ℝ} {p v : PointInf d}
    (h : moveDeriv e u p v = 0) : v = 0 := by
  have h₂ : v.2 = 0 := congrArg Prod.snd h
  refine Prod.ext (funext fun i => eq_zero_of_spread (d := d) he (u := u) (fun i => ?_) i) h₂
  have h₃ : (fun j => if j < d then 0 else v.1 (j - d)) = coordsDeriv p v := funext fun j => by
    unfold coordsDeriv
    split_ifs
    · rw [h₂, Pi.zero_apply, zero_div]
    · rfl
  rw [h₃]
  exact congrFun (congrArg Prod.fst h) i

/-- One of the two ends of a blend is determined by it. -/
theorem eq_or_eq_of_blend_eq {u : ℝ} {p q p' q' : PointInf d} (h : blend u p q = blend u p' q') :
    p = p' ∨ q = q' := by
  have h₁ := congrFun (congrArg Prod.fst h)
  by_cases hu : u = 1
  · refine .inr (coords_injective (funext fun m => ?_))
    have := h₁ (2 * m + 2)
    simpa [blend, spread_place, hu] using this
  · refine .inl (coords_injective (funext fun m => ?_))
    have := h₁ (2 * m + 1)
    simpa [blend, spread_place, (spread_one_two _ m).1, sub_eq_zero, Ne.symm hu] using this

/-- The same for the derivatives. -/
theorem eq_zero_or_eq_zero_of_blendDeriv {u : ℝ} {p v q w : PointInf d}
    (h : blendDeriv u p v q w = 0) : v = 0 ∨ w = 0 := by
  have h₁ := congrFun (congrArg Prod.fst h)
  by_cases hu : u = 1
  · refine .inr (eq_zero_of_coordsDeriv (p := q) fun m => ?_)
    have := h₁ (2 * m + 2)
    simpa [blendDeriv, spread_place, hu] using this
  · refine .inl (eq_zero_of_coordsDeriv (p := p) fun m => ?_)
    have := h₁ (2 * m + 1)
    simpa [blendDeriv, spread_place, (spread_one_two _ m).1, sub_eq_zero, Ne.symm hu] using this

end PointInf

namespace IsReembedding

variable {σ : PBordSimplex r n d k l} {φ ψ : Total r d l → PointInf d}
  {φ' ψ' : Total r d l → (Fin r → ℝ) × (Fin d → ℝ) → PointInf d} {u : (Fin (l + 1) → ℝ) → ℝ}

/-- The coordinates of a reembedding are smooth. -/
theorem isSmoothAlong_spread (h : IsReembedding σ φ φ') (e i : ℕ) :
    IsSmoothAlong σ.M (fun x => PointInf.spread e (φ x).coords i)
      fun x v => PointInf.spread e (PointInf.coordsDeriv (φ x) (φ' x v)) i := by
  by_cases hi : e ≤ i ∧ Even (i - e)
  · by_cases hd : (i - e) / 2 < d
    · refine ((h.smooth_snd ⟨_, hd⟩).comp Real.contDiff_arctan).congr (fun x _ => ?_)
        fun x _ v _ => ?_
      · rw [PointInf.spread, if_pos hi, PointInf.coords, dif_pos hd]
      · rw [PointInf.spread, if_pos hi, PointInf.coordsDeriv, dif_pos hd, Real.deriv_arctan,
          div_eq_mul_one_div, mul_comm]
    · refine (h.smooth_fst ((i - e) / 2 - d)).congr (fun x _ => ?_) fun x _ v _ => ?_
      · rw [PointInf.spread, if_pos hi, PointInf.coords, dif_neg hd]
      · rw [PointInf.spread, if_pos hi, PointInf.coordsDeriv, dif_neg hd]
  · exact (IsSmoothAlong.const σ.M 0).congr (fun x _ => if_neg hi) fun x _ v _ => if_neg hi

/-- Only finitely many of the spread coordinates are used. -/
theorem exists_spread_eq_zero (h : IsReembedding σ φ φ') : ∃ N, ∀ e i, N + e ≤ i → ∀ x ∈ σ.M,
    PointInf.spread e (φ x).coords i = 0 ∧ ∀ v ∈ verticalSpace σ.M x,
      PointInf.spread e (PointInf.coordsDeriv (φ x) (φ' x v)) i = 0 := by
  obtain ⟨N, hN⟩ := h.finite
  refine ⟨2 * (N + d), fun e i hi x hx => ?_⟩
  unfold PointInf.spread PointInf.coords PointInf.coordsDeriv
  have h₁ : ¬ (i - e) / 2 < d := by omega
  have h₂ : N ≤ (i - e) / 2 - d := by omega
  split_ifs
  · exact hN _ h₂ x hx
  · exact ⟨rfl, fun _ _ => rfl⟩

/-- The spread coordinates are bounded. -/
theorem exists_abs_spread_le (h : IsReembedding σ φ φ') :
    ∃ C, ∀ x ∈ σ.M, ∀ e i, |PointInf.spread e (φ x).coords i| ≤ C := by
  obtain ⟨C, hC⟩ := h.bounded
  refine ⟨max C 2, fun x hx e i => ?_⟩
  unfold PointInf.spread PointInf.coords
  split_ifs with h₁ h₂
  · refine le_max_of_le_right (abs_le.2 ⟨?_, ?_⟩)
    · linarith [Real.neg_pi_div_two_lt_arctan ((φ x).2 ⟨_, h₂⟩), Real.pi_le_four]
    · linarith [Real.arctan_lt_pi_div_two ((φ x).2 ⟨_, h₂⟩), Real.pi_le_four]
  · exact le_max_of_le_left (hC x hx _)
  · exact le_max_of_le_right (by simp)

/-- A point between two bounded ones is bounded. -/
theorem abs_between_le {u a b A B : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) (ha : |a| ≤ A) (hb : |b| ≤ B) :
    |(1 - u) * a + u * b| ≤ A + B := by
  have hA := (abs_nonneg a).trans ha
  have hB := (abs_nonneg b).trans hb
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_nonneg (sub_nonneg.2 h1)]
    exact (mul_le_of_le_one_left (abs_nonneg a) (by linarith)).trans ha
  · rw [abs_mul, abs_of_nonneg h0]
    exact (mul_le_of_le_one_left (abs_nonneg b) h1).trans hb

/-- A reembedding can be moved towards its spread coordinates. -/
theorem move (h : IsReembedding σ φ φ') (e : ℕ) (he : 0 < e) (hu : ContDiff ℝ ∞ u)
    (hu0 : ∀ s : ExtSimplex l, 0 ≤ u s.1) (hu1 : ∀ s : ExtSimplex l, u s.1 ≤ 1) :
    IsReembedding σ (fun x => PointInf.move e (u x.2.2.1) (φ x))
      fun x v => PointInf.moveDeriv e (u x.2.2.1) (φ x) (φ' x v) where
  smooth_fst i := ((h.smooth_fst i).param_mul (contDiff_const.sub hu)).add
    ((h.isSmoothAlong_spread e i).param_mul hu)
  smooth_snd := h.smooth_snd
  finite := by
    obtain ⟨N, hN⟩ := h.finite
    obtain ⟨N', hN'⟩ := h.exists_spread_eq_zero
    refine ⟨max N (N' + e), fun i hi x hx => ?_⟩
    have h₁ := hN i (le_of_max_le_left hi) x hx
    have h₂ := hN' e i (le_of_max_le_right hi) x hx
    exact ⟨by simp [PointInf.move, h₁.1, h₂.1],
      fun v hv => by simp [PointInf.moveDeriv, h₁.2 v hv, h₂.2 v hv]⟩
  bounded := by
    obtain ⟨C, hC⟩ := h.bounded
    obtain ⟨C', hC'⟩ := h.exists_abs_spread_le
    exact ⟨C + C', fun x hx i => abs_between_le (hu0 _) (hu1 _) (hC x hx i) (hC' x hx e i)⟩
  injective x hx y hy hs hxy := by
    rw [hs] at hxy
    exact h.injective x hx y hy hs (PointInf.move_injective he _ hxy)
  immersive x hx v hv hxv := h.immersive x hx v hv (PointInf.eq_zero_of_moveDeriv he hxv)
  cut := h.cut
  below := h.below
  above := h.above

/-- Between the spread coordinates of two reembeddings there are reembeddings. -/
theorem blend (h : IsReembedding σ φ φ') (h' : IsReembedding σ ψ ψ') (hu : ContDiff ℝ ∞ u)
    (hu0 : ∀ s : ExtSimplex l, 0 ≤ u s.1) (hu1 : ∀ s : ExtSimplex l, u s.1 ≤ 1) :
    IsReembedding σ (fun x => PointInf.blend (u x.2.2.1) (φ x) (ψ x))
      fun x v => PointInf.blendDeriv (u x.2.2.1) (φ x) (φ' x v) (ψ x) (ψ' x v) where
  smooth_fst i := ((h.isSmoothAlong_spread 1 i).param_mul (contDiff_const.sub hu)).add
    ((h'.isSmoothAlong_spread 2 i).param_mul hu)
  smooth_snd a := ((h.smooth_snd a).param_mul (contDiff_const.sub hu)).add
    ((h'.smooth_snd a).param_mul hu)
  finite := by
    obtain ⟨N, hN⟩ := h.exists_spread_eq_zero
    obtain ⟨N', hN'⟩ := h'.exists_spread_eq_zero
    refine ⟨max (N + 1) (N' + 2), fun i hi x hx => ?_⟩
    have h₁ := hN 1 i (le_of_max_le_left hi) x hx
    have h₂ := hN' 2 i (le_of_max_le_right hi) x hx
    exact ⟨by simp [PointInf.blend, h₁.1, h₂.1],
      fun v hv => by simp [PointInf.blendDeriv, h₁.2 v hv, h₂.2 v hv]⟩
  bounded := by
    obtain ⟨C, hC⟩ := h.exists_abs_spread_le
    obtain ⟨C', hC'⟩ := h'.exists_abs_spread_le
    exact ⟨C + C', fun x hx i => abs_between_le (hu0 _) (hu1 _) (hC x hx 1 i) (hC' x hx 2 i)⟩
  injective x hx y hy hs hxy := by
    rw [hs] at hxy
    exact (PointInf.eq_or_eq_of_blend_eq hxy).elim (h.injective x hx y hy hs)
      (h'.injective x hx y hy hs)
  immersive x hx v hv hxv := (PointInf.eq_zero_or_eq_zero_of_blendDeriv hxv).elim
    (h.immersive x hx v hv) (h'.immersive x hx v hv)
  cut a j x hx ha hb b hab := by
    obtain ⟨h₁, h₂⟩ := h.cut a j x hx ha hb b hab
    obtain ⟨h₃, h₄⟩ := h'.cut a j x hx ha hb b hab
    refine ⟨?_, fun v hv => ?_⟩
    · change (1 - u x.2.2.1) * (φ x).2 b + u x.2.2.1 * (ψ x).2 b = _
      rw [h₁, h₃]
      ring
    · change (1 - u x.2.2.1) * (φ' x v).2 b + u x.2.2.1 * (ψ' x v).2 b = _
      rw [h₂ v hv, h₄ v hv]
      ring
  below a j x hx hxa := convex_Iio ((σ.I a).a j x.2.2) (h.below a j x hx hxa)
    (h'.below a j x hx hxa) (sub_nonneg.2 (hu1 x.2.2)) (hu0 x.2.2) (sub_add_cancel _ _)
  above a j x hx hxa := convex_Ioi ((σ.I a).b j x.2.2) (h.above a j x hx hxa)
    (h'.above a j x hx hxa) (sub_nonneg.2 (hu1 x.2.2)) (hu0 x.2.2) (sub_add_cancel _ _)

end IsReembedding

end HigherBord
