/-
Quadrilaterals of different shapes on the square are not close.
-/
import Canon.Lemmas.ComplementaryLemmas.Pinching.ArcLength

/-!
# The shape of a quadrilateral on the square

An isotopy that keeps the isotropy groups keeps each side of the square. Therefore the lengths of
the arcs between opposite sides tell the structures of different quadrilaterals on the square apart.

## Main results

* `Pinching.Square.isotopy_apply_eq_sign`: isotopies keep the sides.
* `Pinching.exists_mul_dist_le`: an arc of one quadrilateral is shorter than all those of the other.
-/

open Set UpperHalfPlane Topology

noncomputable section

namespace ComplementaryLemmas.Pinching

/-- **A path on the boundary of the square stays on one side.** -/
theorem Square.eq_sign_of_path {γ : unitInterval → Square} (hγ : Continuous γ)
    (h : ∀ t, (γ t).1 ∉ openSquare) {i : Fin 2} {s : Bool} (h0 : (γ 0).1 i = sign s)
    (t : unitInterval) : (γ t).1 i = sign s := by
  have key : ∀ a b : ℝ, |a| ≤ 1 → (|a| < 1 ∨ |b| < 1) → ¬ (|a| < 1 ∧ |b| < 1) →
      (a = sign s ↔ |b| < sign s * a) := fun a b h1 h2 h3 => by
    have hs := sign_mul_sign s
    have h4 : sign s * a ≤ |a| := by
      rw [← one_mul |a|, ← abs_sign s, ← abs_mul]
      exact le_abs_self _
    constructor
    · intro h
      rw [h, hs]
      exact h2.resolve_left (by rw [h, abs_sign]; exact lt_irrefl 1)
    · intro h
      have h5 : |a| = 1 := h1.antisymm (not_lt.1 fun h5 => h3 ⟨h5, (h.trans_le h4).trans h5⟩)
      have h6 : sign s * a = 1 := by
        rw [← h5, ← one_mul |a|, ← abs_sign s, ← abs_mul, abs_of_nonneg ((abs_nonneg b).trans h.le)]
      linear_combination sign s * h6 - a * hs
  have hopen : ∀ y : Square, y.1 ∉ openSquare → (y.1 i = sign s ↔ |y.1 (1 - i)| < sign s * y.1 i) :=
    fun y hy => by
      fin_cases i
      · exact key _ _ y.2.1 y.2.2.2 hy
      · exact key _ _ y.2.2.1 y.2.2.2.symm fun h => hy h.symm
  have hclopen : IsClopen {t | (γ t).1 i = sign s} := by
    refine ⟨isClosed_eq (by fun_prop) continuous_const, ?_⟩
    simp only [hopen _ (h _)]
    exact isOpen_lt (by fun_prop) (by fun_prop)
  exact (hclopen.eq_univ ⟨0, h0⟩).ge (mem_univ t)

/-- The sides do not meet the open square. -/
theorem Square.notMem_openSquare {x : Square} {i : Fin 2} {s : Bool} (h : x.1 i = sign s) :
    x.1 ∉ openSquare := fun h1 => by
  have h2 : |x.1 i| < 1 := by fin_cases i; exacts [h1.1, h1.2]
  rw [h, abs_sign] at h2
  exact lt_irrefl _ h2

/-- **An isotopy keeps the sides of the square.** -/
theorem Square.isotopy_apply_eq_sign {F : C(unitInterval × Square, Square)}
    (h0 : ∀ x, F (0, x) = x) (hF : ∀ t x, Nonempty (orbifold.isotropyGroup (F (t, x)) ≃*
      orbifold.isotropyGroup x)) {i : Fin 2} {s : Bool} {x : Square} (hx : x.1 i = sign s)
    (t : unitInterval) : (F (t, x)).1 i = sign s := by
  classical
  refine eq_sign_of_path (γ := fun t => F (t, x)) (by fun_prop) (fun t h => ?_) (by rwa [h0]) t
  have h1 := Nat.card_congr (hF t x).some.toEquiv
  rw [card_isotropyGroup, card_isotropyGroup, if_pos h, if_neg (notMem_openSquare hx)] at h1
  omega

section Shapes

variable {k σ : ℝ} {e : Quad k ≃ₜ Region}

/-- The sides of the quadrilateral under a marking. -/
theorem IsMarking.height_eq_zero_iff (he : IsMarking σ k e) (hσ : 0 < σ) (hk : 0 < k)
    (hσ' : σ ≤ 1 / 4) (z : (quadrilateral k hk).chamber) :
    ((regionHomeo (e (chamberHomeoQuad k hk z))).1 0 = Square.sign false ↔ leftSide.height z = 0) ∧
    ((regionHomeo (e (chamberHomeoQuad k hk z))).1 0 = Square.sign true ↔
      (rightSide k).height z = 0) ∧
    ((regionHomeo (e (chamberHomeoQuad k hk z))).1 1 = Square.sign true ↔ bottomSide.height z = 0) ∧
    ((regionHomeo (e (chamberHomeoQuad k hk z))).1 1 = Square.sign false ↔
      (topSide k).height z = 0) := by
  obtain ⟨h1, h2⟩ := he.vertical_iff hσ hk (chamberHomeoQuad k hk z)
  have h3 : leftSide.height z + (rightSide k).height z = _ := height_add_height hk z
  refine ⟨h1, h2, (he.horizontal_iff hσ hk hσ' _ true).trans ?_,
    (he.horizontal_iff hσ hk hσ' _ false).trans ?_⟩
  · show 2 * k * (1 * (((topSide k).height z - bottomSide.height z) / 2)) =
      leftSide.height z + (rightSide k).height z ↔ _
    rw [h3, ← mul_eq_zero_iff_left (a := 2 * k) (by positivity)]
    constructor <;> intro h <;> linarith
  · show 2 * k * (-1 * (((topSide k).height z - bottomSide.height z) / 2)) =
      leftSide.height z + (rightSide k).height z ↔ _
    rw [h3, ← mul_eq_zero_iff_left (a := 2 * k) (by positivity)]
    constructor <;> intro h <;> linarith

/-- Lengths of different arcs differ by a factor. -/
theorem exists_one_lt_mul_le {a b : ℝ} (ha : 0 < a) (hab : a < b) : ∃ c > 1, ∀ x : ℝ, 0 ≤ x →
    Real.sinh (x / 2) ^ 2 = a → 0 < x ∧ ∀ y : ℝ, 0 ≤ y → b ≤ Real.sinh (y / 2) ^ 2 → c * x ≤ y := by
  have h0 : 0 < Real.arsinh √a := Real.arsinh_pos_iff.2 (Real.sqrt_pos.2 ha)
  have h1 : Real.arsinh √a < Real.arsinh √b := Real.arsinh_lt_arsinh.2 (Real.sqrt_lt_sqrt ha.le hab)
  refine ⟨Real.arsinh √b / Real.arsinh √a, (one_lt_div h0).2 h1, fun x hx h2 => ?_⟩
  have h4 : Real.arsinh √a = x / 2 := by
    rw [← h2, Real.sqrt_sq (Real.sinh_nonneg_iff.2 (by linarith)), Real.arsinh_sinh]
  refine ⟨by linarith, fun y hy h3 => ?_⟩
  have h5 : Real.arsinh √b ≤ y / 2 := by
    rw [← Real.arsinh_sinh (y / 2), Real.arsinh_le_arsinh]
    exact Real.sqrt_le_iff.2 ⟨Real.sinh_nonneg_iff.2 (by linarith), h3⟩
  rw [div_mul_eq_mul_div, div_le_iff₀ h0, h4]
  nlinarith

/-- **Quadrilaterals of different shapes are not close**: between two opposite sides of one of them
there is an arc that is shorter than all such arcs of the other one, by a definite factor. -/
theorem exists_mul_dist_le {k' σ' : ℝ} {e' : Quad k' ≃ₜ Region} (he : IsMarking σ k e)
    (he' : IsMarking σ' k' e') (hσ : 0 < σ) (hσ₁ : σ ≤ 1 / 4) (hσ' : 0 < σ') (hσ'₁ : σ' ≤ 1 / 4)
    (hk : 0 < k) (hk' : 0 < k') (hk1 : k ≤ 1) (hne : k ≠ k') :
    ∃ c > 1, ∃ i s t, ∀ τ ≤ 1, τ ^ 2 ≤ k →
      ∃ z w : (quadrilateral k hk).chamber, 0 < dist (z : ℍ) w ∧
        (∀ x ∈ ({z, w} : Set (quadrilateral k hk).chamber), ∀ i j, i ≠ j →
          τ ≤ (quadrilateral k hk).height i x ∨ τ ≤ (quadrilateral k hk).height j x) ∧
        (regionHomeo (e (chamberHomeoQuad k hk z))).1 i = Square.sign s ∧
        (regionHomeo (e (chamberHomeoQuad k hk w))).1 i = Square.sign t ∧
        ∀ z' w' : (quadrilateral k' hk').chamber,
          (regionHomeo (e' (chamberHomeoQuad k' hk' z'))).1 i = Square.sign s →
          (regionHomeo (e' (chamberHomeoQuad k' hk' w'))).1 i = Square.sign t →
          c * dist (z : ℍ) w ≤ dist (z' : ℍ) w' := by
  have side := he.height_eq_zero_iff hσ hk hσ₁
  have side' := he'.height_eq_zero_iff hσ' hk' hσ'₁
  rcases hne.lt_or_gt with h | h
  · obtain ⟨c, hc, hc'⟩ := exists_one_lt_mul_le hk h
    refine ⟨c, hc, 0, false, true, fun τ hτ hτ' => ?_⟩
    obtain ⟨z, w, h1, h2, h3, h4⟩ := exists_dist_left_right hk hτ hτ'
    obtain ⟨h5, h6⟩ := hc' _ dist_nonneg h3
    exact ⟨z, w, h5, h4, (side z).1.2 h1, (side w).2.1.2 h2, fun z' w' hz hw => h6 _ dist_nonneg
      (le_dist_left_right hk' z'.2 w'.2 ((side' z').1.1 hz) ((side' w').2.1.1 hw))⟩
  · obtain ⟨c, hc, hc'⟩ := exists_one_lt_mul_le (inv_pos.2 hk) ((inv_lt_inv₀ hk hk').2 h)
    refine ⟨c, hc, 1, true, false, fun τ hτ hτ' => ?_⟩
    obtain ⟨z, w, h1, h2, h3, h4⟩ := exists_dist_bottom_top hk hk1 hτ
    obtain ⟨h5, h6⟩ := hc' _ dist_nonneg h3
    exact ⟨z, w, h5, h4, (side z).2.2.1.2 h1, (side w).2.2.2.2 h2, fun z' w' hz hw =>
      h6 _ dist_nonneg (le_dist_bottom_top hk' z'.2 w'.2 ((side' z').2.2.1.1 hz)
        ((side' w').2.2.2.1 hw))⟩

end Shapes

end ComplementaryLemmas.Pinching
