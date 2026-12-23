import Canon.Lemmas.Bordism.ExtendedSimplexGeometry
import Canon.Lemmas.AdditionalLemmas.Planar.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.PiZero
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Planar functions with intervals around given points

Planar functions with intervals of a fixed length, given by the points in their middle, and straight
paths between them.

## Main definitions

* `AdditionalLemmas.IsPlanar x y φ`: the function `φ` may be cut around the points `x` and `y`.
* `AdditionalLemmas.PlanarSimplex.ofPoints`: families of planar functions from families of points.
* `AdditionalLemmas.PlanarSimplex.point`, `AdditionalLemmas.PlanarSimplex.line`: one planar function, and the
  straight path between two.
-/

open CategoryTheory HigherBord Simplicial
open scoped ContDiff

namespace AdditionalLemmas

/-- The function `φ` may be cut around the points `x` of the first coordinate and the points `y` of
the second one. -/
structure IsPlanar {a b : ℕ} (x : Fin (a + 1) → ℝ) (y : Fin (b + 1) → ℝ) (φ : ℝ → ℝ) : Prop where
  monotone_left : Monotone x
  monotone_right : Monotone y
  first : ∀ i z, |z - x i| ≤ 1 / 10 →
    y (Fin.last b) + 1 / 10 ≤ φ z ∨ φ z + 1 ≤ y 0 - 1 / 10
  second : ∀ z, x 0 - 1 / 10 < z → z < x (Fin.last a) + 1 / 10 → deriv φ z = 0 →
    ∀ j, y j + 1 / 10 ≤ φ z ∨ φ z + 1 ≤ y j - 1 / 10

/-- A function above a rectangle may be cut there. -/
theorem isPlanar_of_above {a b : ℕ} {x : Fin (a + 1) → ℝ} {y : Fin (b + 1) → ℝ} {φ : ℝ → ℝ}
    (hx : Monotone x) (hy : Monotone y) (h : ∀ z, x 0 - 1 / 10 ≤ z → z ≤ x (Fin.last a) + 1 / 10 →
      y (Fin.last b) + 1 / 10 ≤ φ z) : IsPlanar x y φ where
  monotone_left := hx
  monotone_right := hy
  first i z hz := by
    obtain ⟨h₁, h₂⟩ := abs_le.1 hz
    exact Or.inl (h z (by linarith [hx (Fin.zero_le i)]) (by linarith [hx (Fin.le_last i)]))
  second z h₁ h₂ _ j := Or.inl (by linarith [h z h₁.le h₂.le, hy (Fin.le_last j)])

/-- A function below a rectangle may be cut there. -/
theorem isPlanar_of_below {a b : ℕ} {x : Fin (a + 1) → ℝ} {y : Fin (b + 1) → ℝ} {φ : ℝ → ℝ}
    (hx : Monotone x) (hy : Monotone y) (h : ∀ z, x 0 - 1 / 10 ≤ z → z ≤ x (Fin.last a) + 1 / 10 →
      φ z + 1 ≤ y 0 - 1 / 10) : IsPlanar x y φ where
  monotone_left := hx
  monotone_right := hy
  first i z hz := by
    obtain ⟨h₁, h₂⟩ := abs_le.1 hz
    exact Or.inr (h z (by linarith [hx (Fin.zero_le i)]) (by linarith [hx (Fin.le_last i)]))
  second z h₁ h₂ _ j := Or.inr (by linarith [h z h₁.le h₂.le, hy (Fin.zero_le j)])

/-- Rows between the first and the last one may be cut if there is no critical value between the
two. -/
theorem IsPlanar.of_between {a b b' : ℕ} {x : Fin (a + 1) → ℝ} {y : Fin (b + 1) → ℝ}
    {y' : Fin (b' + 1) → ℝ} {φ : ℝ → ℝ} (h : IsPlanar x y φ)
    (hd : ∀ z, x 0 - 1 / 10 < z → z < x (Fin.last a) + 1 / 10 → deriv φ z = 0 →
      y (Fin.last b) + 1 / 10 ≤ φ z ∨ φ z + 1 ≤ y 0 - 1 / 10)
    (hy : Monotone y') (h₀ : y 0 ≤ y' 0) (h₁ : y' (Fin.last b') ≤ y (Fin.last b)) :
    IsPlanar x y' φ where
  monotone_left := h.monotone_left
  monotone_right := hy
  first i z hz := (h.first i z hz).imp (fun h' => by linarith) fun h' => by linarith
  second z hz hz' hd' j := (hd z hz hz' hd').imp
    (fun h' => by linarith [hy (Fin.le_last j)]) fun h' => by linarith [hy (Fin.zero_le j)]

/-- The mirror image of a planar function. -/
theorem IsPlanar.neg {a b : ℕ} {x : Fin (a + 1) → ℝ} {y : Fin (b + 1) → ℝ} {φ : ℝ → ℝ}
    (h : IsPlanar x y φ) : IsPlanar (fun i => -x i.rev) y fun z => φ (-z) where
  monotone_left i j hij := neg_le_neg (h.monotone_left (Fin.rev_le_rev.2 hij))
  monotone_right := h.monotone_right
  first i z hz := h.first i.rev (-z) (by
    rwa [← abs_neg, show -(-z - x i.rev) = z - -x i.rev by ring])
  second z h₁ h₂ hd := by
    rw [deriv_comp_neg, neg_eq_zero] at hd
    rw [Fin.rev_zero] at h₁
    rw [Fin.rev_last] at h₂
    exact h.second (-z) (by linarith) (by linarith) hd

/-- The intervals around the points `x`. -/
noncomputable def around {k l : ℕ} (x : Fin (k + 1) → ExtSimplex l → ℝ)
    (hx : ∀ i, ExtSimplex.IsSmooth (x i)) (hm : ∀ s, Monotone fun i => x i s) : IntSimplex k l where
  a i s := x i s - 1 / 10
  b i s := x i s + 1 / 10
  smooth_a i := (hx i).sub (ExtSimplex.isSmooth_const _)
  smooth_b i := (hx i).add (ExtSimplex.isSmooth_const _)
  lt i s := by linarith
  a_mono i j h s := sub_le_sub_right (hm s h) _
  b_mono i j h s := add_le_add_left (hm s h) _

namespace PlanarSimplex

variable {a b l : ℕ}

/-- The family of planar functions with intervals around families of points. -/
noncomputable def ofPoints (x : Fin (a + 1) → ExtSimplex l → ℝ) (y : Fin (b + 1) → ExtSimplex l → ℝ)
    (φ : ExtSimplex l → ℝ → ℝ) (hx : ∀ i, ExtSimplex.IsSmooth (x i))
    (hy : ∀ i, ExtSimplex.IsSmooth (y i))
    (hφ : ∃ Φ : (Fin (l + 1) → ℝ) × ℝ → ℝ, ContDiff ℝ ∞ Φ ∧ ∀ s x, Φ (s.1, x) = φ s x)
    (h : ∀ s, IsPlanar (fun i => x i s) (fun i => y i s) (φ s)) : PlanarSimplex a b l where
  I := around x hx fun s => (h s).monotone_left
  J := around y hy fun s => (h s).monotone_right
  φ := φ
  isSmooth := hφ
  first_cut s z hz i h₁ h₂ := by
    simp only [around] at h₁ h₂
    obtain ⟨-, h₃, h₄⟩ := hz
    simp only [around] at h₃ h₄
    rcases (h s).first i z.1 (abs_le.2 ⟨by linarith, by linarith⟩) with h' | h'
    · exact Or.inl (h₄.le.trans h')
    · exact Or.inr (h'.trans h₃.le)
  second_cut s z hz j h₁ h₂ := by
    simp only [around] at h₁ h₂
    by_cases hd : deriv (φ s) z.1 = 0
    · rcases (h s).second z.1 hz.1.1 hz.1.2 hd j with h' | h'
      · exact Or.inl (h₂.trans h')
      · exact Or.inr (Or.inl (h'.trans h₁))
    · exact Or.inr (Or.inr hd)

/-- The planar function with intervals around given points. -/
noncomputable def point (x : Fin (a + 1) → ℝ) (y : Fin (b + 1) → ℝ) (φ : ℝ → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (h : IsPlanar x y φ) : PlanarSimplex a b 0 :=
  ofPoints (fun i _ => x i) (fun i _ => y i) (fun _ => φ) (fun _ => ExtSimplex.isSmooth_const _)
    (fun _ => ExtSimplex.isSmooth_const _) ⟨fun q => φ q.2, hφ.comp contDiff_snd, fun _ _ => rfl⟩
    fun _ => h

/-- The straight path between two planar functions with intervals around given points. -/
noncomputable def line (x x' : Fin (a + 1) → ℝ) (y y' : Fin (b + 1) → ℝ) (φ φ' : ℝ → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hφ' : ContDiff ℝ ∞ φ')
    (h : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → IsPlanar (fun i => (1 - t) * x i + t * x' i)
      (fun j => (1 - t) * y j + t * y' j) fun z => (1 - t) * φ z + t * φ' z) :
    PlanarSimplex a b 1 :=
  have hw : ExtSimplex.IsSmooth fun s : ExtSimplex 1 => Real.smoothTransition (s.1 1) :=
    (ExtSimplex.isSmooth_coord 1).comp_contDiff Real.smoothTransition.contDiff
  have hc (z z' : ℝ) : ExtSimplex.IsSmooth fun s : ExtSimplex 1 =>
      (1 - Real.smoothTransition (s.1 1)) * z + Real.smoothTransition (s.1 1) * z' :=
    (((ExtSimplex.isSmooth_const 1).sub hw).mul (ExtSimplex.isSmooth_const z)).add
      (hw.mul (ExtSimplex.isSmooth_const z'))
  ofPoints
    (fun i s => (1 - Real.smoothTransition (s.1 1)) * x i + Real.smoothTransition (s.1 1) * x' i)
    (fun j s => (1 - Real.smoothTransition (s.1 1)) * y j + Real.smoothTransition (s.1 1) * y' j)
    (fun s z => (1 - Real.smoothTransition (s.1 1)) * φ z + Real.smoothTransition (s.1 1) * φ' z)
    (fun _ => hc _ _) (fun _ => hc _ _)
    (by
      obtain ⟨W, hW, h⟩ := hw
      exact ⟨fun q => (1 - W q.1) * φ q.2 + W q.1 * φ' q.2, by fun_prop,
        fun s x => by simp only [h]⟩)
    fun s => h _ (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)

variable {x x' : Fin (a + 1) → ℝ} {y y' : Fin (b + 1) → ℝ} {φ φ' : ℝ → ℝ} {hφ : ContDiff ℝ ∞ φ}
  {hφ' : ContDiff ℝ ∞ φ'}
  (h : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → IsPlanar (fun i => (1 - t) * x i + t * x' i)
    (fun j => (1 - t) * y j + t * y' j) fun z => (1 - t) * φ z + t * φ' z)

theorem spatial_line_zero (h₀ : IsPlanar x y φ) :
    (line x x' y y' φ φ' hφ hφ' h).spatial (SimplexCategory.δ (1 : Fin 2)).toOrderHom =
      point x y φ hφ h₀ := by
  have e : ∀ s : ExtSimplex 0, (ExtSimplex.map (SimplexCategory.δ (1 : Fin 2)).toOrderHom s).1 1 =
      0 := fun s => ExtSimplex.map_succAbove_val_self 1 s
  refine PlanarSimplex.ext (IntSimplex.ext ?_ ?_) (IntSimplex.ext ?_ ?_) ?_ <;>
  · funext i s
    simp [line, point, ofPoints, around, spatial, IntSimplex.spatial, e]

theorem spatial_line_one (h₁ : IsPlanar x' y' φ') :
    (line x x' y y' φ φ' hφ hφ' h).spatial (SimplexCategory.δ (0 : Fin 2)).toOrderHom =
      point x' y' φ' hφ' h₁ := by
  have e : ∀ s : ExtSimplex 0, (ExtSimplex.map (SimplexCategory.δ (0 : Fin 2)).toOrderHom s).1 1 =
      1 := fun s => (ExtSimplex.map_succAbove_val_succAbove 0 s 0).trans
        ((Fin.sum_univ_one _).symm.trans s.2)
  refine PlanarSimplex.ext (IntSimplex.ext ?_ ?_) (IntSimplex.ext ?_ ?_) ?_ <;>
  · funext i s
    simp [line, point, ofPoints, around, spatial, IntSimplex.spatial, e]

include h in
/-- Planar functions joined by a straight path lie in the same component. -/
theorem mk_eq_of_line (h₀ : IsPlanar x y φ) (h₁ : IsPlanar x' y' φ') :
    SSet.π₀.mk (X := (planarCells _⦋a⦌) _⦋b⦌) (point x y φ hφ h₀) =
      SSet.π₀.mk (X := (planarCells _⦋a⦌) _⦋b⦌) (point x' y' φ' hφ' h₁) :=
  SSet.π₀.sound (SSet.Edge.mk (X := (planarCells _⦋a⦌) _⦋b⦌) (line x x' y y' φ φ' hφ hφ' h)
    (spatial_line_zero h h₀) (spatial_line_one h h₁))

/-- A planar function may be changed along a straight path. -/
theorem mk_eq_of_change
    (h : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → IsPlanar x y fun z => (1 - t) * φ z + t * φ' z)
    (h₀ : IsPlanar x y φ) (h₁ : IsPlanar x y φ') :
    SSet.π₀.mk (X := (planarCells _⦋a⦌) _⦋b⦌) (point x y φ hφ h₀) =
      SSet.π₀.mk (X := (planarCells _⦋a⦌) _⦋b⦌) (point x y φ' hφ' h₁) :=
  mk_eq_of_line (fun t ht ht' => by
    convert h t ht ht' using 1 <;>
    · funext i
      ring) h₀ h₁

/-- The intervals of a planar function may be moved along a straight path. -/
theorem mk_eq_of_move
    (h : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → IsPlanar (fun i => (1 - t) * x i + t * x' i)
      (fun j => (1 - t) * y j + t * y' j) φ)
    (h₀ : IsPlanar x y φ) (h₁ : IsPlanar x' y' φ) :
    SSet.π₀.mk (X := (planarCells _⦋a⦌) _⦋b⦌) (point x y φ hφ h₀) =
      SSet.π₀.mk (X := (planarCells _⦋a⦌) _⦋b⦌) (point x' y' φ hφ h₁) :=
  mk_eq_of_line (fun t ht ht' => by
    convert h t ht ht' using 1
    funext z
    ring) h₀ h₁

/-- Planar functions that may be changed to the same constant function lie in one component. -/
theorem mk_eq_of_const (k : ℝ) {h₀ : IsPlanar x y φ} {h₁ : IsPlanar x' y' φ'}
    (h : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → IsPlanar x y fun z => (1 - t) * φ z + t * k)
    (h' : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → IsPlanar x' y' fun z => (1 - t) * φ' z + t * k)
    (hm : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → Monotone (fun i => (1 - t) * x i + t * x' i) →
      Monotone (fun j => (1 - t) * y j + t * y' j) →
      IsPlanar (fun i => (1 - t) * x i + t * x' i) (fun j => (1 - t) * y j + t * y' j) fun _ => k) :
    SSet.π₀.mk (X := (planarCells _⦋a⦌) _⦋b⦌) (point x y φ hφ h₀) =
      SSet.π₀.mk (X := (planarCells _⦋a⦌) _⦋b⦌) (point x' y' φ' hφ' h₁) := by
  have k₀ : IsPlanar x y fun _ => k := by simpa using h 1 zero_le_one le_rfl
  have k₁ : IsPlanar x' y' fun _ => k := by simpa using h' 1 zero_le_one le_rfl
  have mono : ∀ {n : ℕ} {u v : Fin (n + 1) → ℝ} {t : ℝ}, Monotone u → Monotone v → 0 ≤ t → t ≤ 1 →
      Monotone fun i => (1 - t) * u i + t * v i := fun hu hv ht ht' i j hij =>
    add_le_add (mul_le_mul_of_nonneg_left (hu hij) (sub_nonneg.2 ht'))
      (mul_le_mul_of_nonneg_left (hv hij) ht)
  exact (mk_eq_of_change (hφ' := contDiff_const) h h₀ k₀).trans
    ((mk_eq_of_move (hφ := contDiff_const) (fun t ht ht' => hm t ht ht'
      (mono h₀.monotone_left h₁.monotone_left ht ht')
      (mono h₀.monotone_right h₁.monotone_right ht ht')) k₀ k₁).trans
        (mk_eq_of_change (hφ' := contDiff_const) h' h₁ k₁).symm)

/-- Planar functions above their rectangles lie in one component. -/
theorem mk_eq_of_above {h₀ : IsPlanar x y φ} {h₁ : IsPlanar x' y' φ'}
    (h : ∀ z, x 0 - 1 / 10 ≤ z → z ≤ x (Fin.last a) + 1 / 10 → y (Fin.last b) + 1 / 10 ≤ φ z)
    (h' : ∀ z, x' 0 - 1 / 10 ≤ z → z ≤ x' (Fin.last a) + 1 / 10 →
      y' (Fin.last b) + 1 / 10 ≤ φ' z) :
    SSet.π₀.mk (X := (planarCells _⦋a⦌) _⦋b⦌) (point x y φ hφ h₀) =
      SSet.π₀.mk (X := (planarCells _⦋a⦌) _⦋b⦌) (point x' y' φ' hφ' h₁) := by
  have m₀ := le_max_left (y (Fin.last b)) (y' (Fin.last b))
  have m₁ := le_max_right (y (Fin.last b)) (y' (Fin.last b))
  refine mk_eq_of_const (max (y (Fin.last b)) (y' (Fin.last b)) + 1 / 10)
    (fun t ht ht' => isPlanar_of_above h₀.monotone_left h₀.monotone_right fun z hz hz' => ?_)
    (fun t ht ht' => isPlanar_of_above h₁.monotone_left h₁.monotone_right fun z hz hz' => ?_)
    fun t ht ht' hx hy => isPlanar_of_above hx hy fun z _ _ => ?_
  · linarith [mul_le_mul_of_nonneg_left (h z hz hz') (sub_nonneg.2 ht'),
      mul_le_mul_of_nonneg_left m₀ ht]
  · linarith [mul_le_mul_of_nonneg_left (h' z hz hz') (sub_nonneg.2 ht'),
      mul_le_mul_of_nonneg_left m₁ ht]
  · linarith [mul_le_mul_of_nonneg_left m₀ (sub_nonneg.2 ht'), mul_le_mul_of_nonneg_left m₁ ht]

/-- Planar functions below their rectangles lie in one component. -/
theorem mk_eq_of_below {h₀ : IsPlanar x y φ} {h₁ : IsPlanar x' y' φ'}
    (h : ∀ z, x 0 - 1 / 10 ≤ z → z ≤ x (Fin.last a) + 1 / 10 → φ z + 1 ≤ y 0 - 1 / 10)
    (h' : ∀ z, x' 0 - 1 / 10 ≤ z → z ≤ x' (Fin.last a) + 1 / 10 → φ' z + 1 ≤ y' 0 - 1 / 10) :
    SSet.π₀.mk (X := (planarCells _⦋a⦌) _⦋b⦌) (point x y φ hφ h₀) =
      SSet.π₀.mk (X := (planarCells _⦋a⦌) _⦋b⦌) (point x' y' φ' hφ' h₁) := by
  have m₀ := min_le_left (y 0) (y' 0)
  have m₁ := min_le_right (y 0) (y' 0)
  refine mk_eq_of_const (min (y 0) (y' 0) - 1 / 10 - 1)
    (fun t ht ht' => isPlanar_of_below h₀.monotone_left h₀.monotone_right fun z hz hz' => ?_)
    (fun t ht ht' => isPlanar_of_below h₁.monotone_left h₁.monotone_right fun z hz hz' => ?_)
    fun t ht ht' hx hy => isPlanar_of_below hx hy fun z _ _ => ?_
  · linarith [mul_le_mul_of_nonneg_left (h z hz hz') (sub_nonneg.2 ht'),
      mul_le_mul_of_nonneg_left m₀ ht]
  · linarith [mul_le_mul_of_nonneg_left (h' z hz hz') (sub_nonneg.2 ht'),
      mul_le_mul_of_nonneg_left m₁ ht]
  · linarith [mul_le_mul_of_nonneg_left m₀ (sub_nonneg.2 ht'), mul_le_mul_of_nonneg_left m₁ ht]

end PlanarSimplex

end AdditionalLemmas
