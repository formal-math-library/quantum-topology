/-
Two crossing connections outside a disc in the sphere meet.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.EdgeArcs
import Canon.Lemmas.SkeinStructure.Guts.SetDrawings

/-!
# Crossing connections outside a disc

Let a disc lie in the 2-sphere with four points `A`, `B`, `C`, `D` in this order on its rim.  A
connected set off the open disc holding `A` and `C` meets every closed connected set off it
holding `B` and `D`: otherwise the rim, four radii and two paths near the sets would draw the
complete graph on five points in the plane.

## Main definitions

* `SkeinStructure.Guts.radiusPoint`: the points of a radius of the closed disc.

## Main results

* `SkeinStructure.Guts.false_of_crossing_spans`.
-/

open Set Metric Topology
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts

open DiscSystem

/-- The point at distance `t` from the centre on the radius of angle `θ`. -/
def radiusPoint (θ : ℝ) (t : I) : closedBall (0 : ℂ) 1 :=
  ⟨(t : ℝ) • (Circle.exp θ : ℂ), by
    rw [mem_closedBall_zero_iff, norm_smul, Circle.norm_coe, mul_one, Real.norm_eq_abs,
      abs_of_nonneg t.2.1]
    exact t.2.2⟩

/-- The point of a radius depends continuously on the distance. -/
theorem continuous_radiusPoint (θ : ℝ) : Continuous (radiusPoint θ) :=
  (continuous_subtype_val.smul continuous_const).subtype_mk _

/-- The radius starts at the centre. -/
theorem radiusPoint_zero (θ : ℝ) : (radiusPoint θ 0 : ℂ) = 0 := by
  simp [radiusPoint]

/-- The radius ends on the rim. -/
theorem radiusPoint_one (θ : ℝ) : radiusPoint θ 1 = rimPoint θ := by
  simp [radiusPoint, rimPoint]

/-- The distance of a point of a radius from the centre. -/
theorem norm_radiusPoint (θ : ℝ) (t : I) : ‖(radiusPoint θ t : ℂ)‖ = t := by
  simp [radiusPoint, abs_of_nonneg t.2.1]

/-- Angles closer than a full turn give different points of the rim. -/
theorem rimPoint_ne {x y : ℝ} (h : 0 < x - y) (h' : x - y < 2 * Real.pi) :
    rimPoint x ≠ rimPoint y := by
  intro e
  have e' : Circle.exp x = Circle.exp y :=
    Subtype.ext (congrArg (fun z : closedBall (0 : ℂ) 1 => (z : ℂ)) e)
  obtain ⟨l, hl⟩ := Circle.exp_eq_exp.1 e'
  have hpi := Real.pi_pos
  rcases lt_trichotomy l 0 with hl0 | rfl | hl0
  · have : (l : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hl0
    nlinarith
  · simp at hl
    linarith
  · have : (1 : ℝ) ≤ l := by exact_mod_cast hl0
    nlinarith

/-- A point of a radius on the rim is the end of the radius. -/
theorem eq_one_of_radiusPoint_eq {θ x : ℝ} {t : I} (h : radiusPoint θ t = rimPoint x) :
    t = 1 := by
  have := congrArg (fun z : closedBall (0 : ℂ) 1 => ‖(z : ℂ)‖) h
  simp only [norm_radiusPoint] at this
  exact Subtype.ext (by simpa [rimPoint] using this)

/-- A point of a radius is not on the rim at another angle. -/
theorem radiusPoint_ne_rimPoint {θ x : ℝ} (t : I)
    (h : (0 < x - θ ∧ x - θ < 2 * Real.pi) ∨ (0 < θ - x ∧ θ - x < 2 * Real.pi)) :
    radiusPoint θ t ≠ rimPoint x := by
  intro e
  obtain rfl := eq_one_of_radiusPoint_eq e
  rw [radiusPoint_one] at e
  rcases h with h | h
  exacts [rimPoint_ne h.1 h.2 e.symm, rimPoint_ne h.1 h.2 e]

/-- An arc of the rim is closed and connected. -/
theorem isPreconnected_rimArc (x y : ℝ) : IsPreconnected (rimPoint '' Icc x y) :=
  isPreconnected_Icc.image _ continuous_rimPoint.continuousOn

/-- **Crossing connections outside a disc meet.** -/
theorem false_of_crossing_spans
    {e : closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (he : Continuous e)
    (hinj : Function.Injective e) {θ₀ θ₁ θ₂ θ₃ : ℝ} (h₀₁ : θ₀ < θ₁) (h₁₂ : θ₁ < θ₂)
    (h₂₃ : θ₂ < θ₃) (h₃₀ : θ₃ < θ₀ + 2 * Real.pi)
    {K L : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)} (hK : IsPreconnected K)
    (hKc : IsClosed K) (hL : IsPreconnected L) (hLc : IsClosed L) (hd : Disjoint K L)
    (hoff : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ < 1 → e z ∉ K ∧ e z ∉ L)
    (hA : e (rimPoint θ₀) ∈ K) (hC : e (rimPoint θ₂) ∈ K)
    (hB : e (rimPoint θ₁) ∈ L) (hD : e (rimPoint θ₃) ∈ L) : False := by
  classical
  let O : closedBall (0 : ℂ) 1 := ⟨0, mem_closedBall_self zero_le_one⟩
  let p : Fin 5 → closedBall (0 : ℂ) 1 :=
    ![rimPoint θ₀, rimPoint θ₁, rimPoint θ₂, rimPoint θ₃, O]
  let rad : ℝ → Set (closedBall (0 : ℂ) 1) := fun α => range (radiusPoint α)
  let S : Fin 10 → Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ![e '' (rimPoint '' Icc θ₀ θ₁), K, e '' (rimPoint '' Icc θ₃ (θ₀ + 2 * Real.pi)), e '' rad θ₀,
      e '' (rimPoint '' Icc θ₁ θ₂), L, e '' rad θ₁, e '' (rimPoint '' Icc θ₂ θ₃), e '' rad θ₂,
      e '' rad θ₃]
  have hπ := Real.pi_pos
  have hrim : ∀ x y, IsClosed (e '' (rimPoint '' Icc x y)) := fun x y =>
    ((isCompact_Icc.image continuous_rimPoint).image he).isClosed
  have hrad : ∀ α, IsClosed (e '' rad α) := fun α =>
    ((isCompact_range (continuous_radiusPoint α)).image he).isClosed
  have hrimp : ∀ x y, IsPreconnected (e '' (rimPoint '' Icc x y)) := fun x y =>
    (isPreconnected_rimArc x y).image _ he.continuousOn
  have hradp : ∀ α, IsPreconnected (e '' rad α) := fun α =>
    (isPreconnected_range (continuous_radiusPoint α)).image _ he.continuousOn
  have e30 : rimPoint (θ₀ + 2 * Real.pi) = rimPoint θ₀ :=
    Subtype.ext (congrArg (fun z : Circle => (z : ℂ)) (Circle.exp_add_two_pi θ₀))
  have hzero : ∀ α, O ∈ rad α := fun α => ⟨0, Subtype.ext (radiusPoint_zero α)⟩
  have hend : ∀ α, rimPoint α ∈ rad α := fun α => ⟨1, radiusPoint_one α⟩
  have rr : ∀ {x y x' y'}, y < x' → y' - x < 2 * Real.pi →
      Disjoint (e '' (rimPoint '' Icc x y)) (e '' (rimPoint '' Icc x' y')) := by
    intro x y x' y' hlt hsmall
    refine disjoint_image_of_injective hinj (disjoint_left.2 ?_)
    rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, hvu⟩
    exact rimPoint_ne (by linarith [hu.2, hv.1]) (by linarith [hu.1, hv.2]) hvu
  have rs : ∀ {x y α}, (α < x ∧ y - α < 2 * Real.pi) ∨ (y < α ∧ α - x < 2 * Real.pi) →
      Disjoint (e '' (rimPoint '' Icc x y)) (e '' rad α) := by
    intro x y α hor
    refine disjoint_image_of_injective hinj (disjoint_left.2 ?_)
    rintro _ ⟨u, hu, rfl⟩ ⟨t, ht⟩
    refine radiusPoint_ne_rimPoint t ?_ ht
    rcases hor with ⟨a, b⟩ | ⟨a, b⟩
    · exact Or.inl ⟨by linarith [hu.1], by linarith [hu.2]⟩
    · exact Or.inr ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have sK : ∀ {α}, e (rimPoint α) ∈ L → Disjoint K (e '' rad α) := by
    intro α hα
    rw [disjoint_right]
    rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩ hK'
    rcases eq_or_lt_of_le (show (t : ℝ) ≤ 1 from t.2.2) with h1 | h1
    · obtain rfl : t = 1 := Subtype.ext (by simpa using h1)
      rw [radiusPoint_one] at hK'
      exact disjoint_left.1 hd hK' hα
    · exact (hoff _ (by rwa [norm_radiusPoint])).1 hK'
  have sL : ∀ {α}, e (rimPoint α) ∈ K → Disjoint L (e '' rad α) := by
    intro α hα
    rw [disjoint_right]
    rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩ hL'
    rcases eq_or_lt_of_le (show (t : ℝ) ≤ 1 from t.2.2) with h1 | h1
    · obtain rfl : t = 1 := Subtype.ext (by simpa using h1)
      rw [radiusPoint_one] at hL'
      exact disjoint_left.1 hd hα hL'
    · exact (hoff _ (by rwa [norm_radiusPoint])).2 hL'
  have h07 : Disjoint (S 0) (S 7) := rr h₁₂ (by linarith)
  have h42 : Disjoint (S 4) (S 2) := rr h₂₃ (by linarith)
  have h08 : Disjoint (S 0) (S 8) := rs (Or.inr ⟨h₁₂, by linarith⟩)
  have h09 : Disjoint (S 0) (S 9) := rs (Or.inr ⟨by linarith, by linarith⟩)
  have h26 : Disjoint (S 2) (S 6) := rs (Or.inl ⟨by linarith, by linarith⟩)
  have h28 : Disjoint (S 2) (S 8) := rs (Or.inl ⟨h₂₃, by linarith⟩)
  have h43 : Disjoint (S 4) (S 3) := rs (Or.inl ⟨h₀₁, by linarith⟩)
  have h49 : Disjoint (S 4) (S 9) := rs (Or.inr ⟨h₂₃, by linarith⟩)
  have h73 : Disjoint (S 7) (S 3) := rs (Or.inl ⟨by linarith, by linarith⟩)
  have h76 : Disjoint (S 7) (S 6) := rs (Or.inl ⟨h₁₂, by linarith⟩)
  have h15 : Disjoint (S 1) (S 5) := hd
  have h16 : Disjoint (S 1) (S 6) := sK hB
  have h19 : Disjoint (S 1) (S 9) := sK hD
  have h53 : Disjoint (S 5) (S 3) := sL hA
  have h58 : Disjoint (S 5) (S 8) := sL hC
  -- a point of the open disc off the drawing
  set μ : I := ⟨1 / 2, by constructor <;> norm_num⟩ with hμ
  set z₀ := radiusPoint ((θ₀ + θ₁) / 2) μ with hz₀
  have hz₀n : ‖(z₀ : ℂ)‖ = 1 / 2 := by rw [hz₀, norm_radiusPoint]
  have hz₀K := hoff z₀ (by rw [hz₀n]; norm_num)
  have hz₀rim : ∀ x, rimPoint x ≠ z₀ := fun x h => by
    rw [← h] at hz₀n
    simp [rimPoint] at hz₀n
  have hz₀rad : ∀ α, (0 < α - (θ₀ + θ₁) / 2 ∧ α - (θ₀ + θ₁) / 2 < 2 * Real.pi) ∨
      (0 < (θ₀ + θ₁) / 2 - α ∧ (θ₀ + θ₁) / 2 - α < 2 * Real.pi) → z₀ ∉ rad α := by
    rintro α hα ⟨t, h⟩
    have ht : (t : ℝ) = μ := by
      simpa only [hz₀, norm_radiusPoint] using
        congrArg (fun z : closedBall (0 : ℂ) 1 => ‖(z : ℂ)‖) h
    obtain rfl : t = μ := Subtype.ext ht
    have h2 : (Circle.exp α : ℂ) = Circle.exp ((θ₀ + θ₁) / 2) := by
      have := congrArg Subtype.val h
      simpa [hz₀, radiusPoint, hμ] using this
    rcases hα with hα | hα
    exacts [rimPoint_ne hα.1 hα.2 (Subtype.ext h2), rimPoint_ne hα.1 hα.2 (Subtype.ext h2.symm)]
  have hz₀arc : ∀ x y, e z₀ ∉ e '' (rimPoint '' Icc x y) := by
    rintro x y ⟨_, ⟨u, -, rfl⟩, hu⟩
    exact hz₀rim u (hinj hu)
  have hz₀radius : ∀ {α}, z₀ ∉ rad α → e z₀ ∉ e '' rad α := fun h hx =>
    h (hinj.mem_set_image.1 hx)
  refine false_of_sets_k5 (o := e z₀) (fun v => e (p v)) (hinj.comp ?_) S ?_ ?_ ?_ ?_ ?_ ?_
    fun v => ?_
  · have ne : ∀ {x y}, 0 < x - y → x - y < 2 * Real.pi → rimPoint x ≠ rimPoint y :=
      rimPoint_ne
    have neO : ∀ x, rimPoint x ≠ O := fun x h => by
      simpa [rimPoint, O] using congrArg (fun z : closedBall (0 : ℂ) 1 => ‖(z : ℂ)‖) h
    intro u v h
    fin_cases u <;> fin_cases v <;> first
      | rfl
      | exact absurd h (ne (by linarith) (by linarith))
      | exact absurd h.symm (ne (by linarith) (by linarith))
      | exact absurd h (neO _)
      | exact absurd h.symm (neO _)
  · intro s
    fin_cases s <;> first | exact hKc | exact hLc | exact hrim _ _ | exact hrad _
  · intro s
    fin_cases s <;> first | exact hK | exact hL | exact hrimp _ _ | exact hradp _
  · intro s
    fin_cases s <;> first
      | exact hA | exact hB | exact mem_image_of_mem e (hend _)
      | exact mem_image_of_mem e (mem_image_of_mem _ (left_mem_Icc.2 (by linarith)))
      | exact mem_image_of_mem e ⟨θ₀ + 2 * Real.pi, right_mem_Icc.2 (by linarith), e30⟩
  · intro s
    fin_cases s <;> first
      | exact hC | exact hD | exact mem_image_of_mem e (hzero _)
      | exact mem_image_of_mem e (mem_image_of_mem _ (right_mem_Icc.2 (by linarith)))
      | exact mem_image_of_mem e (mem_image_of_mem _ (left_mem_Icc.2 (by linarith)))
  · intro s t
    fin_cases s <;> fin_cases t <;> rintro ⟨a, b, c, d⟩ <;> first
      | exact absurd rfl a | exact absurd rfl b | exact absurd rfl c | exact absurd rfl d
      | exact h07 | exact h07.symm | exact h42 | exact h42.symm | exact h08 | exact h08.symm
      | exact h09 | exact h09.symm | exact h26 | exact h26.symm | exact h28 | exact h28.symm
      | exact h43 | exact h43.symm | exact h49 | exact h49.symm | exact h73 | exact h73.symm
      | exact h76 | exact h76.symm | exact h15 | exact h15.symm | exact h16 | exact h16.symm
      | exact h19 | exact h19.symm | exact h53 | exact h53.symm | exact h58 | exact h58.symm
  · intro s
    fin_cases s <;> first
      | exact hz₀K.1 | exact hz₀K.2 | exact hz₀arc _ _
      | exact hz₀radius (hz₀rad _ (Or.inl ⟨by linarith, by linarith⟩))
      | exact hz₀radius (hz₀rad _ (Or.inr ⟨by linarith, by linarith⟩))
  · intro h
    have := hinj h
    fin_cases v <;> first
      | exact hz₀rim _ this
      | exact absurd ((congrArg (fun z : closedBall (0 : ℂ) 1 => ‖(z : ℂ)‖) this).trans hz₀n)
          (by simp [p, O])

end SkeinStructure.Guts

end
