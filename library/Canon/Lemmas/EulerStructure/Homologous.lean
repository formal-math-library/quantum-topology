/-
The homology relation between relative vector fields is an equivalence relation.
-/
import Canon.EulerStructure.RelativeVectorField
import Canon.Lemmas.Manifold.TangentSection

/-!
# Homologous vector fields: an equivalence relation

The relation `SmoothEulerStructure.Homologous` is reflexive on relative vector fields, symmetric
and transitive.  On a manifold without boundary it is compatible with passing to the opposite
field, and the opposite of a relative vector field is a relative vector field.
-/

open scoped Manifold Topology
open Set

namespace SmoothEulerStructure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- A relative vector field is homologous to itself, by the constant homotopy. -/
theorem Homologous.of_isRelativeVectorField {u : ∀ x : M, TangentSpace I x}
    (hu : IsRelativeVectorField I u) : Homologous I u u := fun _ =>
  ⟨fun _ => u, (hu.1.comp continuous_snd).continuousOn,
    fun _ _ y _ => ⟨hu.2.1 y, hu.2.2 y⟩, fun _ _ => ⟨rfl, rfl⟩⟩

/-- The relation of being homologous is symmetric: run the homotopies backwards. -/
theorem Homologous.symm {u v : ∀ x : M, TangentSpace I x} (h : Homologous I u v) :
    Homologous I v u := fun x => by
  obtain ⟨F, hF, hF', hF''⟩ := h x
  refine ⟨fun t => F (1 - t), ?_,
    fun t ht y hy => hF' (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ y hy,
    fun y hy => ⟨by simpa using (hF'' y hy).2, by simpa using (hF'' y hy).1⟩⟩
  refine hF.comp (f := fun p : ℝ × M => (1 - p.1, p.2)) (by fun_prop) ?_
  rintro ⟨t, y⟩ ⟨ht, hy⟩
  exact ⟨⟨by linarith [ht.2], by linarith [ht.1]⟩, hy⟩

/-- The relation of being homologous is transitive: run one homotopy after the other, each at
double speed. -/
theorem Homologous.trans {u v w : ∀ x : M, TangentSpace I x} (h : Homologous I u v)
    (h' : Homologous I v w) : Homologous I u w := fun x => by
  obtain ⟨F, hF, hF', hF''⟩ := h x
  obtain ⟨G, hG, hG', hG''⟩ := h' x
  classical
  refine ⟨fun t => if t ≤ 1 / 2 then F (2 * t) else G (2 * t - 1), ?_, ?_, ?_⟩
  · have : (fun p : ℝ × M =>
          (⟨p.2, (if p.1 ≤ 1 / 2 then F (2 * p.1) else G (2 * p.1 - 1)) p.2⟩ :
            TangentBundle I M)) = fun p : ℝ × M => if p.1 ≤ 1 / 2 then
          (⟨p.2, F (2 * p.1) p.2⟩ : TangentBundle I M) else ⟨p.2, G (2 * p.1 - 1) p.2⟩ := by
      funext p; split_ifs <;> rfl
    rw [this]
    refine ContinuousOn.if ?_ ?_ ?_
    · rintro ⟨t, y⟩ ⟨⟨-, hy⟩, ht⟩
      have ht' : t = 1 / 2 := frontier_le_subset_eq continuous_fst continuous_const ht
      subst ht'
      have h1 := (hF'' y hy).2
      have h2 := (hG'' y hy).1
      norm_num
      rw [h1, h2]
    · refine hF.comp (f := fun p : ℝ × M => (2 * p.1, p.2)) (by fun_prop) ?_
      rintro ⟨t, y⟩ ⟨⟨ht, hy⟩, ht'⟩
      have ht'' : t ≤ 1 / 2 := by
        have := closure_le_eq (f := fun p : ℝ × M => p.1) (g := fun _ => (1 / 2 : ℝ))
          continuous_fst continuous_const
        rw [this] at ht'
        exact ht'
      exact ⟨⟨by linarith [ht.1], by linarith⟩, hy⟩
    · refine hG.comp (f := fun p : ℝ × M => (2 * p.1 - 1, p.2)) (by fun_prop) ?_
      rintro ⟨t, y⟩ ⟨⟨ht, hy⟩, ht'⟩
      have ht'' : 1 / 2 ≤ t := by
        have := closure_lt_subset_le (f := fun _ : ℝ × M => (1 / 2 : ℝ)) (g := fun p => p.1)
          continuous_const continuous_fst
        have h3 : ((t, y) : ℝ × M) ∈ {b : ℝ × M | 1 / 2 ≤ b.1} :=
          this (by simpa only [not_le] using ht')
        exact h3
      exact ⟨⟨by linarith, by linarith [ht.2]⟩, hy⟩
  · intro t ht y hy
    by_cases h2 : t ≤ 1 / 2
    · simp only [h2, if_true]
      exact hF' (2 * t) ⟨by linarith [ht.1], by linarith⟩ y hy
    · simp only [h2, if_false]
      exact hG' (2 * t - 1) ⟨by linarith [not_le.1 h2], by linarith [ht.2]⟩ y hy
  · intro y hy
    refine ⟨?_, ?_⟩
    · have := (hF'' y hy).1
      norm_num
      exact this
    · have := (hG'' y hy).2
      norm_num
      exact this

/-- On a manifold without boundary, the opposite of a relative vector field is a relative vector
field. -/
theorem IsRelativeVectorField.neg [BoundarylessManifold I M] {u : ∀ x : M, TangentSpace I x}
    (hu : IsRelativeVectorField I u) : IsRelativeVectorField I (fun x => -u x) :=
  ⟨Manifold.continuous_tangent_neg hu.1, fun x => neg_ne_zero.2 (hu.2.1 x), fun x hx => by
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
    exact absurd hx (notMem_empty x)⟩

/-- On a manifold without boundary, the opposites of two homologous vector fields are
homologous. -/
theorem Homologous.neg [BoundarylessManifold I M] {u v : ∀ x : M, TangentSpace I x}
    (h : Homologous I u v) : Homologous I (fun x => -u x) (fun x => -v x) := fun x => by
  obtain ⟨F, hF, hF', hF''⟩ := h x
  refine ⟨fun t y => -F t y, Manifold.continuousOn_tangent_neg hF, fun t ht y hy =>
    ⟨neg_ne_zero.2 (hF' t ht y hy).1, fun hb => ?_⟩, fun y hy => ?_⟩
  · rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hb
    exact absurd hb (notMem_empty y)
  · exact ⟨congrArg Neg.neg (hF'' y hy).1, congrArg Neg.neg (hF'' y hy).2⟩

/-- On a manifold without boundary, the product of a relative vector field with a positive
continuous function is a relative vector field. -/
theorem IsRelativeVectorField.smul_pos [BoundarylessManifold I M]
    {u : ∀ x : M, TangentSpace I x} (hu : IsRelativeVectorField I u) {a : M → ℝ}
    (ha : Continuous a) (hpos : ∀ x, 0 < a x) :
    IsRelativeVectorField I (fun x => a x • u x) := by
  refine ⟨?_, fun x => smul_ne_zero (hpos x).ne' (hu.2.1 x), fun x hx => ?_⟩
  · rw [← continuousOn_univ]
    exact Manifold.continuousOn_tangent_smul hu.1.continuousOn ha.continuousOn
  · rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
    exact absurd hx (notMem_empty x)

/-- On a manifold without boundary, the product of a relative vector field with a positive
continuous function is homologous to the field: the function is deformed linearly to the
constant `1`. -/
theorem Homologous.smul_pos [BoundarylessManifold I M] {u : ∀ x : M, TangentSpace I x}
    (hu : IsRelativeVectorField I u) {a : M → ℝ} (ha : Continuous a) (hpos : ∀ x, 0 < a x) :
    Homologous I (fun x => a x • u x) u := fun x => by
  refine ⟨fun t y => ((1 - t) * a y + t) • u y, ?_,
    fun t ht y _ => ⟨smul_ne_zero ?_ (hu.2.1 y), fun hb => ?_⟩, fun y _ => ⟨by simp, by simp⟩⟩
  · exact Manifold.continuousOn_tangent_smul (p := fun p : ℝ × M => p.2)
      (σ := fun p : ℝ × M => u p.2) (hu.1.comp continuous_snd).continuousOn
      (by fun_prop)
  · have h1 := mul_nonneg (sub_nonneg.2 ht.2) (hpos y).le
    rcases ht.1.eq_or_lt with h | h
    · rw [← h]
      simpa using (hpos y).ne'
    · exact (by linarith : 0 < (1 - t) * a y + t).ne'
  · rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hb
    exact absurd hb (notMem_empty y)

end SmoothEulerStructure
