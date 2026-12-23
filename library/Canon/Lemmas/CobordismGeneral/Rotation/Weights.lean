import Canon.Lemmas.Bordism.ExtendedSimplexGeometry
import Canon.Lemmas.Bordism.Higher.IntSimplex
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Weights on extended simplices

On the extended simplex the smooth transitions of the barycentric coordinates, divided by their
sum, are weights: nonnegative, smooth, of sum one, equal to one at their vertex and zero at the
others, and natural in the faces. Mixing the data of the vertices with these weights keeps every
convex condition at every point, also at those outside the standard simplex.

## Main definitions

* `CobordismGeneral.Rotation.weight i x`: the weight of the vertex `i` at `x`.
* `CobordismGeneral.Rotation.mix x c`: the mean of the values `c` at the vertices.
* `CobordismGeneral.Rotation.mixIntervals I`: the family of intervals mixing those of the
  vertices.

## Main results

* `CobordismGeneral.Rotation.mix_map`: mixing commutes with faces.
* `CobordismGeneral.Rotation.mixIntervals_spatial`, `mixIntervals_reindex`: so do intervals.
-/

open HigherBord

open scoped ContDiff

noncomputable section

namespace CobordismGeneral.Rotation

variable {l m : ℕ}

/-- The sum of the transitions of the coordinates, completed off the extended simplex so that it
vanishes nowhere. -/
def weightTotal (x : Fin (l + 1) → ℝ) : ℝ :=
  ∑ j, Real.smoothTransition (x j) + Real.smoothTransition (1 / 2 - ∑ j, x j)

/-- The completed sum is positive. -/
theorem weightTotal_pos (x : Fin (l + 1) → ℝ) : 0 < weightTotal x := by
  rcases lt_or_ge (∑ j, x j) (1 / 2) with h | h
  · exact add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun j _ => Real.smoothTransition.nonneg _)
      (Real.smoothTransition.pos_of_pos (sub_pos.2 h))
  · obtain ⟨j, hj, hpos⟩ : ∃ j ∈ Finset.univ, (0 : ℝ) < x j :=
      Finset.exists_lt_of_sum_lt (by rw [Finset.sum_const_zero]; linarith)
    exact add_pos_of_pos_of_nonneg (Finset.sum_pos' (fun i _ => Real.smoothTransition.nonneg _)
      ⟨j, hj, Real.smoothTransition.pos_of_pos hpos⟩) (Real.smoothTransition.nonneg _)

/-- The weight of the vertex `i` at `x`. -/
def weight (i : Fin (l + 1)) (x : Fin (l + 1) → ℝ) : ℝ :=
  Real.smoothTransition (x i) / weightTotal x

/-- The weights are smooth. -/
theorem contDiff_weight (i : Fin (l + 1)) : ContDiff ℝ ∞ (weight i) := by
  refine (Real.smoothTransition.contDiff.comp (contDiff_apply ℝ ℝ i)).div ?_
    fun x => (weightTotal_pos x).ne'
  exact (ContDiff.sum fun j _ => Real.smoothTransition.contDiff.comp (contDiff_apply ℝ ℝ j)).add
    (Real.smoothTransition.contDiff.comp
      (contDiff_const.sub (ContDiff.sum fun j _ => contDiff_apply ℝ ℝ j)))

/-- The weights are nonnegative. -/
theorem weight_nonneg (i : Fin (l + 1)) (x : Fin (l + 1) → ℝ) : 0 ≤ weight i x :=
  div_nonneg (Real.smoothTransition.nonneg _) (weightTotal_pos x).le

/-- On the extended simplex the completed sum is the sum of the transitions. -/
theorem weightTotal_eq (s : ExtSimplex l) :
    weightTotal s.1 = ∑ j, Real.smoothTransition (s.1 j) := by
  rw [weightTotal, s.2, Real.smoothTransition.zero_of_nonpos (by norm_num), add_zero]

/-- The weights have sum one on the extended simplex. -/
theorem sum_weight (s : ExtSimplex l) : ∑ i, weight i s.1 = 1 := by
  simp only [weight, ← Finset.sum_div]
  rw [← weightTotal_eq, div_self (weightTotal_pos _).ne']

/-- At a vertex its weight is one and the others are zero. -/
theorem weight_vertex (i j : Fin (l + 1)) :
    weight i (ExtSimplex.vertex j).1 = if i = j then 1 else 0 := by
  have h : ∀ k, Real.smoothTransition ((ExtSimplex.vertex j).1 k) = if k = j then 1 else 0 :=
    fun k => by
      by_cases hk : k = j
      · simp [ExtSimplex.vertex, hk]
      · simp [ExtSimplex.vertex, hk]
  rw [weight, weightTotal_eq, h]
  simp [h]

/-- A sum over the vertices of transitions of a point pushed along an injective map is the sum
over the face. -/
theorem sum_transition_map {f : Fin (m + 1) → Fin (l + 1)} (hf : Function.Injective f)
    (s : ExtSimplex m) (c : Fin (l + 1) → ℝ) :
    ∑ j, Real.smoothTransition ((ExtSimplex.map f s).1 j) * c j =
      ∑ i, Real.smoothTransition (s.1 i) * c (f i) := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f)),
    Finset.sum_image fun a _ b _ h => hf h]
  · simp [ExtSimplex.map, ExtSimplex.pushforward_apply_of_injective hf]
  · intro j _ hj
    rw [show (ExtSimplex.map f s).1 j = 0 from ExtSimplex.pushforward_apply_of_forall_ne s.1
        fun i hi => hj (Finset.mem_image.2 ⟨i, Finset.mem_univ i, hi⟩),
      Real.smoothTransition.zero, zero_mul]

/-- The mean of values at the vertices, with the weights at `x`. -/
def mix (x : Fin (l + 1) → ℝ) (c : Fin (l + 1) → ℝ) : ℝ :=
  ∑ i, weight i x * c i

/-- Mixing smooth functions with the weights is smooth. -/
theorem contDiff_mix {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : E → Fin (l + 1) → ℝ} {x : E → Fin (l + 1) → ℝ} (hx : ContDiff ℝ ∞ x)
    (hc : ∀ i, ContDiff ℝ ∞ fun e => c e i) : ContDiff ℝ ∞ fun e => mix (x e) (c e) :=
  ContDiff.sum fun i _ => ((contDiff_weight i).comp hx).mul (hc i)

/-- The mean is affine: equal values have that value as mean. -/
theorem mix_const (s : ExtSimplex l) (a : ℝ) : mix s.1 (fun _ => a) = a := by
  rw [mix, ← Finset.sum_mul, sum_weight, one_mul]

/-- The mean of values is at most the mean of larger values. -/
theorem mix_mono (x : Fin (l + 1) → ℝ) {c d : Fin (l + 1) → ℝ} (h : ∀ i, c i ≤ d i) :
    mix x c ≤ mix x d :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (weight_nonneg i x)

/-- The mean of smaller values is smaller on the extended simplex. -/
theorem mix_lt_mix (s : ExtSimplex l) {c d : Fin (l + 1) → ℝ} (h : ∀ i, c i < d i) :
    mix s.1 c < mix s.1 d := by
  obtain ⟨i, hi, hpos⟩ : ∃ i ∈ Finset.univ, (0 : ℝ) < weight i s.1 :=
    Finset.exists_lt_of_sum_lt (by rw [Finset.sum_const_zero, sum_weight]; norm_num)
  exact Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (h j).le (weight_nonneg j s.1))
    ⟨i, hi, mul_lt_mul_of_pos_left (h i) hpos⟩

/-- The mean of positive values is positive on the extended simplex. -/
theorem mix_pos (s : ExtSimplex l) {c : Fin (l + 1) → ℝ} (h : ∀ i, 0 < c i) : 0 < mix s.1 c := by
  have := mix_lt_mix s h
  rwa [mix_const] at this

/-- If the mean is at most `b`, so is one of the values. -/
theorem exists_le_of_mix_le (s : ExtSimplex l) {c : Fin (l + 1) → ℝ} {b : ℝ}
    (h : mix s.1 c ≤ b) : ∃ i, c i ≤ b := by
  by_contra! hc
  have := mix_lt_mix s hc
  rw [mix_const] at this
  linarith

/-- If the mean is at least `b`, so is one of the values. -/
theorem exists_le_of_le_mix (s : ExtSimplex l) {c : Fin (l + 1) → ℝ} {b : ℝ}
    (h : b ≤ mix s.1 c) : ∃ i, b ≤ c i := by
  by_contra! hc
  have := mix_lt_mix s hc
  rw [mix_const] at this
  linarith

/-- Mixing with a common shift. -/
theorem mix_add_const (s : ExtSimplex l) (c : Fin (l + 1) → ℝ) (a : ℝ) :
    mix s.1 (fun i => c i + a) = mix s.1 c + a := by
  simp only [mix, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_weight, one_mul]

/-- The mean at a vertex is the value there. -/
theorem mix_vertex (j : Fin (l + 1)) (c : Fin (l + 1) → ℝ) :
    mix (ExtSimplex.vertex j).1 c = c j := by
  simp [mix, weight_vertex]

/-- Over the point the mean is the value. -/
theorem mix_zero (s : ExtSimplex 0) (c : Fin 1 → ℝ) : mix s.1 c = c 0 := by
  have hc : c = fun _ => c 0 := funext fun i => by rw [Fin.fin_one_eq_zero i]
  rw [hc, mix_const]

/-- The mean of two values is their affine combination at the weight of the second one. -/
theorem mix_two (s : ExtSimplex 1) (a b : ℝ) :
    mix s.1 ![a, b] = (1 - weight 1 s.1) * a + weight 1 s.1 * b := by
  have h := sum_weight s
  rw [Fin.sum_univ_two] at h
  rw [mix, Fin.sum_univ_two, ← eq_sub_of_add_eq h]
  simp

/-- Mixing commutes with the maps of faces. -/
theorem mix_map {f : Fin (m + 1) → Fin (l + 1)} (hf : Function.Injective f)
    (s : ExtSimplex m) (c : Fin (l + 1) → ℝ) :
    mix (ExtSimplex.map f s).1 c = mix s.1 fun i => c (f i) := by
  simp only [mix, weight, div_mul_eq_mul_div, ← Finset.sum_div]
  have h1 : weightTotal (ExtSimplex.map f s).1 = weightTotal s.1 := by
    simpa [weightTotal_eq] using sum_transition_map hf s fun _ => 1
  rw [h1, sum_transition_map hf s c]

/-- The intervals mixing those given at the vertices. -/
def mixIntervals {k : ℕ} (I : Fin (l + 1) → IntSimplex k 0) : IntSimplex k l where
  a j s := mix s.1 fun i => (I i).a j (ExtSimplex.vertex 0)
  b j s := mix s.1 fun i => (I i).b j (ExtSimplex.vertex 0)
  smooth_a j := ⟨fun x => mix x fun i => (I i).a j (ExtSimplex.vertex 0),
    contDiff_mix contDiff_id fun _ => contDiff_const, fun _ => rfl⟩
  smooth_b j := ⟨fun x => mix x fun i => (I i).b j (ExtSimplex.vertex 0),
    contDiff_mix contDiff_id fun _ => contDiff_const, fun _ => rfl⟩
  lt j s := mix_lt_mix s fun i => (I i).lt j _
  a_mono i j h _ := mix_mono _ fun v => (I v).a_mono i j h _
  b_mono i j h _ := mix_mono _ fun v => (I v).b_mono i j h _

/-- Over the point the mixed intervals are the given ones. -/
theorem mixIntervals_zero {k : ℕ} (I : Fin 1 → IntSimplex k 0) : mixIntervals I = I 0 := by
  refine IntSimplex.ext ?_ ?_ <;> funext j s <;>
    rw [Subsingleton.elim s (ExtSimplex.vertex 0)]
  · exact mix_zero _ fun i => (I i).a j (ExtSimplex.vertex 0)
  · exact mix_zero _ fun i => (I i).b j (ExtSimplex.vertex 0)

/-- Mixing intervals commutes with the maps of faces. -/
theorem mixIntervals_spatial {k : ℕ} {f : Fin (m + 1) → Fin (l + 1)} (hf : Function.Injective f)
    (I : Fin (l + 1) → IntSimplex k 0) :
    (mixIntervals I).spatial f = mixIntervals fun i => I (f i) := by
  refine IntSimplex.ext ?_ ?_ <;> funext j s
  · exact (IntSimplex.spatial_a f _ j s).trans
      (mix_map hf s fun i => (I i).a j (ExtSimplex.vertex 0))
  · exact (IntSimplex.spatial_b f _ j s).trans
      (mix_map hf s fun i => (I i).b j (ExtSimplex.vertex 0))

/-- Mixing intervals commutes with choosing some of them. -/
theorem mixIntervals_reindex {k k' : ℕ} (g : Fin (k' + 1) →o Fin (k + 1))
    (I : Fin (l + 1) → IntSimplex k 0) :
    (mixIntervals I).reindex g = mixIntervals fun i => (I i).reindex g :=
  IntSimplex.ext
    (funext fun j => funext fun s => by simp [mixIntervals, IntSimplex.reindex_a])
    (funext fun j => funext fun s => by simp [mixIntervals, IntSimplex.reindex_b])

end CobordismGeneral.Rotation

end
