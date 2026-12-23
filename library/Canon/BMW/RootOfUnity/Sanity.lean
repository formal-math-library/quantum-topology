/-
Tests of the parameters, the adjoint and the fusion graph of Wenzl's towers of types B, C and D.
-/
import Canon.BMW.RootOfUnity
import Canon.CategoryTheory.Monoidal.IteratedComul
import Canon.Lemmas.BMW.FusionAlcove
import Canon.Lemmas.BMW.FusionDimension
import Canon.Lemmas.BMW.MarkovModel.Trace
import Canon.Lemmas.BMW.MinusForm
import Canon.Lemmas.Supplements.BMW.FusionCategoryLabels
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.LinearAlgebra.SymplecticGroup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Tests for the tower at roots of unity

* The groups are of two series, and exist just when there is a nondegenerate form of the symmetry
  of the series: none symplectic of odd dimension; the loop tends to the signed dimension as
  `q → 1`; the parameters are `q²` for `O(3)`, `-q⁵` for `Sp(4)`; the value
  of a loop is the quantum dimension `q + 1 + q⁻¹` of the vector representation of `O(3)` and
  minus that of `Sp(4)`.
* The adjoint exists on every number of strands when `q` is on the unit circle, is unique, reverses
  products and conjugates scalars; it moves a crossing, the identity is no adjoint and for
  `q = 2` there is none.
* The alcove: for `O(m)` the list of Tuba and Wenzl and one hook that it lacks, for `Sp(m)` their
  lists; the weights whose pairing with the highest root is less than `ℓ` after adding `ρ`.
* The edges join the diagrams in the alcove that differ by a box, with one exception for `O(3)`.
  They have no direction, there are none for small `ℓ`, and the product with the determinant keeps
  them.  The neighbours of the columns are those of formula (6.1); the hook has one
  neighbour; for `O(3)` the products with spin one are the truncated ones.
* The list for `O(m)` has the row of `ℓ + 2 - m` boxes and the determinant and lacks their product,
  the hook.  No semisimple tensor category has this list as its labels.  In the category of the
  group at `exp (π i / ℓ)` the edges are the tensor products with the vector representation.  The
  labels with another diagram in place of the hook give the same graph.
* The quantum dimensions are an eigenvector of the graph for the value of a loop, up to its sign for
  `Sp(m)`.  The list for `O(m)` without the added hook has no such eigenvector.
* The levels: the first one, and on level `n` the vertices of `n`, `n - 2`, `n - 4`, … boxes; in a
  category with these labels they are the labels in the `n`-th tensor power.
-/

noncomputable section

namespace BWMAlgebra

namespace RootOfUnitySanity

open ClassicalGroup Supplements

open scoped ComplexConjugate Topology

/-- A group is orthogonal, of any dimension, or symplectic, of even dimension, and not both; the
dimension is part of it. -/
theorem classicalGroup_cases :
    (∀ t : ClassicalGroup,
        (∃ m, t = orthogonal m) ∨ ∃ k, t = symplectic (2 * k)) ∧
      (∀ a b, symplectic (2 * a) ≠ orthogonal b) ∧
      ∀ a b, symplectic (2 * a) = symplectic (2 * b) → a = b := by
  refine ⟨?_, fun a b => symplectic_ne_orthogonal, fun a b h => ?_⟩
  · rintro ⟨_ | _, m, he⟩
    · exact Or.inl ⟨m, rfl⟩
    · obtain ⟨k, rfl⟩ := even_iff_two_dvd.1 (he rfl)
      exact Or.inr ⟨k, rfl⟩
  · have h2 : 2 * a = 2 * b := congrArg dim h
    omega

/-- There is a label of a series and a dimension just when the group exists: a nondegenerate
form on `ℂ ^ m`, alternating for the symplectic series and symmetric for the orthogonal one. -/
theorem classicalGroup_exists_iff_form (b : Bool) (m : ℕ) :
    (∃ t : ClassicalGroup, t.isSymplectic = b ∧ t.dim = m) ↔
      ∃ J : Matrix (Fin m) (Fin m) ℂ,
        J.det ≠ 0 ∧ J.transpose = (if b then -1 else 1 : ℂ) • J := by
  constructor
  · rintro ⟨⟨_ | _, m, he⟩, rfl, rfl⟩
    · exact ⟨1, by simp, by simp⟩
    · obtain ⟨k, rfl⟩ := he rfl
      refine ⟨Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.J (Fin k) ℂ), ?_, ?_⟩
      · rw [Matrix.det_reindex_self]
        exact (Matrix.isUnit_det_J (Fin k) ℂ).ne_zero
      · rw [Matrix.transpose_reindex, Matrix.J_transpose]
        simp only [if_true, neg_smul, one_smul]
        rfl
  · rintro ⟨J, hdet, hJ⟩
    cases b
    · exact ⟨orthogonal m, rfl, rfl⟩
    · refine ⟨⟨true, m, fun _ => ?_⟩, rfl, rfl⟩
      by_contra hm
      have h1 := congrArg Matrix.det hJ
      rw [Matrix.det_transpose, Matrix.det_smul, Fintype.card_fin, if_pos rfl,
        (Nat.not_even_iff_odd.1 hm).neg_one_pow] at h1
      exact hdet (by linear_combination h1 / 2)

/-- `Sp(4)` and `O(3)` are labels; there is no symplectic label of dimension three. -/
theorem classicalGroup_no_symplectic_three :
    (∃ t : ClassicalGroup, t.isSymplectic = true ∧ t.dim = 4) ∧
      (∃ t : ClassicalGroup, t.isSymplectic = false ∧ t.dim = 3) ∧
      ¬ ∃ t : ClassicalGroup, t.isSymplectic = true ∧ t.dim = 3 := by
  refine ⟨⟨symplectic (2 * 2), rfl, rfl⟩, ⟨orthogonal 3, rfl, rfl⟩, ?_⟩
  rintro ⟨⟨b, m, he⟩, hb, hm⟩
  have h : Even 3 := hm ▸ he hb
  exact absurd h (by decide)

/-- The labels of the theorem, of dimension at least three, are `O(m)` for `m ≥ 3` and `Sp(2 k)`
for `k ≥ 2`: `O(3)` and `Sp(4)` are among them, `O(2)` and `Sp(2)` are not. -/
theorem classicalGroup_source_labels :
    (∀ t : ClassicalGroup, 3 ≤ t.dim ↔
      (∃ m, 3 ≤ m ∧ t = orthogonal m) ∨ ∃ k, 2 ≤ k ∧ t = symplectic (2 * k)) ∧
    3 ≤ (orthogonal 3).dim ∧ 3 ≤ (symplectic (2 * 2)).dim ∧
    ¬ 3 ≤ (orthogonal 2).dim ∧ ¬ 3 ≤ (symplectic (2 * 1)).dim := by
  refine ⟨?_, le_refl 3, by decide, by decide, by decide⟩
  intro t
  constructor
  · intro h
    rcases classicalGroup_cases.1 t with ⟨m, rfl⟩ | ⟨k, rfl⟩
    · exact Or.inl ⟨m, h, rfl⟩
    · refine Or.inr ⟨k, ?_, rfl⟩
      have : 3 ≤ 2 * k := h
      omega
  · rintro (⟨m, hm, rfl⟩ | ⟨k, hk, rfl⟩)
    · exact hm
    · show 3 ≤ 2 * k
      omega

/-- The flag marks the symplectic series: the parameter of a flagged group carries the sign, and
that of an unflagged one does not. -/
theorem parameter_isSymplectic (t : ClassicalGroup) (q : ℂˣ) :
    (t.isSymplectic = true → t.dim = 4 → t.parameter q = -q ^ 5) ∧
      (t.isSymplectic = false → t.dim = 3 → t.parameter q = q ^ 2) := by
  rcases t with ⟨b, m, he⟩
  constructor <;> rintro rfl rfl <;> rfl

/-- The parameters of `O(3)` and of `Sp(4)`. -/
theorem parameter_values (q : ℂˣ) :
    (orthogonal 3).parameter q = q ^ 2 ∧ (symplectic (2 * 2)).parameter q = -q ^ 5 ∧
      (orthogonal 3).parameter 1 = 1 ∧ (symplectic (2 * 2)).parameter 1 = -1 := by
  simp [parameter]

/-- The parameter of `O(m + 1)` is `q ^ m`, that of `Sp(2 m)` is `-q ^ (2 m + 1)`. -/
theorem parameter_succ (m : ℕ) (q : ℂˣ) :
    (orthogonal (m + 1)).parameter q = q ^ m ∧
      (symplectic (2 * m)).parameter q = -q ^ (2 * m + 1) :=
  ⟨rfl, rfl⟩

/-- The loop of `O(3)` is the quantum dimension of spin one, that of `Sp(4)` minus the quantum
dimension of the representation of dimension four. -/
theorem loopValue_parameter (q : ℂˣ) (hq : (q : ℂ) - (q : ℂ)⁻¹ ≠ 0) :
    loopValue (((orthogonal 3).parameter q : ℂˣ) : ℂ) q = (q : ℂ) + 1 + (q : ℂ)⁻¹ ∧
      loopValue (((symplectic (2 * 2)).parameter q : ℂˣ) : ℂ) q =
        -((q : ℂ) ^ 4 + (q : ℂ) ^ 2 + ((q : ℂ) ^ 2)⁻¹ + ((q : ℂ) ^ 4)⁻¹) := by
  have h0 : (q : ℂ) ≠ 0 := q.ne_zero
  constructor
  · rw [(parameter_values q).1, loopValue, Units.val_pow_eq_pow_val,
      show (q : ℂ) ^ 2 - ((q : ℂ) ^ 2)⁻¹ =
        ((q : ℂ) + (q : ℂ)⁻¹) * ((q : ℂ) - (q : ℂ)⁻¹) by ring,
      mul_div_cancel_right₀ _ hq]
    ring
  · rw [(parameter_values q).2.1, loopValue, Units.val_neg, Units.val_pow_eq_pow_val,
      show -(q : ℂ) ^ 5 - (-(q : ℂ) ^ 5)⁻¹ =
        -((q : ℂ) ^ 4 + (q : ℂ) ^ 2 + 1 + ((q : ℂ) ^ 2)⁻¹ + ((q : ℂ) ^ 4)⁻¹) *
          ((q : ℂ) - (q : ℂ)⁻¹) by field_simp; ring,
      mul_div_cancel_right₀ _ hq]
    ring

/-- The unit `1` is not isolated among the nonzero complex numbers, so that a limit there is a
claim about parameters near it. -/
theorem punctured_nhds_one_neBot : (𝓝[≠] (1 : ℂˣ)).NeBot := by
  refine ⟨fun hb => ?_⟩
  have h1 : IsOpen ({(1 : ℂˣ)} : Set ℂˣ) := (isOpen_singleton_iff_punctured_nhds (1 : ℂˣ)).2 hb
  have h2 := Units.isOpenEmbedding_val.isOpenMap _ h1
  rw [Set.image_singleton] at h2
  exact not_isOpen_singleton _ h2

/-- The value of a loop tends, as `q → 1`, to the signed dimension of the vector representation:
`m` for `O(m)` and `-m` for `Sp(m)`. -/
theorem tendsto_loopValue_parameter (t : ClassicalGroup) (ht : 1 ≤ t.dim) :
    Filter.Tendsto (fun q : ℂˣ => loopValue ((t.parameter q : ℂˣ) : ℂ) q) (𝓝[≠] 1)
      (𝓝 (if t.isSymplectic then -(t.dim : ℂ) else (t.dim : ℂ))) := by
  have key : ∀ n : ℕ, Filter.Tendsto
      (fun q : ℂˣ => ((q : ℂ) ^ n - ((q : ℂ) ^ n)⁻¹) / ((q : ℂ) - (q : ℂ)⁻¹))
      (𝓝[≠] 1) (𝓝 (n : ℂ)) := by
    intro n
    have hc : ContinuousAt (fun z : ℂ => (∑ i ∈ Finset.range n, (z ^ 2) ^ i) * z / z ^ n) 1 :=
      by fun_prop (disch := norm_num)
    have h1 := (hc.comp_of_eq (Units.continuous_val.continuousAt (x := (1 : ℂˣ)))
      Units.val_one).tendsto
    rw [Function.comp_apply, Units.val_one] at h1
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, div_one] at h1
    refine Filter.Tendsto.congr' ?_ (h1.mono_left nhdsWithin_le_nhds)
    have hopen : IsOpen {q : ℂˣ | (q : ℂ) ≠ -1} :=
      isOpen_ne.preimage Units.continuous_val
    have hneg : ∀ᶠ q : ℂˣ in 𝓝[≠] 1, (q : ℂ) ≠ -1 :=
      nhdsWithin_le_nhds (hopen.mem_nhds (by norm_num))
    filter_upwards [hneg, self_mem_nhdsWithin] with q hq hq1
    have h0 : (q : ℂ) ≠ 0 := q.ne_zero
    have hsq : (q : ℂ) ^ 2 - 1 ≠ 0 := by
      intro h
      rcases mul_eq_zero.1 (show ((q : ℂ) - 1) * ((q : ℂ) + 1) = 0 by linear_combination h)
        with h | h
      · exact hq1 (Units.ext (sub_eq_zero.1 h))
      · exact hq (eq_neg_of_add_eq_zero_left h)
    have hsum := geom_sum_mul ((q : ℂ) ^ 2) n
    have hpow : (((q : ℂ) ^ 2) ^ n) = (q : ℂ) ^ n * (q : ℂ) ^ n := by ring
    rw [hpow] at hsum
    simp only [Function.comp_apply]
    field_simp
    linear_combination hsum
  rcases classicalGroup_cases.1 t with ⟨m, rfl⟩ | ⟨k, rfl⟩
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le ht
    have h := (key n).add_const 1
    convert h using 2 with q
    · simp [loopValue, parameter, Units.val_pow_eq_pow_val]
    · simp [orthogonal, add_comm]
  · have h := ((key (2 * k + 1)).neg).add_const 1
    convert h using 2 with q
    · simp only [loopValue, parameter, Units.val_neg, Units.val_pow_eq_pow_val,
        inv_neg]
      ring
    · simp [symplectic]

/-- On the unit circle the parameters of both series lie on it, and the adjoint exists on every
number of strands. -/
theorem exists_isUnitaryAdjoint (t : ClassicalGroup) (q : ℂˣ)
    (hqc : conj (q : ℂ) = (q : ℂ)⁻¹) (hq : (q : ℂ) - (q : ℂ)⁻¹ ≠ 0) (n : ℕ) :
    ∃ st, IsUnitaryAdjoint (t.parameter q) q n st := by
  have hr : conj ((t.parameter q : ℂˣ) : ℂ) = ((t.parameter q : ℂˣ) : ℂ)⁻¹ := by
    rcases t with ⟨_ | _, m⟩ <;>
      simp [parameter, Units.val_pow_eq_pow_val, map_pow, hqc, inv_pow, inv_neg]
  exact ⟨adjointMap hr hqc hq n, fun c a b => by rw [adjointMap_add, adjointMap_smul],
    adjointMap_mul hr hqc hq, adjointMap_adjointMap hr hqc hq, adjointMap_g hr hqc hq,
    adjointMap_e hr hqc hq⟩

variable {r q : ℂˣ} {n : ℕ}
  {st : BWMAlgebra ℂ r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) n →
    BWMAlgebra ℂ r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) n}

/-- The adjoint is additive and conjugates scalars. -/
theorem apply_add_and_smul (h : IsUnitaryAdjoint r q n st) :
    (∀ a b, st (a + b) = st a + st b) ∧ ∀ (c : ℂ) a, st (c • a) = conj c • st a := by
  have hadd : ∀ a b, st (a + b) = st a + st b := fun a b => by simpa using h.map_add_smul 1 a b
  refine ⟨hadd, fun c a => ?_⟩
  have h0 : st 0 = 0 := by simpa using hadd 0 0
  simpa [h0] using h.map_add_smul c 0 a

/-- The adjoint of `1` is `1`, of a scalar its conjugate. -/
theorem apply_algebraMap (h : IsUnitaryAdjoint r q n st) (c : ℂ) :
    st (algebraMap ℂ _ c) = algebraMap ℂ _ (conj c) := by
  have h1 : st 1 = 1 := by
    have h2 := h.map_mul (st 1) 1
    rw [mul_one, h.involutive, mul_one] at h2
    exact h2.symm
  rw [Algebra.algebraMap_eq_smul_one, (apply_add_and_smul h).2, h1, Algebra.algebraMap_eq_smul_one]

/-- The adjoint inverts a crossing followed by a cup over a cap, in the reverse order. -/
theorem apply_mul (h : IsUnitaryAdjoint r q n st) (i j : Fin (n - 1)) :
    st ((g r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) i :
          BWMAlgebra ℂ r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) n) *
        e r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) j) =
      e r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) j *
        ((g r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) i)⁻¹ :
          (BWMAlgebra ℂ r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) n)ˣ) := by
  rw [h.map_mul, h.map_e, h.map_g]

/-- There is at most one adjoint. -/
theorem isUnitaryAdjoint_unique (h : IsUnitaryAdjoint r q n st) {st'}
    (h' : IsUnitaryAdjoint r q n st') : st = st' := by
  funext x
  induction x using induction r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) with
  | halg c => rw [apply_algebraMap h, apply_algebraMap h']
  | hg i => rw [h.map_g, h'.map_g]
  | hginv i => rw [← h.map_g, h.involutive, h.map_g, ← h'.map_g, h'.involutive]
  | he i => rw [h.map_e, h'.map_e]
  | hadd x y hx hy => rw [(apply_add_and_smul h).1, (apply_add_and_smul h').1, hx, hy]
  | hmul x y hx hy => rw [h.map_mul, h'.map_mul, hx, hy]

/-- The character with `g ↦ q` and `e ↦ 0`. -/
noncomputable def crossingChar (r q : ℂˣ) (n : ℕ) :
    BWMAlgebra ℂ r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) n →ₐ[ℂ] ℂ :=
  heckeChar r _ _ q (by rw [Units.val_inv_eq_inv_val]; ring) n

/-- On two strands the adjoint moves the crossing when `q ≠ q⁻¹`. -/
theorem adjoint_g_ne {st : BWMAlgebra ℂ r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) 2 →
      BWMAlgebra ℂ r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) 2}
    (h : IsUnitaryAdjoint r q 2 st) (hq : (q : ℂ) - (q : ℂ)⁻¹ ≠ 0) (i : Fin (2 - 1)) :
    st (g r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) i :
        BWMAlgebra ℂ r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) 2) ≠
      (g r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) i :
        BWMAlgebra ℂ r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) 2) := by
  rw [h.map_g]
  intro hg
  have h1 := congrArg (crossingChar r q 2) hg
  rw [crossingChar, map_units_inv, heckeChar_g] at h1
  exact hq (sub_eq_zero.2 h1.symm)

/-- The adjoint of `g e` is `r e`: it reverses products and inverts the crossing. -/
theorem adjoint_g_mul_e (h : IsUnitaryAdjoint r q n st) (i : Fin (n - 1)) :
    st ((g r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) i :
          BWMAlgebra ℂ r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) n) *
        e r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) i) =
      (r : ℂ) • e r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) i := by
  rw [h.map_mul, h.map_g, h.map_e, Units.mul_inv_eq_iff_eq_mul, smul_mul_assoc,
    (relations r _ _).e_mul_g, smul_smul, Units.mul_inv, one_smul]

/-- On two strands there is an adjoint only for a parameter on the unit circle. -/
theorem conj_eq_inv_of_adjoint {st : BWMAlgebra ℂ r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) 2 →
      BWMAlgebra ℂ r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) 2}
    (h : IsUnitaryAdjoint r q 2 st) (hq : (q : ℂ) - (q : ℂ)⁻¹ ≠ 0)
    (hd : loopValue (r : ℂ) q ≠ 0) : conj ((r : ℂ)⁻¹) = (r : ℂ) := by
  have h1 := adjoint_g_mul_e h ⟨0, by norm_num⟩
  rw [(relations r _ _).g_mul_e, (apply_add_and_smul h).2, h.map_e] at h1
  have h2 := congrArg (loopChar r _ _ (inv_sub_eq_mul_loopValue hq)) h1
  rw [map_smul, map_smul, loopChar_e, smul_eq_mul, smul_eq_mul, Units.val_inv_eq_inv_val] at h2
  exact mul_right_cancel₀ hd h2

/-- For `O(3)` at `q = 2` there is no adjoint. -/
theorem not_isUnitaryAdjoint_two (st) :
    ¬ IsUnitaryAdjoint ((orthogonal 3).parameter (Units.mk0 2 two_ne_zero))
      (Units.mk0 2 two_ne_zero) 2 st := by
  intro h
  have hr : ((((orthogonal 3).parameter (Units.mk0 2 two_ne_zero)) : ℂˣ) : ℂ) = 4 := by
    simp [parameter]; norm_num
  have h1 := conj_eq_inv_of_adjoint h (by norm_num [Units.val_mk0])
    (by rw [hr, Units.val_mk0]; norm_num [loopValue])
  rw [hr, map_inv₀, map_ofNat] at h1
  norm_num at h1

/-- The identity of the scalars is no adjoint. -/
theorem not_isUnitaryAdjoint_id (r q : ℂˣ) : ¬ IsUnitaryAdjoint r q 1 id := by
  intro h
  let φ : BWMAlgebra ℂ r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) 1 →ₐ[ℂ] ℂ :=
    RingQuot.liftAlgHom ℂ ⟨FreeAlgebra.lift ℂ fun _ => 0, fun x y hxy => by
      unfold Rel at hxy
      exact absurd hxy (by simp [IsEmpty.exists_iff])⟩
  have h1 := congrArg φ (apply_algebraMap h Complex.I)
  simp only [id_eq, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply,
    Complex.conj_I] at h1
  exact absurd (congrArg Complex.im h1) (by norm_num)

section Graph

open TubaWenzl YoungDiagram

variable {t : ClassicalGroup} {m k ℓ : ℕ} {lam mu lam' mu' : YoungDiagram}

/-- For `O(m)` the diagrams in the alcove are those with at most `m` boxes in the first two columns
and at most `ℓ + 2 - m` in the first two rows, the list of Tuba and Wenzl, and one hook that this
list lacks, with `ℓ + 2 - m` boxes in the first row and `m - 1` in the first column. -/
theorem isAlcoveDiagram_orthogonal_iff (hm : 3 ≤ m) (hl : m ≤ ℓ) :
    IsAlcoveDiagram (orthogonal m) ℓ lam ↔
      lam = hookShape (ℓ + 1 - m) (m - 2) ∨ lam ∈ orthogonalLabels m (ℓ + 2 - m) :=
  isAlcoveDiagram_orthogonal_iff_mem hm hl

/-- For `Sp(2 k)` they are the symplectic list of Tuba and Wenzl for even `ℓ`, and the transposed
ortho-symplectic list for odd `ℓ`. -/
theorem isAlcoveDiagram_symplectic_iff (hl : 2 * k + 2 < ℓ) :
    IsAlcoveDiagram (symplectic (2 * k)) ℓ lam ↔
      if Even ℓ then lam ∈ symplecticLabels k (ℓ / 2 - k - 1)
      else lam.transpose ∈ orthoSymplecticLabels (ℓ - 2 * k) k := by
  split_ifs with he
  · refine and_congr (by omega) ?_
    rw [if_pos he]
    obtain ⟨j, rfl⟩ := he
    omega
  · rw [orthoSymplecticLabels, Set.mem_ofPred_eq, colLen_transpose, colLen_transpose,
      rowLen_transpose, and_comm]
    refine and_congr (by omega) ?_
    rw [if_neg he]
    omega

/-- For a diagram with at most half as many rows as the vector representation has dimensions the
rows are the weight `μ`.  With the half sum `ρ` of the positive roots, whose first two entries are
`m / 2 - 1` and `m / 2 - 2` for `so(m)` and `k` and `k - 1` for `sp(2 k)`, the diagram is in the
alcove just when the pairing of `μ + ρ` with the root `ε₁ + ε₂`, or with `2 ε₁` for `Sp(2 k)` and
even `ℓ`, is less than `ℓ`. -/
theorem isAlcoveDiagram_iff_pairing :
    (2 * lam.colLen 0 ≤ m → (IsAlcoveDiagram (orthogonal m) ℓ lam ↔
      ((lam.rowLen 0 : ℚ) + (m / 2 - 1)) + ((lam.rowLen 1 : ℚ) + (m / 2 - 2)) < ℓ)) ∧
    (lam.colLen 0 ≤ k → (IsAlcoveDiagram (symplectic (2 * k)) ℓ lam ↔
      if Even ℓ then 2 * ((lam.rowLen 0 : ℚ) + k) < ℓ
      else ((lam.rowLen 0 : ℚ) + k) + ((lam.rowLen 1 : ℚ) + (k - 1)) < ℓ)) := by
  constructor
  · intro h
    have h1 := lam.colLen_anti 0 1 (Nat.zero_le _)
    have hr : ∀ i, restrictedRow m lam i = lam.rowLen i := fun i => by
      rw [restrictedRow]
      split_ifs with hi
      · rfl
      · refine (Nat.eq_zero_of_not_pos fun h0 => hi ?_).symm
        have : i < lam.colLen 0 := mem_iff_lt_colLen.1 (mem_iff_lt_rowLen.2 h0)
        omega
    rw [show IsAlcoveDiagram (orthogonal m) ℓ lam ↔ lam.colLen 0 + lam.colLen 1 ≤ m ∧
      restrictedRow m lam 0 + restrictedRow m lam 1 + m < ℓ + 3 from Iff.rfl, hr, hr,
      and_iff_right (by omega), ← Nat.cast_lt (α := ℚ)]
    push_cast
    constructor <;> intro h <;> linarith
  · intro h
    rw [show IsAlcoveDiagram (symplectic (2 * k)) ℓ lam ↔ 2 * lam.colLen 0 ≤ 2 * k ∧
      if Even ℓ then 2 * lam.rowLen 0 + 2 * k < ℓ else lam.rowLen 0 + lam.rowLen 1 + 2 * k ≤ ℓ
      from Iff.rfl, and_iff_right (by omega)]
    split_ifs
    · rw [← Nat.cast_lt (α := ℚ)]
      push_cast
      constructor <;> intro h <;> linarith
    · rw [← Nat.lt_add_one_iff, ← Nat.cast_lt (α := ℚ)]
      push_cast
      constructor <;> intro h <;> linarith

/-- The edges join the diagrams with weights in the alcove that differ by a box, except for the two
diagrams of `O(3)` of the largest spin, `ℓ - 1`, which are products of each other with the
determinant. -/
theorem fusionAdj_iff_isAlcoveDiagram : FusionAdj t ℓ lam mu ↔
    IsAlcoveDiagram t ℓ lam ∧ IsAlcoveDiagram t ℓ mu ∧ Adjacent lam mu ∧
      ¬(t = orthogonal 3 ∧ restrictedRow 3 lam 0 = ℓ - 1 ∧ restrictedRow 3 mu 0 = ℓ - 1) :=
  fusionAdj_iff_alcove

/-- The product with the determinant keeps the edges of `O(m)`. -/
theorem fusionAdj_of_isDetProduct (h : IsDetProduct m lam lam') (h' : IsDetProduct m mu mu')
    (ha : FusionAdj (orthogonal m) ℓ lam mu) : FusionAdj (orthogonal m) ℓ lam' mu' := by
  rw [fusionAdj_iff_alcove] at ha ⊢
  refine ⟨h.isAlcoveDiagram ha.1, h'.isAlcoveDiagram ha.2.1, h.adjacent h' ha.2.2.1, ?_⟩
  rintro ⟨h3, h1, h2⟩
  obtain rfl := orthogonal_inj.1 h3
  exact ha.2.2.2 ⟨rfl, (h.restrictedRow_eq 0).trans h1, (h'.restrictedRow_eq 0).trans h2⟩

/-- The edges have no direction. -/
theorem fusionAdj_comm (h : FusionAdj t ℓ lam mu) : FusionAdj t ℓ mu lam := by
  rw [fusionAdj_iff_alcove] at h ⊢
  exact ⟨h.2.1, h.1, h.2.2.1.symm, fun h' => h.2.2.2 ⟨h'.1, h'.2.2, h'.2.1⟩⟩

/-- A diagram in another one has shorter rows and columns. -/
theorem lengths_le (h : lam ≤ mu) (i : ℕ) :
    lam.colLen i ≤ mu.colLen i ∧ lam.rowLen i ≤ mu.rowLen i :=
  ⟨le_of_forall_lt fun _ hj => mem_iff_lt_colLen.1 (h (mem_iff_lt_colLen.2 hj)),
    le_of_forall_lt fun _ hj => mem_iff_lt_rowLen.1 (h (mem_iff_lt_rowLen.2 hj))⟩

/-- A diagram in the alcove that is not empty is joined to one with a box less. -/
theorem exists_fusionAdj_le (hm : 3 ≤ t.dim) (hl : t.dim + 2 < ℓ) (h : IsAlcoveDiagram t ℓ lam)
    (h0 : lam.card ≠ 0) : ∃ nu, FusionAdj t ℓ lam nu ∧ nu ≤ lam := by
  obtain ⟨nu, hle, hcard⟩ := exists_lower_adjacent h0
  obtain ⟨hc0, hr0⟩ := lengths_le hle 0
  obtain ⟨hc1, hr1⟩ := lengths_le hle 1
  rcases classicalGroup_cases.1 t with ⟨m, rfl⟩ | ⟨k, rfl⟩
  · replace hm : 3 ≤ m := hm
    replace hl : m + 2 < ℓ := hl
    rcases (isAlcoveDiagram_orthogonal_iff hm (by omega)).1 h with rfl | hlam
    · have hb : hookShape (ℓ - m) (m - 2) ∈ orthogonalLabels m (ℓ + 2 - m) :=
        hookShape_mem_orthogonalLabels.2 (by omega)
      exact ⟨_, fusionAdj_iff_alcove.2 ⟨h, (isAlcoveDiagram_orthogonal_iff hm (by omega)).2
        (Or.inr hb), (adjacent_hook_iff hm (by omega) hb).2 rfl⟩,
        hookShape_le_hookShape (by omega) le_rfl⟩
    · have hnu : nu ∈ orthogonalLabels m (ℓ + 2 - m) :=
        ⟨(Nat.add_le_add hc0 hc1).trans hlam.1, (Nat.add_le_add hr0 hr1).trans hlam.2⟩
      refine ⟨nu, fusionAdj_iff_alcove.2 ⟨h, (isAlcoveDiagram_orthogonal_iff hm (by omega)).2
        (Or.inr hnu), Or.inr ⟨hle, hcard⟩, ?_⟩, hle⟩
      rintro ⟨h3, h1, h2⟩
      obtain rfl := orthogonal_inj.1 h3
      rw [eq_of_restrictedRow_eq_top hlam hnu (by omega) h1 h2] at hcard
      omega
  · refine ⟨nu, fusionAdj_iff_alcove.2 ⟨h, ?_, Or.inr ⟨hle, hcard⟩,
      fun h' => symplectic_ne_orthogonal h'.1⟩, hle⟩
    obtain ⟨h4, h5⟩ := h
    refine ⟨by omega, ?_⟩
    split_ifs with he
    · rw [if_pos he] at h5
      omega
    · rw [if_neg he] at h5
      omega

/-- The empty diagram is joined to the box alone. -/
theorem fusionAdj_bot_iff (hm : 3 ≤ t.dim) (hl : t.dim + 2 < ℓ) :
    FusionAdj t ℓ ⊥ mu ↔ mu = ofRowLens [1] (by decide) := by
  refine ⟨fun h => (oneBox_bot_iff _).1 (fusionAdj_iff_alcove.1 h).2.2.1, ?_⟩
  rintro rfl
  rw [← hookShape_zero_zero]
  have hbox : IsAlcoveDiagram t ℓ (hookShape 0 0) := by
    rcases classicalGroup_cases.1 t with ⟨m, rfl⟩ | ⟨k, rfl⟩
    · replace hm : 3 ≤ m := hm
      replace hl : m + 2 < ℓ := hl
      exact (isAlcoveDiagram_orthogonal_iff hm (by omega)).2
        (Or.inr (hookShape_mem_orthogonalLabels.2 (by omega)))
    · replace hm : 3 ≤ 2 * k := hm
      replace hl : 2 * k + 2 < ℓ := hl
      refine ⟨by rw [colLen_zero_hookShape]; omega, ?_⟩
      rw [rowLen_zero_hookShape, rowLen_one_hookShape]
      split_ifs <;> omega
  obtain ⟨nu, h, hle⟩ := exists_fusionAdj_le hm hl hbox (by rw [card_hookShape]; omega)
  have hcard : nu.card = 0 := by
    have := card_le_card_of_le hle
    have := card_hookShape 0 0
    rcases (fusionAdj_iff_alcove.1 h).2.2.1 with h' | h' <;> omega
  obtain rfl : nu = ⊥ := YoungDiagram.ext (Finset.card_eq_zero.1 hcard)
  exact fusionAdj_comm h

/-- The vertices of the graph are the diagrams in the alcove. -/
theorem exists_fusionAdj_iff (hm : 3 ≤ t.dim) (hl : t.dim + 2 < ℓ) :
    (∃ mu, FusionAdj t ℓ lam mu) ↔ IsAlcoveDiagram t ℓ lam := by
  refine ⟨fun ⟨mu, h⟩ => (fusionAdj_iff_alcove.1 h).1, fun h => ?_⟩
  by_cases h0 : lam.card = 0
  · obtain rfl : lam = ⊥ := YoungDiagram.ext (Finset.card_eq_zero.1 h0)
    exact ⟨_, (fusionAdj_bot_iff hm hl).2 rfl⟩
  · obtain ⟨nu, hnu, -⟩ := exists_fusionAdj_le hm hl h h0
    exact ⟨nu, hnu⟩

/-- For small `ℓ` there are no edges: for `O(m)` with `ℓ + 1 < m` and for `Sp(2 k)` with
`ℓ ≤ 2 k`. -/
theorem not_fusionAdj_of_le (hm : 2 ≤ m) :
    (ℓ + 1 < m → ¬ FusionAdj (orthogonal m) ℓ lam mu) ∧
      (ℓ ≤ 2 * k → ¬ FusionAdj (symplectic (2 * k)) ℓ lam mu) := by
  refine ⟨fun hl h => ?_, fun hl h => ?_⟩ <;> rw [fusionAdj_iff_alcove] at h
  · have key : ∀ x, IsAlcoveDiagram (orthogonal m) ℓ x → x = ⊥ ∨
        x.colLen 0 = m ∧ ∀ j, x.colLen (j + 1) = 0 := fun x ⟨h1, h2⟩ => by
      have h3 : ¬ 0 < min (x.colLen 0) (m - x.colLen 0) := fun h3 => by
        rw [restrictedRow, if_pos h3] at h2
        have : 0 < x.rowLen 0 := mem_iff_lt_rowLen.1 (mem_iff_lt_colLen.2 (by omega))
        omega
      rcases Nat.eq_zero_or_pos (x.colLen 0) with h0 | h0
      · refine Or.inl (YoungDiagram.ext (Finset.ext fun ⟨i, j⟩ => ?_))
        have := x.colLen_anti 0 j (Nat.zero_le _)
        rw [mem_cells, mem_iff_lt_colLen]
        exact iff_of_false (by omega) (by simp)
      · refine Or.inr ⟨by omega, fun j => ?_⟩
        have := x.colLen_anti 1 (j + 1) (by omega)
        omega
    have card : ∀ x : YoungDiagram, x.colLen 0 = m → 2 ≤ x.card := fun x hx => by
      have := fst_lt_card_of_mem (mem_iff_lt_colLen.2 (by omega : m - 1 < x.colLen 0))
      omega
    have hb : (⊥ : YoungDiagram).card = 0 := rfl
    rcases key _ h.1 with rfl | ⟨h1, h2⟩ <;> rcases key _ h.2.1 with rfl | ⟨h3, h4⟩
    · rcases h.2.2.1 with h' | h' <;> omega
    · have := card _ h3
      rcases h.2.2.1 with h' | h' <;> omega
    · have := card _ h1
      rcases h.2.2.1 with h' | h' <;> omega
    · obtain rfl : lam = mu := YoungDiagram.ext (Finset.ext fun ⟨i, j⟩ => by
        rw [mem_cells, mem_cells, mem_iff_lt_colLen, mem_iff_lt_colLen]
        rcases j with _ | j
        · rw [h1, h3]
        · rw [h2, h4])
      rcases h.2.2.1 with h' | h' <;> omega
  · obtain ⟨⟨-, h⟩, -⟩ := h
    split_ifs at h with he
    · omega
    · have : ℓ ≠ 2 * k := fun h' => he (h' ▸ even_two_mul k)
      omega

/-- For `O(3)` the diagrams `[s + 1]` and `[s + 1, 1]` stand for the spin `s + 1` and its product
with the determinant.  They are joined for all spins below the largest one, `ℓ - 1`: the product of
the spin `s + 1` with spin one contains this spin again just for these. -/
theorem fusionAdj_orthogonal_three (s : ℕ) :
    FusionAdj (orthogonal 3) ℓ (hookShape s 0) (hookShape s 1) ↔ s + 2 < ℓ := by
  have hr : ∀ b ≤ 1, restrictedRow 3 (hookShape s b) 0 = s + 1 ∧
      restrictedRow 3 (hookShape s b) 1 = 0 := fun b hb => by
    rw [restrictedRow, restrictedRow, colLen_zero_hookShape, rowLen_zero_hookShape,
      if_pos (by omega), if_neg (by omega)]
    exact ⟨rfl, rfl⟩
  have ha : ∀ b ≤ 1, IsAlcoveDiagram (orthogonal 3) ℓ (hookShape s b) ↔ s + 1 < ℓ := fun b hb => by
    show (hookShape s b).colLen 0 + (hookShape s b).colLen 1 ≤ 3 ∧ _ ↔ _
    rw [(hr b hb).1, (hr b hb).2, colLen_zero_hookShape, colLen_one_hookShape]
    omega
  rw [fusionAdj_iff_alcove, ha 0 (by decide), ha 1 le_rfl, (hr 0 (by decide)).1, (hr 1 le_rfl).1,
    and_iff_right (adjacent_hookShape_below s 0), and_iff_right rfl]
  omega

/-- For `O(m)` the edges between two diagrams of the list of Tuba and Wenzl are their rule of one
box more or less. -/
theorem fusionAdj_orthogonal_iff_adjacent (hm : 3 ≤ m) (hl : m < ℓ)
    (h1 : lam ∈ orthogonalLabels m (ℓ + 2 - m)) (h2 : mu ∈ orthogonalLabels m (ℓ + 2 - m)) :
    FusionAdj (orthogonal m) ℓ lam mu ↔ Adjacent lam mu := by
  have hsub := orthogonalLabels_subset_completedLabels m (ℓ + 2 - m)
  rw [fusionAdj_orthogonal_iff hm hl, hookSwap_eq_self hm h1, hookSwap_eq_self hm h2]
  exact ⟨fun h => h.2.2, fun h => ⟨hsub h1, hsub h2, h⟩⟩

/-- The hook that the list lacks stands for the product of the object of the row of `ℓ + 2 - m`
boxes with the determinant.  It has one neighbour: the hook with a box less in the first row. -/
theorem fusionAdj_hook_iff (hm : 3 ≤ m) (hl : m < ℓ) :
    FusionAdj (orthogonal m) ℓ (hookShape (ℓ + 1 - m) (m - 2)) mu ↔
      mu = hookShape (ℓ - m) (m - 2) := by
  have hb : hookShape (ℓ - m) (m - 2) ∈ orthogonalLabels m (ℓ + 2 - m) :=
    hookShape_mem_orthogonalLabels.2 (by omega)
  rw [fusionAdj_iff_alcove]
  constructor
  · rintro ⟨-, h, h'⟩
    rcases (isAlcoveDiagram_orthogonal_iff hm hl.le).1 h with rfl | h
    · rcases h'.1 with ⟨-, h'⟩ | ⟨-, h'⟩ <;> omega
    · exact (adjacent_hook_iff hm hl h).1 h'
  · rintro rfl
    exact ⟨(isAlcoveDiagram_orthogonal_iff hm hl.le).2 (Or.inl rfl),
      (isAlcoveDiagram_orthogonal_iff hm hl.le).2 (Or.inr hb), (adjacent_hook_iff hm hl hb).2 rfl⟩

/-- The neighbours of the column of `k + 2` boxes for `O(m)`, formula (6.1) of Tuba and Wenzl: three
for `k + 2 < m`, and for the determinant `k + 2 = m` the column of `m - 1` boxes alone. -/
theorem fusionAdj_orthogonal_column (hm : 3 ≤ m) (hl : m < ℓ) (hk : k + 2 ≤ m) :
    FusionAdj (orthogonal m) ℓ (hookShape 0 (k + 1)) mu ↔
      k + 2 < m ∧ (mu = hookShape 0 (k + 2) ∨ mu = hookShape 1 (k + 1)) ∨ mu = hookShape 0 k := by
  have hc : hookShape 0 (k + 1) ∈ orthogonalLabels m (ℓ + 2 - m) :=
    hookShape_mem_orthogonalLabels.2 (by omega)
  constructor
  · intro h
    obtain ⟨-, hmu, h, -⟩ := fusionAdj_iff_alcove.1 h
    have hmu' : ∀ {a b}, mu = hookShape a b → a ≤ 1 → b + 1 + min a 1 ≤ m := fun {a b} e ha => by
      have := hmu.1
      rwa [e, colLen_zero_hookShape, colLen_one_hookShape] at this
    rcases adjacent_hookShape_cases h with rfl | rfl | h | ⟨-, rfl⟩ | h | h
    · have := hmu' rfl le_rfl
      exact Or.inl ⟨by omega, Or.inr rfl⟩
    · have := hmu' rfl (Nat.zero_le _)
      exact Or.inl ⟨by omega, Or.inl rfl⟩
    · omega
    · exact Or.inr rfl
    · omega
    · omega
  · rintro (⟨hk, rfl | rfl⟩ | rfl)
    · exact (fusionAdj_orthogonal_iff_adjacent hm hl hc
        (hookShape_mem_orthogonalLabels.2 (by omega))).2 (adjacent_hookShape_below _ _)
    · exact (fusionAdj_orthogonal_iff_adjacent hm hl hc
        (hookShape_mem_orthogonalLabels.2 (by omega))).2 (adjacent_hookShape_right _ _)
    · exact (fusionAdj_orthogonal_iff_adjacent hm hl hc
        (hookShape_mem_orthogonalLabels.2 (by omega))).2 (adjacent_hookShape_below _ _).symm

/-- The neighbours of the column of `k + 2` boxes for `Sp(2 N)`, formula (6.1) of Tuba and Wenzl:
for `k + 2 = N` the column of `N + 1` boxes is missing. -/
theorem fusionAdj_symplectic_column {N : ℕ} (hl : 2 * N + 4 < ℓ) (hk : k + 2 ≤ N) :
    FusionAdj (symplectic (2 * N)) ℓ (hookShape 0 (k + 1)) mu ↔
      k + 2 < N ∧ mu = hookShape 0 (k + 2) ∨ mu = hookShape 1 (k + 1) ∨ mu = hookShape 0 k := by
  have mem : ∀ a b, a ≤ 1 → (IsAlcoveDiagram (symplectic (2 * N)) ℓ (hookShape a b) ↔ b < N) :=
    fun a b ha => by
      show 2 * (hookShape a b).colLen 0 ≤ 2 * N ∧ (if Even ℓ then _ else _) ↔ _
      rw [colLen_zero_hookShape, rowLen_zero_hookShape, rowLen_one_hookShape]
      split_ifs <;> omega
  have hne : ∀ {x y}, ¬ (symplectic (2 * N) = orthogonal 3 ∧ restrictedRow 3 x 0 = ℓ - 1 ∧
      restrictedRow 3 y 0 = ℓ - 1) := fun h => symplectic_ne_orthogonal h.1
  rw [fusionAdj_iff_alcove]
  constructor
  · rintro ⟨-, hmu, h, -⟩
    rcases adjacent_hookShape_cases h with rfl | rfl | h | ⟨-, rfl⟩ | h | h
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl ⟨(mem _ _ (Nat.zero_le _)).1 hmu, rfl⟩
    · omega
    · exact Or.inr (Or.inr rfl)
    · omega
    · omega
  · have h0 := (mem 0 (k + 1) (Nat.zero_le _)).2 (by omega)
    rintro (⟨hk, rfl⟩ | rfl | rfl)
    · exact ⟨h0, (mem _ _ (by omega)).2 (by omega), adjacent_hookShape_below _ _, hne⟩
    · exact ⟨h0, (mem _ _ (by omega)).2 (by omega), adjacent_hookShape_right _ _, hne⟩
    · exact ⟨h0, (mem _ _ (by omega)).2 (by omega), (adjacent_hookShape_below _ _).symm, hne⟩

/-- The first level is the box. -/
theorem fusionLevel_one (hm : 3 ≤ t.dim) (hl : t.dim + 2 < ℓ) :
    fusionLevel t ℓ 1 = {ofRowLens [1] (by decide)} := by
  ext mu
  simp only [fusionLevel, Set.mem_singleton_iff, Set.mem_ofPred_eq, exists_eq_left,
    fusionAdj_bot_iff hm hl]

/-- A diagram of level `n` has at most `n` boxes and the parity of `n`. -/
theorem card_of_mem_fusionLevel (t : ClassicalGroup) (ℓ : ℕ) :
    ∀ (n : ℕ), ∀ mu ∈ fusionLevel t ℓ n, mu.card ≤ n ∧ Even (n + mu.card)
  | 0, mu, h => by
    obtain rfl : mu = ⊥ := h
    simp
  | n + 1, mu, ⟨lam, hlam, hadj⟩ => by
    obtain ⟨h1, h2⟩ := card_of_mem_fusionLevel t ℓ n lam hlam
    rw [Nat.even_iff] at h2 ⊢
    rcases (fusionAdj_iff_alcove.1 hadj).2.2.1 with ⟨-, hs⟩ | ⟨-, hs⟩ <;> omega

/-- Level `n` has the diagrams in the alcove of `n`, `n - 2`, `n - 4`, … boxes, so that all of them
are reached from the empty diagram. -/
theorem mem_fusionLevel_iff (hm : 3 ≤ t.dim) (hl : t.dim + 2 < ℓ) (n : ℕ) :
    lam ∈ fusionLevel t ℓ n ↔ IsAlcoveDiagram t ℓ lam ∧ lam.card ≤ n ∧ Even (n + lam.card) := by
  have base : ∀ (k : ℕ) (mu : YoungDiagram), mu.card = k → IsAlcoveDiagram t ℓ mu →
      mu ∈ fusionLevel t ℓ k := by
    intro k
    induction k with
    | zero => exact fun mu hk _ => YoungDiagram.ext (Finset.card_eq_zero.1 hk)
    | succ k ih =>
      intro mu hk h
      obtain ⟨nu, hnu, hle⟩ := exists_fusionAdj_le hm hl h (by omega)
      have := card_le_card_of_le hle
      obtain ⟨-, h1, h2, -⟩ := fusionAdj_iff_alcove.1 hnu
      exact ⟨nu, ih nu (by rcases h2 with h' | h' <;> omega) h1, fusionAdj_comm hnu⟩
  constructor
  · refine fun h => ⟨?_, card_of_mem_fusionLevel t ℓ n lam h⟩
    cases n with
    | zero =>
      obtain rfl : lam = ⊥ := h
      exact (exists_fusionAdj_iff hm hl).1 ⟨_, (fusionAdj_bot_iff hm hl).2 rfl⟩
    | succ n => exact (fusionAdj_iff_alcove.1 h.choose_spec.2).2.1
  · rintro ⟨h, hn, he⟩
    obtain ⟨nu, hnu⟩ := (exists_fusionAdj_iff hm hl).2 h
    obtain ⟨d, rfl⟩ : ∃ d, n = lam.card + 2 * d :=
      ⟨(n - lam.card) / 2, by rw [Nat.even_iff] at he; omega⟩
    clear hn he
    induction d with
    | zero => exact base _ lam rfl h
    | succ d ih => exact ⟨nu, ⟨lam, ih, hnu⟩, fusionAdj_comm hnu⟩

open CategoryTheory MonoidalCategory Limits in
/-- In a monoidal category whose simple objects are labelled by Tuba and Wenzl's set `S`, with the
rule of one box more or less, the diagrams of level `n` are those of the simple summands of the
`n`-th tensor power of the vector representation.  Here `σ lam` is the label of the object of `lam`:
for `Sp(m)` the diagram itself, for `O(m)` the diagram with one exchange, see
`fusionAdj_orthogonal_iff`. -/
theorem exists_tensorPower_iso {C : Type*} [Category C] [Preadditive C] [MonoidalCategory C]
    [MonoidalPreadditive C] [HasFiniteBiproducts C] {X : YoungDiagram → C} {S : Set YoungDiagram}
    {σ : Equiv.Perm YoungDiagram} (hσ : σ ⊥ = ⊥)
    (hF : ∀ lam mu, FusionAdj t ℓ lam mu ↔ σ lam ∈ S ∧ σ mu ∈ S ∧ Adjacent (σ lam) (σ mu))
    (h : IsBoxRuleLabelling S X) (n : ℕ) :
    ∃ (ι : Type) (_ : Fintype ι) (f : ι → YoungDiagram), Set.range f = fusionLevel t ℓ n ∧
      Nonempty (ComonObj.tensorPower (X (ofRowLens [1] (by decide))) n ≅
        ⨁ fun i => X (σ (f i))) := by
  obtain ⟨h0, -, ⟨e0⟩, -, -, hrule⟩ := h
  induction n with
  | zero =>
    refine ⟨Unit, inferInstance, fun _ => ⊥, Set.range_const, ⟨e0 ≪≫ eqToIso (by rw [hσ]) ≪≫
      (biproductUniqueIso fun _ : Unit => X (σ ⊥)).symm⟩⟩
  | succ n ih =>
    obtain ⟨ι, _, f, hf, ⟨e⟩⟩ := ih
    have hS : ∀ i, σ (f i) ∈ S := fun i => by
      have hi : f i ∈ fusionLevel t ℓ n := hf ▸ Set.mem_range_self i
      cases n with
      | zero => rwa [show f i = ⊥ from hi, hσ]
      | succ n => exact ((hF _ _).1 hi.choose_spec.2).2.1
    have : ∀ i, Finite {ν // ν ∈ S ∧ Adjacent (σ (f i)) ν} := fun i =>
      ((finite_setOf_oneBox (σ (f i))).subset fun ν hν => hν.2).to_subtype
    have : ∀ i, Fintype {ν // ν ∈ S ∧ Adjacent (σ (f i)) ν} := fun i => Fintype.ofFinite _
    refine ⟨Σ i, {ν // ν ∈ S ∧ Adjacent (σ (f i)) ν}, inferInstance, fun p => σ.symm p.2.1, ?_,
      ⟨whiskerRightIso e _ ≪≫ rightDistributor _ _ ≪≫
        biproduct.mapIso (fun i => (hrule (σ (f i)) (hS i)).choose_spec.some) ≪≫
        (biproductBiproductIso _ fun i (ν : {ν // ν ∈ S ∧ Adjacent (σ (f i)) ν}) => X ν) ≪≫
        biproduct.mapIso fun p => eqToIso (by rw [Equiv.apply_symm_apply])⟩⟩
    ext mu
    simp only [fusionLevel, ← hf, Set.mem_range, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨i, ν, hν⟩, rfl⟩
      exact ⟨f i, ⟨i, rfl⟩, (hF _ _).2 (by rw [Equiv.apply_symm_apply]; exact ⟨hS i, hν⟩)⟩
    · rintro ⟨_, ⟨i, rfl⟩, hν⟩
      exact ⟨⟨i, σ mu, ((hF _ _).1 hν).2⟩, σ.symm_apply_apply mu⟩

/-- The value of a loop of `O(m)` at `exp (π i / ℓ)` is the eigenvalue of a positive vector on the
fusion graph, the vector of the quantum dimensions. -/
theorem dimension_orthogonal (hm : 3 ≤ m) (hl : m < ℓ)
    (hq : (q : ℂ) = Complex.exp (Real.pi * Complex.I / ℓ)) :
    ∃ d : YoungDiagram → ℝ, d ⊥ = 1 ∧
      ∀ lam, IsAlcoveDiagram (orthogonal m) ℓ lam → 0 < d lam ∧
        ∃ s : Finset YoungDiagram,
          (∀ mu, mu ∈ s ↔ FusionAdj (orthogonal m) ℓ lam mu) ∧
          loopValue ((orthogonal m).parameter q : ℂ) q * d lam = ∑ mu ∈ s, (d mu : ℂ) :=
  exists_dimension_orthogonal hm hl hq rfl

/-- For `Sp(2 k)` and even `ℓ` the quantum dimensions are positive too, and an eigenvector of the
fusion graph for minus the value of a loop. -/
theorem dimension_symplectic (hk : 1 ≤ k) (hl : 2 * k + 2 < ℓ) (he : Even ℓ)
    (hq : (q : ℂ) = Complex.exp (Real.pi * Complex.I / ℓ)) :
    ∃ d : YoungDiagram → ℝ, d ⊥ = 1 ∧
      ∀ lam, (∃ mu, FusionAdj (symplectic (2 * k)) ℓ lam mu) → 0 < d lam ∧
        ∃ s : Finset YoungDiagram,
          (∀ mu, mu ∈ s ↔ FusionAdj (symplectic (2 * k)) ℓ lam mu) ∧
          -loopValue ((symplectic (2 * k)).parameter q : ℂ) q * d lam = ∑ mu ∈ s, (d mu : ℂ) := by
  classical
  have hl' : 2 * k < ℓ := by omega
  have hl4 : 2 * k + 4 ≤ ℓ := by
    have := Nat.even_iff.1 he
    omega
  have hr : ((symplectic (2 * k)).parameter q : ℂ) = -(q : ℂ) ^ (2 * k + 1) :=
    congrArg Neg.neg (Units.val_pow_eq_pow_val q _)
  set R := BMW.Symplectic.rule k ℓ hl'
  have hφ := vertexDiagram_injective R
  refine ⟨Function.extend (vertexDiagram R) (fun a => BMW.Symplectic.weight ℓ a.1) 0, ?_,
    fun lam ⟨mu, h⟩ => ?_⟩
  · have h0 : vertexDiagram R ⟨0, R.P_zero⟩ = ⊥ := rowsDiagram_zero _
    rw [← h0, hφ.extend_apply]
    exact div_self fun h => (BMW.Symplectic.weight_pos hl' R.P_zero).ne'
      (by rw [BMW.Symplectic.weight, h, div_zero])
  obtain ⟨a, -, -, rfl, -⟩ := (fusionAdj_symplectic hk hl' he lam mu).1 h
  rw [hφ.extend_apply]
  refine ⟨BMW.Symplectic.weight_pos hl' a.2, (R.nbr a).image (vertexDiagram R), fun mu => ?_, ?_⟩
  · rw [fusionAdj_symplectic hk hl' he, Finset.mem_image]
    exact ⟨fun ⟨b, hb, hmu⟩ => ⟨a, b, hb, rfl, hmu⟩,
      fun ⟨a', b, hb, ha, hmu⟩ => ⟨b, hφ ha ▸ hb, hmu⟩⟩
  · obtain ⟨hsum, hnorm, -⟩ := BMW.Symplectic.loopValue_facts hk hl4 he
      (hq.trans (exp_pi_mul_I_div ℓ)) hr hl' a
    rw [Finset.sum_image fun x _ y _ h => hφ h]
    simp only [hφ.extend_apply]
    rw [← Complex.ofReal_sum, hsum, Complex.ofReal_mul, neg_eq_iff_eq_neg.2 hnorm]

/-- The list of Tuba and Wenzl for `O(m)` alone carries no positive dimensions: for no `m ≥ 3`
and `ℓ > m` does a positive function on it have the value of a loop as eigenvalue for their
one-box rule.  With the added diagram there is such a function (`dimension_orthogonal`). -/
theorem no_dimension_on_labels (hm : 3 ≤ m) (hl : m < ℓ)
    (hq : (q : ℂ) = Complex.exp (Real.pi * Complex.I / ℓ)) :
    ¬ ∃ e : YoungDiagram → ℝ, (∀ lam ∈ orthogonalLabels m (ℓ + 2 - m), 0 < e lam) ∧
      ∀ lam ∈ orthogonalLabels m (ℓ + 2 - m), ∃ s : Finset YoungDiagram,
        (∀ mu, mu ∈ s ↔ mu ∈ orthogonalLabels m (ℓ + 2 - m) ∧ Adjacent lam mu) ∧
        loopValue ((orthogonal m).parameter q : ℂ) q * e lam = ∑ mu ∈ s, (e mu : ℂ) := by
  classical
  rintro ⟨e, epos, eeq⟩
  obtain ⟨d, d0, hd⟩ := dimension_orthogonal hm hl hq
  have rule := fun {x y} h1 h2 =>
    fusionAdj_orthogonal_iff_adjacent (lam := x) (mu := y) hm hl h1 h2
  have vertex := fun {x} => (isAlcoveDiagram_orthogonal_iff (lam := x) hm hl.le).2
  set F := FusionAdj (orthogonal m) ℓ
  have dpos : ∀ {x y}, F x y → 0 < d y := fun h => (hd _ (fusionAdj_iff_alcove.1 h).2.1).1
  set S := orthogonalLabels m (ℓ + 2 - m) with hS
  have bot : (⊥ : YoungDiagram) ∈ S := by
    simp [hS, orthogonalLabels, colLen_eq_card, rowLen_eq_card, col, row]
  have box : hookShape 0 0 ∈ S := hookShape_mem_orthogonalLabels.2 (by omega)
  -- the loop value is a positive real
  obtain ⟨-, s0, hs0, hsum0⟩ := hd ⊥ (vertex (Or.inr bot))
  have hbox : hookShape 0 0 ∈ s0 := (hs0 _).2
    ((rule bot box).2 ((oneBox_bot_iff _).2 hookShape_zero_zero))
  obtain ⟨x, hx, hxpos⟩ : ∃ x : ℝ, loopValue ((orthogonal m).parameter q : ℂ) q = x ∧ 0 < x :=
    ⟨∑ mu ∈ s0, d mu, by simpa [d0] using hsum0,
      Finset.sum_pos (fun mu hmu => dpos ((hs0 mu).1 hmu)) ⟨_, hbox⟩⟩
  rw [hx] at eeq hd
  simp only [← Complex.ofReal_sum, ← Complex.ofReal_mul, Complex.ofReal_inj] at eeq hd
  -- the added hook has a neighbour in the list
  set a := hookShape (ℓ + 1 - m) (m - 2)
  have hextra : a ∉ S := fun h => by
    have := hookShape_mem_orthogonalLabels.1 h
    omega
  set b := hookShape (ℓ - m) (m - 2)
  have hadj : F b a := fusionAdj_comm ((fusionAdj_hook_iff hm hl).2 rfl)
  have bS : b ∈ S := hookShape_mem_orthogonalLabels.2 (by omega)
  -- pair the two eigenvectors
  have hfin : S.Finite :=
    (finite_setOf_cells_subset (Finset.range m ×ˢ Finset.range (ℓ + 2 - m))).subset fun _ h =>
      cells_subset_of_colLen_le_of_rowLen_le (le_self_add.trans h.1) (le_self_add.trans h.2)
  have key : ∀ f : YoungDiagram → ℝ, ∀ lam ∈ S, ∀ s : Finset YoungDiagram,
      (∀ mu, mu ∈ s ↔ mu ∈ S ∧ Adjacent lam mu) →
      ∑ mu ∈ s, f mu = ∑ mu ∈ hfin.toFinset, if Adjacent lam mu then f mu else 0 := by
    intro f lam _ s hs
    rw [← Finset.sum_filter]
    exact Finset.sum_congr (Finset.ext fun mu => by simp [hs]) fun _ _ => rfl
  let A : YoungDiagram → ℝ := fun lam =>
    ∑ mu ∈ hfin.toFinset, if Adjacent lam mu then d mu else 0
  have le : ∀ lam ∈ hfin.toFinset, e lam * A lam ≤ e lam * (x * d lam) ∧
      (F lam a → e lam * A lam < e lam * (x * d lam)) := by
    intro lam hlam
    rw [Set.Finite.mem_toFinset] at hlam
    obtain ⟨-, s, hs, hsum⟩ := hd lam (vertex (Or.inr hlam))
    have hf : ∀ mu, mu ∈ s.filter (· ∈ S) ↔ mu ∈ S ∧ Adjacent lam mu := by
      intro mu
      rw [Finset.mem_filter, hs]
      exact ⟨fun h => ⟨h.2, (rule hlam h.2).1 h.1⟩, fun h => ⟨(rule hlam h.1).2 h.2, h.1⟩⟩
    have hA : A lam = ∑ mu ∈ s.filter (· ∈ S), d mu := (key d lam hlam _ hf).symm
    refine ⟨mul_le_mul_of_nonneg_left (hA.le.trans ?_) (epos _ hlam).le, fun hh =>
      mul_lt_mul_of_pos_left (hA.le.trans_lt ?_) (epos _ hlam)⟩
    · rw [hsum]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun mu hmu _ => (dpos ((hs mu).1 hmu)).le
    · rw [hsum]
      exact Finset.sum_lt_sum_of_subset (Finset.filter_subset _ _) ((hs _).2 hh)
        (fun h => hextra (Finset.mem_filter.1 h).2) (dpos hadj)
        fun mu hmu _ => (dpos ((hs mu).1 hmu)).le
  have lt : ∑ lam ∈ hfin.toFinset, e lam * A lam <
      ∑ lam ∈ hfin.toFinset, e lam * (x * d lam) :=
    Finset.sum_lt_sum (fun lam h => (le lam h).1) ⟨b, hfin.mem_toFinset.2 bS,
      (le b (hfin.mem_toFinset.2 bS)).2 hadj⟩
  refine lt.ne ?_
  simp only [A, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun mu hmu => ?_
  obtain ⟨s, hs, hsum⟩ := eeq mu (hfin.mem_toFinset.1 hmu)
  calc ∑ lam ∈ hfin.toFinset, e lam * (if Adjacent lam mu then d mu else 0)
      = d mu * ∑ lam ∈ s, e lam := by
        rw [key e mu (hfin.mem_toFinset.1 hmu) s hs, Finset.mul_sum]
        refine Finset.sum_congr rfl fun lam _ => ?_
        have hc : Adjacent lam mu ↔ Adjacent mu lam := or_comm
        simp only [hc]
        split_ifs <;> ring
    _ = e mu * (x * d mu) := by rw [← hsum]; ring

end Graph

end RootOfUnitySanity

end BWMAlgebra

namespace Supplements.FusionGraphTests

open BWMAlgebra CategoryTheory ClassicalGroup FusionLabels Limits MonoidalCategory TensorCat
  TubaWenzl YoungDiagram

/-- The hooks of the tests have `a + 1` boxes in the first row and `b + 1` in the first column.  The
one without further boxes is the vector representation, the only neighbour of the empty diagram. -/
theorem fusionAdj_bot_iff_hookShape {t : ClassicalGroup} {ℓ : ℕ} {mu : YoungDiagram}
    (hm : 3 ≤ t.dim) (hl : t.dim + 2 < ℓ) :
    (∀ a b i j, (i, j) ∈ hookShape a b ↔ i = 0 ∧ j ≤ a ∨ j = 0 ∧ i ≤ b) ∧
      (FusionAdj t ℓ ⊥ mu ↔ mu = hookShape 0 0) := by
  refine ⟨fun a b i j => mem_hookShape, ?_⟩
  rw [hookShape_zero_zero]
  exact RootOfUnitySanity.fusionAdj_bot_iff hm hl

/-- The list of Tuba and Wenzl for `O(m)` has the row of `ℓ + 2 - m` boxes and the column of `m`
boxes, which stands for the determinant.  It does not have their product, which is a hook and has a
neighbour in the graph. -/
theorem isDetProduct_row {m ℓ : ℕ} (hm : 3 ≤ m) (hl : m < ℓ) :
    hookShape (ℓ + 1 - m) 0 ∈ orthogonalLabels m (ℓ + 2 - m) ∧
      hookShape 0 (m - 1) ∈ orthogonalLabels m (ℓ + 2 - m) ∧
      (∀ mu, IsDetProduct m (hookShape (ℓ + 1 - m) 0) mu ↔
        mu = hookShape (ℓ + 1 - m) (m - 2)) ∧
      hookShape (ℓ + 1 - m) (m - 2) ∉ orthogonalLabels m (ℓ + 2 - m) ∧
      ∃ mu, FusionAdj (orthogonal m) ℓ (hookShape (ℓ + 1 - m) (m - 2)) mu := by
  have col : ∀ a b b' j, (hookShape a b).colLen (j + 1) = (hookShape a b').colLen (j + 1) :=
    fun a b b' j => eq_of_forall_lt_iff fun i => by
      rw [← mem_iff_lt_colLen, ← mem_iff_lt_colLen, mem_hookShape, mem_hookShape]
      omega
  refine ⟨hookShape_mem_orthogonalLabels.2 (by omega), hookShape_mem_orthogonalLabels.2 (by omega),
    fun mu => ⟨fun h => YoungDiagram.ext (Finset.ext fun ⟨i, j⟩ => ?_), ?_⟩,
    fun h => by have := hookShape_mem_orthogonalLabels.1 h; omega,
    _, (RootOfUnitySanity.fusionAdj_hook_iff hm hl).2 rfl⟩
  · rw [mem_cells, mem_cells, mem_iff_lt_colLen, mem_iff_lt_colLen]
    rcases j with _ | j
    · have := h.1
      rw [colLen_zero_hookShape] at this ⊢
      omega
    · rw [← h.2, col]
  · rintro rfl
    exact ⟨by rw [colLen_zero_hookShape, colLen_zero_hookShape]; omega, col _ _ _⟩

/-- The graph of `O(m)` is that of one box more or less on `completedLabels`, which has another
diagram in place of the hook. -/
theorem fusionAdj_iff_completedLabels {m ℓ : ℕ} (hm : 3 ≤ m) (hl : m < ℓ) :
    ∃ σ : Equiv.Perm YoungDiagram, (∀ lam ∈ orthogonalLabels m (ℓ + 2 - m), σ lam = lam) ∧
      ∀ lam mu, FusionAdj (orthogonal m) ℓ lam mu ↔
        IsOneBoxStep (completedLabels m (ℓ + 2 - m)) (σ lam) (σ mu) :=
  ⟨hookSwap m ℓ, fun _ => hookSwap_eq_self hm, fun _ _ => fusionAdj_orthogonal_iff hm hl⟩

/-- The graph of `O(m)` has a vertex outside the list of Tuba and Wenzl, and no semisimple tensor
category has this list as its labels under the rule of one box more or less. -/
theorem not_isBoxRuleLabelling {m ℓ : ℕ} (hm : 3 ≤ m) (hl : m < ℓ) {C : Type*} [Category C]
    [Preadditive C] [Linear ℂ C] [MonoidalCategory C] [IsTensor ℂ C] [IsSemisimple C]
    (X : YoungDiagram → C) :
    (∃ lam mu, FusionAdj (orthogonal m) ℓ lam mu ∧ lam ∉ orthogonalLabels m (ℓ + 2 - m)) ∧
      ¬ IsBoxRuleLabelling (orthogonalLabels m (ℓ + 2 - m)) X := by
  obtain ⟨-, -, -, h, mu, hmu⟩ := isDetProduct_row hm hl
  exact ⟨⟨_, mu, hmu, h⟩, not_isBoxRuleLabelling_orthogonalLabels ℂ hm (by omega) X⟩

/-- The edges are the tensor products with the vector representation: at `q = exp (π i / ℓ)` there
is a semisimple category with the Kauffman relations of the group whose simple objects are labelled
by the diagrams of the graph, each product with the generator `V` is the sum over the neighbours,
and the diagrams of level `n` are those of the constituents of the `n`-th power of `V`. -/
theorem exists_fusionCategory {t : ClassicalGroup} {ℓ : ℕ} {q r : ℂˣ} (ht : 3 ≤ t.dim)
    (hl : t.dim + 2 < ℓ) (hq : (q : ℂ) = Complex.exp (Real.pi * Complex.I / ℓ))
    (hr : r = t.parameter q) :
    ∃ (C : Type) (_ : Category.{0} C) (_ : Abelian C) (_ : Linear ℂ C) (_ : MonoidalCategory C)
      (_ : MonoidalPreadditive C) (_ : MonoidalLinear ℂ C) (_ : BraidedCategory C)
      (_ : IsSemisimple C) (V : C) (X : YoungDiagram → C),
      IsKauffmanQuotient ℂ V ((q : ℂ) - (q : ℂ)⁻¹) r (loopValue (r : ℂ) q) ∧
      Nonempty (X ⊥ ≅ 𝟙_ C) ∧ Nonempty (X (ofRowLens [1] (by decide)) ≅ V) ∧
      (∀ lam, IsAlcoveDiagram t ℓ lam → Simple (X lam) ∧
        ∃ _ : HasBiproduct fun mu : {mu // FusionAdj t ℓ lam mu} => X mu,
          Nonempty (X lam ⊗ V ≅ ⨁ fun mu : {mu // FusionAdj t ℓ lam mu} => X mu)) ∧
      (∀ Z : C, Simple Z → ∃! lam, IsAlcoveDiagram t ℓ lam ∧ Nonempty (Z ≅ X lam)) ∧
      ∀ n lam, IsAlcoveDiagram t ℓ lam →
        (lam ∈ fusionLevel t ℓ n ↔ ∃ f : X lam ⟶ KazhdanWenzl.lpow V n, f ≠ 0) := by
  have h : HasFusion t ℓ := by
    rcases t with ⟨_ | _, m, he⟩
    · exact Or.inl ⟨m, ht, by change m + 2 < ℓ at hl; omega, rfl⟩
    · obtain ⟨k, rfl⟩ := even_iff_two_dvd.1 (he rfl)
      change 3 ≤ 2 * k at ht
      exact Or.inr ⟨k, by omega, hl, rfl⟩
  obtain ⟨C, _, _, _, _, _, _, _, _, _, V, X, hK, hX, hn⟩ :=
    FusionLabels.exists_fusionCategory.{0, 0} h hq hr
  refine ⟨C, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, V, X, ?_, hX.unit, hX.vector,
    fun lam hlam => ⟨hX.simple lam hlam, hX.tensor lam hlam⟩, hX.existsUnique, hn⟩
  rwa [loopValue, add_comm]

end Supplements.FusionGraphTests

end
