/-
Tests for the compactified configurations of a diagram on a knot.
-/
import Canon.Jacobi.KnotCompactification
import Canon.Lemmas.Knot.Stereographic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Tests for `Canon.Jacobi.KnotCompactification`

* the domain: any order of the legs, distinct points, parameters below `2π`, free points also on
  the knot away from the legs; its pieces are the configurations in each cyclic order;
* the Gauss maps: a chord of the round circle, the radii, unit length, reversed edges;
* the blow-up coordinates: the pole for the further point, centred and normalised directions;
* the compactification: compact, lying in the compactified configurations of space of all the
  vertices (the same set with every vertex free), with a point at infinity that no configuration gives, and a
  collision of two legs which keeps the tangent direction of the knot; it is the union of the
  compactifications of the cyclic orders, each of which adds only limits, no configuration of
  another order.
-/

noncomputable section

namespace Jacobi.KnotCompactificationSanity

open Diagram Filter
open scoped Topology

/-- The unit circle in the horizontal plane. -/
def circle : ℝ → EuclideanSpace ℝ (Fin 3) := fun u => !₂[Real.cos u, Real.sin u, 0]

/-- A trivalent vertex joined to three legs. -/
def tripod : Diagram (Fin 1) (Fin 3) where
  pair := Function.Involutive.toPerm (Sum.elim (fun a => Sum.inr a.2) fun l => Sum.inl (0, l)) <| by
    rintro (⟨v, i⟩ | l)
    · simp [Subsingleton.elim v 0]
    · rfl
  pair_pair := by decide
  pair_ne := by decide

theorem norm_circle (u : ℝ) : ‖circle u‖ = 1 := by
  have : ‖circle u‖ ^ 2 = 1 := by
    rw [Knot.norm_sq_eq_sum_three]
    simp [circle]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this

/-- Example: three legs against their cyclic order, and a point above the circle. -/
theorem reversed_mem_domain :
    ((![2, 1, 0], ![EuclideanSpace.single 2 5]) :
      (Fin 3 → ℝ) × (Fin 1 → EuclideanSpace ℝ (Fin 3))) ∈ knotTupleDomain circle := by
  have hpi := Real.pi_gt_three
  refine ⟨fun l => by fin_cases l <;> simp <;> linarith, ?_⟩
  have hc : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 2 → Real.cos b < Real.cos a := fun a b ha hab hb =>
    Real.cos_lt_cos_of_nonneg_of_le_pi ha (by linarith) hab
  have h01 := hc 0 1 le_rfl one_pos one_le_two
  have h12 := hc 1 2 zero_le_one one_lt_two le_rfl
  simp only [Real.cos_zero] at h01
  rintro (v | a) (w | b) e
  · simp [Subsingleton.elim v w]
  · exfalso
    have := congrArg (fun x => x 2) e
    simp [knotPosition, circle] at this
  · exfalso
    have := congrArg (fun x => x 2) e
    simp [knotPosition, circle] at this
  · have h0 := congrArg (fun x => x 0) e
    fin_cases a <;> fin_cases b <;> simp [knotPosition, circle] at h0 ⊢ <;> linarith

/-- The configurations in cyclic order are among all of them. -/
theorem knotConfigurationDomain_subset {t s : ℕ} (D : Diagram (Fin t) (Fin s))
    (γ : ℝ → EuclideanSpace ℝ (Fin 3)) :
    D.knotConfigurationDomain γ ⊆ knotTupleDomain γ := fun _ h => ⟨h.1, h.2.2⟩

/-- Non-example: the legs of `reversed_mem_domain` are out of cyclic order. -/
theorem reversed_not_mem_configurationDomain :
    ((![2, 1, 0], ![EuclideanSpace.single 2 5]) :
      (Fin 3 → ℝ) × (Fin 1 → EuclideanSpace ℝ (Fin 3))) ∉ tripod.knotConfigurationDomain circle := by
  rintro ⟨-, ⟨r, hr, hp⟩, -⟩
  have h3 : r ∈ [[(0 : Fin 3), 1, 2], [1, 2, 0], [2, 0, 1]] := by
    have := List.isRotated_iff_mem_map_range.mp hr.symm
    simp [List.finRange, List.range, List.range.loop] at this
    simp
    tauto
  simp at h3
  rcases h3 with rfl | rfl | rfl <;>
    norm_num [Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hp

/-- Non-example: a point of space on a leg. -/
theorem coincident_not_mem_domain :
    ((![0], ![circle 0]) : (Fin 1 → ℝ) × (Fin 1 → EuclideanSpace ℝ (Fin 3))) ∉
      knotTupleDomain circle := fun h => by
  have := @h.2 (Sum.inl 0) (Sum.inr 0) (by simp [knotPosition])
  simp at this

/-- Non-example: two legs at one parameter. -/
theorem double_leg_not_mem_domain (y : Fin 0 → EuclideanSpace ℝ (Fin 3)) :
    ((![1, 1], y) : (Fin 2 → ℝ) × (Fin 0 → EuclideanSpace ℝ (Fin 3))) ∉
      knotTupleDomain circle := fun h => by
  have := @h.2 (Sum.inr 0) (Sum.inr 1) (by simp [knotPosition])
  simp at this

/-- One leg: the parameters `[0, 2π)`, each point of the circle once. -/
theorem one_leg_mem_domain_iff (x : ℝ) (y : Fin 0 → EuclideanSpace ℝ (Fin 3)) :
    ((![x], y) : (Fin 1 → ℝ) × (Fin 0 → EuclideanSpace ℝ (Fin 3))) ∈ knotTupleDomain circle ↔
      0 ≤ x ∧ x < 2 * Real.pi := by
  constructor
  · intro h
    simpa using h.1 0
  · intro h
    refine ⟨fun l => by simpa [Subsingleton.elim l 0] using h, ?_⟩
    rintro (v | a) (w | b) _
    · exact v.elim0
    · exact v.elim0
    · exact w.elim0
    · simp [Subsingleton.elim a b]

/-- The chord from `γ 0` to `γ π` of the circle points in the direction `-e₀`, and back. -/
theorem gauss_chord :
    knotGaussMap singleChord circle (Sum.inr 0) (![0, Real.pi], Fin.elim0) =
        -EuclideanSpace.single 0 1 ∧
      knotGaussMap singleChord circle (Sum.inr 1) (![0, Real.pi], Fin.elim0) =
        EuclideanSpace.single 0 1 := by
  constructor <;>
  · ext i
    fin_cases i <;>
      simp [knotGaussMap, knotPosition, circle, singleChord, vertexOf, Equiv.swap_apply_left,
        Equiv.swap_apply_right, EuclideanSpace.norm_eq, Fin.sum_univ_three] <;>
        norm_num [show Real.sqrt 4 = 2 from (Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)).2 (by norm_num)]

/-- The edges from the centre of the circle to the legs point along the radii. -/
theorem gauss_radius (u : Fin 3 → ℝ) (i : Fin 3) :
    knotGaussMap tripod circle (Sum.inl (0, i)) (u, fun _ => 0) = circle (u i) := by
  have hp : tripod.pair (Sum.inl (0, i)) = Sum.inr i := rfl
  simp [knotGaussMap, knotPosition, hp, vertexOf, norm_circle]

/-- At distinct ends the value is a unit vector. -/
theorem norm_gauss {t s : ℕ} (D : Diagram (Fin t) (Fin s)) (hD : D.IsLoopFree)
    (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (h : HalfEdge (Fin t) (Fin s))
    (c : (Fin s → ℝ) × (Fin t → EuclideanSpace ℝ (Fin 3))) (hc : c ∈ knotTupleDomain γ) :
    ‖knotGaussMap D γ h c‖ = 1 := by
  have hne : knotPosition γ c (vertexOf (D.pair h)) - knotPosition γ c (vertexOf h) ≠ 0 :=
    sub_ne_zero.2 fun e => hD h (hc.2 e)
  rw [knotGaussMap, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hne)]

/-- The other half of an edge gives the opposite direction. -/
theorem gauss_pair {t s : ℕ} (D : Diagram (Fin t) (Fin s)) (γ : ℝ → EuclideanSpace ℝ (Fin 3))
    (h : HalfEdge (Fin t) (Fin s)) (c : (Fin s → ℝ) × (Fin t → EuclideanSpace ℝ (Fin 3))) :
    knotGaussMap D γ (D.pair h) c = -knotGaussMap D γ h c := by
  simp only [knotGaussMap, D.pair_pair]
  rw [← neg_sub (knotPosition γ c (vertexOf (D.pair h))), norm_neg, smul_neg]

/-- The point `e₀` of space and the further point: their images in the sphere. -/
theorem blowup_positions (γ : ℝ → EuclideanSpace ℝ (Fin 3)) :
    let c : (Fin 0 → ℝ) × (Fin 1 → EuclideanSpace ℝ (Fin 3)) :=
      (Fin.elim0, ![EuclideanSpace.single 0 1])
    (knotBlowupMap γ c).1 none = EuclideanSpace.single 3 1 ∧
      (knotBlowupMap γ c).1 (some (Sum.inl 0)) = EuclideanSpace.single 0 1 := by
  refine ⟨rfl, ?_⟩
  simp only [knotBlowupMap, spherePosition, knotPosition, Sum.elim_inl]
  rw [Knot.stereoInv_of_norm_eq_one (by simp)]
  ext i
  fin_cases i <;> simp

/-- The origin of space and the further point are opposite points of the sphere. -/
theorem blowup_origin (γ : ℝ → EuclideanSpace ℝ (Fin 3)) :
    (knotBlowupMap γ
        ((Fin.elim0, ![0]) : (Fin 0 → ℝ) × (Fin 1 → EuclideanSpace ℝ (Fin 3)))).1
      (some (Sum.inl 0)) = -EuclideanSpace.single 3 1 := by
  simp only [knotBlowupMap, spherePosition, knotPosition, Sum.elim_inl, Matrix.cons_val_fin_one,
    Knot.stereoInv_zero]
  ext i
  fin_cases i <;> simp

/-- The direction at the pair of `e₀` and the further point: half their difference. -/
theorem blowup_direction (γ : ℝ → EuclideanSpace ℝ (Fin 3)) :
    (knotBlowupMap γ
        ((Fin.elim0, ![EuclideanSpace.single 0 1]) :
          (Fin 0 → ℝ) × (Fin 1 → EuclideanSpace ℝ (Fin 3)))).2 Finset.univ none =
      (2⁻¹ : ℝ) • (EuclideanSpace.single 3 1 - EuclideanSpace.single 0 1) := by
  obtain ⟨h1, h2⟩ := blowup_positions γ
  simp only [knotBlowupMap] at h1 h2 ⊢
  simp only [diagonalDirection, Finset.mem_univ, if_true, Finset.card_univ, Fintype.card_option,
    Fintype.card_sum, Fintype.card_fin, Fintype.sum_option, Fintype.sum_sum_type,
    Fin.sum_univ_one, Finset.univ_eq_empty, Finset.sum_empty, add_zero, h1, h2]
  ext i
  fin_cases i <;> simp [EuclideanSpace.norm_eq, Fin.sum_univ_four] <;> norm_num

/-- The coordinates at a set of two or more distinct points: sum zero, squares of sum one. -/
theorem diagonalDirection_spec {ι : Type*} (A : Finset ι) (p : ι → EuclideanSpace ℝ (Fin 4))
    (i j : ι) (hi : i ∈ A) (hj : j ∈ A) (hp : p i ≠ p j) :
    ∑ k ∈ A, diagonalDirection A p k = 0 ∧ ∑ k ∈ A, ‖diagonalDirection A p k‖ ^ 2 = 1 := by
  set m : EuclideanSpace ℝ (Fin 4) := (A.card : ℝ)⁻¹ • ∑ l ∈ A, p l with hm
  set S : ℝ := ∑ k ∈ A, ‖p k - m‖ ^ 2 with hS
  have hcard : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 ⟨i, hi⟩)
  have hv : ∀ k ∈ A, diagonalDirection A p k = (Real.sqrt S)⁻¹ • (p k - m) := fun k hk => by
    simp [diagonalDirection, hk, hS, hm]
  have hpos : 0 < S := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun k _ => sq_nonneg _) (Ne.symm fun h0 => hp ?_)
    have h := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg (‖p k - m‖)).1 h0
    have e1 := h i hi
    have e2 := h j hj
    simp [sub_eq_zero] at e1 e2
    rw [e1, e2]
  constructor
  · rw [Finset.sum_congr rfl hv, ← Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_const,
      ← Nat.cast_smul_eq_nsmul ℝ, hm, smul_inv_smul₀ hcard, sub_self, smul_zero]
  · have : ∀ k ∈ A, ‖diagonalDirection A p k‖ ^ 2 = S⁻¹ * ‖p k - m‖ ^ 2 := fun k hk => by
      rw [hv k hk, norm_smul, mul_pow, norm_inv, Real.norm_eq_abs, inv_pow, sq_abs,
        Real.sq_sqrt hpos.le]
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum]
    exact inv_mul_cancel₀ hpos.ne'

/-- Every set of two or more of the points is blown up, not only the pairs: at a configuration its
coordinates sum to zero and their squares to one. -/
theorem blowup_spec {t s : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin 3))
    (c : (Fin s → ℝ) × (Fin t → EuclideanSpace ℝ (Fin 3))) (hc : c ∈ knotTupleDomain γ)
    (A : Finset (Option (Fin t ⊕ Fin s))) (hA : 2 ≤ A.card) :
    ∑ k ∈ A, (knotBlowupMap γ c).2 A k = 0 ∧
      ∑ k ∈ A, ‖(knotBlowupMap γ c).2 A k‖ ^ 2 = 1 := by
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.1 hA
  refine diagonalDirection_spec A (spherePosition γ c) i j hi hj fun e => hij ?_
  have hne : ∀ x : EuclideanSpace ℝ (Fin 3),
      (Knot.stereoInv x : EuclideanSpace ℝ (Fin 4)) ≠ EuclideanSpace.single 3 1 := fun x h => by
    have := congrArg (fun y => y 3) h
    simp [Knot.stereoInv_apply_three_ne_one] at this
  rcases i with _ | v <;> rcases j with _ | w
  · rfl
  · exact absurd e.symm (hne _)
  · exact absurd e (hne _)
  · exact congrArg some (hc.2 (Knot.stereoInv_injective (Subtype.ext e)))

/-- The compactification contains the configurations. -/
theorem blowup_mem_compactification {t s : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin 3))
    (c : (Fin s → ℝ) × (Fin t → EuclideanSpace ℝ (Fin 3))) (hc : c ∈ knotTupleDomain γ) :
    knotBlowupMap γ c ∈ knotCompactification t s γ :=
  subset_closure ⟨c, hc, rfl⟩

/-- The compactification is compact. -/
theorem isCompact_compactification (t s : ℕ) (γ : ℝ → EuclideanSpace ℝ (Fin 3)) :
    IsCompact (knotCompactification t s γ) := by
  refine Metric.isCompact_of_isClosed_isBounded isClosed_closure ?_
  refine Bornology.IsBounded.closure ((Metric.isBounded_closedBall (x := 0) (r := 1)).subset ?_)
  rintro _ ⟨c, -, rfl⟩
  rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff]
  constructor
  · refine (pi_norm_le_iff_of_nonneg zero_le_one).2 ?_
    rintro (_ | v)
    · simp [knotBlowupMap, spherePosition]
    · exact (norm_eq_of_mem_sphere (Knot.stereoInv (knotPosition γ c v))).le
  · refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun A => ?_
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
    simp only [knotBlowupMap, diagonalDirection]
    split_ifs with hi
    · rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      refine inv_mul_le_one_of_le₀ ?_ (Real.sqrt_nonneg _)
      refine Real.le_sqrt_of_sq_le ?_
      exact Finset.single_le_sum (f := fun j => ‖spherePosition γ c j -
        (A.card : ℝ)⁻¹ • ∑ l ∈ A, spherePosition γ c l‖ ^ 2) (fun j _ => sq_nonneg _) hi
    · simp

/-- For one point of space: a point over infinity, which no configuration gives, where the
blow-up still records a direction of unit length. -/
theorem exists_point_at_infinity (γ : ℝ → EuclideanSpace ℝ (Fin 3)) :
    (∃ z ∈ knotCompactification 1 0 γ,
      z.1 (some (Sum.inl 0)) = EuclideanSpace.single 3 1 ∧
        ‖z.2 Finset.univ none‖ ^ 2 = 1 / 2) ∧
    ∀ c ∈ (knotTupleDomain γ : Set ((Fin 0 → ℝ) × (Fin 1 → EuclideanSpace ℝ (Fin 3)))),
      (knotBlowupMap γ c).1 (some (Sum.inl 0)) ≠ EuclideanSpace.single 3 1 := by
  have hne : ∀ x : EuclideanSpace ℝ (Fin 3),
      (Knot.stereoInv x : EuclideanSpace ℝ (Fin 4)) ≠ EuclideanSpace.single 3 1 := fun x h => by
    have := congrArg (fun y => y 3) h
    simp [Knot.stereoInv_apply_three_ne_one] at this
  have hdom : ∀ y, ((Fin.elim0, ![y]) : (Fin 0 → ℝ) × (Fin 1 → EuclideanSpace ℝ (Fin 3))) ∈
      knotTupleDomain γ := fun y => by
    refine ⟨fun l => l.elim0, ?_⟩
    rintro (v | a) (w | b) _
    · simp [Subsingleton.elim v w]
    · exact b.elim0
    · exact a.elim0
    · exact a.elim0
  refine ⟨?_, fun c _ => hne _⟩
  let S : Set _ := knotCompactification 1 0 γ
  have hS : IsCompact S := isCompact_compactification 1 0 γ
  have hdir : ∀ z ∈ S, ‖z.2 Finset.univ none‖ ^ 2 = 1 / 2 := by
    refine closure_minimal ?_ (isClosed_eq (by fun_prop) continuous_const)
    rintro _ ⟨c, -, rfl⟩
    have hp : spherePosition γ c none ≠ spherePosition γ c (some (Sum.inl 0)) := (hne _).symm
    obtain ⟨h0, h1⟩ := diagonalDirection_spec Finset.univ (spherePosition γ c) none
      (some (Sum.inl 0)) (Finset.mem_univ _) (Finset.mem_univ _) hp
    simp only [Fintype.sum_option, Fintype.sum_sum_type, Fin.sum_univ_one, Finset.univ_eq_empty,
      Finset.sum_empty, add_zero] at h0 h1
    show ‖diagonalDirection Finset.univ (spherePosition γ c) none‖ ^ 2 = 1 / 2
    have := congrArg norm (eq_neg_of_add_eq_zero_left h0)
    rw [norm_neg] at this
    rw [← this] at h1
    linarith
  have hpole : EuclideanSpace.single (3 : Fin 4) (1 : ℝ) ∈
      (fun z => z.1 (some (Sum.inl 0))) '' S := by
    have hcl : IsClosed ((fun z => z.1 (some (Sum.inl 0))) '' S) :=
      (hS.image (by fun_prop)).isClosed
    refine hcl.mem_of_tendsto (f := fun n : ℝ =>
      (Knot.stereoInv (EuclideanSpace.single 0 n) : EuclideanSpace ℝ (Fin 4))) (b := atTop) ?_
      (Eventually.of_forall fun n => ⟨_, subset_closure ⟨_, hdom (EuclideanSpace.single 0 n), rfl⟩,
        by simp [knotBlowupMap, spherePosition, knotPosition]⟩)
    have hf : (fun n : ℝ => (Knot.stereoInv (EuclideanSpace.single 0 n) : EuclideanSpace ℝ (Fin 4)))
        = fun n => (2 * n / (n ^ 2 + 1)) • EuclideanSpace.single 0 1 +
            (1 - 2 / (n ^ 2 + 1)) • EuclideanSpace.single 3 1 := by
      funext n
      rw [Knot.stereoInv_apply]
      have : ‖EuclideanSpace.single (0 : Fin 3) n‖ ^ 2 = n ^ 2 := by simp
      rw [this]
      ext i
      fin_cases i <;> simp
      field_simp
      ring
    rw [hf]
    have h2 : Tendsto (fun n : ℝ => 2 / (n ^ 2 + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 1
        (tendsto_pow_atTop two_ne_zero))
    have h1 : Tendsto (fun n : ℝ => 2 * n / (n ^ 2 + 1)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop tendsto_id)
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with n hn
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity),
        show id n = n from rfl, div_le_div_iff₀ (by positivity) hn]
      nlinarith
    simpa using (h1.smul_const (EuclideanSpace.single (0 : Fin 4) (1 : ℝ))).add
      (((tendsto_const_nhds (x := (1 : ℝ))).sub h2).smul_const (EuclideanSpace.single (3 : Fin 4) (1 : ℝ)))
  obtain ⟨z, hz, hz1⟩ := hpole
  exact ⟨z, hz, hz1, hdir z hz⟩

/-- Two legs of the circle run together: the compactification keeps a direction between them. -/
theorem exists_collision :
    ∃ z ∈ knotCompactification 0 2 circle,
      z.1 (some (Sum.inr 0)) = z.1 (some (Sum.inr 1)) ∧
        ‖z.2 {some (Sum.inr 0), some (Sum.inr 1)} (some (Sum.inr 0))‖ ^ 2 = 1 / 2 := by
  let a : Option (Fin 0 ⊕ Fin 2) := some (Sum.inr 0)
  let b : Option (Fin 0 ⊕ Fin 2) := some (Sum.inr 1)
  let pos := fun c : (Fin 2 → ℝ) × (Fin 0 → EuclideanSpace ℝ (Fin 3)) => spherePosition circle c
  have hS := isCompact_compactification 0 2 circle
  have hdom : ∀ ε ∈ Set.Ioo 0 (1 : ℝ),
      ((![0, ε], Fin.elim0) : (Fin 2 → ℝ) × (Fin 0 → EuclideanSpace ℝ (Fin 3))) ∈
        knotTupleDomain circle := fun ε hε => by
    have hpi := Real.pi_gt_three
    have hcos : Real.cos ε < 1 := by
      simpa using Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [hε.2]) hε.1
    refine ⟨fun l => by fin_cases l <;> simp <;> (try constructor) <;> linarith [hε.1, hε.2], ?_⟩
    rintro (v | i) (w | j) e
    · exact v.elim0
    · exact v.elim0
    · exact w.elim0
    · have h0 := congrArg (fun x => x 0) e
      fin_cases i <;> fin_cases j <;> simp [knotPosition, circle] at h0 ⊢ <;> linarith
  have hdir : ∀ z ∈ knotCompactification 0 2 circle, ‖z.2 {a, b} a‖ ^ 2 = 1 / 2 := by
    refine closure_minimal ?_ (isClosed_eq (by fun_prop) continuous_const)
    rintro _ ⟨c, hc, rfl⟩
    have hp : pos c a ≠ pos c b := fun h => by
      have := @hc.2 (Sum.inr 0) (Sum.inr 1) (Knot.stereoInv_injective (Subtype.ext h))
      simp at this
    obtain ⟨h0, h1⟩ := diagonalDirection_spec {a, b} (pos c) a b (by simp) (by simp) hp
    rw [Finset.sum_pair (by simp [a, b])] at h0 h1
    have := congrArg norm (eq_neg_of_add_eq_zero_left h0)
    rw [norm_neg] at this
    rw [← this] at h1
    show ‖diagonalDirection {a, b} (pos c) a‖ ^ 2 = 1 / 2
    linarith
  have hzero : (0 : EuclideanSpace ℝ (Fin 4)) ∈
      (fun z => z.1 a - z.1 b) '' knotCompactification 0 2 circle := by
    refine (hS.image (by fun_prop)).isClosed.mem_of_tendsto (b := 𝓝[>] (0 : ℝ))
      (f := fun ε : ℝ =>
        (Knot.stereoInv (circle 0) : EuclideanSpace ℝ (Fin 4)) - Knot.stereoInv (circle ε)) ?_ ?_
    · have hc : Continuous fun ε : ℝ =>
          (Knot.stereoInv (circle 0) : EuclideanSpace ℝ (Fin 4)) - Knot.stereoInv (circle ε) := by
        refine continuous_const.sub (continuous_subtype_val.comp
          (Knot.continuous_stereoInv.comp ?_))
        unfold circle
        fun_prop
      exact tendsto_nhdsWithin_of_tendsto_nhds (by simpa using hc.tendsto 0)
    · filter_upwards [Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with ε hε
      exact ⟨_, subset_closure ⟨_, hdom ε hε, rfl⟩,
        by simp [knotBlowupMap, spherePosition, knotPosition, a, b]⟩
  obtain ⟨z, hz, hz0⟩ := hzero
  exact ⟨z, hz, sub_eq_zero.1 hz0, hdir z hz⟩

/-- No vertices: one configuration, one point. -/
theorem compactification_empty (γ : ℝ → EuclideanSpace ℝ (Fin 3)) :
    ∃ p, knotCompactification 0 0 γ = {p} := by
  refine ⟨knotBlowupMap γ (Fin.elim0, Fin.elim0), ?_⟩
  have : (knotTupleDomain γ : Set ((Fin 0 → ℝ) × (Fin 0 → EuclideanSpace ℝ (Fin 3)))) =
      {(Fin.elim0, Fin.elim0)} := by
    ext c
    refine ⟨fun _ => Subsingleton.elim _ _, fun _ => ⟨fun l => l.elim0, ?_⟩⟩
    rintro (v | a) <;> exact Fin.elim0 ‹_›
  rw [knotCompactification, this, Set.image_singleton, closure_singleton]

/-- Example: a free point may lie on the knot, away from the legs. -/
theorem free_point_on_knot_mem_domain :
    ((![0], ![circle Real.pi]) : (Fin 1 → ℝ) × (Fin 1 → EuclideanSpace ℝ (Fin 3))) ∈
      knotTupleDomain circle := by
  refine ⟨fun l => by simp [Real.pi_pos], ?_⟩
  rintro (v | a) (w | b) e
  · simp [Subsingleton.elim v w]
  · have := congrArg (fun x => x 0) e
    simp [knotPosition, circle] at this
    linarith
  · have := congrArg (fun x => x 0) e
    simp [knotPosition, circle] at this
    linarith
  · simp [Subsingleton.elim a b]

/-- The domain is cut into the configurations of the cyclic orders: after renumbering the legs by
a permutation, each of its points is a configuration of `D`. -/
theorem domain_eq_iUnion {t s : ℕ} (D : Diagram (Fin t) (Fin s))
    (γ : ℝ → EuclideanSpace ℝ (Fin 3)) :
    knotTupleDomain γ =
      ⋃ σ : Equiv.Perm (Fin s), {c | (c.1 ∘ σ, c.2) ∈ D.knotConfigurationDomain γ} := by
  ext c
  have hpos : ∀ σ : Equiv.Perm (Fin s), knotPosition γ (c.1 ∘ σ, c.2) =
      knotPosition γ c ∘ Equiv.sumCongr (Equiv.refl _) σ := fun σ => by
    funext v
    rcases v with v | l <;> rfl
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hu, hc⟩
    have hinj : Function.Injective c.1 := fun a b h =>
      Sum.inr_injective (@hc (Sum.inr a) (Sum.inr b) (congrArg γ h))
    refine ⟨Tuple.sort c.1, fun l => hu _, ⟨List.finRange s, List.IsRotated.refl _, ?_⟩, ?_⟩
    · have hm := (Tuple.monotone_sort c.1).strictMono_of_injective
        (hinj.comp (Tuple.sort c.1).injective)
      exact (List.pairwise_lt_finRange s).imp fun h => hm h
    · rw [hpos]
      exact hc.comp (Equiv.injective _)
  · rintro ⟨σ, hu, -, hc⟩
    refine ⟨fun l => by simpa using hu (σ.symm l), ?_⟩
    rw [hpos] at hc
    exact (Function.Injective.of_comp_iff' _ (Equiv.bijective _)).1 hc

/-- With at most two legs there is one cyclic order. -/
theorem domain_eq_configurationDomain {t s : ℕ} (hs : s ≤ 2) (D : Diagram (Fin t) (Fin s))
    (γ : ℝ → EuclideanSpace ℝ (Fin 3)) :
    knotTupleDomain γ = D.knotConfigurationDomain γ := by
  refine Set.Subset.antisymm (fun c hc => ⟨hc.1, ?_, hc.2⟩) (knotConfigurationDomain_subset D γ)
  obtain ⟨σ, -, ⟨r, hr, hp⟩, -⟩ := Set.mem_iUnion.1 (domain_eq_iUnion D γ ▸ hc)
  refine ⟨r.map σ, (hr.map σ).trans ?_, List.pairwise_map.2 hp⟩
  clear hp hc hr r c D
  revert σ
  interval_cases s <;> decide

/-- The compactification is the union of the closures of the configurations in each cyclic
order. -/
theorem compactification_eq_iUnion {t s : ℕ} (D : Diagram (Fin t) (Fin s))
    (γ : ℝ → EuclideanSpace ℝ (Fin 3)) :
    knotCompactification t s γ = ⋃ σ : Equiv.Perm (Fin s),
      closure (knotBlowupMap γ '' {c | (c.1 ∘ σ, c.2) ∈ D.knotConfigurationDomain γ}) := by
  rw [knotCompactification, domain_eq_iUnion D γ, Set.image_iUnion, closure_iUnion_of_finite]

/-- On a knot the compactification of the configurations of `D` contains no configuration with
another cyclic order: it adds limits only. -/
theorem closure_configurationDomain_inter {t s : ℕ} (D : Diagram (Fin t) (Fin s))
    (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (hγ : Continuous γ)
    (hinj : ∀ a ∈ Set.Icc 0 (2 * Real.pi), ∀ b ∈ Set.Ico 0 (2 * Real.pi),
      γ a = γ b → a = b ∨ a = 2 * Real.pi ∧ b = 0) :
    closure (knotBlowupMap γ '' D.knotConfigurationDomain γ) ∩
        (knotBlowupMap γ '' knotTupleDomain γ) =
      knotBlowupMap γ '' D.knotConfigurationDomain γ := by
  refine Set.Subset.antisymm ?_ fun z hz =>
    ⟨subset_closure hz, Set.image_mono (knotConfigurationDomain_subset D γ) hz⟩
  rintro _ ⟨hz, c, hc, rfl⟩
  -- parameters in `[0, 2π]` in weak cyclic order, and their images in the sphere
  let K : Set (Fin s → ℝ) := {u | ∀ l, u l ∈ Set.Icc 0 (2 * Real.pi)} ∩
    ⋃ k : Fin (s + 1), {u | ((List.finRange s).rotate k).Pairwise fun a b => u a ≤ u b}
  have hK : IsCompact K := by
    have hbox : IsCompact {u : Fin s → ℝ | ∀ l, u l ∈ Set.Icc 0 (2 * Real.pi)} := by
      simpa [Set.pi] using isCompact_univ_pi fun _ : Fin s => isCompact_Icc
    refine hbox.inter_right (isClosed_iUnion_of_finite fun k => ?_)
    simp only [List.pairwise_iff_getElem, Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun hi =>
      isClosed_iInter fun hj => isClosed_iInter fun _ =>
        isClosed_le (continuous_apply _) (continuous_apply _)
  let F : (Fin s → ℝ) → Fin s → EuclideanSpace ℝ (Fin 4) := fun u l =>
    (Knot.stereoInv (γ (u l)) : EuclideanSpace ℝ (Fin 4))
  have hF : Continuous F := continuous_pi fun l => continuous_subtype_val.comp
    (Knot.continuous_stereoInv.comp (hγ.comp (continuous_apply l)))
  have hlegs : F c.1 ∈ F '' K := by
    refine closure_minimal (t := (fun z => fun l => z.1 (some (Sum.inr l))) ⁻¹' (F '' K)) ?_
      ((hK.image hF).isClosed.preimage (by fun_prop)) hz
    rintro _ ⟨d, ⟨hd, ⟨r, hr, hp⟩, -⟩, rfl⟩
    refine ⟨d.1, ⟨fun l => Set.Ico_subset_Icc_self (hd l), Set.mem_iUnion.2 ?_⟩, rfl⟩
    obtain ⟨n, hn⟩ := hr.symm
    rcases Nat.eq_zero_or_pos s with h | h
    · subst h
      exact ⟨0, by simp⟩
    · refine ⟨⟨n % s, (Nat.mod_lt _ h).trans (Nat.lt_succ_self s)⟩, ?_⟩
      have := List.rotate_mod (List.finRange s) n
      rw [List.length_finRange] at this
      simp only [Set.mem_ofPred_eq, this, hn]
      exact hp.imp le_of_lt
  obtain ⟨u, ⟨hu, huK⟩, hFu⟩ := hlegs
  obtain ⟨k, hk⟩ := Set.mem_iUnion.1 huK
  have hcases : ∀ l, u l = c.1 l ∨ u l = 2 * Real.pi ∧ c.1 l = 0 := fun l =>
    hinj _ (hu l) _ (hc.1 l) (Knot.stereoInv_injective (Subtype.ext (congrFun hFu l)))
  have hci : Function.Injective c.1 := fun a b h =>
    Sum.inr_injective (@hc.2 (Sum.inr a) (Sum.inr b) (congrArg γ h))
  set r := (List.finRange s).rotate k with hrdef
  have hrot : r.IsRotated (List.finRange s) := (List.IsRotated.forall _ _)
  have hnd : r.Nodup := List.nodup_rotate.2 (List.nodup_finRange s)
  refine ⟨c, ⟨hc.1, ?_, hc.2⟩, rfl⟩
  by_cases h0 : ∃ l, u l = 2 * Real.pi ∧ c.1 l = 0
  · obtain ⟨l₀, hl₀, hc₀⟩ := h0
    have hother : ∀ l, l ≠ l₀ → u l = c.1 l := fun l hl =>
      (hcases l).resolve_right fun h => hl (hci (h.2.trans hc₀.symm))
    obtain ⟨a, b, hab⟩ := List.append_of_mem (show l₀ ∈ r by simp [hrdef])
    have hk' : r.Pairwise fun a b => u a ≤ u b := hk
    rw [hab] at hk' hnd hrot
    simp only [List.pairwise_append, List.pairwise_cons] at hk'
    simp only [List.nodup_append, List.nodup_cons] at hnd
    have hb : b = [] := List.eq_nil_iff_forall_not_mem.2 fun x hx => by
      have hne : x ≠ l₀ := fun h => hnd.2.1.1 (h ▸ hx)
      have := hk'.2.1.1 x hx
      rw [hl₀, hother x hne] at this
      linarith [(hc.1 x).2]
    subst hb
    refine ⟨l₀ :: a, List.IsRotated.trans ?_ hrot, List.pairwise_cons.2 ⟨fun x hx => ?_, ?_⟩⟩
    · simpa using (List.isRotated_append (l := [l₀]) (l' := a))
    · rw [hc₀]
      exact lt_of_le_of_ne (hc.1 x).1 fun h =>
        hnd.2.2 x hx l₀ (by simp) (hci (h.symm.trans hc₀.symm))
    · refine (hk'.1.and hnd.1).imp_of_mem fun {x y} hx hy h => ?_
      rw [hother x fun e => hnd.2.2 x hx l₀ (by simp) e,
        hother y fun e => hnd.2.2 y hy l₀ (by simp) e] at h
      exact lt_of_le_of_ne h.1 fun e => h.2 (hci e)
  · push Not at h0
    have hu' : u = c.1 := funext fun l => (hcases l).resolve_right fun h => h0 l h.1 h.2
    subst hu'
    exact ⟨r, hrot, (List.Pairwise.and hk hnd).imp fun h => lt_of_le_of_ne h.1 fun e =>
      h.2 (hci e)⟩

/-- The unit circle meets every point once in a period. -/
theorem circle_eq_imp (a : ℝ) (ha : a ∈ Set.Icc 0 (2 * Real.pi)) (b : ℝ)
    (hb : b ∈ Set.Ico 0 (2 * Real.pi)) (h : circle a = circle b) :
    a = b ∨ a = 2 * Real.pi ∧ b = 0 := by
  have hpi := Real.pi_pos
  have hc : Real.cos a = Real.cos b := by simpa [circle] using congrArg (fun x => x 0) h
  have hs : Real.sin a = Real.sin b := by simpa [circle] using congrArg (fun x => x 1) h
  have h1 : Real.cos (a - b) = 1 := by
    rw [Real.cos_sub, hc, hs]
    linarith [Real.sin_sq_add_cos_sq b]
  obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff (a - b)).1 h1
  have hk2 : k < 2 := by
    by_contra hlt
    have : (2 : ℝ) ≤ k := by exact_mod_cast not_lt.1 hlt
    nlinarith [ha.2, hb.1]
  have hk0 : -1 < k := by
    by_contra hlt
    have : (k : ℝ) ≤ -1 := by exact_mod_cast not_lt.1 hlt
    nlinarith [ha.1, hb.2]
  obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
  · left
    simpa [sub_eq_zero, eq_comm] using hk
  · right
    simp at hk
    constructor <;> linarith [ha.2, hb.1]

theorem continuous_circle : Continuous circle := by
  unfold circle
  fun_prop

/-- The reversed tripod is in the compactification of all orders, not in that of the tripod's. -/
theorem reversed_not_mem_closure_configurationDomain :
    let c : (Fin 3 → ℝ) × (Fin 1 → EuclideanSpace ℝ (Fin 3)) :=
      (![2, 1, 0], ![EuclideanSpace.single 2 5])
    knotBlowupMap circle c ∈ knotCompactification 1 3 circle ∧
      knotBlowupMap circle c ∉
        closure (knotBlowupMap circle '' tripod.knotConfigurationDomain circle) := by
  intro c
  refine ⟨subset_closure ⟨c, reversed_mem_domain, rfl⟩, fun h => ?_⟩
  obtain ⟨d, hd, he⟩ := (closure_configurationDomain_inter tripod circle continuous_circle
    circle_eq_imp).subset ⟨h, c, reversed_mem_domain, rfl⟩
  refine reversed_not_mem_configurationDomain ?_
  convert hd using 1
  have hp : ∀ v, knotPosition circle d v = knotPosition circle c v := fun v =>
    Knot.stereoInv_injective (Subtype.ext (congrFun (congrArg Prod.fst he) (some v)))
  refine Prod.ext (funext fun l => ?_) (funext fun v => (hp (Sum.inl v)).symm)
  rcases circle_eq_imp _ (Set.Ico_subset_Icc_self (hd.1 l)) _ (reversed_mem_domain.1 l)
    (hp (Sum.inr l)) with e | ⟨e, -⟩
  · exact e.symm
  · exact absurd e (hd.1 l).2.ne

/-- Where two legs of the circle meet at parameter `0`, their direction is the tangent of the
knot. -/
theorem collision_direction
    (z : (Option (Fin 0 ⊕ Fin 2) → EuclideanSpace ℝ (Fin 4)) ×
      (Finset (Option (Fin 0 ⊕ Fin 2)) → Option (Fin 0 ⊕ Fin 2) → EuclideanSpace ℝ (Fin 4)))
    (hz : z ∈ knotCompactification 0 2 circle)
    (h0 : z.1 (some (Sum.inr 0)) = EuclideanSpace.single 0 1)
    (h1 : z.1 (some (Sum.inr 1)) = EuclideanSpace.single 0 1) :
    ∀ i : Fin 4, i ≠ 1 → z.2 {some (Sum.inr 0), some (Sum.inr 1)} (some (Sum.inr 0)) i = 0 := by
  let A : Finset (Option (Fin 0 ⊕ Fin 2)) := {some (Sum.inr 0), some (Sum.inr 1)}
  let a : Option (Fin 0 ⊕ Fin 2) := some (Sum.inr 0)
  let b : Option (Fin 0 ⊕ Fin 2) := some (Sum.inr 1)
  have key : ∀ w ∈ knotCompactification 0 2 circle,
      w.2 A a 2 = 0 ∧ w.2 A a 3 = 0 ∧
        w.2 A a 0 * (w.1 a 0 + w.1 b 0) + w.2 A a 1 * (w.1 a 1 + w.1 b 1) = 0 := by
    refine closure_minimal ?_ ((isClosed_eq (by fun_prop) continuous_const).inter
      ((isClosed_eq (by fun_prop) continuous_const).inter
        (isClosed_eq (by fun_prop) continuous_const)))
    rintro _ ⟨c, -, rfl⟩
    have hsph : ∀ u, (Knot.stereoInv (circle u) : EuclideanSpace ℝ (Fin 4)) =
        !₂[Real.cos u, Real.sin u, 0, 0] := fun u => by
      rw [Knot.stereoInv_of_norm_eq_one (norm_circle u)]
      ext i
      fin_cases i <;> simp [circle]
    obtain ⟨m, hm⟩ : ∃ m : ℝ, diagonalDirection A (spherePosition circle c) a =
        m • (spherePosition circle c a - spherePosition circle c b) := by
      let p := spherePosition circle c
      refine ⟨(Real.sqrt (∑ j ∈ A, ‖p j - (2 : ℝ)⁻¹ • (p a + p b)‖ ^ 2))⁻¹ * 2⁻¹, ?_⟩
      rw [diagonalDirection, if_pos (by simp [A, a]), mul_smul]
      simp only [show A.card = 2 by simp [A], Nat.cast_ofNat,
        show ∑ l ∈ A, spherePosition circle c l = p a + p b from Finset.sum_pair (by simp)]
      module
    have ha : spherePosition circle c a = !₂[Real.cos (c.1 0), Real.sin (c.1 0), 0, 0] :=
      hsph _
    have hb : spherePosition circle c b = !₂[Real.cos (c.1 1), Real.sin (c.1 1), 0, 0] :=
      hsph _
    show diagonalDirection A (spherePosition circle c) a 2 = 0 ∧
      diagonalDirection A (spherePosition circle c) a 3 = 0 ∧
      diagonalDirection A (spherePosition circle c) a 0 *
          (spherePosition circle c a 0 + spherePosition circle c b 0) +
        diagonalDirection A (spherePosition circle c) a 1 *
          (spherePosition circle c a 1 + spherePosition circle c b 1) = 0
    rw [hm, ha, hb]
    refine ⟨by simp, by simp, ?_⟩
    simp
    linear_combination m * (Real.sin_sq_add_cos_sq (c.1 0) - Real.sin_sq_add_cos_sq (c.1 1))
  obtain ⟨k2, k3, k0⟩ := key z hz
  rw [show a = some (Sum.inr 0) from rfl, show b = some (Sum.inr 1) from rfl, h0, h1] at k0
  intro i hi
  fin_cases i
  · simp at k0
    exact k0
  · exact absurd rfl hi
  · exact k2
  · exact k3

/-- The vertices of a restricted configuration, all taken as free points. -/
def freeVertices (t s : ℕ) : Option (Fin t ⊕ Fin s) ≃ Option (Fin (t + s) ⊕ Fin 0) :=
  (finSumFinEquiv.trans (Equiv.sumEmpty _ _).symm).optionCongr

/-- The restricted compactification lies in the compactified configurations of space of all the
vertices, which is the compactification with no leg. -/
theorem compactification_subset_unrestricted {t s : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin 3))
    (z : (Option (Fin t ⊕ Fin s) → EuclideanSpace ℝ (Fin 4)) ×
      (Finset (Option (Fin t ⊕ Fin s)) → Option (Fin t ⊕ Fin s) → EuclideanSpace ℝ (Fin 4)))
    (hz : z ∈ knotCompactification t s γ) :
    ∃ w ∈ knotCompactification (t + s) 0 γ, z = (fun v => w.1 (freeVertices t s v),
      fun A v => w.2 (A.map (freeVertices t s).toEmbedding) (freeVertices t s v)) := by
  let e := freeVertices t s
  let R : (Option (Fin (t + s) ⊕ Fin 0) → EuclideanSpace ℝ (Fin 4)) ×
      (Finset (Option (Fin (t + s) ⊕ Fin 0)) → Option (Fin (t + s) ⊕ Fin 0) →
        EuclideanSpace ℝ (Fin 4)) →
      (Option (Fin t ⊕ Fin s) → EuclideanSpace ℝ (Fin 4)) ×
        (Finset (Option (Fin t ⊕ Fin s)) → Option (Fin t ⊕ Fin s) → EuclideanSpace ℝ (Fin 4)) :=
    fun w => (fun v => w.1 (e v), fun A v => w.2 (A.map e.toEmbedding) (e v))
  have hR : Continuous R := by fun_prop
  have hmem : ∀ w ∈ closure (knotBlowupMap γ '' knotTupleDomain γ),
      w ∈ R '' knotCompactification (t + s) 0 γ := by
    refine closure_minimal ?_ ((isCompact_compactification (t + s) 0 γ).image hR).isClosed
    rintro _ ⟨c, hc, rfl⟩
    let d : (Fin 0 → ℝ) × (Fin (t + s) → EuclideanSpace ℝ (Fin 3)) :=
      (Fin.elim0, fun i => knotPosition γ c (finSumFinEquiv.symm i))
    have hd : d ∈ knotTupleDomain γ := by
      refine ⟨fun l => l.elim0, ?_⟩
      rintro (i | l) (j | m) h
      · exact congrArg Sum.inl (finSumFinEquiv.symm.injective (hc.2 h))
      · exact m.elim0
      · exact l.elim0
      · exact l.elim0
    have hp : ∀ v, spherePosition γ d (e v) = spherePosition γ c v := by
      rintro (_ | v)
      · rfl
      · have h : e (some v) = some (Sum.inl (finSumFinEquiv v)) := rfl
        simp [h, spherePosition, knotPosition, d]
    refine ⟨knotBlowupMap γ d, subset_closure ⟨d, hd, rfl⟩,
      Prod.ext (funext hp) (funext fun A => funext fun v => ?_)⟩
    simp [R, knotBlowupMap, diagonalDirection, Finset.sum_map, hp]
  obtain ⟨w, hw, rfl⟩ := hmem z hz
  exact ⟨w, hw, rfl⟩

end Jacobi.KnotCompactificationSanity

end
