/-
Tests for the rotational Gauss code of a plane diagram.
-/
import Canon.Hennings.Reading
import Canon.Lemmas.Hennings.Reading
import Canon.Lemmas.ComplementaryLemmas.HenningsReading.Exists
import Canon.Lemmas.Diagram.TangentAngle
import Canon.Lemmas.Diagram.OverlappingCircles
import Canon.Lemmas.Diagram.ClaspedCircles

/-!
# Tests for the reading of a plane diagram

* Existence: every plane diagram has a reading from every choice of base points
  (`Hennings.exists_isRotationalGaussCode_from`).
* Uniqueness: the diagram and its base points determine the Whitney degrees, and they determine
  the types of the crossings and the lists of passages up to the numbering of the crossings
  (`Hennings.IsRotationalGaussCode.unique`).
* Counting: the crossings of a reading are those of the diagram, and every crossing is passed
  exactly once over and once under (`Hennings.IsRotationalGaussCode.crossingNumber_eq`,
  `Hennings.IsRotationalGaussCode.sum_countP_crossing`,
  `Hennings.IsRotationalGaussCode.sum_countP`, `Hennings.IsRotationalGaussCode.sum_length`).
* The empty diagram has the empty code, and the round circle `t ↦ (cos t, sin t)`, from any base
  point, has Whitney degree `1` and no passage.
* The figure eight `t ↦ (cos t, sin 2t)` read from the parameter `0`, where it points upwards:
  when the branch through `π / 2` is the overcrossing, the crossing is positive, the Whitney
  degree is `0`, and the curve passes over the crossing after one half-turn and under it after
  one half-turn backwards; when it is the undercrossing, the crossing is negative and the
  passages are under, then over.  These are the codes whose scalars are `λ(v)` and `λ(v⁻¹)` in a
  ribbon Hopf algebra.  No other code is a reading of these diagrams.  Read from another point
  before the first passage, also where it points downwards, the figure eight has the same code.
  Read from the parameter `π`, the passages come in the other order.
* Two overlapping circles, the second passing over the first at both crossings, a diagram of a
  link with two components: every crossing has a branch that points downwards, so the types of
  the crossings in the reading are opposite to their signs for the directions of the circles.
* The same two circles clasped, the second passing over the first at the upper crossing and
  under it at the lower one: a diagram of the Hopf link, whose two negative crossings are both
  read as positive (`Hennings.isRotationalGaussCode_claspedCircles`).
-/

namespace Hennings

open Real Diagram

open scoped Manifold

section General

variable {n m m' : ℕ} {D : PlaneDiagram n} {b : Fin n → ℝ}

/-- Existence. Every plane diagram has a reading from every choice of base points. -/
theorem exists_isRotationalGaussCode_from (D : PlaneDiagram n) (b : Fin n → ℝ) :
    ∃ (m : ℕ) (pos : Fin m → Bool) (W : Fin n → ℤ) (code : Fin n → List (Fin m × Bool × ℤ)),
      IsRotationalGaussCode D b pos W code :=
  ComplementaryLemmas.HenningsReading.exists_reading D b

/-- Uniqueness. The reading of a diagram from given base points is unique up to the numbering of
the crossings: two readings have the same Whitney degrees, and a bijection between the numbers
of the crossings carries the types of the crossings and the lists of passages of one to those of
the other.  So the choices of the angle, of the numbering and of the list of parameters in the
definition do not matter. -/
theorem IsRotationalGaussCode.unique {pos : Fin m → Bool} {pos' : Fin m' → Bool} {W W' : Fin n → ℤ}
    {code : Fin n → List (Fin m × Bool × ℤ)} {code' : Fin n → List (Fin m' × Bool × ℤ)}
    (h : IsRotationalGaussCode D b pos W code) (h' : IsRotationalGaussCode D b pos' W' code') :
    W' = W ∧ ∃ σ : Fin m ≃ Fin m', (∀ c, pos' (σ c) = pos c) ∧
      ∀ i, code' i = (code i).map fun p => (σ p.1, p.2) := by
  obtain ⟨θ, pt, par, hθ, hinj, hrange, hpar, hpos⟩ := h
  obtain ⟨θ', pt', par', hθ', hinj', hrange', hpar', hpos'⟩ := h'
  have hθeq : θ' = θ := funext fun i =>
    Diagram.angle_unique (D.deriv_ne_zero i) (hθ' i).1.1 (hθ i).1.1 (hθ' i).1.2 (hθ i).1.2
      ⟨(hθ' i).2.1, (hθ' i).2.2.1⟩ ⟨(hθ i).2.1, (hθ i).2.2.1⟩
  subst hθeq
  have hW : W' = W := funext fun i => by
    have h1 : 2 * π * (W' i : ℝ) = 2 * π * W i := (hθ' i).2.2.2.symm.trans (hθ i).2.2.2
    exact_mod_cast mul_left_cancel₀ (by positivity) h1
  have hpareq : par' = par := funext fun i =>
    List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => absurd h1 (lt_asymm h2))
      (hpar' i).1 (hpar i).1
      ((List.perm_ext_iff_of_nodup (hpar' i).1.nodup (hpar i).1.nodup).2 fun u => by
        rw [(hpar' i).2.1, (hpar i).2.1])
  subst hpareq
  have hex : ∀ c, ∃ c', pt' c' = pt c := fun c => by
    have hc : pt c ∈ Set.range pt' := by
      rw [hrange', ← hrange]
      exact ⟨c, rfl⟩
    exact hc
  choose σf hσf using hex
  have hσinj : Function.Injective σf := fun c₁ c₂ hc =>
    hinj (by rw [← hσf c₁, ← hσf c₂, hc])
  have hσsurj : Function.Surjective σf := fun c' => by
    have hc : pt' c' ∈ Set.range pt := by
      rw [hrange, ← hrange']
      exact ⟨c', rfl⟩
    obtain ⟨c, hc⟩ := hc
    exact ⟨c, hinj' (by rw [hσf, hc])⟩
  have hcode : ∀ i, code' i = (code i).map fun p => (σf p.1, p.2) := fun i =>
    forall₂_eq_map (fun u p p' hp hp' => by
      refine Prod.ext (hinj' ?_) (Prod.ext ?_ ?_)
      · rw [hσf, ← hp.1, ← hp'.1]
      · exact Bool.eq_iff_iff.2 (hp'.2.1.trans hp.2.1.symm)
      · exact hp'.2.2.trans hp.2.2.symm) (hpar i).2.2 (hpar' i).2.2
  refine ⟨hW, Equiv.ofBijective σf ⟨hσinj, hσsurj⟩, fun c => ?_, hcode⟩
  have hsum : ∀ i, (((code' i).filter fun p => p.1 = σf c).map fun p => p.2.2).sum =
      (((code i).filter fun p => p.1 = c).map fun p => p.2.2).sum := fun i => by
    rw [hcode i, List.filter_map, List.map_map]
    have hfun : ((fun p : Fin m' × Bool × ℤ => decide (p.1 = σf c)) ∘
        fun p : Fin m × Bool × ℤ => (σf p.1, p.2)) = fun p => decide (p.1 = c) := by
      funext p
      simp [hσinj.eq_iff]
    rw [hfun]
    rfl
  have h2 := hpos' (σf c)
  rw [hσf c] at h2
  simp only [hsum] at h2
  exact Bool.eq_iff_iff.2 (h2.trans (hpos c).symm)

section Counting

variable {pos : Fin m → Bool} {W : Fin n → ℤ} {code : Fin n → List (Fin m × Bool × ℤ)}

/-- Property. In a reading every crossing is passed exactly once over and exactly once under:
for a crossing `c` and each of the two kinds, the codes of the components list exactly one
passage through `c` of that kind. -/
theorem IsRotationalGaussCode.sum_countP_crossing (h : IsRotationalGaussCode D b pos W code)
    (c : Fin m) (o : Bool) :
    ∑ i, (code i).countP (fun p => p.1 = c ∧ p.2.1 = o) = 1 := by
  obtain ⟨θ, pt, par, -, hinj, hrange, hpar, -⟩ := h
  exact sum_countP_passages hinj hrange hpar c o

/-- Property. For each of the two kinds, the number of passages of that kind listed in the code
is the number of crossings. -/
theorem IsRotationalGaussCode.sum_countP (h : IsRotationalGaussCode D b pos W code) (o : Bool) :
    ∑ i, (code i).countP (fun p => p.2.1 == o) = m := by
  have key : ∀ l : List (Fin m × Bool × ℤ), l.countP (fun p => p.2.1 == o) =
      ∑ c : Fin m, l.countP (fun p => p.1 = c ∧ p.2.1 = o) := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.countP_cons, ih]
      simp only [List.countP_cons, Finset.sum_add_distrib]
      congr 1
      by_cases ho : a.2.1 = o
      · simp [ho]
      · simp [ho]
  simp only [key]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun c _ => h.sum_countP_crossing c o]
  simp

/-- Property. In a reading every crossing is passed exactly twice: the lists of passages of the
components have `2 m` entries in all, for `m` crossings. -/
theorem IsRotationalGaussCode.sum_length (h : IsRotationalGaussCode D b pos W code) :
    ∑ i, (code i).length = 2 * m := by
  have h1 := h.sum_countP true
  have h2 := h.sum_countP false
  have hlen : ∀ i, (code i).length = (code i).countP (fun p => p.2.1 == true) +
      (code i).countP (fun p => p.2.1 == false) := fun i => by
    rw [List.length_eq_countP_add_countP (fun p => p.2.1 == true) (l := code i)]
    congr 2
    funext p
    cases p.2.1 <;> rfl
  rw [Finset.sum_congr rfl fun i _ => hlen i, Finset.sum_add_distrib, h1, h2, two_mul]

/-- Property. The crossings of a reading are the crossings of the diagram: their number `m` is
the crossing number of the diagram. -/
theorem IsRotationalGaussCode.crossingNumber_eq (h : IsRotationalGaussCode D b pos W code) :
    D.crossingNumber = m := by
  obtain ⟨θ, pt, par, -, hinj, hrange, -, -⟩ := h
  rw [PlaneDiagram.crossingNumber, ← hrange, ← Set.image_univ, Set.ncard_image_of_injective _ hinj,
    Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

end Counting

end General

/-! ### The empty diagram and the round circle -/

/-- Value. The empty diagram has exactly one reading, the empty code: there is no crossing. -/
theorem isRotationalGaussCode_empty_iff (D : PlaneDiagram 0) (b : Fin 0 → ℝ) {m : ℕ}
    (pos : Fin m → Bool) (W : Fin 0 → ℤ) (code : Fin 0 → List (Fin m × Bool × ℤ)) :
    IsRotationalGaussCode D b pos W code ↔ m = 0 := by
  constructor
  · rintro ⟨θ, pt, par, -, -, hrange, -, -⟩
    rw [D.crossings_of_isEmpty, Set.range_eq_empty_iff] at hrange
    by_contra hm
    exact hrange.false ⟨0, Nat.pos_of_ne_zero hm⟩
  · rintro rfl
    refine ⟨fun i => i.elim0, fun c => c.elim0, fun i => i.elim0, fun i => i.elim0,
      fun c => c.elim0, ?_, fun i => i.elim0, fun c => c.elim0⟩
    rw [D.crossings_of_isEmpty, Set.range_eq_empty_iff]
    infer_instance

/-- Value. The round circle `t ↦ (cos t, sin t)`, which is run counterclockwise, has from any
base point exactly one reading: it has no crossing, its Whitney degree is `1` and its list of
passages is empty. -/
theorem isRotationalGaussCode_roundCircle_iff (D : PlaneDiagram 1)
    (hD : ∀ t, D 0 t = !₂[cos t, sin t]) (b : Fin 1 → ℝ) {m : ℕ} (pos : Fin m → Bool)
    (W : Fin 1 → ℤ) (code : Fin 1 → List (Fin m × Bool × ℤ)) :
    IsRotationalGaussCode D b pos W code ↔ m = 0 ∧ W 0 = 1 ∧ code 0 = [] := by
  obtain rfl := D.eq_roundCircle hD
  have hpi := pi_pos
  constructor
  · rintro ⟨θ, pt, par, hθ, -, hrange, hpar, -⟩
    have hm : m = 0 := by
      rw [crossings_roundCircle, Set.range_eq_empty_iff] at hrange
      by_contra hm
      exact hrange.false ⟨0, Nat.pos_of_ne_zero hm⟩
    refine ⟨hm, ?_, ?_⟩
    · have hcs : ∀ t, cos (θ 0 t) = cos (t + π / 2) ∧ sin (θ 0 t) = sin (t + π / 2) :=
        fun t => cos_sin_eq_of_smul_eq (norm_ne_zero_iff.2 (roundCircle.deriv_ne_zero 0 t))
          (((hθ 0).1.2 t).symm.trans (deriv_roundCircle_eq_smul 0 t))
      have hcst := sub_eq_sub_of_cos_eq_of_sin_eq (hθ 0).1.1 (by fun_prop : Continuous
        fun t : ℝ => t + π / 2) (fun t => (hcs t).1) (fun t => (hcs t).2) (b 0 + 2 * π) (b 0)
      have h1 : 2 * π * (W 0 : ℝ) = 2 * π * 1 := by
        rw [← (hθ 0).2.2.2]
        linarith
      exact_mod_cast mul_left_cancel₀ (by positivity) h1
    · have hnil : par 0 = [] := List.eq_nil_iff_forall_not_mem.2 fun u hu => by
        have h2 := ((hpar 0).2.1 u).1 hu
        rw [crossings_roundCircle] at h2
        exact h2.2.2
      have h3 := (hpar 0).2.2
      rw [hnil] at h3
      exact List.forall₂_nil_left_iff.1 h3
  · rintro ⟨rfl, hW, hcode⟩
    refine ⟨fun _ t => t + π / 2 - ⌊(b 0 + π / 2) / (2 * π)⌋ * (2 * π), fun c => c.elim0,
      fun _ => [], fun i => ?_, fun c => c.elim0, ?_, fun i => ?_, fun c => c.elim0⟩
    · obtain rfl := Subsingleton.elim 0 i
      refine ⟨⟨by fun_prop, fun t => ?_⟩, ?_, ?_, ?_⟩
      · rw [cos_sub_int_mul_two_pi, sin_sub_int_mul_two_pi]
        exact deriv_roundCircle_eq_smul 0 t
      · have := Int.floor_le ((b 0 + π / 2) / (2 * π))
        rw [le_div_iff₀ (by positivity)] at this
        linarith
      · have := Int.lt_floor_add_one ((b 0 + π / 2) / (2 * π))
        rw [div_lt_iff₀ (by positivity)] at this
        linarith
      · rw [hW]
        push_cast
        ring
    · rw [crossings_roundCircle, Set.range_eq_empty_iff]
      infer_instance
    · obtain rfl := Subsingleton.elim 0 i
      refine ⟨List.Pairwise.nil, fun u => ?_, ?_⟩
      · rw [crossings_roundCircle]
        simp
      · rw [hcode]
        exact List.Forall₂.nil

/-- Example. The round circle is a plane diagram: there is a diagram with one component drawn on
`t ↦ (cos t, sin t)`, and from every base point it has the reading without crossings, with
Whitney degree `1` and no passage. -/
theorem exists_isRotationalGaussCode_roundCircle :
    ∃ D : PlaneDiagram 1, (∀ t, D 0 t = !₂[cos t, sin t]) ∧
      ∀ b : Fin 1 → ℝ,
        IsRotationalGaussCode D b (fun c : Fin 0 => c.elim0) (fun _ => 1) (fun _ => []) :=
  ⟨roundCircle, roundCircle_apply 0, fun b =>
    (isRotationalGaussCode_roundCircle_iff roundCircle (roundCircle_apply 0) b _ _ _).2
      ⟨rfl, rfl, rfl⟩⟩

/-! ### The figure eight -/

/-- The parameters `3π / 2` and `π / 2` are different points of the circle. -/
theorem not_sameParam_three_pi_div_two (i j : Fin 1) :
    ¬ SameParam i j (3 * π / 2) (π / 2) := by
  rintro ⟨_, k, hk⟩
  have hpos := pi_pos
  have h' : π * 1 = π * (2 * k) := by linarith
  have h2 : (1 : ℝ) = 2 * k := mul_left_cancel₀ hpos.ne' h'
  have h3 : (1 : ℤ) = 2 * k := by exact_mod_cast h2
  omega

/-- Example. The figure eight `t ↦ (cos t, sin 2t)` with the branch through the parameter
`π / 2` over the branch through `3π / 2`, read from a point before the first passage: its crossing
is positive, its Whitney degree is `0`, and it passes over the crossing after one half-turn and
then under it after one half-turn backwards.  It does not matter whether the figure eight points
upwards at the base point, as at the parameter `0`, or downwards, as at the parameter `π / 3`. -/
theorem isRotationalGaussCode_figureEight_of_mem (D : PlaneDiagram 1)
    (hD : ∀ t, D 0 t = !₂[cos t, sin (2 * t)]) (ho : D.IsOver 0 (π / 2)) {s : ℝ}
    (hs : s ∈ Set.Icc 0 (π / 2)) :
    IsRotationalGaussCode D (fun _ => s) (fun _ : Fin 1 => true) (fun _ => 0)
      (fun _ => [(0, true, 1), (0, false, -1)]) := by
  obtain rfl := Knot.eq_curlDiagram D hD ho
  have hpi := pi_pos
  obtain ⟨hs₀, hs₁⟩ := hs
  refine ⟨fun _ => Knot.curlAngle, fun _ => 0, fun _ => [π / 2, 3 * π / 2], fun i => ?_,
    Function.injective_of_subsingleton _, ?_, fun i => ?_, fun c => ?_⟩
  · have h₀ := Complex.arg_nonneg_iff.2 (show 0 ≤ (⟨2 * cos (2 * s), sin s⟩ : ℂ).im from
      sin_nonneg_of_nonneg_of_le_pi hs₀ (by linarith))
    have h₁ := Complex.arg_le_pi ⟨2 * cos (2 * s), sin s⟩
    refine ⟨⟨Knot.continuous_curlAngle, Knot.deriv_curlDiagram_eq_smul i⟩, ?_, ?_, ?_⟩
    · exact add_nonneg (by positivity) h₀
    · show π / 2 + _ < _
      linarith
    · show Knot.curlAngle (s + 2 * π) - Knot.curlAngle s = 2 * π * ((0 : ℤ) : ℝ)
      rw [Knot.curlAngle_add_two_pi]
      simp
  · rw [Knot.crossings_curlDiagram]
    ext p
    simp
  · obtain rfl := Subsingleton.elim 0 i
    refine ⟨?_, fun u => ?_, ?_⟩
    · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq,
        false_imp_iff, implies_true, List.Pairwise.nil, and_true]
      linarith
    · rw [Knot.crossings_curlDiagram]
      simp only [List.mem_cons, List.not_mem_nil, or_false, Set.mem_singleton_iff]
      constructor
      · rintro (rfl | rfl)
        · exact ⟨hs₁, by linarith, Knot.curlDiagram_pi_div_two⟩
        · exact ⟨by linarith, by linarith, Knot.curlDiagram_three_pi_div_two⟩
      · rintro ⟨h0, h1, h2⟩
        by_cases hu : u < 2 * π
        · exact (Knot.curlDiagram_eq_zero_iff (hs₀.trans h0) hu).1 h2
        · have h3 : Knot.curlDiagram 0 (u - 2 * π) = 0 := by
            rw [← Knot.curlDiagram.periodic 0, sub_add_cancel, h2]
          rcases (Knot.curlDiagram_eq_zero_iff (by linarith) (by linarith)).1 h3 with h | h <;>
            linarith
    · refine List.Forall₂.cons ⟨Knot.curlDiagram_pi_div_two, ?_, ?_⟩
        (List.Forall₂.cons ⟨Knot.curlDiagram_three_pi_div_two, ?_, ?_⟩ List.Forall₂.nil)
      · simp [Knot.curlDiagram_isOver_pi_div_two]
      · exact Knot.floor_curlAngle_pi_div_two.symm
      · simp [Knot.curlDiagram_not_isOver_three_pi_div_two]
      · exact Knot.floor_curlAngle_three_pi_div_two.symm
  · obtain rfl := Subsingleton.elim 0 c
    simp [Knot.localWrithe_curlDiagram]

/-- Example. The same figure eight read from the parameter `0`.  This is the code of the curl whose
scalar is `λ(v)` in a ribbon Hopf algebra. -/
theorem isRotationalGaussCode_figureEight (D : PlaneDiagram 1)
    (hD : ∀ t, D 0 t = !₂[cos t, sin (2 * t)]) (ho : D.IsOver 0 (π / 2)) :
    IsRotationalGaussCode D (fun _ => 0) (fun _ : Fin 1 => true) (fun _ => 0)
      (fun _ => [(0, true, 1), (0, false, -1)]) :=
  isRotationalGaussCode_figureEight_of_mem D hD ho ⟨le_rfl, by positivity⟩

/-- Example. The same figure eight read from the parameter `π`, where it points upwards as well:
the passage through `3π / 2` comes first, so the curve passes under the crossing after one
half-turn backwards and then over it after one half-turn. -/
theorem isRotationalGaussCode_figureEight_pi (D : PlaneDiagram 1)
    (hD : ∀ t, D 0 t = !₂[cos t, sin (2 * t)]) (ho : D.IsOver 0 (π / 2)) :
    IsRotationalGaussCode D (fun _ => π) (fun _ : Fin 1 => true) (fun _ => 0)
      (fun _ => [(0, false, -1), (0, true, 1)]) := by
  obtain rfl := Knot.eq_curlDiagram D hD ho
  have hpi := pi_pos
  have hbase : Knot.curlAngle π = π / 2 := by
    have h : (⟨2 * cos (2 * π), sin π⟩ : ℂ) = ((2 : ℝ) : ℂ) := by
      apply Complex.ext <;> simp
    rw [Knot.curlAngle, h, Complex.arg_ofReal_of_nonneg (by norm_num), add_zero]
  have hper : ∀ t, Knot.curlDiagram 0 (t + 2 * π) = Knot.curlDiagram 0 t :=
    Knot.curlDiagram.periodic 0
  refine ⟨fun _ => Knot.curlAngle, fun _ => 0, fun _ => [3 * π / 2, π / 2 + 2 * π], fun i => ?_,
    Function.injective_of_subsingleton _, ?_, fun i => ?_, fun c => ?_⟩
  · refine ⟨⟨Knot.continuous_curlAngle, Knot.deriv_curlDiagram_eq_smul i⟩, ?_, ?_, ?_⟩
    · show 0 ≤ Knot.curlAngle π
      rw [hbase]
      positivity
    · show Knot.curlAngle π < 2 * π
      rw [hbase]
      linarith
    · show Knot.curlAngle (π + 2 * π) - Knot.curlAngle π = 2 * π * ((0 : ℤ) : ℝ)
      rw [Knot.curlAngle_add_two_pi]
      simp
  · rw [Knot.crossings_curlDiagram]
    ext p
    simp
  · obtain rfl := Subsingleton.elim 0 i
    refine ⟨?_, fun u => ?_, ?_⟩
    · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq,
        false_imp_iff, implies_true, List.Pairwise.nil, and_true]
      linarith
    · rw [Knot.crossings_curlDiagram]
      simp only [List.mem_cons, List.not_mem_nil, or_false, Set.mem_singleton_iff]
      constructor
      · rintro (rfl | rfl)
        · exact ⟨by linarith, by linarith, Knot.curlDiagram_three_pi_div_two⟩
        · exact ⟨by linarith, by linarith, (hper _).trans Knot.curlDiagram_pi_div_two⟩
      · rintro ⟨h0, h1, h2⟩
        by_cases hu : u < 2 * π
        · rcases (Knot.curlDiagram_eq_zero_iff (by linarith) hu).1 h2 with h | h
          · linarith
          · exact .inl h
        · rcases (Knot.curlDiagram_eq_zero_iff (u := u - 2 * π) (by linarith) (by linarith)).1
            (by rw [← hper, sub_add_cancel, h2]) with h | h
          · exact .inr (by linarith)
          · linarith
    · refine List.Forall₂.cons ⟨Knot.curlDiagram_three_pi_div_two, ?_, ?_⟩
        (List.Forall₂.cons ⟨(hper _).trans Knot.curlDiagram_pi_div_two, ?_, ?_⟩ List.Forall₂.nil)
      · simp [Knot.curlDiagram_not_isOver_three_pi_div_two]
      · exact Knot.floor_curlAngle_three_pi_div_two.symm
      · simp [PlaneDiagram.isOver_periodic, Knot.curlDiagram_isOver_pi_div_two]
      · show (1 : ℤ) = ⌊Knot.curlAngle (π / 2 + 2 * π) / π⌋
        rw [Knot.curlAngle_add_two_pi, Knot.floor_curlAngle_pi_div_two]
  · obtain rfl := Subsingleton.elim 0 c
    simp [Knot.localWrithe_curlDiagram]

/-- Example. The figure eight `t ↦ (cos t, sin 2t)` with the branch through the parameter
`π / 2` under the branch through `3π / 2`, read from the parameter `0`: its crossing is
negative, its Whitney degree is `0`, and it passes under the crossing after one half-turn and
then over it after one half-turn backwards.  This is the code of the curl whose scalar is
`λ(v⁻¹)` in a ribbon Hopf algebra. -/
theorem isRotationalGaussCode_figureEight_mirror (D : PlaneDiagram 1)
    (hD : ∀ t, D 0 t = !₂[cos t, sin (2 * t)]) (ho : ¬ D.IsOver 0 (π / 2)) :
    IsRotationalGaussCode D (fun _ => 0) (fun _ : Fin 1 => false) (fun _ => 0)
      (fun _ => [(0, false, 1), (0, true, -1)]) := by
  obtain rfl := Knot.eq_mirror_curlDiagram D hD ho
  have hpi := pi_pos
  refine ⟨fun _ => Knot.curlAngle, fun _ => 0, fun _ => [π / 2, 3 * π / 2], fun i => ?_,
    Function.injective_of_subsingleton _, ?_, fun i => ?_, fun c => ?_⟩
  · refine ⟨⟨Knot.continuous_curlAngle, Knot.deriv_curlDiagram_eq_smul i⟩, ?_, ?_, ?_⟩
    · show 0 ≤ Knot.curlAngle 0
      rw [Knot.curlAngle_zero]
      positivity
    · show Knot.curlAngle 0 < 2 * π
      rw [Knot.curlAngle_zero]
      linarith
    · show Knot.curlAngle (0 + 2 * π) - Knot.curlAngle 0 = 2 * π * ((0 : ℤ) : ℝ)
      rw [Knot.curlAngle_add_two_pi]
      simp
  · rw [PlaneDiagram.crossings_mirror, Knot.crossings_curlDiagram]
    ext p
    simp
  · obtain rfl := Subsingleton.elim 0 i
    refine ⟨?_, fun u => ?_, ?_⟩
    · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq,
        false_imp_iff, implies_true, List.Pairwise.nil, and_true]
      linarith
    · rw [PlaneDiagram.crossings_mirror, Knot.crossings_curlDiagram]
      simp only [List.mem_cons, List.not_mem_nil, or_false, Set.mem_singleton_iff, zero_add]
      constructor
      · rintro (rfl | rfl)
        · exact ⟨by positivity, by linarith, Knot.curlDiagram_pi_div_two⟩
        · exact ⟨by positivity, by linarith, Knot.curlDiagram_three_pi_div_two⟩
      · rintro ⟨h0, h1, h2⟩
        exact (Knot.curlDiagram_eq_zero_iff h0 h1).1 h2
    · refine List.Forall₂.cons ⟨Knot.curlDiagram_pi_div_two, ?_, ?_⟩
        (List.Forall₂.cons ⟨Knot.curlDiagram_three_pi_div_two, ?_, ?_⟩ List.Forall₂.nil)
      · simp [PlaneDiagram.mirror_over_iff, Knot.curlDiagram_isOver_pi_div_two]
      · exact Knot.floor_curlAngle_pi_div_two.symm
      · simp only [PlaneDiagram.mirror_over_iff, true_iff]
        exact ⟨⟨0, π / 2, Knot.curlDiagram_three_pi_div_two.trans
          Knot.curlDiagram_pi_div_two.symm, not_sameParam_three_pi_div_two 0 0⟩,
          Knot.curlDiagram_not_isOver_three_pi_div_two⟩
      · exact Knot.floor_curlAngle_three_pi_div_two.symm
  · obtain rfl := Subsingleton.elim 0 c
    simp [PlaneDiagram.localWrithe_mirror, Knot.localWrithe_curlDiagram]

/-- Example. The figure eight with the branch through `π / 2` over is a plane diagram: there is
a diagram with one component drawn on `t ↦ (cos t, sin 2t)` whose branch through `π / 2` is the
overcrossing, and read from the parameter `0` it has a positive crossing, Whitney degree `0` and
the passages over after one half-turn, then under after one half-turn backwards. -/
theorem exists_isRotationalGaussCode_figureEight :
    ∃ D : PlaneDiagram 1, (∀ t, D 0 t = !₂[cos t, sin (2 * t)]) ∧ D.IsOver 0 (π / 2) ∧
      IsRotationalGaussCode D (fun _ => 0) (fun _ : Fin 1 => true) (fun _ => 0)
        (fun _ => [(0, true, 1), (0, false, -1)]) :=
  ⟨Knot.curlDiagram, Knot.curlDiagram_apply 0, Knot.curlDiagram_isOver_pi_div_two,
    isRotationalGaussCode_figureEight _ (Knot.curlDiagram_apply 0)
      Knot.curlDiagram_isOver_pi_div_two⟩

/-- Example. The figure eight with the branch through `π / 2` under is a plane diagram as well:
there is a diagram with one component drawn on `t ↦ (cos t, sin 2t)` whose branch through
`π / 2` is the undercrossing, and read from the parameter `0` it has a negative crossing,
Whitney degree `0` and the passages under after one half-turn, then over after one half-turn
backwards. -/
theorem exists_isRotationalGaussCode_figureEight_mirror :
    ∃ D : PlaneDiagram 1, (∀ t, D 0 t = !₂[cos t, sin (2 * t)]) ∧ ¬ D.IsOver 0 (π / 2) ∧
      IsRotationalGaussCode D (fun _ => 0) (fun _ : Fin 1 => false) (fun _ => 0)
        (fun _ => [(0, false, 1), (0, true, -1)]) :=
  ⟨Knot.curlDiagram.mirror, Knot.curlDiagram_apply 0,
    fun h => h.2 Knot.curlDiagram_isOver_pi_div_two,
    isRotationalGaussCode_figureEight_mirror _ (Knot.curlDiagram_apply 0)
      fun h => h.2 Knot.curlDiagram_isOver_pi_div_two⟩

/-- Uniqueness. The figure eight with the branch through `π / 2` over, read from the parameter
`0`, has no other reading: the crossing is positive, the Whitney degree is `0` and the passages
are over after one half-turn, then under after one half-turn backwards. -/
theorem isRotationalGaussCode_figureEight_iff (D : PlaneDiagram 1)
    (hD : ∀ t, D 0 t = !₂[cos t, sin (2 * t)]) (ho : D.IsOver 0 (π / 2)) (pos : Fin 1 → Bool)
    (W : Fin 1 → ℤ) (code : Fin 1 → List (Fin 1 × Bool × ℤ)) :
    IsRotationalGaussCode D (fun _ => 0) pos W code ↔
      pos 0 = true ∧ W 0 = 0 ∧ code 0 = [(0, true, 1), (0, false, -1)] := by
  constructor
  · intro h
    obtain ⟨hW, σ, hpos, hcode⟩ := (isRotationalGaussCode_figureEight D hD ho).unique h
    obtain rfl := Subsingleton.elim (Equiv.refl _) σ
    exact ⟨hpos 0, congrFun hW 0, by simpa using hcode 0⟩
  · rintro ⟨h1, h2, h3⟩
    have e1 : pos = fun _ => true := funext fun c => by rw [Subsingleton.elim c 0, h1]
    have e2 : W = fun _ => 0 := funext fun i => by rw [Subsingleton.elim i 0, h2]
    have e3 : code = fun _ => [(0, true, 1), (0, false, -1)] :=
      funext fun i => by rw [Subsingleton.elim i 0, h3]
    rw [e1, e2, e3]
    exact isRotationalGaussCode_figureEight D hD ho

/-- Non-example. The crossing of the figure eight with the branch through `π / 2` over is not
read as a negative crossing. -/
theorem not_isRotationalGaussCode_figureEight_negative (D : PlaneDiagram 1)
    (hD : ∀ t, D 0 t = !₂[cos t, sin (2 * t)]) (ho : D.IsOver 0 (π / 2)) :
    ¬ IsRotationalGaussCode D (fun _ => 0) (fun _ : Fin 1 => false) (fun _ => 0)
      (fun _ => [(0, true, 1), (0, false, -1)]) := by
  rw [isRotationalGaussCode_figureEight_iff D hD ho]
  simp

/-- Non-example. The code of the mirror image, with the passages under and then over, is not a
reading of the figure eight with the branch through `π / 2` over. -/
theorem not_isRotationalGaussCode_figureEight_under_over (D : PlaneDiagram 1)
    (hD : ∀ t, D 0 t = !₂[cos t, sin (2 * t)]) (ho : D.IsOver 0 (π / 2)) :
    ¬ IsRotationalGaussCode D (fun _ => 0) (fun _ : Fin 1 => false) (fun _ => 0)
      (fun _ => [(0, false, 1), (0, true, -1)]) := by
  rw [isRotationalGaussCode_figureEight_iff D hD ho]
  simp

/-- Non-example. The half-turns count: the code with the same passages and no half-turn is not
a reading of the figure eight. -/
theorem not_isRotationalGaussCode_figureEight_no_half_turn (D : PlaneDiagram 1)
    (hD : ∀ t, D 0 t = !₂[cos t, sin (2 * t)]) (ho : D.IsOver 0 (π / 2)) :
    ¬ IsRotationalGaussCode D (fun _ => 0) (fun _ : Fin 1 => true) (fun _ => 0)
      (fun _ => [(0, true, 0), (0, false, 0)]) := by
  rw [isRotationalGaussCode_figureEight_iff D hD ho]
  simp

/-- Non-example. The angle at the base point is taken in `[0, 2π)`: the code with one more full
turn at both passages is not a reading of the figure eight. -/
theorem not_isRotationalGaussCode_figureEight_full_turn (D : PlaneDiagram 1)
    (hD : ∀ t, D 0 t = !₂[cos t, sin (2 * t)]) (ho : D.IsOver 0 (π / 2)) :
    ¬ IsRotationalGaussCode D (fun _ => 0) (fun _ : Fin 1 => true) (fun _ => 0)
      (fun _ => [(0, true, 3), (0, false, 1)]) := by
  rw [isRotationalGaussCode_figureEight_iff D hD ho]
  simp

/-- Non-example. The figure eight does not have the Whitney degree `1` of the round circle. -/
theorem not_isRotationalGaussCode_figureEight_whitney_one (D : PlaneDiagram 1)
    (hD : ∀ t, D 0 t = !₂[cos t, sin (2 * t)]) (ho : D.IsOver 0 (π / 2)) :
    ¬ IsRotationalGaussCode D (fun _ => 0) (fun _ : Fin 1 => true) (fun _ => 1)
      (fun _ => [(0, true, 1), (0, false, -1)]) := by
  rw [isRotationalGaussCode_figureEight_iff D hD ho]
  simp

/-! ### Two overlapping circles -/

/-- Example. Two overlapping circles, `t ↦ (cos t, sin t)` and `t ↦ (1 + cos t, sin t)`, the
second passing over the first at both of their common points, read from the parameter `0` of
each: both Whitney degrees are `1`; the first circle passes under the upper crossing before any
half-turn and under the lower one after two half-turns; the second circle passes over both after
one half-turn.  Each crossing has one branch pointing downwards, so the upper crossing, which is
negative for the directions of the circles, is read as positive, and the lower crossing, which
is positive, is read as negative. -/
theorem isRotationalGaussCode_overlappingCircles (D : PlaneDiagram 2)
    (hD : ∀ i t, D i t = !₂[(i : ℝ) + cos t, sin t])
    (h₁ : D.IsOver 1 (2 * π / 3)) (h₂ : D.IsOver 1 (4 * π / 3)) :
    IsRotationalGaussCode D (fun _ => 0) ![true, false] (fun _ => 1)
      ![[(0, false, 0), (1, false, 2)], [(0, true, 1), (1, true, 1)]] := by
  have hpi := pi_pos
  obtain ⟨f1, f2, f3, f4⟩ := PlaneExample.floor_angle_of_overlapping
  obtain ⟨hu₁, hw₁⟩ := PlaneExample.localWrithe_upper_of_overlapping hD h₁
  obtain ⟨hu₂, hw₂⟩ := PlaneExample.localWrithe_lower_of_overlapping hD h₂
  refine ⟨fun _ t => t + π / 2, ![!₂[1 / 2, √3 / 2], !₂[1 / 2, -(√3 / 2)]],
    ![[π / 3, 5 * π / 3], [2 * π / 3, 4 * π / 3]], fun i => ?_, ?_, ?_, fun i => ?_, fun c => ?_⟩
  · refine ⟨⟨by fun_prop, PlaneExample.deriv_eq_smul_of_overlapping hD i⟩, ?_, ?_, ?_⟩
    · positivity
    · linarith
    · push_cast
      ring
  · intro a b h
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd h PlaneExample.upper_ne_lower
    · exact absurd h.symm PlaneExample.upper_ne_lower
    · rfl
  · rw [PlaneExample.crossings_of_overlapping hD]
    ext p
    simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Set.mem_insert_iff, Set.mem_singleton_iff, eq_comm]
  · fin_cases i
    · refine ⟨?_, fun u => ?_, ?_⟩
      · simp only [Fin.zero_eta, Matrix.cons_val_zero, List.pairwise_cons, List.mem_singleton,
          forall_eq, List.not_mem_nil, IsEmpty.forall_iff, implies_true, List.Pairwise.nil,
          and_self, and_true]
        linarith
      · simp only [Fin.zero_eta, Matrix.cons_val_zero, List.mem_cons, List.not_mem_nil, or_false,
          zero_add]
        constructor
        · rintro (rfl | rfl)
          · exact ⟨by positivity, by linarith,
              (PlaneExample.zero_mem_crossings_iff hD (by positivity) (by linarith)).2
                (Or.inl rfl)⟩
          · exact ⟨by positivity, by linarith,
              (PlaneExample.zero_mem_crossings_iff hD (by positivity) (by linarith)).2
                (Or.inr rfl)⟩
        · rintro ⟨h0, h1, hc⟩
          exact (PlaneExample.zero_mem_crossings_iff hD h0 h1).1 hc
      · refine List.Forall₂.cons ⟨PlaneExample.zero_apply_pi_div_three hD, ?_, f1.symm⟩
          (List.Forall₂.cons ⟨PlaneExample.zero_apply_five_pi_div_three hD, ?_, f2.symm⟩
            List.Forall₂.nil)
        · exact iff_of_false (by simp) hu₁
        · exact iff_of_false (by simp) hu₂
    · refine ⟨?_, fun u => ?_, ?_⟩
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, List.pairwise_cons,
          List.mem_singleton, forall_eq, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
          List.Pairwise.nil, and_self, and_true]
        linarith
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, List.mem_cons,
          List.not_mem_nil, or_false, zero_add]
        constructor
        · rintro (rfl | rfl)
          · exact ⟨by positivity, by linarith,
              (PlaneExample.one_mem_crossings_iff hD (by positivity) (by linarith)).2
                (Or.inl rfl)⟩
          · exact ⟨by positivity, by linarith,
              (PlaneExample.one_mem_crossings_iff hD (by positivity) (by linarith)).2
                (Or.inr rfl)⟩
        · rintro ⟨h0, h1, hc⟩
          exact (PlaneExample.one_mem_crossings_iff hD h0 h1).1 hc
      · refine List.Forall₂.cons ⟨PlaneExample.one_apply_two_pi_div_three hD, ?_, f3.symm⟩
          (List.Forall₂.cons ⟨PlaneExample.one_apply_four_pi_div_three hD, ?_, f4.symm⟩
            List.Forall₂.nil)
        · exact iff_of_true rfl h₁
        · exact iff_of_true rfl h₂
  · fin_cases c
    · refine iff_of_true rfl (iff_of_false ?_ (by decide))
      show ¬ D.localWrithe !₂[1 / 2, √3 / 2] = 1
      rw [hw₁]
      decide
    · refine iff_of_false (by decide) fun h => ?_
      exact absurd (h.1 hw₂) (by decide)

/-- Example. Such a diagram exists: there is a plane diagram drawn on the two overlapping
circles in which the second circle passes over the first at both crossings, and it has the
reading of `isRotationalGaussCode_overlappingCircles`. -/
theorem exists_isRotationalGaussCode_overlappingCircles :
    ∃ D : PlaneDiagram 2, (∀ i t, D i t = !₂[(i : ℝ) + cos t, sin t]) ∧
      D.IsOver 1 (2 * π / 3) ∧ D.IsOver 1 (4 * π / 3) ∧
      IsRotationalGaussCode D (fun _ => 0) ![true, false] (fun _ => 1)
        ![[(0, false, 0), (1, false, 2)], [(0, true, 1), (1, true, 1)]] :=
  ⟨PlaneExample.stackedCircles, PlaneExample.stackedCircles_apply,
    PlaneExample.stackedCircles_isOver.1, PlaneExample.stackedCircles_isOver.2,
    isRotationalGaussCode_overlappingCircles _ PlaneExample.stackedCircles_apply
      PlaneExample.stackedCircles_isOver.1 PlaneExample.stackedCircles_isOver.2⟩

/-- Non-example. The type of a crossing in a reading is not its sign for the directions of the
diagram.  On the two overlapping circles the crossing through which the first circle passes at
the parameter `π / 3` is negative and the one at `5π / 3` is positive; but the code with these
signs as the types of the crossings is not a reading: every crossing has a branch that points
downwards. -/
theorem not_isRotationalGaussCode_overlappingCircles_signs (D : PlaneDiagram 2)
    (hD : ∀ i t, D i t = !₂[(i : ℝ) + cos t, sin t])
    (h₁ : D.IsOver 1 (2 * π / 3)) (h₂ : D.IsOver 1 (4 * π / 3)) :
    D.localWrithe (D 0 (π / 3)) = -1 ∧ D.localWrithe (D 0 (5 * π / 3)) = 1 ∧
      ¬ IsRotationalGaussCode D (fun _ => 0) ![false, true] (fun _ => 1)
        ![[(0, false, 0), (1, false, 2)], [(0, true, 1), (1, true, 1)]] := by
  refine ⟨?_, ?_, fun h => ?_⟩
  · rw [PlaneExample.zero_apply_pi_div_three hD]
    exact (PlaneExample.localWrithe_upper_of_overlapping hD h₁).2
  · rw [PlaneExample.zero_apply_five_pi_div_three hD]
    exact (PlaneExample.localWrithe_lower_of_overlapping hD h₂).2
  · obtain ⟨-, σ, hpos, hcode⟩ := (isRotationalGaussCode_overlappingCircles D hD h₁ h₂).unique h
    have h0 := hcode 0
    simp only [Matrix.cons_val_zero, List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq,
      and_true] at h0
    have h1 := hpos 0
    rw [← h0.1] at h1
    simp at h1

/-- Non-example. The numbers of half-turns count for links as well: the code of the two
overlapping circles in which the first circle would pass under the lower crossing before any
half-turn is not a reading. -/
theorem not_isRotationalGaussCode_overlappingCircles_no_half_turn (D : PlaneDiagram 2)
    (hD : ∀ i t, D i t = !₂[(i : ℝ) + cos t, sin t])
    (h₁ : D.IsOver 1 (2 * π / 3)) (h₂ : D.IsOver 1 (4 * π / 3)) :
    ¬ IsRotationalGaussCode D (fun _ => 0) ![true, false] (fun _ => 1)
      ![[(0, false, 0), (1, false, 0)], [(0, true, 1), (1, true, 1)]] := by
  intro h
  obtain ⟨-, σ, -, hcode⟩ := (isRotationalGaussCode_overlappingCircles D hD h₁ h₂).unique h
  have h0 := hcode 0
  simp at h0

/-! ### Two clasped circles -/

/-- Example. The Hopf link drawn on the two overlapping circles `t ↦ (cos t, sin t)` and
`t ↦ (1 + cos t, sin t)`: the second passes over the first at the upper common point and under
it at the lower one.  Read from the parameter `0` of each: both Whitney degrees are `1`; the
first circle passes under the upper crossing before any half-turn and over the lower one after
two half-turns; the second circle passes over the upper one and under the lower one, both after
one half-turn.  Both crossings are negative for the directions of the circles and each has one
branch pointing downwards, so both are read as positive. -/
theorem isRotationalGaussCode_claspedCircles (D : PlaneDiagram 2)
    (hD : ∀ i t, D i t = !₂[(i : ℝ) + cos t, sin t])
    (h₁ : D.IsOver 1 (2 * π / 3)) (h₂ : D.IsOver 0 (5 * π / 3)) :
    IsRotationalGaussCode D (fun _ => 0) ![true, true] (fun _ => 1)
      ![[(0, false, 0), (1, true, 2)], [(0, true, 1), (1, false, 1)]] := by
  have hpi := pi_pos
  obtain ⟨f1, f2, f3, f4⟩ := PlaneExample.floor_angle_of_overlapping
  obtain ⟨hu₁, hw₁⟩ := PlaneExample.localWrithe_upper_of_overlapping hD h₁
  obtain ⟨hu₂, hw₂⟩ := PlaneExample.localWrithe_lower_of_clasped hD h₂
  refine ⟨fun _ t => t + π / 2, ![!₂[1 / 2, √3 / 2], !₂[1 / 2, -(√3 / 2)]],
    ![[π / 3, 5 * π / 3], [2 * π / 3, 4 * π / 3]], fun i => ?_, ?_, ?_, fun i => ?_, fun c => ?_⟩
  · refine ⟨⟨by fun_prop, PlaneExample.deriv_eq_smul_of_overlapping hD i⟩, ?_, ?_, ?_⟩
    · positivity
    · linarith
    · push_cast
      ring
  · intro a b h
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd h PlaneExample.upper_ne_lower
    · exact absurd h.symm PlaneExample.upper_ne_lower
    · rfl
  · rw [PlaneExample.crossings_of_overlapping hD]
    ext p
    simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Set.mem_insert_iff, Set.mem_singleton_iff, eq_comm]
  · fin_cases i
    · refine ⟨?_, fun u => ?_, ?_⟩
      · simp only [Fin.zero_eta, Matrix.cons_val_zero, List.pairwise_cons, List.mem_singleton,
          forall_eq, List.not_mem_nil, IsEmpty.forall_iff, implies_true, List.Pairwise.nil,
          and_self, and_true]
        linarith
      · simp only [Fin.zero_eta, Matrix.cons_val_zero, List.mem_cons, List.not_mem_nil, or_false,
          zero_add]
        constructor
        · rintro (rfl | rfl)
          · exact ⟨by positivity, by linarith,
              (PlaneExample.zero_mem_crossings_iff hD (by positivity) (by linarith)).2
                (Or.inl rfl)⟩
          · exact ⟨by positivity, by linarith,
              (PlaneExample.zero_mem_crossings_iff hD (by positivity) (by linarith)).2
                (Or.inr rfl)⟩
        · rintro ⟨h0, h1, hc⟩
          exact (PlaneExample.zero_mem_crossings_iff hD h0 h1).1 hc
      · refine List.Forall₂.cons ⟨PlaneExample.zero_apply_pi_div_three hD, ?_, f1.symm⟩
          (List.Forall₂.cons ⟨PlaneExample.zero_apply_five_pi_div_three hD, ?_, f2.symm⟩
            List.Forall₂.nil)
        · exact iff_of_false (by simp) hu₁
        · exact iff_of_true rfl h₂
    · refine ⟨?_, fun u => ?_, ?_⟩
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, List.pairwise_cons,
          List.mem_singleton, forall_eq, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
          List.Pairwise.nil, and_self, and_true]
        linarith
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, List.mem_cons,
          List.not_mem_nil, or_false, zero_add]
        constructor
        · rintro (rfl | rfl)
          · exact ⟨by positivity, by linarith,
              (PlaneExample.one_mem_crossings_iff hD (by positivity) (by linarith)).2
                (Or.inl rfl)⟩
          · exact ⟨by positivity, by linarith,
              (PlaneExample.one_mem_crossings_iff hD (by positivity) (by linarith)).2
                (Or.inr rfl)⟩
        · rintro ⟨h0, h1, hc⟩
          exact (PlaneExample.one_mem_crossings_iff hD h0 h1).1 hc
      · refine List.Forall₂.cons ⟨PlaneExample.one_apply_two_pi_div_three hD, ?_, f3.symm⟩
          (List.Forall₂.cons ⟨PlaneExample.one_apply_four_pi_div_three hD, ?_, f4.symm⟩
            List.Forall₂.nil)
        · exact iff_of_true rfl h₁
        · exact iff_of_false (by simp) hu₂
  · fin_cases c
    · refine iff_of_true rfl (iff_of_false ?_ (by decide))
      show ¬ D.localWrithe !₂[1 / 2, √3 / 2] = 1
      rw [hw₁]
      decide
    · refine iff_of_true rfl (iff_of_false ?_ (by decide))
      show ¬ D.localWrithe !₂[1 / 2, -(√3 / 2)] = 1
      rw [hw₂]
      decide

/-- Example. Such a diagram exists, and it is a diagram of the Hopf link: the vertical
projection of a link isotopic to `Knot.hopfLink`, with the reading of
`isRotationalGaussCode_claspedCircles`. -/
theorem exists_isRotationalGaussCode_claspedCircles :
    ∃ (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2)
      (D : PlaneDiagram 2),
      K.IsotopicB Knot.hopfLink ∧ D.IsProjectionOf K ∧
      IsRotationalGaussCode D (fun _ => 0) ![true, true] (fun _ => 1)
        ![[(0, false, 0), (1, true, 2)], [(0, true, 1), (1, false, 1)]] :=
  ⟨PlaneExample.claspedLink, PlaneExample.claspedCircles,
    PlaneExample.claspedLink_isotopic_hopfLink, PlaneExample.claspedCircles_isProjectionOf,
    isRotationalGaussCode_claspedCircles _ PlaneExample.claspedCircles_apply
      PlaneExample.claspedCircles_isOver.1 PlaneExample.claspedCircles_isOver.2⟩

/-- Non-example. The overpassages matter: the reading of the two stacked circles, where the
second circle passes over the first at both crossings, is not a reading of the clasped
circles. -/
theorem not_isRotationalGaussCode_claspedCircles_stacked (D : PlaneDiagram 2)
    (hD : ∀ i t, D i t = !₂[(i : ℝ) + cos t, sin t])
    (h₁ : D.IsOver 1 (2 * π / 3)) (h₂ : D.IsOver 0 (5 * π / 3)) :
    ¬ IsRotationalGaussCode D (fun _ => 0) ![true, false] (fun _ => 1)
      ![[(0, false, 0), (1, false, 2)], [(0, true, 1), (1, true, 1)]] := by
  intro h
  obtain ⟨-, σ, -, hcode⟩ := (isRotationalGaussCode_claspedCircles D hD h₁ h₂).unique h
  have h0 := hcode 0
  simp at h0

end Hennings
