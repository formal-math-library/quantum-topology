/-
Explicit marked diagrams in the plane.
-/
import Canon.Diagram.Marked
import Canon.Lemmas.Diagram.MarkedCurves
import Canon.Lemmas.Diagram.WitnessMoves

/-!
# Explicit marked diagrams in the plane

Marked diagrams in the Euclidean plane built from explicit curves, for tests and counterexamples
about isotopies and moves of marked diagrams:

* `Diagram.MarkedDiagram.ofCurves`: the marked diagram of a family of plane curves and a marking,
  from conditions stated with ordinary derivatives;
* `Diagram.MarkedDiagram.markedEight a b`: the figure-eight curve with a marked corner;
* `Diagram.MarkedDiagram.markedRound`, `Diagram.MarkedDiagram.markedKink m₁ m₂`: the round circle
  and the round circle with a kink at the top, with a marked corner at the kink;
* `Diagram.MarkedDiagram.threeCurves`: two round circles and a figure-eight curve side by side;
* `Diagram.MarkedDiagram.translate`: a marked diagram in the plane moved by a vector;
* `Diagram.MarkedDiagram.discChart c r`: the affine chart of the plane whose closed disc is the
  round disc with centre `c` and radius `r`, and the content of the disc of the kink for
  `markedRound` and `markedKink m₁ m₂`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Diagram

namespace MarkedDiagram

/-- The marked diagram in the plane given by plane curves `c i` and a marking `A`, when these
satisfy the conditions of a marked diagram stated with ordinary derivatives. -/
def ofCurves {n : ℕ} (c : Fin n → ℝ → EuclideanSpace ℝ (Fin 2)) (hc : ∀ i, ContDiff ℝ ∞ (c i))
    (hp : ∀ i, Function.Periodic (c i) (2 * Real.pi)) (hd : ∀ i t, deriv (c i) t ≠ 0)
    (ht : ∀ i j s t, c i s = c j t → ¬ SameParam i j s t →
      LinearIndependent ℝ ![deriv (c i) s, deriv (c j) t])
    (h3 : ∀ i j k s t u, c i s = c j t → c j t = c k u →
      SameParam i j s t ∨ SameParam j k t u ∨ SameParam i k s u)
    (A : Fin n → ℝ → Prop) (hA : ∀ i t, A i (t + 2 * Real.pi) ↔ A i t)
    (hA' : ∀ i s, A i s → ∃ j t, c i s = c j t ∧ ¬ SameParam i j s t) :
    MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) n where
  toFun := c
  finrank_eq_two' := by simp
  contMDiff' i := (hc i).contMDiff
  periodic' := hp
  interior' _ _ := BoundarylessManifold.isInteriorPoint
  mfderiv_ne_zero' i t h := by
    refine hd i t ?_
    rw [← mfderiv_curve_apply_one, h]
    rfl
  transversal' i j s t h hne := by
    have := ht i j s t h hne
    rwa [← mfderiv_curve_apply_one, ← mfderiv_curve_apply_one] at this
  no_triple' := h3
  IsAhead := A
  isAhead_periodic' := hA
  isAhead_crossing' := hA'

/-! ### The figure-eight curve -/

/-- The figure-eight curve `t ↦ (sin t, sin 2t)` as a marked diagram with one component and one
vertex, the origin, passed at the parameters `0` and `π`.  The marked corner is bounded by the
half-branch ahead of the parameter `0` exactly if `a` is true, and by the half-branch ahead of
the parameter `π` exactly if `b` is true. -/
def markedEight (a b : Bool) :
    MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) 1 :=
  ofCurves (fun _ => eightCurve) (fun _ => contDiff_eightCurve)
    (fun _ => periodic_eightCurve) (fun _ => deriv_eightCurve_ne_zero)
    (fun i j _ _ h hne => by
      obtain ⟨hs, ht, hc⟩ := eightCurve_eq_of_not_sameParam (Subsingleton.elim i j) h hne
      exact eightCurve_transversal hs ht hc)
    (fun i j k _ _ _ h h' => by
      rcases eightCurve_no_triple h h' with h1 | h1 | h1
      · exact Or.inl ⟨Subsingleton.elim i j, h1⟩
      · exact Or.inr (Or.inl ⟨Subsingleton.elim j k, h1⟩)
      · exact Or.inr (Or.inr ⟨Subsingleton.elim i k, h1⟩))
    (fun _ s => Real.sin s = 0 ∧ (Real.cos s = 1 ∧ a = true ∨ Real.cos s = -1 ∧ b = true))
    (fun _ t => by simp only [Real.sin_add_two_pi, Real.cos_add_two_pi])
    (fun i s h => ⟨i, s + Real.pi, by
      rw [eightCurve_of_sin_eq_zero h.1, eightCurve_of_sin_eq_zero (by simp [h.1])],
      not_sameParam_add_pi i i s⟩)

/-- The curve of the marked figure-eight. -/
theorem markedEight_apply (a b : Bool) (t : ℝ) :
    markedEight a b 0 t = !₂[Real.sin t, Real.sin (2 * t)] := rfl

/-- The mark of the marked figure-eight at the parameter `0`. -/
theorem markedEight_isAhead_zero (a b : Bool) : (markedEight a b).IsAhead 0 0 ↔ a = true := by
  change Real.sin 0 = 0 ∧ (Real.cos 0 = 1 ∧ a = true ∨ Real.cos 0 = -1 ∧ b = true) ↔ _
  rw [Real.sin_zero, Real.cos_zero]
  constructor
  · rintro ⟨-, h | h⟩
    · exact h.2
    · norm_num at h
  · exact fun h => ⟨rfl, Or.inl ⟨rfl, h⟩⟩

/-- The mark of the marked figure-eight at the parameter `π`. -/
theorem markedEight_isAhead_pi (a b : Bool) : (markedEight a b).IsAhead 0 Real.pi ↔ b = true := by
  change Real.sin Real.pi = 0 ∧
    (Real.cos Real.pi = 1 ∧ a = true ∨ Real.cos Real.pi = -1 ∧ b = true) ↔ _
  rw [Real.sin_pi, Real.cos_pi]
  constructor
  · rintro ⟨-, h | h⟩
    · norm_num at h
    · exact h.2
  · exact fun h => ⟨rfl, Or.inr ⟨rfl, h⟩⟩

/-- The velocities of the figure-eight curve at the parameters `0` and `π` of its vertex form a
positively oriented basis: their determinant is `4`. -/
theorem planeDet_deriv_eightCurve_zero_pi :
    planeDet (deriv eightCurve 0) (deriv eightCurve Real.pi) = 4 := by
  rw [deriv_eightCurve_of_sin_eq_zero Real.sin_zero, deriv_eightCurve_of_sin_eq_zero Real.sin_pi,
    Real.cos_zero, Real.cos_pi]
  simp only [planeDet, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

/-- The determinant of multiples of two vectors. -/
theorem planeDet_smul_smul (a b : ℝ) (v w : EuclideanSpace ℝ (Fin 2)) :
    planeDet (a • v) (b • w) = a * b * planeDet v w := by
  simp only [planeDet, PiLp.smul_apply, smul_eq_mul]
  ring

/-! ### The round circle and the circle with a kink -/

/-- The round circle `t ↦ (cos t, sin t)` as a marked diagram without vertices: the curve of
`Diagram.Witness.kinkDiagram false false`. -/
def markedRound : MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) 1 :=
  ofCurves (Witness.kinkDiagram false false false false).toFun
    (Witness.kinkDiagram false false false false).contDiff'
    (Witness.kinkDiagram false false false false).periodic'
    (Witness.kinkDiagram false false false false).deriv_ne_zero'
    (Witness.kinkDiagram false false false false).transversal'
    (Witness.kinkDiagram false false false false).no_triple'
    (fun _ _ => False) (fun _ _ => Iff.rfl) (fun _ _ h => h.elim)

/-- The marked round circle is the curve `t ↦ (cos t, sin t)`. -/
theorem markedRound_apply (t : ℝ) : markedRound 0 t = !₂[Real.cos t, Real.sin t] :=
  Witness.kinkDiagram_false_false_apply false false 0 t

/-- The sine of a parameter of the top kink. -/
theorem sin_kink_param {s : ℝ}
    (h : (∃ k : ℤ, s = Real.pi / 6 + k * (2 * Real.pi)) ∨
      ∃ k : ℤ, s = 5 * Real.pi / 6 + k * (2 * Real.pi)) : Real.sin s = 1 / 2 := by
  rcases h with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [Real.sin_add_int_mul_two_pi, Real.sin_pi_div_six]
  · rw [Real.sin_add_int_mul_two_pi, Witness.sin_five_pi_div_six]

/-- The round circle with a kink at the top as a marked diagram with one vertex, the point
`(0, 1 / 2)`, passed at the parameters `π / 6` and `5π / 6`: the curve of
`Diagram.Witness.kinkDiagram true false`.  The marked corner is bounded by the half-branch ahead
of the parameter `π / 6` exactly if `m₁` is true, and by the half-branch ahead of the parameter
`5π / 6` exactly if `m₂` is true. -/
def markedKink (m₁ m₂ : Bool) :
    MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) 1 :=
  ofCurves (Witness.kinkDiagram true false false false).toFun
    (Witness.kinkDiagram true false false false).contDiff'
    (Witness.kinkDiagram true false false false).periodic'
    (Witness.kinkDiagram true false false false).deriv_ne_zero'
    (Witness.kinkDiagram true false false false).transversal'
    (Witness.kinkDiagram true false false false).no_triple'
    (fun _ s => (∃ k : ℤ, s = Real.pi / 6 + k * (2 * Real.pi)) ∧ m₁ = true ∨
      (∃ k : ℤ, s = 5 * Real.pi / 6 + k * (2 * Real.pi)) ∧ m₂ = true)
    (fun _ t => by
      have key : ∀ c : ℝ, (∃ k : ℤ, t + 2 * Real.pi = c + k * (2 * Real.pi)) ↔
          ∃ k : ℤ, t = c + k * (2 * Real.pi) := fun c =>
        ⟨fun ⟨k, hk⟩ => ⟨k - 1, by push_cast; linarith⟩,
          fun ⟨k, hk⟩ => ⟨k + 1, by push_cast; linarith⟩⟩
      rw [key, key])
    (fun i s h => by
      have hpi := Real.pi_pos
      have hval : ∀ u : ℝ, Real.sin u = 1 / 2 →
          (Witness.kinkDiagram true false false false).toFun i u = !₂[0, 1 / 2] := by
        intro u hu
        rw [Witness.kinkDiagram_apply, hu, Witness.kinkProfile_half, mul_zero]
      have hs : Real.sin s = 1 / 2 := sin_kink_param (h.imp And.left And.left)
      rcases h with ⟨⟨k, hk⟩, -⟩ | ⟨⟨k, hk⟩, -⟩
      · refine ⟨i, 5 * Real.pi / 6, ?_, ?_⟩
        · rw [hval s hs, hval _ Witness.sin_five_pi_div_six]
        · rintro ⟨-, m, hm⟩
          have h1 : ((k - m : ℤ) : ℝ) * (2 * Real.pi) = (1 / 3 : ℝ) * (2 * Real.pi) := by
            push_cast
            linarith
          have h2 : ((k - m : ℤ) : ℝ) = 1 / 3 := mul_right_cancel₀ (by positivity) h1
          have h3 : ((3 * (k - m) : ℤ) : ℝ) = 1 := by
            push_cast
            push_cast at h2
            linarith
          have h4 : 3 * (k - m) = 1 := by exact_mod_cast h3
          omega
      · refine ⟨i, Real.pi / 6, ?_, ?_⟩
        · rw [hval s hs, hval _ Real.sin_pi_div_six]
        · rintro ⟨-, m, hm⟩
          have h1 : ((m - k : ℤ) : ℝ) * (2 * Real.pi) = (1 / 3 : ℝ) * (2 * Real.pi) := by
            push_cast
            linarith
          have h2 : ((m - k : ℤ) : ℝ) = 1 / 3 := mul_right_cancel₀ (by positivity) h1
          have h3 : ((3 * (m - k) : ℤ) : ℝ) = 1 := by
            push_cast
            push_cast at h2
            linarith
          have h4 : 3 * (m - k) = 1 := by exact_mod_cast h3
          omega)

/-! ### Round discs as coordinate discs -/

/-- The affine map `x ↦ r⁻¹ • (x - c)` of the plane as a chart defined on the whole plane; its
inverse is `y ↦ r • y + c`.  It maps the closed disc with centre `c` and radius `r` onto the
closed unit disc. -/
def discChart (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (hr : r ≠ 0) :
    OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) :=
  Homeomorph.toOpenPartialHomeomorph
    { toFun := fun x => r⁻¹ • (x - c)
      invFun := fun y => r • y + c
      left_inv := fun x => by simp [smul_smul, hr]
      right_inv := fun y => by simp [smul_smul, hr]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }

/-- The chart `discChart c r` is `x ↦ r⁻¹ • (x - c)`. -/
theorem discChart_apply (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (hr : r ≠ 0)
    (x : EuclideanSpace ℝ (Fin 2)) : discChart c r hr x = r⁻¹ • (x - c) := rfl

/-- The inverse of the chart `discChart c r` is `y ↦ r • y + c`. -/
theorem discChart_symm_apply (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (hr : r ≠ 0)
    (y : EuclideanSpace ℝ (Fin 2)) : (discChart c r hr).symm y = r • y + c := rfl

/-- The chart `discChart c r` and its inverse are smooth, and its target, the whole plane,
contains the closed unit disc. -/
theorem discChart_smooth (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (hr : r ≠ 0) :
    ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
        (discChart c r hr) (discChart c r hr).source ∧
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
        (discChart c r hr).symm (discChart c r hr).target ∧
      Metric.closedBall 0 1 ⊆ (discChart c r hr).target := by
  refine ⟨?_, ?_, fun _ _ => Set.mem_univ _⟩
  · have h : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) => r⁻¹ • (x - c)) := by fun_prop
    exact h.contMDiff.contMDiffOn
  · have h : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 2) => r • y + c) := by fun_prop
    exact h.contMDiff.contMDiffOn

/-- The closed disc of the chart `discChart c r`, the preimage of the closed unit disc, is the
closed disc with centre `c` and radius `r`. -/
theorem discChart_symm_image (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r) :
    (discChart c r hr.ne').symm '' Metric.closedBall 0 1 = Metric.closedBall c r := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [discChart_symm_apply, mem_closedBall_iff_norm, add_sub_cancel_right, norm_smul,
      Real.norm_of_nonneg hr.le]
    have hy' : ‖y‖ ≤ 1 := mem_closedBall_zero_iff.1 hy
    nlinarith
  · intro hx
    have hx' : ‖x - c‖ ≤ r := mem_closedBall_iff_norm.1 hx
    refine ⟨r⁻¹ • (x - c), ?_, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hr.le,
        inv_mul_le_iff₀ hr]
      simpa using hx'
    · rw [discChart_symm_apply, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, sub_add_cancel]

/-- Pairs of different parameters of an arc with the same image: the pairs in increasing order
together with the same pairs in decreasing order. -/
theorem pairs_ne_eq_union_swap {X : Type*} (f : ℝ → X) (a b : ℝ) {S : Set (ℝ × ℝ)}
    (h : {p : ℝ × ℝ | p.1 ∈ Set.Icc a b ∧ p.2 ∈ Set.Icc a b ∧ p.1 < p.2 ∧ f p.1 = f p.2} = S) :
    {p : ℝ × ℝ | p.1 ∈ Set.Icc a b ∧ p.2 ∈ Set.Icc a b ∧ p.1 ≠ p.2 ∧ f p.1 = f p.2} =
      S ∪ Prod.swap '' S := by
  subst h
  ext ⟨s, t⟩
  constructor
  · rintro ⟨hs, ht, hne, hf⟩
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact Or.inl ⟨hs, ht, hlt, hf⟩
    · exact Or.inr ⟨(t, s), ⟨ht, hs, hlt, hf.symm⟩, rfl⟩
  · rintro (⟨hs, ht, hlt, hf⟩ | ⟨⟨u, v⟩, ⟨hu, hv, hlt, hf⟩, huv⟩)
    · exact ⟨hs, ht, hlt.ne, hf⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj huv
      exact ⟨hv, hu, hlt.ne', hf.symm⟩

/-! ### The disc of the kink -/

/-- Off the open arc `(-kinkArc, kinkArc)` the marked circle with a kink and the marked round
circle have the same curve and the same marks. -/
theorem markedKink_off_arc (m₁ m₂ : Bool) (j : Fin 1) (u : ℝ)
    (hu : ¬ (j = 0 ∧ ∃ k : ℤ, u + k * (2 * Real.pi) ∈
      Set.Ioo (-Witness.kinkArc) Witness.kinkArc)) :
    markedKink m₁ m₂ j u = markedRound j u ∧
      ((markedKink m₁ m₂).IsAhead j u ↔ markedRound.IsAhead j u) := by
  refine ⟨((Witness.kinkDiagram_changed true false false false).1 j u hu).1, fun h => ?_,
    fun h => h.elim⟩
  refine hu ⟨Subsingleton.elim _ _, ?_⟩
  have hlt := Witness.five_pi_div_six_lt_kinkArc
  have hpos := Witness.kinkArc_pos
  have hpi := Real.pi_pos
  rcases h with ⟨⟨k, hk⟩, -⟩ | ⟨⟨k, hk⟩, -⟩
  · refine ⟨-k, ?_⟩
    have e : u + ((-k : ℤ) : ℝ) * (2 * Real.pi) = Real.pi / 6 := by
      rw [hk]
      push_cast
      ring
    rw [e]
    exact ⟨by linarith, by linarith⟩
  · refine ⟨-k, ?_⟩
    have e : u + ((-k : ℤ) : ℝ) * (2 * Real.pi) = 5 * Real.pi / 6 := by
      rw [hk]
      push_cast
      ring
    rw [e]
    exact ⟨by linarith, by linarith⟩

/-- The marked round circle meets the closed disc with centre `kinkCentre` and radius `197/100`
exactly in the closed arc `[-kinkArc, kinkArc]`. -/
theorem markedRound_mem_closedBall_iff (j : Fin 1) (u : ℝ) :
    markedRound j u ∈ Metric.closedBall Witness.kinkCentre (197 / 100) ↔
      j = 0 ∧ ∃ k : ℤ, u + k * (2 * Real.pi) ∈ Set.Icc (-Witness.kinkArc) Witness.kinkArc :=
  (Witness.kinkDiagram_changed true false false false).2.1.1 j u

/-- The marked circle with a kink meets the closed disc with centre `kinkCentre` and radius
`197/100` exactly in the closed arc `[-kinkArc, kinkArc]`. -/
theorem markedKink_mem_closedBall_iff (m₁ m₂ : Bool) (j : Fin 1) (u : ℝ) :
    markedKink m₁ m₂ j u ∈ Metric.closedBall Witness.kinkCentre (197 / 100) ↔
      j = 0 ∧ ∃ k : ℤ, u + k * (2 * Real.pi) ∈ Set.Icc (-Witness.kinkArc) Witness.kinkArc :=
  (Witness.kinkDiagram_changed true false false false).2.2.1 j u

/-- The arc `[-kinkArc, kinkArc]` of the marked round circle has no double point. -/
theorem markedRound_arc_pairs :
    {p : ℝ × ℝ | p.1 ∈ Set.Icc (-Witness.kinkArc) Witness.kinkArc ∧
      p.2 ∈ Set.Icc (-Witness.kinkArc) Witness.kinkArc ∧ p.1 ≠ p.2 ∧
      markedRound 0 p.1 = markedRound 0 p.2} = ∅ := by
  have h := pairs_ne_eq_union_swap (fun t => markedRound 0 t) _ _
    (Witness.kinkDiagram_doublePoints_false_false false false)
  rw [h]
  simp

/-- The arc `[-kinkArc, kinkArc]` of the marked circle with a kink has exactly one double point,
passed at the parameters `π / 6` and `5π / 6`. -/
theorem markedKink_arc_pairs (m₁ m₂ : Bool) :
    {p : ℝ × ℝ | p.1 ∈ Set.Icc (-Witness.kinkArc) Witness.kinkArc ∧
      p.2 ∈ Set.Icc (-Witness.kinkArc) Witness.kinkArc ∧ p.1 ≠ p.2 ∧
      markedKink m₁ m₂ 0 p.1 = markedKink m₁ m₂ 0 p.2} =
      {(Real.pi / 6, 5 * Real.pi / 6), (5 * Real.pi / 6, Real.pi / 6)} := by
  have h := pairs_ne_eq_union_swap (fun t => markedKink m₁ m₂ 0 t) _ _
    (Witness.kinkDiagram_doublePoints_true_false false false)
  rw [h, Set.image_singleton, Prod.swap_prod_mk, Set.singleton_union]

/-- The only double point of the marked circle with a kink: two different points of the circle
with the same image are the parameters `π / 6` and `5π / 6` in some order, up to multiples of
`2π`. -/
theorem markedKink_double (m₁ m₂ : Bool) {s t : ℝ}
    (h : markedKink m₁ m₂ 0 s = markedKink m₁ m₂ 0 t) (hne : ¬ SameParam (0 : Fin 1) 0 s t) :
    SameParam (0 : Fin 1) 0 s (Real.pi / 6) ∧ SameParam (0 : Fin 1) 0 t (5 * Real.pi / 6) ∨
      SameParam (0 : Fin 1) 0 s (5 * Real.pi / 6) ∧ SameParam (0 : Fin 1) 0 t (Real.pi / 6) := by
  obtain ⟨hs, hc, -, h0⟩ := Witness.profCurve_double (φ := Witness.kinkProfile true false) h hne
  have hs2 : Real.sin s = 1 / 2 := by
    rcases (Witness.kinkProfile_eq_zero_iff true false).1 h0 with ⟨-, h1⟩ | ⟨h1, -⟩
    · exact h1
    · exact absurd h1 Bool.false_ne_true
  have ht2 : Real.sin t = 1 / 2 := hs ▸ hs2
  have h3 := Witness.sqrt_three_mul_self
  have hsq : Real.cos s ^ 2 = 3 / 4 := by
    have e1 := Real.sin_sq_add_cos_sq s
    rw [hs2] at e1
    linarith
  have hcc : (Real.cos s - Real.sqrt 3 / 2) * (Real.cos s + Real.sqrt 3 / 2) = 0 := by nlinarith
  rcases mul_eq_zero.1 hcc with h4 | h4
  · refine Or.inl ⟨Witness.sameParam_of_sin_eq_of_cos_eq ?_ ?_,
      Witness.sameParam_of_sin_eq_of_cos_eq ?_ ?_⟩
    · rw [hs2, Real.sin_pi_div_six]
    · rw [Real.cos_pi_div_six]
      linarith
    · rw [ht2, Witness.sin_five_pi_div_six]
    · rw [Witness.cos_five_pi_div_six]
      linarith
  · refine Or.inr ⟨Witness.sameParam_of_sin_eq_of_cos_eq ?_ ?_,
      Witness.sameParam_of_sin_eq_of_cos_eq ?_ ?_⟩
    · rw [hs2, Witness.sin_five_pi_div_six]
    · rw [Witness.cos_five_pi_div_six]
      linarith
    · rw [ht2, Real.sin_pi_div_six]
    · rw [Real.cos_pi_div_six]
      linarith

/-- The marks of the marked circle with a kink at the parameters of its vertex. -/
theorem markedKink_isAhead (m₁ m₂ : Bool) :
    ((markedKink m₁ m₂).IsAhead 0 (Real.pi / 6) ↔ m₁ = true) ∧
      ((markedKink m₁ m₂).IsAhead 0 (5 * Real.pi / 6) ↔ m₂ = true) := by
  have hpi := Real.pi_pos
  have key : ∀ (c : ℝ) (k : ℤ), c * Real.pi = k * (2 * Real.pi) → c = 2 * k := by
    intro c k h
    have h' : c * Real.pi = (2 * k) * Real.pi := by linarith
    exact mul_right_cancel₀ hpi.ne' h'
  constructor
  · constructor
    · rintro (⟨-, h⟩ | ⟨⟨k, hk⟩, -⟩)
      · exact h
      · have h1 := key (-2 / 3) k (by linarith)
        have h2 : ((3 * k + 1 : ℤ) : ℝ) = 0 := by
          push_cast
          linarith
        have h3 : 3 * k + 1 = 0 := by exact_mod_cast h2
        omega
    · exact fun h => Or.inl ⟨⟨0, by simp⟩, h⟩
  · constructor
    · rintro (⟨⟨k, hk⟩, -⟩ | ⟨-, h⟩)
      · have h1 := key (2 / 3) k (by linarith)
        have h2 : ((3 * k - 1 : ℤ) : ℝ) = 0 := by
          push_cast
          linarith
        have h3 : 3 * k - 1 = 0 := by exact_mod_cast h2
        omega
      · exact h
    · exact fun h => Or.inr ⟨⟨0, by simp⟩, h⟩

/-- The two parameters `π / 6` and `5π / 6` of the kink are different points of the circle. -/
theorem not_sameParam_kink : ¬ SameParam (0 : Fin 1) 0 (Real.pi / 6) (5 * Real.pi / 6) := by
  rintro ⟨-, k, hk⟩
  have hpi := Real.pi_pos
  have h' : (-2 / 3 : ℝ) * Real.pi = (2 * k) * Real.pi := by linarith
  have h1 : (-2 / 3 : ℝ) = 2 * k := mul_right_cancel₀ hpi.ne' h'
  have h2 : ((3 * k + 1 : ℤ) : ℝ) = 0 := by
    push_cast
    linarith
  have h3 : 3 * k + 1 = 0 := by exact_mod_cast h2
  omega

/-! ### Translates -/

/-- The marked diagram `D` in the plane moved by the vector `v`: the curves `t ↦ D i t + v`, with
the same marks. -/
def translate {n : ℕ}
    (D : MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) n)
    (v : EuclideanSpace ℝ (Fin 2)) :
    MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) n where
  toFun i t := D i t + v
  finrank_eq_two' := D.finrank_eq_two'
  contMDiff' i := by
    have h : ContDiff ℝ ∞ (D i) := (D.contMDiff i).contDiff
    exact (h.add contDiff_const).contMDiff
  periodic' i t := by
    show D i (t + 2 * Real.pi) + v = D i t + v
    rw [D.periodic i t]
  interior' _ _ := BoundarylessManifold.isInteriorPoint
  mfderiv_ne_zero' i t := by
    have h := D.mfderiv_ne_zero' i t
    rw [mfderiv_eq_fderiv] at h ⊢
    rwa [fderiv_add_const]
  transversal' i j s t h hne := by
    have h1 := D.transversal (add_right_cancel h) hne
    rw [mfderiv_eq_fderiv, mfderiv_eq_fderiv] at h1 ⊢
    rwa [fderiv_add_const, fderiv_add_const]
  no_triple' i j k s t u h h' := D.no_triple (add_right_cancel h) (add_right_cancel h')
  IsAhead := D.IsAhead
  isAhead_periodic' := D.isAhead_periodic'
  isAhead_crossing' i s h := by
    obtain ⟨j, t, h1, h2⟩ := D.isAhead_crossing h
    exact ⟨j, t, by rw [h1], h2⟩

/-- The curves of a translate. -/
theorem translate_apply {n : ℕ}
    (D : MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) n)
    (v : EuclideanSpace ℝ (Fin 2)) (i : Fin n) (t : ℝ) : D.translate v i t = D i t + v := rfl

/-- The marks of a translate. -/
theorem translate_isAhead {n : ℕ}
    (D : MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) n)
    (v : EuclideanSpace ℝ (Fin 2)) (i : Fin n) (t : ℝ) :
    (D.translate v).IsAhead i t ↔ D.IsAhead i t := Iff.rfl

/-! ### Two circles and a figure-eight curve -/

/-- The curve underlying the `i`-th component of `threeCurves`, before it is moved aside: the
round circle for `i = 0, 1` and the figure-eight curve for `i = 2`. -/
def threeBase (i : Fin 3) : ℝ → EuclideanSpace ℝ (Fin 2) :=
  if i = 2 then eightCurve else circleCurve

/-- The `i`-th component of `threeCurves`: the curve `threeBase i` moved by `4 i` to the right. -/
def threeCurve (i : Fin 3) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  threeBase i t + !₂[4 * ((i : ℕ) : ℝ), 0]

/-- The base curves lie in the strip `|x| ≤ 1`. -/
theorem abs_threeBase_le (i : Fin 3) (t : ℝ) : |threeBase i t 0| ≤ 1 := by
  unfold threeBase
  split_ifs
  · exact Real.abs_sin_le_one t
  · exact Real.abs_cos_le_one t

/-- Different components of `threeCurves` are disjoint. -/
theorem threeCurve_index {i j : Fin 3} {s t : ℝ} (h : threeCurve i s = threeCurve j t) : i = j := by
  have h0 : threeBase i s 0 + 4 * ((i : ℕ) : ℝ) = threeBase j t 0 + 4 * ((j : ℕ) : ℝ) := by
    have := congrFun (congrArg WithLp.ofLp h) 0
    simpa [threeCurve] using this
  have hi := abs_le.1 (abs_threeBase_le i s)
  have hj := abs_le.1 (abs_threeBase_le j t)
  have h1 : ((i : ℕ) : ℝ) < (j : ℕ) + 1 := by linarith [hi.1, hi.2, hj.1, hj.2]
  have h2 : ((j : ℕ) : ℝ) < (i : ℕ) + 1 := by linarith [hi.1, hi.2, hj.1, hj.2]
  have h3 : (i : ℕ) < (j : ℕ) + 1 := by exact_mod_cast h1
  have h4 : (j : ℕ) < (i : ℕ) + 1 := by exact_mod_cast h2
  exact Fin.ext (by omega)

/-- Two points of one component of `threeCurves` coincide exactly if the points of the base
curve do. -/
theorem threeCurve_eq_iff {i : Fin 3} {s t : ℝ} :
    threeCurve i s = threeCurve i t ↔ threeBase i s = threeBase i t := by
  unfold threeCurve
  exact add_left_inj _

/-- The velocity of a component of `threeCurves` is the velocity of its base curve. -/
theorem deriv_threeCurve (i : Fin 3) (t : ℝ) : deriv (threeCurve i) t = deriv (threeBase i) t := by
  unfold threeCurve
  exact deriv_add_const _

/-- Two round circles and a figure-eight curve side by side, as a marked diagram with three
components: the unit circle, the unit circle around `(4, 0)`, and the curve
`t ↦ (8 + sin t, sin 2t)`, whose vertex `(8, 0)` is passed at the parameters `0` and `π`; the
marked corner at the vertex is bounded by the two half-branches behind the vertex. -/
def threeCurves : MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) 3 :=
  ofCurves threeCurve
    (fun i => by
      unfold threeCurve threeBase
      split_ifs
      · exact contDiff_eightCurve.add contDiff_const
      · exact contDiff_circleCurve.add contDiff_const)
    (fun i t => by
      unfold threeCurve threeBase
      split_ifs
      · rw [periodic_eightCurve t]
      · rw [periodic_circleCurve t])
    (fun i t => by
      rw [deriv_threeCurve]
      unfold threeBase
      split_ifs
      · exact deriv_eightCurve_ne_zero t
      · exact deriv_circleCurve_ne_zero t)
    (fun i j s t h hne => by
      obtain rfl := threeCurve_index h
      rw [deriv_threeCurve, deriv_threeCurve]
      have h' := threeCurve_eq_iff.1 h
      unfold threeBase at h' ⊢
      split_ifs at h' ⊢
      · obtain ⟨hs, ht, hc⟩ := eightCurve_eq_of_not_sameParam rfl h' hne
        exact eightCurve_transversal hs ht hc
      · exact (hne ⟨rfl, circleCurve_injective h'⟩).elim)
    (fun i j k s t u h h' => by
      obtain rfl := threeCurve_index h
      obtain rfl := threeCurve_index h'
      have e := threeCurve_eq_iff.1 h
      have e' := threeCurve_eq_iff.1 h'
      unfold threeBase at e e'
      split_ifs at e e'
      · rcases eightCurve_no_triple e e' with h1 | h1 | h1
        · exact Or.inl ⟨rfl, h1⟩
        · exact Or.inr (Or.inl ⟨rfl, h1⟩)
        · exact Or.inr (Or.inr ⟨rfl, h1⟩)
      · exact Or.inl ⟨rfl, circleCurve_injective e⟩)
    (fun _ _ => False) (fun _ _ => Iff.rfl) (fun _ _ h => h.elim)

/-- The components of `threeCurves`. -/
theorem threeCurves_apply (i : Fin 3) (t : ℝ) :
    threeCurves i t = threeBase i t + !₂[4 * ((i : ℕ) : ℝ), 0] := rfl

/-- The second component of `threeCurves` is the unit circle around `(4, 0)`. -/
theorem threeCurves_one_apply (t : ℝ) :
    threeCurves 1 t = !₂[4 + Real.cos t, Real.sin t] := by
  rw [threeCurves_apply]
  ext i
  fin_cases i
  · simp [threeBase, circleCurve, add_comm]
  · simp [threeBase, circleCurve]

/-- The third component of `threeCurves` is the figure-eight curve around `(8, 0)`. -/
theorem threeCurves_two_apply (t : ℝ) :
    threeCurves 2 t = !₂[8 + Real.sin t, Real.sin (2 * t)] := by
  rw [threeCurves_apply]
  ext i
  fin_cases i
  · simp [threeBase, eightCurve, add_comm]
    norm_num
  · simp [threeBase, eightCurve]

end MarkedDiagram

end Diagram
