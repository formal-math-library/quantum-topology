/-
The terms of the pairings of the rational surgery formula.
-/
import Canon.Aarhus.SeriesPairing
import Canon.Lemmas.Aarhus.LensPairing
import Canon.Lemmas.Jacobi.FullWheels

/-!
# The terms of the pairings of the rational surgery formula

A term of a product of wheels has as many legs as vertices, and a term of a product of wheels and
struts has at least as many legs as vertices. So in each degree finitely many pairs contribute to
the pairing of the two, all with the second term in that degree.

## Main results

* `Aarhus.component_seriesPairing`: the term of degree `n` as a finite sum.
* `Aarhus.component_surgeryKernel_mem`: the second series of the surgery pairing qualifies.
-/

noncomputable section

namespace Aarhus

open Jacobi GradedCompletion

/-- The combinations of graphs of degree `d` with at least as many legs as vertices. -/
def leggyPart (d : ℕ) : Submodule ℂ (FullOpenSpace ℂ) :=
  Submodule.span ℂ {x | ∃ (n m : ℕ) (D : Diagram (Fin n) (Fin m)),
    n + m = 2 * d ∧ n ≤ m ∧ x = FullOpenSpace.of ℂ n m D}

/-- The combinations of graphs with at least as many legs as vertices multiply. -/
instance leggyPart.gradedMonoid : SetLike.GradedMonoid leggyPart where
  one_mem := Submodule.subset_span ⟨0, 0, _, rfl, le_rfl, FullOpenSpace.one_def⟩
  mul_mem := fun i j x y hx hy => by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨n, m, D, hd, hle, rfl⟩ := hx
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨n', m', E, hd', hle', rfl⟩ := hy
        rw [FullOpenSpace.of_mul_of]
        exact Submodule.subset_span ⟨_, _, _, by simp; omega, by simp; omega, rfl⟩
      | zero => simp
      | add y y' _ _ h h' => rw [mul_add]; exact Submodule.add_mem _ h h'
      | smul r y _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ r h
    | zero => simp
    | add x x' _ _ h h' => rw [add_mul]; exact Submodule.add_mem _ h h'
    | smul r x _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r h

/-- A term of wheels has as many legs as vertices. -/
theorem wheelsPart_le_leggyPart (d : ℕ) : FullOpenSpace.wheelsPart ℂ d ≤ leggyPart d :=
  Submodule.span_le.2 fun _ ⟨D, _, hx⟩ =>
    Submodule.subset_span ⟨d, d, D, (two_mul d).symm, le_rfl, hx⟩

/-- The part with `2 n` vertices of the pairing vanishes unless the second term has degree `n`
and the first degree at most `2 n`. -/
theorem vertexProj_innerProduct_eq_zero {i j n : ℕ} {x y : FullOpenSpace ℂ}
    (hx : x ∈ FullOpenSpace.wheelsPart ℂ i) (hy : y ∈ leggyPart j)
    (h : j ≠ n ∨ 2 * n < i) :
    Space.vertexProj ℂ Empty (2 * n) (FullOpenSpace.innerProduct ℂ x y) = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨C, -, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a, m, D, hd, hle, rfl⟩ := hy
      rw [FullOpenSpace.innerProduct, FullOpenSpace.lift_of, FullOpenSpace.lift_of,
        Space.legPairing_apply, map_sum]
      refine Finset.sum_eq_zero fun φ _ => ?_
      have him : i = m := by simpa using Fintype.card_congr φ
      rw [← Diagram.cls_fin i C, ← Diagram.cls_fin a D, Space.union_cls_cls, Space.contract_cls,
        map_smul, Space.relabelLegs_cls, map_smul]
      refine smul_eq_zero_of_right _ (Space.vertexProj_of_mem_ne ℂ ?_
        (Space.cls_mem_trivalentPart ℂ _))
      simp
      omega
    | zero => simp
    | add a b _ _ ha hb => simp [ha, hb]
    | smul r a _ ha => simp [ha]
  | zero => simp
  | add a b _ _ ha hb => simp [ha, hb]
  | smul r a _ ha => simp [ha]

/-- **The pairing of wheels with wheels and struts**: in degree `n` finitely many pairs. -/
theorem component_seriesPairing {C D : FullOpenSpace.Completed ℂ}
    (hC : ∀ d, component _ d C ∈ FullOpenSpace.wheelsPart ℂ d)
    (hD : ∀ d, component _ d D ∈ leggyPart d) (n : ℕ) :
    component (Space.degreePart ℂ) n (seriesPairing C D) =
      ∑ i ∈ Finset.range (2 * n + 1), Space.vertexProj ℂ Empty (2 * n)
        (FullOpenSpace.innerProduct ℂ (component (FullOpenSpace.degreePart ℂ) i C)
          (component (FullOpenSpace.degreePart ℂ) n D)) := by
  simp only [seriesPairing, component_apply, PowerSeries.coeff_mk]
  have hs : (Function.support fun d : ℕ × ℕ => Space.vertexProj ℂ Empty (2 * n)
      (FullOpenSpace.innerProduct ℂ (PowerSeries.coeff d.1 (C : PowerSeries (FullOpenSpace ℂ)))
        (PowerSeries.coeff d.2 (D : PowerSeries (FullOpenSpace ℂ))))) ⊆
      ((Finset.range (2 * n + 1) ×ˢ ({n} : Finset ℕ) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    intro d hd
    simp only [Function.mem_support, ne_eq] at hd
    simp only [Finset.coe_product, Set.mem_prod, Finset.coe_range, Set.mem_Iio,
      Finset.coe_singleton, Set.mem_singleton_iff]
    by_contra h
    exact hd (vertexProj_innerProduct_eq_zero (hC d.1) (hD d.2) (by omega))
  rw [finsum_eq_sum_of_support_subset _ hs, Finset.sum_product]
  simp

/-- Products of series with at least as many legs as vertices. -/
theorem component_mul_mem_leggyPart {C D : FullOpenSpace.Completed ℂ}
    (hC : ∀ d, component _ d C ∈ leggyPart d) (hD : ∀ d, component _ d D ∈ leggyPart d) (d : ℕ) :
    component (FullOpenSpace.degreePart ℂ) d (C * D) ∈ leggyPart d := by
  rw [component_mul]
  refine Submodule.sum_mem _ fun q hq => ?_
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hq]
  exact SetLike.GradedMul.mul_mem (hC q.1) (hD q.2)

/-- The exponential of a strut has at least as many legs as vertices. -/
theorem component_strutExponential_mem (c : ℂ) (d : ℕ) :
    component (FullOpenSpace.degreePart ℂ) d (strutExponential c) ∈ leggyPart d := by
  refine GradedCompletion.component_exp_mem _ (fun e => ?_) d
  rw [component_ofHomogeneous]
  split_ifs with h
  · subst h
    refine Submodule.smul_mem _ _ ?_
    rw [FullOpenSpace.cls]
    exact Submodule.subset_span ⟨_, _, _, by decide, by decide, rfl⟩
  · exact Submodule.zero_mem _

/-- The second series of the surgery pairing has at least as many legs as vertices. -/
theorem component_surgeryKernel_mem (p : ℕ) (c : ℂ) (d : ℕ) :
    component (FullOpenSpace.degreePart ℂ) d
      (GradedCompletion.exp (-FullOpenSpace.wheelSeries ℂ) * scaledWheels p *
        strutExponential c) ∈ leggyPart d := by
  refine component_mul_mem_leggyPart (fun i => ?_)
    (fun i => component_strutExponential_mem c i) d
  refine component_mul_mem_leggyPart (fun j => ?_) (fun j => ?_) i
  · exact wheelsPart_le_leggyPart j (component_exp_mem (-FullOpenSpace.wheelSeries ℂ) (fun m => by
      rw [map_neg, FullOpenSpace.component_wheelSeries]
      exact Submodule.neg_mem _
        (Submodule.smul_mem _ _ (FullOpenSpace.wheel_mem_wheelsPart ℂ m))) j)
  · rw [component_scaledWheels]
    exact Submodule.smul_mem _ _ (wheelsPart_le_leggyPart j
      (FullOpenSpace.component_wheels_mem ℂ j))

end Aarhus

end
