/-
Weight systems as linear functionals on the space of framed chord diagrams of one order.
-/
import Canon.ChordDiagram.WeightSystem
import Canon.Lemmas.ChordDiagram.CrossWeight

/-!
# Weight systems and the space of framed chord diagrams

The framed counterparts of the facts on which the functional of an unframed weight system
rests, for all weight systems and the space of chord diagrams modulo the four-term relations
alone.

* The four diagrams of a four-term combination have the same number of chords, so the part of
  order `n` of a combination of four-term relations has class zero in the part of degree `n` of
  the space of chord diagrams (`ChordDiagram.Space.linearCombination_ofDegree_eq_zero`).
* The linear extension of a weight system of order `n` vanishes on the four-term relations
  (`ChordDiagram.fourTerm_le_ker`); a linear map on the part of degree `n` of the space of chord
  diagrams is known from its values at the classes of the diagrams with `n` chords
  (`ChordDiagram.Space.degree_hom_ext`); and the values of a linear functional at these classes
  form a weight system (`ChordDiagram.apply_class_mem_weightSystem`).
* The function that is one on every chord diagram with `n` chords is a weight system of order
  `n` (`ChordDiagram.one_mem_weightSystem`); it is not unframed for `n ≥ 1`.
-/

noncomputable section

namespace ChordDiagram

open Finsupp

variable (R : Type*) [CommRing R] (n : ℕ)

/-- The class of a chord diagram, as an element of the part of degree `n` of the space of chord
diagrams on a circle, if the diagram has `n` chords, and zero otherwise. -/
def Space.ofDegree (D : OnCircles 1) : Space.degree R 1 n :=
  if h : D.order = n then ⟨Space.of R D, Submodule.subset_span ⟨D, h, rfl⟩⟩ else 0

/-- The underlying element of `ChordDiagram.Space.ofDegree`. -/
theorem Space.coe_ofDegree (D : OnCircles 1) :
    (Space.ofDegree R n D : Space R 1) = if D.order = n then Space.of R D else 0 := by
  unfold Space.ofDegree
  split_ifs <;> rfl

/-- The four-term relations are homogeneous: the four diagrams of a four-term combination have
the same number of chords, so the part of order `n` of a combination of four-term relations has
class zero in the part of degree `n` of the space of chord diagrams. -/
theorem Space.linearCombination_ofDegree_eq_zero {x : OnCircles 1 →₀ R}
    (hx : x ∈ fourTerm R 1) :
    Finsupp.linearCombination R (Space.ofDegree R n) x = 0 := by
  have hle : fourTerm R 1
      ≤ LinearMap.ker (Finsupp.linearCombination R (Space.ofDegree R n)) := by
    refine Submodule.span_le.mpr ?_
    rintro x ⟨w, a, b, c₁, c₂, i₁, i₂, k₁, k₂, k₃, k₄, h₁, h₂, hne, rfl⟩
    have hi₁ : i₁ < (w c₁).length := (List.getElem?_eq_some_iff.mp h₁).1
    have hi₂ : i₂ < (w c₂).length := (List.getElem?_eq_some_iff.mp h₂).1
    have hmem : (single (OnCircles.mk _ k₁) 1 - single (OnCircles.mk _ k₂) 1
        + single (OnCircles.mk _ k₃) 1 - single (OnCircles.mk _ k₄) 1 : OnCircles 1 →₀ R)
          ∈ fourTerm R 1 :=
      Submodule.subset_span ⟨w, a, b, c₁, c₂, i₁, i₂, k₁, k₂, k₃, k₄, h₁, h₂, hne, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    simp only [map_sub, map_add, Finsupp.linearCombination_single, one_smul]
    apply Subtype.ext
    simp only [Submodule.coe_sub, Submodule.coe_add, Space.coe_ofDegree,
      order_mk_insertAt_one hi₁.le k₁, order_mk_insertAt_one (Nat.succ_le_of_lt hi₁) k₂,
      order_mk_insertAt_one hi₂.le k₃, order_mk_insertAt_one (Nat.succ_le_of_lt hi₂) k₄,
      ZeroMemClass.coe_zero]
    split_ifs with h
    · exact (Submodule.Quotient.mk_eq_zero (fourTerm R 1)).mpr hmem
    · abel
  exact LinearMap.mem_ker.mp (hle hx)

/-- The linear extension of a weight system of order `n`, with the value zero on the diagrams of
other orders, vanishes on the four-term relations. -/
theorem fourTerm_le_ker (w : weightSystem R n) :
    fourTerm R 1 ≤ LinearMap.ker (Finsupp.linearCombination R (extendByZero R n w.1)) :=
  fun x hx => LinearMap.mem_ker.mpr (w.2 x hx)

/-- Two linear maps on the part of degree `n` of the space of chord diagrams on a circle that
agree on the classes of the chord diagrams with `n` chords are equal. -/
theorem Space.degree_hom_ext {M : Type*} [AddCommMonoid M] [Module R M]
    {φ ψ : Space.degree R 1 n →ₗ[R] M}
    (h : ∀ D : {D : OnCircles 1 // D.order = n},
      φ ⟨Submodule.Quotient.mk (single D.1 1), Submodule.subset_span ⟨D.1, D.2, rfl⟩⟩
        = ψ ⟨Submodule.Quotient.mk (single D.1 1), Submodule.subset_span ⟨D.1, D.2, rfl⟩⟩) :
    φ = ψ := by
  ext ⟨x, hx⟩
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨D, hD, rfl⟩ := hy
    exact h ⟨D, hD⟩
  | zero => exact (map_zero φ).trans (map_zero ψ).symm
  | add y z hy hz ihy ihz =>
    have e : (⟨y + z, Submodule.add_mem _ hy hz⟩ : Space.degree R 1 n)
        = ⟨y, hy⟩ + ⟨z, hz⟩ := rfl
    rw [e, map_add, map_add, ihy, ihz]
  | smul c y hy ihy =>
    have e : (⟨c • y, Submodule.smul_mem _ c hy⟩ : Space.degree R 1 n)
        = c • ⟨y, hy⟩ := rfl
    rw [e, map_smul, map_smul, ihy]

/-- The values of a linear functional on the part of degree `n` of the space of chord diagrams
at the classes of the chord diagrams with `n` chords form a weight system: the four-term
relations are homogeneous. -/
theorem apply_class_mem_weightSystem (φ : Space.degree R 1 n →ₗ[R] R) :
    (fun D : {D : OnCircles 1 // D.order = n} =>
      φ ⟨Submodule.Quotient.mk (single D.1 1), Submodule.subset_span ⟨D.1, D.2, rfl⟩⟩)
      ∈ weightSystem R n := by
  have key : Finsupp.linearCombination R
      (extendByZero R n fun D : {D : OnCircles 1 // D.order = n} =>
        φ ⟨Submodule.Quotient.mk (single D.1 1), Submodule.subset_span ⟨D.1, D.2, rfl⟩⟩)
      = φ ∘ₗ Finsupp.linearCombination R (Space.ofDegree R n) := by
    refine Finsupp.lhom_ext fun D r => ?_
    rw [Finsupp.linearCombination_single, LinearMap.comp_apply,
      Finsupp.linearCombination_single, map_smul]
    congr 1
    unfold extendByZero Space.ofDegree
    split_ifs with h
    · rfl
    · exact (map_zero φ).symm
  intro x hx
  rw [key, LinearMap.comp_apply, Space.linearCombination_ofDegree_eq_zero R n hx, map_zero]

/-- The function that is one on every chord diagram with `n` chords satisfies the four-term
relations, whose four diagrams have the same number of chords: it is a weight system of order
`n`. -/
theorem one_mem_weightSystem :
    (fun _ => 1 : {D : OnCircles 1 // D.order = n} → R) ∈ weightSystem R n := by
  have hle : fourTerm R 1 ≤ LinearMap.ker
      (Finsupp.linearCombination R (extendByZero R n fun _ => (1 : R))) := by
    refine Submodule.span_le.mpr ?_
    rintro x ⟨w, a, b, c₁, c₂, i₁, i₂, k₁, k₂, k₃, k₄, h₁, h₂, hne, rfl⟩
    have hi₁ : i₁ < (w c₁).length := (List.getElem?_eq_some_iff.mp h₁).1
    have hi₂ : i₂ < (w c₂).length := (List.getElem?_eq_some_iff.mp h₂).1
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    simp only [map_sub, map_add, Finsupp.linearCombination_single, one_smul, extendByZero,
      order_mk_insertAt_one hi₁.le k₁, order_mk_insertAt_one (Nat.succ_le_of_lt hi₁) k₂,
      order_mk_insertAt_one hi₂.le k₃, order_mk_insertAt_one (Nat.succ_le_of_lt hi₂) k₄]
    split_ifs <;> ring
  exact fun x hx => LinearMap.mem_ker.mp (hle hx)

end ChordDiagram

end
