/-
The real part of a combination of chord diagrams with complex coefficients.
-/
import Canon.Lemmas.ChordDiagram.Functional
import Mathlib.LinearAlgebra.Complex.Module

/-!
# The real part of a class of chord diagrams

The relations among chord diagrams, the four-term relations and the one-term relations, have
integer coefficients. Hence the map that replaces every coefficient of a combination of diagrams
with complex coefficients by its real part passes to the quotient: it is a real linear map from
the space of unframed chord diagrams over `ℂ` to the space over `ℝ`.

## Main definitions

* `ChordDiagram.ReducedSpace.realPart k`: the real part, coefficient by coefficient, of a class
  of chord diagrams on `k` circles with complex coefficients.
* `ChordDiagram.ReducedSpace.degreeRealPart k m`: its restriction to the classes of degree `m`.
-/

noncomputable section

namespace ChordDiagram

open Finsupp

variable {k : ℕ}

/-- The class, in the space of unframed chord diagrams over `ℝ`, of the real part of a
combination of chord diagrams with complex coefficients: the sum of `Re (c D) • [D]` over the
diagrams `D`, where `c D` is the coefficient of `D`. -/
def realPartClass (k : ℕ) : (OnCircles k →₀ ℂ) →ₗ[ℝ] ReducedSpace ℝ k :=
  Finsupp.lsum ℝ fun D => (LinearMap.toSpanSingleton ℝ _ (ReducedSpace.of ℝ D)).comp Complex.reLm

/-- The real part of the multiple `c D` of a chord diagram `D` is the class of `D` over `ℝ` times
the real part of `c`. -/
theorem realPartClass_single (D : OnCircles k) (c : ℂ) :
    realPartClass k (single D c) = c.re • ReducedSpace.of ℝ D := by
  rw [realPartClass, Finsupp.lsum_single]
  rfl

/-- The real part of a complex multiple of a relation among chord diagrams is a relation: the
relations have integer coefficients. -/
theorem realPartClass_eq_zero {x : OnCircles k →₀ ℂ} (hx : x ∈ fourTerm ℂ k ⊔ oneTerm ℂ k) :
    realPartClass k x = 0 := by
  suffices h : ∀ y ∈ fourTerm ℂ k ⊔ oneTerm ℂ k, ∀ c : ℂ, realPartClass k (c • y) = 0 by
    simpa using h x hx 1
  intro y hy
  obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Submodule.mem_sup.1 hy
  intro c
  have h4 : ∀ c : ℂ, realPartClass k (c • y₁) = 0 := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy₁
    · rintro _ ⟨w, a, b, c₁, c₂, i₁, i₂, h₁, h₂, h₃, h₄, ha₁, ha₂, hne, rfl⟩ c
      simp only [smul_sub, smul_add, Finsupp.smul_single, smul_eq_mul, mul_one, map_sub,
        map_add, realPartClass_single]
      rw [← smul_sub, ← smul_add, ← smul_sub,
        ReducedSpace.of_sub_of_add_of_sub_of ℝ w a b c₁ c₂ i₁ i₂ h₁ h₂ h₃ h₄ ha₁ ha₂ hne,
        smul_zero]
    · intro c
      rw [smul_zero, map_zero]
    · intro u v _ _ hu hv c
      rw [smul_add, map_add, hu c, hv c, add_zero]
    · intro d u _ hu c
      rw [smul_smul]
      exact hu (c * d)
  have h1 : ∀ c : ℂ, realPartClass k (c • y₂) = 0 := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy₂
    · rintro _ ⟨D, hD, rfl⟩ c
      rw [Finsupp.smul_single, realPartClass_single,
        ReducedSpace.of_eq_zero_of_hasIsolatedChord ℝ hD, smul_zero]
    · intro c
      rw [smul_zero, map_zero]
    · intro u v _ _ hu hv c
      rw [smul_add, map_add, hu c, hv c, add_zero]
    · intro d u _ hu c
      rw [smul_smul]
      exact hu (c * d)
  rw [smul_add, map_add, h4 c, h1 c, add_zero]

/-- The real part of a class of chord diagrams on `k` circles with complex coefficients: the
real linear map from the space of unframed chord diagrams over `ℂ` to the space over `ℝ` that
replaces every coefficient by its real part, so that the class of `∑ c D • D` goes to the class
of `∑ Re (c D) • D`. The relations among the diagrams have integer coefficients, which makes it
well defined on classes. -/
def ReducedSpace.realPart (k : ℕ) : ReducedSpace ℂ k →ₗ[ℝ] ReducedSpace ℝ k :=
  { QuotientAddGroup.lift (fourTerm ℂ k ⊔ oneTerm ℂ k).toAddSubgroup
      (realPartClass k).toAddMonoidHom (fun _ hx => realPartClass_eq_zero hx) with
    map_smul' := by
      rintro r ⟨x⟩
      have h1 : (r • (Submodule.Quotient.mk x : ReducedSpace ℂ k)) =
          Submodule.Quotient.mk (r • x) := by
        rw [← Complex.coe_smul r x]
        rfl
      show QuotientAddGroup.lift _ (realPartClass k).toAddMonoidHom _
        (r • (Submodule.Quotient.mk x : ReducedSpace ℂ k)) = r • realPartClass k x
      rw [h1]
      exact (realPartClass k).map_smul r x }

/-- The real part of a class is the class of the real part of a representative. -/
theorem ReducedSpace.realPart_mk (x : OnCircles k →₀ ℂ) :
    ReducedSpace.realPart k (Submodule.Quotient.mk x) = realPartClass k x :=
  rfl

/-- The real part of a complex multiple of the class of a diagram is the multiple, by the real
part of the coefficient, of the class of the diagram. -/
theorem ReducedSpace.realPart_smul_of (c : ℂ) (D : OnCircles k) :
    ReducedSpace.realPart k (c • ReducedSpace.of ℂ D) = c.re • ReducedSpace.of ℝ D := by
  have h : c • ReducedSpace.of ℂ D = Submodule.Quotient.mk (single D c) := by
    have h1 : (single D c : OnCircles k →₀ ℂ) = c • single D 1 := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [h1]
    rfl
  rw [h, ReducedSpace.realPart_mk, realPartClass_single]

/-- The real part of the class of a diagram is the class of the diagram. -/
theorem ReducedSpace.realPart_of (D : OnCircles k) :
    ReducedSpace.realPart k (ReducedSpace.of ℂ D) = ReducedSpace.of ℝ D := by
  have h := ReducedSpace.realPart_smul_of 1 D
  rwa [one_smul, Complex.one_re, one_smul] at h

/-- The real part of a combination of classes of diagrams with real coefficients is the same
combination in the space over `ℝ`. -/
theorem ReducedSpace.realPart_sum_ofReal (c : OnCircles k →₀ ℝ) :
    ReducedSpace.realPart k (c.sum fun D r => (r : ℂ) • ReducedSpace.of ℂ D) =
      c.sum fun D r => r • ReducedSpace.of ℝ D := by
  rw [Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun D _ => ?_
  rw [ReducedSpace.realPart_smul_of, Complex.ofReal_re]

/-- The real part of a combination of classes of diagrams with rational coefficients is the
same combination in the space over `ℝ`. -/
theorem ReducedSpace.realPart_sum_ratCast (c : OnCircles k →₀ ℚ) :
    ReducedSpace.realPart k (c.sum fun D q => algebraMap ℚ ℂ q • ReducedSpace.of ℂ D) =
      c.sum fun D q => (q : ℝ) • ReducedSpace.of ℝ D := by
  rw [Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun D _ => ?_
  rw [ReducedSpace.realPart_smul_of, eq_ratCast, Complex.ratCast_re]

/-- Induction on the classes of combinations of chord diagrams: a property that holds for zero
and for the multiples of the classes of the diagrams, and is kept by sums, holds for every
element of the space of unframed chord diagrams. -/
theorem ReducedSpace.induction_on {R : Type*} [CommRing R] {P : ReducedSpace R k → Prop}
    (x : ReducedSpace R k) (h0 : P 0) (hadd : ∀ x y, P x → P y → P (x + y))
    (hsmul : ∀ (r : R) (D : OnCircles k), P (r • ReducedSpace.of R D)) : P x := by
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  induction f using Finsupp.induction_linear with
  | zero => exact h0
  | add f g hf hg => exact hadd _ _ hf hg
  | single D r =>
    have h1 : (single D r : OnCircles k →₀ R) = r • single D 1 := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [h1]
    exact hsmul r D

/-- The space of unframed chord diagrams over `ℝ` lies in the space over `ℂ`, by a real linear
map that sends the class of each diagram to its class, and the real part is a retraction onto
it. -/
theorem ReducedSpace.exists_linearMap_realPart_eq (k : ℕ) :
    ∃ ι : ReducedSpace ℝ k →ₗ[ℝ] ReducedSpace ℂ k,
      (∀ D, ι (ReducedSpace.of ℝ D) = ReducedSpace.of ℂ D) ∧
        ∀ x, ReducedSpace.realPart k (ι x) = x := by
  obtain ⟨ι, hι⟩ := ReducedSpace.exists_linearMap_of_diagram ℝ (N := ReducedSpace ℂ k)
    (fun D => ReducedSpace.of ℂ D) (ReducedSpace.of_sub_of_add_of_sub_of ℂ)
    (fun D hD => ReducedSpace.of_eq_zero_of_hasIsolatedChord ℂ hD)
  refine ⟨ι, hι, fun x => ?_⟩
  induction x using ReducedSpace.induction_on with
  | h0 => rw [map_zero, map_zero]
  | hadd x y hx hy => rw [map_add, map_add, hx, hy]
  | hsmul r D => rw [map_smul, map_smul, hι, ReducedSpace.realPart_of]

/-- The real part of a class of degree `m` has degree `m`. -/
theorem ReducedSpace.realPart_mem_degree {m : ℕ} {x : ReducedSpace ℂ k}
    (hx : x ∈ ReducedSpace.degree ℂ k m) :
    ReducedSpace.realPart k x ∈ ReducedSpace.degree ℝ k m := by
  suffices h : ∀ c : ℂ, ReducedSpace.realPart k (c • x) ∈ ReducedSpace.degree ℝ k m by
    simpa using h 1
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨D, hD, rfl⟩ c
    rw [ReducedSpace.realPart_smul_of]
    refine Submodule.smul_mem _ _ ?_
    have hD' : D.order = m := hD
    rw [← hD']
    exact ReducedSpace.of_mem_degree ℝ D
  · intro c
    rw [smul_zero, map_zero]
    exact Submodule.zero_mem _
  · intro u v _ _ hu hv c
    rw [smul_add, map_add]
    exact Submodule.add_mem _ (hu c) (hv c)
  · intro d u _ hu c
    rw [smul_smul]
    exact hu (c * d)

/-- The real part of a class of chord diagrams of degree `m` on `k` circles with complex
coefficients, as a class of degree `m` with real coefficients: the restriction of
`ReducedSpace.realPart` to the parts of degree `m`. -/
def ReducedSpace.degreeRealPart (k m : ℕ) :
    ReducedSpace.degree ℂ k m →ₗ[ℝ] ReducedSpace.degree ℝ k m where
  toFun x := ⟨ReducedSpace.realPart k x, ReducedSpace.realPart_mem_degree x.2⟩
  map_add' x y := Subtype.ext (map_add (ReducedSpace.realPart k) (x : ReducedSpace ℂ k) y)
  map_smul' r x := Subtype.ext (map_smul (ReducedSpace.realPart k) r (x : ReducedSpace ℂ k))

/-- The value of the real part on the classes of degree `m` is the real part. -/
theorem ReducedSpace.coe_degreeRealPart {m : ℕ} (x : ReducedSpace.degree ℂ k m) :
    (ReducedSpace.degreeRealPart k m x : ReducedSpace ℝ k) =
      ReducedSpace.realPart k (x : ReducedSpace ℂ k) :=
  rfl

end ChordDiagram

end
