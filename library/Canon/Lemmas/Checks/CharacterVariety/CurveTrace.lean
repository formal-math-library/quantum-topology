/-
The trace functions of a curve of characters, as functions on its smooth projective model.
-/
import Canon.CharacterVariety.IdealPoint
import Canon.Lemmas.AlgebraicSet.CurvePrimes
import Canon.Lemmas.AlgebraicSet.LineCurve
import Canon.Lemmas.CharacterVariety.Cyclic

/-!
# The values of the trace functions of a curve of characters

On a curve `C` of characters the function `I_γ` has the value `χ(γ)` at the character `χ`.  The
library defines it in the field of rational functions of `C`, whose places are the points of the
smooth projective model.  Here its values at these points are found: at a point that is not ideal
the trace functions take the values of exactly one character on `C`, the image of the point under
the birational map from the model to `C`, and at an ideal point they take those of none.

## Main results

* `existsUnique_isCentre_iff`: in an algebraic set a point of the smooth projective model of a curve
  lies over a point of the curve, and only one, exactly when it is not ideal.
* `existsUnique_character_iff`: the values of the trace functions.
-/

open AlgebraicSet CharacterVariety

namespace Checks.CurveTrace

section Curve

variable {k : Type*} [Field k] [IsAlgClosed k] {V : Type*} {A : Subalgebra k (V → k)}

/-- The point `x` of the smooth projective model of the curve `C` lies over the point `v` of `C`:
every regular function takes at `x` its value at `v`. -/
def IsCentre (C : Curve A) (x : Place k C.functionField) (v : V) : Prop :=
  v ∈ C.carrier ∧ ∀ f : A,
    x.ring.valuation (C.restrict f - algebraMap k C.functionField ((f : V → k) v)) < 1

omit [IsAlgClosed k] in
/-- A constant that is small at a place is zero. -/
theorem eq_zero_of_valuation_algebraMap_lt_one {K : Type*} [Field K] [Algebra k K] (x : Place k K)
    {c : k} (hc : x.ring.valuation (algebraMap k K c) < 1) : c = 0 := by
  by_contra h0
  have h1 := (x.ring.valuation_le_one_iff _).2 (x.algebraMap_mem c⁻¹)
  have h2 : x.ring.valuation (algebraMap k K c) * x.ring.valuation (algebraMap k K c⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ h0, map_one, map_one]
  exact absurd h2 (mul_lt_one_of_lt_of_le hc h1).ne

/-- A point of the smooth projective model that is not ideal lies over a point of the curve. -/
theorem exists_isCentre (hsep : ∀ x y : V, (∀ f : A, (f : V → k) x = (f : V → k) y) → x = y)
    {C : Curve A} {x : Place k C.functionField} (hx : ¬ C.IsIdealPoint x) :
    ∃ v, IsCentre C x v := by
  have hmem (f : A) : C.restrict f ∈ x.ring := by
    by_contra h
    exact hx ⟨f, h⟩
  let φ : A →+* x.ring := (algebraMap A C.functionField).codRestrict x.ring.toSubring hmem
  let P : Ideal A := (IsLocalRing.maximalIdeal x.ring).comap φ
  have hP (f : A) : f ∈ P ↔ x.ring.valuation (C.restrict f) < 1 :=
    x.ring.valuation_lt_one_iff (φ f)
  have h0 (f : A) : f ∈ vanishingIdeal A C.carrier ↔ C.restrict f = 0 :=
    (C.algebraMap_functionField_eq_zero_iff f).symm
  have hlt : vanishingIdeal A C.carrier < P := by
    refine lt_of_le_of_ne (fun f hf => (hP f).2 ?_) fun heq => ?_
    · rw [(h0 f).1 hf, map_zero]
      exact zero_lt_one
    · obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible x.ring
      obtain ⟨f, g, hg, hfg⟩ := C.exists_eq_algebraMap_div ϖ
      have hϖ1 : x.ring.valuation (ϖ : C.functionField) < 1 :=
        (x.ring.valuation_lt_one_iff ϖ).1 ((IsLocalRing.mem_maximalIdeal _).2 hϖ.not_isUnit)
      have hfg' : C.restrict f = ϖ * C.restrict g := ((eq_div_iff hg).1 hfg).symm
      have hf : f ∈ P := by
        rw [hP, hfg', map_mul]
        exact mul_lt_one_of_lt_of_le hϖ1 ((x.ring.valuation_le_one_iff _).2 (hmem g))
      rw [← heq, h0, hfg', mul_eq_zero] at hf
      exact hf.elim (fun h => hϖ.ne_zero (Subtype.ext h)) hg
  have := C.isMaximal_of_lt A hsep hlt
  obtain ⟨v, hv, hvP⟩ := C.exists_vanishingIdeal_singleton_eq_of_le A P hlt.le
  refine ⟨v, hv, fun f => ?_⟩
  have h : f - algebraMap k A ((f : V → k) v) ∈ P := by
    rw [← hvP, mem_vanishingIdeal_singleton]
    simp
  rw [hP, Curve.restrict, map_sub, ← IsScalarTower.algebraMap_apply] at h
  exact h

/-- It suffices to know the values of generators of the regular functions. -/
theorem forall_valuation_lt_one_of_adjoin {C : Curve A} {x : Place k C.functionField} {v : V}
    {S : Set A} (hS : Algebra.adjoin k S = ⊤) (h : ∀ f ∈ S,
      x.ring.valuation (C.restrict f - algebraMap k C.functionField ((f : V → k) v)) < 1) (f : A) :
    x.ring.valuation (C.restrict f - algebraMap k C.functionField ((f : V → k) v)) < 1 := by
  have hle {f : A}
      (h : x.ring.valuation (C.restrict f - algebraMap k C.functionField ((f : V → k) v)) < 1) :
      x.ring.valuation (C.restrict f) ≤ 1 := by
    have h1 := add_mem ((x.ring.valuation_le_one_iff _).1 h.le) (x.algebraMap_mem ((f : V → k) v))
    rwa [sub_add_cancel, ← x.ring.valuation_le_one_iff] at h1
  have hf : f ∈ Algebra.adjoin k S := hS ▸ Algebra.mem_top
  induction hf using Algebra.adjoin_induction with
  | mem f hf => exact h f hf
  | algebraMap r =>
    rw [Curve.restrict, ← IsScalarTower.algebraMap_apply]
    simp
  | add f g _ _ hf hg =>
    have h1 := x.ring.valuation.map_add_lt hf hg
    rwa [← add_sub_add_comm, ← map_add, ← map_add] at h1
  | mul f g _ _ hf hg =>
    have h1 := x.ring.valuation.map_add_lt
      ((map_mul _ _ _).trans_lt (mul_lt_one_of_lt_of_le hg (hle hf)))
      ((map_mul _ _ _).trans_lt (mul_lt_one_of_lt_of_le hf
        ((x.ring.valuation_le_one_iff _).2 (x.algebraMap_mem ((g : V → k) v)))))
    convert h1 using 2
    simp only [Curve.restrict, map_mul, Subalgebra.coe_mul, Pi.mul_apply]
    ring

/-- **The birational map from the smooth projective model to the curve**: a point of the model lies
over exactly one point of the curve when it is not ideal, and over none when it is. -/
theorem existsUnique_isCentre_iff
    (hsep : ∀ x y : V, (∀ f : A, (f : V → k) x = (f : V → k) y) → x = y) (C : Curve A)
    (x : Place k C.functionField) : (∃! v, IsCentre C x v) ↔ ¬ C.IsIdealPoint x := by
  refine ⟨fun ⟨v, hv, _⟩ ⟨f, hf⟩ => hf ?_, fun hx => ?_⟩
  · have h := add_mem ((x.ring.valuation_le_one_iff _).1 (hv.2 f).le)
      (x.algebraMap_mem ((f : V → k) v))
    rwa [sub_add_cancel] at h
  · obtain ⟨v, hv⟩ := exists_isCentre hsep hx
    refine ⟨v, hv, fun w hw => hsep w v fun f => sub_eq_zero.1
      (eq_zero_of_valuation_algebraMap_lt_one x ?_)⟩
    have h := x.ring.valuation.map_sub_lt (hv.2 f) (hw.2 f)
    rwa [sub_sub_sub_cancel_left, ← map_sub] at h

end Curve

variable {G : Type*} [Group G]

/-- A curve of characters: its regular functions take the values of a character `χ` at a point of
the smooth projective model exactly when every trace function `I_γ` takes the value `χ(γ)`. -/
theorem isCentre_iff (C : Curve (characterCoordinateRing G)) (x : Place ℂ C.functionField)
    (χ : characterSet G) : IsCentre C x χ ↔ χ ∈ C.carrier ∧ ∀ γ : G,
      x.ring.valuation (curveTrace C γ - algebraMap ℂ C.functionField (χ.1 γ)) < 1 := by
  refine and_congr_right fun _ => ⟨fun h γ => h _, fun h => ?_⟩
  refine forall_valuation_lt_one_of_adjoin (Algebra.adjoin_adjoin_coe_preimage) ?_
  rintro ⟨_, hf⟩ ⟨γ, rfl⟩
  exact h γ

/-- **The values of the trace functions**: at a point of the smooth projective model of a curve `C`
of characters the functions `I_γ` take the values `χ(γ)` of exactly one character `χ` on `C` when
the point is not ideal, and of none when it is. -/
theorem existsUnique_character_iff (C : Curve (characterCoordinateRing G))
    (x : Place ℂ C.functionField) :
    (∃! χ, χ ∈ C.carrier ∧ ∀ γ : G,
      x.ring.valuation (curveTrace C γ - algebraMap ℂ C.functionField (χ.1 γ)) < 1) ↔
      ¬ C.IsIdealPoint x := by
  simpa only [isCentre_iff] using
    existsUnique_isCentre_iff characterCoordinateRing.eq_of_forall_apply_eq C x

end Checks.CurveTrace
