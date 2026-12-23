/-
Tests for the semisimple commutative Frobenius algebra with given projector traces.
-/
import Canon.Frobenius.Semisimple
import Canon.Frobenius.Handle
import Canon.Frobenius.Category.Sanity
import Canon.Lemmas.Frobenius.Basic
import Canon.Lemmas.Frobenius.Diagonal
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-!
# Tests for `Canon.Frobenius.Semisimple`

The algebra `CommFrobAlgCat.ofTraces θ` is the algebra of functions on `ι`: its projectors `P_i`
are orthogonal idempotents of sum `1`, the trace of `P_i` is `θ i`, the coproduct of `P_i` is
`(θ i)⁻¹ • P_i ⊗ P_i`, the Euler class is `∑ i, (θ i)⁻¹ • P_i` and the trace of its `g`-th power
is `∑ i, θ i ^ (1 - g)`, the values of the source; the trace pairing is nondegenerate and the
dimension is the number of projectors.  The traces, up to order, determine the isomorphism class:
a bijection of the index sets that matches the traces gives an isomorphism, and every morphism
comes from such a bijection; over `ℚ` the algebras with the single traces `1` and `2` are not
isomorphic.  The Euler class is invertible and no element but `0` is nilpotent.  The gauge
theory of the group with two elements has two projectors of trace `1 / 4` and the numbers
`2 ^ (2 g - 1)`.  A trace that is zero is replaced by `1`.
-/

namespace CommFrobAlgCat

open CategoryTheory Finset

open scoped TensorProduct

universe u v

section general

variable {k : Type u} [Field k] {ι : Type v} [Fintype ι] [DecidableEq ι] (θ : ι → k)

/-- The underlying algebra is the algebra of functions on `ι`. -/
theorem coe_ofTraces : (ofTraces θ : Type (max u v)) = (ι → k) :=
  rfl

/-- The projector `P_i` of `ofTraces θ`: the function that is `1` at `i` and `0` elsewhere. -/
def projector (i : ι) : ofTraces θ :=
  Pi.single i (1 : k)

theorem projector_apply (i j : ι) : projector θ i j = if j = i then 1 else 0 :=
  Pi.single_apply i (1 : k) j

/-- The projectors are orthogonal idempotents. -/
theorem projector_mul_projector (i j : ι) :
    projector θ i * projector θ j = if i = j then projector θ i else 0 :=
  Frobenius.Diagonal.single_one_mul_single_one i j

/-- The projectors add up to the unit. -/
theorem sum_projector : ∑ i, projector θ i = 1 :=
  Finset.univ_sum_single (1 : ι → k)

/-- Every element is the combination `∑ i, a i • P_i` of the projectors. -/
theorem eq_sum_smul_projector (a : ofTraces θ) : a = ∑ i, a i • projector θ i := by
  funext l
  have h : (∑ i, a i • projector θ i) l = ∑ i, a i * projector θ i l :=
    Finset.sum_apply l univ fun i => a i • projector θ i
  rw [h, sum_eq_single l]
  · rw [projector_apply, if_pos rfl, mul_one]
  · intro i _ hi
    rw [projector_apply, if_neg (Ne.symm hi), mul_zero]
  · intro hl
    exact absurd (mem_univ l) hl

open Classical in
/-- The trace is `f ↦ ∑ i, θ i * f i`, a zero `θ i` being replaced by `1`. -/
theorem counit_ofTraces (f : ofTraces θ) :
    Coalgebra.counit (R := k) f = ∑ i, (if θ i = 0 then 1 else θ i) * f i := by
  refine (Frobenius.Diagonal.counit_apply _ f).trans (sum_congr rfl fun i _ => ?_)
  by_cases h : θ i = 0
  · rw [dif_pos h, if_pos h]; rfl
  · rw [dif_neg h, if_neg h]; rfl

/-- With nonzero traces the trace is `f ↦ ∑ i, θ i * f i`. -/
theorem counit_ofTraces_of_ne_zero (hθ : ∀ i, θ i ≠ 0) (f : ofTraces θ) :
    Coalgebra.counit (R := k) f = ∑ i, θ i * f i := by
  classical
  rw [counit_ofTraces]
  exact sum_congr rfl fun i _ => by rw [if_neg (hθ i)]

/-- The trace of the projector `P_i` is `θ i`. -/
theorem counit_projector (i : ι) (hθ : θ i ≠ 0) :
    Coalgebra.counit (R := k) (projector θ i) = θ i := by
  classical
  rw [counit_ofTraces, sum_eq_single i]
  · rw [if_neg hθ, projector_apply, if_pos rfl, mul_one]
  · intro j _ hj
    rw [projector_apply, if_neg hj, mul_zero]
  · intro h
    exact absurd (mem_univ i) h

/-- A trace that is zero is replaced by `1`: the projector `P_i` then has the trace `1`. -/
theorem counit_projector_of_eq_zero (i : ι) (hθ : θ i = 0) :
    Coalgebra.counit (R := k) (projector θ i) = 1 := by
  classical
  rw [counit_ofTraces, sum_eq_single i]
  · rw [if_pos hθ, projector_apply, if_pos rfl, mul_one]
  · intro j _ hj
    rw [projector_apply, if_neg hj, mul_zero]
  · intro h
    exact absurd (mem_univ i) h

/-- The coproduct of the projector `P_i` is `(θ i)⁻¹ • P_i ⊗ P_i`. -/
theorem comul_projector (i : ι) (hθ : θ i ≠ 0) :
    Coalgebra.comul (R := k) (projector θ i) =
      (θ i)⁻¹ • (projector θ i ⊗ₜ[k] projector θ i) := by
  classical
  refine (Frobenius.Diagonal.comul_single _ i (1 : k)).trans ?_
  rw [one_mul, dif_neg hθ]
  rfl

/-- The Euler class is the function `i ↦ (θ i)⁻¹`, that is `∑ i, (θ i)⁻¹ • P_i`. -/
theorem handleElement_ofTraces (hθ : ∀ i, θ i ≠ 0) (i : ι) :
    FrobeniusAlgebra.handleElement k (ofTraces θ) i = (θ i)⁻¹ := by
  classical
  refine (congrFun (Frobenius.Diagonal.mul'_comul_one _) i).trans ?_
  rw [dif_neg (hθ i)]
  rfl

/-- The trace of the `g`-th power of the Euler class, the number that the field theory of the
algebra gives to a closed surface of genus `g`, is `∑ i, θ i ^ (1 - g)`. -/
theorem counit_handleElement_pow_ofTraces (hθ : ∀ i, θ i ≠ 0) (g : ℕ) :
    Coalgebra.counit (R := k) (FrobeniusAlgebra.handleElement k (ofTraces θ) ^ g) =
      ∑ i, θ i ^ (1 - (g : ℤ)) := by
  rw [counit_ofTraces_of_ne_zero θ hθ]
  refine sum_congr rfl fun i _ => ?_
  have h : (FrobeniusAlgebra.handleElement k (ofTraces θ) ^ g) i =
      FrobeniusAlgebra.handleElement k (ofTraces θ) i ^ g := rfl
  rw [h, handleElement_ofTraces θ hθ, zpow_sub₀ (hθ i), zpow_one, zpow_natCast, inv_pow,
    div_eq_mul_inv]

/-- The trace of the Euler class, the number that the field theory of the algebra gives to the
torus, is the number of projectors, whatever the traces are. -/
theorem counit_handleElement_ofTraces :
    Coalgebra.counit (R := k) (FrobeniusAlgebra.handleElement k (ofTraces θ)) =
      (Fintype.card ι : k) := by
  classical
  refine (Frobenius.Diagonal.counit_apply _ _).trans ?_
  have h : ∀ i, FrobeniusAlgebra.handleElement k (ofTraces θ) i = _ :=
    fun i => congrFun (Frobenius.Diagonal.mul'_comul_one _) i
  simp [h]

/-- The Euler class is invertible: this characterises the semisimple Frobenius algebras. -/
theorem isUnit_handleElement_ofTraces :
    IsUnit (FrobeniusAlgebra.handleElement k (ofTraces θ)) := by
  classical
  have h : FrobeniusAlgebra.handleElement k (ofTraces θ) = fun i =>
      (((if h : θ i = 0 then 1 else Units.mk0 (θ i) h)⁻¹ : kˣ) : k) :=
    Frobenius.Diagonal.mul'_comul_one _
  rw [h]
  refine ⟨⟨fun i => (((if h : θ i = 0 then 1 else Units.mk0 (θ i) h)⁻¹ : kˣ) : k),
    fun i => ((if h : θ i = 0 then 1 else Units.mk0 (θ i) h : kˣ) : k), ?_, ?_⟩, rfl⟩
  · funext i
    exact Units.inv_mul _
  · funext i
    exact Units.mul_inv _

/-- The algebra has no nilpotent element but `0`, unlike the cohomology ring of a closed
manifold of positive dimension, which is not semisimple. -/
theorem eq_zero_of_pow_eq_zero_ofTraces (a : ofTraces θ) (n : ℕ) (h : a ^ n = 0) : a = 0 := by
  funext i
  have h1 : a i ^ n = 0 := congrFun h i
  exact eq_zero_of_pow_eq_zero h1

/-- The trace pairing `(f, g) ↦ ε (f * g)` is nondegenerate. -/
theorem counit_mul_nondegenerate_ofTraces (f : ofTraces θ)
    (h : ∀ g : ofTraces θ, Coalgebra.counit (R := k) (f * g) = 0) : f = 0 := by
  classical
  funext i
  have h1 := h (projector θ i)
  have h2 : ∀ j, (f * projector θ i) j = f j * projector θ i j := fun j => rfl
  rw [counit_ofTraces, sum_eq_single i] at h1
  · rw [h2, projector_apply, if_pos rfl, mul_one] at h1
    by_cases h0 : θ i = 0
    · rw [if_pos h0, one_mul] at h1
      exact h1
    · rw [if_neg h0] at h1
      exact (mul_eq_zero.1 h1).resolve_left h0
  · intro j _ hj
    rw [h2, projector_apply, if_neg hj, mul_zero, mul_zero]
  · intro hi
    exact absurd (mem_univ i) hi

/-- The dimension is the number of projectors. -/
theorem finrank_ofTraces : Module.finrank k (ofTraces θ) = Fintype.card ι :=
  Module.finrank_fintype_fun_eq_card k

end general

/-! ### The traces determine the isomorphism class -/

section classification

variable {k : Type u} [Field k] {ι ι' : Type u} [Fintype ι] [DecidableEq ι] [Fintype ι']
  [DecidableEq ι'] {θ : ι → k} {θ' : ι' → k}

/-- A bijection of the index sets that matches the traces gives an isomorphism: the algebras
with the same traces, up to order, are isomorphic. -/
theorem exists_hom_ofTraces_of_equiv (hθ : ∀ i, θ i ≠ 0) (e : ι ≃ ι')
    (h : ∀ i, θ' (e i) = θ i) :
    ∃ f : ofTraces θ ⟶ ofTraces θ', ∀ (a : ofTraces θ) (i : ι), f a (e i) = a i := by
  have hθ' : ∀ j, θ' j ≠ 0 := fun j => by
    rw [← e.apply_symm_apply j, h]
    exact hθ _
  let E : ofTraces θ ≃ₐ[k] ofTraces θ' := AlgEquiv.piCongrLeft' k (fun _ : ι => k) e
  have hE : ∀ (a : ofTraces θ) (j : ι'), E a j = a (e.symm j) := fun a j => rfl
  obtain ⟨f, hf⟩ := FrobeniusAlgebra.exists_bialgHom_of_algEquiv E (fun a => by
    rw [counit_ofTraces_of_ne_zero θ' hθ', counit_ofTraces_of_ne_zero θ hθ]
    refine (Fintype.sum_equiv e _ _ fun i => ?_).symm
    rw [hE, e.symm_apply_apply, h])
  exact ⟨f, fun a i => (congrFun (hf a) (e i)).trans (by rw [hE, e.symm_apply_apply])⟩

/-- Every morphism between two such algebras comes from a bijection of the index sets that
matches the traces: the isomorphism class determines the traces up to order. -/
theorem exists_equiv_of_hom_ofTraces (hθ : ∀ i, θ i ≠ 0) (hθ' : ∀ j, θ' j ≠ 0)
    (f : ofTraces θ ⟶ ofTraces θ') :
    ∃ e : ι ≃ ι', (∀ i, θ' (e i) = θ i) ∧ ∀ (a : ofTraces θ) (i : ι), f a (e i) = a i := by
  classical
  let F : ofTraces θ →ₐc[k] ofTraces θ' := f
  have hbij : Function.Bijective F := FrobeniusAlgebra.bialgHom_bijective F
  -- the values of the image of a projector are `0` or `1`
  have hidem : ∀ (i : ι) (j : ι'), F (projector θ i) j = 0 ∨ F (projector θ i) j = 1 := by
    intro i j
    have h1 : F (projector θ i) * F (projector θ i) = F (projector θ i) := by
      rw [← map_mul, projector_mul_projector, if_pos rfl]
    have h3 : F (projector θ i) j * F (projector θ i) j = F (projector θ i) j := congrFun h1 j
    rcases eq_or_ne (F (projector θ i) j) 0 with h0 | h0
    · exact Or.inl h0
    · exact Or.inr (mul_left_cancel₀ h0 (h3.trans (mul_one _).symm))
  have horth : ∀ (i i' : ι) (j : ι'), i ≠ i' →
      F (projector θ i) j = 1 → F (projector θ i') j = 0 := by
    intro i i' j hii h1
    have h2 : F (projector θ i) * F (projector θ i') = 0 := by
      rw [← map_mul, projector_mul_projector, if_neg hii, map_zero]
    have h3 : F (projector θ i) j * F (projector θ i') j = 0 := congrFun h2 j
    rw [h1, one_mul] at h3
    exact h3
  have hsum : ∀ j : ι', ∑ i, F (projector θ i) j = 1 := by
    intro j
    have h1 : F (∑ i, projector θ i) = 1 := by
      rw [sum_projector, map_one]
    rw [map_sum] at h1
    have h2 : (∑ i, F (projector θ i)) j = ∑ i, F (projector θ i) j :=
      Finset.sum_apply j univ fun i => F (projector θ i)
    rw [← h2, h1]
    rfl
  have hex : ∀ j : ι', ∃ i, F (projector θ i) j = 1 := by
    intro j
    by_contra hno
    push Not at hno
    have h0 : ∑ i, F (projector θ i) j = 0 :=
      sum_eq_zero fun i _ => (hidem i j).resolve_right (hno i)
    rw [hsum j] at h0
    exact one_ne_zero h0
  choose τ hτ using hex
  have hval : ∀ (a : ofTraces θ) (j : ι'), F a j = a (τ j) := by
    intro a j
    have h1 : F a = ∑ i, a i • F (projector θ i) := by
      conv_lhs => rw [eq_sum_smul_projector θ a]
      rw [map_sum]
      exact sum_congr rfl fun i _ => map_smul F (a i) (projector θ i)
    have h2 : (∑ i, a i • F (projector θ i)) j = ∑ i, a i * F (projector θ i) j :=
      Finset.sum_apply j univ fun i => a i • F (projector θ i)
    rw [h1, h2, sum_eq_single (τ j)]
    · rw [hτ j, mul_one]
    · intro i _ hi
      rw [horth (τ j) i j (Ne.symm hi) (hτ j), mul_zero]
    · intro hl
      exact absurd (mem_univ _) hl
  have hτinj : Function.Injective τ := by
    intro j j' hjj
    by_contra hne
    obtain ⟨a, ha⟩ := hbij.2 (projector θ' j)
    have h1 : F a j = 1 := by rw [ha, projector_apply, if_pos rfl]
    have h2 : F a j' = 0 := by rw [ha, projector_apply, if_neg (Ne.symm hne)]
    rw [hval, hjj] at h1
    rw [hval, h1] at h2
    exact one_ne_zero h2
  have hτsurj : Function.Surjective τ := by
    intro i
    by_contra hno
    push Not at hno
    have h1 : F (projector θ i) = 0 := by
      funext j
      rw [hval, projector_apply, if_neg (hno j)]
      rfl
    have h2 : projector θ i = 0 := hbij.1 (h1.trans (map_zero F).symm)
    have h3 : projector θ i i = 0 := congrFun h2 i
    rw [projector_apply, if_pos rfl] at h3
    exact one_ne_zero h3
  let e' : ι' ≃ ι := Equiv.ofBijective τ ⟨hτinj, hτsurj⟩
  have he' : ∀ i, τ (e'.symm i) = i := fun i => e'.apply_symm_apply i
  refine ⟨e'.symm, fun i => ?_, fun a i => ?_⟩
  · have h1 : Coalgebra.counit (R := k) (F (projector θ i)) =
        Coalgebra.counit (R := k) (projector θ i) :=
      LinearMap.congr_fun F.counit_comp _
    rw [counit_projector θ i (hθ i), counit_ofTraces_of_ne_zero θ' hθ',
      sum_eq_single (e'.symm i)] at h1
    · rw [hval, he', projector_apply, if_pos rfl, mul_one] at h1
      exact h1
    · intro j _ hj
      have h2 : τ j ≠ i := fun h => hj (by rw [← h]; exact (e'.symm_apply_apply j).symm)
      rw [hval, projector_apply, if_neg h2, mul_zero]
    · intro hl
      exact absurd (mem_univ _) hl
  · show F a (e'.symm i) = a i
    rw [hval, he']

/-- Two such algebras are isomorphic exactly when their traces agree up to order. -/
theorem nonempty_iso_ofTraces_iff (hθ : ∀ i, θ i ≠ 0) (hθ' : ∀ j, θ' j ≠ 0) :
    Nonempty (ofTraces θ ≅ ofTraces θ') ↔ ∃ e : ι ≃ ι', ∀ i, θ' (e i) = θ i := by
  constructor
  · rintro ⟨φ⟩
    obtain ⟨e, he, -⟩ := exists_equiv_of_hom_ofTraces hθ hθ' φ.hom
    exact ⟨e, he⟩
  · rintro ⟨e, he⟩
    obtain ⟨f, -⟩ := exists_hom_ofTraces_of_equiv hθ e he
    have := Sanity.isIso f
    exact ⟨asIso f⟩

end classification

/-! ### Examples -/

/-- The algebra over `ℚ` with one projector of trace `2`: the trace of the unit is `2`. -/
theorem counit_one_two :
    Coalgebra.counit (R := ℚ) (1 : ofTraces fun _ : Unit => (2 : ℚ)) = 2 := by
  rw [← sum_projector, map_sum]
  simp [counit_projector]

/-- The default: with the trace `0` the unit of the algebra with one projector has the trace
`1`. -/
theorem counit_one_zero :
    Coalgebra.counit (R := ℚ) (1 : ofTraces fun _ : Unit => (0 : ℚ)) = 1 := by
  rw [← sum_projector, map_sum]
  simp [counit_projector_of_eq_zero]

/-- Over `ℚ` the algebras with one projector of trace `1` and of trace `2` are not
isomorphic. -/
theorem not_nonempty_iso_one_two :
    ¬ Nonempty ((ofTraces fun _ : Unit => (1 : ℚ)) ≅ ofTraces fun _ : Unit => (2 : ℚ)) := by
  rw [nonempty_iso_ofTraces_iff (fun _ => one_ne_zero) (fun _ => two_ne_zero)]
  rintro ⟨e, he⟩
  have := he ()
  norm_num at this

/-- The complex algebra with two projectors of traces `1` and `2` has the numbers
`1 + 2 ^ (1 - g)` in genus `g`: `3` for the sphere, `2` for the torus, `3 / 2` in genus `2`. -/
theorem counit_handleElement_pow_one_two (g : ℕ) :
    Coalgebra.counit (R := ℂ) (FrobeniusAlgebra.handleElement ℂ
      (ofTraces fun b : Bool => if b then (1 : ℂ) else 2) ^ g) = 1 + 2 ^ (1 - (g : ℤ)) := by
  rw [counit_handleElement_pow_ofTraces _ (fun b => by cases b <;> norm_num)]
  simp

/-- The gauge theory of the group with two elements: two projectors, one for each irreducible
representation `V`, of trace `(dim V / 2) ^ 2 = 1 / 4`.  In genus `g` its number is
`2 ^ (2 g - 1)`: the number `2 ^ (2 g)` of homomorphisms from the fundamental group of the
surface to the group, divided by the order of the group. -/
theorem counit_handleElement_pow_quarter (g : ℕ) :
    Coalgebra.counit (R := ℂ) (FrobeniusAlgebra.handleElement ℂ
      (ofTraces fun _ : Bool => (1 / 4 : ℂ)) ^ g) = 2 ^ (2 * (g : ℤ) - 1) := by
  rw [counit_handleElement_pow_ofTraces _ (fun _ => by norm_num), Fintype.sum_bool]
  have h4 : (1 / 4 : ℂ) = 2 ^ (-2 : ℤ) := by norm_num
  rw [h4, ← zpow_mul, ← two_mul, ← zpow_one_add₀ two_ne_zero]
  congr 1
  ring

end CommFrobAlgCat
