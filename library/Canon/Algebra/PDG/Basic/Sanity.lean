/-
Tests for p-DG algebras.
-/
import Canon.Algebra.PDG.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Tests for p-DG algebras

The polynomials in one variable of degree two with `∂ X = X²` are a p-DG algebra in
characteristic `p`; the same derivation with the wrong degree or the wrong nilpotency, a map that
is no derivation, and a family of pieces that is no direct sum are none.
-/

noncomputable section

open MvPolynomial

namespace PDG

namespace BasicSanity

variable (k : Type) [CommRing k]

/-- The derivation of `k[X]` with `∂ X = X²`. -/
def polyDif : MvPolynomial (Fin 1) k →ₗ[k] MvPolynomial (Fin 1) k :=
  (mkDerivation k fun i => (X i : MvPolynomial (Fin 1) k) ^ 2).toLinearMap

/-- The grading of `k[X]` in which `X` has degree `2`. -/
def polyGrading : ℤ → Submodule k (MvPolynomial (Fin 1) k) :=
  weightedHomogeneousSubmodule k fun _ : Fin 1 => (2 : ℤ)

/-- `∂ (c X^e) = e c X^(e+1)`. -/
theorem polyDif_monomial (e : ℕ) (c : k) :
    polyDif k (monomial (Finsupp.single 0 e) c) =
      monomial (Finsupp.single 0 (e + 1)) ((e : k) * c) := by
  simp only [polyDif, Derivation.coeFn_coe, mkDerivation_monomial]
  rcases Nat.eq_zero_or_pos e with rfl | he
  · simp
  rw [Finsupp.sum_single_index (by simp)]
  simp [X_pow_eq_monomial, monomial_mul, smul_monomial, mul_comm]
  congr 2
  ext
  simp [Fin.default_eq_zero]
  omega

/-- Every exponent vector of one variable is `single 0 e`. -/
theorem eq_single (s : Fin 1 →₀ ℕ) : s = Finsupp.single 0 (s 0) :=
  Finsupp.ext fun i => by rw [Subsingleton.elim i 0, Finsupp.single_eq_same]

/-- The iterates of `∂` on a monomial. -/
theorem polyDif_pow_monomial (m e : ℕ) (c : k) :
    (polyDif k ^ m) (monomial (Finsupp.single 0 e) c) =
      monomial (Finsupp.single 0 (e + m)) (((e.ascFactorial m : ℕ) : k) * c) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Module.End.mul_apply, ih, polyDif_monomial, Nat.ascFactorial_succ, add_assoc]
    congr 1
    push_cast
    ring

/-- The properties of `∂` other than nilpotency. -/
theorem polyDif_spec :
    SetLike.GradedMonoid (polyGrading k) ∧ DirectSum.IsInternal (polyGrading k) ∧
      IsLeibniz (polyDif k) ∧ ∀ i, ∀ a ∈ polyGrading k i, polyDif k a ∈ polyGrading k (i + 2) := by
  let _ : GradedAlgebra (polyGrading k) := weightedGradedAlgebra k _
  refine ⟨(weightedGradedAlgebra k fun _ : Fin 1 => (2 : ℤ)).toGradedMonoid,
    DirectSum.Decomposition.isInternal (polyGrading k), fun a b => ?_, fun i a ha => ?_⟩
  · simp only [polyDif, Derivation.coeFn_coe, Derivation.leibniz, smul_eq_mul]
    ring
  · rw [a.as_sum, map_sum]
    refine Submodule.sum_mem _ fun s hs => ?_
    have hw : Finsupp.weight (fun _ : Fin 1 => (2 : ℤ)) s = i :=
      ha (mem_support_iff.1 hs)
    rw [eq_single s, polyDif_monomial]
    refine (mem_weightedHomogeneousSubmodule _ _ _ _).2 ?_
    refine isWeightedHomogeneous_monomial _ _ _ ?_
    rw [eq_single s] at hw
    rw [← hw]
    simp [Finsupp.weight_single]

/-- Example. In characteristic `p` the polynomials in one variable with `∂ X = X²` are a p-DG
algebra of degree `2`. -/
theorem isPDGAlgebra_polyDif (p : ℕ) [Fact p.Prime] [CharP k p] :
    IsPDGAlgebra p 2 (polyGrading k) (polyDif k) := by
  obtain ⟨hg, hi, hl, hm⟩ := polyDif_spec k
  refine ⟨hg, hi, hl, hm, LinearMap.ext fun a => ?_⟩
  rw [a.as_sum, map_sum, LinearMap.zero_apply]
  refine Finset.sum_eq_zero fun s _ => ?_
  rw [eq_single s, polyDif_pow_monomial]
  have hdvd : p ∣ (s 0).ascFactorial p :=
    (Nat.dvd_factorial (Fact.out : p.Prime).pos le_rfl).trans (Nat.factorial_dvd_ascFactorial _ _)
  rw [(CharP.cast_eq_zero_iff k p _).2 hdvd]
  simp

/-- Example. The derivation `∂ X = X²` satisfies the Leibniz rule. -/
theorem isLeibniz_polyDif : IsLeibniz (polyDif k) :=
  (polyDif_spec k).2.2.1

/-- Example. In any algebra, commutative or not, the commutator with a fixed element is a
derivation. -/
theorem isLeibniz_commutator {A : Type} [Ring A] [Algebra k A] (c : A) :
    IsLeibniz (LinearMap.mulLeft k c - LinearMap.mulRight k c) := fun a b => by
  simp [mul_sub, sub_mul, mul_assoc]

/-- Non-example. Left multiplication by the unit of a non-trivial algebra is no derivation. -/
theorem not_isLeibniz_id [Nontrivial k] : ¬ IsLeibniz (LinearMap.id : k →ₗ[k] k) := fun h => by
  simpa using h 1 1

/-- Agreement. On a commutative algebra a linear map obeys the rule exactly when it is one of
Mathlib's derivations. -/
theorem isLeibniz_iff_derivation {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    (D : A →ₗ[R] A) : IsLeibniz D ↔ ∃ E : Derivation R A A, E.toLinearMap = D :=
  ⟨fun h => ⟨Derivation.mk' D fun a b => (h a b).trans (by simp [smul_eq_mul]; ring), rfl⟩,
    fun ⟨E, hE⟩ a b => by subst hE; simp [smul_eq_mul]; ring⟩

/-- The derivation does not vanish. -/
theorem polyDif_ne_zero [Nontrivial k] : polyDif k ≠ 0 := fun h => by
  have e := polyDif_monomial k 1 1
  rw [h, LinearMap.zero_apply] at e
  simp [eq_comm (a := (0 : MvPolynomial (Fin 1) k))] at e

/-- Non-example. A differential that does not vanish is not `1`-nilpotent. -/
theorem not_isPDGAlgebra_one :
    ¬ IsPDGAlgebra 1 2 (polyGrading (ZMod 2)) (polyDif (ZMod 2)) := fun h =>
  polyDif_ne_zero (ZMod 2) (by simpa using h.pow_eq_zero)

/-- Non-example. The derivation raises degrees by `2`, so it is none of degree `-2`. -/
theorem not_isPDGAlgebra_neg_two :
    ¬ IsPDGAlgebra 2 (-2) (polyGrading (ZMod 2)) (polyDif (ZMod 2)) := fun h => by
  have hX : (monomial (Finsupp.single 0 1) 1 : MvPolynomial (Fin 1) (ZMod 2)) ∈
      polyGrading (ZMod 2) 2 :=
    (mem_weightedHomogeneousSubmodule _ _ _ _).2
      (isWeightedHomogeneous_monomial _ _ _ (by simp [Finsupp.weight_single]))
  have h' := h.map_mem 2 _ hX
  rw [polyDif_monomial] at h'
  have h'' := (mem_weightedHomogeneousSubmodule _ _ _ _).1 h'
    (d := Finsupp.single 0 (1 + 1)) (by simp)
  simp [Finsupp.weight_single] at h''

/-- The algebra `k × k` with everything in degree `0`. -/
def pairGrading (i : ℤ) : Submodule k (k × k) :=
  if i = 0 then ⊤ else ⊥

/-- The grading of `k × k` by degree `0` is one. -/
theorem pairGrading_spec :
    SetLike.GradedMonoid (pairGrading k) ∧ DirectSum.IsInternal (pairGrading k) := by
  refine ⟨{ one_mem := by simp [pairGrading], mul_mem := fun i j a b ha hb => ?_ }, ?_⟩
  · unfold pairGrading at *
    split_ifs at ha hb <;> simp_all
  · rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    refine ⟨iSupIndep_def.2 fun i => ?_, eq_top_iff.2 (le_iSup_of_le 0 (by simp [pairGrading]))⟩
    rcases eq_or_ne i 0 with rfl | hi
    · have : ⨆ j ≠ (0 : ℤ), pairGrading k j = ⊥ := by
        simp only [iSup_eq_bot]
        intro j hj
        simp [pairGrading, hj]
      rw [this]
      exact disjoint_bot_right
    · simp [pairGrading, hi]

/-- The map `(a, b) ↦ (b, 0)`. -/
def shiftMap : (k × k) →ₗ[k] k × k :=
  LinearMap.prod (LinearMap.snd k k k) 0

/-- Non-example. A square-zero linear map of degree `0` that is no derivation. -/
theorem not_isPDGAlgebra_shiftMap :
    ¬ IsPDGAlgebra 2 0 (pairGrading (ZMod 2)) (shiftMap (ZMod 2)) := fun h => by
  have e := h.leibniz (1, 1) (1, 1)
  simp [shiftMap, Prod.ext_iff, CharTwo.add_self_eq_zero] at e

/-- Non-example. The shift map is no derivation. -/
theorem not_isLeibniz_shiftMap : ¬ IsLeibniz (shiftMap (ZMod 2)) := fun h => by
  have e := h (1, 1) (1, 1)
  simp [shiftMap, Prod.ext_iff, CharTwo.add_self_eq_zero] at e

/-- Non-example. The zero differential on pieces that are all the whole algebra: no direct sum. -/
theorem not_isPDGAlgebra_top :
    ¬ IsPDGAlgebra 2 2 (fun _ : ℤ => (⊤ : Submodule (ZMod 2) (ZMod 2))) 0 := fun h => by
  have e := h.isInternal.submodule_iSupIndep 0
  rw [disjoint_comm] at e
  have : (⊤ : Submodule (ZMod 2) (ZMod 2)) ≤ ⊥ :=
    e (le_iSup₂ (f := fun (j : ℤ) (_ : j ≠ 0) => (⊤ : Submodule (ZMod 2) (ZMod 2))) 1 one_ne_zero)
      le_rfl
  exact top_ne_bot (eq_bot_iff.2 this)

/-- The pieces `⟨(1, 1)⟩` in degree `0` and `⟨(1, 0)⟩` in degree `1` of `𝔽₂ × 𝔽₂`. -/
def unevenGrading (i : ℤ) : Submodule (ZMod 2) (ZMod 2 × ZMod 2) :=
  if i = 0 then Submodule.span (ZMod 2) {(1, 1)}
  else if i = 1 then Submodule.span (ZMod 2) {(1, 0)} else ⊥

/-- They form a direct sum. -/
theorem isInternal_unevenGrading : DirectSum.IsInternal unevenGrading := by
  have h : IsCompl (Submodule.span (ZMod 2) {((1, 1) : ZMod 2 × ZMod 2)})
      (Submodule.span (ZMod 2) {((1, 0) : ZMod 2 × ZMod 2)}) := by
    refine IsCompl.of_eq (eq_bot_iff.2 fun x hx => ?_) (eq_top_iff.2 fun x _ => ?_)
    · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx.1
      obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 hx.2
      have h2 := congrArg Prod.snd hb
      simp at h2
      simp [← h2]
    · have : x = x.2 • ((1, 1) : ZMod 2 × ZMod 2) + (x.1 - x.2) • (1, 0) := by
        ext <;> simp
      rw [this]
      exact Submodule.add_mem_sup
        (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
        (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (iSupIndep_def.2 fun i => ?_)
    (eq_top_iff.2 (h.sup_eq_top ▸ sup_le (le_iSup_of_le 0 (by simp [unevenGrading]))
      (le_iSup_of_le 1 (by simp [unevenGrading]))))
  rcases eq_or_ne i 0 with rfl | h0
  · refine Disjoint.mono_right (iSup₂_le fun j hj => ?_) (show Disjoint (unevenGrading 0)
      (Submodule.span (ZMod 2) {((1, 0) : ZMod 2 × ZMod 2)}) by
        simpa [unevenGrading] using h.disjoint)
    simp only [unevenGrading, hj, if_false]
    split_ifs <;> simp
  · rcases eq_or_ne i 1 with rfl | h1
    · refine Disjoint.mono_right (iSup₂_le fun j hj => ?_) (show Disjoint (unevenGrading 1)
        (Submodule.span (ZMod 2) {((1, 1) : ZMod 2 × ZMod 2)}) by
          simpa [unevenGrading] using h.disjoint.symm)
      simp only [unevenGrading, hj, if_false]
      split_ifs <;> simp
    · simp [unevenGrading, h0, h1]

/-- Non-example. With these pieces and zero differential degrees do not add under the product:
`(1, 0)` squares to itself. -/
theorem not_isPDGAlgebra_not_mul : ¬ IsPDGAlgebra 2 1 unevenGrading 0 := fun h => by
  have h1 : ((1, 0) : ZMod 2 × ZMod 2) ∈ unevenGrading 1 := by
    simp [unevenGrading]
  have h2 := h.graded.mul_mem h1 h1
  simp [unevenGrading] at h2

/-- Give-back. For `p = 2` in characteristic two a p-DG algebra is a differential graded
algebra: `∂` squares to zero and satisfies the graded Leibniz rule, whose sign is `1`. -/
theorem differential_graded_of_two {A : Type} [Ring A] [Algebra (ZMod 2) A]
    {𝒜 : ℤ → Submodule (ZMod 2) A} {D : A →ₗ[ZMod 2] A} (h : IsPDGAlgebra 2 1 𝒜 D) :
    D ∘ₗ D = 0 ∧ ∀ (i : ℤ) (a b : A), a ∈ 𝒜 i →
      D (a * b) = D a * b + ((-1 : ZMod 2) ^ i.natAbs) • (a * D b) :=
  ⟨by simpa [pow_two, Module.End.mul_eq_comp] using h.pow_eq_zero, fun i a b _ => by
    rw [show (-1 : ZMod 2) = 1 from rfl, one_pow, one_smul]
    exact h.leibniz a b⟩

/-- Property. The unit is a cycle. -/
theorem map_one {A : Type} [Ring A] [Algebra k A] {p : ℕ} {δ : ℤ}
    {𝒜 : ℤ → Submodule k A} {D : A →ₗ[k] A} (h : IsPDGAlgebra p δ 𝒜 D) : D 1 = 0 := by
  have e := h.leibniz 1 1
  simp only [mul_one, one_mul] at e
  simpa using e

end BasicSanity

end PDG

end
