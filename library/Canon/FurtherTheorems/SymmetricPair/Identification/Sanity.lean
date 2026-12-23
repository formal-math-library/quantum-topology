/-
Tests for the identification of a quantum group at `q = 1` with an enveloping algebra.
-/
import Canon.Lemmas.FurtherTheorems.SymmetricPair.EnvelopingScaling
import Canon.Lemmas.RootSystem.SmallRank
import Canon.FurtherTheorems.SymmetricPair.Identification
import Canon.QuantumGroup.SymmetricPairClassical.Sanity

/-!
# Tests for the identification of a quantum group at `q = 1` with an enveloping algebra

* In finite type there is exactly one identification, and in every type at most one.
* It is given by the source's values, `ε_i h_i` at the class of `(K_i - 1) / (q - 1)`; so for the
  long root of `B₂` this class goes to `2 h`. The values at `E_i` and `F_i` determine the others.
* Followed by `e_i ↦ s_i e_i`, `f_i ↦ s_i⁻¹ f_i`, `h_i ↦ h_i` it is an identification only for
  `s = 1`. For the empty datum every isomorphism is one.
* For `𝔰𝔩₂` it carries the natural representation of `U(𝔤)` to that of `U_q(𝔤)` at `q = 1`.
-/

noncomputable section

namespace FurtherTheorems.SymmetricPair.IdentificationSanity

open FurtherTheory (classicalEval)
open FurtherTheory.ClassicalLimit FurtherTheory.ClassicalLimit.Uq
open Finsupp (single)
open QuantumGroup QuantumGroup.CartanDatum QuantumGroup.SymmetricPairClassicalSanity
open QuantumGroup.Uq

variable {I : Type*} [DecidableEq I] {C : CartanDatum I}

/-- The values may be taken at the classes over the letters of Serre's presentation. -/
theorem iff_classicalGenerator {φ : ClassicalSpecialisation C ≃ₐ[ℂ] C.Enveloping} :
    IsClassicalIdentification C φ ↔ ∀ i,
      φ (specialise C (classicalGenerator C (.E i))) = Enveloping.e C i ∧
      φ (specialise C (classicalGenerator C (.F i))) = Enveloping.f C i ∧
      φ (specialise C (classicalGenerator C (.H i))) = Enveloping.h C i := by
  simp only [specialise_classicalGenerator_H]
  rfl

/-- The source's values: `e_i`, `f_i` and `ε_i h_i` at the classes of `E_i`, `F_i` and
`(K_i; 0)_q = (K_i - 1) / (q - 1)`. -/
theorem iff_K_zero {φ : ClassicalSpecialisation C ≃ₐ[ℂ] C.Enveloping} :
    IsClassicalIdentification C φ ↔ ∀ i,
      φ (specialise C ⟨E₁ C i, E_mem_classicalForm i⟩) = Enveloping.e C i ∧
      φ (specialise C ⟨F₁ C i, F_mem_classicalForm i⟩) = Enveloping.f C i ∧
      φ (specialise C ⟨(qX - 1)⁻¹ • (K₁ C (single i 1) - 1),
        smul_K_sub_one_mem_classicalForm _⟩) = (C.d i : ℂ) • Enveloping.h C i := by
  rw [iff_classicalGenerator]
  refine forall_congr' fun i ↦ and_congr Iff.rfl (and_congr Iff.rfl ?_)
  rw [specialise_K_zero, show φ ((C.d i : ℂ) • specialise C (classicalGenerator C (.H i))) = _ from
    φ.toLinearEquiv.map_smul _ _]
  exact (IsUnit.mk0 _ (Nat.cast_ne_zero.2 (C.d_pos i).ne' : (C.d i : ℂ) ≠ 0)).smul_left_cancel.symm

/-- In every type there is at most one identification. -/
theorem unique {φ ψ : ClassicalSpecialisation C ≃ₐ[ℂ] C.Enveloping}
    (hφ : IsClassicalIdentification C φ) (hψ : IsClassicalIdentification C ψ) : φ = ψ := by
  rw [iff_classicalGenerator] at hφ hψ
  exact specialise_algEquiv_ext fun
    | .E i => (hφ i).1.trans (hψ i).1.symm
    | .F i => (hφ i).2.1.trans (hψ i).2.1.symm
    | .H i => (hφ i).2.2.trans (hψ i).2.2.symm

/-- In finite type there is exactly one identification. -/
theorem existsUnique [Fintype I] (hC : C.IsFiniteType) : ∃! φ, IsClassicalIdentification C φ := by
  simpa only [iff_classicalGenerator] using existsUnique_specialisation hC

/-- The values at the classes of the `E_i` and `F_i` determine the others. -/
theorem iff_E_F {φ : ClassicalSpecialisation C ≃ₐ[ℂ] C.Enveloping} :
    IsClassicalIdentification C φ ↔ ∀ i,
      φ (specialise C (classicalGenerator C (.E i))) = Enveloping.e C i ∧
      φ (specialise C (classicalGenerator C (.F i))) = Enveloping.f C i := by
  rw [iff_classicalGenerator]
  refine forall_congr' fun i ↦ ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun h ↦ ⟨h.1, h.2, ?_⟩⟩
  have e := (specialise_relations (C := C) i i).1
  rw [if_pos rfl] at e
  rw [← e, map_sub, map_mul, map_mul, h.1, h.2, Enveloping.lie_e_f, if_pos rfl]

/-- At the long root of `B₂` the class of `(K - 1) / (q - 1)` goes to `2 h`, at the short one
to `h`. -/
theorem typeB2_value {φ : ClassicalSpecialisation typeB2 ≃ₐ[ℂ] typeB2.Enveloping}
    (h : IsClassicalIdentification typeB2 φ) :
    φ (specialise typeB2 ⟨(qX - 1)⁻¹ • (K₁ typeB2 (single 1 1) - 1),
        smul_K_sub_one_mem_classicalForm _⟩) = (2 : ℂ) • Enveloping.h typeB2 1 ∧
      φ (specialise typeB2 ⟨(qX - 1)⁻¹ • (K₁ typeB2 (single 0 1) - 1),
        smul_K_sub_one_mem_classicalForm _⟩) = Enveloping.h typeB2 0 :=
  ⟨(iff_K_zero.1 h 1).2.2, (iff_K_zero.1 h 0).2.2.trans (by
    rw [show typeB2.d 0 = 1 from rfl, Nat.cast_one, one_smul])⟩

/-- For the empty datum every isomorphism is an identification, and there is one. -/
theorem typeA_zero : (∃ φ, IsClassicalIdentification (typeA 0) φ) ∧
    ∀ φ, IsClassicalIdentification (typeA 0) φ :=
  ⟨(existsUnique (isFiniteType_typeA 0)).exists, fun _ ↦ finZeroElim⟩

/-- An identification followed by `e_i ↦ s_i e_i`, `f_i ↦ s_i⁻¹ f_i`, `h_i ↦ h_i` still has the
value `h_i` at the class over `h_i`, but it is an identification only if all `s_i` are `1`. -/
theorem exists_twist {φ : ClassicalSpecialisation C ≃ₐ[ℂ] C.Enveloping}
    (h : IsClassicalIdentification C φ) (s : I → ℂ) (hs : ∀ i, s i ≠ 0) :
    ∃ ψ : ClassicalSpecialisation C ≃ₐ[ℂ] C.Enveloping,
      (∀ i, ψ (specialise C (classicalGenerator C (.H i))) = Enveloping.h C i) ∧
        (IsClassicalIdentification C ψ ↔ ∀ i, s i = 1) := by
  obtain ⟨σ, hσ⟩ := exists_algEquiv_scale C s hs
  rw [iff_classicalGenerator] at h
  refine ⟨φ.trans σ, fun i ↦ (congrArg σ (h i).2.2).trans (hσ i).2.2, ?_⟩
  rw [iff_classicalGenerator]
  refine ⟨fun hψ i ↦ ?_, fun h1 i ↦ ⟨(congrArg σ (h i).1).trans ((hσ i).1.trans ?_),
    (congrArg σ (h i).2.1).trans ((hσ i).2.1.trans ?_), (congrArg σ (h i).2.2).trans (hσ i).2.2⟩⟩
  · have he : Enveloping.e C i ≠ 0 := fun h0 ↦ (specialisation_nonzero (C := C)).2.2 i |>.1
      (φ.injective ((h i).1.trans (h0.trans (map_zero φ).symm)))
    have e : s i • Enveloping.e C i = Enveloping.e C i :=
      ((congrArg σ (h i).1).trans (hσ i).1).symm.trans (hψ i).1
    have e' : algebraMap ℂ C.Enveloping (s i - 1) * Enveloping.e C i = 0 := by
      rw [map_sub, map_one, sub_mul, one_mul, ← Algebra.smul_def, e, sub_self]
    exact sub_eq_zero.1 ((smul_eq_zero.1 ((Algebra.smul_def _ _).trans e')).resolve_right he)
  · rw [h1, one_smul]
  · rw [h1, inv_one, one_smul]

/-- The natural representation of `U_q(𝔰𝔩₂)`, restricted to `U_A` and evaluated at `q = 1`. -/
def naturalOne : classicalForm (typeA 1) →+* Matrix (Fin 2) (Fin 2) ℂ where
  toFun x := .of fun a b ↦ classicalEval ⟨natural x a b, natural_mem x.2 a b⟩
  map_one' := by
    ext a b
    rcases eq_or_ne a b with rfl | hab
    · rw [Matrix.one_apply_eq]
      exact (congrArg classicalEval (Subtype.ext (by simp) : _ = (1 : A₁))).trans (map_one _)
    · rw [Matrix.one_apply_ne hab]
      exact (congrArg classicalEval (Subtype.ext (by simp [hab]) : _ = (0 : A₁))).trans (map_zero _)
  map_mul' x y := by
    ext a b
    rw [Matrix.mul_apply]
    simp only [Matrix.of_apply, ← map_mul, ← map_sum]
    exact congrArg classicalEval (Subtype.ext (by simp [Matrix.mul_apply]))
  map_zero' := by
    ext a b
    exact (congrArg classicalEval (Subtype.ext (by simp) : _ = (0 : A₁))).trans (map_zero _)
  map_add' x y := by
    ext a b
    rw [Matrix.add_apply]
    simp only [Matrix.of_apply, ← map_add]
    exact congrArg classicalEval (Subtype.ext (by simp))

/-- For `𝔰𝔩₂` an identification carries the natural representation of `U(𝔤)` to that of `U_q(𝔤)`,
evaluated at `q = 1`. -/
theorem natural_apply {φ : ClassicalSpecialisation (typeA 1) ≃ₐ[ℂ] (typeA 1).Enveloping}
    (h : IsClassicalIdentification (typeA 1) φ)
    {π : (typeA 1).Enveloping →ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ}
    (hπ : π (Enveloping.h (typeA 1) 0) = !![1, 0; 0, -1] ∧
      π (Enveloping.e (typeA 1) 0) = !![0, 1; 0, 0] ∧ π (Enveloping.f (typeA 1) 0) = !![0, 0; 1, 0])
    (x : classicalForm (typeA 1)) :
    π (φ (specialise (typeA 1) x)) = naturalOne x := by
  have ev (x : classicalForm (typeA 1)) (M : Matrix (Fin 2) (Fin 2) A₁)
      (hM : natural x = M.map Subtype.val) : naturalOne x = M.map classicalEval := by
    ext a b
    exact congrArg classicalEval (Subtype.ext (congrFun₂ hM a b))
  obtain ⟨c, hc, hc1⟩ := exists_zpow_classicalRing (-1)
  refine RingHom.congr_fun (ringHom_ext_classicalForm
    (m := (π.comp φ.toAlgHom).toRingHom.comp (specialise (typeA 1))) (m' := naturalOne)
    (fun a ↦ ?_) (fun a ↦ ?_) (fun i ↦ ?_) (fun i ↦ ?_) fun i ↦ ?_) x
  · exact (congrArg (fun t ↦ π (φ t)) (specialise_algebraMap a)).trans
      ((congrArg π (φ.commutes _)).trans (π.commutes _))
  · rw [ev _ !![a, 0; 0, a] ?_]
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.algebraMap_matrix_apply]
    · rw [SubalgebraClass.coe_algebraMap,
        IsScalarTower.algebraMap_apply A₁ (RatFunc ℂ) (U₁ (typeA 1)), AlgHom.commutes]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.algebraMap_matrix_apply]
  all_goals obtain rfl : i = 0 := Subsingleton.elim _ _
  · rw [ev _ !![0, 1; 0, 0] (natural_generators.1.trans (by
      ext a b; fin_cases a <;> fin_cases b <;> rfl))]
    refine (congrArg π (h 0).1).trans (hπ.2.1.trans ?_)
    ext a b
    fin_cases a <;> fin_cases b <;> simp
  · rw [ev _ !![0, 0; 1, 0] (natural_generators.2.1.trans (by
      ext a b; fin_cases a <;> fin_cases b <;> rfl))]
    refine (congrArg π (h 0).2.1).trans (hπ.2.2.trans ?_)
    ext a b
    fin_cases a <;> fin_cases b <;> simp
  · rw [ev _ !![1, 0; 0, -c] ?_]
    · refine (congrArg π (h 0).2.2).trans (hπ.1.trans ?_)
      ext a b
      fin_cases a <;> fin_cases b <;> simp [hc1]
    · refine (congrArg (fun r ↦ natural (r⁻¹ • (K₁ (typeA 1) (single 0 1) - 1))) ?_).trans
        (natural_classicalGenerator.2.2.trans ?_)
      · rw [show (typeA 1).d 0 = 1 from rfl, pow_one, Nat.cast_one, one_mul]
      · ext a b
        fin_cases a <;> fin_cases b <;> simp [hc]

end FurtherTheorems.SymmetricPair.IdentificationSanity

end
