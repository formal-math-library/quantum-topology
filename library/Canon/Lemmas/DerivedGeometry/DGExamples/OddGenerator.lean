import Canon.AlgebraicTopology.Quasicategory.DGAlgebra
import Mathlib.Algebra.DualNumber
import Mathlib.LinearAlgebra.Span.Basic

/-!
# A commutative dg algebra on one odd generator

The dual numbers over `ℚ` with `ε` in degree one and `dε = 1`: the smallest commutative dg algebra
that is free on an odd generator.  It serves the checks of semifree algebras and of tensor
products, and their refutations.
-/

namespace DerivedGeometry.DGExamples

open CategoryTheory TrivSqZeroExt

/-- The grading with the scalars in degree `0` and the multiples of `ε` in degree `1`. -/
def oddGrading : ℤ → Submodule ℚ (DualNumber ℚ)
  | 0 => LinearMap.range (Algebra.linearMap ℚ (DualNumber ℚ))
  | 1 => LinearMap.range (inrHom ℚ ℚ)
  | _ => ⊥

theorem mem_oddGrading_zero {x : DualNumber ℚ} : x ∈ oddGrading 0 ↔ x.snd = 0 :=
  ⟨fun ⟨r, hr⟩ => by simp [← hr, algebraMap_eq_inl],
    fun h => ⟨x.fst, by ext <;> simp [algebraMap_eq_inl, h]⟩⟩

theorem mem_oddGrading_one {x : DualNumber ℚ} : x ∈ oddGrading 1 ↔ x.fst = 0 :=
  ⟨fun ⟨r, hr⟩ => by simp [← hr],
    fun h => ⟨x.snd, by ext <;> simp [h]⟩⟩

theorem oddGrading_eq_bot {n : ℤ} (h0 : n ≠ 0) (h1 : n ≠ 1) : oddGrading n = ⊥ := by
  match n, h0, h1 with
  | 0, h0, _ => exact absurd rfl h0
  | 1, _, h1 => exact absurd rfl h1
  | .negSucc _, _, _ => rfl
  | (_ + 2 : ℕ), _, _ => rfl

instance oddGradedMonoid : SetLike.GradedMonoid oddGrading where
  one_mem := mem_oddGrading_zero.2 rfl
  mul_mem i j a b ha hb := by
    by_cases hi0 : i = 0
    · subst hi0
      obtain ⟨r, rfl⟩ := ha
      rw [zero_add, Algebra.linearMap_apply, ← Algebra.smul_def]
      exact Submodule.smul_mem _ r hb
    by_cases hj0 : j = 0
    · subst hj0
      obtain ⟨r, rfl⟩ := hb
      rw [add_zero, Algebra.linearMap_apply, ← Algebra.commutes, ← Algebra.smul_def]
      exact Submodule.smul_mem _ r ha
    by_cases hi : i = 1
    · by_cases hj : j = 1
      · subst hi hj
        have h : a * b = 0 := by
          ext <;> simp [mem_oddGrading_one.1 ha, mem_oddGrading_one.1 hb]
        rw [h]
        exact zero_mem _
      · rw [oddGrading_eq_bot hj0 hj, Submodule.mem_bot] at hb
        simp [hb]
    · rw [oddGrading_eq_bot hi0 hi, Submodule.mem_bot] at ha
      simp [ha]

theorem isInternal_oddGrading : DirectSum.IsInternal oddGrading := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (fun i => ?_) ?_
  · refine Submodule.disjoint_def.2 fun x hx hx' => ?_
    by_cases h0 : i = 0
    · subst h0
      have hle : (⨆ (j : ℤ) (_ : j ≠ 0), oddGrading j) ≤ oddGrading 1 :=
        iSup₂_le fun j hj => by
          by_cases h : j = 1
          · rw [h]
          · rw [oddGrading_eq_bot hj h]; exact bot_le
      exact TrivSqZeroExt.ext (mem_oddGrading_one.1 (hle hx')) (mem_oddGrading_zero.1 hx)
    by_cases h1 : i = 1
    · subst h1
      have hle : (⨆ (j : ℤ) (_ : j ≠ 1), oddGrading j) ≤ oddGrading 0 :=
        iSup₂_le fun j hj => by
          by_cases h : j = 0
          · rw [h]
          · rw [oddGrading_eq_bot h hj]; exact bot_le
      exact TrivSqZeroExt.ext (mem_oddGrading_one.1 hx) (mem_oddGrading_zero.1 (hle hx'))
    · rwa [oddGrading_eq_bot h0 h1, Submodule.mem_bot] at hx
  · refine eq_top_iff.2 fun x _ => ?_
    rw [← inl_fst_add_inr_snd_eq x]
    exact add_mem (Submodule.mem_iSup_of_mem 0 (mem_oddGrading_zero.2 (snd_inl ..)))
      (Submodule.mem_iSup_of_mem 1 (mem_oddGrading_one.2 (fst_inr ..)))

noncomputable instance oddGradedAlgebra : GradedAlgebra oddGrading :=
  { oddGradedMonoid with
    toDecomposition := isInternal_oddGrading.chooseDecomposition }

/-- The differential `a + bε ↦ b`. -/
def oddDifferential : DualNumber ℚ →ₗ[ℚ] DualNumber ℚ :=
  (Algebra.linearMap ℚ (DualNumber ℚ)).comp (sndHom ℚ ℚ)

theorem oddDifferential_apply (x : DualNumber ℚ) : oddDifferential x = inl x.snd := by
  simp [oddDifferential, algebraMap_eq_inl]

/-- The dual numbers with `ε` in degree `1` and `dε = 1`, as a commutative dg algebra. -/
noncomputable def oddDual : CommDGAlgCat.{0} ℚ where
  obj :=
    { carrier := DualNumber ℚ
      deg := oddGrading
      d := oddDifferential
      d_mem := fun {n x} hx => by
        by_cases h1 : n = 1
        · subst h1
          exact mem_oddGrading_zero.2 (by simp [oddDifferential_apply])
        by_cases h0 : n = 0
        · subst h0
          rw [oddDifferential_apply, mem_oddGrading_zero.1 hx, inl_zero]
          exact zero_mem _
        · rw [oddGrading_eq_bot h0 h1, Submodule.mem_bot] at hx
          rw [hx, map_zero]
          exact zero_mem _
      d_d := fun x => by simp [oddDifferential_apply]
      d_mul := fun {n x} y hx => by
        by_cases h1 : n = 1
        · subst h1
          have h := mem_oddGrading_one.1 hx
          ext <;> simp [oddDifferential_apply, h, Int.negOnePow_one]
        by_cases h0 : n = 0
        · subst h0
          have h := mem_oddGrading_zero.1 hx
          ext <;> simp [oddDifferential_apply, h]
        · rw [oddGrading_eq_bot h0 h1, Submodule.mem_bot] at hx
          simp [hx] }
  property {m n x y} hx hy := by
    show x * y = _ • (y * x)
    by_cases hm : m = 1
    · by_cases hn : n = 1
      · subst hm hn
        have h := mem_oddGrading_one.1 hx
        have h' := mem_oddGrading_one.1 hy
        ext <;> simp [h, h']
      · by_cases hn0 : n = 0
        · simp [hn0, mul_comm]
        · rw [show (y : DualNumber ℚ) = 0 from (Submodule.mem_bot ℚ).1
            ((oddGrading_eq_bot hn0 hn).le hy)]
          simp
    · by_cases hm0 : m = 0
      · simp [hm0, mul_comm]
      · rw [show (x : DualNumber ℚ) = 0 from (Submodule.mem_bot ℚ).1
          ((oddGrading_eq_bot hm0 hm).le hx)]
        simp

/-- The odd generator. -/
noncomputable def oddEps : oddDual.obj.carrier :=
  (DualNumber.eps : DualNumber ℚ)

theorem oddEps_mem : oddEps ∈ oddDual.obj.deg 1 :=
  mem_oddGrading_one.2 (fst_inr ..)

theorem d_oddEps : oddDual.obj.d oddEps = 1 := by
  show oddDifferential DualNumber.eps = 1
  ext <;> simp [oddDifferential_apply]

/-- The dual numbers have dimension two. -/
theorem finrank_oddDual : Module.finrank ℚ oddDual.obj.carrier = 2 := by
  change Module.finrank ℚ (ℚ × ℚ) = 2
  simp

end DerivedGeometry.DGExamples
