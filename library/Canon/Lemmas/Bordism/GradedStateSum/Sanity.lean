/-
Tests for the homogeneity of the structure maps of a graded Frobenius algebra.
-/
import Canon.Lemmas.Bordism.GradedStateSum
import Canon.Lemmas.Bordism.GradedFrobenius
import Canon.Lemmas.Frobenius.Basic
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra

/-!
# Tests for `BordismB.IsHomogeneousStructure`

* Examples: Khovanov's algebra with `1` in degree `1` and `ε` in degree `-1`, whose product and
  unit have nonzero degrees; every algebra and coalgebra placed in degree `0`.
* Laws: the parts may be renumbered by a translation or by a sign; the unit has one degree and the
  counit vanishes outside one degree.
* What fails: the family of parts all equal to the whole algebra, a family which does not span
  although the four maps are homogeneous on it, and two gradings of the dual
  numbers with the counit `1 ↦ 1`, `ε ↦ 1`: one with homogeneous product and unit only, the other
  with homogeneous coproduct and counit only.
-/

namespace BordismB.GradedStateSumSanity

open scoped TensorProduct DualNumber
open HomogeneousModuleCat DualNumber

universe u

/-! ### Examples -/

/-- Khovanov's algebra: product, unit, coproduct and counit have the degrees `-1`, `1`, `-1`
and `1`. -/
theorem isHomogeneousStructure_khovanovGrading (R : Type u) [CommRing R] :
    letI := KhovanovB.coalgebra R
    IsHomogeneousStructure (khovanovGrading R) := by
  let _ := KhovanovB.coalgebra R
  obtain ⟨h1, h2, h3, h4⟩ := khovanov_homogeneous R
  refine ⟨isInternal_khovanovGrading R, ⟨-1, isHomogeneousOfDegree_tensorPart h1⟩,
    ⟨1, fun n r hr => ?_⟩, ⟨-1, h3⟩, ⟨1, fun n a ha => ?_⟩⟩
  · rcases eq_zero_or_of_mem_unitPart hr with rfl | rfl
    · rw [← mul_one r, ← smul_eq_mul, map_smul, zero_add]
      exact Submodule.smul_mem _ r h2
    · simp
  · by_cases hn : n + 1 = 0
    · simp [unitPart, hn]
    · rw [show (Coalgebra.counit (R := R) (A := R[ε])) a = 0 from h4 n a ha hn]
      exact zero_mem _

/-- An algebra and coalgebra placed in degree `0` has homogeneous structure maps. -/
theorem isHomogeneousStructure_degree_zero {R : Type u} [CommRing R] {A : Type u} [CommRing A]
    [Algebra R A] [Coalgebra R A] :
    IsHomogeneousStructure (R := R) (A := A) fun n : ℤ => if n = 0 then ⊤ else ⊥ := by
  set 𝒜 : ℤ → Submodule R A := fun n => if n = 0 then ⊤ else ⊥ with h𝒜
  have hmem : ∀ x : A, x ∈ 𝒜 0 := fun x => by simp [h𝒜]
  have hzero : ∀ n, n ≠ 0 → ∀ a ∈ 𝒜 n, a = 0 := fun n hn a ha => by simpa [h𝒜, hn] using ha
  have htop : ∀ x, x ∈ tensorPart 𝒜 𝒜 0 := fun x => by
    induction x using TensorProduct.induction_on with
    | zero => exact zero_mem _
    | tmul a b => simpa using tmul_mem_tensorPart (hmem a) (hmem b)
    | add a b ha hb => exact add_mem ha hb
  refine ⟨?_, ⟨0, isHomogeneousOfDegree_tensorPart fun p q x hx y hy => ?_⟩,
    ⟨0, fun n r hr => ?_⟩, ⟨0, fun n a ha => ?_⟩, ⟨0, fun n a ha => ?_⟩⟩
  · refine Soergel.Internal.isInternal_of_proj _ ?_ (fun n => if n = 0 then LinearMap.id else 0)
      (fun n v hv => ?_) (fun i j hij v hv => ?_)
    · exact eq_top_iff.2 (le_iSup_of_le 0 (by simp [h𝒜]))
    · by_cases hn : n = 0
      · simp [hn]
      · simp [hzero n hn v hv]
    · by_cases hj : j = 0
      · simp [show i ≠ 0 by omega]
      · simp [hzero j hj v hv]
  · by_cases hp : p = 0
    · by_cases hq : q = 0
      · simp [hp, hq, hmem]
      · simp [hzero q hq y hy]
    · simp [hzero p hp x hx]
  · rcases eq_zero_or_of_mem_unitPart hr with rfl | rfl <;> simp [hmem]
  · by_cases hn : n = 0
    · rw [hn, add_zero]
      exact htop _
    · simp [hzero n hn a ha]
  · by_cases hn : n = 0
    · simp [unitPart, hn]
    · simp [hzero n hn a ha]

/-! ### Laws -/

section Laws

variable {R : Type u} [CommRing R] {A : Type u} [CommRing A] [Algebra R A] [Coalgebra R A]
  {𝒜 : ℤ → Submodule R A}

/-- The translated family is again homogeneous, with translated degrees. -/
theorem isHomogeneousStructure_translate (h : IsHomogeneousStructure 𝒜) (k : ℤ) :
    IsHomogeneousStructure fun n => 𝒜 (n + k) := by
  obtain ⟨hi, ⟨m, hm⟩, ⟨o, ho⟩, ⟨c, hc⟩, ⟨e, he⟩⟩ := h
  refine ⟨Soergel.Internal.isInternal_comp_equiv _ hi (Equiv.addRight k),
    ⟨m + k, isHomogeneousOfDegree_tensorPart fun p q x hx y hy => ?_⟩,
    ⟨o - k, fun n r hr => ?_⟩, ⟨c - k, fun n a ha => ?_⟩, ⟨e + k, fun n a ha => ?_⟩⟩
  · change LinearMap.mul' R A (x ⊗ₜ[R] y) ∈ 𝒜 (p + q + (m + k) + k)
    rw [show p + q + (m + k) + k = p + k + (q + k) + m by ring]
    exact hm _ _ (tmul_mem_tensorPart hx hy)
  · change Algebra.linearMap R A r ∈ 𝒜 (n + (o - k) + k)
    rw [show n + (o - k) + k = n + o by ring]
    exact ho n r hr
  · refine Submodule.span_le (p := tensorPart (fun n => 𝒜 (n + k)) (fun n => 𝒜 (n + k))
      (n + (c - k))).2 ?_ (hc (n + k) a ha)
    rintro _ ⟨p, q, hpq, x, hx, y, hy, rfl⟩
    exact Submodule.subset_span ⟨p - k, q - k, by omega, x, by simpa using hx, y,
      by simpa using hy, rfl⟩
  · rw [show n + (e + k) = n + k + e by ring]
    exact he (n + k) a ha

/-- The unit lies in one degree and the counit vanishes outside one degree. -/
theorem one_mem_and_counit_eq_zero (h : IsHomogeneousStructure 𝒜) :
    (∃ d, (1 : A) ∈ 𝒜 d) ∧
      ∃ d, ∀ n, n ≠ d → ∀ a ∈ 𝒜 n, Coalgebra.counit (R := R) a = 0 := by
  obtain ⟨o, ho⟩ := h.one
  obtain ⟨e, he⟩ := h.counit
  refine ⟨⟨0 + o, ?_⟩, -e, fun n hn a ha => ?_⟩
  · simpa using ho 0 1 (by simp [unitPart])
  · exact (eq_zero_or_of_mem_unitPart (he n a ha)).resolve_left (by omega)

end Laws

/-! ### What fails -/

/-- Parts which are all the whole algebra are not a grading. -/
theorem not_isHomogeneousStructure_top {R : Type u} [CommRing R] {A : Type u} [CommRing A]
    [Nontrivial A] [Algebra R A] [Coalgebra R A] :
    ¬ IsHomogeneousStructure (R := R) (A := A) fun _ => ⊤ := by
  intro h
  have hd : Disjoint (⊤ : Submodule R A) ⊤ :=
    h.isInternal.submodule_iSupIndep.pairwiseDisjoint (show (0 : ℤ) ≠ 1 by decide)
  rw [disjoint_top] at hd
  exact one_ne_zero ((Submodule.mem_bot R).1 (hd ▸ Submodule.mem_top : (1 : A) ∈ ⊥))

/-- The line through `1` in degree `0` is not a grading of the monoid algebra of `ℕ`, although
its four structure maps are homogeneous on it: it does not span. -/
theorem not_isHomogeneousStructure_unitLine :
    ¬ IsHomogeneousStructure (R := ℤ) (A := AddMonoidAlgebra ℤ ℕ)
      fun n => if n = 0 then ℤ ∙ 1 else ⊥ := by
  intro h
  have hle : (⨆ n : ℤ, if n = 0 then ℤ ∙ (1 : AddMonoidAlgebra ℤ ℕ) else ⊥) ≤ ℤ ∙ 1 :=
    iSup_le fun n => by split_ifs <;> simp
  rw [h.isInternal.submodule_iSup_eq_top] at hle
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1
    (hle (Submodule.mem_top (x := AddMonoidAlgebra.single 1 1)))
  simpa [AddMonoidAlgebra.one_def] using congrArg (fun f : AddMonoidAlgebra ℤ ℕ => f.coeff 1) hr

/-- The counit `1 ↦ 1`, `ε ↦ 1` on the dual numbers. -/
def sumCounit : ℤ[ε] →ₗ[ℤ] ℤ :=
  (TrivSqZeroExt.fstHom ℤ ℤ ℤ).toLinearMap + TrivSqZeroExt.sndHom ℤ ℤ

/-- The copairing `1 ⊗ ε + ε ⊗ (1 - ε)` recovers every element from `sumCounit`. -/
theorem sumCounit_left (a : ℤ[ε]) :
    ∑ i : Fin 2, sumCounit (a * ![(1 : ℤ[ε]), ε] i) • ![(ε : ℤ[ε]), 1 - ε] i = a := by
  ext <;> simp [sumCounit, Fin.sum_univ_two]

/-- The copairing recovers every element from `sumCounit` on the other side. -/
theorem sumCounit_right (a : ℤ[ε]) :
    ∑ i : Fin 2, sumCounit (![(ε : ℤ[ε]), 1 - ε] i * a) • ![(1 : ℤ[ε]), ε] i = a := by
  ext <;> simp [sumCounit, Fin.sum_univ_two]

/-- The coalgebra with the counit `sumCounit`. -/
@[reducible]
noncomputable def sumCoalgebra : Coalgebra ℤ ℤ[ε] :=
  Frobenius.coalgebraOfCopairing sumCounit Finset.univ _ _ sumCounit_left sumCounit_right

/-- It is a Frobenius algebra. -/
theorem frobeniusAlgebra_sumCoalgebra : @FrobeniusAlgebra ℤ ℤ[ε] _ _ _ sumCoalgebra :=
  FrobeniusAlgebra.of_copairing _ _ _ _ _ _

/-- Product and unit are homogeneous for the grading with `1` in degree `1` and `ε` in degree
`-1`, but the counit of `sumCoalgebra` is not: it is nonzero in two degrees. -/
theorem not_isHomogeneousStructure_sumCoalgebra :
    letI := sumCoalgebra
    ¬ IsHomogeneousStructure (khovanovGrading ℤ) := by
  let _ := sumCoalgebra
  intro h
  obtain ⟨d, hd⟩ := (one_mem_and_counit_eq_zero h).2
  have h1 : d = 1 := by
    by_contra hne
    have := hd 1 (Ne.symm hne) 1 (one_mem_khovanovGrading ℤ)
    change sumCounit 1 = 0 at this
    simp [sumCounit] at this
  have := hd (-1) (by omega) ε (eps_mem_khovanovGrading ℤ)
  change sumCounit ε = 0 at this
  simp [sumCounit] at this

/-- The grading of the dual numbers with `ε` in degree `1` and `1 - ε` in degree `-1`, for which
the coproduct and the counit of `sumCoalgebra` are homogeneous. -/
def dualGrading (i : ℤ) : Submodule ℤ ℤ[ε] :=
  if i = 1 then ℤ ∙ (ε : ℤ[ε]) else if i = -1 then ℤ ∙ (1 - ε : ℤ[ε]) else ⊥

/-- The coproduct of `sumCoalgebra` has degree `1` and its counit degree `-1` for
`dualGrading`. -/
theorem dualGrading_comul_counit :
    letI := sumCoalgebra
    (Coalgebra.comul (R := ℤ) (A := ℤ[ε])).IsHomogeneousOfDegree dualGrading
        (tensorPart dualGrading dualGrading) 1 ∧
      (Coalgebra.counit (R := ℤ) (A := ℤ[ε])).IsHomogeneousOfDegree dualGrading (unitPart ℤ)
        (-1) := by
  let _ := sumCoalgebra
  have := frobeniusAlgebra_sumCoalgebra
  have hx : (ε : ℤ[ε]) ∈ dualGrading 1 := by simp [dualGrading, Submodule.mem_span_singleton_self]
  have hu : (1 - ε : ℤ[ε]) ∈ dualGrading (-1) := by
    simp [dualGrading, Submodule.mem_span_singleton_self]
  have hcx : Coalgebra.comul (R := ℤ) (ε : ℤ[ε]) = ε ⊗ₜ[ℤ] ε := by
    rw [FrobeniusAlgebra.comul_apply_of_copairing Finset.univ _ _ sumCounit_left]
    simp [Fin.sum_univ_two]
  have hcu : Coalgebra.comul (R := ℤ) (1 - ε : ℤ[ε]) =
      (1 - ε) ⊗ₜ[ℤ] ε + ε ⊗ₜ[ℤ] (1 - ε) := by
    rw [FrobeniusAlgebra.comul_apply_of_copairing Finset.univ _ _ sumCounit_left]
    simp [Fin.sum_univ_two, sub_mul]
  refine ⟨fun n a ha => ?_, fun n a ha => ?_⟩
  · unfold dualGrading at ha
    split_ifs at ha with h1 h2
    · obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 ha
      rw [h1, map_smul, hcx]
      exact Submodule.smul_mem _ r (tmul_mem_tensorPart hx hx)
    · obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 ha
      rw [h2, map_smul, hcu]
      exact Submodule.smul_mem _ r (add_mem (by simpa using tmul_mem_tensorPart hu hx)
        (by simpa using tmul_mem_tensorPart hx hu))
    · rw [(Submodule.mem_bot ℤ).1 ha, map_zero]
      exact zero_mem _
  · unfold dualGrading at ha
    split_ifs at ha with h1 h2
    · simp [unitPart, h1]
    · obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 ha
      rw [map_smul]
      change r • sumCounit (1 - ε) ∈ _
      simp [sumCounit]
    · rw [(Submodule.mem_bot ℤ).1 ha, map_zero]
      exact zero_mem _

/-- The product is not homogeneous for `dualGrading`: the unit lies in no degree. -/
theorem not_isHomogeneousStructure_dualGrading :
    letI := sumCoalgebra
    ¬ IsHomogeneousStructure dualGrading := by
  let _ := sumCoalgebra
  intro h
  obtain ⟨d, hd⟩ := (one_mem_and_counit_eq_zero h).1
  unfold dualGrading at hd
  split_ifs at hd with h1 h2
  · obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hd
    simpa using congrArg TrivSqZeroExt.fst hr
  · obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hd
    have e1 := congrArg TrivSqZeroExt.fst hr
    have e2 := congrArg TrivSqZeroExt.snd hr
    simp at e1 e2
    omega
  · exact one_ne_zero ((Submodule.mem_bot ℤ).1 hd)

end BordismB.GradedStateSumSanity
