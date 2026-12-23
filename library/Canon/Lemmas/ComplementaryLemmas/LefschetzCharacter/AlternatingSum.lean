import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.CategoryTheory.ObjectProperty.EpiMono

/-!
# Alternating sums of additive functions over a complex

Let `t` be a function on the objects of an abelian category which is additive on short exact
sequences. The alternating sum of its values at the terms of a complex is that of its values at the
cohomology.

The functions are only asked to be additive on the objects with a given property, such as the finite
dimensional ones.
-/

open CategoryTheory Limits

namespace ComplementaryLemmas.AlternatingSum

variable {A : Type*} [Category* A] [Abelian A] {M : Type*} [AddCommGroup M] {P : ObjectProperty A}
  {t : A → M}

theorem finsum_negOnePow_smul_sub_one (f : ℤ → M) :
    ∑ᶠ i : ℤ, (i.negOnePow : ℤ) • f (i - 1) = -∑ᶠ i : ℤ, (i.negOnePow : ℤ) • f i := by
  rw [← finsum_neg_distrib, ← finsum_comp_equiv (Equiv.subRight (1 : ℤ))
    (f := fun i => -((i.negOnePow : ℤ) • f i))]
  refine finsum_congr fun i => ?_
  rw [Equiv.subRight_apply, Int.negOnePow_sub, ← neg_smul]
  simp

variable (ht : ∀ S : ShortComplex A, S.ShortExact → P S.X₂ → t S.X₂ = t S.X₁ + t S.X₃)

include ht

/-- An additive function on the exact sequence of a map, its kernel and its cokernel. -/
theorem apply_add_apply {X Y K Q : A} (f : X ⟶ Y) {i : K ⟶ X} {wi : i ≫ f = 0}
    (hi : IsLimit (KernelFork.ofι i wi)) {p : Y ⟶ Q} {wp : f ≫ p = 0}
    (hp : IsColimit (CokernelCofork.ofπ p wp)) (hX : P X) (hY : P Y) :
    t K + t Y = t X + t Q := by
  have h1 : i ≫ Abelian.factorThruImage f = 0 := by
    rw [← cancel_mono (Abelian.image.ι f), Category.assoc, Abelian.image.fac, wi, zero_comp]
  have h2 : Abelian.image.ι f ≫ p = 0 := by
    rw [← cancel_epi (Abelian.factorThruImage f), ← Category.assoc, Abelian.image.fac, wp,
      comp_zero]
  have : Mono i := mono_of_isLimit_fork hi
  have : Epi p := epi_of_isColimit_cofork hp
  have s1 := ht _ (.mk' (S := .mk i _ h1) (ShortComplex.exact_of_f_is_kernel _
    (isKernelOfComp _ _ hi h1 (Abelian.image.fac f))) inferInstance inferInstance) hX
  have s2 := ht _ (.mk' (S := .mk _ p h2) (ShortComplex.exact_of_g_is_cokernel _
    (isCokernelOfComp _ _ hp h2 (Abelian.image.fac f))) inferInstance inferInstance) hY
  dsimp only at s1 s2
  rw [s1, s2]
  abel

theorem apply_of_isZero {X : A} (hX : IsZero X) (hP : P X) : t X = 0 := by
  simpa using ht (.mk (0 : X ⟶ X) (0 : X ⟶ X) zero_comp)
    (.mk' (ShortComplex.exact_of_isZero_X₂ _ hX) (hX.mono _) (hX.epi _)) hP

/-- The alternating sum of the values of an additive function at the terms of a complex is that of
its values at the cohomology. -/
theorem finsum_eq_finsum_homology [P.IsClosedUnderSubobjects] (C : CochainComplex A ℤ)
    (hP : ∀ i, P (C.X i)) (hC : {i | ¬IsZero (C.X i)}.Finite) :
    ∑ᶠ i : ℤ, (i.negOnePow : ℤ) • t (C.X i) = ∑ᶠ i : ℤ, (i.negOnePow : ℤ) • t (C.homology i) := by
  have hcyc (i : ℤ) : P (C.cycles i) := P.prop_of_mono (C.iCycles i) (hP i)
  have h (i : ℤ) : t (C.homology i) = t (C.cycles (i - 1)) + t (C.cycles i) - t (C.X (i - 1)) := by
    have w : C.iCycles (i - 1) ≫ C.toCycles (i - 1) i = 0 := by
      rw [← cancel_mono (C.iCycles i), Category.assoc, C.toCycles_i, C.iCycles_d, zero_comp]
    rw [eq_sub_iff_add_eq, apply_add_apply ht (C.toCycles (i - 1) i) (wi := w)
      (isKernelOfComp _ _ (C.cyclesIsKernel (i - 1) i (by simp)) w (C.toCycles_i _ _))
      (C.homologyIsCokernel _ _ (by simp)) (hP _) (hcyc _), add_comm]
  have hs (f : ℤ → M) (hf : ∀ i, IsZero (C.X i) → f i = 0) :
      Function.HasFiniteSupport fun i : ℤ => (i.negOnePow : ℤ) • f i := by
    refine hC.subset fun i hi h0 => hi ?_
    simp only [hf i h0, smul_zero]
  have hs' (f : ℤ → M) (hf : ∀ i, IsZero (C.X i) → f i = 0) :
      Function.HasFiniteSupport fun i : ℤ => (i.negOnePow : ℤ) • f (i - 1) := by
    refine (hC.preimage (sub_left_injective (b := 1)).injOn).subset fun i hi h0 => hi ?_
    simp only [hf _ h0, smul_zero]
  have hX (i : ℤ) (h0 : IsZero (C.X i)) : t (C.X i) = 0 := apply_of_isZero ht h0 (hP i)
  have hZ (i : ℤ) (h0 : IsZero (C.X i)) : t (C.cycles i) = 0 :=
    apply_of_isZero ht (h0.of_mono (C.iCycles i)) (hcyc i)
  simp only [h, smul_sub, smul_add]
  rw [finsum_sub_distrib ((hs' _ hZ).fun_add (hs _ hZ)) (hs' _ hX),
    finsum_add_distrib (hs' _ hZ) (hs _ hZ), finsum_negOnePow_smul_sub_one fun i => t (C.cycles i),
    finsum_negOnePow_smul_sub_one fun i => t (C.X i)]
  abel

end ComplementaryLemmas.AlternatingSum
