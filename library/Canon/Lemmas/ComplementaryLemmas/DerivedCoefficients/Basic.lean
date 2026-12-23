import Canon.AlgebraicGeometry.Perverse.Weight
import Canon.Lemmas.ComplementaryLemmas.EtaleFrobenius.Constant
import Canon.Lemmas.ComplementaryLemmas.TensorComplexes.DerivedModules
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

/-!
# Complexes of vector spaces as sheaves

The constant formalism with `D(X)` the derived category of vector spaces and trivial Frobenius.
-/

universe v u

open CategoryTheory Limits AlgebraicGeometry

noncomputable section

namespace ComplementaryLemmas.DerivedCoefficients

attribute [local instance] HasDerivedCategory.standard TensorComplexes.derivedMonoidal

variable (k : Type u) [Field k] [Fintype k] (E : Type v) [Field E] [CharZero E] [IsAlgClosed E]

open scoped Classical in
/-- A space of finite dimension with trivial Frobenius. -/
def stalk (n : ℕ+) (M : ModuleCat.{v} E) : FrobeniusModule k E :=
  if _ : FiniteDimensional E M then { V := M, degree := n, frobenius := .refl E M }
  else { V := PUnit, degree := n, frobenius := .refl E PUnit }

variable {k E}

lemma degree_stalk (n : ℕ+) (M : ModuleCat.{v} E) : (stalk k E n M).degree = n := by
  by_cases h : FiniteDimensional E M
  · rw [stalk, dif_pos h]
  · rw [stalk, dif_neg h]

lemma frobenius_stalk (n : ℕ+) (M : ModuleCat.{v} E) :
    (stalk k E n M).frobenius = .refl E _ := by
  by_cases h : FiniteDimensional E M
  · rw [stalk, dif_pos h]
  · rw [stalk, dif_neg h]

lemma nonempty_linearEquiv_stalk (m n : ℕ+) {M N : ModuleCat.{v} E} (e : M ≅ N) :
    Nonempty ((stalk k E m M).V ≃ₗ[E] (stalk k E n N).V) := by
  by_cases h : FiniteDimensional E M
  · have h' : FiniteDimensional E N := e.toLinearEquiv.finiteDimensional
    rw [stalk, stalk, dif_pos h, dif_pos h']
    exact ⟨e.toLinearEquiv⟩
  · have h' : ¬ FiniteDimensional E N := fun _ => h e.symm.toLinearEquiv.finiteDimensional
    rw [stalk, stalk, dif_neg h, dif_neg h']
    exact ⟨.refl E PUnit⟩

/-- Isomorphic spaces have isomorphic stalks. -/
lemma nonempty_iso_stalk (n : ℕ+) {M N : ModuleCat.{v} E} (e : M ≅ N) :
    Nonempty ((stalk k E n M).Iso (stalk k E n N)) := by
  obtain ⟨f⟩ := nonempty_linearEquiv_stalk (k := k) n n e
  exact ⟨⟨(degree_stalk n M).trans (degree_stalk n N).symm, f, fun v => by
    rw [frobenius_stalk, frobenius_stalk]
    rfl⟩⟩

/-- The stalk over an extension of the finite field. -/
lemma nonempty_iso_restrict (m n : ℕ+) (M : ModuleCat.{v} E) :
    Nonempty ((stalk k E (n * m) M).Iso ((stalk k E n M).restrict m)) := by
  obtain ⟨f⟩ := nonempty_linearEquiv_stalk (k := k) (n * m) n (Iso.refl M)
  refine ⟨⟨(degree_stalk _ M).trans (congrArg (· * m) (degree_stalk n M).symm), f, fun v => ?_⟩⟩
  change f ((stalk k E (n * m) M).frobenius v) = ((stalk k E n M).frobenius ^ (m : ℕ)) (f v)
  rw [frobenius_stalk, frobenius_stalk]
  exact (congrFun (congrArg DFunLike.coe (one_pow (M := (stalk k E n M).V ≃ₗ[E] _) (m : ℕ)))
    (f v)).symm

lemma subsingleton_stalk (n : ℕ+) {M : ModuleCat.{v} E} (h : IsZero M) :
    Subsingleton (stalk k E n M).V := by
  have : Subsingleton M := ModuleCat.subsingleton_of_isZero h
  have hM : FiniteDimensional E M := inferInstance
  rw [stalk, dif_pos hM]
  exact this

/-- The only eigenvalue of the trivial Frobenius is `1`. -/
lemma eq_one_of_hasEigenvalue (n : ℕ+) (M : ModuleCat.{v} E) (α : E)
    (h : Module.End.HasEigenvalue ((stalk k E n M).frobenius : Module.End E (stalk k E n M).V) α) :
    α = 1 := by
  obtain ⟨x, hx⟩ := h.exists_hasEigenvector
  have h1 := hx.apply_eq_smul
  rw [frobenius_stalk] at h1
  exact (smul_left_injective E hx.2 ((one_smul E x).trans h1)).symm

/-- `1` is an eigenvalue of the trivial Frobenius on a line. -/
lemma hasEigenvalue_one (n : ℕ+) {M : ModuleCat.{v} E} (e : M ≅ ModuleCat.of E E) :
    Module.End.HasEigenvalue
      ((stalk k E n M).frobenius : Module.End E (stalk k E n M).V) 1 := by
  have hM : FiniteDimensional E M := e.toLinearEquiv.symm.finiteDimensional
  have : Nontrivial M := e.toLinearEquiv.toEquiv.nontrivial
  have : Nontrivial (stalk k E n M).V := by
    rw [stalk, dif_pos hM]
    infer_instance
  obtain ⟨x, hx⟩ := exists_ne (0 : (stalk k E n M).V)
  refine Module.End.hasEigenvalue_of_hasEigenvector (x := x)
    ⟨Module.End.mem_eigenspace_iff.2 ?_, hx⟩
  rw [frobenius_stalk]
  exact (one_smul E x).symm

omit [IsAlgClosed E] in
/-- The number `1` has weight `0` only. -/
lemma isWeilNumber_one_iff {q : ℕ} (hq : 1 < q) (w : ℤ) : IsWeilNumber q w (1 : E) ↔ w = 0 := by
  have h : IsWeilNumber q w (1 : E) ↔ 1 = (q : ℝ) ^ ((w : ℝ) / 2) := by
    rw [IsWeilNumber, minpoly.one]
    simp [isAlgebraic_one, sub_eq_zero]
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  rw [h]
  constructor
  · intro h
    have := (Real.rpow_right_inj (by linarith) hq'.ne').1 (h.symm.trans (Real.rpow_zero _).symm)
    exact_mod_cast (div_eq_zero_iff.1 this).resolve_right two_ne_zero
  · rintro rfl
    simp

variable (k E)

/-- The cohomology of complexes of vector spaces: every scheme has the cohomology of a point. -/
def cohomology : FrobeniusCohomology k E where
  formalism := ConstantFormalism.formalism Scheme.{u} (DerivedCategory (ModuleCat.{v} E))
  cohomology L _ _ _ _ _ K i :=
    stalk k E ⟨Module.finrank k L, Module.finrank_pos⟩ ((DerivedCategory.homologyFunctor _ i).obj K)
  degree_cohomology L _ _ _ _ _ K i := congrArg PNat.val (degree_stalk _ _)
  cohomology_baseChange L L' _ _ _ _ _ _ _ _ _ _ K i := by
    refine ⟨⟨Module.finrank L L', Module.finrank_pos⟩, ?_⟩
    have h : (⟨Module.finrank k L', Module.finrank_pos⟩ : ℕ+) =
        ⟨Module.finrank k L, Module.finrank_pos⟩ * ⟨Module.finrank L L', Module.finrank_pos⟩ :=
      PNat.eq (Module.finrank_mul_finrank k L L').symm
    rw [h]
    exact nonempty_iso_restrict _ _ _
  cohomology_iso L _ _ _ _ _ _ _ _ _ K K' φ i :=
    nonempty_iso_stalk _ ((DerivedCategory.homologyFunctor _ i).mapIso φ.symm)

end ComplementaryLemmas.DerivedCoefficients
