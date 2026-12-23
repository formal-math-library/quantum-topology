/-
Tests of bigraded modules over F[U,V]/(UV).
-/
import Canon.BorderedKnot.UVComplex.BigradedHomology
import Mathlib.LinearAlgebra.Finsupp.Pi

/-!
# Tests of bigraded modules over `F[U, V] / (U V)`

* An element of two different bidegrees is zero; so the pieces cannot all be the whole of a module
  that is not zero.
* The homology of the unknot: the class of the generator has bidegree `(0, 0)`, and the monomials
  move it to the bidegrees `(-2 a, b - a)`.
* Isomorphisms of the homologies of complexes as bigraded modules: it is enough that every class is
  sent to one of the same bidegree.
-/

namespace BorderedKnot

namespace BigradedHomologySanity

open BigradedUVComplex

set_option maxSynthPendingDepth 3

/-- An element of two different bidegrees is zero. -/
theorem eq_zero_of_mem_pieces : ∀ (M : BigradedUVModule) (x : M) (d d' : ℤ) (s s' : ℚ),
    (d, s) ≠ (d', s') → x ∈ M.piece d s → x ∈ M.piece d' s' → x = 0 := by
  classical
  intro M x d d' s s' h hx hx'
  let := M.isInternal.chooseDecomposition
  let P : ℤ × ℚ → AddSubgroup M := fun p => M.piece p.1 p.2
  rw [← DirectSum.decompose_of_mem_same P (i := (d, s)) hx]
  exact DirectSum.decompose_of_mem_ne P (i := (d', s')) hx' h.symm

/-- If every element has every bidegree, the module is zero. -/
theorem subsingleton_of_full_pieces : ∀ M : BigradedUVModule, (∀ d s, M.piece d s = ⊤) →
    Subsingleton M := fun M h =>
  subsingleton_of_forall_eq 0 fun x => eq_zero_of_mem_pieces M x 0 1 0 0 (by simp)
    (by rw [h]; trivial) (by rw [h]; trivial)

/-- The complex of the unknot: one generator, of bidegree `(0, 0)`. -/
noncomputable abbrev point : BigradedUVComplex :=
  ⟨Unit, inferInstance, fun _ => 0, fun _ => 0, 0⟩

/-- One generator without a differential is a complex. -/
theorem isComplex_point : point.IsComplex :=
  ⟨LinearMap.zero_comp _, fun _ _ _ _ => zero_mem _⟩

/-- **The homology of the unknot** is the ring itself, with `U ^ a V ^ b` in the bidegree
`(-2 a, b - a)`. -/
theorem exists_homology_point : ∃ e : UVRing ≃ₗ[UVRing] isComplex_point.bigradedHomology,
    ∀ a b : ℕ, e (UVRing.U ^ a * UVRing.V ^ b) ∈
      isComplex_point.bigradedHomology.piece (-2 * a) (b - a) := by
  have hbot : (LinearMap.range point.differential).comap
      (LinearMap.ker point.differential).subtype = ⊥ := by
    rw [show point.differential = 0 from rfl, LinearMap.range_zero, Submodule.comap_bot,
      Submodule.ker_subtype]
  refine ⟨(Finsupp.uniqueLinearEquiv UVRing UVRing ()).symm ≪≫ₗ
    (LinearEquiv.ofTop _ LinearMap.ker_zero).symm ≪≫ₗ (Submodule.quotEquivOfEqBot _ hbot).symm,
    fun a b => ?_⟩
  refine ⟨⟨Finsupp.single () (UVRing.U ^ a * UVRing.V ^ b), rfl⟩,
    Submodule.subset_span ⟨(), a, b, by simp, ?_, rfl⟩, ?_⟩
  · simp [sub_eq_add_neg, add_comm]
  · rfl

/-- An additive equivalence that respects two gradings takes every piece onto a piece. -/
theorem image_eq_of_forall_mem {ι M N : Type*} [DecidableEq ι] [AddCommGroup M] [AddCommGroup N]
    {P : ι → AddSubgroup M} {Q : ι → AddSubgroup N} (hP : DirectSum.IsInternal P)
    (hQ : DirectSum.IsInternal Q) (e : M ≃+ N) (h : ∀ i, ∀ x ∈ P i, e x ∈ Q i) (i : ι) :
    e '' P i = Q i := by
  let := hP.chooseDecomposition
  let := hQ.chooseDecomposition
  refine (Set.image_subset_iff.2 (h i)).antisymm fun y hy => ⟨e.symm y, ?_, e.apply_symm_apply y⟩
  have key : ∀ x : M, e (DirectSum.decompose P x i) = DirectSum.decompose Q (e x) i := by
    intro x
    induction x using DirectSum.Decomposition.inductionOn P with
    | zero => simp
    | add u v hu hv => simp [hu, hv]
    | @homogeneous j u =>
      by_cases hj : j = i
      · subst hj
        rw [DirectSum.decompose_of_mem_same P u.2, DirectSum.decompose_of_mem_same Q (h _ _ u.2)]
      · rw [DirectSum.decompose_of_mem_ne P u.2 hj, DirectSum.decompose_of_mem_ne Q (h _ _ u.2) hj,
          map_zero]
  have := key (e.symm y)
  rw [e.apply_symm_apply, DirectSum.decompose_of_mem_same Q hy] at this
  rw [← this, e.symm_apply_apply]
  exact (DirectSum.decompose P (e.symm y) i).2

/-- An isomorphism of the homologies of two complexes is one of bigraded modules as soon as it
sends every class to one of the same bidegree. -/
theorem isHomologyIso_of_forall_mem : ∀ {C C' : BigradedUVComplex}, C.IsComplex → C'.IsComplex →
    ∀ e : C.homology ≃ₗ[UVRing] C'.homology,
      (∀ d s, ∀ x ∈ C.homologyPiece d s, e x ∈ C'.homologyPiece d s) → IsHomologyIso e := by
  classical
  exact fun hC hC' e h d s => image_eq_of_forall_mem hC.bigradedHomology.isInternal
    hC'.bigradedHomology.isInternal e.toAddEquiv (fun p => h p.1 p.2) (d, s)

end BigradedHomologySanity

end BorderedKnot
