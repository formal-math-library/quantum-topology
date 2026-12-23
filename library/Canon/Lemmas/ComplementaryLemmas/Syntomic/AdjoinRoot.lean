import Canon.Lemmas.ComplementaryLemmas.Syntomic.Composition
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Spectrum.Prime.Noetherian

/-!
# Adjoining a root is syntomic

The algebra `R[x]/(f)` is syntomic over `R` if `f` is monic.
-/

noncomputable section

universe u

open TensorProduct Polynomial

namespace ComplementaryLemmas.Syntomic

/-- A finite flat algebra with as many relations as generators is syntomic. -/
theorem isSyntomic_of_presentation {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Module.Finite R S] [Module.Flat R S] {n : ℕ} (P : Algebra.Presentation R S (Fin n) (Fin n)) :
    Algebra.IsSyntomic R S where
  flat := inferInstance
  finitePresentation := P.finitePresentation_of_isFinite
  isLocalCompleteIntersection_fiber p _ := by
    refine isLocalCompleteIntersection_of_isMaximal fun m hm ↦ ?_
    let e := (IsLocalization.atOne (p.Fiber S) (Localization.Away (1 : p.Fiber S)))
    have : Nontrivial (p.Fiber S) := ⟨1, 0, fun h ↦ hm.ne_top ((Ideal.eq_top_iff_one m).2
      (h ▸ m.zero_mem))⟩
    have : IsArtinianRing (p.Fiber S) := isArtinian_of_tower p.ResidueField inferInstance
    refine ⟨1, fun h ↦ hm.ne_top ((Ideal.eq_top_iff_one m).2 h), n, n, le_rfl,
      ⟨(P.baseChange p.ResidueField).ofAlgEquiv (e.restrictScalars _)⟩, ?_⟩
    rw [← ringKrullDim_eq_of_ringEquiv e.toRingEquiv, Nat.sub_self]
    exact le_antisymm (Ring.krullDimLE_iff.1 inferInstance) ringKrullDim_nonneg_of_nontrivial

/-- **Adjoining a root** of a monic polynomial is syntomic. -/
theorem isSyntomic_adjoinRoot {R : Type*} [CommRing R] {f : R[X]} (hf : f.Monic) :
    Algebra.IsSyntomic R (AdjoinRoot f) := by
  have := hf.free_adjoinRoot
  have := hf.finite_adjoinRoot
  let e := MvPolynomial.uniqueAlgEquiv R (Fin 1)
  let v (_ : Fin 1) : MvPolynomial (Fin 1) R := e.symm f
  refine isSyntomic_of_presentation ((Algebra.Presentation.naive (v := v)).ofAlgEquiv
    (Ideal.quotientEquivAlg _ (Ideal.span {f}) e ?_))
  rw [Ideal.map_span, ← Set.range_comp]
  congr 1
  ext g
  simp [v, eq_comm]

/-- Each prime ideal of `R` is the restriction of one of `R[x]/(f)` if `f` is monic of positive
degree. -/
theorem comap_adjoinRoot_surjective {R : Type*} [CommRing R] {f : R[X]} (hf : f.Monic)
    (hd : ∀ [Nontrivial R], f.natDegree ≠ 0) :
    Function.Surjective (PrimeSpectrum.comap (algebraMap R (AdjoinRoot f))) := by
  intro x
  have : Nontrivial R := x.nontrivial
  have : Nonempty (Fin f.natDegree) := ⟨⟨0, Nat.pos_of_ne_zero hd⟩⟩
  have := Module.FaithfullyFlat.of_linearEquiv R _ (AdjoinRoot.powerBasisAux' hf).repr
  exact PrimeSpectrum.comap_surjective_of_faithfullyFlat x

/-- **Finitely many elements become powers** in a syntomic algebra with surjective map of
spectra. -/
theorem exists_isSyntomic_forall_eq_pow {R : Type u} [CommRing R] {n : ℕ} (hn : n ≠ 0)
    (T : Finset R) : ∃ (S : Type u) (_ : CommRing S) (_ : Algebra R S), Algebra.IsSyntomic R S ∧
      Function.Surjective (PrimeSpectrum.comap (algebraMap R S)) ∧
      ∀ b ∈ T, ∃ t : S, algebraMap R S b = t ^ n := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    exact ⟨R, inferInstance, inferInstance, isSyntomic_self R, fun x ↦ ⟨x, rfl⟩, by simp⟩
  | insert a T _ ih =>
    obtain ⟨S, _, _, hS, hsurj, hT⟩ := ih
    let f : S[X] := X ^ n - C (algebraMap R S a)
    have hf : f.Monic := monic_X_pow_sub_C _ hn
    refine ⟨AdjoinRoot f, inferInstance, inferInstance,
      isSyntomic_trans hS (isSyntomic_adjoinRoot hf), ?_, fun b hb ↦ ?_⟩
    · rw [IsScalarTower.algebraMap_eq R S, PrimeSpectrum.comap_comp]
      refine hsurj.comp (comap_adjoinRoot_surjective hf ?_)
      intro
      rwa [natDegree_X_pow_sub_C]
    · rw [IsScalarTower.algebraMap_apply R S]
      obtain rfl | hb := Finset.mem_insert.1 hb
      · refine ⟨AdjoinRoot.root f, ?_⟩
        have h := AdjoinRoot.eval₂_root f
        rwa [eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero, eq_comm] at h
      · obtain ⟨t, ht⟩ := hT b hb
        exact ⟨algebraMap S _ t, by rw [ht, map_pow]⟩

end ComplementaryLemmas.Syntomic
