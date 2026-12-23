/-
Serre's Lie algebra of an indecomposable Cartan datum of finite type is simple.
-/
import Canon.Bridge.Proofs.QuantumLie.Datum
import Canon.Lemmas.FurtherProofs.VerlindeVolume.Proofs.PositiveRoots
import Canon.Lemmas.RootSystem.RootSum
import Canon.Other.Proofs.Lemmas.Algebra.Lie.Serre.Casimir
import Canon.Other.Proofs.Lemmas.Algebra.Lie.Serre.InvariantForm
import Mathlib.Algebra.Lie.Killing
import Mathlib.Analysis.Complex.Basic

/-!
# Serre's Lie algebra of an indecomposable datum

An ideal of Serre's algebra has the orthogonal complement of the Killing form as a complement,
and the root line of `e i` lies in one of the two; linked indices lie in the same one.

## Main results

* `LowDimensionalTopology.SerreSimple.isSimple`: the algebra is simple.
-/

open Canon.SerreAlgebra QuantumGroup

noncomputable section

namespace LowDimensionalTopology.SerreSimple

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I}

/-- A vector of the root line of `e i` in one of two complementary ideals: `e i` lies in one. -/
theorem genE_mem_or (hC : C.IsFiniteType) {A A' : LieIdeal ℂ (C.toOther.lieAlgebra ℂ)}
    (hA : IsCompl A A') (i : I) :
    genE ℂ (Matrix.of C.toOther.a) i ∈ A ∨ genE ℂ (Matrix.of C.toOther.a) i ∈ A' := by
  classical
  have hD := C.isFiniteType_toOther hC
  obtain ⟨a, ha, a', ha', hsum⟩ : ∃ a ∈ A, ∃ a' ∈ A',
      a + a' = genE ℂ (Matrix.of C.toOther.a) i :=
    (LieSubmodule.mem_sup _ _ _).1 (hA.sup_eq_top ▸ LieSubmodule.mem_top _)
  have hwt : ∀ l, ⁅genH ℂ (Matrix.of C.toOther.a) l, a⁆ =
      C.toOther.rootLattice.coroot l (Finsupp.single i 1) • a := by
    intro l
    have h := lie_genH_of_mem (genE_mem (D := C.toOther) (k := ℂ) i) l
    rw [← hsum, lie_add, smul_add] at h
    have h' : ⁅genH ℂ (Matrix.of C.toOther.a) l, a⁆ -
        C.toOther.rootLattice.coroot l (Finsupp.single i 1) • a =
        C.toOther.rootLattice.coroot l (Finsupp.single i 1) • a' -
          ⁅genH ℂ (Matrix.of C.toOther.a) l, a'⁆ := by
      rw [sub_eq_sub_iff_add_eq_add, h, add_comm]
    refine sub_eq_zero.1 ((LieSubmodule.mem_bot (R := ℂ) (L := C.toOther.lieAlgebra ℂ) _).1 ?_)
    rw [← hA.inf_eq_bot]
    refine (LieSubmodule.mem_inf _ _ _).2 ⟨sub_mem (A.lie_mem ha) (zsmul_mem ha _), ?_⟩
    rw [h']
    exact sub_mem (zsmul_mem ha' _) (A'.lie_mem ha')
  obtain ⟨x, hx⟩ := (root_of_piece_ne_bot hD (Finsupp.single_ne_zero.2 one_ne_zero)
    ((Submodule.ne_bot_iff _).2 ⟨_, genE_mem i, genE_ne_zero C.toOther ℂ i⟩)).2
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 (hx (genE_mem i))
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.1 (hx ((mem_piece_iff hD).2 hwt))
  rcases eq_or_ne s 0 with rfl | hs0
  · rw [zero_smul] at hs
    exact Or.inr (by rw [← hsum, ← hs, zero_add]; exact ha')
  · refine Or.inl ?_
    rw [← hr, show x = s⁻¹ • a by rw [← hs, inv_smul_smul₀ hs0]]
    exact SMulMemClass.smul_mem r (SMulMemClass.smul_mem _ ha)

/-- **Serre's Lie algebra of an indecomposable datum of finite type is simple.** -/
theorem isSimple (hC : C.IsFiniteType) (hI : C.IsIndecomposable) :
    LieAlgebra.IsSimple ℂ (C.toOther.lieAlgebra ℂ) := by
  classical
  have hD := C.isFiniteType_toOther hC
  have := finiteDimensional (k := ℂ) hD
  have := isKilling (k := ℂ) hD
  have hs := isSerreFamily_gen (k := ℂ) (A := Matrix.of C.toOther.a)
  have hne : ¬ IsLieAbelian (C.toOther.lieAlgebra ℂ) := fun h => by
    obtain ⟨i⟩ := hI.1
    exact genH_ne_zero C.toOther ℂ i ((hs.lie_E_F_self i).symm.trans (h.trivial _ _))
  refine { non_abelian := hne, eq_bot_or_eq_top := fun A => ?_ }
  obtain ⟨A', hA⟩ : ∃ A', IsCompl A A' := ⟨_, A.isCompl_killingCompl⟩
  have hh : ∀ (J : LieIdeal ℂ (C.toOther.lieAlgebra ℂ)) i,
      genE ℂ (Matrix.of C.toOther.a) i ∈ J → genH ℂ (Matrix.of C.toOther.a) i ∈ J := fun J i h => by
    rw [← hs.lie_E_F_self i]
    exact lie_mem_left ℂ _ J _ _ h
  have hlink : ∀ (J : LieIdeal ℂ (C.toOther.lieAlgebra ℂ)) i j, C.cartan i j ≠ 0 →
      genE ℂ (Matrix.of C.toOther.a) i ∈ J → genE ℂ (Matrix.of C.toOther.a) j ∈ J := by
    intro J i j hij h
    have h1 := lie_mem_left ℂ _ J _ (genE ℂ (Matrix.of C.toOther.a) j) (hh J i h)
    rw [hs.lie_H_E, ← Int.cast_smul_eq_zsmul ℂ] at h1
    have hc : ((Matrix.of C.toOther.a i j : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.2 hij
    have h2 := SMulMemClass.smul_mem ((Matrix.of C.toOther.a i j : ℤ) : ℂ)⁻¹ h1
    rwa [inv_smul_smul₀ hc] at h2
  have htop : ∀ (J : LieIdeal ℂ (C.toOther.lieAlgebra ℂ)),
      (∀ i, genE ℂ (Matrix.of C.toOther.a) i ∈ J) → J = ⊤ := fun J he => eq_top_iff.2 fun y _ => by
    refine eq_top_of_genE_genF_mem (Matrix.of C.toOther.a) (J : LieSubalgebra ℂ _) he
      (fun i => ?_) y
    have h1 := lie_mem_left ℂ _ J _ (genF ℂ (Matrix.of C.toOther.a) i) (hh J i (he i))
    rw [hs.lie_H_F, neg_mem_iff, ← Int.cast_smul_eq_zsmul ℂ] at h1
    have hc : ((Matrix.of C.toOther.a i i : ℤ) : ℂ) ≠ 0 :=
      Int.cast_ne_zero.2 ((C.toOther.a_self i).trans_ne two_ne_zero)
    have h2 := SMulMemClass.smul_mem ((Matrix.of C.toOther.a i i : ℤ) : ℂ)⁻¹ h1
    rwa [inv_smul_smul₀ hc] at h2
  let S : Finset I := Finset.univ.filter fun i => genE ℂ (Matrix.of C.toOther.a) i ∈ A
  rcases S.eq_empty_or_nonempty with hS | hS
  · refine Or.inl ?_
    have hA' : A' = ⊤ := htop A' fun i => (genE_mem_or hC hA i).resolve_left fun h =>
      Finset.notMem_empty i (hS ▸ Finset.mem_filter.2 ⟨Finset.mem_univ i, h⟩)
    simpa [hA'] using hA.inf_eq_bot
  · refine Or.inr (htop A fun i => ?_)
    have := hI.2 S hS fun i hi j hj => Classical.byContradiction fun hne' => hj
      (Finset.mem_filter.2 ⟨Finset.mem_univ j, hlink A i j hne' (Finset.mem_filter.1 hi).2⟩)
    exact (Finset.mem_filter.1 (this ▸ Finset.mem_univ i : i ∈ S)).2

/-- **The simplicity, for Mathlib's Serre construction of the Cartan matrix.** -/
theorem isSimple_toLieAlgebra (hC : C.IsFiniteType) (hI : C.IsIndecomposable) :
    LieAlgebra.IsSimple ℂ (Matrix.ToLieAlgebra ℂ C.cartan) :=
  isSimple hC hI

/-- An invariant symmetric form that is not zero on the pairs `(e i, f i)` is nondegenerate. -/
theorem eq_zero_of_invariantForm (hC : C.IsFiniteType)
    {B : Matrix.ToLieAlgebra ℂ C.cartan →ₗ[ℂ] Matrix.ToLieAlgebra ℂ C.cartan →ₗ[ℂ] ℂ}
    (hsymm : ∀ x y, B x y = B y x) (hinv : ∀ x y z, B ⁅x, y⁆ z = B x ⁅y, z⁆)
    (hb : ∀ i, B (genE ℂ C.cartan i) (genF ℂ C.cartan i) ≠ 0)
    {x : Matrix.ToLieAlgebra ℂ C.cartan} (hx : ∀ y, B x y = 0) : x = 0 :=
  eq_zero_of_form (D := C.toOther) (k := ℂ) (C.isFiniteType_toOther hC) hsymm hinv hb hx

/-- **The weights of Serre's algebra are zero and the roots.** -/
theorem exists_root_of_weight (hC : C.IsFiniteType) {f : I → ℂ}
    {y : Matrix.ToLieAlgebra ℂ C.cartan} (hy0 : y ≠ 0)
    (hy : ∀ i, ⁅genH ℂ C.cartan i, y⁆ = f i • y) :
    ∃ δ : I → ℤ, (δ = 0 ∨ δ ∈ C.roots) ∧ ∀ i, f i = ((∑ l, δ l * C.cartan i l : ℤ) : ℂ) := by
  classical
  have hD := C.isFiniteType_toOther hC
  let y' : C.toOther.lieAlgebra ℂ := y
  have hy' : ∀ i, ⁅genH ℂ (Matrix.of C.toOther.a) i, y'⁆ = f i • y' := hy
  obtain ⟨c, hc, hsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ y').1
    ((iSup_piece (D := C.toOther) (k := ℂ)).symm ▸ Submodule.mem_top)
  obtain ⟨δ, hδ⟩ : ∃ δ, δ ∈ c.support := Finsupp.support_nonempty_iff.2 fun h => hy0 (by
    change y' = 0
    rw [← hsum, h, Finsupp.sum_zero_index])
  have hne : piece C.toOther ℂ δ ≠ ⊥ :=
    (Submodule.ne_bot_iff _).2 ⟨c δ, hc δ, Finsupp.mem_support_iff.1 hδ⟩
  refine ⟨δ, ?_, fun i => ?_⟩
  · rcases eq_or_ne δ 0 with rfl | h0
    · exact Or.inl rfl
    rcases (root_of_piece_ne_bot hD h0 hne).1 with h | h
    · exact Or.inr (C.mem_positiveRoots_iff_coe.1 h).1
    · exact Or.inr (by simpa using C.neg_mem_roots (C.mem_positiveRoots_iff_coe.1 h).1)
  · have h1 : ∑ ε ∈ c.support, ((C.toOther.rootLattice.coroot i ε : ℂ) - f i) • c ε = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, ← Finset.smul_sum]
      rw [sub_eq_zero]
      refine Eq.trans ?_ ((congrArg _ hsum).trans ((hy' i).trans (congrArg _ hsum).symm))
      rw [Finsupp.sum, lie_sum]
      exact Finset.sum_congr rfl fun ε _ => by
        rw [Int.cast_smul_eq_zsmul]
        exact (lie_genH_of_mem (hc ε) i).symm
    have h2 := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).1
      (iSupIndep_piece (D := C.toOther) (k := ℂ) hD) c.support _
      (fun ε _ => Submodule.smul_mem _ _ (hc ε)) h1 δ hδ
    rw [← sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_right (Finsupp.mem_support_iff.1 hδ))]
    simp [Canon.CartanDatum.rootLattice, Finsupp.linearCombination_apply, Finsupp.sum_fintype]

/-- Every positive root has a root vector. -/
theorem exists_rootVector {δ : I → ℤ} (hδ : δ ∈ C.positiveRoots) :
    ∃ y : Matrix.ToLieAlgebra ℂ C.cartan, y ≠ 0 ∧
      ∀ i, ⁅genH ℂ C.cartan i, y⁆ = ((∑ l, δ l * C.cartan i l : ℤ) : ℂ) • y := by
  classical
  have hpos : Finsupp.equivFunOnFinite.symm δ ∈ C.toOther.positiveRoots :=
    C.mem_positiveRoots_iff_coe.2 (by simpa using hδ)
  obtain ⟨y, hy, hy0⟩ := (Submodule.ne_bot_iff _).1
    (piece_ne_bot_of_mem_positiveRoots (k := ℂ) hpos)
  refine ⟨y, hy0, fun i => ?_⟩
  refine (lie_genH_of_mem hy i).trans ?_
  rw [← Int.cast_smul_eq_zsmul ℂ]
  congr 2
  simp [Canon.CartanDatum.rootLattice, Finsupp.linearCombination_apply, Finsupp.sum_fintype]

end LowDimensionalTopology.SerreSimple

end
