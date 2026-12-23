/-
The Cartan data of the semisimple complex Lie algebras.
-/
import Canon.Lemmas.Checks.CartanMatrix.SemisimpleLie
import Canon.RootSystem.Semisimple
import Mathlib.Algebra.Lie.Weights.IsSimple
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Semisimple Cartan data

A semisimple complex Lie algebra with simple roots `α_i` has a Cartan matrix, and its invariant
inner product is normalised on every simple factor by the square length `2` of the short roots.  The
matrix and the numbers `(α_i, α_i) / 2` are the data from which the quantized enveloping algebra is
built.  This file proves that these are the Cartan data that the library calls semisimple.

## Main results

* `Checks.SemisimpleLieRoots.exists_form`: the symmetrizers of the matrix come from an invariant
  form.
* `Checks.SemisimpleLieRoots.isNormalized_iff`: the normalisation of the inner product.
* `Checks.SemisimpleLieRoots.isSemisimple_iff`: the semisimple Cartan data are the data that
  semisimple Lie algebras give in this way.
-/

noncomputable section

open LieModule Module LieAlgebra LieAlgebra.IsKilling QuantumGroup QuantumGroup.CartanDatum
open scoped ComplexOrder

universe u

namespace Checks.SemisimpleLieRoots

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [HasTrivialRadical ℂ L]
  {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra] {b : (rootSystem H).Base} {I : Type*}
  {e : I ≃ b.support} {C : CartanDatum I}

/-- A symmetrizable Cartan matrix of a semisimple Lie algebra has an invariant form on the roots
with the given symmetrizers: the simple root `α_i` has the square length `2 d i`. -/
theorem exists_form [Fintype I]
    (hC : ∀ i j, (rootSystem H).pairing (e j : H.root) (e i : H.root) = (C.cartan i j : ℂ)) :
    ∃ B : (rootSystem H).InvariantForm, ∀ i,
      B.form ((rootSystem H).root (e i : H.root)) ((rootSystem H).root (e i : H.root)) =
        2 * (C.d i : ℂ) := by
  classical
  let v : Module.Basis I ℂ (Dual ℂ H) := b.toWeightBasis.reindex e.symm
  have hv : ∀ i, v i = (rootSystem H).root (e i : H.root) := fun i => by
    simp [v]
  let F : LinearMap.BilinForm ℂ (Dual ℂ H) :=
    Matrix.toBilin v (Matrix.of fun i j => (C.d i * C.cartan i j : ℂ))
  have hF : ∀ i j, F (v i) (v j) = C.d i * C.cartan i j := fun i j => by
    rw [← LinearMap.BilinForm.toMatrix_apply, LinearMap.BilinForm.toMatrix_toBilin, Matrix.of_apply]
  -- the form pairs a simple root with a weight by the coroot
  have hcoroot : ∀ k y, F (v k) y = C.d k * (rootSystem H).coroot' (e k : H.root) y := fun k y => by
    suffices h : F (v k) = (C.d k : ℂ) • (rootSystem H).coroot' (e k : H.root) from
      LinearMap.congr_fun h y
    refine v.ext fun j => ?_
    rw [hF, LinearMap.smul_apply, hv, RootPairing.root_coroot'_eq_pairing, hC, smul_eq_mul]
  have hsymm : ∀ x y, F x y = F y x := fun x y => by
    have : F = LinearMap.flip F := v.ext fun i => v.ext fun j => by
      rw [LinearMap.flip_apply, hF, hF]
      exact_mod_cast C.symm i j
    exact LinearMap.congr_fun (LinearMap.congr_fun this x) y
  have hsimple : ∀ k, F.IsOrthogonal ((rootSystem H).reflection (e k : H.root)) := fun k x y => by
    have h1 := hcoroot k x
    have h2 := hcoroot k y
    have h3 := hF k k
    rw [C.cartan_diag] at h3
    rw [RootPairing.reflection_apply, RootPairing.reflection_apply, ← hv]
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [hsymm x (v k), h1, h2, h3]
    push_cast
    ring
  have hmem : ∀ i ∈ b.support, ∃ k, (e k : H.root) = i := fun i hi =>
    ⟨e.symm ⟨i, hi⟩, by rw [e.apply_symm_apply]⟩
  have horth : ∀ α, F.IsOrthogonal ((rootSystem H).reflection α) := fun α => by
    refine b.induction_reflect α (p := fun α => F.IsOrthogonal ((rootSystem H).reflection α))
      (fun α hα => ?_) (fun i hi => ?_) fun α j hα hj => ?_
    · rw [RootPairing.reflection_reflectionPerm]
      exact fun x y => (hα _ _).trans ((hα _ _).trans (hα x y))
    · obtain ⟨k, rfl⟩ := hmem i hi
      exact hsimple k
    · obtain ⟨k, rfl⟩ := hmem j hj
      rw [RootPairing.reflection_reflectionPerm]
      exact fun x y => (hsimple k _ _).trans ((hα _ _).trans (hsimple k x y))
  have hd : ∀ k, F ((rootSystem H).root (e k : H.root)) ((rootSystem H).root (e k : H.root)) =
      2 * (C.d k : ℂ) := fun k => by
    rw [← hv, hF, C.cartan_diag]
    push_cast
    ring
  refine ⟨{ form := F
            symm := ⟨hsymm⟩
            ne_zero := fun α => ?_
            isOrthogonal_reflection := horth }, hd⟩
  refine b.induction_reflect α
    (p := fun α => F ((rootSystem H).root α) ((rootSystem H).root α) ≠ 0)
    (fun α hα => ?_) (fun i hi => ?_) fun α j hα _ => ?_
  · rw [RootPairing.root_reflectionPerm]
    exact (horth α _ _).trans_ne hα
  · obtain ⟨k, rfl⟩ := hmem i hi
    rw [hd]
    exact mul_ne_zero two_ne_zero (Nat.cast_ne_zero.2 (C.d_pos k).ne')
  · rw [RootPairing.root_reflectionPerm]
    exact (horth j _ _).trans_ne hα

/-- Every root has the square length of a simple root that lies in the same ideals. -/
theorem exists_form_root {B : (rootSystem H).InvariantForm}
    (hB : ∀ i, B.form ((rootSystem H).root (e i : H.root)) ((rootSystem H).root (e i : H.root)) =
      2 * (C.d i : ℂ)) (α : H.root) :
    ∃ i, B.form ((rootSystem H).root α) ((rootSystem H).root α) = 2 * (C.d i : ℂ) ∧
      ∀ J : LieIdeal ℂ L, α ∈ J.rootSet ↔ (e i : H.root) ∈ J.rootSet := by
  have hrefl : ∀ j α : H.root,
      (∃ i, B.form ((rootSystem H).root α) ((rootSystem H).root α) = 2 * (C.d i : ℂ) ∧
        ∀ J : LieIdeal ℂ L, α ∈ J.rootSet ↔ (e i : H.root) ∈ J.rootSet) →
      ∃ i, B.form ((rootSystem H).root ((rootSystem H).reflectionPerm j α))
          ((rootSystem H).root ((rootSystem H).reflectionPerm j α)) = 2 * (C.d i : ℂ) ∧
        ∀ J : LieIdeal ℂ L, (rootSystem H).reflectionPerm j α ∈ J.rootSet ↔
          (e i : H.root) ∈ J.rootSet := fun j α ⟨i, hi, hJ⟩ =>
    ⟨i, by
      rw [RootPairing.root_reflectionPerm]
      exact (B.isOrthogonal_reflection j _ _).trans hi,
      fun J => (J.reflectionPerm_mem_rootSet_iff α j).trans (hJ J)⟩
  refine b.induction_reflect α (fun α hα => hrefl α α hα) (fun i hi => ?_) fun α j hα _ =>
    hrefl j α hα
  refine ⟨e.symm ⟨i, hi⟩, ?_, fun J => ?_⟩
  · rw [← hB, e.apply_symm_apply]
  · rw [e.apply_symm_apply]

/-- **The normalisation of a Cartan datum is that of the inner product on every simple factor.**
Let the matrix of `C` be that of the simple roots of a semisimple Lie algebra, and `2 d i` their
square lengths for an invariant form.  Then `C` is normalised exactly when in every simple ideal the
short roots have the square length `2`. -/
theorem isNormalized_iff [Fintype I] {B : (rootSystem H).InvariantForm}
    (hC : ∀ i j, (rootSystem H).pairing (e j : H.root) (e i : H.root) = (C.cartan i j : ℂ))
    (hB : ∀ i, B.form ((rootSystem H).root (e i : H.root)) ((rootSystem H).root (e i : H.root)) =
      2 * (C.d i : ℂ)) :
    C.IsNormalized ↔ ∀ J : LieIdeal ℂ L, IsAtom J → ∀ α ∈ J.rootSet,
      (∀ γ ∈ J.rootSet, B.form ((rootSystem H).root α) ((rootSystem H).root α) ≤
        B.form ((rootSystem H).root γ) ((rootSystem H).root γ)) →
      B.form ((rootSystem H).root α) ((rootSystem H).root α) = 2 := by
  classical
  constructor
  · intro h J _ α hα hmin
    obtain ⟨i, hi, hJ⟩ := exists_form_root hB α
    obtain ⟨j, hj, hj1⟩ := h (Finset.univ.filter fun i => (e i : H.root) ∈ J.rootSet)
      ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, (hJ J).1 hα⟩⟩ fun k hk l hl hkl => by
        have hk' := (Finset.mem_filter.1 hk).2
        have hl' := fun h => hl (Finset.mem_filter.2 ⟨Finset.mem_univ l, h⟩)
        refine hkl.ne ((C.cartan_eq_zero_iff k l).2 (Int.cast_injective (α := ℂ) ?_))
        rw [← hC, Int.cast_zero]
        exact J.rootSet_apply_coroot_eq_zero_of_notMem_rootSet hk' hl'
    have h1 := hmin (e j) (Finset.mem_filter.1 hj).2
    rw [hi, hB, hj1] at h1
    have h2 : C.d i ≤ 1 := by
      have : (2 * (C.d i : ℝ) : ℝ) ≤ 2 * 1 := by exact_mod_cast h1
      exact_mod_cast (mul_le_mul_iff_right₀ two_pos).1 this
    have h3 := C.d_pos i
    rw [hi, show C.d i = 1 by omega, Nat.cast_one, mul_one]
  · intro h S ⟨s, hs⟩ hS
    -- the ideal of the simple roots in `S`
    let q : Submodule ℂ (Dual ℂ H) :=
      Submodule.span ℂ ((fun i => (rootSystem H).root (e i : H.root)) '' (S : Set I))
    have hq : ∀ α, q ∈ End.invtSubmodule ((rootSystem H).reflection α).toLinearMap := by
      refine (b.forall_mem_support_invtSubmodule_iff q).1 fun j hj => ?_
      obtain ⟨k, rfl⟩ : ∃ k, (e k : H.root) = j := ⟨e.symm ⟨j, hj⟩, by rw [e.apply_symm_apply]⟩
      rw [End.mem_invtSubmodule, Submodule.span_le]
      rintro _ ⟨i, hi, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, LinearEquiv.coe_coe,
        RootPairing.reflection_apply_root, hC]
      refine sub_mem (Submodule.subset_span ⟨i, hi, rfl⟩) ?_
      by_cases hk : k ∈ S
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, hk, rfl⟩)
      · have h0 : C.cartan k i = 0 := (C.cartan_eq_zero_iff i k).1
          (le_antisymm (C.cartan_nonpos i k fun h => hk (h ▸ hi)) (not_lt.1 (hS i hi k hk)))
        rw [h0, Int.cast_zero, zero_smul]
        exact zero_mem _
    let K : LieIdeal ℂ L := invtSubmoduleToLieIdeal q hq
    have hK : K ≠ ⊥ := fun h0 => by
      have h1 : (e s : H.root) ∈ K.rootSet :=
        (mem_rootSet_invtSubmoduleToLieIdeal q hq).2 (Submodule.subset_span ⟨s, hs, rfl⟩)
      rw [LieIdeal.mem_rootSet, h0] at h1
      exact (e s : H.root).1.genWeightSpace_ne_bot L (le_bot_iff.1 h1)
    obtain ⟨J, hJ, hJK⟩ := (IsAtomic.eq_bot_or_exists_atom_le K).resolve_left hK
    have hne : (J.rootSet (H := H)).Nonempty := by
      by_contra h0
      refine hJ.1 (le_bot_iff.1 (show J.restr H ≤ ⊥ from ?_))
      rw [J.restr_eq_iSup_sl2SubmoduleOfRoot]
      exact iSup₂_le fun α hα => (h0 ⟨α, hα⟩).elim
    choose f hf hfJ using exists_form_root hB
    -- a shortest root of a simple ideal below it
    let α := Function.argminOn (C.d ∘ f) J.rootSet hne
    have hα : α ∈ J.rootSet := Function.argminOn_mem _ _ hne
    have h2 := h J hJ α hα fun γ hγ => by
      rw [hf, hf]
      have := Function.argminOn_le (C.d ∘ f) J.rootSet hγ
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.2 this) two_pos.le
    refine ⟨f α, ?_, ?_⟩
    · by_contra hi
      refine b.toWeightBasis.linearIndependent.comp e e.injective |>.notMem_span_image hi ?_
      have h3 : (rootSystem H).root (e (f α) : H.root) ∈ q :=
        (mem_rootSet_invtSubmoduleToLieIdeal q hq).1
          (((hfJ α J).1 hα).trans (show J.restr H ≤ K.restr H from hJK))
      simpa [Function.comp_def, q] using h3
    · rw [hf] at h2
      have : (C.d (f α) : ℂ) = 1 := by linear_combination h2 / 2
      exact_mod_cast this

/-- **The semisimple Cartan data are those of the semisimple complex Lie algebras**: the Cartan
matrix and the numbers `(α_i, α_i) / 2` for some numbering of the simple roots and an invariant
inner product that gives the short roots of every simple ideal the square length `2`. -/
theorem isSemisimple_iff {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} :
    C.IsSemisimple ↔ ∃ (g : Type u) (_ : LieRing g) (_ : LieAlgebra ℂ g)
      (_ : FiniteDimensional ℂ g) (_ : LieAlgebra.IsSemisimple ℂ g) (H : LieSubalgebra ℂ g)
      (_ : H.IsCartanSubalgebra) (b : (rootSystem H).Base) (e : I ≃ b.support)
      (B : (rootSystem H).InvariantForm),
      (∀ J : LieIdeal ℂ g, IsAtom J → ∀ α ∈ J.rootSet,
        (∀ γ ∈ J.rootSet, B.form ((rootSystem H).root α) ((rootSystem H).root α) ≤
          B.form ((rootSystem H).root γ) ((rootSystem H).root γ)) →
        B.form ((rootSystem H).root α) ((rootSystem H).root α) = 2) ∧
      (∀ i j, (rootSystem H).pairing (e j : H.root) (e i : H.root) = (C.cartan i j : ℂ)) ∧
      ∀ i, B.form ((rootSystem H).root (e i : H.root)) ((rootSystem H).root (e i : H.root)) =
        2 * (C.d i : ℂ) := by
  constructor
  · rintro ⟨hfin, hn⟩
    obtain ⟨g, _, _, _, _, H, _, b, e, hA⟩ :=
      (CartanMatrix.isFiniteTypeCartan_iff_exists_isSemisimple ℂ C.cartan.transpose).1
        (CartanMatrix.transpose (CartanMatrix.isFiniteTypeCartan_of_isFiniteType hfin))
    have hC : ∀ i j, (rootSystem H).pairing (e j : H.root) (e i : H.root) = (C.cartan i j : ℂ) :=
      fun i j => by
        rw [← b.algebraMap_cartanMatrixIn_apply ℤ]
        exact congrArg (Int.cast (R := ℂ)) (hA j i).symm
    obtain ⟨B, hB⟩ := exists_form hC
    exact ⟨g, _, _, inferInstance, inferInstance, H, inferInstance, b, e, B,
      (isNormalized_iff hC hB).1 hn, hC, hB⟩
  · rintro ⟨g, _, _, _, _, H, _, b, e, B, h2, hC, hB⟩
    refine ⟨CartanDatum.isFiniteType_of_isFiniteTypeCartan (CartanMatrix.transpose
      ((CartanMatrix.isFiniteTypeCartan_iff_exists_isSemisimple ℂ C.cartan.transpose).2
        ⟨g, _, _, inferInstance, inferInstance, H, inferInstance, b, e, fun i j => ?_⟩)),
      (isNormalized_iff hC hB).2 h2⟩
    refine Int.cast_injective (α := ℂ) ?_
    rw [Matrix.transpose_apply, ← hC]
    exact (b.algebraMap_cartanMatrixIn_apply ℤ _ _).symm

end Checks.SemisimpleLieRoots
