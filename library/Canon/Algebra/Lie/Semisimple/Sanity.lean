import Canon.Algebra.Lie.Semisimple
import Canon.Lemmas.Lie.SimpleSummands
import Canon.Lemmas.Lie.Sl2Chevalley
import Mathlib.Algebra.Lie.Classical
import Mathlib.Algebra.Lie.Killing
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Analysis.Complex.Basic

/-!
# Tests for `IsSemisimpleLieAlgebra`

* Link with Mathlib: for a Noetherian Lie algebra, in particular one of finite dimension over a
  field, the notion is `LieAlgebra.IsSemisimple`; in general it is `LieAlgebra.IsSemisimple`
  together with the finiteness of the set of minimal ideals.
* The summands may be taken in any universe and indexed by any finite type, and the notion is
  invariant under isomorphism.
* Examples: simple Lie algebras, among them `sl₂(ℂ)`; the direct sum `sl₂(ℂ) ⊕ sl₂(ℂ)`, which
  is not simple; the zero Lie algebra; Lie algebras of finite dimension with non-degenerate
  Killing form.
* Non-examples: abelian Lie algebras other than zero, among them `ℂ` and `ℂ³`, which has the
  dimension of `sl₂(ℂ)`; the Lie algebra `gl₂(ℂ)` of all `2 × 2` matrices.
* Properties: the centre of a semisimple Lie algebra is zero and so is its radical.
-/

namespace IsSemisimpleLieAlgebra.Sanity

open LieAlgebra DirectSum

section General

universe u v w

variable {R : Type u} {L : Type v} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- A semisimple Lie algebra is semisimple in Mathlib's sense: its minimal ideals are
independent, not abelian, and span it. -/
theorem isSemisimple (h : IsSemisimpleLieAlgebra R L) : LieAlgebra.IsSemisimple R L := by
  obtain ⟨k, g, _, _, hg, ⟨e⟩⟩ := h
  have := hg
  exact isSemisimple_of_equiv_directSum e

/-- A semisimple Lie algebra has finitely many minimal ideals. -/
theorem finite_setOf_isAtom (h : IsSemisimpleLieAlgebra R L) :
    {I : LieIdeal R L | IsAtom I}.Finite := by
  obtain ⟨k, g, _, _, hg, ⟨e⟩⟩ := h
  have := hg
  exact finite_setOf_isAtom_of_equiv_directSum e

/-- The notion is Mathlib's `LieAlgebra.IsSemisimple` together with the finiteness of the set of
minimal ideals. The summands of the decomposition are the minimal ideals. -/
theorem iff_isSemisimple_and_finite :
    IsSemisimpleLieAlgebra R L ↔
      LieAlgebra.IsSemisimple R L ∧ {I : LieIdeal R L | IsAtom I}.Finite := by
  refine ⟨fun h => ⟨isSemisimple h, finite_setOf_isAtom h⟩, ?_⟩
  rintro ⟨hs, hfin⟩
  obtain ⟨k, I, hI, ⟨e⟩⟩ := IsSemisimple.exists_equiv_directSum hfin
  exact ⟨k, fun i => I i, fun i => inferInstance, fun i => inferInstance,
    fun i => IsSemisimple.isSimple_of_isAtom (I i) (hI i), ⟨e⟩⟩

/-- For a Noetherian Lie algebra the notion is Mathlib's `LieAlgebra.IsSemisimple`. -/
theorem iff_isSemisimple [IsNoetherian R L] :
    IsSemisimpleLieAlgebra R L ↔ LieAlgebra.IsSemisimple R L := by
  rw [iff_isSemisimple_and_finite]
  exact ⟨fun h => h.1, fun h => ⟨h, WellFoundedGT.finite_of_sSupIndep h.sSupIndep_isAtom⟩⟩

/-- In the setting of the source, Lie algebras of finite dimension over the complex numbers, the
notion is Mathlib's `LieAlgebra.IsSemisimple`. -/
theorem iff_isSemisimple_complex (L : Type v) [LieRing L] [LieAlgebra ℂ L]
    [FiniteDimensional ℂ L] : IsSemisimpleLieAlgebra ℂ L ↔ LieAlgebra.IsSemisimple ℂ L :=
  iff_isSemisimple

/-- The summands may live in any universe and be indexed by any finite type: a Lie algebra
isomorphic to a finite direct sum of simple Lie algebras is semisimple. -/
theorem of_equiv_directSum {ι : Type*} [Finite ι] {g : ι → Type w} [∀ i, LieRing (g i)]
    [∀ i, LieAlgebra R (g i)] [∀ i, LieAlgebra.IsSimple R (g i)] (e : L ≃ₗ⁅R⁆ ⨁ i, g i) :
    IsSemisimpleLieAlgebra R L :=
  iff_isSemisimple_and_finite.2
    ⟨isSemisimple_of_equiv_directSum e, finite_setOf_isAtom_of_equiv_directSum e⟩

/-- A Lie algebra isomorphic to a semisimple Lie algebra is semisimple. -/
theorem of_lieEquiv {L' : Type w} [LieRing L'] [LieAlgebra R L'] (e : L ≃ₗ⁅R⁆ L')
    (h : IsSemisimpleLieAlgebra R L') : IsSemisimpleLieAlgebra R L := by
  obtain ⟨k, g, _, _, hg, ⟨e'⟩⟩ := h
  have := hg
  exact of_equiv_directSum (e.trans e')

/-- A simple Lie algebra is semisimple, with one summand. -/
theorem of_isSimple [LieAlgebra.IsSimple R L] : IsSemisimpleLieAlgebra R L :=
  ⟨1, fun _ => L, fun _ => inferInstance, fun _ => inferInstance, fun _ => inferInstance,
    ⟨equivDirectSumFinOne R L⟩⟩

/-- The zero Lie algebra is semisimple, with no summands. -/
theorem of_subsingleton [Subsingleton L] : IsSemisimpleLieAlgebra R L := by
  refine ⟨0, fun _ => L, fun _ => inferInstance, fun _ => inferInstance, fun i => i.elim0, ⟨?_⟩⟩
  have hs : Subsingleton (⨁ _ : Fin 0, L) := ⟨fun a b => DFinsupp.ext fun i => i.elim0⟩
  exact LieEquiv.ofBijective 0
    ⟨fun a b _ => Subsingleton.elim a b, fun y => ⟨0, Subsingleton.elim _ _⟩⟩

/-- The centre of a semisimple Lie algebra is zero. -/
theorem center_eq_bot (h : IsSemisimpleLieAlgebra R L) : LieAlgebra.center R L = ⊥ := by
  have := isSemisimple h
  exact LieAlgebra.center_eq_bot R L

/-- The radical of a semisimple Lie algebra is zero: it has no solvable ideals besides zero. -/
theorem radical_eq_bot (h : IsSemisimpleLieAlgebra R L) : LieAlgebra.radical R L = ⊥ := by
  have := isSemisimple h
  exact HasTrivialRadical.radical_eq_bot

/-- A semisimple Lie algebra that is abelian is zero. -/
theorem subsingleton_of_isLieAbelian [IsLieAbelian L] (h : IsSemisimpleLieAlgebra R L) :
    Subsingleton L := by
  have := isSemisimple h
  exact subsingleton_of_hasTrivialRadical_lie_abelian R L

/-- An abelian Lie algebra other than zero is not semisimple. -/
theorem not_of_isLieAbelian [IsLieAbelian L] [Nontrivial L] : ¬ IsSemisimpleLieAlgebra R L :=
  fun h => not_subsingleton L (subsingleton_of_isLieAbelian h)

/-- A Lie algebra of finite dimension over a field whose Killing form is non-degenerate is
semisimple. -/
theorem of_isKilling (K : Type u) [Field K] (L : Type v) [LieRing L] [LieAlgebra K L]
    [FiniteDimensional K L] [LieAlgebra.IsKilling K L] : IsSemisimpleLieAlgebra K L :=
  iff_isSemisimple.2 (LieAlgebra.IsKilling.instSemisimple K L)

end General

section Examples

open SpecialLinear

attribute [local instance] LieRing.ofAssociativeRing

/-- The Lie algebra `sl₂(ℂ)` of complex `2 × 2` matrices of trace zero is semisimple. -/
theorem sl_two_complex : IsSemisimpleLieAlgebra ℂ (sl (Fin 2) ℂ) :=
  of_isSimple

/-- The direct sum `sl₂(ℂ) ⊕ sl₂(ℂ)` is semisimple, with two summands. -/
theorem directSum_sl_two_complex : IsSemisimpleLieAlgebra ℂ (⨁ _ : Fin 2, sl (Fin 2) ℂ) :=
  ⟨2, fun _ => sl (Fin 2) ℂ, fun _ => inferInstance, fun _ => inferInstance,
    fun _ => inferInstance, ⟨LieEquiv.refl⟩⟩

/-- The direct sum `sl₂(ℂ) ⊕ sl₂(ℂ)` is not simple: the elements with first component zero form
an ideal which is neither zero nor everything. -/
theorem not_isSimple_directSum_sl_two_complex :
    ¬ LieAlgebra.IsSimple ℂ (⨁ _ : Fin 2, sl (Fin 2) ℂ) := by
  intro hs
  have hne : Sl2Chevalley.h ℂ ≠ 0 := by
    intro h0
    have h2 := congrArg (fun z : sl (Fin 2) ℂ => z.val 0 0) h0
    simp [Sl2Chevalley.h, val_singleSubSingle] at h2
  rcases hs.eq_bot_or_eq_top (lieAlgebraComponent ℂ (Fin 2) (fun _ => sl (Fin 2) ℂ) 0).ker
    with hk | hk
  · have hmem : DirectSum.of (fun _ : Fin 2 => sl (Fin 2) ℂ) 1 (Sl2Chevalley.h ℂ) ∈
        (lieAlgebraComponent ℂ (Fin 2) (fun _ => sl (Fin 2) ℂ) 0).ker := by
      rw [LieHom.mem_ker]
      exact DirectSum.of_eq_of_ne (β := fun _ : Fin 2 => sl (Fin 2) ℂ) 1 0 (Sl2Chevalley.h ℂ)
        (by decide)
    rw [hk, LieSubmodule.mem_bot] at hmem
    exact hne (DirectSum.of_injective (β := fun _ : Fin 2 => sl (Fin 2) ℂ) 1
      (hmem.trans (map_zero _).symm))
  · have hmem : DirectSum.of (fun _ : Fin 2 => sl (Fin 2) ℂ) 0 (Sl2Chevalley.h ℂ) ∈
        (lieAlgebraComponent ℂ (Fin 2) (fun _ => sl (Fin 2) ℂ) 0).ker :=
      hk ▸ LieSubmodule.mem_top _
    rw [LieHom.mem_ker] at hmem
    exact hne ((DirectSum.of_eq_same (β := fun _ : Fin 2 => sl (Fin 2) ℂ) 0 _).symm.trans hmem)

/-- The Lie algebra `ℂ` of dimension one, which is abelian, is not semisimple. -/
theorem not_complex : ¬ IsSemisimpleLieAlgebra ℂ ℂ :=
  have : IsLieAbelian ℂ := ⟨fun x y => by rw [Ring.lie_def, mul_comm, sub_self]⟩
  not_of_isLieAbelian

/-- The abelian Lie algebra `ℂ³`, which has the dimension of `sl₂(ℂ)`, is not semisimple. -/
theorem not_prod_complex : ¬ IsSemisimpleLieAlgebra ℂ (ℂ × ℂ × ℂ) :=
  have : IsLieAbelian (ℂ × ℂ × ℂ) := ⟨fun x y => by rw [Ring.lie_def, mul_comm, sub_self]⟩
  not_of_isLieAbelian

/-- The Lie algebra `gl₂(ℂ)` of all complex `2 × 2` matrices is not semisimple: the identity
matrix lies in its centre. -/
theorem not_matrix_two_complex : ¬ IsSemisimpleLieAlgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ) := by
  intro h
  have hc := center_eq_bot h
  have h1 : (1 : Matrix (Fin 2) (Fin 2) ℂ) ∈ LieAlgebra.center ℂ (Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [LieAlgebra.center, LieModule.mem_maxTrivSubmodule]
    intro x
    rw [Ring.lie_def, mul_one, one_mul, sub_self]
  rw [hc, LieSubmodule.mem_bot] at h1
  exact one_ne_zero h1

end Examples

end IsSemisimpleLieAlgebra.Sanity
