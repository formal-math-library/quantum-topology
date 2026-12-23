/-
Tests for cosemisimplicity.
-/
import Canon.HandleCalculus.Cosemisimple
import Canon.Lemmas.HandleCalculus.Cosemisimple
import Canon.Lemmas.HandleCalculus.Cosemisimple.Coradical
import Canon.Lemmas.HandleCalculus.Cosemisimple.GroupLike
import Canon.Lemmas.Hopf.Sweedler
import Canon.Lemmas.RingTheory.MatrixCoalgebraSimple
import Canon.RingTheory.Coalgebra.Coradical.Sanity
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import Mathlib.RingTheory.Coalgebra.Equiv
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Tests for cosemisimplicity

* In every dimension cosemisimple means that the coradical is everything; in finite dimension,
  that the dual algebra is semisimple.
* Examples: the algebra of any monoid over any field, so the Laurent polynomials, also where it is
  not semisimple; the coalgebra of matrices, which is not spanned by group-like elements.
  Non-example: Sweedler's four-dimensional Hopf algebra.
* Isomorphic coalgebras are cosemisimple together.
-/

namespace HandleCalculus.CosemisimpleSanity

open TensorProduct Coalgebra

noncomputable section

/-- A coalgebra of any dimension is cosemisimple iff its coradical is everything. -/
theorem isCosemisimple_iff_coradical_eq_top (k C : Type*) [Field k] [AddCommGroup C] [Module k C]
    [Coalgebra k C] : IsCosemisimple k C ↔ Coalgebra.coradical k C = ⊤ :=
  Coalg.isCosemisimple_iff_coradical_eq_top

/-- In finite dimension a coalgebra is cosemisimple iff its dual algebra is semisimple. -/
theorem isCosemisimple_iff (k C : Type*) [Field k] [AddCommGroup C] [Module k C] [Coalgebra k C]
    [FiniteDimensional k C] :
    IsCosemisimple k C ↔ IsSemisimpleRing (Hopf.Dual k C) :=
  Coalg.isSemisimpleRing_dual_iff.symm

/-- Example: the algebra of a monoid is cosemisimple, over every field and in every dimension. -/
theorem isCosemisimple_monoidAlgebra (k G : Type*) [Field k] [Monoid G] :
    IsCosemisimple k (MonoidAlgebra k G) :=
  Coalg.isCosemisimple_monoidAlgebra k G

/-- Example: the matrices over a field with the trace as counit and `E a b ↦ ∑ j, E a j ⊗ E j b` as
coproduct.  They are a simple coalgebra, and for more than one row they are not spanned by
group-like elements. -/
theorem isCosemisimple_matrix (k n : Type*) [Field k] [Fintype n] [DecidableEq n] [Nonempty n] :
    letI := Frobenius.matrixCoalgebra k n
    IsCosemisimple k (Matrix n n k) :=
  letI := Frobenius.matrixCoalgebra k n
  ⟨{⊤}, fun _ hD => hD ▸ Frobenius.isSimpleSubcoalgebra_top_matrix, sSupIndep_singleton ⊤,
    sSup_singleton⟩

/-- Non-example: Sweedler's algebra is not cosemisimple: every simple subcoalgebra lies in the
span of the group-likes `1` and `g`, which does not contain `x`. -/
theorem not_isCosemisimple_sweedler :
    ¬ IsCosemisimple ℚ (Hopf.Sweedler ℚ) := by
  intro h
  obtain ⟨S, hS, -, htop⟩ := h
  have hle : ∀ D ∈ S, D ≤ Submodule.span ℚ {(1 : Hopf.Sweedler ℚ), Hopf.Sweedler.g} := by
    intro D hD
    have hline : ∀ u : Hopf.Sweedler ℚ, IsGroupLikeElem ℚ u → u ∈ D →
        D = Submodule.span ℚ {u} := fun u hu huD => by
      have hs := Coalgebra.CoradicalSanity.isSimpleSubcoalgebra_span hu
      exact (((hS D hD).eq_bot_or_eq _ ((Submodule.span_singleton_le_iff_mem _ _).2 huD)
        hs.isSubcoalgebra).resolve_left hs.ne_bot).symm
    rcases Coalgebra.CoradicalSanity.one_mem_or_g_mem (hS D hD).isSubcoalgebra (hS D hD).ne_bot
      with h1 | h1
    · rw [hline _ Coalgebra.CoradicalSanity.isGroupLikeElem_one_and_g.1 h1]
      exact Submodule.span_mono (by simp)
    · rw [hline _ Coalgebra.CoradicalSanity.isGroupLikeElem_one_and_g.2 h1]
      exact Submodule.span_mono (by simp)
  have hx : (Hopf.Sweedler.x : Hopf.Sweedler ℚ) ∈
      Submodule.span ℚ {(1 : Hopf.Sweedler ℚ), Hopf.Sweedler.g} :=
    sSup_le hle (htop ▸ Submodule.mem_top)
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.1 hx
  simpa using congrArg Hopf.Sweedler.coeffX hab

/-- Isomorphic coalgebras are cosemisimple together. -/
theorem isCosemisimple_congr {k C D : Type*} [Field k] [AddCommGroup C] [Module k C]
    [Coalgebra k C] [FiniteDimensional k C] [AddCommGroup D] [Module k D] [Coalgebra k D]
    [FiniteDimensional k D] (e : C ≃ₗc[k] D) :
    IsCosemisimple k C ↔ IsCosemisimple k D := by
  have key : ∀ {C D : Type _} [AddCommGroup C] [Module k C] [Coalgebra k C]
      [AddCommGroup D] [Module k D] [Coalgebra k D] (e : C ≃ₗc[k] D),
      Nonempty (Hopf.Dual k D ≃+* Hopf.Dual k C) := fun {C D} _ _ _ _ _ _ e => ⟨
    { ((Hopf.Dual.linearEquiv k D).trans ((LinearEquiv.congrLeft k k
          e.toLinearEquiv.symm).trans (Hopf.Dual.linearEquiv k C).symm)).toAddEquiv with
      map_mul' := fun f g => by
        refine Hopf.Dual.ext fun x => ?_
        have h := CoalgHomClass.map_comp_comul_apply e x
        show (f * g) (e x) = _
        rw [Coalg.mul_apply, Coalg.mul_apply, ← h, TensorProduct.map_map]
        rfl }⟩
  obtain ⟨φ⟩ := key e
  rw [isCosemisimple_iff, isCosemisimple_iff]
  exact ⟨fun (h : IsSemisimpleRing _) => φ.symm.isSemisimpleRing,
    fun (h : IsSemisimpleRing _) => φ.isSemisimpleRing⟩

end

end HandleCalculus.CosemisimpleSanity
