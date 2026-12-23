import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.ClosedRelabel
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.TensorValue
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Beside.Basic

/-!
# The Kontsevich–LMO values of two q-tangle diagrams side by side

The value of a diagram with renamed components is the renamed value, and so the values of two
diagrams multiply to a value of the one with the two side by side.

## Main results

* `FiniteTypeFoundations.QTangleDecomposition.withNu_renamed`: the value of a renamed diagram.
* `FiniteTypeFoundations.QTangleDecomposition.IsBeside.isSurgeryValue`: the values side by side.
-/

noncomputable section

namespace FiniteTypeFoundations

open StrandChord
open StrandChord.CompletedChordAlgebra (pull)

namespace QTangleDecomposition

variable {X Y Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z]
  [DecidableEq Z] {R : Type*} [CommRing R] [Algebra ℚ R] (Φ : CompletedChordAlgebra R (Fin 3))

/-- **The value of a diagram with renamed components is the renamed value.** -/
theorem withNu_renamed (D : QTangleDecomposition X) (e : X ≃ Z) (n : X → ℕ) :
    (D.renamed e).withNu Φ (fun z => n (e.symm z)) =
      pull R (fun z => some (e.symm z)) (D.withNu Φ n) := by
  rw [pull_withNu_renamed]
  unfold withNu
  refine congrArg (· * _) ?_
  have hp : ((Finset.univ : Finset X).toList.map e).Perm (Finset.univ : Finset Z).toList :=
    (List.perm_ext_iff_of_nodup ((Finset.nodup_toList _).map e.injective)
      (Finset.nodup_toList _)).mpr fun z => by simpa using e.surjective z
  refine ((hp.map _).prod_eq' (List.pairwise_of_forall_mem_list fun u hu v _ => ?_)).symm
  obtain ⟨z, -, rfl⟩ := List.mem_map.mp hu
  exact commute_completed_pull_single z _ v

/-- **The value of two diagrams side by side with renamed components.** -/
theorem IsBeside.withNu_renamed {D : QTangleDecomposition (X ⊕ Y)} {A : QTangleDecomposition X}
    {B : QTangleDecomposition Y} (h : D.IsBeside A B) (e : X ⊕ Y ≃ Z) (n : Z → ℕ) :
    (D.renamed e).withNu Φ n =
      pull R (fun z => (e.symm z).getLeft?) (A.withNu Φ fun x => n (e (.inl x))) *
        pull R (fun z => (e.symm z).getRight?) (B.withNu Φ fun y => n (e (.inr y))) := by
  have hn : n = fun z => Sum.elim (fun x => n (e (.inl x))) (fun y => n (e (.inr y))) (e.symm z) :=
    funext fun z => by
      obtain ⟨w, rfl⟩ := e.surjective z
      rw [e.symm_apply_apply]
      cases w <;> rfl
  conv_lhs => rw [hn]
  rw [QTangleDecomposition.withNu_renamed Φ D e, h.withNu_eq Φ, map_mul,
    CompletedChordAlgebra.pull_pull, CompletedChordAlgebra.pull_pull]
  rfl

end QTangleDecomposition

variable {g f k g' f' k' : ℕ}

/-- **Values of diagrams side by side.** The products of values of `A` and of `B` are values of
the diagram of the two side by side, with the block diagonal matrix. -/
theorem QTangleDecomposition.IsBeside.isSurgeryValue {Φ : CompletedChordAlgebra ℚ (Fin 3)}
    {A : QTangleDecomposition (ArcIndex g f ⊕ Fin k)} {B : QTangleDecomposition (ArcIndex g' f' ⊕ Fin k')}
    {D : QTangleDecomposition ((ArcIndex g f ⊕ Fin k) ⊕ (ArcIndex g' f' ⊕ Fin k'))}
    (h : D.IsBeside A B) {M : Matrix (Fin k) (Fin k) ℤ} {M' : Matrix (Fin k') (Fin k') ℤ}
    {z : JacobiSeries ℚ (ArcIndex g f)} {z' : JacobiSeries ℚ (ArcIndex g' f')}
    (hA : IsSurgeryValue Φ A M z) (hB : IsSurgeryValue Φ B M' z') :
    IsSurgeryValue Φ (D.renamed (sideComponents g f k g' f' k'))
      ((Matrix.fromBlocks M 0 0 M').reindex finSumFinEquiv finSumFinEquiv)
      (JacobiSeries.recolour ℚ (Sum.map (Fin.castAdd g') (Fin.castAdd f')) z *
        JacobiSeries.recolour ℚ (Sum.map (Fin.natAdd g) (Fin.natAdd f)) z') := by
  set e := sideComponents g f k g' f' k'
  refine hA.tensor hB (fun w => ?_) ?_
  · change D.closed (e.symm (e w)) = _
    rw [e.symm_apply_apply, h.closed]
  · rw [QTangleDecomposition.integralNu, h.withNu_renamed Φ e]
    have hl : ∀ x, (e (.inl x)).isRight = x.isRight := by rintro ((i | i) | i) <;> rfl
    have hr : ∀ y, (e (.inr y)).isRight = y.isRight := by rintro ((i | i) | i) <;> rfl
    simp only [numMinima_renamed, e.symm_apply_apply, h.numMinima_eq, Sum.elim_inl, Sum.elim_inr,
      hl, hr]
    rfl

end FiniteTypeFoundations

end
