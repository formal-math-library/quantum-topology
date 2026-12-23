/-
The matrices of the loops of a surface are those of the copies of the coend algebra.
-/
import Canon.Lemmas.ChainFactorization.Proofs.ModuliRelations

/-!
# The matrices of the loops of a surface

The moduli algebra of a surface with one boundary circle is built on one copy of the coend algebra
`O_q(G)` of `Rep_q(G)` for each of its loops.  The entries of the matrix of a loop generate the copy
of that loop.

## Main results

* `ChainFactorization.exists_algEquiv_loopMatrix`: the entries of the matrices of the loops.
-/

open CategoryTheory MonoidalCategory TensorProduct QuantumGroup BraidedCategory
  FurtherNotions.ModuliAlgebra ShortProofs.CharacterVariety.Model

noncomputable section

namespace ChainFactorization

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ}

/-- **The matrix of a loop is the tautological one** of the copy of `O_q(G)` of that loop: in the
algebra of the gluing pattern of the surface, which is `F^{⊗ 2g}` for the coend algebra `F`, its
entry at `f ∈ Vᘁ` and `v ∈ V` is the element of `f ⊗ v` in that copy.  The isomorphism commutes with
the quantum group. -/
theorem exists_algEquiv_loopMatrix (D : RibbonDatum G ℂ q)
    [BraidedCategory (LocallyFiniteLusztigRep G ℂ q)] (hβ : IsRBraiding D) (g : ℕ)
    (F : CoendAlgebra (LocallyFiniteLusztigRep G ℂ q)) :
    ∃ e : moduliAlgebra D g ≃ₐ[ℂ] Carrier (GluingPattern.algebra (AGS.graphPattern g 0) F).X,
      (∀ h x, e ((moduliAlgebra.action D g).act h x) =
        (GluingPattern.algebra (AGS.graphPattern g 0) F).X.obj.ρ h (e x)) ∧
      ∀ (p : Fin (2 * g)) (V : LocallyFiniteLusztigRep G ℂ q) [HasRightDual V]
        (f : (Vᘁ : LocallyFiniteLusztigRep G ℂ q).obj.V) (v : V.obj.V),
        e (coef (loopMatrix D g (orderedLoop p) (freeObj V)) v (toForm V f)) =
          lin (F.ι V ≫ AGS.factorIncl F.one (2 * g) p) (f ⊗ₜ[ℂ] v) := by
  obtain ⟨e, he, hm⟩ := exists_algEquiv_graphAlgebra hβ F g
  refine ⟨e, he, fun p V _ f v => ?_⟩
  refine Eq.trans ?_ ((congrArg (fun m => coef m v (toForm V f)) (hm p (freeObj V))).trans
    (coef_loopMat (X := (AGS.graphAlgebra F g).X) (AGS.factorIncl F.one (2 * g) p) V f v))
  exact (entriesOf_map e.toAlgHom _ _).symm

end ChainFactorization

end
