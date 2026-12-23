/-
The algebra of a gluing pattern by generators and relations.
-/
import Canon.Lemmas.FurtherNotions.ModuliAlgebra.CoendExists
import Canon.Models.FurtherNotions.ModuliAlgebra.GraphIso

/-!
# The algebra of a gluing pattern by generators and relations

The algebra `a_P` of the gluing pattern `P` of a surface with one boundary circle is built in
`Rep_q(G)` from the coend algebra and its crossings.  It is the algebra presented by the relations
`ChainFactorization.ModuliGenerators.Relator`.

## Main results

* `ChainFactorization.ModuliGenerators.exists_algEquiv_gluingPattern`: the isomorphism.
-/

open CategoryTheory MonoidalCategory TensorProduct QuantumGroup BraidedCategory
  FurtherNotions.ModuliAlgebra ShortProofs.CharacterVariety.Model

noncomputable section

namespace ChainFactorization.ModuliGenerators

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ}

/-- **The relations `Relator` present the algebra `a_P` of the gluing pattern** `P` of the surface
of genus `g` with one disk removed.  In `Rep_q(G)`, with the braiding of the R-matrix
(`FurtherNotions.ModuliAlgebra.isRBraiding_braided`), there is a coend algebra `F`, and for each one
`a_P` is `F^{⊗ 2g}` with the product of `F` on each copy and the linked and unlinked crossings
between the copies.  The isomorphism of algebras commutes with the quantum group.  It carries the
entry at `f ∈ Vᘁ` and `v ∈ V` of the matrix on `V` of the `p`-th of the loops `b 0`, `a 0`, `b 1`,
`a 1`, … to the element of `f ⊗ v` in the `p`-th copy of `F`. -/
theorem exists_algEquiv_gluingPattern (D : RibbonDatum G ℂ q)
    [BraidedCategory (LocallyFiniteLusztigRep G ℂ q)] (hβ : IsRBraiding D) (g : ℕ) :
    Nonempty (CoendAlgebra (LocallyFiniteLusztigRep G ℂ q)) ∧
      ∀ F : CoendAlgebra (LocallyFiniteLusztigRep G ℂ q),
        ∃ e : PresentedAlgebra (action G q g) {r | Relator D g r} ≃ₐ[ℂ]
            Carrier (GluingPattern.algebra (AGS.graphPattern g 0) F).X,
          (∀ h x, e ((PresentedAlgebra.action (action G q g) {r | Relator D g r}).act h x) =
            (GluingPattern.algebra (AGS.graphPattern g 0) F).X.obj.ρ h (e x)) ∧
          ∀ (p : Fin (2 * g)) (V : LocallyFiniteLusztigRep G ℂ q) [HasRightDual V]
            (f : (Vᘁ : LocallyFiniteLusztigRep G ℂ q).obj.V) (v : V.obj.V),
            e (PresentedAlgebra.mk (action G q g) {r | Relator D g r}
                (coef (matrix (orderedLoop p) (freeObj V)) v (toForm V f))) =
              lin (F.ι V ≫ AGS.factorIncl F.one (2 * g) p) (f ⊗ₜ[ℂ] v) := by
  refine ⟨nonempty_coendAlgebra G q, fun F => ?_⟩
  obtain ⟨e, he, hm⟩ := exists_algEquiv_graphAlgebra hβ F g
  refine ⟨e, he, fun p V _ f v => ?_⟩
  have h := congrArg (fun m => coef m v (toForm V f)) (hm p (freeObj V))
  refine Eq.trans ?_ (h.trans (coef_loopMat
    (X := (AGS.graphAlgebra F g).X) (AGS.factorIncl F.one (2 * g) p) V f v))
  refine Eq.trans ?_ (entriesOf_map e.toAlgHom _ _).symm
  exact congrArg e (entriesOf_map (moduliAlgebra.mk D g) _ _).symm

end ChainFactorization.ModuliGenerators

end
