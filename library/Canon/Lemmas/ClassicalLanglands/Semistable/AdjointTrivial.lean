import Canon.ClassicalLanglands.TorsorBundle
import Canon.Lemmas.ClassicalLanglands.AssociatedBundle.Constant
import Canon.Lemmas.ClassicalLanglands.SquareRoot.AssociatedFree
import Canon.Lemmas.ClassicalLanglands.SquareRoot.TorsorVectorBundle

/-!
# Adjoint bundles of commutative groups of small dimension

The adjoint bundle of a commutative group is zero in dimension zero and the structure sheaf in
dimension one.

## Main results

* `AlgebraicGeometry.SchemeTorsor.nonempty_adjointBundle_iso`.
* `AlgebraicGeometry.SchemeTorsor.id_adjointBundle_eq_zero`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands

namespace AlgebraicGeometry.SchemeTorsor

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [Coalgebra.IsCocomm k H] {Y : Over (Spec (CommRingCat.of k))}
  (P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) Y)

/-- The adjoint bundle of a torsor of a commutative group of dimension one is the structure
sheaf. -/
theorem nonempty_adjointBundle_iso (b : Module.Basis (Fin 1) k (HopfAlgebra.PointDerivation k H)) :
    Nonempty (P.adjointBundle ≅ Scheme.Modules.structureModule Y.left) := by
  have htriv : ∀ v : HopfAlgebra.adjointComodule k H,
      (HopfAlgebra.adjointComodule k H).coact v = TensorProduct.tmul k v (1 : H) :=
    HopfAlgebra.adjointCoact_of_isCocomm
  have hfix := (isTorsorAction_of_schemeTorsor P P.schemeAct rfl
    P.schemeAct_proj).existsUnique_toTotal
  refine ⟨⟨SquareRoot.coordHom Y.hom P.proj.left P.schemeAct P.schemeAct_proj htriv (b.coord 0)
      hfix,
    SquareRoot.constHom Y.hom P.proj.left P.schemeAct P.schemeAct_proj htriv (b 0), ?_, ?_⟩⟩
  · have h := SquareRoot.sum_coordHom_constHom Y.hom P.proj.left P.schemeAct P.schemeAct_proj
      htriv b hfix
    simpa [Fin.sum_univ_one] using! h
  · simpa using! SquareRoot.constHom_coordHom Y.hom P.proj.left P.schemeAct P.schemeAct_proj
      htriv b hfix 0 0

/-- The adjoint bundle of a torsor of a group of dimension zero is zero. -/
theorem id_adjointBundle_eq_zero (b : Module.Basis (Fin 0) k (HopfAlgebra.PointDerivation k H)) :
    𝟙 P.adjointBundle = 0 := by
  have htriv : ∀ v : HopfAlgebra.adjointComodule k H,
      (HopfAlgebra.adjointComodule k H).coact v = TensorProduct.tmul k v (1 : H) :=
    HopfAlgebra.adjointCoact_of_isCocomm
  have hfix := (isTorsorAction_of_schemeTorsor P P.schemeAct rfl
    P.schemeAct_proj).existsUnique_toTotal
  have h := SquareRoot.sum_coordHom_constHom Y.hom P.proj.left P.schemeAct P.schemeAct_proj
    htriv b hfix
  simpa using! h.symm

end AlgebraicGeometry.SchemeTorsor
