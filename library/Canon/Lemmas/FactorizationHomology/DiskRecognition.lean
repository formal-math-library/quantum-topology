/-
Every algebra over the oriented discs is that of a balanced braided monoidal category.
-/
import Canon.Lemmas.FactorizationHomology.DiskRecognition.StandardValues
import Canon.Lemmas.InfinityCat.CoCartesianEdgesEquivalentOver

/-!
# Recognition of the algebras over the oriented discs

* `FactorizationHomology.IsDiskAlgebra.exists_isDiskAlgebraOf`: every algebra over the oriented
  discs in the locally presentable linear categories is equivalent to that of a balanced braided
  monoidal category.

The category is equivalent to the value of the algebra at the plane.  Its tensor product,
associator, unitors, braiding and twist correspond to the values at the standard embeddings and
isotopies, and the coherence laws are homotopies of isotopies: two isotopies of rectangles that stay
in their order are homotopic, and a full turn of two discs is two half-turns and a full turn of
each.  The algebra may then be replaced by an equivalent one with exactly these values.
-/

open CategoryTheory Simplicial InfinityCat MonoidalCategory

namespace FactorizationHomology

open PrTensor Bridge DiskRecognition

universe w

/-- **Recognition of the algebras over the oriented discs.** Every algebra over the oriented discs
in the locally presentable `k`-linear categories is equivalent, over the finite pointed sets, to the
algebra of a balanced braided monoidal category. -/
theorem IsDiskAlgebra.exists_isDiskAlgebraOf {k : Type w} [CommRing k]
    {𝔸 : (Disk2Op.{w + 1} false false : SSet.{w + 2}) ⟶ PrOp.{w} k}
    (h : IsDiskAlgebra false false (PrOp.proj k) 𝔸) :
    ∃ (A : CategoryTheory.Pr.{w, w, w+1} k) (_ : MonoidalCategory A.carrier)
      (_ : BraidedCategory A.carrier) (θ : 𝟭 A.carrier ≅ 𝟭 A.carrier)
      (𝔹 : (Disk2Op.{w + 1} false false : SSet.{w + 2}) ⟶ PrOp.{w} k),
      AreNaturallyEquivalentOver (PrOp.proj k) 𝔸 𝔹 ∧ IsDiskAlgebraOf 𝔹 A θ := by
  obtain ⟨A, ⟨F⟩⟩ := exists_diskFrame (isOperadic_of_isDiskAlgebra h (CellMap.toHom_ofHom 𝔸))
  obtain ⟨𝔹⟩ := F.nonempty_standardMap
  have e : AreNaturallyEquivalentOver (PrOp.proj k) 𝔸 𝔹.map :=
    Eq.mp (congrArg (AreNaturallyEquivalentOver (PrOp.proj k) · 𝔹.map) (CellMap.toHom_ofHom 𝔸))
      𝔹.equiv
  exact ⟨A, F.monoidalCategory, F.braidedCategory, F.twist, 𝔹.map, e,
    ⟨h.1, (CatTransfer.comp_eq_of_areNaturallyEquivalentOver e).trans h.2.1,
      fun x hx => (e.isCoCartesianEdge_app_iff h.1.1 x).1 (h.2.2 x hx)⟩, 𝔹.isBalancedBraidedImage⟩

end FactorizationHomology
