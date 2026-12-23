import Canon.CobordismLurie.FibrewiseBounded.Proofs.Homotopy
import Canon.CobordismLurie.FibrewiseBounded.Statements

/-!
# Uniformly and fibrewise bounded bordisms agree: the proof
-/

open CategoryTheory Bundle HigherCat HigherBord

namespace CobordismLurie

/-- The inclusion of the uniformly bounded into the fibrewise bounded `(X, E)`-bordisms, and
that of the framed ones, are weak homotopy equivalences at every level of every value.

Route: Calaque–Scheimbauer §6.2.1 sketch a path to a cut-off, for unbounded manifolds; here, in
place of the cut-off, the coordinates of ℝ^r are compressed along `Compression.scale`, which
gives an inverse up to homotopy, natural in the simplices, so a weak homotopy equivalence by
`Compression.isWeakEquivalence_of_weighted` (`Compression.isWeakEquivalence_toFib_app`); the
framed bordisms are the case of the trivial bundle over a point.  That both sides are
`Γ`-objects and the inclusion one of their maps is functoriality and naturality. -/
theorem isWeakEquivalence_toFib_proved (n : ℕ) :
    (∀ (X : Type) [TopologicalSpace X] (E : X → Type) [∀ x, AddCommGroup (E x)]
        [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
        [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
        [FiberBundle (EuclideanSpace ℝ (Fin n)) E]
        [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
        (m : SegalGamma) (K : (Fin n → SimplexCategory)ᵒᵖ),
      let P := PBordStrFibGamma (EuclideanSpace ℝ (Fin n)) E n n
      let ι := PBordStrGamma.toFib (EuclideanSpace ℝ (Fin n)) E n n
      P.map (𝟙 m) = 𝟙 (P.obj m) ∧
        (∀ (m' m'' : SegalGamma) (f : m ⟶ m') (g : m' ⟶ m''),
          P.map (f ≫ g) = P.map f ≫ P.map g ∧
            (HigherBord.PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n).map f ≫ ι.app m' =
              ι.app m ≫ P.map f) ∧
          IsWeakEquivalence ((ι.app m).app K)) ∧
      ∀ (m : SegalGamma) (K : (Fin n → SimplexCategory)ᵒᵖ),
        IsWeakEquivalence (((PBordFrGamma.toFib n n).app m).app K) :=
  ⟨fun _ _ _ _ _ _ _ _ _ m K => ⟨CategoryTheory.Functor.map_id _ m,
      fun _ _ f g => ⟨CategoryTheory.Functor.map_comp _ f g, NatTrans.naturality _ f⟩,
      Compression.isWeakEquivalence_toFib_app n n m K⟩,
    fun m K => Compression.isWeakEquivalence_toFib_app
      (E := Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n n m K⟩

end CobordismLurie
