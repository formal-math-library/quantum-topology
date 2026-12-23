import Canon.CobordismLurie.FibrewiseBounded
import Canon.HigherCat.WeakEquivalence

/-!
# Uniformly and fibrewise bounded bordisms agree

Whether the boundedness of a family of bordisms is asked of the whole family or of each of its
members makes no difference up to weak homotopy equivalence.
-/

open CategoryTheory Bundle HigherCat HigherBord

namespace CobordismLurie

/-- For `n ≥ 0` and a rank-`n` vector bundle `E` over a space `X`: the fibrewise bounded
`(X, E)`-bordisms form a `Γ`-object in `n`-fold simplicial spaces, the actions of pointed maps
being functorial; the inclusion of the `(X, E)`-bordisms with families bounded over the whole
extended simplex commutes with these actions, so is a map of `Γ`-objects; and it is a weak
homotopy equivalence at every level `K` of the value at every `⟨m⟩`.  In particular the inclusion
of the framed bordisms is one.

Catalogue: qt-thm-w-bridge-bounded
First proved or stated (we believe): This library.
See more: calaque-scheimbauer-infinity-n-cobordisms p.70
See more: calaque-scheimbauer-infinity-n-cobordisms p.46
Convention: 6.2.1's end, that the unbounded variant is Segal too, is not asserted: the bordism spaces here are uncompleted, their levels no Kan complexes, so for them it is false in the library's sense of Segal (`HigherBord.PBordFr.not_isNFoldSegal`); bounded is meant member by member or over the simplex. -/
theorem isWeakEquivalence_toFib (n : ℕ) :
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
  sorry

end CobordismLurie
