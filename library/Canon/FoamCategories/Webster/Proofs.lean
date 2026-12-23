import Canon.FoamCategories.Webster.Proofs.CupFirst.FirstCupCap
import Canon.FoamCategories.Webster.Proofs.Target
import Canon.FoamCategories.Webster.Statements

/-!
# Webster's categorification of Reshetikhin–Turaev invariants: the proof

The functors of crossings are equivalences and those of cups and caps satisfy the moves between
diagrams of isotopic tangles; on classes they are the maps of the ribbon element. So the functor
of a tangle is an invariant and its map on classes is the Reshetikhin–Turaev map.

## Main results

* `FoamCat.Webster.webster_categorification_proved`
-/

universe u v

open CategoryTheory MonoidalCategory

open scoped LaurentPolynomial

noncomputable section

namespace FoamCat.Webster

open KLR QuantumGroup

-- over these imports the quiver of a category is found along another path than in the statement
attribute [local instance 10] CategoryTheory.ReflQuiver.toQuiver

/-- The proof of Webster's categorification theorem.

Route: Webster, proof of Theorem 8.6, with these lemmas for the results that it cites. Curls
(Proposition 7.11): `functorsAgree_curl_curlInv`. Crossings are equivalences and satisfy the braid
relation (Theorem 6.15): `hasCrossingEquivalences`, `functorsAgree_braid`. Straight zigzags
(Proposition 7.22): `hasStraightZigzags`. Sliding arcs (Lemma 8.7): `hasSlidingArcs_of_steps`.
Ohtsuki's list of moves suffices: `hasIsotopyInvariance_of_moves`. Every move on the list holds:
`hasDiagramMoves_of_inputs`, which also uses exchanges of cups and caps
(`hasCupCupExchange_of_isLongestWord`, `hasCapCapExchange_of_hasCupCupExchange`,
`hasFirstCupCap`), first crossings beside cups and caps (`hasFirstCrossingCup`,
`hasFirstCrossingCap`), reversed cups (`exists_hasOrientedReversedFirstCups`) and circles
(`hasRigidCircles`). Resolutions in `C↑` and exactness: `hasUpperResolutions_of_isFiniteType`,
`hasExactDerivedTensors_of_upperResolutions`. Classes, the maps on them and the Euler
characteristic (Proposition 8.1): `Webster.hasClasses`, `hasSliceClasses_of_moves`,
`euler_linkHomology`. Finiteness in each degree (Theorem 8.2): `linkHomology_degreewise_finite`.
Minuscule colours (Proposition 8.3): `hasMinusculeBound_of_hasStratumSplittings`. They are joined
by `webster_categorification_of_moves`.

Departures: instead of removing the other strands (Lemmas 7.19 and 7.21), the exchanges of cups,
caps and crossings are proved at the left end of a row on bimodules and moved along by the slides;
invariance and the classes are read on diagrams by slices. -/
theorem webster_categorification_proved {I : Type u} [Fintype I] [DecidableEq I] (C : CartanDatum I)
    (hS : C.IsSimple) (hN : C.IsNormalized) (k : Type v) [Field k]
    (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsParameterPolynomials C Q)]
    (w : List I) (hw : C.IsLongestWord w) (D : ℕ) [NeZero D] (hD : (D : ℤ) = C.index) :
    ((∀ {n m : ℕ} {r : Fin n → (I → ℕ) × Bool} {s : Fin m → (I → ℕ) × Bool} (T : Diagram r s),
        (∃ Φ, IsDiagramFunctor C D Q w T Φ) ∧
          ∀ Φ, IsDiagramFunctor C D Q w T Φ → IsExactGraded C Q D Φ) ∧
      ∀ (V : Type u) [Category.{u} V] [MonoidalCategory V] [RightRigidCategory V]
        (obj : (I → ℕ) → V), Function.Bijective obj →
        (∀ {n m : ℕ} (r : Fin n → (I → ℕ) × Bool) (s : Fin m → (I → ℕ) × Bool)
            (f : Tangle obj r s), ∃ T : Diagram r s, T.Draws obj f) ∧
        (∀ {n m : ℕ} {r : Fin n → (I → ℕ) × Bool} {s : Fin m → (I → ℕ) × Bool}
            (T T' : Diagram r s) Φ Φ', IsDiagramFunctor C D Q w T Φ →
            IsDiagramFunctor C D Q w T' Φ' → T.Isotopic obj T' → Nonempty (Φ ≅ Φ')) ∧
        ∀ {n m p : ℕ} {r : Fin n → (I → ℕ) × Bool} {s : Fin m → (I → ℕ) × Bool}
          {t : Fin p → (I → ℕ) × Bool} (T : Diagram r s) (T' : Diagram s t) (U : Diagram r t)
          Φ Φ' Ψ, IsDiagramFunctor C D Q w T Φ → IsDiagramFunctor C D Q w T' Φ' →
          IsDiagramFunctor C D Q w U Ψ → U.Isotopic obj (T.append T') →
          Nonempty (Ψ ≅ Φ ⋙ Φ')) ∧
    (∃ S : STData C hS.1 hN w, Nonempty (Colouring C hS.1 hN S.q w)) ∧
    ∀ (S : STData C hS.1 hN w) (col : Colouring C hS.1 hN S.q w),
      ((∀ {n : ℕ} (r : Fin n → (I → ℕ) × Bool),
          (∀ X : Cat C Q D (labels C w r), ∃! x, IsClass Q D col X x) ∧
          (∀ x : Completion col r, ∃ X, IsClass Q D col X x) ∧
          ∀ (X Y Z : Cat C Q D (labels C w r)) (a : X ⟶ Y) (b : Y ⟶ Z)
            (c : Z ⟶ (shiftAll C Q D (labels C w r) 0 1).obj X) x y z,
            IsExactTriangle C Q D a b c → IsClass Q D col X x → IsClass Q D col Y y →
            IsClass Q D col Z z → y = x + z) ∧
        ∀ {n m : ℕ} {r : Fin n → (I → ℕ) × Bool} {s : Fin m → (I → ℕ) × Bool} (T : Diagram r s)
          Φ, IsDiagramFunctor C D Q w T Φ → ∀ X x, IsClass Q D col X x →
          IsClass Q D col (Φ.obj X) (rtMap col T x)) ∧
      ∀ {r s : Fin 0 → (I → ℕ) × Bool} (L : Diagram r s) Φ (hΦ : IsDiagramFunctor C D Q w L Φ),
        let H (i j : ℤ) := linkHomology C w Q D L hΦ i j
        (∀ i j, Module.Finite k (H i j)) ∧
        (∀ i, {j | ¬Subsingleton (H i j)}.Finite) ∧ (∀ j, {i | ¬Subsingleton (H i j)}.Finite) ∧
        (∀ j, ∑ᶠ i : ℤ, (i.negOnePow : ℤ) * (Module.finrank k (H i j) : ℤ) =
          QSeries.coeff (linkInvariant col L) j) ∧
        (L.IsColouredBy {μ | col.IsMinuscule μ} →
          {p : ℤ × ℤ | ¬Subsingleton (H p.1 p.2)}.Finite) :=
  FurtherProofs.Webster.webster_categorification_of_cupCap C hS hN k Q w hw D hD
    (FloerLinks.Webster.hasFirstCupCap hS.1 hw hD)

end FoamCat.Webster

end
