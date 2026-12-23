/-
Free steps between comparable numbered diagrams, from the counts of a small pair.
-/
import Canon.Lemmas.FloerAnalysis.LINK.FreeNeckModel
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.ComparableMoves
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.FreePairComparison
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.FreeSetupExists
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.FreeStepModel

/-!
# Free steps of comparable diagrams

A free stabilisation of a comparable diagram is comparable.  When a free pair placed for a good
path has, at some parameter, a good path with the coefficients of a free stabilisation, the minus
complex of every free stabilisation is quasi-isomorphic to that of the diagram along the inclusion
of the variables, up to shifts (Manolescu, Ozsváth and Sarkar, Proposition 2.3).

## Main definitions

* `FloerAnalysis.Link.FreeSetup.HasPairCounts`: some small pair has the four kinds of coefficients.

## Main results

* `FloerAnalysis.Link.ComparisonInputs.filteredQuasiIsomorphicAlong_of_isFreeStep`: free steps.
-/

open Set HeegaardFloer MvPolynomial

noncomputable section

namespace FloerAnalysis.Link

open LinkPointed (IsComparable IsGood)

variable {k r : ℕ} {P : LinkPointed k} {A : AnalyticData P.D} {J : P.Path} {j₀ : Fin k}

/-- Some good path of the diagram with a small pair at the place has the coefficients of a free
stabilisation of the complex of the path: out of the generators over `θ` the old ones, and out of
the others, between equal gradings, the old constants and the new variable linearly only to the
partner. -/
def FreeSetup.HasPairCounts (S : FreeSetup P A J j₀) (comp : Fin k → Fin r) : Prop :=
  ∃ (τ l : ℝ) (hs : IsFreeScale τ l)
    (B : AnalyticData (freePointed P j₀ S.target S.disjoint hs).D)
    (K : (freePointed P j₀ S.target S.disjoint hs).Path),
    0 < τ ∧ IsGood (freePointed P j₀ S.target S.disjoint hs) B K ∧
    (∀ x, (freePointed P j₀ S.target S.disjoint hs).differential K
      (Finsupp.single (freeGenerators S.target S.disjoint hs (x, true)) 1) =
        freeInclusion (freeGenerators S.target S.disjoint hs)
          (P.differential J (Finsupp.single x 1))) ∧
    ∀ M L, P.IsRelativeGrading comp M L → ∀ x y, L x = L y →
      coeff 0 ((freePointed P j₀ S.target S.disjoint hs).differential K
        (Finsupp.single (freeGenerators S.target S.disjoint hs (x, false)) 1)
          (freeGenerators S.target S.disjoint hs (y, false))) =
        coeff 0 (P.differential J (Finsupp.single x 1) y) ∧
      coeff (Finsupp.single (Fin.last k) 1) ((freePointed P j₀ S.target S.disjoint hs).differential K
        (Finsupp.single (freeGenerators S.target S.disjoint hs (x, false)) 1)
          (freeGenerators S.target S.disjoint hs (y, true))) =
        Finsupp.single x (1 : ZMod 2) y

namespace ComparisonInputs

variable {W : ∀ k : ℕ, LinkPointed k → Prop} {comp : Fin k → Fin r} {Q : LinkPointed (k + 1)}
  {i : Fin k} (I : ComparisonInputs r W)
include I

/-- **Free steps**: the complexes of a comparable diagram and of a free stabilisation at all good
paths compare along the inclusion of the variables, given the counts of a small pair. -/
theorem filteredQuasiIsomorphicAlong_of_isFreeStep (hP : P.IsComparable comp ∧ W k P)
    (hQ : P.IsFreeStep i Q) (hWQ : W (k + 1) Q)
    (hcount : ∀ (B : AnalyticData P.D) (J₀ : P.Path) (S : FreeSetup P B J₀ i),
      S.HasPairCounts comp)
    (A : AnalyticData P.D) (A' : AnalyticData Q.D) (J : P.Path) (J' : Q.Path)
    (hJ : IsGood P A J) (hJ' : IsGood Q A' J') (M : P.D.Generator → ℤ)
    (L : P.D.Generator → Fin r → ℚ) (hML : P.IsRelativeGrading comp M L)
    (M' : Q.D.Generator → ℤ) (L' : Q.D.Generator → Fin r → ℚ)
    (hML' : Q.IsRelativeGrading (Fin.snoc comp (comp i)) M' L') :
    ∃ (a : ℤ) (b : Fin r → ℚ), Grid.FilteredQuasiIsomorphicAlong
      (fun j : Fin k => Pi.single (comp j) (1 : ℚ)) id Fin.castSucc (maslovPiece M)
      (alexanderLevel comp L) (P.differential J) (maslovPiece fun x => M' x - a)
      (alexanderLevel (Fin.snoc comp (comp i)) fun x => L' x - b) (Q.differential J') := by
  have hPv := hP.1.isValid
  have hzi : ∀ j, j ≠ i → P.z j ≠ P.z i := fun _ hj => hP.1.injective.ne hj
  let C : LinkPointed (k + 1) → Prop := fun R =>
    R.IsComparable (Fin.snoc comp (comp i)) ∧ W (k + 1) R
  have hkeep : ∀ P' Q', C P' → P'.IsMove Q' → Q'.D.IsAdmissible → C Q' :=
    fun _ _ h hm ha => (I.areEquivalentForGoodPaths_of_isMove h ha hm).1
  have hCQ : C Q := ⟨hP.1.of_isFreeStep hQ, hWQ⟩
  obtain ⟨J₀, ⟨S⟩⟩ := exists_freeSetup hPv A i
  obtain ⟨τ, l, hs, B, K, hτ, hK, hT, hF⟩ := hcount A J₀ S
  obtain ⟨-, -, -, -, hCF⟩ := exists_joins_mem C hkeep hPv hzi hQ hCQ S.target S.disjoint
    S.notMem S.source_subset hs hτ
  have hsq := I.square (k + 1) _ _ hCF.1 hCF.2 B K hK
  refine Link.filteredQuasiIsomorphicAlong_of_isFreeStep C (fun _ h => h.1.isValid) hkeep
    (fun _ _ h h' hm => (I.areEquivalentForGoodPaths_of_isMove h h'.1.isAdmissible
      (hm.imp_right Or.inl)).2)
    hPv hzi hQ hCQ S.target S.disjoint S.notMem S.source_subset hs hτ (I.refl hP.1 hP.2)
    ⟨A, J₀, B, K, S.good, hK, fun M₀ L₀ hML₀ => ?_⟩ A A' J J' hJ hJ' M L hML M' L' hML'
  exact filteredQuasiIsomorphicAlong_freePointed S.target S.disjoint hs hτ S.source_subset S.notMem
    hPv hML₀ hK hsq hT (fun x y h => (hF M₀ L₀ hML₀ x y h).1)
    (fun x => by rw [(hF M₀ L₀ hML₀ x x rfl).2, Finsupp.single_eq_same])
    fun x y hne h => by rw [(hF M₀ L₀ hML₀ x y h).2, Finsupp.single_eq_of_ne' hne]

end ComparisonInputs

end FloerAnalysis.Link

end
