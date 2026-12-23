/-
The comparison along a free step from that of a small pair in a coordinate.
-/
import Canon.Lemmas.FloerAnalysis.Diag.AnalyticDataExists
import Canon.Lemmas.FloerAnalysis.Grid.GridComparison
import Canon.Lemmas.FloerAnalysis.INV.Proofs.TowerHomology
import Canon.Lemmas.FloerAnalysis.LINK.FreeValidity
import Canon.Lemmas.FloerAnalysis.LINK.ModelChain
import Canon.Lemmas.FloerAnalysis.LINK.Moves.StepsSymm
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.FreeStepJoins
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.FreeStepValidity
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.GoodPaths

/-!
# The free step

Let the complex of a diagram compare, for one good path, with that of the diagram with a small
pair in a coordinate in the region of the further point of a pair.  The second diagram with its two
new further points exchanged has the same complex, and it is joined to every free step at that
point by an isotopy and a diffeomorphism.  So when the good paths of the diagram and those joined
by these moves give equivalent complexes, the complex of every free step compares with that of the
diagram up to shifts, for all good paths and all relative gradings.

## Main results

* `FloerAnalysis.Link.exists_joins_mem`: the diagrams between the pair and the free step.
* `FloerAnalysis.Link.filteredQuasiIsomorphicAlong_of_isFreeStep`: the comparison.
-/

open Set Metric Function HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Link

open LinkPointed (IsGood AreEquivalentForGoodPaths)

/-- A filtered homotopy equivalence of complexes of diagrams compares them along every renaming
into their variables. -/
theorem filteredQuasiIsomorphicAlong_of_homotopyEquivalent {G G' : Type} [Finite G] [Finite G']
    {k m r : ℕ} {comp : Fin k → Fin r} {w : Fin m → Fin k} {g : Fin m → Fin r → ℚ}
    (hg : ∀ i, Pi.single (comp (w i)) (1 : ℚ) = g i)
    {M : G → ℤ} {A : G → Fin r → ℚ} {M' : G' → ℤ} {A' : G' → Fin r → ℚ}
    {δ : (G →₀ MvPolynomial (Fin k) (ZMod 2)) →ₗ[MvPolynomial (Fin k) (ZMod 2)]
      (G →₀ MvPolynomial (Fin k) (ZMod 2))}
    {δ' : (G' →₀ MvPolynomial (Fin k) (ZMod 2)) →ₗ[MvPolynomial (Fin k) (ZMod 2)]
      (G' →₀ MvPolynomial (Fin k) (ZMod 2))}
    (h : FilteredHomotopyEquivalent (fun i : Fin k => Pi.single (comp i) (1 : ℚ)) (maslovPiece M)
      (alexanderLevel comp A) δ (maslovPiece M') (alexanderLevel comp A') δ') :
    Grid.FilteredQuasiIsomorphicAlong g w w (maslovPiece M) (alexanderLevel comp A) δ
      (maslovPiece M') (alexanderLevel comp A') δ' := by
  obtain ⟨hX, hY, φ, ψ, H, H', f1, -, -, -, f2, g2, u2, v2, hφ, hψ, hH, hH'⟩ := h
  exact (Grid.filteredQuasiIsomorphicAlong_id_iff.2
    (Grid.filteredQuasiIsomorphic_of_homotopyEquiv hX φ ψ H H' f1 f2
      (LinearMap.congr_fun hφ) g2 (LinearMap.congr_fun hψ) u2 v2 (LinearMap.congr_fun hH)
      (LinearMap.congr_fun hH'))).comp_renaming w fun i => hg i

variable {k r : ℕ} {comp : Fin k → Fin r} {P : LinkPointed k} {i : Fin k}
  {Q : LinkPointed (k + 1)} {c : BoundaryCoordinates P.D.Surface 1} {τ l : ℝ}

/-- In a class kept by moves with admissible ends which has a free step, the diagram with the pair
exchanged and one between it and the free step are in the class. -/
theorem exists_joins_mem (C : LinkPointed (k + 1) → Prop)
    (hkeep : ∀ P' Q', C P' → P'.IsMove Q' → Q'.D.IsAdmissible → C Q')
    (hPv : P.IsValid comp) (hzi : ∀ j, j ≠ i → P.z j ≠ P.z i) (hQ : P.IsFreeStep i Q) (hCQ : C Q)
    (hc : (c.coord 0).target = ball 0 4)
    (hdis : Disjoint (c.coord 0).source
      (Manifold3.circleSet P.D.lower ∪ Manifold3.circleSet P.D.upper ∪ range P.D.w))
    (hnot : ∀ j, j ≠ i → P.z j ∉ (c.coord 0).source)
    (hsub : (c.coord 0).source ⊆
      connectedComponentIn (offCurves (range ∘ P.D.lower) (range ∘ P.D.upper)) (P.z i))
    (hs : IsFreeScale τ l) (hτ : 0 < τ) :
    ∃ R : LinkPointed (k + 1), ((freePointed P i hc hdis hs).withZ
        ((freePointed P i hc hdis hs).z ∘ Equiv.swap i.castSucc (Fin.last k))).IsIsotopic R ∧
      R.AreDiffeomorphic Q ∧ C R ∧ C ((freePointed P i hc hdis hs).withZ
        ((freePointed P i hc hdis hs).z ∘ Equiv.swap i.castSucc (Fin.last k))) := by
  obtain ⟨R, hiso, hdiff⟩ := hQ.exists_joins hc hdis hnot hPv.z_mem_offCurves hsub hzi hs hτ
  rw [P.exchangedPoints_eq i hc hdis hs] at hiso
  have hRadm : R.D.IsAdmissible := by
    obtain ⟨e, he, -⟩ := hdiff.symm
    exact INV.isAdmissible_of_areDiffeomorphic (z := ∅) ⟨e, he, rfl⟩
      (hQ.isAdmissible hPv.isAdmissible)
  have hCR : C R := hkeep Q R hCQ (.inl hdiff.symm) hRadm
  exact ⟨R, hiso, hdiff, hCR, hkeep R _ hCR (.inr (.inl hiso.symm))
    (isValid_freePointed hc hdis hs hτ hsub hnot hPv).isAdmissible⟩

/-- **The comparison along a free step**: in a class kept by moves with admissible ends, in which
diffeomorphisms and isotopies give equivalent complexes. -/
theorem filteredQuasiIsomorphicAlong_of_isFreeStep (C : LinkPointed (k + 1) → Prop)
    (hvalid : ∀ P', C P' → P'.IsValid (Fin.snoc comp (comp i)))
    (hkeep : ∀ P' Q', C P' → P'.IsMove Q' → Q'.D.IsAdmissible → C Q')
    (hmove : ∀ P' Q', C P' → C Q' → P'.AreDiffeomorphic Q' ∨ P'.IsIsotopic Q' →
      AreEquivalentForGoodPaths (Fin.snoc comp (comp i)) IsGood P' Q')
    (hPv : P.IsValid comp) (hzi : ∀ j, j ≠ i → P.z j ≠ P.z i) (hQ : P.IsFreeStep i Q) (hCQ : C Q)
    (hc : (c.coord 0).target = ball 0 4)
    (hdis : Disjoint (c.coord 0).source
      (Manifold3.circleSet P.D.lower ∪ Manifold3.circleSet P.D.upper ∪ range P.D.w))
    (hnot : ∀ j, j ≠ i → P.z j ∉ (c.coord 0).source)
    (hsub : (c.coord 0).source ⊆
      connectedComponentIn (offCurves (range ∘ P.D.lower) (range ∘ P.D.upper)) (P.z i))
    (hs : IsFreeScale τ l) (hτ : 0 < τ) (hrefl : AreEquivalentForGoodPaths comp IsGood P P)
    (hpair : ∃ (B : AnalyticData P.D) (I : P.Path) (B' : AnalyticData (freePointed P i hc hdis
        hs).D)
      (I' : (freePointed P i hc hdis hs).Path), IsGood P B I ∧
        IsGood (freePointed P i hc hdis hs) B' I' ∧ ∀ M L, P.IsRelativeGrading comp M L →
        Grid.FilteredQuasiIsomorphicAlong (fun j : Fin k => Pi.single (comp j) (1 : ℚ)) id
          Fin.castSucc (maslovPiece M) (alexanderLevel comp L) (P.differential I)
          (maslovPiece (freeMaslov hc hdis hs M))
          (alexanderLevel (Fin.snoc comp (comp i)) (freeAlexander hc hdis hs comp i L))
          ((freePointed P i hc hdis hs).differential I'))
    (A : AnalyticData P.D) (A' : AnalyticData Q.D) (J : P.Path) (J' : Q.Path)
    (hJ : IsGood P A J) (hJ' : IsGood Q A' J') (M : P.D.Generator → ℤ)
    (L : P.D.Generator → Fin r → ℚ) (hML : P.IsRelativeGrading comp M L)
    (M' : Q.D.Generator → ℤ) (L' : Q.D.Generator → Fin r → ℚ)
    (hML' : Q.IsRelativeGrading (Fin.snoc comp (comp i)) M' L') :
    ∃ (a : ℤ) (b : Fin r → ℚ), Grid.FilteredQuasiIsomorphicAlong
      (fun j : Fin k => Pi.single (comp j) (1 : ℚ)) id Fin.castSucc (maslovPiece M)
      (alexanderLevel comp L) (P.differential J) (maslovPiece fun x => M' x - a)
      (alexanderLevel (Fin.snoc comp (comp i)) fun x => L' x - b) (Q.differential J') := by
  set comp' : Fin (k + 1) → Fin r := Fin.snoc comp (comp i) with hcomp'
  set F := freePointed P i hc hdis hs
  obtain ⟨B, I, B', I', hI, hI', halong⟩ := hpair
  set π : Equiv.Perm (Fin (k + 1)) := Equiv.swap i.castSucc (Fin.last k)
  have hπ : ∀ j, comp' (π j) = comp' j := fun j => by
    simp only [π, Equiv.swap_apply_def]
    split_ifs with h1 h2 <;> simp [comp', *]
  -- the moves from the free step
  obtain ⟨R, hiso, hdiff, hCR, hCF⟩ :=
    exists_joins_mem C hkeep hPv hzi hQ hCQ hc hdis hnot hsub hs hτ
  set F' := F.withZ (F.z ∘ π)
  obtain ⟨K⟩ := Diag.nonempty_analyticData R.D
  obtain ⟨K', hK'⟩ := FloerAnalysis.Grid.exists_of_holdsForGenericPath K.toNearlySymmetricData
    (R.holdsForGenericPath_isGood K)
  have hFQ := (hmove F' R hCF hCR (Or.inr hiso) B' K I' K' hI' hK').trans
    (hmove R Q hCR hCQ (Or.inl hdiff) K A' K' J' hK' hJ') (hvalid R hCR).gradings
  -- the three comparisons
  have := P.D.finite_generator
  have := Q.D.finite_generator
  have := F'.D.finite_generator
  obtain ⟨a₁, b₁, e₁⟩ := hrefl A B J I hJ hI M L hML M L hML
  have hML₁ := (F.isRelativeGrading_withZ_comp π hπ).2
    (isRelativeGrading_free hc hdis hs hτ hsub hnot hPv.z_mem_offCurves hML)
  obtain ⟨a₂, b₂, e₂⟩ := hFQ _ _ hML₁ M' L' hML'
  have h₂ := filteredQuasiIsomorphicAlong_shift (halong M L hML) a₁ b₁
  have h₁ : Grid.FilteredQuasiIsomorphicAlong (fun j : Fin k => Pi.single (comp j) (1 : ℚ)) id id
      (maslovPiece M) (alexanderLevel comp L) (P.differential J)
      (maslovPiece fun x => M x - a₁) (alexanderLevel comp fun x => L x - b₁) (P.differential I) :=
    filteredQuasiIsomorphicAlong_of_homotopyEquivalent (fun _ => rfl) e₁
  have h₃ := filteredQuasiIsomorphicAlong_shift
    (filteredQuasiIsomorphicAlong_of_homotopyEquivalent (w := Fin.castSucc)
      (g := fun j : Fin k => Pi.single (comp j) (1 : ℚ)) (fun j => by simp [comp']) e₂) a₁ b₁
  refine ⟨a₂ + a₁, b₂ + b₁, ?_⟩
  rw [show (fun x => M' x - (a₂ + a₁)) = fun x => M' x - a₂ - a₁ from funext fun x => by ring,
    show (fun x => L' x - (b₂ + b₁)) = fun x => L' x - b₂ - b₁ from funext fun x => by abel]
  exact Grid.FilteredQuasiIsomorphicAlong.trans
    (g' := fun j : Fin (k + 1) => Pi.single (comp' j) 1) (fun j => by simp [comp'])
    (isFilteredComplex_shift e₂.1 a₁ b₁)
    (Grid.FilteredQuasiIsomorphicAlong.trans (g' := fun j : Fin k => Pi.single (comp j) 1)
      (fun _ => rfl) e₁.2.1 h₁ h₂) h₃

end FloerAnalysis.Link

end
