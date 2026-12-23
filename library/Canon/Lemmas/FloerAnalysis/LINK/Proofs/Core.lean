/-
The minus complex of a diagram of a link is the grid complex, from moves and their comparisons.
-/
import Canon.Lemmas.FloerAnalysis.LINK.FurtherPoints
import Canon.Lemmas.FloerAnalysis.LINK.GradingOfEquivalence
import Canon.Lemmas.FloerAnalysis.LINK.GridColumns
import Canon.Lemmas.FloerAnalysis.LINK.GridEnd
import Canon.Lemmas.FloerAnalysis.LINK.Renumber
import Canon.Lemmas.FloerAnalysis.LINK.StepChain
import Canon.Lemmas.FloerAnalysis.Diag.AnalyticDataExists
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.AdmissibleChains
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.Assembly
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.Continuation
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.DataChange
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.GridDiagram
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.RelativeGradings

/-!
# The comparison on every diagram with one pair on every component

Let a class of numbered diagrams consist of comparable diagrams with vanishing squares at good
paths, kept by moves with admissible ends, which give equivalent complexes, by free stabilisations, which give quasi-isomorphic
ones, and by renumberings.  If from every diagram of a link with one pair on every component, the
basepoints moved inside their regions, moves and free stabilisations lead to the torus diagram of
a presentation, then for every such diagram and every data a generic path has normalised gradings
with which the minus complex is the grid complex (Manolescu, Ozsváth and Sarkar, Theorem 1.1).

## Main results

* `FloerAnalysis.Link.holdsForGenericPath_core_of_steps`.
-/

open Set Metric HeegaardFloer
open _root_.Grid (Diagram)
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Link

open LinkPointed (IsGood)

variable {l : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l}
  (Ok : ∀ k : ℕ, LinkPointed k → (Fin k → Fin l) → Prop)

/-- The end of a chain: the numbered diagram leads to the torus diagram of a presentation, with
the pairs along the columns. -/
def LeadsToPresentation (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l)
    (P : LinkPointed l) : Prop :=
  ∃ (n : ℕ) (hn : n ≠ 0) (G : Diagram n) (start : Fin l → Fin n) (e : G.Component ≃ Fin l)
    (Q : LinkPointed n) (comp : Fin n → Fin l) (σ : Equiv.Perm (Fin n)),
    G.PresentsAt start L ∧ (∀ i, e (G.comp (start i)) = i) ∧
      LeadsTo ⟨l, P, id⟩ ⟨n, Q, comp⟩ ∧ (∀ j, comp (σ.symm j) = e (G.comp (G.O.symm j))) ∧
      (∀ (i : Fin l) (j : Fin n), (j : ℕ) = i → σ j = G.O (start i)) ∧
      (Q.renumber σ).IsMove (gridColumns G hn)

/-- **The comparison from the steps.** -/
theorem holdsForGenericPath_core_of_steps (hl : 1 ≤ l)
    (comparable : ∀ k P comp, Ok k P comp → P.IsComparable comp)
    (square : ∀ k P comp, Ok k P comp → ∀ (A : AnalyticData P.D) (J : P.Path), IsGood P A J →
      P.differential J ∘ₗ P.differential J = 0)
    (move : ∀ k (P Q : LinkPointed k) comp, Ok k P comp → P.IsMove Q →
      Q.D.IsAdmissible → Ok k Q comp ∧ LinkPointed.AreEquivalentForGoodPaths comp IsGood P Q)
    (free : ∀ k (P : LinkPointed k) (i : Fin k) (Q : LinkPointed (k + 1)) comp, Ok k P comp →
      P.IsFreeStep i Q → Ok (k + 1) Q (Fin.snoc comp (comp i)) ∧
        ∀ A A' J J', IsGood P A J → IsGood Q A' J' → ∀ M L',
          P.IsRelativeGrading comp M L' → ∀ M' L'',
          Q.IsRelativeGrading (Fin.snoc comp (comp i)) M' L'' →
          ∃ (a : ℤ) (b : Fin l → ℚ), Grid.FilteredQuasiIsomorphicAlong
            (fun j : Fin k => Pi.single (comp j) (1 : ℚ)) id Fin.castSucc (maslovPiece M)
            (alexanderLevel comp L') (P.differential J) (maslovPiece fun x => M' x - a)
            (alexanderLevel (Fin.snoc comp (comp i)) fun x => L'' x - b) (Q.differential J'))
    (renumber : ∀ k (P : LinkPointed k) comp (σ : Equiv.Perm (Fin k)),
      Ok k P comp → Ok k (P.renumber σ) (comp ∘ σ.symm))
    (leads : ∀ P : LinkPointed l, P.IsDiagramOfLink (Manifold.sphereOrientation 3) L id →
      P.D.IsAdmissible → ∀ (w' : Fin l → P.D.Surface)
        (hw' : ∀ i, w' i ∈
          connectedComponentIn (offCurves (range ∘ P.D.lower) (range ∘ P.D.upper)) (P.w i)),
        ∃ z' : Fin l → P.D.Surface, (∀ i, z' i ∈
          connectedComponentIn (offCurves (range ∘ P.D.lower) (range ∘ P.D.upper)) (P.z i)) ∧
          Ok l ((P.moved w' hw').withZ z') id ∧
          LeadsToPresentation L ((P.moved w' hw').withZ z'))
    {n : ℕ} {G : Diagram n} {start : Fin l → Fin n} (hG : G.PresentsAt start L) :
    ∀ P : LinkPointed l, P.IsDiagramOfLink (Manifold.sphereOrientation 3) L id →
      P.D.IsAdmissible → ∀ A : NearlySymmetricData P.D,
        Disjoint (closure A.nearDiagonal) (torus (range ∘ P.D.lower) ∪ torus (range ∘ P.D.upper)) →
        A.HoldsForGenericPath fun J =>
        ∃ (M : P.D.Generator → ℤ) (A' : P.D.Generator → Fin l → ℚ),
          IsGrading (range ∘ P.D.lower) (range ∘ P.D.upper) P.w P.z J id M A' ∧
          letI := (MvPolynomial.rename start : MvPolynomial (Fin l) (ZMod 2) →ₐ[ZMod 2]
            MvPolynomial (Fin n) (ZMod 2)).toRingHom.toAlgebra
          Grid.FilteredQuasiIsomorphic
            (fun i : Fin l => Pi.single (G.comp (start i)) (1 : ℚ))
            (fun d => (G.maslovPiece (ZMod 2) d).toAddSubgroup)
            (fun s => (G.alexanderFiltration (ZMod 2) s).restrictScalars
              (MvPolynomial (Fin l) (ZMod 2)))
            ((G.gridDifferential (ZMod 2) (fun _ => 1)).restrictScalars
              (MvPolynomial (Fin l) (ZMod 2)))
            (maslovPiece M)
            (fun s => alexanderLevel id A' fun i => s (G.comp (start i)))
            (minusDifferential (range ∘ P.D.lower) (range ∘ P.D.upper) P.w J) := by
  have valid : ∀ k P comp, Ok k P comp → P.IsValid comp := fun k P comp h =>
    (comparable k P comp h).isValid
  have refl : ∀ k (P : LinkPointed k) comp, Ok k P comp →
      LinkPointed.AreEquivalentForGoodPaths comp IsGood P P := fun k P comp h =>
    LinkPointed.areEquivalentForGoodPaths_self_of_square (valid k P comp h) (square k P comp h)
  have good : ∀ k (P : LinkPointed k) comp, Ok k P comp → ∃ A J, IsGood P A J := fun k P _ _ => by
    obtain ⟨A⟩ := Diag.nonempty_analyticData P.D
    exact ⟨A, Grid.exists_of_holdsForGenericPath A.toNearlySymmetricData
      (P.holdsForGenericPath_isGood A)⟩
  refine holdsForGenericPath_core_of_good fun P hP hadm w' hw' A J hJ => ?_
  obtain ⟨z', hz', hOk, n', hn', G', start', e', Q, comp', σ, hG', he', hlead, hcomp', hσ,
    hmove⟩ := leads P hP hadm w' hw'
  set P' := (P.moved w' hw').withZ z' with hP'
  obtain ⟨M₀, L₀, hML₀⟩ := (valid l P' id hOk).gradings
  -- the last move goes to the torus diagram, numbered back; the chain runs through admissible
  -- diagrams
  set Q₁ := (gridColumns G' hn').renumber σ.symm with hQ₁
  have hgrid : Q₁.D.IsAdmissible := Grid.isAdmissible_torusDiagram G'.transpose hn'
  have hcmp := comparable l P' id hOk
  have hsteps : Relation.ReflTransGen IsAdmissibleStep ⟨l, P', id⟩ ⟨n', Q₁, comp'⟩ :=
    LeadsTo.admissibleSteps (y := ⟨n', Q₁, comp'⟩) (hlead.tail (.move hmove.of_renumber))
      hcmp.isBalanced hcmp.injective hcmp.isAdmissible hgrid
  obtain ⟨hQ, u, hu, hmodel⟩ := isModel_of_admissibleSteps Ok (fun _ P => IsGood P) valid good
    refl move free hOk (A₀ := A) (J₀ := J) hJ hML₀ hsteps
  -- the torus diagram of the presentation, with a path that serves the bridge and is good
  obtain ⟨-, B, hB⟩ := exists_data_filteredQuasiIsomorphicAlong_gridPointed hn' G' start' e' he'
  obtain ⟨I, hI⟩ := Grid.exists_of_holdsForGenericPath B.toNearlySymmetricData
    (holdsForGenericPath_and (A := B.toNearlySymmetricData) hB
      ((gridPointed G'.transpose hn').holdsForGenericPath_isGood B))
  obtain ⟨⟨M', L', hML', hbridge⟩, hIgood⟩ := hI
  -- the model along the renumbering
  obtain ⟨C, K, hK⟩ := good n' Q₁ comp' hQ
  obtain ⟨M₁, L₁, hML₁⟩ := (valid n' Q₁ comp' hQ).gradings
  have hm₁ := (hmodel C K hK M₁ L₁ hML₁).renumber_diagram σ
  have hren : comp' ∘ σ.symm = fun j => e' (G'.comp (G'.O.symm j)) := funext hcomp'
  have hback : Q₁.renumber σ = gridColumns G' hn' :=
    LinkPointed.renumber_symm_renumber _ σ
  have heq : LinkPointed.AreEquivalentForGoodPaths (comp' ∘ σ.symm) IsGood (Q₁.renumber σ)
      (gridColumns G' hn') := by
    have h := refl n' _ _ (renumber n' Q₁ comp' σ hQ)
    rw [hback] at h ⊢
    exact h
  have := Q₁.D.finite_generator
  have := (gridPointed G'.transpose hn').D.finite_generator
  obtain ⟨a₂, b₂, e₂⟩ := heq C B K I hK hIgood M₁ L₁
    ((Q₁.isRelativeGrading_renumber_iff σ).2 hML₁) M' L'
    (hren ▸ (isRelativeGrading_gridColumns G' hn' e').2 hML')
  have hm₂ := hm₁.of_homotopyEquivalent e₂
  have hu₂ : σ ∘ u = G'.O ∘ start' := funext fun i => hσ i (u i) (hu i)
  rw [hren, hu₂] at hm₂
  obtain ⟨a, b, h⟩ := hm₂.exists_filteredQuasiIsomorphic_of_presentsAt hG hG' e' he' (a' := 0)
    (b' := 0) (by simpa using hbridge)
  -- the gradings of the diagram
  have := P.D.finite_generator
  obtain ⟨a₀, b₀, e₀⟩ := refl l P' id hOk A A J J hJ hJ M₀ L₀ hML₀ M₀ L₀ hML₀
  have hrel := hML₀.shift a b
  refine ⟨_, _, (P.moved w' hw').isGrading_withZ
    (fun i => hP.z_mem_offCurves i) hz' ?_, h⟩
  exact isGrading_of_filteredQuasiIsomorphic hrel.1 hrel.2 (valid l P' id hOk).z_mem_offCurves
    (isFilteredComplex_shift e₀.1 a b) hG h hl

end FloerAnalysis.Link
