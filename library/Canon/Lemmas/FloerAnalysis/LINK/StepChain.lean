/-
A diagram with one pair on every component models the diagrams it leads to.
-/
import Canon.Lemmas.FloerAnalysis.LINK.ModelChain
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Steps

/-!
# Models along moves and free stabilisations

Let a class `Ok` of numbered diagrams consist of valid ones with good paths, each equivalent to
itself.  If it is kept by moves with admissible ends, which give equivalent complexes, and by free
stabilisations, along which the new complex is quasi-isomorphic to the old one up to shifts, the
complex of a diagram with one pair on every component is a model of that of every diagram to which
it leads through admissible diagrams, for all good paths and all relative gradings, each pair
keeping its number (Manolescu, Ozsváth and Sarkar, Proposition 2.3).

## Main definitions

* `FloerAnalysis.Link.IsAdmissibleStep`: a step to an admissible diagram.

## Main results

* `FloerAnalysis.Link.isModel_of_admissibleSteps`.
-/

open HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Link

/-- A move or a free stabilisation to an admissible diagram.  A move alone need not keep
admissibility, without which the minus complex is not defined. -/
def IsAdmissibleStep {r : ℕ} (x y : OnComponents r) : Prop :=
  IsLinkStep x y ∧ y.2.1.D.IsAdmissible

variable {r : ℕ} (Ok : ∀ k : ℕ, LinkPointed k → (Fin k → Fin r) → Prop)
  (Good : ∀ (k : ℕ) (P : LinkPointed k), AnalyticData P.D → P.Path → Prop)

/-- **Models along a chain.**  A diagram with one pair on every component of the class models
every diagram to which moves and free stabilisations lead from it through admissible diagrams. -/
theorem isModel_of_admissibleSteps (valid : ∀ k P comp, Ok k P comp → P.IsValid comp)
    (good : ∀ k P comp, Ok k P comp → ∃ A J, Good k P A J)
    (refl : ∀ k P comp, Ok k P comp →
      LinkPointed.AreEquivalentForGoodPaths comp (Good k) P P)
    (move : ∀ k (P Q : LinkPointed k) comp, Ok k P comp → P.IsMove Q →
      Q.D.IsAdmissible → Ok k Q comp ∧ LinkPointed.AreEquivalentForGoodPaths comp (Good k) P Q)
    (free : ∀ k (P : LinkPointed k) (i : Fin k) (Q : LinkPointed (k + 1)) comp, Ok k P comp →
      P.IsFreeStep i Q → Ok (k + 1) Q (Fin.snoc comp (comp i)) ∧
        ∀ A A' J J', Good k P A J → Good (k + 1) Q A' J' → ∀ M L,
          P.IsRelativeGrading comp M L → ∀ M' L',
          Q.IsRelativeGrading (Fin.snoc comp (comp i)) M' L' →
          ∃ (a : ℤ) (b : Fin r → ℚ), Grid.FilteredQuasiIsomorphicAlong
            (fun j : Fin k => Pi.single (comp j) (1 : ℚ)) id Fin.castSucc (maslovPiece M)
            (alexanderLevel comp L) (P.differential J) (maslovPiece fun x => M' x - a)
            (alexanderLevel (Fin.snoc comp (comp i)) fun x => L' x - b) (Q.differential J'))
    {P₀ : LinkPointed r} (hP₀ : Ok r P₀ id) {A₀ : AnalyticData P₀.D} {J₀ : P₀.Path}
    (hJ₀ : Good r P₀ A₀ J₀) {M₀ : P₀.D.Generator → ℤ} {L₀ : P₀.D.Generator → Fin r → ℚ}
    (h₀ : P₀.IsRelativeGrading id M₀ L₀) {x : OnComponents r}
    (h : Relation.ReflTransGen IsAdmissibleStep ⟨r, P₀, id⟩ x) :
    Ok x.1 x.2.1 x.2.2 ∧ ∃ u : Fin r → Fin x.1, (∀ i, (u i : ℕ) = i) ∧ ∀ A J, Good x.1 x.2.1 A J → ∀ M L,
      x.2.1.IsRelativeGrading x.2.2 M L →
        IsModel M₀ L₀ (P₀.differential J₀) x.2.2 u M L (x.2.1.differential J) := by
  induction h with
  | refl =>
    refine ⟨hP₀, id, fun _ => rfl, fun A J hJ M L hML => ?_⟩
    have := P₀.D.finite_generator
    obtain ⟨a, b, e⟩ := refl r P₀ id hP₀ A₀ A J₀ J hJ₀ hJ M₀ L₀ h₀ M L hML
    exact (IsModel.refl e.1).of_homotopyEquivalent e
  | @tail y z _ hstep ih =>
    obtain ⟨hy, u, hval, hu⟩ := ih
    obtain ⟨hstep, hadm⟩ := hstep
    cases hstep with
    | @move k P Q comp hmove =>
      obtain ⟨hQ, heq⟩ := move k P Q comp hy hmove hadm
      obtain ⟨B, I, hI⟩ := good k P comp hy
      obtain ⟨M, L, hML⟩ := (valid k P comp hy).gradings
      refine ⟨hQ, u, hval, fun A' J' hJ' M' L' hML' => ?_⟩
      have := P.D.finite_generator
      have := Q.D.finite_generator
      obtain ⟨a, b, e⟩ := heq B A' I J' hI hJ' M L hML M' L' hML'
      exact (hu B I hI M L hML).of_homotopyEquivalent e
    | @free k P i Q comp hfree =>
      obtain ⟨hQ, hal⟩ := free k P i Q comp hy hfree
      obtain ⟨B, I, hI⟩ := good k P comp hy
      obtain ⟨M, L, hML⟩ := (valid k P comp hy).gradings
      refine ⟨hQ, fun j => (u j).castSucc, hval, fun A' J' hJ' M' L' hML' => ?_⟩
      have := P.D.finite_generator
      have := Q.D.finite_generator
      obtain ⟨a, b, e⟩ := hal B A' I J' hI hJ' M L hML M' L' hML'
      obtain ⟨a', b', e'⟩ := refl (k + 1) Q _ hQ A' A' J' J' hJ' hJ' M' L' hML' M' L' hML'
      have hm := hu B I hI M L hML
      refine hm.trans_along (fun j => ?_) e'.1
        (e.comp_renaming u fun j => congrArg (fun t => Pi.single t (1 : ℚ)) (hm.1 j))
      simpa using hm.1 j

end FloerAnalysis.Link
