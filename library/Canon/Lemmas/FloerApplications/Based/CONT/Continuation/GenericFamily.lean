/-
Lemmas on holomorphic discs for diagrams without a count of circles.
-/
import Canon.Lemmas.FloerApplications.Based.CONT.Continuation.Bounds
import Canon.Lemmas.FloerApplications.Based.CONT.Continuation.MemberRegularityOpen
import Canon.Lemmas.FloerApplications.Based.TR.DiskSpace
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.GenericFamily

/-!
# Generic members of a space of perturbations, for based diagrams

The results of
`Canon.Lemmas.FloerAnalysis.CONT.Continuation.GenericFamily`
that concern the diagram, for a
`FarFloer.Based.BasedDiagram`, whose circles need not be `genus + k - 1` in number.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric HeegaardFloer

noncomputable section

namespace FarFloer.Based.Continuation

open FloerAnalysis
open FloerAnalysis.Continuation

open TR

variable {D : BasedDiagram} {m : ℕ}

variable (J : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
  (Y : Fin m → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
  (h : ℕ → ℝ × ℝ → ℝ)

/-- The linearised equation of every member at every section of a disc is Fredholm. -/
def HasFredholmMembers (p : ℝ≥0∞) [Fact (1 ≤ p)] : Prop :=
  ∀ (x y : D.Generator) (c : ℕ → Fin m → ℝ)
    (φ : WhitneyClass (lowerTorus D) (upperTorus D) x.1 y.1),
    ∀ u ∈ discs (member J Y h c) (lowerTorus D) (upperTorus D) x.1 y.1 φ,
    ∀ Φ Ψ V W ρ R, IsDiscChart (lowerTorus D) (upperTorus D) x.1 y.1 Φ Ψ V W ρ R →
    ∀ ξ : StripSections D.d p, IsSectionOf Φ ρ ξ u →
      (fderiv ℝ (equation (p := p) Φ (member J Y h c)) ξ).IsFredholm

/-- Near every disc of every piece finitely many moved parameters make the singular parameters
null. -/
def HasNullSingularMoves (p : ℝ≥0∞) [Fact (1 ≤ p)] : Prop :=
  ∀ {N : ℕ} (e : SymmetricProductSpace D.Surface D.d → EuclideanSpace ℝ (Fin N))
    (x y : D.Generator) (L : ℝ) (c : ℕ → Fin m → ℝ), 0 < L →
    ∀ u ∈ familyPiece (lowerTorus D) (upperTorus D) e x.1 y.1 L (member J Y h c),
      ∃ Ys : Finset (ℕ × Fin m), ∃ M ∈ 𝓝 u, ∀ {n : ℕ} (ys : Fin n → ℕ × Fin m),
        ↑Ys ⊆ range ys →
        ∀ v ∈ familyPiece (lowerTorus D) (upperTorus D) e x.1 y.1 L (member J Y h c) ∩ M,
          IsNullSingularAt
            (fun c => familyPiece (lowerTorus D) (upperTorus D) e x.1 y.1 L (member J Y h c))
            (fun c u =>
              IsRegularMember p (member J Y h c) (lowerTorus D) (upperTorus D) x.1 y.1 u)
            (movedFamily c ys) v

variable {J Y h} {A : AnalyticData D} {T δ : ℝ} {O : Set (SymmetricProductSpace D.Surface D.d)}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Generic members.**  The parameters at which all non-constant discs of the member, between
any two generators and in any class, are regular are dense. -/
theorem IsPerturbation.dense_regularParameters
    (H : IsPerturbation A.toNearlySymmetricData J T Y δ h O) (hp : 2 < p) (hp' : p ≠ ⊤)
    (hfred : HasFredholmMembers J Y h p) (hnull : HasNullSingularMoves J Y h p) :
    Dense {c : ℕ → Fin m → ℝ | ∀ (x y : D.Generator)
      (φ : WhitneyClass (lowerTorus D) (upperTorus D) x.1 y.1),
      ∀ u ∈ discs (member J Y h c) (lowerTorus D) (upperTorus D) x.1 y.1 φ,
        (∃ z z', u z ≠ u z') →
          IsRegularMember p (member J Y h c) (lowerTorus D) (upperTorus D) x.1 y.1 u} := by
  obtain ⟨N, e, he⟩ := A.exists_isStripTarget
  have := compactSpace_symmetricProduct D
  have := secondCountableTopology_diskMaps D
  have : Finite D.Generator := D.finite_generator
  set P : D.Generator × D.Generator × ℕ → (ℕ → Fin m → ℝ) →
      Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) := fun k c =>
    familyPiece (lowerTorus D) (upperTorus D) e k.1.1 k.2.1.1 (k.2.2 + 1) (member J Y h c)
  set G : D.Generator × D.Generator × ℕ → Set (ℕ → Fin m → ℝ) := fun k => {c | ∀ u ∈ P k c,
    IsRegularMember p (member J Y h c) (lowerTorus D) (upperTorus D) k.1.1 k.2.1.1 u}
  have hcpt : ∀ k, IsSeqCompactFamily (P k) := fun k =>
    H.isSeqCompactFamily_familyPiece he k.1 k.2.1 (by positivity)
  have hG : ∀ k, IsOpen (G k) ∧ Dense (G k) := fun k =>
    ⟨isOpen_setOf_forall_regular (hcpt k)
      (H.isRegularityOpen_familyPiece hp hp' k.1 k.2.1 (hfred k.1 k.2.1) e _),
    dense_setOf_forall_regular (hcpt k) (fun c {n} ys => movedFamily c (n := n) ys)
      (fun c _ ys => movedFamily_zero c ys)
      (fun c _ ys => (continuous_movedFamily c ys).continuousAt)
      fun c u hu => hnull e k.1 k.2.1 _ c (by positivity) u hu⟩
  refine (dense_iInter_of_isOpen (fun k => (hG k).1) fun k => (hG k).2).mono
    fun c hc x y φ u hu hne => ?_
  have hjoin := H.isPathJoining_member c
  obtain ⟨-, hends⟩ := isSmoothUpToBoundary_and_hasExponentialEnds A hjoin (H.isPath_member c) hu
  have hsol := isStripSolution_stripForm A hjoin (H.isPath_member c) hu
  have hsm := hsol.contMDiffOn
  rw [univ_inter] at hsm
  have hne' : ∃ w, u w ≠ x.1 := by
    obtain ⟨z, z', hz⟩ := hne
    by_cases hzx : u z = x.1
    · exact ⟨z', fun h' => hz (hzx.trans h'.symm)⟩
    · exact ⟨z, hzx⟩
  obtain ⟨K, hK, hpiece⟩ :=
    exists_isPieceDisk he.contMDiff he.isClosedEmbedding.injective hsm hends hne'
  obtain ⟨hW, -⟩ := (mem_discs_iff hjoin).1 hu
  exact mem_iInter.1 hc (x, y, ⌈K⌉₊) u ⟨hW, hsol,
    hpiece.mono hK ((Nat.le_ceil K).trans (le_add_of_nonneg_right zero_le_one))⟩

end FarFloer.Based.Continuation
