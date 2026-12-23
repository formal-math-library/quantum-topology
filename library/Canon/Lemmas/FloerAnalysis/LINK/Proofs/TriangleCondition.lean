/-
The generic condition under which a quadruple gives equivalent link minus complexes.
-/
import Canon.Lemmas.FloerAnalysis.CONT.ComplexStructurePath
import Canon.Lemmas.FloerAnalysis.HS.QuadrupleChoice
import Canon.Lemmas.FloerAnalysis.LINK.Continuation.Relative
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.Continuation
import Canon.Lemmas.FloerAnalysis.LINK.Triangle.Quadruple
import Canon.Lemmas.FloerAnalysis.LINK.TriangleEntries

/-!
# Quadruples whose triangles give equivalences of link minus complexes

The quadruples of handleslides and of short steps are used alike.  Let the pairs `(0, 1)` and
`(0, 2)` be valid, let `θ` be a minus cycle at generic paths with periodic classes of all jumps
that vanish on every component, and let triangles count into the minus complexes.  Then at generic
paths and families the facts of a handleslide and the rank inequality backwards make the minus
complexes of good paths of the two pairs equivalent up to shifts, where their squares vanish.

## Main definitions

* `FloerAnalysis.Link.LinkPointed.HasTriangleEquivalence`: the condition.

## Main results

* `FloerAnalysis.Link.LinkPointed.IsGood.isFilteredComplex`: filtered complexes at good paths.
* `FloerAnalysis.Link.LinkPointed.hasTriangleEquivalence_of_cycle`: the condition of a model.
-/

open Set HeegaardFloer
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FloerAnalysis.Link.LinkPointed

variable {k r : ℕ} {comp : Fin k → Fin r}

/-- At a good path of a valid diagram the minus complex is filtered for every relative grading
once its square vanishes. -/
theorem IsGood.isFilteredComplex {P : LinkPointed k} {A : AnalyticData P.D} {J : P.Path}
    (hJ : IsGood P A J) (hP : P.IsValid comp)
    (hsq : P.differential J ∘ₗ P.differential J = 0) {M : P.D.Generator → ℤ}
    {L : P.D.Generator → Fin r → ℚ} (h : P.IsRelativeGrading comp M L) :
    Grid.IsFilteredComplex (fun i : Fin k => Pi.single (comp i) (1 : ℚ)) (maslovPiece M)
      (alexanderLevel comp L) (P.differential J) :=
  h.isFilteredComplex hP.z_mem_offCurves A hJ.1 (hJ.finite_indexOneDiscs hP) hsq

variable (Q : MultiDiagram 4) [DecidableEq Q.Surface] (w z : Fin k → Q.Surface)
  (hinj : Function.Injective w) (hrange : range w = range Q.w) (comp)

/-- On the quadruple `Q` with data `Δ`, for generic paths and families, the facts of a handleslide
with the generator `θ` and the rank inequality backwards make the minus complexes of the first
two pairs equivalent up to shifts, if the paths are good. -/
def HasTriangleEquivalence (Δ : MultiAnalyticData Q) (θ : Q.Generator 1 2) : Prop :=
  Δ.HoldsForGenericPaths fun J => Δ.HoldsForGenericTriangleFamilies J fun K _ =>
    HS.QuadrupleFacts Q (Finset.univ.image z) J K θ →
      HS.RankLE (Q.pair 0 2 (by decide)) (J 0 2) (Finset.univ.image z)
        (Q.pair 0 1 (by decide)) (J 0 1) (Finset.univ.image z) →
      IsGood (ofPair Q w z hinj hrange 0 1 (by decide)) (Δ.pairData 0 1 (by decide)) (J 0 1) →
      IsGood (ofPair Q w z hinj hrange 0 2 (by decide)) (Δ.pairData 0 2 (by decide)) (J 0 2) →
        AreRelativelyEquivalent comp (ofPair Q w z hinj hrange 0 1 (by decide)) (J 0 1)
          (ofPair Q w z hinj hrange 0 2 (by decide)) (J 0 2)

variable {Q w z hinj hrange comp}

/-- **The condition of a model.**  On a quadruple with valid pairs `(0, 1)` and `(0, 2)` whose
generator `θ` has periodic classes of all jumps that vanish on every component and is a minus
cycle at generic paths, the triangles that count into the minus complexes at some points give the
equivalences at good paths with vanishing squares. -/
theorem hasTriangleEquivalence_of_cycle {l : ℕ} {W : Fin l → Q.Surface} {θ : Q.Generator 1 2}
    (h₁ : (ofPair Q w z hinj hrange 0 1 (by decide)).IsValid comp)
    (h₂ : (ofPair Q w z hinj hrange 0 2 (by decide)).IsValid comp)
    (hz : ∀ a i c, z a ∉ range (Q.curve i c)) (hjumps : HS.HasPrescribedJumps Q θ)
    (hper : ∀ (π : WhitneyClass (torus (range ∘ Q.curve 1)) (torus (range ∘ Q.curve 2)) θ.1 θ.1)
      (g : Q.Surface → ℤ), IsDomain (range ∘ Q.curve 1) (range ∘ Q.curve 2) π g →
      (∀ m, g (Q.w m) = 0) → ∀ j, ∑ i ∈ Finset.univ.filter (fun i => comp i = j), g (z i) = 0)
    (hv : (Q.pair 0 1 (by decide)).VanishesOnPeriodic (Finset.univ.image z))
    (Δ : MultiAnalyticData Q)
    (hcycle : (Δ.pairData 1 2 (by decide)).HoldsForGenericPath fun J =>
      minusDifferential (range ∘ Q.curve 1) (range ∘ Q.curve 2) w J (Finsupp.single θ 1) = 0)
    (hends : Δ.HoldsForGenericPaths fun J => Δ.HoldsForGenericTriangleFamilies J fun K _ =>
      MinusTriangle.Ends (range ∘ Q.curve 0) (range ∘ Q.curve 1) (range ∘ Q.curve 2)
        (J 0 1) (J 1 2) (J 0 2) (K 0 1 2) W)
    (hsq₁ : ∀ J, IsGood (ofPair Q w z hinj hrange 0 1 (by decide)) (Δ.pairData 0 1 (by decide)) J →
      (ofPair Q w z hinj hrange 0 1 (by decide)).differential J ∘ₗ
        (ofPair Q w z hinj hrange 0 1 (by decide)).differential J = 0)
    (hsq₂ : ∀ J, IsGood (ofPair Q w z hinj hrange 0 2 (by decide)) (Δ.pairData 0 2 (by decide)) J →
      (ofPair Q w z hinj hrange 0 2 (by decide)).differential J ∘ₗ
        (ofPair Q w z hinj hrange 0 2 (by decide)).differential J = 0) :
    HasTriangleEquivalence comp Q w z hinj hrange Δ θ := by
  classical
  obtain ⟨S, hS, hends⟩ := hends
  obtain ⟨G, hGδ, hGd, hG⟩ :=
    (Δ.pairData 1 2 (by decide)).toNearlySymmetricData.holdsForGenericPath_isPath_and hcycle
  refine ⟨fun i j J => S i j J ∧ ((i = 1 ∧ j = 2) →
      (Δ.pairData 1 2 (by decide)).IsPath J ∧
        minusDifferential (range ∘ Q.curve 1) (range ∘ Q.curve 2) w J (Finsupp.single θ 1) = 0),
    fun i j h => ?_, fun J hJ => ?_⟩
  · have h12 : (Δ.pairData i j h.ne).HoldsForGenericPath fun J => (i = 1 ∧ j = 2) →
        (Δ.pairData 1 2 (by decide)).IsPath J ∧
          minusDifferential (range ∘ Q.curve 1) (range ∘ Q.curve 2) w J
            (Finsupp.single θ 1) = 0 := by
      by_cases e : i = 1 ∧ j = 2
      · obtain ⟨rfl, rfl⟩ := e
        exact ⟨G, hGδ, hGd, fun J hJ _ => hG J hJ⟩
      · exact HS.holdsForGenericPath_of_forall _ fun J e' => absurd e' e
    obtain ⟨U, hU, hUd, hUP⟩ :=
      (Δ.pairData i j h.ne).toNearlySymmetricData.holdsForGenericPath_forall
        (P := fun b : Bool => cond b (S i j) fun J => (i = 1 ∧ j = 2) →
          (Δ.pairData 1 2 (by decide)).IsPath J ∧
            minusDifferential (range ∘ Q.curve 1) (range ∘ Q.curve 2) w J (Finsupp.single θ 1) = 0)
        (Bool.forall_bool.2 ⟨h12, hS i j h⟩)
    exact ⟨U, hU, hUd, fun J hJ => ⟨hUP J hJ true, hUP J hJ false⟩⟩
  obtain ⟨F, hF, hK⟩ := hends J fun i j h => (hJ i j h).1
  refine ⟨fun i j l K => F i j l K ∧ ∃ T, IsTriangleFamily (range ∘ Q.curve i) (range ∘ Q.curve j)
      (range ∘ Q.curve l) Δ.marked Δ.nearDiagonal Δ.metric (J i j) (J j l) (J i l) T K,
    fun i j l hij hjl T hT => ?_, fun K K' hKF hKF' hf hrev hg₁ hg₂ => ?_⟩
  · obtain ⟨hex, U, hU, hUd, hUP⟩ := hF i j l hij hjl T hT
    exact ⟨hex, U, hU, hUd, fun K hK => ⟨hUP K hK, T, K.2⟩⟩
  obtain ⟨-, T, hfam⟩ := hKF 0 1 2 (by decide) (by decide)
  obtain ⟨hp, hθ⟩ := (hJ 1 2 (by decide)).2 ⟨rfl, rfl⟩
  have he := hK K K' (fun i j l a b => (hKF i j l a b).1) fun i j l a b => (hKF' i j l a b).1
  have hW : ∀ a c, Fin.append w z a ∉ range (Q.curve 0 c) ∧
      Fin.append w z a ∉ range (Q.curve 1 c) ∧ Fin.append w z a ∉ range (Q.curve 2 c) := by
    intro a c
    induction a using Fin.addCases with
    | left a =>
      obtain ⟨m, hm⟩ : w a ∈ range Q.w := hrange ▸ mem_range_self a
      rw [Fin.append_left, ← hm]
      exact ⟨HS.w_notMem_range m 0 c, HS.w_notMem_range m 1 c, HS.w_notMem_range m 2 c⟩
    | right a =>
      rw [Fin.append_right]
      exact ⟨hz a 0 c, hz a 1 c, hz a 2 c⟩
  exact areRelativelyEquivalent_of_validQuadruple h₁ h₂ hz hjumps hper hf hv hrev
    (triangleEnds_of_positive Δ (by decide) (by decide) (by decide) hg₁.1 hp hg₂.1 hfam hW he)
    hθ (fun _ _ h => hg₁.isFilteredComplex h₁ (hsq₁ _ hg₁) h)
    fun _ _ h => hg₂.isFilteredComplex h₂ (hsq₂ _ hg₂) h

end FloerAnalysis.Link.LinkPointed

end
