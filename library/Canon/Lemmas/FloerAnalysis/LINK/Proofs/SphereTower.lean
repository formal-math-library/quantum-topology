/-
The class of numbered diagrams over towers on the three-sphere.
-/
import Canon.Lemmas.FloerAnalysis.ISO.DualDiagram
import Canon.Lemmas.FloerAnalysis.LINK.DiagramUnnumbered
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Dual
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.HatNonzero
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.MoveClass
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.SquareOnePair
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.SquareVanishes
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.TriangleInputs
import Canon.Lemmas.FloerAnalysis.LINK.Renumber
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.Parity.SystemInputs

/-!
# Numbered diagrams over towers on the three-sphere

A numbered diagram is over a sphere tower when it, or the diagram with the families interchanged,
is joined by admissible moves to a free tower over a diagram of the three-sphere with one
basepoint or over a pair of circles on the sphere.  The admissible diagrams of links in the
three-sphere are, and moves with admissible ends, free stabilisations, renumberings and the
interchange of the families keep the condition.  On comparable diagrams with it the square of the
minus differential vanishes at all good paths: with one pair by the degeneration parity, with
more by the nonvanishing hat homology (Manolescu, Ozsváth and Sarkar, Sections 2 and 3).

## Main definitions

* `FloerAnalysis.Link.LinkPointed.IsOverSphereTower`: the condition.

## Main results

* `FloerAnalysis.Link.LinkPointed.IsOverSphereTower.of_isDiagramOfLink`, `of_isMove`,
  `of_isFreeStep`, `renumber`, `dual`: where the condition holds.
* `FloerAnalysis.Link.LinkPointed.IsOverSphereTower.differential_comp_self`: the square vanishes.
-/

open Set Function Metric HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Link

variable {D D' : PointedDiagram}

/-- A move is one of the diagrams with the families interchanged. -/
theorem isMove_dual {z : Set D.Surface} {z' : Set D'.Surface} (h : D.IsMove z D' z') :
    (Duality.dual D).IsMove z (Duality.dual D') z' := by
  have stab : ∀ {E E' : PointedDiagram} {y : Set E.Surface} {y' : Set E'.Surface},
      E.IsStabilisation y E' y' → (Duality.dual E).IsStabilisation y (Duality.dual E') y' := by
    rintro E E' y y' ⟨p, a, b, c, f, hp, hc, h1, h2, h3, h4, h5, hl, hu, h7, h8⟩
    exact ⟨p, b, a, c, f, fun h => hp (h.imp_left (Or.imp_left Or.symm)),
      (inter_comm _ _).trans hc, h1, h2.trans (congrArg compl (union_comm _ _)), h3, h4, h5, hu,
      hl, h7, h8⟩
  rcases h with ⟨e, ⟨hd, hl, hu, hw⟩, hz⟩ | ⟨e, hw, hz, hl, hu⟩ | ⟨e, hw, hz, hs⟩ | h | h
  · exact .inl ⟨e, ⟨hd, hu, hl, hw⟩, hz⟩
  · exact .inr (.inl ⟨e, hw, hz, hu, hl⟩)
  · exact .inr (.inr (.inl ⟨e, hw, hz, hs.symm⟩))
  · exact .inr (.inr (.inr (.inl (stab h))))
  · exact .inr (.inr (.inr (.inr (stab h))))

/-- A free stabilisation of the diagram with the families interchanged, in the disc turned by
half a turn, is up to a diffeomorphism the interchanged free stabilisation. -/
theorem exists_freeDisc_dual {Z : Set D.Surface} {p : D.Surface} {ψ : ℂ → D.Surface} {O : Set ℂ}
    (h : BP.IsFreeDisc D Z p ψ O) {e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface}
    (he : h.stabilised.IsPointedDiffeomorphism D' e) :
    ∃ h' : BP.IsFreeDisc (Duality.dual D) Z p (fun z => ψ (-z)) ((fun z : ℂ => -z) ⁻¹' O),
      h'.stabilised.IsPointedDiffeomorphism (Duality.dual D') e := by
  have hneg : ContDiff ℝ ∞ fun z : ℂ => -z := contDiff_neg
  have hball : ∀ z ∈ closedBall (0 : ℂ) 2, -z ∈ closedBall (0 : ℂ) 2 := fun z hz => by
    simpa using hz
  have h' : BP.IsFreeDisc (Duality.dual D) Z p (fun z => ψ (-z)) ((fun z : ℂ => -z) ⁻¹' O) := by
    refine ⟨h.finite, ⟨h.isDisc.isOpen.preimage hneg.continuous,
      h.isDisc.contMDiffOn.comp hneg.contMDiff.contMDiffOn fun _ hz => hz,
      h.isDisc.injOn.comp neg_injective.injOn fun _ hz => hz, fun z hz => ?_⟩,
      fun z hz => h.subset (hball z hz), by simpa using h.centre, disjoint_left.2 ?_⟩
    · refine BP.det_mfderiv_comp_pos (f := fun z : ℂ => -z) (g := ψ)
        (hneg.contMDiff.mdifferentiableAt (by simp)) (h.isDisc.mdifferentiableAt hz) ?_
        (h.isDisc.det_pos _ hz)
      have hd : fderiv ℝ (fun z : ℂ => -z) z = -ContinuousLinearMap.id ℝ ℂ :=
        ((hasFDerivAt_id z).neg).fderiv
      refine lt_of_lt_of_eq ?_ (congrArg ContinuousLinearMap.det
        (mfderiv_eq_fderiv.trans hd : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z : ℂ => -z) z = _)).symm
      show 0 < (-ContinuousLinearMap.id ℝ ℂ).det
      rw [det_eq_im_conj_mul]
      simp
    · rintro _ ⟨z, hz, rfl⟩ hx
      exact h.notMem (hball z hz) (hx.imp_left (Or.imp_left Or.symm))
  obtain ⟨hd, hl, hu, hw⟩ := he
  refine ⟨h', hd, ?_⟩
  have hcirc : ∀ c : ℂ, range (BP.discCircle (fun z => ψ (-z)) c) =
      range (BP.discCircle ψ (-c)) := fun c => by
    rw [BP.range_discCircle, BP.range_discCircle, ← image_image ψ (fun z : ℂ => -z)]
    congr 1
    ext z
    refine ⟨?_, fun hz => ⟨-z, ?_, neg_neg z⟩⟩
    · rintro ⟨y, hy, rfl⟩
      rwa [mem_sphere, dist_neg_neg, ← mem_sphere]
    · rw [mem_sphere] at hz ⊢
      rwa [← dist_neg_neg, neg_neg]
  have himg : ∀ {n : ℕ} (a : Fin n → Circle → D.Surface),
      range (fun i => range (e ∘ a i)) = (e '' ·) '' range (range ∘ a) := fun a => by
    rw [← range_comp]
    exact congrArg range (funext fun i => range_comp e (a i))
  have hupper : range (range ∘ h'.stabilised.lower) = range (range ∘ h.stabilised.upper) := by
    rw [h'.range_lower, h.range_upper, hcirc, neg_neg]
  have hlower : range (range ∘ h'.stabilised.upper) = range (range ∘ h.stabilised.lower) := by
    rw [h'.range_upper, h.range_lower, hcirc]
  refine ⟨(himg h'.stabilised.lower).trans ?_, (himg h'.stabilised.upper).trans ?_, ?_⟩
  · exact (congrArg _ hupper).trans ((himg h.stabilised.upper).symm.trans hu)
  · exact (congrArg _ hlower).trans ((himg h.stabilised.lower).symm.trans hl)
  · rw [h'.range_w, show ψ (-0) = ψ 0 by rw [neg_zero]]
    exact h.range_w ▸ hw

namespace LinkPointed

open INV (IsJoinedToSphereTower)

variable {k r : ℕ} {comp : Fin k → Fin r} {P Q : LinkPointed k}

/-- The diagram or the one with the families interchanged is joined to a free tower over the
three-sphere. -/
def IsOverSphereTower (P : LinkPointed k) : Prop :=
  IsJoinedToSphereTower P.D ∨ IsJoinedToSphereTower P.dual.D

namespace IsOverSphereTower

/-- Admissible diagrams of links in the three-sphere satisfy the condition. -/
theorem of_isDiagramOfLink
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) r}
    (h : P.IsDiagramOfLink (Manifold.sphereOrientation 3) L comp) (hadm : P.D.IsAdmissible) :
    P.IsOverSphereTower :=
  .inl (IsJoinedToSphereTower.of_isDiagramOf h.isDiagramOf hadm)

/-- A move with an admissible end keeps the condition. -/
theorem of_isMove (h : P.IsOverSphereTower) (hmove : P.IsMove Q) (hQ : Q.D.IsAdmissible) :
    Q.IsOverSphereTower :=
  h.imp (fun h => h.of_isMove hmove.isMove hQ)
    fun h => h.of_isMove (isMove_dual hmove.isMove) (Duality.isAdmissible_dual _ hQ)

/-- A free stabilisation keeps the condition. -/
theorem of_isFreeStep {i : Fin k} {Q : LinkPointed (k + 1)} (h : P.IsOverSphereTower)
    (hQ : P.IsFreeStep i Q) : Q.IsOverSphereTower := by
  obtain ⟨ψ, O, hψ, e, he, -⟩ := hQ
  obtain ⟨hψ', he'⟩ := exists_freeDisc_dual hψ he
  exact h.imp (fun h => h.of_isFreeDisc hψ he) fun h => h.of_isFreeDisc hψ' he'

/-- Renumbering keeps the condition. -/
theorem renumber (h : P.IsOverSphereTower) (σ : Equiv.Perm (Fin k)) :
    (P.renumber σ).IsOverSphereTower := h

/-- The interchange of the families keeps the condition. -/
theorem dual (h : P.IsOverSphereTower) : P.dual.IsOverSphereTower := h.symm

/-- **The square vanishes** at every good path of a comparable diagram over a sphere tower. -/
theorem differential_comp_self (I : BP.MoveInputs)
    (hcount : ∀ (D : PointedDiagram) (A : AnalyticData D),
      Manifold3.IsNiceDiagram Set.univ D.lower D.upper (Set.range D.w) →
        A.HoldsForGenericPath (BP.CountsAsNice D))
    (h : P.IsOverSphereTower) (hP : P.IsComparable comp) {A : AnalyticData P.D} {J : P.Path}
    (hJ : IsGood P A J) : P.differential J ∘ₗ P.differential J = 0 := by
  rcases (show k = 1 ∨ 2 ≤ k by
      have := DomainDetermines.one_le_k P.D
      have := P.k_eq
      omega) with rfl | hk
  · exact hJ.differential_comp_self_of_one MinusParity.systemInputs hP.isValid
  have square : ∀ {R : LinkPointed k}, R.IsValid comp → IsJoinedToSphereTower R.D →
      ∀ (A : AnalyticData R.D) (J : R.Path), IsGood R A J →
        R.differential J ∘ₗ R.differential J = 0 := fun {R} hR h A J hJ => by
    obtain ⟨J₁, ⟨v, hv, hne⟩, h₁⟩ := INV.exists_and A.toNearlySymmetricData
      (h.holdsForGenericPath_exists_cycle I hcount A) (R.holdsForGenericPath_isGood A)
    exact IsGood.differential_comp_self triangleFredholmInputs triangleEndsInputs hk hR h₁ hv hne
      hJ
  rcases h with h | h
  · exact square hP.isValid h A J hJ
  · exact P.differential_comp_self_of_dual J (square hP.dual.isValid h _ _ hJ.dual)

end IsOverSphereTower

end LinkPointed

end FloerAnalysis.Link

end
