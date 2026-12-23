/-
The hierarchy of a taut sutured piece in the three-sphere.
-/
import Canon.Bridge.Proofs.Sutured.Hierarchy.ProductRim
import Canon.Bridge.Proofs.Sutured.Hierarchy.UnfilledSheet

/-!
# Induction along the hierarchy of a taut piece

A taut piece in the three-sphere with connected edge, a suture and nothing to fill is cut along
good sheets with reaching rims into pieces of the same kind, and the cutting comes to an end at
balls with one suture.  A property of pieces that holds of these balls and passes from the children of a good
sheet to their parent therefore holds of the piece.

## Main results

* `Canon.Sutured.property_of_hierarchy`
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- Stages of a piece with nothing to fill have nothing to fill. -/
theorem IsStage.filled_eq_empty {P₀ P : Piece N} (hP : IsStage P₀ P) (h₀ : P₀.filled = ∅) :
    P.filled = ∅ := by
  induction hP with
  | refl => exact h₀
  | @child P P' φ _ _ _ _ _ _ _ hc ih =>
    obtain ⟨ε, hc⟩ := hc
    refine eq_empty_of_forall_notMem fun x hx => ?_
    obtain ⟨y, -, hy | ⟨-, c, -, -, -, -, hfill, -⟩⟩ :=
      (hc.2.2.2.2 x (P'.filled_subset hx)).1 hx
    · simp [ih] at hy
    · simpa [ih] using hfill 1
  | demote _ hd ih => exact absurd (empty_subset _) (ih ▸ hd.2.2).2

/-- Stages of a piece with a suture have a suture. -/
theorem IsStage.sutures_nonempty {P₀ P : Piece N} (hP : IsStage P₀ P)
    (h₀ : P₀.sutures.Nonempty) : P.sutures.Nonempty := by
  induction hP with
  | refl => exact h₀
  | child _ _ _ _ _ _ hs hc _ => exact hs _ hc
  | demote _ hd ih =>
    unfold Piece.sutures at ih ⊢
    rwa [hd.1, hd.2.1]

/-- A piece with nothing to fill has no cancellation. -/
theorem not_isCancellation_of_filled_eq_empty {P P' : Piece N} (hf : P.filled = ∅) :
    ¬ IsCancellation P P' :=
  fun h => (hf ▸ h.1.2.2).2 (empty_subset _)

/-- A product annulus of a piece with nothing to fill has no rim parallel to a filled suture. -/
theorem IsProductAnnulus.not_forall_isParallelToFilled {P : Piece N} {φ : N → ℂ}
    (h : IsProductAnnulus P φ) (hf : P.filled = ∅) :
    ¬ ∀ x ∈ P.rim φ, P.IsParallelToFilled φ x := fun hpar => by
  obtain ⟨-, -, -, -, -, ⟨x, hx, -⟩, -⟩ := h
  obtain ⟨-, c, -, -, -, -, hfill, -⟩ := hpar x hx
  simpa [hf] using hfill 1

/-- The recursion goes down along a product sheet, oriented with a reaching rim. -/
private theorem property_of_productSheet {P₀ P : Piece SphereThree} {O : Set SphereThree}
    {φ : SphereThree → ℂ} {C : Piece SphereThree → Prop} (hP : IsStage P₀ P) (ht : P.IsTaut)
    (hE : IsConnected P.edge) (hs : P.sutures.Nonempty) (hf : P.filled = ∅) (F : Frame O P)
    (hφ : IsProductSheet P φ)
    (hlow : ∀ P', IsStage P₀ P' → P'.IsTaut →
      (∃ F' : Frame O P', Frame.MeasureLT O F'.measure F.measure) → C P')
    (hcut : ∀ P φ ε, IsStage P₀ P → IsGoodSheet P φ → P.HasReachingRim φ →
      P.IsAdmissibleWidth φ ε → (∀ P', P.IsChildOfWidth φ ε P' → C P') → C P) : C P := by
  have : SimplyConnectedSpace SphereThree := simplyConnectedSpace_sphere (by simp)
  have hN := isOrientableManifold_of_manifoldOrientation (ManifoldOrientation.sphere 3)
  obtain ⟨ψ, hψ, hreach⟩ := hφ.exists_hasReachingRim hN hf hE.isPreconnected hs
  have hne : ¬ IsNullSheet P ψ := by
    rcases hψ.2 with h | h
    exacts [h.2.2.1, h.2.2.1]
  rcases F.exists_lower_or_null
      (G := fun χ => (IsGoodSheet P χ ∧ IsProductSheet P χ) ∧ P.HasReachingRim χ)
      (fun χ χ' h h1 h2 h3 h4 h5 h6 => ⟨⟨h.1.1.swap hN hE.isPreconnected h1 h2 h3 h4 h5 h6,
        h.1.2.swap hN h1 h2 h3 h4 h6⟩, h.2.congr h3⟩)
      (fun χ hχ => hχ.1.1.isCutting ht hE hs) ht hE hs
      (show (IsGoodSheet P ψ ∧ IsProductSheet P ψ) ∧ P.HasReachingRim ψ from
        ⟨⟨⟨hψ.isSheet, hψ.meetsEdge, hψ.1, Piece.hasBandRim_of_filled_eq_empty hf ψ, .inr hψ⟩,
          hψ⟩, hreach⟩) hne with
    hdown | ⟨φ', ε, ⟨⟨hg, hp⟩, hr⟩, hε, h⟩
  · exact hlow P hP ht hdown
  have hc := hg.isCutting ht hE hs
  refine hcut P φ' ε hP hg hr hε fun P' hP' => hlow P'
    (hP.child hg.1 hg.2.1 hg.2.2.1 hg.2.2.2.1 hc.2.2.2.1 hc.2.2.2.2.1 ⟨ε, hP'⟩)
    (hc.2.2.2.1 P' ⟨ε, hP'⟩) ?_
  rcases h with h | ⟨-, hle, -⟩
  · exact h P' hP'
  · obtain ⟨F', hF'⟩ := hle P' hP'
    exact ⟨F', Frame.measureLT_of_classRank hF' (hp.classRank_child hP')⟩

/-- **Hierarchy of a taut piece.** Let `P₀` be a taut piece in the three-sphere with connected
edge, a suture and nothing to fill.  A property of pieces that holds of the balls with one suture
among its stages, and of a stage as soon as it holds of all children of one good sheet of it with
reaching rim for one admissible width, holds of `P₀`. -/
theorem property_of_hierarchy {P₀ : Piece SphereThree} {C : Piece SphereThree → Prop}
    (h₀ : P₀.IsTaut) (hE₀ : IsConnected P₀.edge) (hs₀ : P₀.sutures.Nonempty)
    (hf₀ : P₀.filled = ∅)
    (hcut : ∀ P φ ε, IsStage P₀ P → P.IsTaut → IsGoodSheet P φ → P.HasReachingRim φ →
      P.IsAdmissibleWidth φ ε → (∀ P', P.IsChildOfWidth φ ε P' → C P') → C P)
    (hball : ∀ P, IsStage P₀ P → P.IsTaut →
      Nonempty (P.edge ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) → IsConnected P.sutures →
        C P) :
    C P₀ := by
  have : SimplyConnectedSpace SphereThree := simplyConnectedSpace_sphere (by simp)
  have hN := isOrientableManifold_of_manifoldOrientation (ManifoldOrientation.sphere 3)
  obtain ⟨O, hchain, ⟨F₀⟩⟩ := exists_frame h₀ hE₀ hs₀
  have hwf := Frame.wellFounded_measureLT hchain
  suffices h : ∀ m, ∀ P, IsStage P₀ P → P.IsTaut → ∀ F : Frame O P, F.measure = m → C P from
    h _ P₀ .refl h₀ F₀ rfl
  intro m
  induction m using hwf.induction with
  | _ m ih =>
    rintro P hP ht F rfl
    have hlow : ∀ P', IsStage P₀ P' → P'.IsTaut →
        (∃ F' : Frame O P', Frame.MeasureLT O F'.measure F.measure) → C P' :=
      fun P' hP' ht' ⟨F', hF'⟩ => ih _ hF' P' hP' ht' F' rfl
    have hf := hP.filled_eq_empty hf₀
    have hE := hP.isConnected_edge hE₀
    have hs := hP.sutures_nonempty hs₀
    by_cases hc : HasClassOffFilled P
    swap
    · obtain ⟨he, hconn⟩ :=
        Piece.IsTaut.sphere_of_not_hasClassOffFilled (ManifoldOrientation.sphere 3) ht hs hf hc
      exact hball P hP ht he hconn
    have hns : ¬ IsExcepted P := fun h => h.elim (ht.not_hasFilledSphere hN hE hf hc)
      fun ⟨φ, hφ, hpar⟩ => hφ.not_forall_isParallelToFilled hf hpar
    obtain ⟨φ, hφ, hreach, hne⟩ := Piece.exists_isGoodSheet_of_filled_eq_empty hN ht hE hs hf hc
    have hcut' : ∀ Q φ ε, IsStage P₀ Q → IsGoodSheet Q φ → Q.HasReachingRim φ →
        Q.IsAdmissibleWidth φ ε → (∀ P', Q.IsChildOfWidth φ ε P' → C P') → C Q :=
      fun Q φ ε hQ => hcut Q φ ε hQ (hQ.isTaut h₀)
    rcases F.exists_lower_or_null (G := fun ψ => IsGoodSheet P ψ ∧ P.HasReachingRim ψ)
      (fun ψ ψ' hψ h1 h2 h3 h4 h5 h6 =>
        ⟨hψ.1.swap hN hE.isPreconnected h1 h2 h3 h4 h5 h6, hψ.2.congr h3⟩)
      (fun ψ hψ => hψ.1.isCutting ht hE hs) ht hE hs
      (show IsGoodSheet P φ ∧ P.HasReachingRim φ from ⟨hφ, hreach⟩) hne with
      hdown | ⟨φ', ε, ⟨hg, hr⟩, hε, h⟩
    · exact hlow P hP ht hdown
    have hcutting := hg.isCutting ht hE hs
    rcases h with h | ⟨hne', -, F', hF', hnull⟩
    · exact hcut' P φ' ε hP hg hr hε fun P' hP' => hlow P'
        (hP.child hg.1 hg.2.1 hg.2.2.1 hg.2.2.2.1 hcutting.2.2.2.1 hcutting.2.2.2.2.1 ⟨ε, hP'⟩)
        (hcutting.2.2.2.1 P' ⟨ε, hP'⟩) (h P' hP')
    · rcases hnull.exists_cancellation_or_productSheet hg.1 hg.2.2.2.1 hne' ht hs
        (fun ψ hψ hpar => hψ.not_forall_isParallelToFilled hf hpar) with ⟨P', hcan, -⟩ | ⟨ψ, hψ, -⟩
      · exact absurd hcan (not_isCancellation_of_filled_eq_empty hf)
      · exact property_of_productSheet hP ht hE hs hf F' hψ
          (fun P' hP' ht' hlt => hlow P' hP' ht' (hF' ▸ hlt)) hcut'

end Canon.Sutured
