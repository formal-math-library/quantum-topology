import Canon.Bridge.Proofs.Virtual.GaussMovesBack
import Canon.Bridge.Proofs.Virtual.LinkClass
import Canon.Bridge.Proofs.Virtual.StableMoves
import Canon.Bridge.Proofs.Virtual.SurfaceLinkGauss
import Canon.Bridge.Proofs.Virtual.SurfaceLinkIsotopy
import Canon.Other.Proofs.Knot.Virtual.StableEquivalence.Proofs
import Canon.Other.Proofs.Lemmas.Knot.GaussMoves

/-!
# Stable classes of links in thickened surfaces in the two parts of the library

Stable equivalence of oriented links and of their models agree, and virtual links are the classes
of links in thickened surfaces under it.

* `Virtual.SurfaceLink.orientedStablyEquivalent_iff_isStablyEquivalent`
* `Virtual.exists_classMap`: the bijection from stable classes to virtual links.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Virtual

namespace SurfaceLink

variable {P Q : SurfaceLink} {L M : Canon.LinkInThickenedSurface}

/-- Product isomorphic links are stably equivalent. -/
theorem IsProductIsomorphic.orientedStablyEquivalent (h : P.IsProductIsomorphic Q) :
    P.OrientedStablyEquivalent Q :=
  .rel _ _ (Or.inr (Or.inl h))

/-- Links with isomorphic models are stably equivalent. -/
theorem orientedStablyEquivalent_of_isIsomorphic (hP : P.IsModelledBy L) (hQ : Q.IsModelledBy M)
    (h : L.IsIsomorphic M) : P.OrientedStablyEquivalent Q := by
  obtain ⟨M₀, hM₀, hP'⟩ := hP.exists_of_isIsomorphic h
  obtain ⟨Q', hQQ', hQ'⟩ := hQ.exists_isIsotopic_models hM₀
  exact .trans _ _ _ (hP'.isProductIsomorphic hQ').orientedStablyEquivalent
    (.symm _ _ (.rel _ _ (Or.inl hQQ')))

/-- Stable equivalence of links is that of their models. -/
theorem orientedStablyEquivalent_iff_isStablyEquivalent (hP : P.IsModelledBy L)
    (hQ : Q.IsModelledBy M) : P.OrientedStablyEquivalent Q ↔ L.IsStablyEquivalent M := by
  constructor
  · intro h
    induction h generalizing L M with
    | rel A B h =>
      rcases h with h | h | h
      · exact (h.isIsomorphic_models hP hQ).isStablyEquivalent
      · exact (hP.isIsomorphic (h.isModelledBy hQ)).isStablyEquivalent
      · exact .rel _ _ (Or.inr (Or.inr (h.isDestabilisation_models hP hQ)))
    | refl A => exact (hP.isIsomorphic hQ).isStablyEquivalent
    | symm A B _ ih => exact .symm _ _ (ih hQ hP)
    | trans A B C _ _ ih₁ ih₂ =>
      obtain ⟨N, hN⟩ := B.exists_isModelledBy
      exact .trans _ _ _ (ih₁ hP hN) (ih₂ hN hQ)
  · intro h
    induction h generalizing P Q with
    | rel A B h =>
      rcases h with ⟨hS, h⟩ | h | h
      · obtain ⟨S, LA, hA⟩ := A
        obtain ⟨S', LB, hB⟩ := B
        change S = S' at hS
        subst hS
        exact orientedStablyEquivalent_of_isIsomorphic hP hQ
          (Canon.LinkInThickenedSurface.isIsomorphic_replaceLink ⟨S, LA, hA⟩ h)
      · exact orientedStablyEquivalent_of_isIsomorphic hP hQ h
      · obtain ⟨Q', B', hv, hQ', hiso⟩ := exists_isVerticalDestabilisation_of_models hP h
        exact .trans _ _ _ (.rel _ _ (Or.inr (Or.inr hv)))
          (orientedStablyEquivalent_of_isIsomorphic hQ' hQ hiso)
    | refl A => exact (hP.isProductIsomorphic hQ).orientedStablyEquivalent
    | symm A B _ ih => exact .symm _ _ (ih hQ hP)
    | trans A B C _ _ ih₁ ih₂ =>
      obtain ⟨R, hR⟩ := exists_models B
      exact .trans _ _ _ (ih₁ hP hR) (ih₂ hR hQ)

/-- Stably equivalent links have virtually equivalent Gauss diagrams, in successor form. -/
theorem OrientedStablyEquivalent.toSuccessor_equiv (h : P.OrientedStablyEquivalent Q)
    {G : GaussDiagramB P.n} {H : GaussDiagramB Q.n} (hG : P.HasGaussDiagram G)
    (hH : Q.HasGaussDiagram H) : G.toSuccessor.IsVirtuallyEquivalent H.toSuccessor := by
  obtain ⟨L, hL⟩ := P.exists_isModelledBy
  obtain ⟨M, hM⟩ := Q.exists_isModelledBy
  exact ((orientedStablyEquivalent_iff_isStablyEquivalent hL hM).1 h).isVirtuallyEquivalent
    (.refl _) (.refl _) (hL.isGaussDiagramOf hG) (hM.isGaussDiagramOf hH)

end SurfaceLink

/-- Diagrams with virtually equivalent successor forms have one class, with the number of
circles. -/
theorem sigma_linkClass_eq {n m : ℕ} {G : GaussDiagramB n} {H : GaussDiagramB m}
    (h : G.toSuccessor.IsVirtuallyEquivalent H.toSuccessor) :
    (⟨n, linkClass G⟩ : Σ n, VirtualLink n) = ⟨m, linkClass H⟩ := by
  have hnm : n = m := by
    rw [← G.numCircles_toSuccessor, ← H.numCircles_toSuccessor]
    exact h.numCircles_eq
  subst hnm
  rw [linkClass_eq (V := linkClass H)
    (Relation.EqvGen.symm _ _ (GaussDiagramB.virtualEquiv_of_toSuccessor h) :
      G ∈ (linkClass H).diagrams)]

/-- The bijection from stable classes of links in thickened surfaces to virtual links. -/
theorem exists_classMap :
    ∃ Φ : Quot SurfaceLink.OrientedStablyEquivalent → (Σ n : ℕ, VirtualLink n),
      (∀ (P : SurfaceLink) (G : GaussDiagramB P.n), P.HasGaussDiagram G →
          ∃ L : VirtualLink P.n, Φ (Quot.mk _ P) = ⟨P.n, L⟩ ∧ G ∈ L.diagrams) ∧
        Function.Bijective Φ := by
  choose P' G hiso hG using SurfaceLink.exists_isIsotopic_hasGaussDiagram
  let φ : SurfaceLink → Σ n : ℕ, VirtualLink n := fun P => ⟨(P' P).n, linkClass (G P)⟩
  have hstab : ∀ P : SurfaceLink, P.OrientedStablyEquivalent (P' P) := fun P =>
    .rel _ _ (Or.inl (hiso P))
  have hφ : ∀ P Q : SurfaceLink, P.OrientedStablyEquivalent Q → φ P = φ Q := fun P Q h =>
    sigma_linkClass_eq (SurfaceLink.OrientedStablyEquivalent.toSuccessor_equiv
      (.trans _ _ _ (.symm _ _ (hstab P)) (.trans _ _ _ h (hstab Q))) (hG P) (hG Q))
  have hval : ∀ P (H : GaussDiagramB P.n), P.HasGaussDiagram H → φ P = ⟨P.n, linkClass H⟩ :=
    fun P H hH => sigma_linkClass_eq
      (SurfaceLink.OrientedStablyEquivalent.toSuccessor_equiv (.symm _ _ (hstab P)) (hG P) hH)
  refine ⟨Quot.lift φ hφ, fun P H hH => ⟨linkClass H, hval P H hH, .refl H⟩, ?_, ?_⟩
  · intro a b hab
    induction a using Quot.ind with | _ P => ?_
    induction b using Quot.ind with | _ Q => ?_
    refine Quot.sound (.trans _ _ _ (hstab P) (.trans _ _ _ ?_ (.symm _ _ (hstab Q))))
    have key : ∀ {n m : ℕ} {A : GaussDiagramB n} {B : GaussDiagramB m},
        (⟨n, linkClass A⟩ : Σ n, VirtualLink n) = ⟨m, linkClass B⟩ →
          A.toSuccessor.IsVirtuallyEquivalent B.toSuccessor := by
      intro n m A B h
      obtain rfl : n = m := congrArg Sigma.fst h
      have e : linkClass A = linkClass B := eq_of_heq (Sigma.mk.inj_iff.1 h).2
      have : B ∈ (linkClass A).diagrams := e ▸ Relation.EqvGen.refl B
      exact GaussDiagramB.VirtualEquiv.toSuccessor this
    obtain ⟨L, hL⟩ := (P' P).exists_isModelledBy
    obtain ⟨M, hM⟩ := (P' Q).exists_isModelledBy
    exact (SurfaceLink.orientedStablyEquivalent_iff_isStablyEquivalent hL hM).2
      (Canon.LinkInThickenedSurface.isStablyEquivalent_of_isVirtuallyEquivalent (key hab)
        (hL.isGaussDiagramOf (hG P)) (hM.isGaussDiagramOf (hG Q)))
  · rintro ⟨n, V⟩
    obtain ⟨A, hA⟩ := V.nonempty
    obtain ⟨L, hL⟩ := A.toSuccessor.exists_linkInThickenedSurface
    obtain ⟨P, hP⟩ := SurfaceLink.exists_models L
    obtain ⟨H, hH⟩ := SurfaceLink.IsRegular.exists_hasGaussDiagram (hP.isRegular_iff.2 hL.1)
    refine ⟨Quot.mk _ P, (hval P H hH).trans ?_⟩
    rw [← linkClass_eq hA]
    exact sigma_linkClass_eq
      ((Canon.SurfaceLink.IsIsotopic.refl L.link).isVirtuallyEquivalent
        (hP.isGaussDiagramOf hH) hL)

end Virtual

end
