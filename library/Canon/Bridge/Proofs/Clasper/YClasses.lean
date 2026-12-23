/-
The groups of Y_n-classes of homology spheres in the two parts of the library.
-/
import Canon.Bridge.Proofs.Clasper.CarriedLink
import Canon.Bridge.Proofs.Clasper.HomologySphereGroup
import Canon.Bridge.Proofs.Clasper.Surgery
import Canon.Bridge.Proofs.Manifold.ClosedOriented
import Canon.Lemmas.Clasper.YSurgery
import Canon.Other.Proofs.Lemmas.Manifold.OrientedHomeomorphTrans
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.KirbyTheorem

/-!
# The groups of `Y_n`-classes of homology spheres in the two parts of the library

Given that the `Y_n`-surgeries of the two parts of the library agree, so do `Y_n`-equivalence of connected
manifolds, as homeomorphic closed 3-manifolds are diffeomorphic, and the groups of classes of
homology spheres.

## Main results

* `Clasper.isYSurgery_of_other`: a surgery of the other part of the library is one of this, given claspers
  over star charts.
* `Clasper.yEquivalent_iff_other`: the two equivalences agree on connected manifolds.
* `Clasper.homologySphereYClass_commGroup_of_models`: the classes form a commutative group.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Clasper

variable {n : ℕ} {M N : BordismB.ClosedOrientedManifold 3}

/-- A surgery of degree `n` of the other part of the library is a `Y_n`-surgery, given for its claspers
claspers over star charts whose framed links are carried onto theirs. -/
theorem isYSurgery_of_other
    (hback : ∀ (N : BordismB.ClosedOrientedManifold 3)
      (P : Canon.GraphClasper N.toOther.orientation) (V : Set N.carrier), IsOpen V →
      P.region ⊆ V → P.IsConnected → P.IsAllowable →
      ∃ (G : GraphClasper N.orientation (∅ : Set N.carrier)) (U : Set N.carrier)
        (τ : Fin G.numEdges × Bool → Circle × ℂ → N.carrier)
        (Φ : N.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ N.carrier)
        (e : Fin G.numEdges × Bool ≃ Fin P.numEdges × Bool),
        IsConnected G.carrier ∧ G.IsAllowable ∧ G.numNodes = P.numNodes ∧ U ⊆ V ∧
          G.IsSurgeryTube U (fun i => Canon.solidTorusCover (τ i)) ∧
          (∀ i, range (τ i) ⊆ V) ∧ (∀ x ∉ V, Φ x = x) ∧
          Canon.IsOrientationPreserving N.toOther.orientation N.toOther.orientation Φ ∧
          P.IsCarriedLink Φ e τ)
    (h : Canon.IsYSurgery n M.toOther N.toOther) : IsYSurgery n M N := by
  obtain ⟨P, hc, ha, hn, ρ, hρ, hN⟩ := h
  obtain ⟨G, U, τ, Φ, e, hc', ha', hn', -, hU, -, -, hor, hcar⟩ :=
    hback M P univ isOpen_univ (subset_univ _) hc ha
  exact ⟨G, hc', ha', hn'.trans hn, U, _, hU,
    isTubeSurgery_of_isFramedSurgery ((hcar.isFramedSurgery_iff hor hρ).2 hN)⟩

/-- An orientation-preserving diffeomorphism is an orientation-preserving homeomorphism. -/
theorem areOrientedHomeomorphic_of_diffeomorphic (h : M.orientation.Diffeomorphic N.orientation) :
    Canon.AreOrientedHomeomorphic M.toOther.orientation N.toOther.orientation := by
  obtain ⟨f, hf⟩ := h
  exact ⟨f.toHomeomorph, Canon.isTopologicallyOrientationPreserving_of_mdifferentiable
    (f.mdifferentiable (by simp)) ((M.orientation.preserves_toOther_iff N.orientation f).2 hf)⟩

/-- On connected manifolds `Y_n`-equivalence is that of the other part of the library. -/
theorem yEquivalent_iff_other
    (hforth : ∀ (k : ℕ) (A B : BordismB.ClosedOrientedManifold 3),
      IsYSurgery k A B → Canon.IsYSurgery k A.toOther B.toOther)
    (hrev : ∀ (k : ℕ) (A B : BordismB.ClosedOrientedManifold 3),
      Canon.IsYSurgery k A.toOther B.toOther → IsYSurgery k A B)
    [ConnectedSpace M.carrier] :
    YEquivalent n M N ↔ Canon.IsYEquivalent n M.toOther N.toOther := by
  constructor
  · intro h
    clear ‹ConnectedSpace M.carrier›
    induction h with
    | rel A B hr =>
      exact .rel _ _ (hr.imp (hforth n A B) areOrientedHomeomorphic_of_diffeomorphic)
    | refl A => exact .refl _
    | symm A B _ ih => exact ih.symm
    | trans A B C _ _ ih ih' => exact ih.trans _ _ _ ih'
  · have key : ∀ A B : Canon.ClosedOrientedManifold 3, Canon.IsYEquivalent n A B →
        (ConnectedSpace A.carrier ↔ ConnectedSpace B.carrier) ∧
          (ConnectedSpace A.carrier → YEquivalent n (.ofOther A) (.ofOther B)) := by
      intro A B h
      induction h with
      | rel A B hr =>
        rcases hr with hs | ⟨e, he⟩
        · have h' : IsYSurgery n (.ofOther A) (.ofOther B) := hrev n _ _ hs
          exact ⟨h'.connectedSpace_iff, fun _ => .of_isYSurgery h'⟩
        · refine ⟨⟨fun _ => e.surjective.connectedSpace e.continuous,
            fun _ => e.symm.surjective.connectedSpace e.symm.continuous⟩, fun hA => ?_⟩
          have : ConnectedSpace B.carrier := e.surjective.connectedSpace e.continuous
          obtain ⟨f, hf⟩ := Canon.AreOrientedHomeomorphic.exists_diffeomorph (N := A) (M := B)
            ⟨e, he⟩
          exact .of_diffeomorphic n ⟨f, ((BordismB.ClosedOrientedManifold.ofOther
            A).orientation.preserves_toOther_iff _ f).1 hf⟩
      | refl A => exact ⟨Iff.rfl, fun _ => .refl n _⟩
      | symm A B _ ih => exact ⟨ih.1.symm, fun hB => (ih.2 (ih.1.2 hB)).symm⟩
      | trans A B C _ _ ih ih' =>
        exact ⟨ih.1.trans ih'.1, fun hA => (ih.2 hA).trans (ih'.2 (ih.1.1 hA))⟩
    exact fun h => (key _ _ h).2 ‹_›

/-- Given that the surgeries of the two parts of the library agree, the classes of homology spheres form a
commutative group under connected sum, with the sphere as the unit. -/
theorem homologySphereYClass_commGroup_of_models
    (hforth : ∀ (k : ℕ) (A B : BordismB.ClosedOrientedManifold 3),
      IsYSurgery k A B → Canon.IsYSurgery k A.toOther B.toOther)
    (hrev : ∀ (k : ℕ) (A B : BordismB.ClosedOrientedManifold 3),
      Canon.IsYSurgery k A.toOther B.toOther → IsYSurgery k A B)
    (n : ℕ) (hn : 1 ≤ n) :
    (∀ M N : BordismB.ClosedOrientedManifold 3,
      AlgebraicTopology.HasHomologyOfSphere ℤ 3 M.carrier →
      AlgebraicTopology.HasHomologyOfSphere ℤ 3 N.carrier →
      ∃ P : BordismB.ClosedOrientedManifold 3,
        AlgebraicTopology.HasHomologyOfSphere ℤ 3 P.carrier ∧
          Manifold3.IsConnectedSum M.orientation N.orientation P.orientation) ∧
    ∃ _ : CommGroup (HomologySphereYClass n),
      (∀ (M N P : BordismB.ClosedOrientedManifold 3)
        (hM : AlgebraicTopology.HasHomologyOfSphere ℤ 3 M.carrier)
        (hN : AlgebraicTopology.HasHomologyOfSphere ℤ 3 N.carrier)
        (hP : AlgebraicTopology.HasHomologyOfSphere ℤ 3 P.carrier),
        Manifold3.IsConnectedSum M.orientation N.orientation P.orientation →
        HomologySphereYClass.mk n M hM * HomologySphereYClass.mk n N hN =
          HomologySphereYClass.mk n P hP) ∧
      ∀ (S : BordismB.ClosedOrientedManifold 3)
        (hS : AlgebraicTopology.HasHomologyOfSphere ℤ 3 S.carrier),
        S.orientation.Diffeomorphic (Manifold.sphereOrientation 3) →
        HomologySphereYClass.mk n S hS = 1 :=
  homologySphereYClass_commGroup_of_yEquivalent_iff
    (fun _ _ _ => yEquivalent_iff_other hforth hrev) hn

end Clasper
