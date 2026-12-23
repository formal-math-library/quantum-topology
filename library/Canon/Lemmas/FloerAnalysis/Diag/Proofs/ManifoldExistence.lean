/-
Smooth admissible diagrams of three-manifolds.
-/
import Canon.Bridge.Proofs.Heegaard.KnotFlowNice
import Canon.Bridge.Proofs.Heegaard.SmallModel
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.FlowDiagram
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.NiceSmooth

/-!
# Smooth admissible diagrams of three-manifolds

The cores of a flow with one source and one sink, made transverse by an isotopy of the middle
surface, with a point off them, are a smooth diagram; the algorithm of Sarkar and Wang makes it
nice, hence admissible.  The genus is the number of saddles of index one of the flow.

## Main results

* `FloerAnalysis.Diag.exists_smoothDiagram_admissible_of_flow`;
* `FloerAnalysis.Diag.exists_smoothDiagram_admissible`.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Diag

open Canon Canon.Floer.Heegaard Canon.HeegaardFlow Canon.HeegaardFlow.MiddleSurface

attribute [local instance] PointedHeegaardDiagram.topologicalSpace
  PointedHeegaardDiagram.compactSpace PointedHeegaardDiagram.t2Space
  PointedHeegaardDiagram.chartedSpace PointedHeegaardDiagram.isManifold

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- The transverse cores of a flow, with a point off them, are the circles of a pointed diagram
read off from a flow with the same number of saddles. -/
private theorem exists_diagram_of_flow {N : ClosedOrientedManifold 3} [ConnectedSpace N.carrier]
    (F : HeegaardFlow N) :
    ∃ (G : HeegaardFlow N) (m : G.MiddleSurface) (P : PointedHeegaardDiagram)
      (φ : P.surface ≃ₘ⟮𝓡 2, 𝓡 2⟯ m.surface.carrier)
      (eα : Fin (P.genus + P.numBasepoints - 1) ≃ G.zeros 1)
      (eβ : Fin (P.genus + P.numBasepoints - 1) ≃ G.reverse.zeros 1),
      P.genus = (F.zeros 1).card ∧ P.numBasepoints = 1 ∧
      (∀ i, φ '' P.curves.alpha i = m.comingFrom (eα i).1) ∧
      ∀ i, φ '' P.curves.beta i = m.reverse.comingFrom (eβ i).1 := by
  classical
  obtain ⟨H, m, B, B', hcard, ht⟩ : ∃ (H : HeegaardFlow N) (m : H.MiddleSurface)
      (B : m.SaddleBands) (B' : m.reverse.SaddleBands), (H.zeros 1).card = (F.zeros 1).card ∧
        ∀ q q', (B.core q).IsTransverse (B'.core q') := by
    obtain ⟨m₀⟩ := F.nonempty_middleSurface
    obtain ⟨Φ, hΦ, hΦ', h0, -, B, B', ht⟩ :=
      m₀.exists_isotopy_isTransverse_cores finite_empty (fun _ h => h.elim)
    exact ⟨_, _, B, B', by rw [m₀.isotopyFlow_zeros], ht⟩
  let e : Fin (H.zeros 1).card ≃ H.zeros 1 := (H.zeros 1).equivFin.symm
  let e' : Fin (H.zeros 1).card ≃ H.reverse.zeros 1 :=
    (Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans ((congrArg Finset.card
      (H.toLinearZeroFlow.reverse_zeros (show 1 ≤ 3 by omega))).trans m.card_zeros_two))).symm
  let γ : H.zeros 1 ⊕ H.reverse.zeros 1 → ℝ → m.surface.carrier :=
    fun x => x.elim (fun q => (B.core q).toFun) fun q => (B'.core q).toFun
  have hdense : Dense (⋃ x, range (γ x))ᶜ := interior_eq_empty_iff_dense_compl.1 <|
    interior_eq_empty_of_subset_curves (I := 𝓡 2) (γ := γ) (s := fun _ => univ) (by simp)
      (fun x t _ => by
        rcases x with q | q
        exacts [((B.core q).contMDiff_toFun t).of_le (by simp),
          ((B'.core q).contMDiff_toFun t).of_le (by simp)])
      (iUnion_mono fun x => image_univ.ge)
  have := m.connectedSpace
  obtain ⟨w, hw⟩ := hdense.nonempty
  refine ⟨H, m, B.diagram B' e e' (fun i j => ht _ _) w
    (fun i h => hw (mem_iUnion.2 ⟨.inl (e i), (B.range_core (e i)).ge h⟩))
    (fun j h => hw (mem_iUnion.2 ⟨.inr (e' j), (B'.range_core (e' j)).ge h⟩)),
    Diffeomorph.refl (𝓡 2) m.surface.carrier ∞, e, e', hcard, rfl,
    fun i => (image_id _).trans (SaddleBands.diagram_alpha i),
    fun j => (image_id _).trans (SaddleBands.diagram_beta j)⟩

/-- A smooth diagram with `k = 1` basepoints is one with one basepoint. -/
private theorem exists_one {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
    {o : Manifold.Orientation (𝓡 3) M} {g k : ℕ} {oX : Manifold.Orientation (𝓡 2) X}
    {C : X × ℝ → M} {H₁ H₂ : Set M} {a b : Fin (g + k - 1) → Circle → X} {w : Fin k → X}
    (h : IsSmoothDiagram o g k oX C H₁ H₂ a b w)
    (hn : Manifold3.IsNiceDiagram (H₁ ∩ H₂) (fun i => level C ∘ a i) (fun j => level C ∘ b j)
      (range (level C ∘ w)))
    (had : Manifold3.IsAdmissibleDiagram (H₁ ∩ H₂) (fun i => level C ∘ a i)
      (fun j => level C ∘ b j) (range (level C ∘ w))) (hk : k = 1) :
    ∃ (a' b' : Fin (g + 1 - 1) → Circle → X) (x : X),
      IsSmoothDiagram o g 1 oX C H₁ H₂ a' b' ![x] ∧
      Manifold3.IsNiceDiagram (H₁ ∩ H₂) (fun i => level C ∘ a' i) (fun j => level C ∘ b' j)
        (range (level C ∘ ![x])) ∧
      Manifold3.IsAdmissibleDiagram (H₁ ∩ H₂) (fun i => level C ∘ a' i) (fun j => level C ∘ b' j)
        (range (level C ∘ ![x])) := by
  subst hk
  have hw : (![w 0] : Fin 1 → X) = w := funext fun j => by fin_cases j; rfl
  exact ⟨a, b, w 0, by rw [hw]; exact h, by rw [hw]; exact hn, by rw [hw]; exact had⟩

/-- A flow with one source and one sink gives a smooth diagram with one basepoint which is nice and
admissible, of genus the number of saddles of index one of the flow. -/
theorem exists_smoothDiagram_admissible_of_flow (o : Manifold.Orientation (𝓡 3) M)
    {N : ClosedOrientedManifold 3} [ConnectedSpace N.carrier] (Φ : N.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M)
    (F : HeegaardFlow N) :
    ∃ (g : ℕ) (X : Type) (_ : TopologicalSpace X)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) X) (_ : IsManifold (𝓡 2) ∞ X)
      (_ : CompactSpace X) (_ : T2Space X) (_ : ConnectedSpace X)
      (oX : Manifold.Orientation (𝓡 2) X) (C : X × ℝ → M) (H₁ H₂ : Set M)
      (a b : Fin (g + 1 - 1) → Circle → X) (w : X),
      g = (F.zeros 1).card ∧ IsSmoothDiagram o g 1 oX C H₁ H₂ a b ![w] ∧
      Manifold3.IsNiceDiagram (H₁ ∩ H₂) (fun i => level C ∘ a i) (fun j => level C ∘ b j)
        (range (level C ∘ ![w])) ∧
      Manifold3.IsAdmissibleDiagram (H₁ ∩ H₂) (fun i => level C ∘ a i) (fun j => level C ∘ b j)
        (range (level C ∘ ![w])) := by
  obtain ⟨G, m, P, φ, eα, eβ, hg, hk, hα, hβ⟩ := exists_diagram_of_flow F
  have := m.connectedSpace
  have : ConnectedSpace P.surface :=
    φ.toHomeomorph.symm.surjective.connectedSpace φ.toHomeomorph.symm.continuous
  obtain ⟨oX, a₀, b₀, h₀, ha₀, hb₀⟩ :=
    exists_isSmoothDiagram_of_middleSurface o Φ m P φ eα eβ hα hβ
  obtain ⟨a₁, b₁, h₁, -, hn, had⟩ := exists_isSmoothDiagram_nice P h₀ ha₀ hb₀
  obtain ⟨a, b, x, h⟩ := exists_one h₁ hn had hk
  exact ⟨P.genus, P.surface, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, oX, _, _, _, a, b, x, hg, h⟩

/-- Every closed connected oriented three-manifold has a smooth diagram with one basepoint which is
nice and admissible. -/
theorem exists_smoothDiagram_admissible [CompactSpace M] [ConnectedSpace M]
    (o : Manifold.Orientation (𝓡 3) M) :
    ∃ (g : ℕ) (X : Type) (_ : TopologicalSpace X)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) X) (_ : IsManifold (𝓡 2) ∞ X)
      (_ : CompactSpace X) (_ : T2Space X) (_ : ConnectedSpace X)
      (oX : Manifold.Orientation (𝓡 2) X) (C : X × ℝ → M) (H₁ H₂ : Set M)
      (a b : Fin (g + 1 - 1) → Circle → X) (w : X),
      IsSmoothDiagram o g 1 oX C H₁ H₂ a b ![w] ∧
      Manifold3.IsNiceDiagram (H₁ ∩ H₂) (fun i => level C ∘ a i) (fun j => level C ∘ b j)
        (range (level C ∘ ![w])) ∧
      Manifold3.IsAdmissibleDiagram (H₁ ∩ H₂) (fun i => level C ∘ a i) (fun j => level C ∘ b j)
        (range (level C ∘ ![w])) := by
  obtain ⟨N, ⟨Φ⟩⟩ := Bridge.exists_closedOrientedManifold_diffeomorph o
  have : ConnectedSpace N.carrier :=
    Φ.toHomeomorph.symm.surjective.connectedSpace Φ.toHomeomorph.symm.continuous
  obtain ⟨F⟩ := exists_heegaardFlow N
  obtain ⟨g, X, i1, i2, i3, i4, i5, i6, oX, C, H₁, H₂, a, b, w, -, h⟩ :=
    exists_smoothDiagram_admissible_of_flow o Φ F
  exact ⟨g, X, i1, i2, i3, i4, i5, i6, oX, C, H₁, H₂, a, b, w, h⟩

end FloerAnalysis.Diag

end
