/-
Admissible triples of systems on one placed surface are followed by edges.
-/
import Canon.Lemmas.FloerAnalysis.Naturality.Proofs.StageEdges
import Canon.Lemmas.FloerAnalysis.Naturality.Proofs.TripleRecords
import Canon.Lemmas.HeegaardFloer.Invariance.Proofs.StageChain

/-!
# Steps on one surface

Two pairs of systems on the surface of a stage that share one system and are admitted by the
flavour are joined by edges in both directions when the two other systems are equivalent, cross
without triple points and make an admissible triple with the shared one: the triangle step joins
two records, and records of one embedded diagram reach one another.

## Main definitions

* `FloerAnalysis.MOV.Stage.IsSystemPair.Reaches`: vertices over the one pair reach those over the
  other.

## Main results

* `FloerAnalysis.isAdmissibleForPairings_swap`: the two moving families can change places.
* `FloerAnalysis.MOV.Stage.IsOver.isAdmissibleFor`: diagrams over an admitted stage are admitted.
* `FloerAnalysis.HasRecordEdges.reaches_upper`, `FloerAnalysis.HasRecordEdges.reaches_lower`.
-/

open Set Function Topology Canon HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis

/-- A triple with the second and third family exchanged is admissible with the first and third
pairing exchanged. -/
theorem isAdmissibleForPairings_swap {M : Type*} [TopologicalSpace M] {g : ℕ} {S : Set M}
    {A B C : Fin g → Circle → M} {z : M} {c₁ c₂ c₃ : (M → ℤ) → ℤ → Prop} {f : Flavour}
    (h : IsAdmissibleForPairings S A B C z c₁ c₂ c₃ f) :
    IsAdmissibleForPairings S A C B z c₃ c₂ c₁ f := by
  intro P₁ P₂ P₃ hP₁ hP₂ hP₃ hne k₁ k₂ k₃ hk₁ hk₂ hk₃
  have hR : S \ (Manifold3.circleSet A ∪ Manifold3.circleSet B ∪ Manifold3.circleSet C) =
      S \ (Manifold3.circleSet A ∪ Manifold3.circleSet C ∪ Manifold3.circleSet B) := by
    rw [union_right_comm]
  have hsum : ∀ p, P₃ p + P₂ p + P₁ p = P₁ p + P₂ p + P₃ p := fun p => by ring
  obtain ⟨p, hp, hp'⟩ := hne
  obtain ⟨hS, hW⟩ := h P₃ P₂ P₁ hP₃ (isPeriodicDomain_swap hP₂) hP₁
    ⟨p, hR ▸ hp, by rwa [hsum]⟩ k₃ k₂ k₁ hk₃ hk₂ hk₁
  simp only [hsum, hR] at hS hW
  rw [show k₃ + k₂ + k₁ = k₁ + k₂ + k₃ by ring] at hS hW
  exact ⟨hS, hW⟩

namespace MOV.Stage

variable {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass} {A : Stage X.toClosed}

/-- A diagram over a stage lies over it with its genus. -/
theorem IsOver.isDiagramOverStage {D : AnalyticDiagram X.orientation} (h : A.IsOver D) :
    IsDiagramOverStage (M := X.toClosed) D A := by
  have hp := D.isDiagram.isPointed
  have hd : Pairwise fun i j =>
      Disjoint (range (A.map ∘ A.diagram.lower i)) (range (A.map ∘ A.diagram.lower j)) :=
    fun i j hij => by
      simp only [range_comp]
      exact disjoint_image_of_injective A.placed.isEmbedding.injective
        (A.diagram.lower_disjoint hij)
  obtain ⟨τ, -⟩ := exists_equiv_of_circles hd hp.lower_disjoint h.lower_eq
  have hc := Fintype.card_congr τ
  have h2 := A.d_eq_genus_add_one_sub_one
  simp only [Fintype.card_fin] at hc
  refine ⟨by omega, h.lowerBody_eq, h.upperBody_eq, h.lower_eq, h.upper_eq, fun m => ?_⟩
  exact h.basepoint_eq.le (mem_image_of_mem _ (mem_range_self m))

/-- A diagram over an admitted stage is admitted. -/
theorem IsOver.isAdmissibleFor {D : AnalyticDiagram X.orientation} (h : A.IsOver D)
    (hA : A.IsAdmissibleFor X.orientation f s) : D.IsAdmissibleFor f s :=
  (h.isDiagramOverStage.isAdmissibleFor_iff hA.1).2 hA

/-- The stage under an admitted vertex is admitted. -/
theorem IsOver.stage_isAdmissibleFor {n : FloerVertex X f s} (h : A.IsOver n.diagram)
    (hside : IsSide A.side) : A.IsAdmissibleFor X.orientation f s :=
  (h.isDiagramOverStage.isAdmissibleFor_iff hside).1 n.isAdmissible

variable {d : ℕ} {a b c : Fin d → Circle → A.diagram.Surface}

/-- Each vertex over the first pair reaches each vertex over the second. -/
def IsSystemPair.Reaches (f : Flavour) (s : X.SpinClass)
    {a' b' : Fin d → Circle → A.diagram.Surface}
    (g : A.IsSystemPair a b) (g' : A.IsSystemPair a' b') : Prop :=
  ∀ n n' : FloerVertex X f s, g.stage.IsOver n.diagram → g'.stage.IsOver n'.diagram →
    n.IsReachable n'

end MOV.Stage

namespace HasRecordEdges

open MOV HeegaardFloer.CurveFamily

variable {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass} (H : HasRecordEdges X f s)
  {A : Stage X.toClosed} {d : ℕ} {a b c : Fin d → Circle → A.diagram.Surface} {m₀ : Fin A.diagram.k}
include H

/-- **An admissible change of the upper system is followed by edges.** -/
theorem reaches_upper (hside : IsSide A.side) (hw : A.map '' range A.diagram.w = {X.basepoint})
    (g : A.IsSystemPair a b) (g' : A.IsSystemPair a c)
    (hg : g.stage.IsAdmissibleFor X.orientation f s)
    (hg' : g'.stage.IsAdmissibleFor X.orientation f s)
    (hbc : Crosses b c) (h3 : ∀ i j l, range (a i) ∩ range (b j) ∩ range (c l) = ∅)
    (heq : AreEquivalentFamilies (A.diagram.w m₀) b c)
    (heq' : AreEquivalentFamilies (A.diagram.w m₀) c b)
    (htri : IsAdmissibleForPairings (closure A.side ∩ A.sideᶜ)
      (fun i => A.map ∘ a i) (fun i => A.map ∘ b i) (fun i => A.map ∘ c i) X.basepoint
      (fun P k => HasChernPairing X.orientation (closure A.side) A.sideᶜ
        (fun i => A.map ∘ a i) (fun i => A.map ∘ b i) P s k)
      (fun _ k => k = 0)
      (fun P k => HasChernPairing X.orientation (closure A.side) A.sideᶜ
        (fun i => A.map ∘ a i) (fun i => A.map ∘ c i) P s k) f) :
    g.Reaches f s g' ∧ g'.Reaches f s g := by
  obtain rfl := g.card_eq
  have one : ∀ {b c : Fin A.diagram.d → Circle → A.diagram.Surface} (g : A.IsSystemPair a b)
      (g' : A.IsSystemPair a c), g.stage.IsAdmissibleFor X.orientation f s →
      g'.stage.IsAdmissibleFor X.orientation f s → Crosses b c →
      (∀ i j l, range (a i) ∩ range (b j) ∩ range (c l) = ∅) →
      AreEquivalentFamilies (A.diagram.w m₀) b c →
      IsAdmissibleForPairings (closure A.side ∩ A.sideᶜ)
        (fun i => A.map ∘ a i) (fun i => A.map ∘ b i) (fun i => A.map ∘ c i) X.basepoint
        (fun P k => HasChernPairing X.orientation (closure A.side) A.sideᶜ
          (fun i => A.map ∘ a i) (fun i => A.map ∘ b i) P s k)
        (fun _ k => k = 0)
        (fun P k => HasChernPairing X.orientation (closure A.side) A.sideᶜ
          (fun i => A.map ∘ a i) (fun i => A.map ∘ c i) P s k) f →
      g.Reaches f s g' := by
    intro b c g g' hg hg' hbc h3 heq htri n n' hn hn'
    let g₁ : g.stage.IsSystemPair a c :=
      ⟨rfl, g'.lower, g'.upper, g'.crosses, g'.lower_bounds, g'.upper_bounds⟩
    obtain ⟨m, m', hm, hm', hσ, -⟩ := g.stage.exists_triangleStep (f := f) (s := s) hside g₁
      g'.upper g'.crosses hbc h3 (.inl ⟨rfl, rfl⟩) hw m₀
      (fun D hD => hD.isAdmissibleFor hg)
      (fun D hD => Stage.IsOver.isAdmissibleFor (A := g'.stage)
        ⟨hD.1, hD.2, hD.3, hD.4, hD.5⟩ hg') H.paths
    obtain ⟨σ⟩ := hσ rfl rfl heq htri
    exact ((H.same _ n m hn hm).trans (.of_move (.upper m m' σ))).trans
      (H.same g'.stage m' n' ⟨hm'.1, hm'.2, hm'.3, hm'.4, hm'.5⟩ hn')
  exact ⟨one g g' hg hg' hbc h3 heq htri, one g' g hg' hg (crosses_symm hbc)
    (fun i j l => by rw [inter_right_comm]; exact h3 i l j) heq'
    (isAdmissibleForPairings_swap htri)⟩

/-- **An admissible change of the lower system is followed by edges.** -/
theorem reaches_lower (hside : IsSide A.side) (hw : A.map '' range A.diagram.w = {X.basepoint})
    (g : A.IsSystemPair a b) (g' : A.IsSystemPair c b)
    (hg : g.stage.IsAdmissibleFor X.orientation f s)
    (hg' : g'.stage.IsAdmissibleFor X.orientation f s)
    (hac : Crosses a c) (h3 : ∀ i j l, range (a i) ∩ range (b j) ∩ range (c l) = ∅)
    (heq : AreEquivalentFamilies (A.diagram.w m₀) a c)
    (heq' : AreEquivalentFamilies (A.diagram.w m₀) c a)
    (htri : IsAdmissibleForPairings (closure A.side ∩ A.sideᶜ)
      (fun i => A.map ∘ b i) (fun i => A.map ∘ a i) (fun i => A.map ∘ c i) X.basepoint
      (fun P k => HasChernPairing X.orientation (closure A.side) A.sideᶜ
        (fun i => A.map ∘ a i) (fun i => A.map ∘ b i) P s k)
      (fun _ k => k = 0)
      (fun P k => HasChernPairing X.orientation (closure A.side) A.sideᶜ
        (fun i => A.map ∘ c i) (fun i => A.map ∘ b i) P s k) f) :
    g.Reaches f s g' ∧ g'.Reaches f s g := by
  obtain rfl := g.card_eq
  have one : ∀ {a c : Fin A.diagram.d → Circle → A.diagram.Surface} (g : A.IsSystemPair a b)
      (g' : A.IsSystemPair c b), g.stage.IsAdmissibleFor X.orientation f s →
      g'.stage.IsAdmissibleFor X.orientation f s → Crosses a c →
      (∀ i j l, range (a i) ∩ range (b j) ∩ range (c l) = ∅) →
      AreEquivalentFamilies (A.diagram.w m₀) a c →
      IsAdmissibleForPairings (closure A.side ∩ A.sideᶜ)
        (fun i => A.map ∘ b i) (fun i => A.map ∘ a i) (fun i => A.map ∘ c i) X.basepoint
        (fun P k => HasChernPairing X.orientation (closure A.side) A.sideᶜ
          (fun i => A.map ∘ a i) (fun i => A.map ∘ b i) P s k)
        (fun _ k => k = 0)
        (fun P k => HasChernPairing X.orientation (closure A.side) A.sideᶜ
          (fun i => A.map ∘ c i) (fun i => A.map ∘ b i) P s k) f →
      g.Reaches f s g' := by
    intro a c g g' hg hg' hac h3 heq htri n n' hn hn'
    let g₁ : g.stage.IsSystemPair c b :=
      ⟨rfl, g'.lower, g'.upper, g'.crosses, g'.lower_bounds, g'.upper_bounds⟩
    obtain ⟨m, m', hm, hm', -, hσ⟩ := g.stage.exists_triangleStep (f := f) (s := s) hside g₁
      g'.lower hac (crosses_symm g'.crosses) h3 (.inr ⟨rfl, rfl⟩) hw m₀
      (fun D hD => hD.isAdmissibleFor hg)
      (fun D hD => Stage.IsOver.isAdmissibleFor (A := g'.stage)
        ⟨hD.1, hD.2, hD.3, hD.4, hD.5⟩ hg') H.paths
    obtain ⟨σ⟩ := hσ rfl rfl heq
      (isAdmissibleForPairings_reverse htri rfl (fun _ _ h => h) (fun _ _ h => h)
        fun _ _ h => h)
    exact ((H.same _ n m hn hm).trans (.of_move (.lower m m' σ))).trans
      (H.same g'.stage m' n' ⟨hm'.1, hm'.2, hm'.3, hm'.4, hm'.5⟩ hn')
  exact ⟨one g g' hg hg' hac h3 heq htri, one g' g hg' hg (crosses_symm hac)
    (fun i j l => by
      rw [inter_comm (range (c i)), inter_assoc, inter_comm (range (c i)), ← inter_assoc,
        inter_comm (range (b j))]
      exact h3 l j i) heq'
    (isAdmissibleForPairings_swap htri)⟩

end HasRecordEdges

end FloerAnalysis

end
