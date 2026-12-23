/-
What the moves of stages need to be followed by edges of the system of a based manifold.
-/
import Canon.Lemmas.FloerAnalysis.Naturality.Proofs.StageVertex

/-!
# Edges along the moves of stages

The moves of stages at the basepoint are followed by edges when generic paths exist, records of
one embedded diagram reach one another, for strongly admissible diagrams bends are followed,
and a vertex of genus zero reaches one of positive genus; isotopies and handleslides are followed
when the first two hold.  The carrying along an isotopy which fixes the basepoint is followed
unconditionally, up to the record.

## Main definitions

* `FloerAnalysis.HasRecordEdges X f s`: the assumptions on records of one diagram.
* `FloerAnalysis.HasStageEdges X f s`: the assumptions on the edges.

## Main results

* `FloerAnalysis.exists_basedDiffeomorphism_of_family`: the end of an isotopy fixing the
  basepoint.
* `FloerAnalysis.MOV.Stage.IsOver.push`: the carried vertex is over the carried stage.
* `FloerAnalysis.HasStageEdges.reachable_of_isotopy`: carrying is followed by edges.
-/

open Set Function Topology Canon HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis

open MOV

/-- What is assumed of the records of one embedded diagram. -/
structure HasRecordEdges (X : BasedThreeManifold) (f : Flavour) (s : X.SpinClass) : Prop where
  /-- Every diagram has a generic path. -/
  paths : ∀ D : AnalyticDiagram X.orientation, (GenericPaths D).Nonempty
  /-- Records of one embedded diagram reach one another. -/
  same : ∀ (A : Stage X.toClosed) (n n' : FloerVertex X f s),
    A.IsOver n.diagram → A.IsOver n'.diagram → n.IsReachable n'

/-- The assumptions under which moves of stages are followed by edges. -/
structure HasStageEdges (X : BasedThreeManifold) (f : Flavour) (s : X.SpinClass) : Prop
    extends HasRecordEdges X f s where
  /-- A bend between strongly admissible diagrams is followed in both directions. -/
  bend : ∀ (A B : Stage X.toClosed) (n n' : FloerVertex X f s), A.IsBendStep B →
    A.IsOver n.diagram → B.IsOver n'.diagram → n.diagram.IsAdmissibleFor .minus s →
    n'.diagram.IsAdmissibleFor .minus s → n.IsReachable n' ∧ n'.IsReachable n
  /-- A vertex of genus zero reaches one of positive genus, and back. -/
  raise : ∀ n : FloerVertex X f s, n.diagram.genus = 0 →
    ∃ n' : FloerVertex X f s, 0 < n'.diagram.genus ∧ n.IsReachable n' ∧ n'.IsReachable n

variable {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass}

/-- The end of a smooth isotopy of the manifold which fixes the basepoint is a based
diffeomorphism isotopic to the identity, and carries the structure to itself. -/
theorem exists_basedDiffeomorphism_of_family
    {Ψ : ℝ → X.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ X.carrier}
    (hΨ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × X.carrier => Ψ p.1 p.2)
    (h0 : ∀ x, Ψ 0 x = x) (hw : ∀ t, Ψ t X.basepoint = X.basepoint) :
    ∃ d : BasedDiffeomorphism X X, d.toDiffeomorph = Ψ 1 ∧ d.IsIsotopicToId ∧
      d.PushesForward s s := by
  let G : ℝ → BasedDiffeomorphism X X := fun t =>
    ⟨Ψ t, X.orientation.preserves_of_diffeomorph_family Ψ hΨ (Diffeomorph.ext h0) t, hw t⟩
  have hiso : BasedDiffeomorphism.AreIsotopic (G 0) (G 1) :=
    ⟨G, hΨ, fun _ => rfl, fun _ => rfl⟩
  have h00 : G 0 = BasedDiffeomorphism.id X := BasedDiffeomorphism.ext h0
  exact ⟨G 1, rfl, ⟨G 0, h0, hiso⟩,
    hiso.pushesForward (h00 ▸ BasedDiffeomorphism.pushesForward_id s)⟩

/-- The carried vertex is over the carried stage. -/
theorem MOV.Stage.IsOver.push {A B : Stage X.toClosed} {n : FloerVertex X f s}
    {d : BasedDiffeomorphism X X} (hs : d.PushesForward s s)
    {φ : A.diagram.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ B.diagram.Surface}
    (h : A.IsOver n.diagram) (hφ : A.diagram.IsPointedDiffeomorphism B.diagram φ)
    (hside : d.toDiffeomorph '' A.side = B.side) (hmap : B.map ∘ φ = d.toDiffeomorph ∘ A.map) :
    B.IsOver (n.push d hs).diagram := by
  obtain ⟨-, hl, hu, hw⟩ := hφ
  have hcl : d.toDiffeomorph '' closure A.side = closure B.side := by
    rw [← hside]
    exact d.toDiffeomorph.toHomeomorph.image_closure _
  have hco : d.toDiffeomorph '' A.sideᶜ = B.sideᶜ :=
    (image_compl_eq d.toDiffeomorph.toEquiv.bijective).trans (congrArg compl hside)
  have himg : ∀ {a : Fin (n.diagram.genus + 1 - 1) → Circle → n.diagram.Surface}
      {c : Fin A.diagram.d → Circle → A.diagram.Surface}
      {c' : Fin B.diagram.d → Circle → B.diagram.Surface},
      (range fun i => range (n.diagram.inclusion ∘ a i)) = (range fun i => range (A.map ∘ c i)) →
      (range fun i => range (φ ∘ c i)) = range (range ∘ c') →
      (range fun i => range (d.toDiffeomorph ∘ n.diagram.inclusion ∘ a i)) =
        range fun i => range (B.map ∘ c' i) := by
    intro a c c' ha hc
    have h1 : (fun i => range (B.map ∘ c' i)) = Set.image B.map ∘ (range ∘ c') :=
      funext fun i => range_comp _ _
    have h2 : (fun i => range (d.toDiffeomorph ∘ n.diagram.inclusion ∘ a i)) =
        Set.image d.toDiffeomorph ∘ fun i => range (n.diagram.inclusion ∘ a i) :=
      funext fun i => range_comp _ _
    rw [h1, range_comp, ← hc, h2, range_comp, ha, ← range_comp, ← range_comp]
    refine congrArg range (funext fun i => ?_)
    show d.toDiffeomorph '' range (A.map ∘ c i) = B.map '' range (φ ∘ c i)
    rw [← range_comp, ← range_comp, ← comp_assoc, ← comp_assoc, hmap]
  refine ⟨?_, ?_, himg h.lower_eq hl, himg h.upper_eq hu, ?_⟩
  · show d.toDiffeomorph '' n.diagram.lowerBody = _
    rw [h.lowerBody_eq, hcl]
  · show d.toDiffeomorph '' n.diagram.upperBody = _
    rw [h.upperBody_eq, hco]
  · rw [← hw, ← image_comp, hmap, image_comp, h.basepoint_eq, image_singleton]
    rfl

namespace HasStageEdges

variable (H : HasStageEdges X f s)
include H

/-- **Carrying along an isotopy which fixes the basepoint is followed by edges.** -/
theorem reachable_of_isotopy {A B : Stage X.toClosed} {n n' : FloerVertex X f s}
    {Ψ : ℝ → X.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ X.carrier}
    (hΨ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × X.carrier => Ψ p.1 p.2)
    (h0 : ∀ x, Ψ 0 x = x) (hw : ∀ t, Ψ t X.basepoint = X.basepoint)
    {φ : A.diagram.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ B.diagram.Surface}
    (hφ : A.diagram.IsPointedDiffeomorphism B.diagram φ) (hside : Ψ 1 '' A.side = B.side)
    (hmap : B.map ∘ φ = Ψ 1 ∘ A.map) (hn : A.IsOver n.diagram) (hn' : B.IsOver n'.diagram) :
    n.IsReachable n' ∧ n'.IsReachable n := by
  obtain ⟨d, hd, hiso, hs⟩ := exists_basedDiffeomorphism_of_family (s := s) hΨ h0 hw
  have hB : B.IsOver (n.push d hs).diagram :=
    hn.push hs hφ (by rw [hd]; exact hside) (by rw [hd]; exact hmap)
  obtain ⟨h₁, h₂⟩ := FloerVertex.isReachable_push hiso hs n
  exact ⟨h₁.trans (H.same B _ _ hB hn'), (H.same B _ _ hn' hB).trans h₂⟩

end HasStageEdges

end FloerAnalysis

end
