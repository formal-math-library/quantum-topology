/-
Closed curves made of arcs in two surfaces which change between them at given corners.
-/
import Canon.Lemmas.Port.Topology.CircleMapLoop
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.ContinuousOn

/-!
# Null-homotopic corners

Two maps `f : X → M` and `g : Y → M` with some pairs of points over common points, the corners,
give closed curves in `M`: those made of arcs in the two sources which change only at the corners.
When all of them are null-homotopic, the edge of a Whitney disc at the corners bounds in `M`.
This holds in a simply connected space, and in any space when the corners lie on one sheet of a
simply connected covering for lifts of the two maps.

## Main definitions and results

* `DiscEmbedding.HasNullCorners f g s C`: these curves are null-homotopic.
* `DiscEmbedding.hasNullCorners_of_sheet`: corners on one sheet.
-/

open Set Function

namespace DiscEmbedding

variable {X Y M : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace M]

/-- A closed curve which runs in `f '' s` on the closed part `A` of the circle and in the image
of `g` on the closed part `B`, changing at the pairs of `C`, is null-homotopic. -/
def HasNullCorners (f : X → M) (g : Y → M) (s : Set X) (C : Set (X × Y)) : Prop :=
  ∀ (γ : C(Circle, M)) (A B : Set Circle) (α : Circle → X) (β : Circle → Y),
    IsClosed A → IsClosed B → A ∪ B = univ → ContinuousOn α A → MapsTo α A s →
    ContinuousOn β B → EqOn γ (f ∘ α) A → EqOn γ (g ∘ β) B →
    (∀ θ ∈ A ∩ B, (α θ, β θ) ∈ C) → γ.Nullhomotopic

variable {f : X → M} {g : Y → M} {s : Set X} {C : Set (X × Y)}

/-- Null corners stay null after a change of the sources. -/
theorem HasNullCorners.comp {X' Y' : Type*} [TopologicalSpace X'] [TopologicalSpace Y']
    (h : HasNullCorners f g s C) {σ : X' → X} {τ : Y' → Y} (hσ : Continuous σ) (hτ : Continuous τ)
    {s' : Set X'} (hs : MapsTo σ s' s) {C' : Set (X' × Y')} (hC : MapsTo (Prod.map σ τ) C' C) :
    HasNullCorners (f ∘ σ) (g ∘ τ) s' C' :=
  fun γ A B α β hA hB hAB hα hαs hβ hγA hγB hco =>
    h γ A B (σ ∘ α) (τ ∘ β) hA hB hAB (hσ.comp_continuousOn hα) (hs.comp hαs)
      (hτ.comp_continuousOn hβ) hγA hγB fun θ hθ => hC (hco θ hθ)

/-- **Corners on one sheet of a simply connected covering are null-homotopic**: such a curve
lifts to a closed curve. -/
theorem hasNullCorners_of_sheet {E G : Type*} [TopologicalSpace E] [SimplyConnectedSpace E]
    [Group G] [MulAction G E] {p : E → M} (hp : IsQuotientCoveringMap p G) {fl : X → E}
    {gl : Y → E} (hfl : ContinuousOn fl s) (hgl : Continuous gl) (hf : ∀ x ∈ s, p (fl x) = f x)
    (hg : ∀ y, p (gl y) = g y) {k : G} (hC : ∀ c ∈ C, fl c.1 = k • gl c.2) :
    HasNullCorners f g s C := by
  intro γ A B α β hA hB hAB hα hαs hβ hγA hγB hco
  classical
  set δ : Circle → E := A.piecewise (fl ∘ α) fun θ => k • gl (β θ) with hδ
  have hδA : EqOn δ (fl ∘ α) A := piecewise_eqOn _ _ _
  have hδB : EqOn δ (fun θ => k • gl (β θ)) B := fun θ hθ => by
    by_cases h : θ ∈ A
    · rw [hδA h]
      exact hC _ (hco θ ⟨h, hθ⟩)
    · exact piecewise_eq_of_notMem _ _ _ h
  have hδc : Continuous δ := by
    rw [← continuousOn_univ, ← hAB]
    exact ((hfl.comp hα hαs).congr hδA).union_of_isClosed
      (((hp.continuous_const_smul k).comp hgl).comp_continuousOn hβ |>.congr hδB) hA hB
  have hγ : γ = (⟨p, hp.continuous⟩ : C(E, M)).comp ⟨δ, hδc⟩ := ContinuousMap.ext fun θ => by
    show γ θ = p (δ θ)
    rcases (hAB.symm ▸ mem_univ θ : θ ∈ A ∪ B) with h | h
    · rw [hδA h, hγA h, comp_apply, comp_apply, hf _ (hαs h)]
    · rw [hδB h, hγB h, comp_apply, hp.map_smul, hg]
  exact hγ ▸ (Port.nullhomotopic_of_simplyConnectedSpace _).comp_right _

end DiscEmbedding
