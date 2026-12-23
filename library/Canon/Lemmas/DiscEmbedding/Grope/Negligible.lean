import Canon.Lemmas.FundamentalGroup.FreeLoop
import Canon.Lemmas.FundamentalGroup.FreeLoopBased
import Mathlib.Topology.Homotopy.Contractible

/-!
# Negligible subsets

A set `C` is negligible in `Y` when removing it makes no loop essential: a free loop of `Y \ C`
which is null-homotopic in `Y` is null-homotopic in `Y \ C`.  For a surface in a four-manifold
this says that its meridians are null-homotopic in its complement.  The stages of a grope are
negligible in the complement of what lies below them.
-/

open Set

namespace DiscEmbedding

variable {M : Type*} [TopologicalSpace M]

/-- The set `C` is negligible in `Y`: loops of `Y \ C` null-homotopic in `Y` are null-homotopic in
`Y \ C`. -/
def IsNegligible (Y C : Set M) : Prop :=
  ∀ γ : C(Circle, ↥(Y \ C)),
    ((ContinuousMap.inclusion (sdiff_subset : Y \ C ⊆ Y)).comp γ).Nullhomotopic → γ.Nullhomotopic

/-- The empty set is negligible. -/
theorem isNegligible_empty (Y : Set M) : IsNegligible Y ∅ := fun γ h => by
  have h' := h.comp_right
    (ContinuousMap.inclusion (show Y ⊆ Y \ ∅ from fun y hy => ⟨hy, notMem_empty y⟩))
  exact h'

/-- A negligible set and one negligible off it are negligible together. -/
theorem IsNegligible.union {Y C C' : Set M} (h : IsNegligible Y C)
    (h' : IsNegligible (Y \ C) C') : IsNegligible Y (C ∪ C') := fun γ hγ => by
  have hsub : Y \ (C ∪ C') ⊆ (Y \ C) \ C' := fun y hy =>
    ⟨⟨hy.1, fun hc => hy.2 (Or.inl hc)⟩, fun hc => hy.2 (Or.inr hc)⟩
  have h1 : ((ContinuousMap.inclusion (sdiff_subset : (Y \ C) \ C' ⊆ Y \ C)).comp
      ((ContinuousMap.inclusion hsub).comp γ)).Nullhomotopic :=
    h _ (by exact hγ)
  have h2 := (h' _ h1).comp_right (ContinuousMap.inclusion
    (show (Y \ C) \ C' ⊆ Y \ (C ∪ C') from fun y hy =>
      ⟨hy.1.1, fun hc => hc.elim hy.1.2 hy.2⟩))
  exact h2

/-- A set is negligible when the inclusion of its complement is injective on fundamental groups. -/
theorem IsNegligible.of_injective {Y C : Set M}
    (h : ∀ y : ↥(Y \ C), Function.Injective
      (FundamentalGroup.map (ContinuousMap.inclusion (sdiff_subset : Y \ C ⊆ Y)) y)) :
    IsNegligible Y C := fun γ hγ => by
  obtain ⟨p, hp⟩ : ∃ p : Path (γ 1) (γ 1), ∀ t : unitInterval,
      γ (Circle.exp (2 * Real.pi * t)) = p t :=
    ⟨{ toFun := fun t => γ (Circle.exp (2 * Real.pi * t))
       continuous_toFun := by fun_prop
       source' := by simp
       target' := by simp [Circle.exp_two_pi] }, fun t => rfl⟩
  have hg := FundamentalGroup.representsLoop_fromPath p γ hp
  refine hg.eq_one_iff_nullhomotopic.1 (h (γ 1) ?_)
  exact ((hg.map _).eq_one_iff_nullhomotopic.2 hγ).trans (map_one _).symm

/-- Removing a negligible set is injective on fundamental groups. -/
theorem IsNegligible.injective_map {Y C : Set M} (h : IsNegligible Y C) (y : ↥(Y \ C)) :
    Function.Injective
      (FundamentalGroup.map (ContinuousMap.inclusion (sdiff_subset : Y \ C ⊆ Y)) y) := by
  rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
  intro g hg
  induction g using Quotient.inductionOn with
  | h p =>
    obtain ⟨ℓ, hℓ⟩ := FundamentalGroup.exists_circleMap p
    have hg' := FundamentalGroup.representsLoop_fromPath p ℓ hℓ
    exact hg'.eq_one_iff_nullhomotopic.2 (h ℓ ((hg'.map _).eq_one_iff_nullhomotopic.1 hg))

end DiscEmbedding
