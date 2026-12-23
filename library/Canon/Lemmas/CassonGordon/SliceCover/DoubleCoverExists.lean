/-
The double covering of the complement of a flat plane and its involution.
-/
import Canon.Lemmas.CassonGordon.SliceCover.BranchedChart
import Canon.Lemmas.Covering.FiniteCoveringManifold
import Canon.Lemmas.Covering.IntegralCover
import Canon.Lemmas.Covering.KernelCovering
import Canon.Lemmas.Covering.SimplyConnectedCover

/-!
# The double covering along a flat plane

In an acyclic four-manifold the complement of a closed flat plane has a connected double
covering; its involution extends to the completion, where it fixes the branch set and nothing
else.

## Main results

* `CassonGordon.exists_doubleCover_compl_range_plane`.
* `CassonGordon.Completion.involution`.
-/

open CategoryTheory AlgebraicTopology Set TopManifold Topology SingularHomology

noncomputable section

namespace CassonGordon

variable {X : Type} [TopologicalSpace X] {f : ℝ × ℝ → X}

/-- The complement of a closed flat plane in an acyclic four-manifold has a connected double
covering, with an involution without fixed points that exchanges the sheets. -/
theorem exists_doubleCover_compl_range_plane [T2Space X] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X]
    (hf : IsClosedEmbedding f) (hflat : ∀ q, HasFlatChartAt 4 2 (range f) (f q))
    (hX : IsAcyclic (ModuleCat.of ℤ ℤ) (univ : Set X)) :
    ∃ (E : Type) (_ : TopologicalSpace E) (p : E → ↥(range f)ᶜ) (T : E ≃ₜ E),
      IsCoveringMap p ∧ Function.Surjective p ∧ (∀ x, Nat.card (p ⁻¹' {x}) = 2) ∧
      PathConnectedSpace E ∧ LocallyPathConnectedSpace E ∧ T2Space E ∧
      (∀ a, p (T a) = p a) ∧ (∀ a, T (T a) = a) ∧ (∀ a, T a ≠ a) ∧
      ∀ a b, p a = p b → b = a ∨ b = T a := by
  have : LocallyPathConnectedSpace X :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 4)) X
  have hU : IsOpen (range f)ᶜ := hf.isClosed_range.isOpen_compl
  have : PathConnectedSpace ↥(range f)ᶜ :=
    isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_compl_range_plane hf hflat hX)
  have : LocallyPathConnectedSpace ↥(range f)ᶜ := hU.locallyPathConnectedSpace
  obtain ⟨x₀⟩ : Nonempty ↥(range f)ᶜ := inferInstance
  obtain ⟨e₁⟩ := nonempty_homology_one_compl_range_plane_addEquiv hf hflat hX
  obtain ⟨χ, hχ⟩ := exists_monoidHom_zmod_two_surjective x₀ e₁
  obtain ⟨E, tE, aE, p, hp, a₀, ha₀, -, hpc, -⟩ :=
    exists_isQuotientCoveringMap_fundamentalGroup_mulEquiv_ker
      (IsOpen.semilocallySimplyConnected_of_forall_exists_chart (EuclideanSpace ℝ (Fin 4))
        (fun x => ⟨chartAt _ x, mem_chart_source _ x⟩) hU) x₀ χ hχ
  have := hp.toContinuousConstSMul
  have hcs : IsCancelSMul (Multiplicative (ZMod 2)) E := hp.isCancelSMul
  let s : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
  have hs : ∀ g : Multiplicative (ZMod 2), g = 1 ∨ g = s := by decide
  have hsurj : Function.Surjective p := hp.surjective
  refine ⟨E, tE, p, Homeomorph.smul s, hp.isCoveringMap, hsurj, fun x => ?_, hpc,
    hp.isCoveringMap.isLocalHomeomorph.locallyPathConnectedSpace, hp.isCoveringMap.t2Space,
    fun a => hp.map_smul s, fun a => ?_, fun a h => ?_, fun a b h => ?_⟩
  · obtain ⟨a, ha⟩ := hsurj x
    rw [Nat.card_congr (hp.fiberEquivGroup (⟨a, ha⟩ : p ⁻¹' {x}))]
    simp
  · show s • s • a = a
    rw [smul_smul, show s * s = 1 from by decide, one_smul]
  · exact absurd (IsCancelSMul.right_cancel s 1 a ((show s • a = a from h).trans
      (one_smul _ a).symm)) (by decide)
  · obtain ⟨g, hg⟩ := hp.apply_eq_iff_mem_orbit.1 h.symm
    rcases hs g with rfl | rfl
    · exact Or.inl ((one_smul _ a).symm.trans hg).symm
    · exact Or.inr hg.symm

namespace Completion

variable {Z : Set X} {E : Type} [TopologicalSpace E] {p : E → ↥Zᶜ}

/-- The involution of a completion given by an involution of the covering over the identity. -/
def involution (T : E ≃ₜ E) (hT : ∀ a, T (T a) = a) (hpT : ∀ a, p (T a) = p a) :
    Completion p ≃ₜ Completion p :=
  have hc : Continuous (map (p := p) (p' := p) T id) :=
    continuous_map T.continuous continuous_id (fun a => congrArg Subtype.val (hpT a))
      fun _ => rfl
  have hi : ∀ u, map (p' := p) T id (map (p := p) (p' := p) T id u) = u := fun u => by
    rcases exists_eq u with ⟨a, rfl⟩ | ⟨z, rfl⟩
    · exact congrArg ofCover (hT a)
    · rfl
  { toFun := map T id
    invFun := map T id
    left_inv := hi
    right_inv := hi
    continuous_toFun := hc
    continuous_invFun := hc }

variable (T : E ≃ₜ E) (hT : ∀ a, T (T a) = a) (hpT : ∀ a, p (T a) = p a)

theorem involution_involution (u : Completion p) :
    involution T hT hpT (involution T hT hpT u) = u :=
  (involution T hT hpT).left_inv u

end Completion

end CassonGordon
