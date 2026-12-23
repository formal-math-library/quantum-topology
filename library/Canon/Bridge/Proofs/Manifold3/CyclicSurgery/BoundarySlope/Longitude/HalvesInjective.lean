/-
Two capped halves that inject in the capped piece make the filling along the circles non-cyclic.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.TowerFrame.Filling
import Mathlib.GroupTheory.HNNExtension
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Capped halves injective in the capped piece

Let the group of a manifold be an HNN extension of the first piece of a split along the groups of
two halves, and let a quotient of the piece kill the first circle and contain both capped halves.
Then the group of the filling along the circles maps to the HNN extension of that quotient, whose
base has a copy of the group of the capped half.  So the filling has a cyclic group only if the
capped half has one.

## Main results

* `CyclicSurgery.Split.not_isCyclic_filling_of_injective_halves`
-/

open Set Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace CyclicSurgery.Split

variable {M : Type} [TopologicalSpace M] [T2Space M] [PathConnectedSpace M] (S : Split M)
  [PathConnectedSpace S.surface] (x₀ : S.surface)
  {A B : Subgroup (FundamentalGroup S.pieceOne (Set.inclusion inter_subset_left x₀))}
  {φ : A ≃* B} {t : FundamentalGroup M (x₀ : M)}
  {hconj : ∀ a : A, t * S.pieceHomOne x₀ a = S.pieceHomOne x₀ (φ a : _) * t}

/-- **The filling along the circles is not cyclic.** -/
theorem not_isCyclic_filling_of_injective_halves {W : Type} [TopologicalSpace W]
    (hW : Manifold3.IsDehnFilling M (fun _ : Unit => range S.torus)
      (fun _ u => S.torus (u, 1)) W)
    (hlift : Bijective (HNNExtension.lift (S.pieceHomOne x₀) t hconj))
    {D C Q : Type} [Group D] [Group C] [Group Q]
    {jm jp : D →* FundamentalGroup S.pieceOne (Set.inclusion inter_subset_left x₀)}
    (hφ : ∀ a : A, ∃ d, jm d = a ∧ jp d = φ a) {cap : D →* C} (hcap : Surjective cap)
    (hC : ¬ IsCyclic C) (q : FundamentalGroup S.pieceOne (Set.inclusion inter_subset_left x₀) →* Q)
    (hloop : q (S.surfaceHomOne x₀ (S.loop x₀ 0)) = 1) {cm cp : C →* Q} (hcm : Injective cm)
    (hcp : Injective cp) (hqm : ∀ d, q (jm d) = cm (cap d)) (hqp : ∀ d, q (jp d) = cp (cap d)) :
    ¬ ∀ w : W, IsCyclic (FundamentalGroup W w) := by
  intro hcyc
  let θ : cm.range ≃* cp.range :=
    (MonoidHom.ofInjective hcm).symm.trans (MonoidHom.ofInjective hcp)
  have hθ : ∀ c, (θ ⟨cm c, c, rfl⟩ : Q) = cp c := fun c => by
    rw [show (⟨cm c, c, rfl⟩ : cm.range) = MonoidHom.ofInjective hcm c from rfl]
    simp [θ]
    rfl
  let F : HNNExtension _ A B φ →* HNNExtension Q cm.range cp.range θ :=
    HNNExtension.lift (HNNExtension.of.comp q) HNNExtension.t fun a => by
      obtain ⟨d, hm, hp⟩ := hφ a
      rw [MonoidHom.comp_apply, MonoidHom.comp_apply, ← hm, ← hp, hqm, hqp, ← hθ]
      exact HNNExtension.t_mul_of (⟨_, cap d, rfl⟩ : cm.range)
  let Θ := MulEquiv.ofBijective _ hlift
  let ψ := F.comp Θ.symm.toMonoidHom
  have hψ : ∀ u, ψ (S.pieceHomOne x₀ u) = HNNExtension.of (q u) := fun u => by
    show F (Θ.symm _) = _
    rw [show Θ.symm (S.pieceHomOne x₀ u) = HNNExtension.of u from
      Θ.symm_apply_eq.2 (by simp [Θ])]
    exact HNNExtension.lift_of _ _ _ u
  have hper : ψ (S.periodHom x₀ (.ofAdd (1, 0))) = 1 := by
    rw [← S.periodHom_fst x₀ inter_subset_left]
    exact (hψ _).trans ((congrArg _ hloop).trans (map_one _))
  have hkill : Canon.KillsLoopsThrough ψ
      ⟨fun u => S.torus (u ^ (1 : ℤ), u ^ (0 : ℤ)), by fun_prop⟩ :=
    S.killsLoopsThrough_slope x₀ hper _ fun _ => rfl
  have hW' : Manifold3.IsDehnFilling M (fun _ : Unit => range S.torus)
      (fun _ u => S.torus (u ^ (1 : ℤ), u ^ (0 : ℤ))) W := by
    simpa using hW
  obtain ⟨-, -, j, g, hg⟩ := id hW'
  obtain ⟨Φ, hΦ⟩ := exists_hom_of_killsLoopsThrough S.torus
    (S.isOpenEmbedding_collar.isEmbedding.comp (isEmbedding_prodMkLeft 0)) isCoprime_one_left
    hW' hg (x₀ : M) ψ hkill
  -- the group of the capped half, read in the filling
  let ξ : D →* FundamentalGroup W (j (x₀ : M)) :=
    (FundamentalGroup.map ⟨j, hg.1.continuous⟩ (x₀ : M)).comp ((S.pieceHomOne x₀).comp jp)
  have hξ : ∀ d, Φ (ξ d) = HNNExtension.of (cp (cap d)) := fun d => by
    rw [← hqp, ← hψ]
    exact DFunLike.congr_fun hΦ _
  have := hcyc (j (x₀ : M))
  let κ : ξ.range →* HNNExtension Q cm.range cp.range θ := Φ.comp ξ.range.subtype
  let ι : C →* HNNExtension Q cm.range cp.range θ := HNNExtension.of.comp cp
  have hι : Injective ι := (HNNExtension.of_injective _).comp hcp
  have hle : ι.range ≤ κ.range := by
    rintro _ ⟨c, rfl⟩
    obtain ⟨d, rfl⟩ := hcap c
    exact ⟨⟨ξ d, d, rfl⟩, hξ d⟩
  have : IsCyclic κ.range := isCyclic_of_surjective κ.rangeRestrict κ.rangeRestrict_surjective
  exact hC (isCyclic_of_injective ((Subgroup.inclusion hle).comp ι.rangeRestrict)
    ((Subgroup.inclusion_injective hle).comp ((ι.rangeRestrict_injective_iff).2 hι)))

end CyclicSurgery.Split

end
