/-
The class of a bundle over the circle with an arbitrary fibre.
-/
import Canon.Lemmas.CircleFibration.Components
import Canon.Lemmas.CircleFibration.FundamentalGroup
import Canon.Lemmas.CircleFibration.Unwrapping
import Canon.Lemmas.Covering.FiniteGeneration
import Canon.Lemmas.Covering.SemilocallySimplyConnectedCorners
import Canon.Lemmas.Knot.ExteriorRetraction
import Canon.Lemmas.Manifold.ModelTopology
import Canon.Lemmas.Topology.CircleBundle
import Canon.Lemmas.Topology.CircleClass
import Canon.Topology.FiberBundle.Classical

/-!
# The class of a bundle over the circle

Let a compact connected manifold be the total space of a locally trivial bundle over the circle,
with any space as fibre.  Its projection induces a nontrivial homomorphism from the fundamental
group to `ℤ` with finitely generated kernel.

## Main results

* `ComparisonTheorems.ZeroSurgery.fg_ker_of_isFiberBundle`
-/

open Bundle Topology Set
open Topology.CircleBundle

namespace ComparisonTheorems.ZeroSurgery

/-- A nontrivial homomorphism to `ℤ`, from a group whose abelianisation is cyclic, has the
commutator subgroup as its kernel. -/
theorem ker_eq_commutator_of_ne_one {G : Type*} [Group G] [IsCyclic (Abelianization G)]
    {ψ : G →* Multiplicative ℤ} (hψ : ψ ≠ 1) : ψ.ker = commutator G := by
  refine le_antisymm (fun g hg => ?_) (Abelianization.commutator_subset_ker ψ)
  obtain ⟨m, hm⟩ := IsCyclic.exists_generator (α := Abelianization G)
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (hm (Abelianization.of g))
  have h1 : Abelianization.lift ψ m ^ k = 1 := by
    rw [← map_zpow, hk, Abelianization.lift_apply_of]
    exact hg
  have h2 : Abelianization.lift ψ m ≠ 1 := fun h => hψ <| MonoidHom.ext fun a => by
    obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.1 (hm (Abelianization.of a))
    rw [← Abelianization.lift_apply_of ψ a, ← hj, map_zpow, h, one_zpow, MonoidHom.one_apply]
  have h3 : k = 0 := by
    have h4 := congrArg Multiplicative.toAdd h1
    rw [toAdd_zpow, toAdd_one, smul_eq_mul, mul_eq_zero] at h4
    exact h4.resolve_right fun h => h2 (Multiplicative.toAdd.injective h)
  rw [h3, zpow_zero] at hk
  exact (QuotientGroup.eq_one_iff g).1 hk.symm

variable {N : Type*} [TopologicalSpace N] {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [ChartedSpace H N]

include I

/-- The fibre of a locally trivial map on a manifold is semilocally simply connected. -/
theorem semilocallySimplyConnected_fibre {B Φ : Type*} [TopologicalSpace B] [TopologicalSpace Φ]
    {f : N → B} (e : Trivialization Φ f) {b : B} (hb : b ∈ e.baseSet) :
    SemilocallySimplyConnected ↥(f ⁻¹' {b}) := by
  let U : TopologicalSpace.Opens N := ⟨e.source, e.open_source⟩
  have hmem : ∀ y : Φ, (b, y) ∈ e.target := fun y => e.mem_target.2 hb
  refine (ChartedSpace.semilocallySimplyConnected_of_modelWithCorners I ↥U).of_retraction
    ⟨fun x => ⟨x, e.mem_source.2 (by rwa [show f x = b from x.2])⟩, by fun_prop⟩
    ⟨fun x => ⟨e.toOpenPartialHomeomorph.symm (b, (e x).2), e.proj_symm_apply (hmem _)⟩,
      (e.toOpenPartialHomeomorph.symm.continuousOn.comp_continuous
        (continuous_const.prodMk (continuous_snd.comp
          (e.continuousOn_toFun.comp_continuous continuous_subtype_val fun x => x.2)))
        fun x => hmem _).subtype_mk _⟩ fun x => Subtype.ext ?_
  have h1 : (b, (e x).2) = e x := Prod.ext ((e.coe_fst' (by rwa [show f x = b from x.2])).trans
    x.2).symm rfl
  exact (congrArg _ h1).trans
    (e.left_inv (e.mem_source.2 (by rwa [show f x = b from x.2])))

/-- The projection of a bundle over the circle, on a compact connected manifold, induces a
nontrivial homomorphism of the fundamental group to `ℤ`, with finitely generated kernel. -/
theorem fg_ker_of_isFiberBundle [T2Space N] [CompactSpace N] [ConnectedSpace N] {Φ : Type*}
    [TopologicalSpace Φ] {p : C(N, Circle)} (hp : IsFiberBundle Φ p) (x₀ : N) :
    (Circle.windingNumber (p x₀)).comp (FundamentalGroup.map p x₀) ≠ 1 ∧
      ((Circle.windingNumber (p x₀)).comp (FundamentalGroup.map p x₀)).ker.FG := by
  have : LocallyPathConnectedSpace N :=
    ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners I N
  have : PathConnectedSpace N := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have htriv : ∀ b : Circle, ∃ e : Trivialization (p ⁻¹' {b}) p, b ∈ e.baseSet := fun b => by
    obtain ⟨e, hb⟩ := hp b
    exact ⟨e.transFiberHomeomorph (e.preimageSingletonHomeomorph hb).symm, hb⟩
  obtain ⟨Ψ, mon, hΨ⟩ := exists_isUnwrapping p htriv x₀
  constructor
  · intro h
    have hw : Function.Injective (Circle.windingNumber (p x₀)) := by
      have e : ⇑(Circle.windingNumber (p x₀)) = ⇑(Circle.fundamentalGroupEquiv (p x₀)) :=
        funext fun γ => Circle.ofAdd_round_monodromy_exp _ _
      rw [e]
      exact (Circle.fundamentalGroupEquiv _).injective
    obtain ⟨x₁, hx₁⟩ := Circle.exists_map_nhds_ne_of_map_eq_one p x₀ fun γ =>
      hw ((DFunLike.congr_fun h γ).trans (map_one _).symm)
    obtain ⟨e, hb⟩ := hp (p x₁)
    exact hx₁ (e.map_proj_nhds (e.mem_source.2 hb))
  · obtain ⟨-, hker⟩ := injective_map_component_and_range_eq_ker p
      (φ := (Circle.windingNumber (p x₀)).comp (FundamentalGroup.map p x₀)) hΨ fun _ => rfl
    rw [← hker]
    have hx₀ : x₀ ∈ p ⁻¹' {p x₀} := rfl
    have hloc : LocallyPathConnectedSpace ↥(p ⁻¹' {p x₀}) :=
      locallyPathConnectedSpace_of_homeomorph p Ψ
    have hcpt : CompactSpace ↥(p ⁻¹' {p x₀}) :=
      isCompact_iff_compactSpace.1 (isClosed_singleton.preimage p.continuous).isCompact
    -- the component of the base point is a retract of the fibre
    let C := connectedComponentIn (p ⁻¹' {p x₀}) x₀
    have hC : IsClopen (Subtype.val ⁻¹' C : Set ↥(p ⁻¹' {p x₀})) := by
      rw [show C = _ from connectedComponentIn_eq_image hx₀,
        preimage_image_eq _ Subtype.val_injective]
      exact ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
    classical
    let ρ : ↥(p ⁻¹' {p x₀}) → N := (Subtype.val ⁻¹' C).piecewise Subtype.val fun _ => x₀
    have hρ : Continuous ρ := continuous_piecewise (by simp [hC.frontier_eq])
      continuous_subtype_val.continuousOn continuousOn_const
    have hρC : ∀ y, ρ y ∈ C := fun y => by
      by_cases hy : y ∈ Subtype.val ⁻¹' C
      · rwa [show ρ y = y from piecewise_eq_of_mem _ _ _ hy]
      · rw [show ρ y = x₀ from piecewise_eq_of_notMem _ _ _ hy]
        exact mem_connectedComponentIn hx₀
    let r : C(↥(p ⁻¹' {p x₀}), ↥C) := ⟨fun y => ⟨ρ y, hρC y⟩, hρ.subtype_mk _⟩
    let i : C(↥C, ↥(p ⁻¹' {p x₀})) :=
      ⟨inclusion (connectedComponentIn_subset _ _), continuous_inclusion _⟩
    have hri : ∀ x, r (i x) = x := fun x =>
      Subtype.ext (show ρ (i x) = x from piecewise_eq_of_mem _ _ _ x.2)
    have : CompactSpace ↥C := (Function.LeftInverse.surjective hri).compactSpace r.continuous
    have : LocallyPathConnectedSpace ↥C :=
      (IsQuotientMap.of_inverse i.continuous r.continuous hri).locallyPathConnectedSpace
    have : ConnectedSpace ↥C :=
      isConnected_iff_connectedSpace.1 (isConnected_connectedComponentIn_iff.2 hx₀)
    have : PathConnectedSpace ↥C := pathConnectedSpace_iff_connectedSpace.2 inferInstance
    obtain ⟨e, hb⟩ := hp (p x₀)
    have : Group.FG (FundamentalGroup ↥C ⟨x₀, mem_connectedComponentIn hx₀⟩) :=
      ((semilocallySimplyConnected_fibre I e hb).of_retraction i r hri).fundamentalGroup_fg _
    exact (Group.fg_iff_subgroup_fg _).1 inferInstance

end ComparisonTheorems.ZeroSurgery
