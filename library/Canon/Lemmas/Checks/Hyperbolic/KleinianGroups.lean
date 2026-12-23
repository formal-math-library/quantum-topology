import Canon.Hyperbolic.BlochInvariant
import Canon.Lemmas.Hyperbolic.FiniteOrder
import Canon.Lemmas.Hyperbolic.ProjectiveLift

/-!
# Torsion-free Kleinian groups by sequences

Purcell defines the discrete subgroups of `PSL(2, ℂ)`, or Kleinian groups, by sequences: in such a
group no injective sequence tends to `1`.  The torsion-free Kleinian groups of the library, groups
of isometries of hyperbolic 3-space that act freely and properly discontinuously, are the groups of
Möbius transformations of these groups without elements of finite order.

## Main results

* `Checks.KleinianGroups.discreteTopology_comap_iff`: the condition on sequences says that the
  preimage in `SL(2, ℂ)` is discrete.
* `Checks.KleinianGroups.isTorsionFreeKleinian_iff`: the torsion-free Kleinian groups.
-/

namespace Checks.KleinianGroups

open Hyperbolic FiniteTypeFoundations Filter Topology Matrix
open scoped MatrixGroups

/-- Discreteness of a subgroup of `PSL(2, ℂ)`, by sequences: no injective sequence in it tends to
`1`. -/
def IsDiscrete (G : Subgroup (ProjectiveSpecialLinearGroup (Fin 2) ℂ)) : Prop :=
  ¬ ∃ u : ℕ → ProjectiveSpecialLinearGroup (Fin 2) ℂ,
    Function.Injective u ∧ (∀ n, u n ∈ G) ∧ Tendsto u atTop (𝓝 1)

/-- A subgroup of `PSL(2, ℂ)` is discrete exactly when its preimage in `SL(2, ℂ)` is. -/
theorem discreteTopology_comap_iff (G : Subgroup (ProjectiveSpecialLinearGroup (Fin 2) ℂ)) :
    DiscreteTopology (G.comap (QuotientGroup.mk' (Subgroup.center SL(2, ℂ)))) ↔ IsDiscrete G := by
  set D := G.comap (QuotientGroup.mk' (Subgroup.center SL(2, ℂ)))
  constructor
  · rintro hD ⟨u, hinj, hu, hlim⟩
    obtain ⟨U, hU, h1⟩ := isOpen_induced_iff.1 (isOpen_discrete ({1} : Set D))
    have hmem : ∀ x ∈ U, x ∈ D → x = 1 := fun x hx hxD =>
      congrArg Subtype.val (h1.subset (show (⟨x, hxD⟩ : D) ∈ Subtype.val ⁻¹' U from hx))
    have h1U : (1 : SL(2, ℂ)) ∈ U := h1.symm.subset (Set.mem_singleton (1 : D))
    have hone : ∀ᶠ n in atTop, u n = 1 := by
      filter_upwards [hlim ((QuotientGroup.isOpenMap_coe U hU).mem_nhds ⟨1, h1U, rfl⟩)] with n hn
      obtain ⟨x, hx, e⟩ := hn
      rw [← e, hmem x hx (show (x : ProjectiveSpecialLinearGroup (Fin 2) ℂ) ∈ G from e ▸ hu n)]
      rfl
    obtain ⟨n, hn⟩ := eventually_atTop.1 hone
    exact absurd (hinj ((hn n le_rfl).trans (hn (n + 1) n.le_succ).symm)) n.succ_ne_self.symm
  · intro hG
    refine discreteTopology_of_isOpen_singleton_one (by_contra fun hne => hG ?_)
    have : FirstCountableTopology (Matrix (Fin 2) (Fin 2) ℂ) :=
      inferInstanceAs (FirstCountableTopology (Fin 2 → Fin 2 → ℂ))
    have : FirstCountableTopology SL(2, ℂ) :=
      TopologicalSpace.Subtype.firstCountableTopology {A : Matrix (Fin 2) (Fin 2) ℂ | A.det = 1}
    have : FirstCountableTopology D := TopologicalSpace.Subtype.firstCountableTopology _
    have : (𝓝[≠] (1 : D)).NeBot := ⟨fun h => hne ((isOpen_singleton_iff_punctured_nhds _).2 h)⟩
    obtain ⟨x, hx⟩ := exists_seq_tendsto (𝓝[≠] (1 : D))
    rw [tendsto_nhdsWithin_iff] at hx
    have hx1 : Tendsto (fun n => (x n : SL(2, ℂ))) atTop (𝓝 1) :=
      (continuous_subtype_val.tendsto (1 : D)).comp hx.1
    have hB : ∀ B : SL(2, ℂ), ∀ᶠ n in atTop, (x n : SL(2, ℂ)) ≠ B := by
      intro B
      by_cases hB : B = 1
      · exact hx.2.mono fun n hn e => hn (Subtype.ext (e.trans hB))
      · exact hx1.eventually_ne (Ne.symm hB)
    let y : ℕ → ProjectiveSpecialLinearGroup (Fin 2) ℂ := fun n => (x n : SL(2, ℂ))
    have hy : ∀ p, ∀ᶠ n in atTop, y n ≠ p := by
      intro p
      obtain ⟨B, rfl⟩ := QuotientGroup.mk_surjective p
      filter_upwards [hB B, hB (-B)] with n h h' e
      rcases (Pleated.coe_eq_coe_iff _ _).1 e with rfl | rfl
      · exact h rfl
      · exact h' (neg_neg _).symm
    have hylim : Tendsto y atTop (𝓝 1) :=
      (QuotientGroup.continuous_mk.tendsto (1 : SL(2, ℂ))).comp hx1
    have hinf : (Set.range y).Infinite := fun hfin => by
      obtain ⟨n, hn⟩ := ((Set.Finite.eventually_all hfin).2 fun p _ => hy p).exists
      exact hn (y n) ⟨n, rfl⟩ rfl
    have := hinf.to_subtype
    let e := Infinite.natEmbedding (Set.range y)
    have hinj : Function.Injective fun n => (e n).1 := Subtype.val_injective.comp e.injective
    refine ⟨fun n => (e n).1, hinj, fun n => ?_, fun W hW => ?_⟩
    · obtain ⟨m, hm⟩ := (e n).2
      have h : y m ∈ G := (x m).2
      rwa [hm] at h
    · rw [← Nat.cofinite_eq_atTop, mem_map, mem_cofinite]
      have hfin : {m | y m ∉ W}.Finite := by
        have := hylim hW
        rwa [← Nat.cofinite_eq_atTop, mem_map, mem_cofinite] at this
      refine ((hfin.image y).preimage hinj.injOn).subset fun n hn => ?_
      obtain ⟨m, hm⟩ := (e n).2
      exact ⟨m, fun h => hn (show (e n).1 ∈ W from hm ▸ h), hm⟩

/-- Two matrices give one Möbius transformation exactly when they give one element of
`PSL(2, ℂ)`. -/
theorem moebius_eq_moebius_iff (A B : SL(2, ℂ)) :
    moebius A = moebius B ↔ (A : ProjectiveSpecialLinearGroup (Fin 2) ℂ) = B := by
  rw [Pleated.coe_eq_coe_iff, ← inv_mul_eq_one, ← map_inv, ← map_mul, moebius_eq_one_iff,
    inv_mul_eq_one, inv_mul_eq_iff_eq_mul, mul_neg, mul_one, eq_comm (a := A)]

/-- **Torsion-free Kleinian groups.** They are the groups of Möbius transformations of the subgroups
of `PSL(2, ℂ)` without a sequence of distinct elements that converges to the identity and without
elements of finite order other than the identity. -/
theorem isTorsionFreeKleinian_iff (Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)) :
    IsTorsionFreeKleinian Γ ↔ ∃ G : Subgroup (ProjectiveSpecialLinearGroup (Fin 2) ℂ),
      IsDiscrete G ∧ (∀ g ∈ G, IsOfFinOrder g → g = 1) ∧
        ∀ γ, γ ∈ Γ ↔ ∃ A : SL(2, ℂ), (A : ProjectiveSpecialLinearGroup (Fin 2) ℂ) ∈ G ∧
          moebius A = γ := by
  constructor
  · intro h
    let G := (Γ.comap moebius).map (QuotientGroup.mk' (Subgroup.center SL(2, ℂ)))
    have hG : ∀ A : SL(2, ℂ), (A : ProjectiveSpecialLinearGroup (Fin 2) ℂ) ∈ G ↔ moebius A ∈ Γ := by
      intro A
      refine ⟨?_, fun hA => ⟨A, hA, rfl⟩⟩
      rintro ⟨B, hB, e⟩
      exact (moebius_eq_moebius_iff B A).2 e ▸ hB
    have hcomap : G.comap (QuotientGroup.mk' (Subgroup.center SL(2, ℂ))) = Γ.comap moebius :=
      Subgroup.ext hG
    refine ⟨G, ?_, ?_, fun γ => ⟨fun hγ => ?_, ?_⟩⟩
    · rw [← discreteTopology_comap_iff, hcomap]
      exact (discreteTopology_comap_moebius_iff h.le_range).2 h.properlyDiscontinuous
    · intro g hg hfin
      obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective g
      obtain ⟨n, hn, e⟩ := isOfFinOrder_iff_pow_eq_one.1 hfin
      have hA : IsOfFinOrder (moebius A) := isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, by
        rw [← map_pow, ← map_one moebius]
        exact (moebius_eq_moebius_iff _ _).2 e⟩
      have := eq_one_of_isOfFinOrder_of_forall_fixed_eq_one h.le_range h.free ((hG A).1 hg) hA
      exact (moebius_eq_moebius_iff A 1).1 (this.trans (map_one moebius).symm)
    · obtain ⟨A, rfl⟩ := h.le_range hγ
      exact ⟨A, (hG A).2 hγ, rfl⟩
    · rintro ⟨A, hA, rfl⟩
      exact (hG A).1 hA
  · rintro ⟨G, hG, htf, hΓ⟩
    have hle : Γ ≤ moebius.range := fun γ hγ => by
      obtain ⟨A, -, rfl⟩ := (hΓ γ).1 hγ
      exact ⟨A, rfl⟩
    have hcomap : Γ.comap moebius = G.comap (QuotientGroup.mk' (Subgroup.center SL(2, ℂ))) := by
      refine Subgroup.ext fun A => ⟨fun hA => ?_, fun hA => (hΓ _).2 ⟨A, hA, rfl⟩⟩
      obtain ⟨B, hB, e⟩ := (hΓ _).1 hA
      rw [(moebius_eq_moebius_iff B A).1 e] at hB
      exact hB
    have hpd := (discreteTopology_comap_moebius_iff hle).1
      (hcomap ▸ (discreteTopology_comap_iff G).2 hG)
    refine ⟨hle, fun γ hγ p hp => ?_, hpd⟩
    obtain ⟨A, hA, rfl⟩ := (hΓ γ).1 hγ
    obtain ⟨n, hn, e⟩ := isOfFinOrder_iff_pow_eq_one.1 (isOfFinOrder_of_apply_eq_self hpd hγ hp)
    have h1 := htf _ hA (isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, by
      rw [← map_pow, ← map_one moebius] at e
      exact (moebius_eq_moebius_iff _ _).1 e⟩)
    exact ((moebius_eq_moebius_iff A 1).2 h1).trans (map_one moebius)

end Checks.KleinianGroups
