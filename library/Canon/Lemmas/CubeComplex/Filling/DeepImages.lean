/-
Deep fillings of a cubulated group keep quasiconvex subgroups separable.
-/
import Canon.Lemmas.CubeComplex.Agol.ProperCofiniteSystem
import Canon.Lemmas.CubeComplex.Filling.Prepare
import Canon.Lemmas.CubeComplex.Filling.TreeCombination
import Canon.Lemmas.CubeComplex.HalfspaceSystem.Stabiliser
import Canon.Lemmas.GroupTheory.DehnFilling.CoreFamily
import Canon.Lemmas.GroupTheory.Quasiconvex.Separable
import Canon.Lemmas.GroupTheory.QuasiconvexWalks

/-!
# Deep fillings of cubulated groups

A word-hyperbolic group with a proper cofinite halfspace system and separable quasiconvex
subgroups is given, with an almost malnormal family of quasiconvex subgroups. Convex cores of the
subgroups are prepared over a normal subgroup of finite index, and the threshold is its
intersection with a subgroup of large translation. Below it the filled group contains the filling
of the prepared group with finite index, so separability passes from that one to it.

## Main results

* `CubeComplex.Filling.exists_deep_hasSeparableQuasiconvexSubgroups`
-/

open MulAction DehnFilling CubeComplex.Agol

universe u

namespace CubeComplex.Filling

/-- A hyperbolic quotient has separable quasiconvex subgroups as soon as the image of a subgroup
of finite index does. -/
theorem hasSeparableQuasiconvexSubgroups_quotient_of_subgroupOf {H : Type u} [Group H]
    (G₀ : Subgroup H) [G₀.FiniteIndex] {K : Subgroup H} [K.Normal]
    (hhyp : Group.IsWordHyperbolic (H ⧸ K)) (hamb : HasProperCofiniteSystem (H ⧸ K))
    (hgood : Group.IsWordHyperbolic (G₀ ⧸ K.subgroupOf G₀) →
      HasProperCofiniteSystem (G₀ ⧸ K.subgroupOf G₀) →
        Group.HasSeparableQuasiconvexSubgroups (G₀ ⧸ K.subgroupOf G₀)) :
    Group.HasSeparableQuasiconvexSubgroups (H ⧸ K) := by
  have : (G₀.map (QuotientGroup.mk' K)).FiniteIndex :=
    ⟨ne_zero_of_dvd_ne_zero Subgroup.FiniteIndex.index_ne_zero
      (Subgroup.index_map_dvd G₀ (QuotientGroup.mk'_surjective K))⟩
  obtain ⟨T, hT, hTg, -⟩ := id hhyp
  have hL : (G₀.map (QuotientGroup.mk' K)).IsQuasiconvex T :=
    Subgroup.isQuasiconvex_of_finiteIndex hTg
  have hLhyp := hL.isWordHyperbolic hhyp hTg hT
  have h₀hyp := Group.IsWordHyperbolic.of_mulEquiv (imageEquiv K G₀).symm hLhyp
  exact ((hgood h₀hyp ((hamb.subgroup hhyp hT hTg hL).of_mulEquiv (imageEquiv K G₀))).of_mulEquiv
    h₀hyp (imageEquiv K G₀)).of_finiteIndex hhyp

/-- **Deep fillings keep separability**, given the theorem on the deep fillings of a prepared
system: below some threshold, every hyperbolic filling with a proper cofinite system has separable
quasiconvex subgroups. -/
theorem exists_deep_hasSeparableQuasiconvexSubgroups
    (himages : ∀ {G V P ι : Type u} [Group G] [MulAction G V] [MulAction G P] [MulAction G ι]
      {S : Setting V P ι} {δ B R L : ℕ} {N : ι → Subgroup G}, S.IsPrepared G δ B R →
      Setting.IsRadius δ B R → S.IsDeep G N L → 1000 * (δ + B + 1) ≤ L →
      ∀ (K : Subgroup G) [K.Normal], K = ⨆ i, N i → Group.IsWordHyperbolic (G ⧸ K) →
        HasProperCofiniteSystem (G ⧸ K) → Group.HasSeparableQuasiconvexSubgroups (G ⧸ K))
    {H : Type u} [Group H] {α : Type u} [MulAction H α] [Finite (orbitRel.Quotient H α)]
    (hH : Group.IsWordHyperbolic H) (hamb : HasProperCofiniteSystem H)
    (hgood : Group.HasSeparableQuasiconvexSubgroups H)
    (hqc : ∀ T : Set H, T.Finite → Subgroup.closure T = ⊤ →
      ∀ a : α, (stabilizer H a).IsQuasiconvex T)
    (hmal : ∀ a b : α, a ≠ b →
      ((stabilizer H a ⊓ stabilizer H b : Subgroup H) : Set H).Finite) :
    ∃ D : α → Subgroup H, IsFillingFamily H D ∧
      ∀ N : α → Subgroup H, IsFillingFamily H N → (∀ a, N a ≤ D a) →
        ∀ (K : Subgroup H) [K.Normal], K = ⨆ a, N a → Group.IsWordHyperbolic (H ⧸ K) →
          HasProperCofiniteSystem (H ⧸ K) → Group.HasSeparableQuasiconvexSubgroups (H ⧸ K) := by
  obtain ⟨V, P, _, _, X, hstep, _, _, hnext, hstab, hused⟩ := hamb
  obtain ⟨T, hT, hTg, -⟩ := id hH
  -- convex cores of the subgroups
  obtain ⟨C, hC, hconv, hne, hCF⟩ := HalfspaceSystem.exists_equivariant_family (ι := α) hstep
    fun a => by
      obtain ⟨C, hne, hinv, hconv, hF⟩ :=
        isConvexCocompact_of_isQuasiconvex hH hstep hnext hstab hT hTg (hqc T hT hTg a)
      exact ⟨C, HalfspaceSystem.isConvex_iff.2 hconv, hne, hinv, hF⟩
  have := hgood.residuallyFinite hH
  obtain ⟨S, δ, B, R, G₀, rfl, _, _, -, hR, hS, -⟩ := exists_isPrepared X hH hstep hnext hstab
    hused (fun p => hgood T hT hTg _
      (HalfspaceSystem.isQuasiconvex_stabilizer hH hstep hnext hstab (hused p) hT hTg))
    hC hconv hne hCF hmal ⊤ ⊤ 0
  obtain ⟨M, _, _, hM⟩ :=
    HalfspaceSystem.exists_finiteIndex_le_dist hstep hnext hstab (1000 * (δ + B + 1))
  have hst : IsFillingFamily H fun a : α => stabilizer H a :=
    { le_stabilizer := fun _ => le_rfl
      conj_mem := fun g a x hx => by
        rw [mem_stabilizer_iff] at hx ⊢
        rw [mul_smul, mul_smul, inv_smul_smul, hx]
      relIndex_ne_zero := fun a => by rw [Subgroup.relIndex_self]; exact one_ne_zero }
  refine ⟨_, hst.inf_normal (G₀ ⊓ M), fun N hN hle K _ hK hhyp hamb' => ?_⟩
  have hle₀ : ∀ a, N a ≤ G₀ := fun a => (hle a).trans (inf_le_right.trans inf_le_left)
  have hdeep : S.IsDeep H N (1000 * (δ + B + 1)) :=
    Setting.isDeep_of_le hM hN.le_stabilizer
      (fun a => (hle a).trans (inf_le_right.trans inf_le_right)) hN.conj_mem hN.relIndex_ne_zero
  refine hasSeparableQuasiconvexSubgroups_quotient_of_subgroupOf G₀ hhyp hamb'
    (himages hS hR (hdeep.subgroup G₀) le_rfl (K.subgroupOf G₀) ?_)
  refine Subgroup.map_injective G₀.subtype_injective ?_
  rw [Subgroup.map_iSup, Subgroup.subgroupOf, Subgroup.map_comap_eq, Subgroup.range_subtype,
    inf_eq_right.2 (hK ▸ iSup_le hle₀), hK]
  exact iSup_congr fun a => by
    rw [Subgroup.map_comap_eq, Subgroup.range_subtype, inf_eq_right.2 (hle₀ a)]

end CubeComplex.Filling
