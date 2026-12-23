/-
Slopes of a Seifert far side whose quotients are cyclic.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.Toroidal.SeifertTorusClass
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.Toroidal.TorusHomPairs
import Canon.Bridge.Proofs.Manifold3.ResiduallyFinite.SeifertStar
import Canon.Lemmas.GroupTheory.CyclicByCyclic
import Canon.Lemmas.GroupTheory.CyclicFreeProduct.CyclicQuotient

/-!
# Slopes of a Seifert far side whose quotients are cyclic

The group of a Seifert piece with one boundary torus is, modulo the fibre, a free product in which
the torus goes to the powers of a letter word of infinite order.  A slope whose quotient is cyclic
sends it to at most the first power, so it meets the slope of the kernel at most once; if the free
product is cyclic, the piece is the twisted bundle and the same holds for another slope.

## Main results

* `Manifold3.CyclicSurgery.exists_slope_cyclic_dist_le`
-/

noncomputable section

open Set Topology
open scoped Manifold ContDiff
open FundamentalGroup (fundamentalGroupMulEquivOfPath)
open NormalSurfaces.TorusUniqueness (IsToralPiece)

namespace Manifold3.CyclicSurgery

/-- A homomorphism that kills an element with cyclic quotient has a cyclic image. -/
theorem isCyclic_range_of_isCyclic_quotient {G H : Type*} [Group G] [Group H] (Φ : G →* H) {g : G}
    (hg : Φ g = 1) (h : IsCyclic (G ⧸ Subgroup.normalClosure {g})) : IsCyclic Φ.range := by
  refine isCyclic_of_surjective (QuotientGroup.lift _ Φ.rangeRestrict
    (Subgroup.normalClosure_le_normal (singleton_subset_iff.2 (Subtype.ext hg)))) ?_
  exact fun y => let ⟨x, hx⟩ := Φ.rangeRestrict_surjective y; ⟨QuotientGroup.mk x, hx⟩

variable {X : Type} [TopologicalSpace X]

/-- The boundary torus carried to another point along a path to a start in the boundary, with the
group it generates. -/
theorem exists_boundaryGroup_eq_range {τ : C(Circle × Circle, X)} (hτ : IsEmbedding τ)
    (hbd : Canon.manifoldBoundary 3 X = range τ) {x : X}
    {y : ↥(Canon.manifoldBoundary 3 X)} (p : Path x (y : X)) :
    ∃ γ : Path x (τ (1, 1)), boundaryGroup (x := x) ⟨y, p⟩ =
      ((fundamentalGroupMulEquivOfPath γ).symm.toMonoidHom.comp (torusClassHom τ)).range := by
  let J : Circle × Circle ≃ₜ ↥(Canon.manifoldBoundary 3 X) :=
    hτ.toHomeomorph.trans (Homeomorph.setCongr hbd.symm)
  obtain ⟨q, rfl⟩ := J.surjective y
  let η : Path (J q) (J (1, 1)) := (PathConnectedSpace.somePath q (1, 1)).map J.continuous
  refine ⟨p.trans (η.map continuous_subtype_val), ?_⟩
  rw [← boundaryGroup_trans_map p η]
  have hrange : (torusClassHom τ).range =
      (FundamentalGroup.map (boundaryIncl X) (J (1, 1))).range := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨z, rfl⟩
      refine ⟨FundamentalGroup.map (J : C(Circle × Circle, ↥(Canon.manifoldBoundary 3 X))) (1, 1)
        ((FundamentalGroup.torusEquiv (1 : Circle) 1).symm
          (MulEquiv.prodMultiplicative ℤ ℤ z)), ?_⟩
      exact (FundamentalGroup.map_comp_apply (boundaryIncl X)
        (J : C(Circle × Circle, ↥(Canon.manifoldBoundary 3 X))) _ _).symm
    · rintro _ ⟨g, rfl⟩
      obtain ⟨w, rfl⟩ := (FundamentalGroup.map_homeomorph_bijective J (1, 1)).2 g
      refine ⟨.ofAdd _, (torusClassHom_apply τ w).trans ?_⟩
      exact FundamentalGroup.map_comp_apply (boundaryIncl X)
        (J : C(Circle × Circle, ↥(Canon.manifoldBoundary 3 X))) _ _
  rw [MonoidHom.range_comp, hrange]
  exact MonoidHom.range_comp _ _

/-- **Cyclic quotients of a Seifert far side.** A Seifert fibred toral piece with one boundary
torus has a slope that meets at most once every slope whose quotient of the group is cyclic. -/
theorem exists_slope_cyclic_dist_le [T2Space X] [SecondCountableTopology X] [CompactSpace X]
    [ConnectedSpace X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
    (hor : Manifold.IsOrientableB (𝓡∂ 3) X) (hX : IsToralPiece X) (S : SeifertFibration X)
    (τ : C(Circle × Circle, X)) (hτ : IsEmbedding τ)
    (hbd : Canon.manifoldBoundary 3 X = range τ) :
    ∃ v : ℤ × ℤ, IsCoprime v.1 v.2 ∧ ∀ c : ℤ × ℤ, IsCoprime c.1 c.2 →
      IsCyclic (FundamentalGroup X (τ (1, 1)) ⧸
        Subgroup.normalClosure {torusClassHom τ (Multiplicative.ofAdd c)}) →
      slopeDistance c v ≤ 1 := by
  obtain ⟨x, ⟨P⟩⟩ := exists_basePresentation hX S
  have := P.normal
  obtain ⟨y, p, t, -, hgroup, htf, hinf, hword⟩ :=
    P.exists_boundaryData hX ⟨τ (1, 1), hbd ▸ mem_range_self _⟩
  obtain ⟨γ, hγ⟩ := exists_boundaryGroup_eq_range hτ hbd p
  set E := fundamentalGroupMulEquivOfPath γ
  set U := E.symm.toMonoidHom.comp (torusClassHom τ)
  set qf := QuotientGroup.mk' (Subgroup.zpowers P.fibre)
  have hrange : U.range = Subgroup.closure {t, P.fibre} := hγ.symm.trans hgroup
  have hUinj : Function.Injective U :=
    E.symm.injective.comp (torusClassHom_injective hX hτ hbd)
  have hf1 : qf P.fibre = 1 := (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_zpowers _)
  -- the power of the word on the torus
  have hpow : ∀ z, ∃ i : ℤ, qf (U z) = qf t ^ i := fun z => by
    obtain ⟨i, j, hij⟩ :=
      (Group.mem_closure_pair_iff_of_commute htf).1 (hrange ▸ MonoidHom.mem_range.2 ⟨z, rfl⟩)
    exact ⟨i, by rw [← hij, map_mul, map_zpow, map_zpow, hf1, one_zpow, mul_one]⟩
  choose ψ hψ using hpow
  have hinj : Function.Injective fun i : ℤ => qf t ^ i :=
    injective_zpow_iff_not_isOfFinOrder.2 hinf
  let ψ' : Multiplicative (ℤ × ℤ) →* Multiplicative ℤ :=
    MonoidHom.mk' (fun z => .ofAdd (ψ z)) fun z w => congrArg Multiplicative.ofAdd
      (hinj (show qf t ^ ψ (z * w) = qf t ^ (ψ z + ψ w) by
        rw [zpow_add, ← hψ, ← hψ, ← hψ, map_mul U, map_mul qf]))
  obtain ⟨a, b, hab⟩ := exists_linear_eq ψ'
  -- transport of the cyclic quotient
  have hquot : ∀ c : ℤ × ℤ, IsCyclic (FundamentalGroup X (τ (1, 1)) ⧸
      Subgroup.normalClosure {torusClassHom τ (Multiplicative.ofAdd c)}) →
      IsCyclic (FundamentalGroup X x ⧸ Subgroup.normalClosure {U (.ofAdd c)}) := fun c hc => by
    refine isCyclic_of_surjective (QuotientGroup.map _ _ E.symm.toMonoidHom
      (Subgroup.normalClosure_le_normal (singleton_subset_iff.2
        (Subgroup.subset_normalClosure (mem_singleton _))))) fun g => ?_
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective g
    exact ⟨QuotientGroup.mk (E g), congrArg QuotientGroup.mk (E.symm_apply_apply g)⟩
  by_cases hne : 2 ≤ P.rank ∨ ∃ k, 2 ≤ P.order k
  · obtain ⟨z₁, hz₁⟩ : t ∈ U.range := hrange ▸ Subgroup.subset_closure (Set.mem_insert _ _)
    have h1 : ψ z₁ = 1 := hinj (by show qf t ^ ψ z₁ = qf t ^ (1 : ℤ); rw [← hψ, hz₁, zpow_one])
    have hone : z₁.toAdd.1 * a + z₁.toAdd.2 * b = 1 := (hab z₁.toAdd).symm.trans h1
    refine ⟨(-b, a), ⟨-z₁.toAdd.2, z₁.toAdd.1, by linear_combination hone⟩, fun c _ hc => ?_⟩
    by_contra hlt
    have hδ : (ψ (.ofAdd c)) = c.1 * a + c.2 * b := hab c
    have h2 : 2 ≤ (ψ (.ofAdd c)).natAbs := by
      rw [hδ, show c.1 * a + c.2 * b = c.1 * a - c.2 * -b by ring]
      exact Nat.not_le.1 hlt
    obtain ⟨G, hG, Φ, hkill, hncyc⟩ :=
      hword.exists_hom_not_isCyclic P.exists_hom P.rotation_pow P.order_pos hinf h2 hne
    have h3 := isCyclic_range_of_isCyclic_quotient (Φ.comp qf)
      (show Φ (qf (U (.ofAdd c))) = 1 by rw [hψ]; exact hkill) (hquot c hc)
    rw [MonoidHom.range_comp, QuotientGroup.range_mk', ← MonoidHom.range_eq_map] at h3
    exact hncyc h3
  -- the base group is infinite cyclic
  push Not at hne
  obtain ⟨hrank, horder⟩ := hne
  have hrot : ∀ k, P.rotation k = 1 := fun k => by
    have := P.rotation_pow k
    rwa [show P.order k = 1 by have := P.order_pos k; have := horder k; omega, pow_one] at this
  have hgen : ∀ w, w ∈ P.free.range := fun w => by
    have hw : w ∈ Subgroup.closure (range P.free ∪ range P.rotation) :=
      P.closure_eq ▸ Subgroup.mem_top w
    refine (Subgroup.closure_le _).2 ?_ hw
    rintro _ (⟨u, rfl⟩ | ⟨k, rfl⟩)
    exacts [⟨u, rfl⟩, hrot k ▸ one_mem _]
  have hrank1 : P.rank = 1 := by
    by_contra hr
    obtain ⟨u, hu⟩ := hgen (qf t)
    have : IsEmpty (Fin P.rank) := by
      rw [show P.rank = 0 by omega]
      infer_instance
    exact hinf (by rw [← hu, Subsingleton.elim u 1, map_one]; exact IsOfFinOrder.one)
  let i₀ : Fin P.rank := ⟨0, by omega⟩
  obtain ⟨α, hα⟩ := QuotientGroup.mk'_surjective _ (P.free (FreeGroup.of i₀))
  have hcyc : ∀ u : FreeGroup (Fin P.rank), ∃ n : ℤ, FreeGroup.of i₀ ^ n = u := fun u => by
    have : Subsingleton (Fin P.rank) := by rw [hrank1]; infer_instance
    have : Nonempty (Fin P.rank) := ⟨i₀⟩
    refine Subgroup.mem_zpowers_iff.1 ?_
    rw [Subgroup.zpowers_eq_closure, ← Set.range_eq_singleton (ι := Fin P.rank)
      (f := @FreeGroup.of (Fin P.rank)) (fun i => by rw [Subsingleton.elim i i₀]),
      FreeGroup.closure_range_of]
    trivial
  have hαinj : ∀ n : ℤ, α ^ n ∈ Subgroup.zpowers P.fibre → n = 0 := fun n hn => by
    have h1 : P.free (FreeGroup.of i₀ ^ n) = 1 := by
      rw [map_zpow, ← hα, ← map_zpow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      exact hn
    have h2 := congrArg (FreeGroup.lift fun _ => Multiplicative.ofAdd (1 : ℤ))
      (P.injective_free (h1.trans (map_one _).symm))
    simpa using h2
  have hfinj : Function.Injective fun m : ℤ => P.fibre ^ m :=
    injective_zpow_iff_not_isOfFinOrder.2 P.not_isOfFinOrder
  obtain ⟨σ, hσα⟩ := Subgroup.mem_zpowers_iff.1
    (P.normal.conj_mem P.fibre (Subgroup.mem_zpowers P.fibre) α)
  obtain ⟨σ', hσ'⟩ := Subgroup.mem_zpowers_iff.1
    (P.normal.conj_mem P.fibre (Subgroup.mem_zpowers P.fibre) α⁻¹)
  have hσ : σ * σ = 1 := by
    have h1 : σ * σ' = 1 := hfinj (show P.fibre ^ (σ * σ') = P.fibre ^ (1 : ℤ) by
      rw [mul_comm, zpow_mul, hσ', conj_zpow, hσα, zpow_one]
      group)
    rcases Int.eq_one_or_neg_one_of_mul_eq_one h1 with h | h <;> rw [h] <;> rfl
  have hnf : ∀ g, ∃! q : ℤ × ℤ, P.fibre ^ q.1 * α ^ q.2 = g := fun g => by
    obtain ⟨u, hu⟩ := hgen (qf g)
    obtain ⟨n, rfl⟩ := hcyc u
    rw [map_zpow, ← hα, ← map_zpow] at hu
    have hmem : g * (α ^ n)⁻¹ ∈ Subgroup.zpowers P.fibre := by
      rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.mk'_apply, map_mul, map_inv]
      exact mul_inv_eq_one.2 hu.symm
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 hmem
    refine ⟨(m, n), ?_, fun q hq => ?_⟩
    · show P.fibre ^ m * α ^ n = g
      rw [hm, inv_mul_cancel_right]
    have h1 : P.fibre ^ q.1 * α ^ q.2 = P.fibre ^ m * α ^ n := by
      rw [hm, inv_mul_cancel_right]; exact hq
    have h2 : q.2 - n = 0 := hαinj _ (Subgroup.mem_zpowers_iff.2 ⟨m - q.1, by
      rw [zpow_sub, zpow_sub, eq_mul_inv_iff_mul_eq]
      calc _ = (P.fibre ^ q.1)⁻¹ * (P.fibre ^ m * α ^ n) := by group
        _ = _ := by rw [← h1]; group⟩)
    have h3 : q.2 = n := sub_eq_zero.1 h2
    rw [h3] at h1
    exact Prod.ext (hfinj (mul_right_cancel h1)) h3
  let T : BoundaryTori X 1 :=
    ⟨fun _ => τ, fun _ => hτ, fun i k hik => (hik (Subsingleton.elim i k)).elim,
      (iUnion_const _).trans ((TopManifold.boundary_eq_other_of_other hX.isIrreducible.1).trans
        hbd |>.symm.trans TopManifold.boundary_eq_modelBoundary)⟩
  obtain ⟨v, hv, hvc⟩ := Group.exists_primitive_of_normalForm hσ hσα.symm hnf hUinj
    (hrange ▸ Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)) fun φ φ' =>
      det_toAdd_torusClassHom_eq_zero hor T τ (fun _ => rfl) (φ.comp E.symm.toMonoidHom)
        (φ'.comp E.symm.toMonoidHom)
  exact ⟨v, hv, fun c _ hc => hvc c (hquot c hc)⟩

end Manifold3.CyclicSurgery
