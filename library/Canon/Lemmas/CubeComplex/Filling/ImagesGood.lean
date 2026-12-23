/-
Separability in the fillings of a prepared system.
-/
import Canon.Lemmas.CubeComplex.Filling.ClassStep
import Canon.Lemmas.CubeComplex.Filling.FilledPieces
import Canon.Lemmas.GroupTheory.SubgroupSeparable.Basic

/-!
# Fillings of a prepared system have separable quasiconvex subgroups

By induction on the number of classes of hyperplanes that occur. With none the group is trivial.
Otherwise fix a class that occurs: the stabilisers of its regions and hyperplanes act on convex
pieces that the class does not cut, and their images in the filled group are the filled groups of
those pieces, so they have the property when they are quasiconvex. Combination over the tree of
the class then gives it for the whole filled group.

## Main results

* `CubeComplex.Filling.Setting.IsPrepared.hasSeparableQuasiconvexSubgroups_quotient`
-/

open MulAction CubeComplex.Agol

universe u

namespace CubeComplex.Filling

/-- A quasiconvex image of a subgroup in a hyperbolic quotient with a proper cofinite system has
separable quasiconvex subgroups when the quotient of the subgroup has them. -/
theorem hasSeparableQuasiconvexSubgroups_map {G : Type u} [Group G] {K : Subgroup G} [K.Normal]
    (hQ : Group.IsWordHyperbolic (G ⧸ K)) (hamb : HasProperCofiniteSystem (G ⧸ K))
    {T : Set (G ⧸ K)} (hT : T.Finite) (hTg : Subgroup.closure T = ⊤) {H : Subgroup G}
    (hqc : (H.map (QuotientGroup.mk' K)).IsQuasiconvex T)
    (hgood : Group.IsWordHyperbolic (H ⧸ K.subgroupOf H) →
      HasProperCofiniteSystem (H ⧸ K.subgroupOf H) →
        Group.HasSeparableQuasiconvexSubgroups (H ⧸ K.subgroupOf H)) :
    Group.HasSeparableQuasiconvexSubgroups (H.map (QuotientGroup.mk' K)) := by
  have hhyp := Group.IsWordHyperbolic.of_mulEquiv (imageEquiv K H).symm
    (hqc.isWordHyperbolic hQ hTg hT)
  exact (hgood hhyp ((hamb.subgroup hQ hT hTg hqc).of_mulEquiv (imageEquiv K H))).of_mulEquiv hhyp
    (imageEquiv K H)

namespace Setting

open HalfspaceSystem

/-- The classes of the hyperplanes that some step crosses. -/
def occurringClasses {V P ι : Type u} (S : Setting V P ι) : Set ℕ :=
  {n | ∃ v p w, S.X.Step v p w ∧ S.cls p = n}

variable {G V P ι : Type u} [Group G] [MulAction G V] [MulAction G P] [MulAction G ι]
  {S : Setting V P ι} {δ B R L : ℕ} {N : ι → Subgroup G}

/-- Finitely many classes occur. -/
theorem IsPrepared.finite_occurringClasses (hS : S.IsPrepared G δ B R) :
    S.occurringClasses.Finite := by
  have := hS.finite_orbits
  refine (((Set.finite_range (Quotient.out : orbitRel.Quotient G V → V)).biUnion fun f _ =>
    hS.finite_next f).image S.cls).subset ?_
  rintro _ ⟨v, p, w, hs, rfl⟩
  obtain ⟨g, hg⟩ := orbitRel_apply.1 (Quotient.mk_out (s := orbitRel G V) v)
  simp only at hg
  exact ⟨g • p, Set.mem_iUnion₂.2 ⟨g • v, ⟨⟦v⟧, hg.symm⟩, g • w, hS.smul_step g hs⟩,
    hS.cls_smul g p⟩

/-- A class that cuts no pair of vertices of a piece does not occur in it. -/
theorem IsPiece.occurringClasses_ssubset {H : Subgroup G} {Z : Set V}
    (hS : S.IsPrepared G δ B R) (hZ : S.IsPiece H Z) {n : ℕ} (hn : n ∈ S.occurringClasses)
    (hside : ∀ p, S.cls p = n → ∀ v ∈ Z, ∀ w ∈ Z, S.X.side p v = S.X.side p w) :
    (IsPiece.restrict hS hZ).occurringClasses ⊂ S.occurringClasses := by
  refine ⟨fun m ⟨v, p, w, hs, hm⟩ => ⟨v.1, p.1, w.1, (IsPiece.step_iff hS hZ).1 hs, hm⟩,
    fun hle => ?_⟩
  obtain ⟨v, p, w, hs, hp⟩ := hle hn
  exact ((IsPiece.step_iff hS hZ).1 hs).side_ne (hside p.1 hp v.1 v.2 w.1 w.2)

/-- **Separability in deep fillings.** A word-hyperbolic quotient of a prepared group by a deep
family has separable quasiconvex subgroups when it has a proper cofinite system. -/
theorem IsPrepared.hasSeparableQuasiconvexSubgroups_quotient
    (hS : S.IsPrepared G δ B R) (hR : IsRadius δ B R) (hN : S.IsDeep G N L)
    (hL : 1000 * (δ + B + 1) ≤ L) (K : Subgroup G) [K.Normal] (hK : K = ⨆ i, N i)
    (hQ : Group.IsWordHyperbolic (G ⧸ K)) (hamb : HasProperCofiniteSystem (G ⧸ K)) :
    Group.HasSeparableQuasiconvexSubgroups (G ⧸ K) := by
  suffices ∀ (k : ℕ) {G V P ι : Type u} [Group G] [MulAction G V] [MulAction G P]
      [MulAction G ι] {S : Setting V P ι} {N : ι → Subgroup G}, S.IsPrepared G δ B R →
      S.IsDeep G N L → S.occurringClasses.ncard ≤ k →
      ∀ (K : Subgroup G) [K.Normal], K = ⨆ i, N i → Group.IsWordHyperbolic (G ⧸ K) →
      HasProperCofiniteSystem (G ⧸ K) → Group.HasSeparableQuasiconvexSubgroups (G ⧸ K) from
    this _ hS hN le_rfl K hK hQ hamb
  clear! G V P ι
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih => ?_
  intro G V P ι _ _ _ _ S N hS hN hk K _ hK hQ hamb
  have := hS.nonempty
  rcases Set.eq_empty_or_nonempty S.occurringClasses with h0 | ⟨n, hn⟩
  · -- without hyperplanes there is one vertex, and the group is trivial
    have hV : ∀ v w : V, v = w := fun v w => by
      by_contra hvw
      obtain ⟨u, p, hp, hu⟩ := S.X.exists_step v w hvw
      exact h0.le ⟨v, p, u, hu, rfl⟩
    obtain ⟨v⟩ := hS.nonempty
    have hG : ∀ g : G, g = 1 := fun g => hS.free g v (hV _ _)
    have : Finite G := Finite.of_injective (fun _ : G => ()) fun a b _ =>
      (hG a).trans (hG b).symm
    exact fun _ _ _ J _ => Subgroup.IsSeparable.of_finiteIndex J
  obtain ⟨T, hT, hTg, -⟩ := id hQ
  have piece : ∀ {H : Subgroup G} {Z : Set V} (hZ : S.IsPiece H Z),
      (⨆ i, N i).subgroupOf H = ⨆ i : IsPiece.cores hS hZ, (N i.1).subgroupOf H →
      (∀ p, S.cls p = n → ∀ v ∈ Z, ∀ w ∈ Z, S.X.side p v = S.X.side p w) →
      (H.map (QuotientGroup.mk' K)).IsQuasiconvex T →
      Group.HasSeparableQuasiconvexSubgroups (H.map (QuotientGroup.mk' K)) := by
    intro H Z hZ hker hside hqc
    exact hasSeparableQuasiconvexSubgroups_map hQ hamb hT hTg hqc fun h₁ h₂ =>
      ih _ ((Set.ncard_lt_ncard (IsPiece.occurringClasses_ssubset hS hZ hn hside)
          hS.finite_occurringClasses).trans_le hk)
        (IsPiece.isPrepared hS hZ) (IsPiece.isDeep hS hZ hN) le_rfl _ (hK ▸ hker) h₁ h₂
  exact hS.hasSeparableQuasiconvexSubgroups_quotient_of_class hR hN hL n hK hQ hamb hT hTg
    (fun v => piece (hS.isPiece_region v) (hS.kernel_region_eq hR hN hL v) fun p hp a ha b hb =>
      regionOf_eq_iff.1 (Sum.inl.inj (ha.trans hb.symm)) p hp)
    fun p v w hp hs => piece (hS.isPiece_carrierSide hs) (hS.kernel_carrierSide_eq hR hN hL hs)
      fun q hq a ha b hb => hS.side_eq_of_mem_carrierSide ha hb (hq.trans hp.symm)

end Setting

end CubeComplex.Filling
