/-
Charts of lifted components of an injective set.
-/
import Canon.Lemmas.Covering.CoveringFactor
import Canon.Manifold3.Incompressible
import Canon.Other.Proofs.Lemmas.Topology.DeckGroup
import Canon.Other.Proofs.Lemmas.Topology.UniversalCover
import Canon.Other.Proofs.Manifold.Aspherical

/-!
# Charts of lifted components

Over a component of a set that is injective on fundamental groups a universal cover restricts to a
universal cover.  So a lifted component is a copy of any simply connected covering of the component,
and when the latter is a plane or a strip over a torus or an annulus, the homeomorphisms over the
base that keep the lifted component act on it by translations.

## Main results

* `Canon.IsUniversalCover.exists_chart`: the lifted component as a covering of the component.
* `Canon.IsUniversalCover.exists_periodic_chart`: the translations.
* `Canon.IsUniversalCover.eq_one_of_injective_chart`: without periods nothing keeps it.

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set Function Topology
open scoped Pointwise

namespace Canon.IsUniversalCover

variable {X W Y : Type*} [TopologicalSpace X] [TopologicalSpace W] [TopologicalSpace Y]
  {p : W → X} (hp : IsUniversalCover p) [LocallyPathConnectedSpace W] {K T : Set X}
  (hinj : Manifold3.IsPi1Injective K) {w : W} (hw : p w ∈ K)
  (hT : connectedComponentIn K (p w) = T) [SimplyConnectedSpace Y] [LocallyPathConnectedSpace Y]
  {r : Y → T} (hr : IsCoveringMap r) (hsurj : Surjective r)

include hp hinj hw hT hr hsurj

omit [LocallyPathConnectedSpace W] in
/-- **The lifted component is a copy of a simply connected covering of the component.** -/
theorem exists_chart :
    ∃ ψ : Y ≃ₜ connectedComponentIn (p ⁻¹' K) w, ∀ y, p (ψ y) = r y := by
  have := hp.simplyConnectedSpace
  have hTK : T ⊆ K := hT ▸ connectedComponentIn_subset _ _
  have hwT : p w ∈ T := hT ▸ mem_connectedComponentIn hw
  obtain ⟨y₀, hy₀⟩ := hsurj ⟨p w, hwT⟩
  obtain ⟨Φ, ⟨hΦ₀, hΦ⟩, -⟩ := hp.isCoveringMap.existsUnique_continuousMap_lifts
    ⟨fun y => (r y : X), continuous_subtype_val.comp hr.continuous⟩ y₀ w (by simp [hy₀])
  have hΦr : ∀ y, p (Φ y) = r y := congrFun hΦ
  -- it is injective, as a loop of the component that dies in the space dies in it
  have hinjΦ : Injective Φ := fun a b hab => by
    have hrab : r a = r b := Subtype.ext (by rw [← hΦr, ← hΦr, hab])
    let γ : Path a b := PathConnectedSpace.somePath a b
    let L : Path (Φ a) (Φ a) := (γ.map Φ.continuous).cast rfl hab
    let inclK : C(T, K) := ⟨inclusion hTK, continuous_inclusion hTK⟩
    let l : Path (inclK (r a)) (inclK (r a)) :=
      ((γ.map hr.continuous).cast rfl hrab).map inclK.continuous
    have hlX : (l.map continuous_subtype_val).Homotopic (Path.refl _) := by
      obtain ⟨H⟩ := (SimplyConnectedSpace.paths_homotopic L (Path.refl _)).map
        (⟨p, hp.isCoveringMap.continuous⟩ : C(W, X))
      refine ⟨(H.pathCast (hΦr a).symm (hΦr a).symm).cast ?_ ?_⟩
      · ext t
        exact hΦr _
      · ext t
        exact hΦr a
    have hlK : l.Homotopic (Path.refl _) := by
      refine Path.Homotopic.Quotient.exact (hinj (inclK (r a)) (a₁ := FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk l)) (a₂ := 1) ?_)
      rw [map_one]
      exact Path.Homotopic.Quotient.eq.2 hlX
    obtain ⟨H⟩ := hlK
    have hmem : ∀ s, (H s : X) ∈ T := fun s => by
      have hK : range (fun s => (H s : X)) ⊆ K := range_subset_iff.2 fun s => (H s).2
      have h0 : (r a : X) ∈ range fun s => (H s : X) :=
        ⟨(0, 0), congrArg Subtype.val ((H.apply_zero 0).trans l.source)⟩
      refine hT.le ?_
      rw [connectedComponentIn_eq (hT.ge (r a).2)]
      exact (isPreconnected_range (continuous_subtype_val.comp H.continuous)
        ).subset_connectedComponentIn h0 hK ⟨s, rfl⟩
    let Γ : C(unitInterval, Y) := γ.toContinuousMap
    have hhom : ((⟨r, hr.continuous⟩ : C(Y, T)).comp Γ).HomotopicRel
        ((⟨r, hr.continuous⟩ : C(Y, T)).comp (ContinuousMap.const _ a)) {0, 1} := by
      refine ⟨{ toFun := fun s => ⟨H s, hmem s⟩, continuous_toFun := by fun_prop,
                map_zero_left := fun t => Subtype.ext ?_, map_one_left := fun t => Subtype.ext ?_,
                prop' := fun s t ht => Subtype.ext ?_ }⟩
      · exact congrArg (Subtype.val : K → X) (H.apply_zero t)
      · exact congrArg (Subtype.val : K → X) (H.apply_one t)
      · exact congrArg (Subtype.val : K → X) (H.eq_fst s ht)
    obtain ⟨F⟩ := (hr.homotopicRel_iff_comp ⟨0, .inl rfl, γ.source⟩).2 hhom
    have h1 := (F.eq_fst 0 (x := (1 : unitInterval)) (.inr rfl)).symm.trans
      (F.eq_snd 0 (.inr rfl))
    exact (γ.target.symm.trans h1).symm
  -- over the component it is a covering, so its image is open and closed
  have hYT : ∀ y, Φ y ∈ p ⁻¹' T := fun y => show p (Φ y) ∈ T by rw [hΦr]; exact (r y).2
  let q : Y → ↥(p ⁻¹' T) := fun y => ⟨Φ y, hYT y⟩
  have := (hr.isQuotientMap hsurj).locallyPathConnectedSpace
  have := locallyPathConnectedSpace_of_isLocalHomeomorph
    (hp.isCoveringMap.restrictPreimage T).isLocalHomeomorph
  have hq : IsCoveringMap q := hr.of_comp_eq (hp.isCoveringMap.restrictPreimage T)
    (Φ.continuous.subtype_mk hYT) (funext fun y => Subtype.ext (hΦr y))
  have hclosed : IsClosed (range q) := by
    refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun z hz => ?_)
    obtain ⟨-, U, hzU, hU, -, H, -⟩ := hq z
    refine Filter.mem_of_superset (hU.mem_nhds hzU) fun x hx ⟨y, hy⟩ => hz ?_
    exact ⟨_, (H ⟨y, show q y ∈ U from hy.symm ▸ hx⟩).2.2⟩
  have hqe : IsOpenEmbedding q :=
    hq.isLocalHomeomorph.isOpenEmbedding_of_injective fun a b h =>
      hinjΦ (congrArg Subtype.val h)
  set Q := connectedComponentIn (p ⁻¹' K) w
  have hrange : range Φ = Q := by
    refine Subset.antisymm ((isPreconnected_range Φ.continuous).subset_connectedComponentIn
      ⟨y₀, hΦ₀⟩ (range_subset_iff.2 fun y => hTK (hYT y))) fun z hz => ?_
    have hQT : Q ⊆ p ⁻¹' T := fun z hz => by
      show p z ∈ T
      rw [← hT]
      exact (isPreconnected_connectedComponentIn.image p hp.isCoveringMap.continuous.continuousOn
        ).subset_connectedComponentIn ⟨w, mem_connectedComponentIn (F := p ⁻¹' K) hw, rfl⟩
          (image_subset_iff.2 (connectedComponentIn_subset _ _)) ⟨z, hz, rfl⟩
    have hpre : IsPreconnected (Subtype.val ⁻¹' Q : Set ↥(p ⁻¹' T)) := by
      rw [← IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
        inter_eq_right.2 hQT]
      exact isPreconnected_connectedComponentIn
    have hmem := hpre.subset_isClopen ⟨hclosed, hqe.isOpen_range⟩
      ⟨q y₀, show Φ y₀ ∈ Q from hΦ₀.symm ▸ mem_connectedComponentIn (F := p ⁻¹' K) hw, y₀, rfl⟩
      (show (⟨z, hQT hz⟩ : ↥(p ⁻¹' T)) ∈ Subtype.val ⁻¹' Q from hz)
    obtain ⟨y, hy⟩ := hmem
    exact ⟨y, congrArg Subtype.val hy⟩
  have hemb : IsEmbedding fun y => Φ y := IsEmbedding.subtypeVal.comp hqe.isEmbedding
  exact ⟨hemb.toHomeomorph.trans (Homeomorph.setCongr hrange), hΦr⟩

omit [LocallyPathConnectedSpace W] in
/-- **Without periods nothing keeps the lifted component**: if the covering is injective, a
homeomorphism over the base that keeps the component is the identity. -/
theorem eq_one_of_injective_chart (hrinj : Injective r) {δ : deckTransformations p}
    (hδ : δ • connectedComponentIn (p ⁻¹' K) w = connectedComponentIn (p ⁻¹' K) w) : δ = 1 := by
  have := hp.simplyConnectedSpace
  obtain ⟨ψ, hψ⟩ := hp.exists_chart hinj hw hT hr hsurj
  obtain ⟨y, -⟩ := hsurj ⟨p w, hT ▸ mem_connectedComponentIn hw⟩
  have hmem : δ • (ψ y : W) ∈ connectedComponentIn (p ⁻¹' K) w :=
    hδ.le (smul_mem_smul_set (ψ y).2)
  have h : ψ.symm ⟨_, hmem⟩ = y := hrinj (Subtype.ext (by
    rw [← hψ, ψ.apply_symm_apply]
    exact (δ.2 _).trans (hψ y)))
  have hfix : δ • (ψ y : W) = ψ y := congrArg Subtype.val (ψ.symm_apply_eq.1 h)
  exact Subtype.ext (Homeomorph.ext (congrFun (hp.isCoveringMap.eq_of_comp_eq
    δ.1.continuous continuous_id (funext δ.2) _ hfix)))

omit hw hT hr hsurj in
/-- **The translations of a periodic chart.**  If the simply connected covering is a part of the
plane whose fibres are the orbits of a group of integral translations that keep the part, what
keeps the lifted component moves the chart by these translations, in a one-to-one way onto all
of them. -/
theorem exists_periodic_chart {R : Set (ℝ × ℝ)} [SimplyConnectedSpace R]
    [LocallyPathConnectedSpace R] (hw : p w ∈ K) (hT : connectedComponentIn K (p w) = T)
    {r : R → T} (hr : IsCoveringMap r) (hsurj : Surjective r) (Λ : AddSubgroup (ℤ × ℤ))
    (hmove : ∀ n ∈ Λ, ∀ x ∈ R, x + ((n.1 : ℝ), (n.2 : ℝ)) ∈ R)
    (hfib : ∀ x y : R, r x = r y ↔ ∃ n ∈ Λ, (y : ℝ × ℝ) = x + ((n.1 : ℝ), (n.2 : ℝ))) :
    ∃ (ψ : R ≃ₜ connectedComponentIn (p ⁻¹' K) w)
      (τ : MulAction.stabilizer (deckTransformations p) (connectedComponentIn (p ⁻¹' K) w) →
        ℤ × ℤ),
      (∀ y, p (ψ y) = r y) ∧ Injective τ ∧ (∀ a b, τ (a * b) = τ a + τ b) ∧
      (∀ c, τ c ∈ Λ) ∧ (∀ n ∈ Λ, ∃ c, τ c = n) ∧
      ∀ c (x y : R), (y : ℝ × ℝ) = x + (((τ c).1 : ℝ), ((τ c).2 : ℝ)) →
        (ψ y : W) = c.1 • (ψ x : W) := by
  have := hp.simplyConnectedSpace
  set Q := connectedComponentIn (p ⁻¹' K) w
  obtain ⟨ψ, hψ⟩ : ∃ ψ : R ≃ₜ Q, ∀ y, p (ψ y) = r y := hp.exists_chart hinj hw hT hr hsurj
  obtain ⟨x₀, -⟩ := hsurj ⟨p w, hT ▸ mem_connectedComponentIn hw⟩
  set H := MulAction.stabilizer (deckTransformations p) Q
  have hmem : ∀ (c : H) (x : R), c.1 • (ψ x : W) ∈ Q := fun c x =>
    (MulAction.mem_stabilizer_iff.1 c.2).le (smul_mem_smul_set (ψ x).2)
  have hex : ∀ c : H, ∃ n ∈ Λ,
      (ψ.symm ⟨_, hmem c x₀⟩ : ℝ × ℝ) = x₀ + ((n.1 : ℝ), (n.2 : ℝ)) := fun c =>
    (hfib _ _).1 (Subtype.ext <| by
      rw [← hψ, ← hψ, ψ.apply_symm_apply]
      exact (c.1.2 _).symm)
  choose τ hτ hτ₀ using hex
  have hequiv : ∀ (c : H) (x y : R), (y : ℝ × ℝ) = x + (((τ c).1 : ℝ), ((τ c).2 : ℝ)) →
      (ψ y : W) = c.1 • (ψ x : W) := fun c x y hy => by
    let s : C(R, R) := ⟨fun x => ⟨_, hmove _ (hτ c) x x.2⟩, by fun_prop⟩
    have hsx : s x = y := Subtype.ext hy.symm
    have hs₀ : s x₀ = ψ.symm ⟨_, hmem c x₀⟩ := Subtype.ext (hτ₀ c).symm
    rw [← hsx]
    refine congrFun (hp.isCoveringMap.eq_of_comp_eq
      (g₁ := fun x => (ψ (s x) : W)) (g₂ := fun x => c.1 • (ψ x : W)) (by fun_prop)
      (c.1.1.continuous.comp (continuous_subtype_val.comp ψ.continuous))
      (funext fun x => ?_) x₀ ?_) x
    · show p (ψ (s x)) = p (c.1.1 (ψ x))
      refine (hψ _).trans (Eq.trans ?_ ((c.1.2 _).trans (hψ x)).symm)
      exact congrArg Subtype.val ((hfib _ _).2 ⟨τ c, hτ c, rfl⟩).symm
    · simp only [hs₀, ψ.apply_symm_apply]
  have hcast : ∀ n m : ℤ × ℤ, ((n.1 : ℝ), (n.2 : ℝ)) = ((m.1 : ℝ), (m.2 : ℝ)) → n = m :=
    fun n m h => Prod.ext (Int.cast_injective (Prod.ext_iff.1 h).1)
      (Int.cast_injective (Prod.ext_iff.1 h).2)
  have hval : ∀ (c : H) (n : ℤ × ℤ) (hn : n ∈ Λ),
      (ψ ⟨_, hmove n hn x₀ x₀.2⟩ : W) = c.1 • (ψ x₀ : W) → τ c = n := fun c n hn h => by
    have hy : ψ.symm ⟨_, hmem c x₀⟩ = ⟨_, hmove n hn x₀ x₀.2⟩ :=
      ψ.symm_apply_eq.2 (Subtype.ext h.symm)
    exact hcast _ _ (add_left_cancel ((hτ₀ c).symm.trans (congrArg Subtype.val hy)))
  refine ⟨ψ, τ, hψ, fun a b h => ?_, fun a b => hval _ _ (add_mem (hτ a) (hτ b)) ?_, hτ,
    fun n hn => ?_, hequiv⟩
  · have ha := hequiv a x₀ ⟨_, hmove _ (hτ a) x₀ x₀.2⟩ rfl
    have hb := hequiv b x₀ ⟨_, hmove _ (hτ a) x₀ x₀.2⟩
      (congrArg (fun n : ℤ × ℤ => (x₀ : ℝ × ℝ) + ((n.1 : ℝ), (n.2 : ℝ))) h)
    exact Subtype.ext (Subtype.ext (Homeomorph.ext (congrFun (hp.isCoveringMap.eq_of_comp_eq
      a.1.1.continuous b.1.1.continuous (funext fun z => (a.1.2 z).trans (b.1.2 z).symm) _
      (ha.symm.trans hb)))))
  · rw [hequiv a ⟨_, hmove _ (hτ b) x₀ x₀.2⟩ _ (by
      simp only [Prod.fst_add, Prod.snd_add, Int.cast_add]; ext <;> simp <;> ring),
      hequiv b x₀ ⟨_, hmove _ (hτ b) x₀ x₀.2⟩ rfl]
    exact (mul_smul _ _ _).symm
  · obtain ⟨δ, hδ⟩ := exists_deckTransformation_apply_eq hp.isCoveringMap
      (e₁ := (ψ ⟨_, hmove n hn x₀ x₀.2⟩ : W)) (e₂ := (ψ x₀ : W))
      (by rw [hψ, hψ]; exact congrArg Subtype.val ((hfib _ _).2 ⟨n, hn, rfl⟩).symm)
    have hδQ : δ ∈ H := MulAction.mem_stabilizer_iff.2 <| by
      have hc : ∀ z ∈ Q, p z ∈ K := fun z hz => connectedComponentIn_subset (p ⁻¹' K) w hz
      have hstep : ∀ {z}, z ∈ Q → connectedComponentIn (p ⁻¹' K) z = Q :=
        fun hz => (connectedComponentIn_eq hz).symm
      have hpre : (δ.1 : W → W) '' (p ⁻¹' K) = p ⁻¹' K := by
        rw [δ.1.image_eq_preimage_symm]
        ext z
        simp only [mem_preimage]
        rw [← δ.2, δ.1.apply_symm_apply]
      have h := δ.1.image_connectedComponentIn (show (ψ x₀ : W) ∈ p ⁻¹' K from hc _ (ψ x₀).2)
      rw [hpre, hstep (ψ x₀).2, show δ.1 (ψ x₀ : W) = _ from hδ, hstep (Subtype.coe_prop _)] at h
      exact h
    exact ⟨⟨δ, hδQ⟩, hval _ n hn hδ.symm⟩

end Canon.IsUniversalCover

end
