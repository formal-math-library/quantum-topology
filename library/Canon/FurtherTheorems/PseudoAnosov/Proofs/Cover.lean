/-
Universal covers of punctured surfaces on which equivariant homeomorphisms are isotopic to the
identity.
-/
import Canon.Bridge.Proofs.Surface.DehnNielsenBaer.Inner
import Canon.Bridge.Proofs.Surface.FlatCover.Unkept
import Canon.Lemmas.Covering.LiftConjugation
import Canon.Lemmas.FareySet.OfSurface
import Canon.Lemmas.FurtherTheorems.Covering.TotalSpace
import Canon.Lemmas.Surface.CurveGraph.Uniformization
import Canon.Lemmas.Teichmuller.Penner.Isotopy
import Canon.Lemmas.Teichmuller.Penner.IsotopySurface

/-!
# Equivariant homeomorphisms of the universal cover

A punctured surface other than a sphere with at most two punctures has a universal cover such that
every homeomorphism which commutes with the deck group covers a homeomorphism isotopic to the
identity.  On a closed surface this is Baer's theorem.  With punctures it is the theorem for the
ideal triangulations on a Farey set.

* `FurtherTheorems.PseudoAnosov.exists_cover`: the universal cover.
* `FurtherTheorems.PseudoAnosov.exists_lifts`: isotopic homeomorphisms have lifts which act in the same
  way on the deck group.
* `FurtherTheorems.PseudoAnosov.exists_flatModel_cover`, `FurtherTheorems.PseudoAnosov.exists_flatCover`:
  the flat structure of a stretched pair.
-/

open Set Topology Filter Surface FundamentalGroup

namespace FurtherTheorems.PseudoAnosov

variable {S Sbar : Type} [TopologicalSpace S] [TopologicalSpace Sbar] {ι : S → Sbar} {g n : ℕ}

/-- A punctured surface has charts in the plane. -/
theorem nonempty_chartedSpace (hS : IsPuncturedSurface ι g n) :
    Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin 2)) S) := by
  obtain ⟨e⟩ := hS.1.nonempty_homeomorph_closedModel
  have := hS.isOfType.pathConnectedSpace
  have : Nonempty S := PathConnectedSpace.nonempty
  let _ := (e.isOpenEmbedding.comp hS.2.1).singletonChartedSpace
  exact ⟨ChartedSpace.comp _ (Canon.HandlebodyProfile.Surface g) S⟩

/-- A homeomorphism isotopic to the identity in the group of all homeomorphisms. -/
theorem isotopicB_refl_of_isotopicThrough {h : S ≃ₜ S} (H : Homeomorph.IsotopicThrough ⊤ h 1) :
    h.IsotopicB (Homeomorph.refl S) := by
  obtain ⟨F⟩ := H
  exact ⟨⟨F.toHomotopy, fun t => (F.prop t).elim fun k hk =>
    (congrArg (fun f : C(S, S) => IsHomeomorph f) hk.2).mp k.isHomeomorph⟩⟩

/-- **Closed surfaces.** Equivariant homeomorphisms cover homeomorphisms isotopic to the
identity. -/
theorem isotopicB_refl_of_closed {X G : Type*} [TopologicalSpace X] [Group G] [MulAction G X]
    [SimplyConnectedSpace X] {p : X → S} (hp : IsQuotientCoveringMap p G) (hS : IsOfType S g 0 0)
    (hg : 1 ≤ g) {H : X ≃ₜ X} {h : S ≃ₜ S} (hH : ∀ (γ : G) x, H (γ • x) = γ • H x)
    (hh : ∀ x, p (H x) = h (p x)) : h.IsotopicB (Homeomorph.refl S) := by
  have := hS.pathConnectedSpace
  obtain ⟨x₀⟩ : Nonempty X := PathConnectedSpace.nonempty
  let q : Path (h (p x₀)) (p x₀) := PathConnectedSpace.somePath _ _
  obtain ⟨δ, hδ⟩ := hp.exists_deckEquiv_map (ψ := (h : C(S, S))) H.continuous hh
    (θ := MonoidHom.id G) hH ⟨x₀, rfl⟩ q
  exact isotopicB_refl_of_isotopicThrough <|
    hS.isotopicThrough_one_of_conj hg h q ((hp.deckEquiv ⟨x₀, rfl⟩).symm δ) fun a =>
      (hp.deckEquiv ⟨x₀, rfl⟩).injective (by
        rw [MulAut.conj_apply, map_mul, map_mul, map_inv, MulEquiv.apply_symm_apply]
        exact hδ a)

/-- **The universal cover** of a punctured surface, on which equivariant homeomorphisms cover
homeomorphisms isotopic to the identity. -/
theorem exists_cover (hS : IsPuncturedSurface ι g n) (hgn : ¬ (g = 0 ∧ n ≤ 2)) :
    ∃ (X : Type) (_ : TopologicalSpace X) (G : Type) (_ : Group G) (_ : MulAction G X)
      (_ : SimplyConnectedSpace X) (p : X → S), IsQuotientCoveringMap p G ∧
      ∀ (H : X ≃ₜ X) (h : S ≃ₜ S), (∀ (γ : G) x, H (γ • x) = γ • H x) → (∀ x, p (H x) = h (p x)) →
        h.IsotopicB (Homeomorph.refl S) := by
  have hT := hS.isOfType
  have : T2Space S := hT.t2Space
  have := hT.pathConnectedSpace
  have := hT.locallyPathConnectedSpace
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨x₀⟩ := (inferInstance : Nonempty S)
    obtain ⟨X, tX, act, p, hp, e, he⟩ :=
      exists_isQuotientCoveringMap_fundamentalGroupToMulOpposite_eq
        (G := (FundamentalGroup S x₀)ᵐᵒᵖ) (MulEquiv.opOp (FundamentalGroup S x₀)).toMonoidHom
        hT.semilocallySimplyConnected
    have : SimplyConnectedSpace X := hp.simplyConnectedSpace_of_bijective e
      (by rw [he]; exact (MulEquiv.opOp _).bijective)
    exact ⟨X, tX, _, inferInstance, act, inferInstance, p, hp, fun H h hH hh =>
      isotopicB_refl_of_closed hp hT (by omega) hH hh⟩
  · obtain ⟨E, T₀, -⟩ := hT.exists_idealTriangulation_glued hn (by omega)
    obtain ⟨G, C, _, _, _, X, tX, act, _, p, cusp, T, -⟩ :=
      FareySet.IdealTriangulation.exists_lift_of_surface T₀
    exact ⟨X, tX, G, inferInstance, act, inferInstance, p, T.isQuotientCoveringMap,
      fun H h hH hh => (T.isotopicB_refl_of_commute (T.exists_ne_one_smul_eq_of_isOfType hT) h H
        (fun x => (hh x).symm) hH).symm⟩

/-- **Lifts.** Isotopic homeomorphisms have lifts to the universal cover which act in the same way
on the deck group. -/
theorem exists_lifts {X G : Type*} [TopologicalSpace X] [Group G] [MulAction G X]
    [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] {p : X → S}
    (hp : IsQuotientCoveringMap p G) {φ ψ : S ≃ₜ S} (h : φ.IsotopicB ψ) :
    ∃ (Φ Ψ : X ≃ₜ X) (θ : G ≃* G), (∀ x, p (Φ x) = φ (p x)) ∧ (∀ x, p (Ψ x) = ψ (p x)) ∧
      (∀ γ x, Φ (γ • x) = θ γ • Φ x) ∧ ∀ γ x, Ψ (γ • x) = θ γ • Ψ x := by
  have := hp.toContinuousConstSMul
  obtain ⟨x₀⟩ : Nonempty X := PathConnectedSpace.nonempty
  obtain ⟨Φ, θ, hΦ, hθ⟩ := hp.exists_lift_homeomorph φ
  obtain ⟨Ψ, η, hΨ, hη⟩ := hp.exists_lift_homeomorph ψ
  have hθ' : ∀ γ x, Φ.symm (γ • x) = θ.symm γ • Φ.symm x := fun γ x => Φ.injective (by
    rw [hθ, Φ.apply_symm_apply, Φ.apply_symm_apply, MulEquiv.apply_symm_apply])
  obtain ⟨F⟩ := ((Homeomorph.IsotopicB.refl φ.symm).trans_homeomorph h).homotopic
  obtain ⟨a, ha⟩ := hp.exists_forall_eq_conj_of_homotopy F.toContinuousMap
    (fun y => (F.apply_zero y).trans (φ.apply_symm_apply y)) (Ψ := fun x => Ψ (Φ.symm x))
    (θ := fun γ => η (θ.symm γ)) (by fun_prop)
    (fun x => by
      refine Eq.trans ?_ (F.apply_one (p x)).symm
      change p (Ψ (Φ.symm x)) = ψ (φ.symm (p x))
      rw [hΨ, ← φ.symm_apply_apply (p (Φ.symm x)), ← hΦ, Φ.apply_symm_apply])
    fun γ x => by rw [hθ', hη]
  refine ⟨Φ, Ψ.trans (Homeomorph.smul a⁻¹), θ, hΦ, fun x => (hp.map_smul _).trans (hΨ x), hθ,
    fun γ x => ?_⟩
  have := ha (θ γ)
  rw [MulEquiv.symm_apply_apply] at this
  simp only [Homeomorph.trans_apply, Homeomorph.smul_apply, hη, this, smul_smul]
  congr 1
  group

/-- **The flat cover** of a pair of foliations on a given universal cover, stretched by each lift of
the square of a map which stretches the pair.  Its quarters lie over those of a flat model of the
surface. -/
theorem exists_flatModel_cover {X G : Type} [TopologicalSpace X] [Group G] [MulAction G X]
    [SimplyConnectedSpace X] {p : X → S} (hp : IsQuotientCoveringMap p G)
    (hS : IsPuncturedSurface ι g n) (hgn : ¬ (g = 0 ∧ n ≤ 2)) {F : TransverseMeasuredFoliations ι}
    {φ : S ≃ₜ S} {c : ℝ} (hc : 1 < c) (hφ : F.IsStretchedBy φ c) :
    ∃ (M : FlatModel S) (D : FlatCover G X), M.charts = F.charts ∧
      D.charts = liftCharts p F.charts ∧ D.IsIrreducible ∧
      (∀ (Φ : X ≃ₜ X) (θ : G ≃* G), (∀ x, p (Φ x) = φ (φ (p x))) →
        (∀ γ x, Φ (γ • x) = θ γ • Φ x) →
        D.IsStretch Φ θ (c ^ 2) ∧ D.IsStretch Φ.symm θ.symm (c ^ 2)⁻¹) ∧
      (2 < 2 * g + n → Nonempty D.Special) ∧ D.radius = M.radius ∧
      ∀ q, ∃ q', (D.point q).map p = M.point q' ∧
        ∀ k, ∀ z ∈ quarterDisc D.radius, p (D.quarter q k z) = M.quarter q' k z := by
  obtain ⟨M, hM, hM', hns, hns', hnl, hnl', hMF, -, hpunct⟩ := exists_flatModel_stretch hS hc hφ
  obtain ⟨hT, hι, hfin, -⟩ := id hS
  have := hT.t2Space
  have := hT.compactSpace
  have : T2Space S := hι.isEmbedding.t2Space
  have : LocallyCompactSpace S := hι.locallyCompactSpace
  have := hS.isOfType.locallyPathConnectedSpace
  have : SecondCountableTopology S := hS.isOfType.isTopologicalManifold.secondCountableTopology
  have hcov : IsCoveringMap p := hp.isCoveringMap
  have := hp.toContinuousConstSMul
  have := Covering.t2Space hcov
  have : LocallyPathConnectedSpace X := hcov.locallyPathConnectedSpace
  have : LocallyCompactSpace X := hcov.locallyCompactSpace_of_t2Space
  have : Countable G := hp.countable_group
  obtain ⟨_⟩ := nonempty_chartedSpace hS
  have hδ : ∀ q, M.point q = none → ∀ m : ℤ, M.starDeck hp q ^ m = 1 → m = 0 := fun q hq m hm =>
    M.starDeck_zpow_eq_one hp hS (by omega) (M.exists_puncture_tendsto hι hfin hq) hm
  have h1 := M.cover_noSaddle hp hδ hns
  have h2 := M.cover_rotate_noSaddle hp hδ hns'
  have h3 := M.cover_noInvariantLeaf hp hδ hnl
  have h4 := M.cover_rotate_noInvariantLeaf hp hδ hnl'
  have hc2 : c ^ 2 ≠ 0 := by positivity
  refine ⟨M, M.cover hp hδ, hMF, congrArg (liftCharts p) hMF, ⟨h1, h3,
    FlatCover.isMinimal_of_noSaddle h1 h3, h2, h4, FlatCover.isMinimal_of_noSaddle h2 h4⟩,
    fun Φ θ hΦ hθ => ⟨M.cover_isStretch hp hδ hM hΦ hθ hc2, M.cover_isStretch hp hδ hM'
      (fun x => ?_) (fun γ x => ?_) (inv_ne_zero hc2)⟩, fun hgn' => ?_, rfl, fun q => ⟨q.1, ?_,
      fun k z hz => M.map_liftQuarter hp q k hz⟩⟩
  · rw [← (φ.trans φ).symm_apply_apply (p (Φ.symm x))]
    exact congrArg _ ((hΦ _).symm.trans (by rw [Φ.apply_symm_apply]))
  · apply Φ.injective
    rw [Φ.apply_symm_apply, hθ, MulEquiv.apply_symm_apply, Φ.apply_symm_apply]
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · by_contra hne
      rw [not_nonempty_iff] at hne
      obtain ⟨x₀⟩ : Nonempty X := PathConnectedSpace.nonempty
      obtain ⟨a, b, hab⟩ := hS.isOfType.exists_not_commute_fundamentalGroup (by omega) (p x₀)
      let E := hp.fundamentalGroupEquiv (x := p x₀) ⟨x₀, rfl⟩
      exact hab (E.injective (MulOpposite.unop_injective (by
        simp only [map_mul, MulOpposite.unop_mul]
        exact (M.cover hp hδ).commute_of_isEmpty_special _ _)))
    · obtain ⟨y, hy⟩ := (Set.ncard_pos hS.2.2.1).1 (hS.2.2.2.symm ▸ hn)
      obtain ⟨q, -⟩ := (hpunct y).1 hy
      exact ⟨⟨q, QuotientGroup.mk 1⟩⟩
  · rw [← (M.starLift_spec hp q.1).2.2.2.1]
    exact (Option.map_map _ _ _).trans
      (congrArg (Option.map · _) (funext fun x => hp.map_smul _))

/-- The flat cover of a pair of foliations, stretched by a lift of the square of a map which
stretches the pair. -/
theorem exists_flatCover {X G : Type} [TopologicalSpace X] [Group G] [MulAction G X]
    [SimplyConnectedSpace X] {p : X → S} (hp : IsQuotientCoveringMap p G)
    (hS : IsPuncturedSurface ι g n) (hgn : ¬ (g = 0 ∧ n ≤ 2)) {F : TransverseMeasuredFoliations ι}
    {φ : S ≃ₜ S} {c : ℝ} (hc : 1 < c) (hφ : F.IsStretchedBy φ c) {Φ : X ≃ₜ X} {θ : G ≃* G}
    (hΦ : ∀ x, p (Φ x) = φ (φ (p x))) (hθ : ∀ γ x, Φ (γ • x) = θ γ • Φ x) :
    ∃ D : FlatCover G X, D.charts = liftCharts p F.charts ∧ D.IsIrreducible ∧
      D.IsStretch Φ θ (c ^ 2) ∧ D.IsStretch Φ.symm θ.symm (c ^ 2)⁻¹ := by
  obtain ⟨-, D, -, hD, P, h, -⟩ := exists_flatModel_cover hp hS hgn hc hφ
  exact ⟨D, hD, P, h Φ θ hΦ hθ⟩

end FurtherTheorems.PseudoAnosov
