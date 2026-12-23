/-
No pair of measured foliations of a sphere with at most two punctures is stretched.
-/
import Canon.Bridge.Proofs.Surface.FlatCover.Universal
import Canon.Lemmas.Surface.FlatCover.Minimal
import Canon.Lemmas.Surface.FlatCover.Stretched
import Canon.Lemmas.Surface.FlatCover.SphereDevelopment
import Canon.Lemmas.Surface.PlaneCylinderType
import Canon.Lemmas.TwistedAlexander.CircleProduct
import Canon.Lemmas.Surface.DiscTheorem
import Canon.Lemmas.Surface.PuncturedType

/-!
# Spheres with at most two punctures

On the annulus the deck group is commutative, so a deck transformation fixing a cusp over one
puncture fixes the only such cusp over the other, against uniqueness of the fixed cusp.  On the
sphere and the plane a stretched pair has a singular point, as simply connected surfaces do; a
power of the map fixes it, and removing it leaves a sphere with one puncture more.

* `Surface.TransverseMeasuredFoliations.IsStretchedBy.pow`: powers stretch.
* `Surface.TransverseMeasuredFoliations.removePoint`: a singular point becomes a puncture.
* `Surface.IsPuncturedSurface.not_isStretchedBy_of_sphere`: no stretched pair.
-/

open Filter Topology Set

namespace Surface

variable {S Sbar : Type} [TopologicalSpace S] [TopologicalSpace Sbar] {ι : S → Sbar}

namespace TransverseMeasuredFoliations

variable {F : TransverseMeasuredFoliations ι} {φ ψ : S ≃ₜ S} {c d : ℝ}

/-- A stretch map keeps regular points regular. -/
theorem IsStretchedBy.map_notMem (h : F.IsStretchedBy φ c) {x : S} (hx : x ∉ F.singular) :
    φ x ∉ F.singular := fun hm => by
  rw [← h.1] at hm
  obtain ⟨y, hy, e⟩ := hm
  exact hx (φ.injective e ▸ hy)

/-- Stretch maps of one pair compose. -/
theorem IsStretchedBy.trans (h : F.IsStretchedBy φ c) (h' : F.IsStretchedBy ψ d) :
    F.IsStretchedBy (φ.trans ψ) (c * d) := by
  refine ⟨by rw [show ⇑(φ.trans ψ) = ψ ∘ φ from rfl, image_comp, h.1, h'.1], fun e he e' he' x hx hx' => ?_⟩
  obtain ⟨e₁, he₁, hφx⟩ := F.exists_chart (φ x)
    (h.map_notMem fun hs => Set.disjoint_left.1 (F.disjoint_singular e he) hx hs)
  obtain ⟨σ, τ, a, b, hev⟩ := h.2 e he e₁ he₁ x hx hφx
  obtain ⟨σ', τ', a', b', hev'⟩ := h'.2 e₁ he₁ e' he' (φ x) hφx hx'
  refine ⟨σ' * σ, τ' * τ, (σ' : ℤ) * d * a + a', (τ' : ℤ) * d⁻¹ * b + b', ?_⟩
  filter_upwards [hev, φ.continuous.continuousAt.eventually hev'] with w hw hw'
  simp only [Homeomorph.trans_apply]
  rw [hw'.1, hw'.2, hw.1, hw.2, mul_inv, Units.val_mul, Units.val_mul]
  push_cast
  constructor <;> ring

/-- The positive powers of a stretch map stretch. -/
theorem IsStretchedBy.pow (h : F.IsStretchedBy φ c) {k : ℕ} (hk : 1 ≤ k) :
    F.IsStretchedBy (φ ^ k) (c ^ k) := by
  induction k, hk using Nat.le_induction with
  | base => simpa using h
  | succ k _ ih =>
    rw [pow_succ φ, pow_succ' c]
    exact h.trans ih

variable (F) (U : TopologicalSpace.Opens S)

/-- The pair on an open set which misses singular points only: these become punctures. -/
noncomputable def removePoint (hU : (U : Set S)ᶜ ⊆ F.singular) (hne : Nonempty U) :
    TransverseMeasuredFoliations fun x : U => ι x where
  t2Space := F.t2Space
  isOpenEmbedding := F.isOpenEmbedding.comp U.2.isOpenEmbedding_subtypeVal
  finite_punctures := by
    refine (F.finite_punctures.union (F.finite_singular.image ι)).subset fun y hy => ?_
    by_cases hy' : y ∈ range ι
    · obtain ⟨x, rfl⟩ := hy'
      exact Or.inr (mem_image_of_mem ι (hU fun hx => hy ⟨⟨x, hx⟩, rfl⟩))
    · exact Or.inl hy'
  singular := Subtype.val ⁻¹' F.singular
  charts := (fun e => e.subtypeRestr hne) '' F.charts
  finite_singular := F.finite_singular.preimage Subtype.val_injective.injOn
  disjoint_singular := by
    rintro _ ⟨e, he, rfl⟩
    rw [OpenPartialHomeomorph.subtypeRestr_source]
    exact (F.disjoint_singular e he).preimage _
  exists_chart x hx := by
    obtain ⟨e, he, hxe⟩ := F.exists_chart x hx
    exact ⟨_, mem_image_of_mem _ he, by rwa [OpenPartialHomeomorph.subtypeRestr_source]⟩
  compatible := by
    rintro _ ⟨e, he, rfl⟩ _ ⟨e', he', rfl⟩ x hx
    rw [OpenPartialHomeomorph.subtypeRestr_source,
      OpenPartialHomeomorph.subtypeRestr_source] at hx
    obtain ⟨σ, c, h⟩ := F.compatible e he e' he' x hx
    exact ⟨σ, c, continuous_subtype_val.continuousAt.eventually h⟩
  prongs q hq := by
    have hmem : q ∈ ι '' F.singular ∪ (range ι)ᶜ := by
      by_cases hq' : q ∈ range ι
      · obtain ⟨x, rfl⟩ := hq'
        refine Or.inl (mem_image_of_mem ι ?_)
        rcases hq with ⟨y, hy, e⟩ | hy
        · exact F.isOpenEmbedding.injective e ▸ hy
        · exact hU fun hx => hy ⟨⟨x, hx⟩, rfl⟩
      · exact Or.inr hq'
    obtain ⟨p, h, hp, hp3, hqs, hq0, hf⟩ := F.prongs q hmem
    refine ⟨p, h, hp, fun hs => hp3 ?_, hqs, hq0, ?_⟩
    · obtain ⟨y, hy, rfl⟩ := hs
      exact mem_image_of_mem ι hy
    · rintro _ ⟨e, he, rfl⟩ x hx hxh
      rw [OpenPartialHomeomorph.subtypeRestr_source] at hx
      obtain ⟨a, ha⟩ := hf e he x hx hxh
      exact ⟨a, continuous_subtype_val.continuousAt.eventually ha⟩

variable {F U}

/-- A stretch map preserving the open set stretches the pair on it. -/
theorem IsStretchedBy.removePoint (h : F.IsStretchedBy φ c) (hU : (U : Set S)ᶜ ⊆ F.singular)
    (hne : Nonempty U) (hφ : ∀ x, x ∈ U ↔ φ x ∈ U) :
    (F.removePoint U hU hne).IsStretchedBy (φ.subtype hφ) c := by
  refine ⟨?_, ?_⟩
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact h.1.subset (mem_image_of_mem φ hx)
    · intro hy
      obtain ⟨x, hx, e⟩ := h.1.symm.subset hy
      exact ⟨⟨x, (hφ x).2 (e ▸ y.2)⟩, hx, Subtype.ext e⟩
  · rintro _ ⟨e, he, rfl⟩ _ ⟨e', he', rfl⟩ x hx hx'
    rw [OpenPartialHomeomorph.subtypeRestr_source] at hx hx'
    obtain ⟨σ, τ, a, b, hev⟩ := h.2 e he e' he' x hx hx'
    exact ⟨σ, τ, a, b, continuous_subtype_val.continuousAt.eventually hev⟩

end TransverseMeasuredFoliations

variable [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] in
/-- The deck group of a cover of an annulus is commutative. -/
theorem IsPuncturedSurface.deck_commute_of_annulus {X G : Type} [TopologicalSpace X] [Group G]
    [MulAction G X] [SimplyConnectedSpace X] {p : X → S} (hp : IsQuotientCoveringMap p G)
    (hS : IsPuncturedSurface ι 0 2) (a b : G) : a * b = b * a := by
  obtain ⟨e⟩ := nonempty_homeomorph_of_isOfType hS.isOfType isOfType_circle_prod_real
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  obtain ⟨z, hz⟩ := AlgebraicTopology.exists_forall_mem_zpowers_fundamentalGroup_circle_prod (F := ℝ) (e (p x₀))
  let E := hp.fundamentalGroupEquiv (x := p x₀) ⟨x₀, rfl⟩
  have hinj := (FundamentalGroup.map_homeomorph_bijective e (p x₀)).1
  have hcomm : ∀ u v : FundamentalGroup S (p x₀), u * v = v * u := fun u v => hinj (by
    rw [map_mul, map_mul]
    obtain ⟨i, hi⟩ := hz (FundamentalGroup.map ⟨e, e.continuous⟩ (p x₀) u)
    obtain ⟨j, hj⟩ := hz (FundamentalGroup.map ⟨e, e.continuous⟩ (p x₀) v)
    rw [← hi, ← hj, ← zpow_add, ← zpow_add, add_comm])
  refine MulOpposite.op_injective (E.symm.injective ?_)
  simp only [MulOpposite.op_mul, map_mul]
  exact hcomm _ _

/-- A deck transformation commuting with one which fixes a cusp carries it to a cusp which that
one fixes. -/
theorem FlatCover.exists_fixes_of_commute {X G : Type} [TopologicalSpace X] [Group G]
    [MulAction G X] {D : FlatCover G X} {γ δ : G} (hcomm : γ * δ = δ * γ) {q : D.Special}
    (hq : D.point q = none) (hfix : D.Fixes γ q) :
    ∃ q' s, D.point q' = none ∧ D.Fixes γ q' ∧
      ∀ k, ∀ z ∈ quarterDisc D.radius, δ • D.quarter q k z = D.quarter q' (k + s) z := by
  obtain ⟨q', s, -, hp, hmv⟩ := D.smul_quarter δ q
  obtain ⟨t, ht⟩ := hfix
  refine ⟨q', s, by rw [hp, hq, Option.map_none], ⟨t, fun k z hz => ?_⟩, hmv⟩
  have h1 := hmv (k - s) z hz
  rw [sub_add_cancel] at h1
  rw [← h1, ← mul_smul, hcomm, mul_smul, ht _ z hz, hmv _ z hz]
  ring_nf

/-- An annulus has no stretched pair. -/
theorem IsPuncturedSurface.not_isStretchedBy_of_annulus (hS : IsPuncturedSurface ι 0 2)
    {F : TransverseMeasuredFoliations ι} {φ : S ≃ₜ S} {c : ℝ} (hc : 1 < c) :
    ¬ F.IsStretchedBy φ c := fun hφ => by
  obtain ⟨X, tX, G, gG, act, p, hp, hsc, hlpc, ht2, htf, D, Φ, θ, -, -, -, hns, hns', hnl,
    hnl', hpunct, -⟩ := hS.exists_flatCover_stretch_of_ne_plane (by omega) hc hφ
  have := hp.toContinuousConstSMul
  have := F.t2Space
  have P : D.IsIrreducible := ⟨hns, hnl, FlatCover.isMinimal_of_noSaddle hns hnl, hns', hnl',
    FlatCover.isMinimal_of_noSaddle hns' hnl'⟩
  obtain ⟨y₁, y₂, hy, hrange⟩ := Set.ncard_eq_two.1 hS.2.2.2
  obtain ⟨q₁, hq₁, γ₁, hγ₁, hf₁, hl₁⟩ := hpunct y₁ (hrange.symm.subset (Or.inl rfl))
  obtain ⟨q₂, hq₂, γ₂, hγ₂, hf₂, hl₂⟩ := hpunct y₂ (hrange.symm.subset (Or.inr rfl))
  obtain ⟨q', s, hq', hf', hmv⟩ := FlatCover.exists_fixes_of_commute
    (hS.deck_commute_of_annulus hp γ₁ γ₂) hq₁ hf₁
  obtain rfl := FlatCover.eq_of_fixes P (not_isOfFinOrder_of_isMulTorsionFree hγ₁) hq₁ hf₁ hq' hf'
  obtain rfl := FlatCover.eq_of_fixes P (not_isOfFinOrder_of_isMulTorsionFree hγ₂) hq₁ ⟨s, hmv⟩
    hq₂ hf₂
  exact hy (tendsto_nhds_unique hl₁ hl₂)

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] in
/-- A sphere or a plane is simply connected. -/
theorem IsPuncturedSurface.simplyConnectedSpace_of_sphere {n : ℕ}
    (hS : IsPuncturedSurface ι 0 n) (hn : n ≤ 1) : SimplyConnectedSpace S := by
  interval_cases n
  · obtain ⟨e⟩ := hS.isOfType.nonempty_homeomorph_standard
    have : SimplyConnectedSpace (standard 0) := by
      rw [standard_zero]
      exact EuclideanSpace.simplyConnectedSpace_sphere le_rfl
    exact e.toHomotopyEquiv.simplyConnectedSpace
  · obtain ⟨e⟩ := nonempty_homeomorph_of_isOfType hS.isOfType isOfType_complex
    have : SimplyConnectedSpace ℂ := inferInstance
    exact e.toHomotopyEquiv.simplyConnectedSpace

/-- **No stretched pair on a sphere with at most two punctures.** -/
theorem IsPuncturedSurface.not_isStretchedBy_of_sphere {n : ℕ} (hn : n ≤ 2) :
    ∀ {S Sbar : Type} [TopologicalSpace S] [TopologicalSpace Sbar]
      [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] {ι : S → Sbar},
      IsPuncturedSurface ι 0 n → ∀ {F : TransverseMeasuredFoliations ι} {φ : S ≃ₜ S} {c : ℝ},
        1 < c → ¬ F.IsStretchedBy φ c := by
  induction hk : 2 - n generalizing n with
  | zero =>
    obtain rfl : n = 2 := by omega
    intro S Sbar _ _ _ ι hS F φ c hc
    exact hS.not_isStretchedBy_of_annulus hc
  | succ k ih =>
    intro S Sbar _ _ _ ι hS F φ c hc hφ
    have := hS.1.compactSpace
    have := F.t2Space
    have := hS.simplyConnectedSpace_of_sphere (by omega)
    have := hS.isOfType.locallyPathConnectedSpace
    have : T2Space S := hS.2.1.isEmbedding.t2Space
    obtain ⟨x, hx⟩ := F.singular_nonempty fun y hy z hz => by
      have hone : (range ι)ᶜ.ncard ≤ 1 := hS.2.2.2.le.trans (by omega)
      exact (Set.ncard_le_one_iff_eq hS.2.2.1).1 hone |>.elim (fun e => absurd hy (by simp [e]))
        fun ⟨w, e⟩ => (e.subset hy).trans (e.subset hz).symm
    -- a power of the map fixes the singular point
    obtain ⟨m, hm, hfix⟩ : ∃ m : ℕ, 1 ≤ m ∧ (φ ^ m) x = x := by
      have hit : ∀ j : ℕ, (φ ^ j) x ∈ F.singular := fun j => by
        induction j with
        | zero => exact hx
        | succ j ih =>
          rw [pow_succ']
          exact hφ.1.subset (mem_image_of_mem φ ih)
      obtain ⟨a, -, b, -, hab, heq⟩ := Set.infinite_univ.exists_lt_map_eq_of_mapsTo
        (f := fun j : ℕ => (φ ^ j) x) (fun j _ => hit j) F.finite_singular
      refine ⟨b - a, by omega, (φ ^ a).injective ?_⟩
      show (φ ^ a * φ ^ (b - a)) x = (φ ^ a) x
      rw [← pow_add, Nat.add_sub_cancel' hab.le]
      exact heq.symm
    let U : TopologicalSpace.Opens S :=
      ⟨{y | y ∉ ({x} : Finset S)}, (Finset.finite_toSet {x}).isClosed.isOpen_compl⟩
    have hsub : (U : Set S)ᶜ ⊆ F.singular := fun y hy => by
      obtain rfl : y = x := by simpa [U] using hy
      exact hx
    have hS' : IsPuncturedSurface (fun y : U => ι y) 0 (n + 1) := by
      obtain ⟨hbar, hι, hfin, hcard⟩ := hS
      have hr : (range fun y : U => ι y)ᶜ = (range ι)ᶜ ∪ ι '' {x} := by
        ext z
        constructor
        · intro hz
          by_cases hz' : z ∈ range ι
          · obtain ⟨y, rfl⟩ := hz'
            refine Or.inr (mem_image_of_mem ι ?_)
            by_contra hy
            exact hz ⟨⟨y, by simpa [U] using hy⟩, rfl⟩
          · exact Or.inl hz'
        · rintro (hz | ⟨_, rfl, rfl⟩) ⟨⟨y, hy⟩, e⟩
          · exact hz ⟨y, e⟩
          · exact hy (Finset.mem_singleton.2 (hι.injective e))
      refine ⟨hbar, hι.comp U.2.isOpenEmbedding_subtypeVal, hr ▸ hfin.union (toFinite _), ?_⟩
      rw [hr, Set.ncard_union_eq ?_ hfin (toFinite _), hcard, image_singleton, ncard_singleton]
      exact Set.disjoint_left.2 fun z hz ⟨y, _, e⟩ => hz ⟨y, e⟩
    have hne : Nonempty U := hS'.isOfType.connectedSpace.toNonempty
    have hU : ∀ y, y ∈ U ↔ (φ ^ m) y ∈ U := fun y => by
      show y ∉ ({x} : Finset S) ↔ (φ ^ m) y ∉ ({x} : Finset S)
      rw [Finset.mem_singleton, Finset.mem_singleton]
      exact not_congr ⟨fun h => by rw [h, hfix], fun h => (φ ^ m).injective (h.trans hfix.symm)⟩
    exact ih (n := n + 1) (by omega) (by omega) hS' (one_lt_pow₀ hc (by omega))
      ((hφ.pow hm).removePoint hsub hne hU)

end Surface
