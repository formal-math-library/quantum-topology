/-
Topological coordinates of strata near interior points.
-/
import Canon.Lemmas.DefectTQFT.SmoothSphere.Basic
import Canon.Lemmas.OrientedStratified.Inner
import Canon.Lemmas.OrientedStratified.Isotopy

/-!
# Topological coordinates and isomorphisms

Topological coordinates of a stratum can be read in any chart, isomorphisms of stratified manifolds
carry them along, and near an interior point those of a manifold with boundary are those of its
interior.

## Main results

* `OrientedStratified.Stratification.HasTopCoordinates.exists_of_mem_charts`
* `OrientedStratified.Stratification.hasTopCoordinates_iff_of_isIsoAt`
* `OrientedStratified.Stratification.hasTopCoordinates_inner_iff`
-/

open Set Filter Topology SignedModel
open scoped Manifold ContDiff

universe u

namespace SignedModel

variable {j : ℕ} {C C' : Set (Fin j → ℝ)}

/-- A smooth change of signed coordinates is given, also at the boundary, by a map whose local
degree is the product of the signs. -/
theorem IsSmoothChangeAt.exists_hasLocalDegree {σ : ℤˣ} {f : SignedModel C → SignedModel C'}
    {p : SignedModel C} (h : IsSmoothChangeAt σ f p) :
    ∃ g, IsExtendedBy f p g ∧ HasLocalDegree (σ * (p.1 * (f p).1)) g p.2 := by
  obtain ⟨-, g, hg, hgs, hgd⟩ := h
  let f' : SignedModel (univ : Set (Fin j → ℝ)) → SignedModel (univ : Set (Fin j → ℝ)) :=
    fun q => ((f p).1, ⟨g q.2, trivial⟩)
  have h' : IsSmoothChangeAt σ f' (p.1, ⟨p.2, trivial⟩) :=
    ⟨by simp [KeepsInterior], g, Eventually.of_forall fun _ => ⟨rfl, rfl⟩, hgs, hgd⟩
  obtain ⟨g', hg', hd⟩ := h'.isDegreeChangeAt.2 (by simp)
  refine ⟨g, hg, hd.congr ?_⟩
  have hc : Continuous fun v : Fin j → ℝ =>
      ((p.1, ⟨v, trivial⟩) : SignedModel (univ : Set (Fin j → ℝ))) :=
    continuous_const.prodMk (continuous_id.subtype_mk _)
  filter_upwards [hc.continuousAt.eventually hg'] with v hv
  exact hv.2.symm

end SignedModel

namespace OrientedStratified.Stratification

variable {C : ∀ j, Set (Fin j → ℝ)} {n j : ℕ} {X Y : Type u} [TopologicalSpace X]
  [TopologicalSpace Y] {σ : ℤˣ}

/-- Topological coordinates can be read in any chart of the stratum. -/
theorem HasTopCoordinates.exists_of_mem_charts {S : Stratification C n X} {q : X → Fin j → ℝ}
    {x : X} (h : S.HasTopCoordinates j σ q x)
    {c : OpenPartialHomeomorph (S.stratum j) (SignedModel (C j))}
    (hc : c ∈ (S.strataAtlas j).charts) {hx : x ∈ S.stratum j} (hxc : ⟨x, hx⟩ ∈ c.source) :
    ∃ g, HasLocalDegree (σ * (c ⟨x, hx⟩).1) g (c ⟨x, hx⟩).2 ∧
      ∀ᶠ y : S.stratum j in 𝓝 ⟨x, hx⟩, q y = g (c y).2 := by
  obtain ⟨_, c₀, hc₀, hxc₀, g, hg, hq⟩ := h
  have hback (y : S.stratum j) (hy : y ∈ c.source) : (c.symm ≫ₕ c₀) (c y) = c₀ y := by
    show c₀ (c.symm (c y)) = c₀ y
    rw [c.left_inv hy]
  obtain ⟨k, hk, hkd⟩ := (((S.strataAtlas j).compatible c hc c₀ hc₀).1 (c ⟨x, hx⟩)
    ⟨c.map_source hxc, by
      show c.symm (c ⟨x, hx⟩) ∈ c₀.source
      rwa [c.left_inv hxc]⟩ : IsSmoothChangeAt 1 _ _).exists_hasLocalDegree
  rw [hback _ hxc] at hkd
  have hkx : k (c ⟨x, hx⟩).2 = (c₀ ⟨x, hx⟩).2 := by
    rw [← hk.apply_eq, hback _ hxc]
  refine ⟨g ∘ k, ?_, ?_⟩
  · have h1 := hkd.comp (hkx.symm ▸ hg)
    have h2 : 1 * ((c ⟨x, hx⟩).1 * (c₀ ⟨x, hx⟩).1) * (σ * (c₀ ⟨x, hx⟩).1) =
        σ * (c ⟨x, hx⟩).1 := by
      calc _ = σ * (c ⟨x, hx⟩).1 * ((c₀ ⟨x, hx⟩).1 * (c₀ ⟨x, hx⟩).1) := by
            rw [one_mul]
            ac_rfl
        _ = _ := by rw [Int.units_mul_self, mul_one]
    rwa [h2] at h1
  · filter_upwards [hq, c.open_source.mem_nhds hxc, (c.continuousAt hxc).eventually hk]
      with y h1 h2 h3
    rw [h1, Function.comp_apply, ← h3.2, hback y h2]

/-- Isomorphisms carry topological coordinates of the strata along. -/
theorem hasTopCoordinates_iff_of_isIsoAt {S : Stratification C n X} {S' : Stratification C n Y}
    {f : X → Y} {x : X} (h : S.IsIsoAt S' f x) {q : X → Fin j → ℝ} {q' : Y → Fin j → ℝ}
    (hq : ∀ᶠ y in 𝓝 x, y ∈ S.stratum j → q' (f y) = q y) :
    S'.HasTopCoordinates j σ q' (f x) ↔ S.HasTopCoordinates j σ q x := by
  have hmem := mem_stratum_iff h.1.self_of_nhds j
  have hq' (hx : x ∈ S.stratum j) : ∀ᶠ y : S.stratum j in 𝓝 ⟨x, hx⟩, q' (f y) = q y := by
    filter_upwards [continuous_subtype_val.continuousAt.eventually
      (show ∀ᶠ y in 𝓝 ((⟨x, hx⟩ : S.stratum j) : X), _ from hq)] with y hy
    exact hy y.2
  constructor
  · intro H
    have hx := hmem.1 H.1
    obtain ⟨φ, hφ, hφi⟩ := h.2 j hx
    have hφc := hφi.continuousAt
    obtain ⟨e, he, e', he', hxe, hm, heq⟩ := hφi
    have hφx : φ ⟨x, hx⟩ = ⟨f x, hmem.2 hx⟩ := Subtype.ext hφ.self_of_nhds
    obtain ⟨g, hg, hgq⟩ := H.exists_of_mem_charts he' (hφx ▸ hm hxe)
    have hex : e' ⟨f x, hmem.2 hx⟩ = e ⟨x, hx⟩ := hφx ▸ heq hxe
    rw [← hφx] at hgq
    refine ⟨hx, e, he, hxe, g, hex ▸ hg, ?_⟩
    filter_upwards [hφ, hq' hx, hφc.eventually hgq, e.open_source.mem_nhds hxe]
      with y h1 h2 h3 h4
    rw [← h2, ← h1, h3, show e' (φ y) = e y from heq h4]
  · intro H
    have hx := H.1
    obtain ⟨φ, hφ, hφi⟩ := h.2 j hx
    obtain ⟨ψ, hψ, hψx, hright, -⟩ := hφi.exists_inverse
    obtain ⟨e, he, e', he', hxe, hm, heq⟩ := hφi
    obtain ⟨g, hg, hgq⟩ := H.exists_of_mem_charts he hxe
    have hφx : φ ⟨x, hx⟩ = ⟨f x, hmem.2 hx⟩ := Subtype.ext hφ.self_of_nhds
    have hex : e' ⟨f x, hmem.2 hx⟩ = e ⟨x, hx⟩ := hφx ▸ heq hxe
    have ht : Tendsto ψ (𝓝 (φ ⟨x, hx⟩)) (𝓝 ⟨x, hx⟩) := by
      simpa only [ContinuousAt, hψx] using hψ.continuousAt
    refine ⟨hmem.2 hx, e', he', hφx ▸ hm hxe, g, hex.symm ▸ hg, ?_⟩
    rw [← hφx]
    filter_upwards [hright, ht.eventually (hφ.and ((hq' hx).and (hgq.and
      (e.open_source.mem_nhds hxe))))] with z h1 ⟨h2, h3, h4, h5⟩
    rw [← h1, h2, h3, h4, show e' (φ (ψ z)) = e (ψ z) from heq h5]

theorem hasTopCoordinates_toFull_iff {S : Stratification halfSpace n X} {h : ∀ x, x ∈ S.interior}
    {h' : ∀ j x, x ∈ interiorPoints (S.strataAtlas j)} {q : X → Fin j → ℝ} {x : X} :
    (S.toFull h h').HasTopCoordinates j σ q x ↔ S.HasTopCoordinates j σ q x := by
  have hmem {c} (hc : c ∈ (S.strataAtlas j).charts) :
      c ≫ₕ innerChange j ∈ ((S.toFull h h').strataAtlas j).charts :=
    MaximalAtlas.trans_mem_pushOn
      (mapsTo_innerChange_source keepsInterior_smoothGroupoid (h' j))
      (toFull_mem_smoothGroupoid j) hc
  have hsrc {c} (hc : c ∈ (S.strataAtlas j).charts) {y : S.stratum j} (hy : y ∈ c.source) :
      y ∈ (c ≫ₕ innerChange j).source :=
    ⟨hy, mapsTo_innerChange_source keepsInterior_smoothGroupoid (h' j) c hc hy⟩
  refine ⟨fun H => ?_, fun ⟨hx, c, hc, hxc, g, hg, hq⟩ =>
    ⟨hx, _, hmem hc, hsrc hc hxc, g, hg, hq⟩⟩
  obtain ⟨c, hc, hxc⟩ := (S.strataAtlas j).exists_mem_source ⟨x, H.1⟩
  obtain ⟨g, hg, hq⟩ := H.exists_of_mem_charts (hmem hc) (hsrc hc hxc)
  exact ⟨H.1, c, hc, hxc, g, hg, hq⟩

/-- Near an interior point the topological coordinates of the strata are those of the interior. -/
theorem hasTopCoordinates_inner_iff {S : Stratification halfSpace n X}
    {hS : ∀ j (x : S.stratum j), x ∈ interiorPoints (S.strataAtlas j) ↔ (x : X) ∈ S.interior}
    {q : S.interior → Fin j → ℝ} {q' : X → Fin j → ℝ} {x : S.interior}
    (h : ∀ᶠ y in 𝓝 x, q y = q' y) :
    (S.inner hS).HasTopCoordinates j σ q x ↔ S.HasTopCoordinates j σ q' x := by
  unfold inner
  exact hasTopCoordinates_toFull_iff.trans
    (hasTopCoordinates_iff_of_isIsoAt (isOrientedIsoAt_comap S Subtype.val _ x).2
      (h.mono fun _ hy _ => hy.symm)).symm

end OrientedStratified.Stratification
