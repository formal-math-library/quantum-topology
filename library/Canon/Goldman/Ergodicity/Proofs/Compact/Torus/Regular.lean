/-
Maximal abelian subspaces and regular elements of compact Lie groups.
-/
import Canon.Goldman.Ergodicity.Proofs.Compact.ExpSurjective
import Canon.Lemmas.Goldman.Ergodicity.MassBound.AdjointBall
import Canon.Lemmas.Goldman.Ergodicity.TwistRank
import Canon.Lemmas.Goldman.LieGroup.CycleForm

/-!
# Maximal abelian subspaces and regular elements

Let `G` be a compact Lie group with an invariant inner product on its Lie algebra, in which a
subspace is abelian when the structure form vanishes on it.  A vector of a maximal abelian
subspace `t` with the least centraliser has centraliser exactly `t`: otherwise a small step in
`t` would lower the dimension of the centraliser.  Maximising the inner product with such a
vector along an orbit conjugates every vector into `t`, so all maximal abelian subspaces are
conjugate.

An element `a` of a connected group is regular when the vectors fixed by `Ad a` form an abelian
subspace.  It then is a maximal one, because `a` lies on a one-parameter subgroup, and regular
elements are those with the least number of fixed vectors, so they form an open set.

## Main results

* `Goldman.CompactErgodicity.exists_regular_vector`: regular vectors.
* `Goldman.CompactErgodicity.exists_chartAd_mem`: conjugation into a maximal abelian subspace.
* `Goldman.CompactErgodicity.exists_map_chartAd_eq`: maximal abelian subspaces are conjugate.
* `Goldman.CompactErgodicity.chartAd_eq_self_of_commute_fixed`: the centraliser of a regular
  element.
* `Goldman.CompactErgodicity.isOpen_regular`: regular elements form an open set.
-/

open Filter Function Module Set LieGroup LieGroup.ChartCalculus
open scoped Manifold ContDiff Topology

noncomputable section

namespace Goldman.CompactErgodicity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G]

/-- The structure form vanishes on the diagonal. -/
theorem structureForm_self (a : E) : structureForm 𝓘(ℝ, E) G a a = 0 := by
  have h : (2 : ℝ) • structureForm 𝓘(ℝ, E) G a a = 0 := by
    rw [two_smul]
    exact add_eq_zero_iff_eq_neg.2 (structureForm_swap _ _ a a)
  exact (smul_eq_zero.1 h).resolve_left two_ne_zero

/-- Every abelian subspace lies in a maximal one. -/
theorem exists_maximalAbelian [FiniteDimensional ℝ E] {s : Submodule ℝ E}
    (hs : ∀ x ∈ s, ∀ y ∈ s, structureForm 𝓘(ℝ, E) G x y = 0) :
    ∃ t : Submodule ℝ E, s ≤ t ∧ (∀ x ∈ t, ∀ y ∈ t, structureForm 𝓘(ℝ, E) G x y = 0) ∧
      ∀ y, (∀ x ∈ t, structureForm 𝓘(ℝ, E) G x y = 0) → y ∈ t := by
  obtain ⟨t, ⟨hst, habel⟩, hmax⟩ := wellFounded_gt.has_min
    {t : Submodule ℝ E | s ≤ t ∧ ∀ x ∈ t, ∀ y ∈ t, structureForm 𝓘(ℝ, E) G x y = 0} ⟨s, le_rfl, hs⟩
  refine ⟨t, hst, habel, fun y hy => by_contra fun hyt => ?_⟩
  refine hmax (t ⊔ Submodule.span ℝ {y}) ⟨hst.trans le_sup_left, fun u hu v hv => ?_⟩
    (left_lt_sup.2 fun h => hyt ((Submodule.span_singleton_le_iff_mem y t).1 h))
  obtain ⟨a, ha, a', ha', rfl⟩ := Submodule.mem_sup.1 hu
  obtain ⟨b, hb, b', hb', rfl⟩ := Submodule.mem_sup.1 hv
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ha'
  obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.1 hb'
  simp [habel a ha b hb, hy a ha, structureForm_swap 𝓘(ℝ, E) G y b, hy b hb, structureForm_self]

section Vectors

variable [FiniteDimensional ℝ E] [T2Space G] [CompactSpace G] [LieGroup 𝓘(ℝ, E) ∞ G]
  (Bc : E →L[ℝ] E →L[ℝ] ℝ)
  (hB : ∀ (k : G) (a b : E), Bc (chartAd 𝓘(ℝ, E) k a) (chartAd 𝓘(ℝ, E) k b) = Bc a b)
  (hpos : ∀ a : E, a ≠ 0 → 0 < Bc a a) {t : Submodule ℝ E}
  (habel : ∀ x ∈ t, ∀ y ∈ t, structureForm 𝓘(ℝ, E) G x y = 0)
  (hmax : ∀ y, (∀ x ∈ t, structureForm 𝓘(ℝ, E) G x y = 0) → y ∈ t)

omit [FiniteDimensional ℝ E] [T2Space G] [CompactSpace G] in
include hB hpos in
/-- A vector that commutes with `v` is fixed along the one-parameter subgroup of `v`. -/
theorem chartAd_oneParameter_apply_of_structureForm_eq_zero {v y : E}
    (hy : structureForm 𝓘(ℝ, E) G v y = 0) {γ : ℝ → G} (h0 : γ 0 = 1)
    (hγ : ∀ w s, HasDerivAt (fun s => chartAd 𝓘(ℝ, E) (γ s) w)
      (-structureForm 𝓘(ℝ, E) G v (chartAd 𝓘(ℝ, E) (γ s) w)) s) (s : ℝ) :
    chartAd 𝓘(ℝ, E) (γ s) y = y := by
  refine eq_of_sub_eq_zero (eq_zero_of_hasDerivAt_skew Bc hpos (-structureForm 𝓘(ℝ, E) G v)
    (fun a b => ?_) (f := fun s => chartAd 𝓘(ℝ, E) (γ s) y - y) (fun r => ?_) (by simp [h0]) s)
  · simp only [neg_apply, map_neg]
    linarith [structureForm_invariant 𝓘(ℝ, E) Bc hB v a b]
  · exact ((hγ y r).sub_const y).congr_deriv (by simp [hy])

include hB hpos habel hmax in
/-- **Regular vectors**: some vector of a maximal abelian subspace has it as centraliser. -/
theorem exists_regular_vector :
    ∃ X ∈ t, ∀ y, structureForm 𝓘(ℝ, E) G X y = 0 ↔ y ∈ t := by
  set β := structureForm 𝓘(ℝ, E) G
  obtain ⟨X, hX⟩ := Nat.sInf_mem (range_nonempty fun X : t => finrank ℝ (β X.1).toLinearMap.ker)
  refine ⟨X, X.2, fun y => ⟨fun hy => ?_, fun hy => habel _ X.2 y hy⟩⟩
  refine hmax y fun x hx => by_contra fun hne => ?_
  have hK : β X.1 (β x y) = 0 := by
    obtain ⟨γ, -, h0, -, -, hd⟩ := exists_oneParameter (G := G) X.1
    have hfix : ∀ z, β X.1 z = 0 → ∀ s, chartAd 𝓘(ℝ, E) (γ s) z = z := fun z hz =>
      chartAd_oneParameter_apply_of_structureForm_eq_zero Bc hB hpos hz h0 hd
    have hc : ∀ s, chartAd 𝓘(ℝ, E) (γ s) (β x y) = β x y := fun s => by
      rw [chartAd_structureForm, hfix x (habel _ X.2 x hx), hfix y hy]
    have h := (hd (β x y) 0).unique ((hasDerivAt_const (0 : ℝ) (β x y)).congr_of_eventuallyEq
      (Eventually.of_forall hc))
    simpa [h0] using h
  have hD : β x y ∉ LinearMap.range (β X.1).toLinearMap := by
    rintro ⟨w, hw⟩
    refine (hpos _ hne).ne' ?_
    have h := structureForm_invariant 𝓘(ℝ, E) Bc hB X.1 w (β x y)
    rw [show structureForm 𝓘(ℝ, E) G X.1 w = β x y from hw, hK] at h
    simpa using h
  have hev := eventually_finrank_ker_lt (T := fun s : ℝ => (β (X.1 + s • x)).toLinearMap)
    (fun v => (show Continuous fun s : ℝ => β (X.1 + s • x) v by fun_prop).tendsto 0)
    (X₀ := y) (by simpa using hy) (D := β x y)
    (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (β x y)).const_add (β X.1 y))
    (by simpa using hD)
  obtain ⟨s, hs⟩ := hev.exists
  have hle : finrank ℝ (β X.1).toLinearMap.ker ≤ finrank ℝ (β (X.1 + s • x)).toLinearMap.ker :=
    hX.trans_le (Nat.sInf_le ⟨⟨X.1 + s • x, t.add_mem X.2 (t.smul_mem _ hx)⟩, rfl⟩)
  rw [zero_smul, add_zero] at hs
  omega

include hB hpos habel hmax in
/-- **Conjugation into a maximal abelian subspace**: every vector has a conjugate in it. -/
theorem exists_chartAd_mem (hsym : ∀ a b : E, Bc a b = Bc b a) (Y : E) :
    ∃ g : G, chartAd 𝓘(ℝ, E) g Y ∈ t := by
  obtain ⟨X, -, hX⟩ := exists_regular_vector Bc hB hpos habel hmax
  set β := structureForm 𝓘(ℝ, E) G
  obtain ⟨g, -, hg⟩ := isCompact_univ.exists_isMaxOn ⟨(1 : G), mem_univ _⟩
    (f := fun g : G => Bc X (chartAd 𝓘(ℝ, E) g Y))
    ((Bc X).continuous.comp (continuous_chartAd.clm_apply continuous_const)).continuousOn
  set Z := chartAd 𝓘(ℝ, E) g Y
  have hv : ∀ v, Bc X (β v Z) = 0 := fun v => by
    obtain ⟨γ, -, h0, -, -, hd⟩ := exists_oneParameter (G := G) v
    have hloc : IsLocalMax (fun s => Bc X (chartAd 𝓘(ℝ, E) (γ s) Z)) 0 :=
      Eventually.of_forall fun s => by
        have h := hg (mem_univ (γ s * g))
        simpa [Z, h0, chartAd_mul] using h
    simpa [h0] using hloc.hasDerivAt_eq_zero ((Bc X).hasFDerivAt.comp_hasDerivAt 0 (hd Z 0))
  refine ⟨g, (hX Z).1 (by_contra fun hne => (hpos _ hne).ne' ?_)⟩
  have h1 := hv (β X Z)
  have h2 := structureForm_invariant 𝓘(ℝ, E) Bc hB Z (β X Z) X
  rw [structureForm_swap _ _ Z X, structureForm_swap _ _ Z (β X Z), map_neg, map_neg, neg_apply,
    hsym (β (β X Z) Z) X, h1, neg_zero, zero_add, neg_eq_zero] at h2
  exact h2

include hB hpos habel hmax in
/-- **Maximal abelian subspaces are conjugate.** -/
theorem exists_map_chartAd_eq (hsym : ∀ a b : E, Bc a b = Bc b a) {t' : Submodule ℝ E}
    (habel' : ∀ x ∈ t', ∀ y ∈ t', structureForm 𝓘(ℝ, E) G x y = 0)
    (hmax' : ∀ y, (∀ x ∈ t', structureForm 𝓘(ℝ, E) G x y = 0) → y ∈ t') :
    ∃ g : G, t'.map (chartAd 𝓘(ℝ, E) g).toLinearMap = t := by
  obtain ⟨X, hX, hX'⟩ := exists_regular_vector Bc hB hpos habel' hmax'
  obtain ⟨g, hg⟩ := exists_chartAd_mem Bc hB hpos habel hmax hsym X
  have hle : t ≤ t'.map (chartAd 𝓘(ℝ, E) g).toLinearMap := fun y hy =>
    ⟨chartAd 𝓘(ℝ, E) g⁻¹ y, (hX' _).1 (by
      have h := congrArg (chartAd 𝓘(ℝ, E) g⁻¹) (habel _ hg y hy)
      rwa [chartAd_structureForm, map_zero,
        show chartAd 𝓘(ℝ, E) g⁻¹ (chartAd 𝓘(ℝ, E) g X) = X by
          simpa using chartAd_apply_inv 𝓘(ℝ, E) g⁻¹ X] at h),
      chartAd_apply_inv _ g y⟩
  refine ⟨g, le_antisymm ?_ hle⟩
  rintro _ ⟨x, hx, rfl⟩
  refine hmax _ fun y hy => ?_
  obtain ⟨z, hz, rfl⟩ := hle hy
  change structureForm 𝓘(ℝ, E) G (chartAd 𝓘(ℝ, E) g z) (chartAd 𝓘(ℝ, E) g x) = 0
  rw [← chartAd_structureForm, habel' z hz x hx, map_zero]

include hB hpos habel hmax in
/-- **The rank**: all maximal abelian subspaces have one dimension. -/
theorem finrank_eq_of_maximalAbelian (hsym : ∀ a b : E, Bc a b = Bc b a) {t' : Submodule ℝ E}
    (habel' : ∀ x ∈ t', ∀ y ∈ t', structureForm 𝓘(ℝ, E) G x y = 0)
    (hmax' : ∀ y, (∀ x ∈ t', structureForm 𝓘(ℝ, E) G x y = 0) → y ∈ t') :
    finrank ℝ t' = finrank ℝ t := by
  obtain ⟨g, hg⟩ := exists_map_chartAd_eq Bc hB hpos habel hmax hsym habel' hmax'
  rw [← hg]
  exact ((t'.equivMapOfInjective _ (LeftInverse.injective (g := chartAd 𝓘(ℝ, E) g⁻¹) fun x => by
    simpa using chartAd_apply_inv 𝓘(ℝ, E) g⁻¹ x)).finrank_eq)

end Vectors

section Elements

variable [FiniteDimensional ℝ E] [T2Space G] [CompactSpace G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [ConnectedSpace G] (Bc : E →L[ℝ] E →L[ℝ] ℝ)
  (hB : ∀ (k : G) (a b : E), Bc (chartAd 𝓘(ℝ, E) k a) (chartAd 𝓘(ℝ, E) k b) = Bc a b)
  (hpos : ∀ a : E, a ≠ 0 → 0 < Bc a a) {t : Submodule ℝ E}
  (habel : ∀ x ∈ t, ∀ y ∈ t, structureForm 𝓘(ℝ, E) G x y = 0)
  (hmax : ∀ y, (∀ x ∈ t, structureForm 𝓘(ℝ, E) G x y = 0) → y ∈ t)

include hB hpos in
/-- Every element fixes some maximal abelian subspace. -/
theorem exists_maximalAbelian_fixed (a : G) :
    ∃ t' : Submodule ℝ E, (∀ x ∈ t', chartAd 𝓘(ℝ, E) a x = x) ∧
      (∀ x ∈ t', ∀ y ∈ t', structureForm 𝓘(ℝ, E) G x y = 0) ∧
      ∀ y, (∀ x ∈ t', structureForm 𝓘(ℝ, E) G x y = 0) → y ∈ t' := by
  obtain ⟨v, γ, -, h0, -, h1, -, hd⟩ := exists_oneParameter_through (E := E) a
  obtain ⟨t', hvt, habel', hmax'⟩ := exists_maximalAbelian (G := G) (s := Submodule.span ℝ {v})
    fun x hx y hy => by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
      obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.1 hy
      simp [structureForm_self]
  exact ⟨t', fun x hx => h1 ▸ chartAd_oneParameter_apply_of_structureForm_eq_zero Bc hB hpos
    (habel' v (hvt (Submodule.mem_span_singleton_self v)) x hx) h0 hd 1, habel', hmax'⟩

include hB hpos in
/-- **The centraliser of a regular element**: what commutes with all vectors fixed by an element is
fixed, so for a regular element the fixed vectors form a maximal abelian subspace. -/
theorem chartAd_eq_self_of_commute_fixed {a : G} {y : E}
    (hy : ∀ x, chartAd 𝓘(ℝ, E) a x = x → structureForm 𝓘(ℝ, E) G x y = 0) :
    chartAd 𝓘(ℝ, E) a y = y := by
  obtain ⟨t', hfix, -, hmax'⟩ := exists_maximalAbelian_fixed Bc hB hpos a
  exact hfix y (hmax' y fun x hx => hy x (hfix x hx))

include hB hpos habel hmax in
/-- Regular elements are those with the least number of fixed vectors. -/
theorem regular_iff_finrank_fixed_le (hsym : ∀ a b : E, Bc a b = Bc b a) (a : G) :
    (∀ x y, chartAd 𝓘(ℝ, E) a x = x → chartAd 𝓘(ℝ, E) a y = y →
      structureForm 𝓘(ℝ, E) G x y = 0) ↔
    finrank ℝ (LinearMap.ker ((chartAd 𝓘(ℝ, E) a).toLinearMap - LinearMap.id)) ≤ finrank ℝ t := by
  set K := LinearMap.ker ((chartAd 𝓘(ℝ, E) a).toLinearMap - LinearMap.id)
  have hK : ∀ {x}, x ∈ K ↔ chartAd 𝓘(ℝ, E) a x = x := fun {x} => by
    simp [K, sub_eq_zero]
  obtain ⟨t', hfix, habel', hmax'⟩ := exists_maximalAbelian_fixed Bc hB hpos a
  refine ⟨fun h => ?_, fun h x y hx hy => ?_⟩
  · rw [finrank_eq_of_maximalAbelian Bc hB hpos habel hmax hsym (t' := K)
      (fun x hx y hy => h x y (hK.1 hx) (hK.1 hy))
      fun y hy => hK.2 (chartAd_eq_self_of_commute_fixed Bc hB hpos fun x hx => hy x (hK.2 hx))]
  · have he : t' = K := Submodule.eq_of_le_of_finrank_le (fun x hx => hK.2 (hfix x hx))
      (h.trans (finrank_eq_of_maximalAbelian Bc hB hpos habel hmax hsym habel' hmax').ge)
    exact habel' x (he ▸ hK.2 hx) y (he ▸ hK.2 hy)

include hB hpos in
/-- **Regular elements form an open set.** -/
theorem isOpen_regular (hsym : ∀ a b : E, Bc a b = Bc b a) :
    IsOpen {a : G | ∀ x y, chartAd 𝓘(ℝ, E) a x = x → chartAd 𝓘(ℝ, E) a y = y →
      structureForm 𝓘(ℝ, E) G x y = 0} := by
  obtain ⟨t, -, habel, hmax⟩ := exists_maximalAbelian (G := G) (s := (⊥ : Submodule ℝ E))
    fun x hx y _ => by simp [(Submodule.mem_bot ℝ).1 hx]
  simp only [regular_iff_finrank_fixed_le Bc hB hpos habel hmax hsym]
  refine isOpen_iff_mem_nhds.2 fun a ha => ?_
  refine mem_of_superset (eventually_finrank_ker_le
    (T := fun b : G => (chartAd 𝓘(ℝ, E) b).toLinearMap - LinearMap.id) fun v => ?_)
    fun b (hb : _ ≤ _) => Set.mem_ofPred.2 (hb.trans ha)
  exact ((continuous_chartAd.clm_apply continuous_const).sub continuous_const).tendsto a

end Elements

end Goldman.CompactErgodicity
