/-
Existence of orientations on chains: the orientation covering.
-/
import Canon.Lemmas.Covering.IntegralCover
import Canon.Lemmas.Covering.TwoSheetSection
import Canon.Lemmas.Duality.OrientationGenerator
import Canon.Lemmas.Duality.OrientationPush
import Canon.Lemmas.Duality.OrientationExistence.Basic

/-!
# Existence of orientations

Let `M` be a Hausdorff manifold of dimension `n ≠ 0`: every point lies in the source of a chart
with values in `ℝⁿ`.  Each chart `e` gives at the points `x` of its source a local orientation,
the class of the chains which represent at `x` the orientation pulled back along `e`
(`AlgebraicTopology.IsOrientationCycleAt`).  Two charts `e` and `e'` differ at a common point
`x` by a sign `u = ± 1`: a chain `w` represents the local orientation of `e` exactly when `u • w`
represents that of `e'`.  The sign is locally constant in `x`, and the signs of three charts
satisfy the cocycle condition, so they are the transition functions of a covering of `M` with
two sheets, the *orientation covering* (Hatcher, Section 3.3), and a continuous section of it is
an orientation of `M` on chains (`AlgebraicTopology.IsOrientation`).

A covering with two sheets of a path connected space whose fundamental group has no non-trivial
homomorphism to the group with two elements has a section; so such a manifold has an
orientation, for instance when its first integral homology vanishes.  More generally the
orientation covering is trivial over the source of every chart, so it has a section as soon as
the first integral homology of the manifold comes from loops inside the source of one chart.

## Main definitions

* `AlgebraicTopology.chartOrientationSign e e' x`: the sign of the change of charts.
* `AlgebraicTopology.orientationCoveringCore`: the orientation covering, as a bundle with the
  fibre `ℤˣ`.

## Main results

* `AlgebraicTopology.isOrientationCycleAt_iff_chartOrientationSign_smul`: the sign compares the
  local orientation classes of two charts.
* `AlgebraicTopology.chartOrientationSign_mul_chartOrientationSign`,
  `AlgebraicTopology.eventually_chartOrientationSign_eq`: the cocycle condition and the local
  constancy of the sign.
* `AlgebraicTopology.exists_isOrientation_of_section`: a continuous section of the orientation
  covering is an orientation.
* `AlgebraicTopology.exists_isOrientation_of_forall_monoidHom_eq_one`: a path connected manifold
  whose fundamental group has no non-trivial homomorphism to the group with two elements has an
  orientation.
* `AlgebraicTopology.exists_isOrientation_of_subsingleton_homology`: a path connected manifold
  whose first integral homology vanishes has an orientation.
* `AlgebraicTopology.exists_isOrientation_of_surjective_homology`: a path connected manifold
  whose first integral homology comes from a path connected space mapped into the source of one
  chart has an orientation.
-/

open CategoryTheory Simplicial Opposite Module
open scoped Topology

noncomputable section

namespace AlgebraicTopology

variable {M : Type} [TopologicalSpace M] {n : ℕ}

/-! ### The sign of a change of charts -/

section ChartSign

variable {e e' e'' : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))} {x : M}
  {z w : singularChain M n} {u : ℤˣ}

/-- If the chain `z` represents at `x` the orientation pulled back along `π`, and `u • z`, for a
sign `u`, the orientation pulled back along `π'`, then the same holds for every chain. -/
theorem IsOrientationCycleAt.iff_units_smul {π π' : M → EuclideanSpace ℝ (Fin n)}
    (hz : IsOrientationCycleAt π z x) (hz' : IsOrientationCycleAt π' (u • z) x)
    (w : singularChain M n) :
    IsOrientationCycleAt π w x ↔ IsOrientationCycleAt π' (u • w) x := by
  constructor
  · intro hw
    exact hz'.of_homologousRel ((hz.homologousRel hw).zsmul (u : ℤ))
  · intro hw
    have h := (hz'.homologousRel hw).zsmul (u : ℤ)
    have huu : ∀ c : singularChain M n, (u : ℤ) • u • c = c := fun c => by
      rw [Units.smul_def, smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one,
        one_smul]
    rw [huu, huu] at h
    exact hz.of_homologousRel h

/-- The **sign of the change of charts** from `e` to `e'` at the point `x`: it is `1` when some
chain represents at `x` the orientations pulled back along both charts, and `-1` otherwise. -/
def chartOrientationSign (e e' : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) (x : M) :
    ℤˣ :=
  open Classical in
  if ∃ z, IsOrientationCycleAt (⇑e) z x ∧ IsOrientationCycleAt (⇑e') z x then 1 else -1

/-- The sign of the change from a chart to itself is `1`. -/
theorem chartOrientationSign_self (hx : x ∈ e.source) : chartOrientationSign e e x = 1 := by
  obtain ⟨N, hN, -, z₀, -, h⟩ :=
    exists_nhds_isOrientationCycleAt_of_eqOn (π := ⇑e) hx fun _ _ => rfl
  exact if_pos ⟨z₀, (h x (mem_of_mem_nhds hN)).1, (h x (mem_of_mem_nhds hN)).1⟩

variable [T2Space M]

/-- **The sign of the change of charts compares the local orientation classes.**  At a point of
the sources of two charts `e` and `e'` of a Hausdorff manifold of dimension `n ≠ 0`, a chain `w`
represents the orientation pulled back along `e` exactly when its multiple by the sign of the
change of charts represents the orientation pulled back along `e'`. -/
theorem isOrientationCycleAt_iff_chartOrientationSign_smul (hn : n ≠ 0) (hx : x ∈ e.source)
    (hx' : x ∈ e'.source) (w : singularChain M n) :
    IsOrientationCycleAt (⇑e) w x ↔
      IsOrientationCycleAt (⇑e') (chartOrientationSign e e' x • w) x := by
  by_cases h : ∃ z, IsOrientationCycleAt (⇑e) z x ∧ IsOrientationCycleAt (⇑e') z x
  · obtain ⟨z, hz, hz'⟩ := h
    have h1 : chartOrientationSign e e' x = 1 := if_pos ⟨z, hz, hz'⟩
    rw [h1]
    exact hz.iff_units_smul (by rwa [one_smul]) w
  · have h1 : chartOrientationSign e e' x = -1 := if_neg h
    rw [h1]
    -- representatives for the two charts, with boundaries which miss `x`
    obtain ⟨N, hN, -, z₀, hb, hz₀⟩ :=
      exists_nhds_isOrientationCycleAt_of_eqOn (π := ⇑e) hx fun _ _ => rfl
    obtain ⟨N', hN', -, z₀', hb', hz₀'⟩ :=
      exists_nhds_isOrientationCycleAt_of_eqOn (π := ⇑e') hx' fun _ _ => rfl
    have hz := (hz₀ x (mem_of_mem_nhds hN)).1
    have hz' := (hz₀' x (mem_of_mem_nhds hN')).1
    have hbx : singularChainBoundary M n z₀ ∈ singularChainsIn M {x}ᶜ (n - 1) :=
      singularChainsIn_mono (Set.compl_subset_compl.2
        (Set.singleton_subset_iff.2 (mem_of_mem_nhds hN))) _ hb
    have hbx' : singularChainBoundary M n z₀' ∈ singularChainsIn M {x}ᶜ (n - 1) :=
      singularChainsIn_mono (Set.compl_subset_compl.2
        (Set.singleton_subset_iff.2 (mem_of_mem_nhds hN'))) _ hb'
    -- each is a multiple of the other, so they agree up to a sign
    obtain ⟨m, hm⟩ := hz'.exists_homologousRel_zsmul hn z₀ hbx
    obtain ⟨m', hm'⟩ := hz.exists_homologousRel_zsmul hn z₀' hbx'
    have h2 := (hm.trans (hm'.zsmul m)).sub_zero
    have h3 : m • m' • z₀ - z₀ = (m * m' - 1) • z₀ := by
      rw [sub_smul, one_smul, mul_smul]
    rw [h3] at h2
    have h4 : m * m' = 1 := by
      have := hz.eq_zero_of_homologousRel_zsmul hn h2
      omega
    rcases Int.eq_one_or_neg_one_of_mul_eq_one h4 with rfl | rfl
    · rw [one_smul] at hm
      exact absurd ⟨z₀, hz, hz'.of_homologousRel hm.symm⟩ h
    · have h5 : IsOrientationCycleAt (⇑e') ((-1 : ℤˣ) • z₀) x := by
        refine hz'.of_homologousRel ?_
        have h6 := hm.symm.neg
        rw [neg_smul, one_smul, neg_neg] at h6
        rwa [Units.neg_smul, one_smul]
      exact hz.iff_units_smul h5 w

/-- **The sign of the change of charts is determined by one chain.**  If `z` represents at `x`
the orientation pulled back along `e`, and `u • z` the orientation pulled back along `e'`, then
`u` is the sign of the change of charts. -/
theorem chartOrientationSign_eq (hn : n ≠ 0) (hx : x ∈ e.source) (hx' : x ∈ e'.source)
    (hz : IsOrientationCycleAt (⇑e) z x) (hz' : IsOrientationCycleAt (⇑e') (u • z) x) :
    chartOrientationSign e e' x = u := by
  have h1 := (isOrientationCycleAt_iff_chartOrientationSign_smul hn hx hx' z).1 hz
  have h2 := (h1.homologousRel hz').sub_zero
  have h3 : u • z - chartOrientationSign e e' x • z =
      ((u : ℤ) - (chartOrientationSign e e' x : ℤ)) • z := by
    rw [sub_smul, Units.smul_def, Units.smul_def]
  rw [h3] at h2
  have h4 := hz.eq_zero_of_homologousRel_zsmul hn h2
  exact Units.ext (by omega)

/-- **The signs of the changes of charts form a cocycle.** -/
theorem chartOrientationSign_mul_chartOrientationSign (hn : n ≠ 0) (hx : x ∈ e.source)
    (hx' : x ∈ e'.source) (hx'' : x ∈ e''.source) :
    chartOrientationSign e' e'' x * chartOrientationSign e e' x =
      chartOrientationSign e e'' x := by
  obtain ⟨N, hN, -, z₀, -, h⟩ :=
    exists_nhds_isOrientationCycleAt_of_eqOn (π := ⇑e) hx fun _ _ => rfl
  have hz := (h x (mem_of_mem_nhds hN)).1
  refine (chartOrientationSign_eq hn hx hx'' hz ?_).symm
  rw [mul_smul]
  exact (isOrientationCycleAt_iff_chartOrientationSign_smul hn hx' hx'' _).1
    ((isOrientationCycleAt_iff_chartOrientationSign_smul hn hx hx' _).1 hz)

/-- **The sign of the change of charts is locally constant.** -/
theorem eventually_chartOrientationSign_eq (hn : n ≠ 0) (hx : x ∈ e.source)
    (hx' : x ∈ e'.source) :
    ∀ᶠ y in 𝓝 x, chartOrientationSign e e' y = chartOrientationSign e e' x := by
  obtain ⟨N, hN, hNe, z₀, -, hz₀⟩ :=
    exists_nhds_isOrientationCycleAt_of_eqOn (π := ⇑e) hx fun _ _ => rfl
  obtain ⟨N', hN', hNe', z₀', -, hz₀'⟩ :=
    exists_nhds_isOrientationCycleAt_of_eqOn (π := ⇑e') hx' fun _ _ => rfl
  have h1 := (isOrientationCycleAt_iff_chartOrientationSign_smul hn hx hx' z₀).1
    (hz₀ x (mem_of_mem_nhds hN)).1
  have h2 := (hz₀' x (mem_of_mem_nhds hN')).1.homologousRel h1
  filter_upwards [hN, hN', (isOpen_setOf_homologousRel_compl_singleton z₀'
    (chartOrientationSign e e' x • z₀)).mem_nhds h2] with y hy hy' hy''
  exact chartOrientationSign_eq hn (hNe hy) (hNe' hy') (hz₀ y hy).1
    ((hz₀' y hy').1.of_homologousRel hy'')

end ChartSign

/-! ### The orientation covering -/

section Covering

variable [T2Space M]

/-- The **orientation covering** of a Hausdorff manifold of dimension `n ≠ 0` with a chart `e x`
around every point `x`, as a bundle with the fibre `ℤˣ`: over the source of each chart it is a
product, and the products over two charts are identified by the sign of the change of charts.
The point `(x, u)` stands for the local orientation at `x` whose representatives are the chains
`z` such that `u • z` represents the orientation pulled back along `e x`. -/
def orientationCoveringCore (hn : n ≠ 0)
    (e : M → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) (he : ∀ x, x ∈ (e x).source) :
    FiberBundleCore M M ℤˣ where
  baseSet x := (e x).source
  isOpen_baseSet x := (e x).open_source
  indexAt := id
  mem_baseSet_at := he
  coordChange i j x u := chartOrientationSign (e i) (e j) x * u
  coordChange_self i x hx u := by rw [chartOrientationSign_self hx, one_mul]
  continuousOn_coordChange i j := by
    rintro ⟨x, u⟩ ⟨⟨hx, hx'⟩, -⟩
    have h1 : ∀ᶠ q : M × ℤˣ in 𝓝 (x, u),
        chartOrientationSign (e i) (e j) q.1 * q.2 = chartOrientationSign (e i) (e j) x * u := by
      have h2 : ∀ᶠ v in 𝓝 u, v = u := by
        rw [nhds_discrete]
        exact rfl
      filter_upwards [(eventually_chartOrientationSign_eq hn hx hx').prod_inl_nhds u,
        h2.prod_inr_nhds x] with q hq hq'
      rw [hq, hq']
    exact (continuousAt_const.congr (Filter.EventuallyEq.symm h1)).continuousWithinAt
  coordChange_comp i j k x hx u := by
    rw [← mul_assoc, chartOrientationSign_mul_chartOrientationSign hn hx.1.1 hx.1.2 hx.2]

variable {e : M → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}

/-- The orientation covering is a covering map. -/
theorem isCoveringMap_proj_orientationCoveringCore (hn : n ≠ 0) (he : ∀ x, x ∈ (e x).source) :
    IsCoveringMap (orientationCoveringCore hn e he).proj :=
  FiberBundle.isCoveringMap (F := ℤˣ) (E := (orientationCoveringCore hn e he).Fiber)

/-- The orientation covering has two sheets. -/
theorem natCard_proj_orientationCoveringCore_preimage (hn : n ≠ 0)
    (he : ∀ x, x ∈ (e x).source) (x : M) :
    Nat.card ((orientationCoveringCore hn e he).proj ⁻¹' {x}) = 2 := by
  rw [Nat.card_congr (((orientationCoveringCore hn e he).localTriv x).preimageSingletonHomeomorph
    (he x)).toEquiv]
  simp

/-- **A section of the orientation covering is an orientation.**  For a continuous section of the
orientation covering, with the value `(y, σ y)` at `y`, the chains `z` such that `σ y • z`
represents at `y` the orientation pulled back along the chart `e y` are the representatives of an
orientation. -/
theorem exists_isOrientation_of_section (hn : n ≠ 0) (he : ∀ x, x ∈ (e x).source)
    (s : C(M, (orientationCoveringCore hn e he).TotalSpace))
    (hs : ∀ y, (orientationCoveringCore hn e he).proj (s y) = y) :
    ∃ O : singularChain M n → M → Prop, IsOrientation O := by
  revert s
  set Z := orientationCoveringCore hn e he
  intro s hs
  obtain ⟨σ, hσ⟩ : ∃ σ : M → ℤˣ, ∀ y, s y = ⟨y, σ y⟩ := by
    refine ⟨fun y => (s y).2, fun y => ?_⟩
    have h1 := hs y
    change s y = ⟨y, (s y).2⟩
    generalize s y = p at h1 ⊢
    obtain ⟨y', v⟩ := p
    obtain rfl : y' = y := h1
    rfl
  -- the section in the chart at a point
  have hloc : ∀ x y, ((Z.localTriv x) (s y)).2 = chartOrientationSign (e y) (e x) y * σ y := by
    intro x y
    rw [hσ y, Z.localTriv_apply]
    rfl
  refine ⟨fun z y => IsOrientationCycleAt (⇑(e y)) (σ y • z) y, fun x => ?_⟩
  -- near `x` the section is constant in the chart at `x`
  set u₀ : ℤˣ := ((Z.localTriv x) (s x)).2
  have hcont : ContinuousOn (fun y => ((Z.localTriv x) (s y)).2) (e x).source := by
    refine (continuous_snd.comp_continuousOn ((Z.localTriv x).continuousOn.comp
      s.continuous.continuousOn fun y hy => ?_))
    rw [(Z.localTriv x).mem_source, hs y]
    exact hy
  set V : Set M := (e x).source ∩ (fun y => ((Z.localTriv x) (s y)).2) ⁻¹' {u₀}
  have hVo : IsOpen V := hcont.isOpen_inter_preimage (e x).open_source (isOpen_discrete _)
  have hxV : x ∈ V := ⟨he x, rfl⟩
  -- on `V` the relation is the orientation of the chart at `x`, up to the constant sign
  have key : ∀ y ∈ V, ∀ z : singularChain M n,
      IsOrientationCycleAt (⇑(e y)) (σ y • z) y ↔ IsOrientationCycleAt (⇑(e x)) (u₀ • z) y := by
    rintro y ⟨hy, hyu⟩ z
    have h1 : chartOrientationSign (e y) (e x) y * σ y = u₀ := (hloc x y).symm.trans hyu
    rw [isOrientationCycleAt_iff_chartOrientationSign_smul hn (he y) hy, ← mul_smul, h1]
  rcases Int.units_eq_one_or u₀ with h1 | h1
  · refine ⟨(e x).restr V, ⟨he x, by rwa [hVo.interior_eq]⟩, fun y hy z => ?_⟩
    have hyV : y ∈ V := interior_subset hy.2
    change IsOrientationCycleAt (⇑(e y)) (σ y • z) y ↔ _
    rw [key y hyV z, h1, one_smul]
    rfl
  · obtain ⟨R, hRR, hdet⟩ := exists_linearIsometryEquiv_det_neg hn
    refine ⟨((e x).transHomeomorph R.toHomeomorph).restr V, ⟨he x, by rwa [hVo.interior_eq]⟩,
      fun y hy z => ?_⟩
    have hyV : y ∈ V := interior_subset hy.2
    change IsOrientationCycleAt (⇑(e y)) (σ y • z) y ↔ _
    rw [key y hyV z, h1, Units.neg_smul, one_smul]
    exact (isOrientationCycleAt_transHomeomorph_iff_neg hRR hdet hyV.1 z).symm

/-- **Existence of orientations.**  Let `M` be a path connected Hausdorff manifold of dimension
`n ≠ 0`, every point of which lies in the source of a chart with values in `ℝⁿ`.  If the
fundamental group of `M` has no non-trivial homomorphism to the group with two elements, then
`M` has an orientation: the orientation covering has a section. -/
theorem exists_isOrientation_of_forall_monoidHom_eq_one [PathConnectedSpace M] (hn : n ≠ 0)
    (hM : ∀ x : M, ∃ e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)), x ∈ e.source)
    {x₀ : M} (hχ : ∀ χ : FundamentalGroup M x₀ →* Multiplicative (ZMod 2), χ = 1) :
    ∃ O : singularChain M n → M → Prop, IsOrientation O := by
  have := locallyPathConnectedSpace_of_forall_exists_chart hM
  choose e he using hM
  -- the orientation covering has two sheets, so its monodromy is a character of order two
  have hp := isCoveringMap_proj_orientationCoveringCore hn he
  obtain ⟨χ, h⟩ := hp.exists_monoidHom_zmod_two_monodromy_eq_iff
    (natCard_proj_orientationCoveringCore_preimage hn he x₀) ⟨⟨x₀, (1 : ℤˣ)⟩, rfl⟩
  obtain ⟨s, -, hs⟩ := hp.exists_continuousMap_section_of_forall_monodromy_eq _
    fun γ => (h γ).2 (by rw [hχ χ]; rfl)
  exact exists_isOrientation_of_section hn he s hs

/-- **Manifolds with vanishing first homology are orientable.**  Let `M` be a path connected
Hausdorff manifold of dimension `n ≠ 0`, every point of which lies in the source of a chart with
values in `ℝⁿ`.  If the first singular homology of `M` with coefficients in an infinite cyclic
group `B₀` vanishes, then `M` has an orientation. -/
theorem exists_isOrientation_of_subsingleton_homology [PathConnectedSpace M] (hn : n ≠ 0)
    (hM : ∀ x : M, ∃ e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)), x ∈ e.source)
    {B₀ : ModuleCat.{0} ℤ} (ψ : B₀ ≃ₗ[ℤ] ℤ)
    (h : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj B₀).obj (TopCat.of M))) :
    ∃ O : singularChain M n → M → Prop, IsOrientation O := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty M)
  have hsub : Subsingleton (Abelianization (FundamentalGroup M x₀)) :=
    (Additive.ofMul.trans (Hurewicz.hurewiczAddEquiv ψ x₀).toEquiv).subsingleton
  refine exists_isOrientation_of_forall_monoidHom_eq_one hn hM (x₀ := x₀) fun χ => ?_
  ext γ
  have h1 : Abelianization.lift χ (Abelianization.of γ) = 1 := by
    rw [Subsingleton.elim (Abelianization.of γ) 1, map_one]
  rwa [Abelianization.lift_apply_of] at h1

/-- **Existence of orientations, from loops in a chart.**  Let `M` be a path connected Hausdorff
manifold of dimension `n ≠ 0`, every point of which lies in the source of a chart with values in
`ℝⁿ`.  If the first integral homology of `M` is the image of that of a path connected space
mapped into the source of one chart, then `M` has an orientation: the orientation covering is
trivial over the source of a chart, so its monodromy vanishes on the loops inside it. -/
theorem exists_isOrientation_of_surjective_homology [PathConnectedSpace M] (hn : n ≠ 0)
    (hM : ∀ x : M, ∃ e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)), x ∈ e.source)
    {W : Type} [TopologicalSpace W] [PathConnectedSpace W] (ι : C(W, M))
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) (hιe : ∀ w, ι w ∈ e.source)
    (hι : Function.Surjective (((singularHomologyFunctor (ModuleCat ℤ) 1).obj
      (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom ι)).hom) :
    ∃ O : singularChain M n → M → Prop, IsOrientation O := by
  classical
  have := locallyPathConnectedSpace_of_forall_exists_chart hM
  choose c₀ hc₀ using hM
  obtain ⟨w₀⟩ := (inferInstance : Nonempty W)
  -- a family of charts which is the given chart at the points of its source
  let c : M → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)) := fun x =>
    if x ∈ e.source then e else c₀ x
  have hce : ∀ x ∈ e.source, c x = e := fun x hx => if_pos hx
  have hc : ∀ x, x ∈ (c x).source := fun x => by
    by_cases hx : x ∈ e.source
    · rw [hce x hx]
      exact hx
    · have h : c x = c₀ x := if_neg hx
      rw [h]
      exact hc₀ x
  -- the orientation covering is trivial over the source of the given chart
  obtain ⟨s, hs⟩ := (isCoveringMap_proj_orientationCoveringCore hn hc
    ).exists_continuousMap_section_of_card_fiber_eq_two
    (natCard_proj_orientationCoveringCore_preimage hn hc) ι
    ((orientationCoveringCore hn c hc).localTriv (ι w₀)) (fun w => by
      change ι w ∈ (c (ι w₀)).source
      rw [hce _ (hιe w₀)]
      exact hιe w) hι
  exact exists_isOrientation_of_section hn hc s hs

end Covering

end AlgebraicTopology
