import Canon.Bridge.Proofs.Manifold.FundamentalCycle
import Canon.Other.Proofs.Lemmas.Manifold.Interior.Connected
import Canon.Other.Proofs.Lemmas.Manifold.Open.Submanifold
import Canon.Other.Proofs.Lemmas.TQFT.Bordism.LocalGenerator
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.FundamentalChain

/-!
# Fundamental cycles of compact oriented manifolds with boundary

On an oriented manifold modelled on the half-space one integral chain near each point, a boundary
point included, is a local generator of the pair of the manifold and its boundary and has the
orientation class at the interior points. These chains glue, so a compact one has a fundamental
cycle, and every fundamental cycle is a local generator at every point with coefficients in any
ring.

## Main results

* `Manifold.exists_isFundamentalCycle_halfSpace`
* `Manifold.IsFundamentalCycle.isLocalGenerator_otherChainEquiv`
* `Canon.IsFundamentalCycle.exists_sub_boundary_mem_within`
-/

noncomputable section

open Finsupp Set Module Filter
open scoped Manifold Topology

namespace Canon

section Interior

variable {m : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
  [T2Space M] [ChartedSpace H M] [IsManifold I 1 M] {o : ManifoldOrientation I M}

/-- If a multiple of a local orientation simplex at an interior point differs from `p` times a
cycle by a chain null away from the point, then `p` divides the multiplier. -/
theorem IsLocalOrientationSimplex.dvd_of_isNullAway_sub_of_isInteriorPoint
    (hE : finrank ℝ E = m + 1) {x : M} (hx : I.IsInteriorPoint x)
    {σ : SingularSimplex M (m + 1)} {s n p : ℤ} (h : IsLocalOrientationSimplex o x σ s)
    {z : singularChains M (m + 1)} (hz : IsCycleAway {x} z)
    (h0 : IsNullAway {x} (n • σ.toChain - p • z)) : p ∣ n := by
  obtain ⟨hE', v, hv, ⟨t, ht, hp⟩, hσ, hs⟩ := h
  set φ := extChartAt I x
  have hind : LinearIndependent ℝ (simplexEdges v) := by
    obtain ⟨b, ε, -, hsign⟩ := exists_basis_isPositiveFrame (o.orient x) hE'
    refine linearIndependent_of_det_ne_zero b fun hd ↦ ?_
    rcases hs with ⟨-, h1⟩ | ⟨-, h1⟩
    · simpa [hd] using (hsign (simplexEdges v)).1.1 h1
    · simpa [hd] using (hsign (simplexEdges v)).2.1 h1
  have hmem : φ.target ∈ 𝓝 (φ x) := mem_interior_iff_mem_nhds.1
    (ModelWithCorners.isInteriorPoint_iff.1 hx)
  obtain ⟨ρ, hρ, hB⟩ := Metric.mem_nhds_iff.1 (interior_mem_nhds.2 hmem)
  obtain ⟨c, hc, w, hw, hew, hpw, hnull⟩ :=
    exists_isNullAway_shrink (y := x) hv hσ hind ht hp hρ (hB.trans interior_subset)
  have hwind : LinearIndependent ℝ (simplexEdges w) := by
    rw [hew]
    exact hind.units_smul fun _ ↦ Units.mk0 c hc.ne'
  set B := Metric.ball (φ x) ρ
  let σ' := straightSimplexIn (convex_ball (φ x) ρ) w hw
  have hpB : φ x ∈ B := Metric.mem_ball_self hρ
  have hσ' : IsCycleAway ({⟨φ x, hpB⟩} : Set B) σ'.toChain := by
    rw [isCycleAway_succ, ← ContinuousMap.comp_id σ', ← pushChain_toChain,
      ← pushChain_singularBoundary]
    refine pushChain_mem_chainsWithin σ' ?_ (singularBoundary_id_mem_simplexFrontier m)
    exact fun s hs he ↦
      straightSimplex_ne_of_interior hwind ht hs ((congrArg Subtype.val he).trans hpw.symm)
  let U : Set M := φ.source ∩ φ ⁻¹' interior φ.target
  have hU : IsOpen U := (continuousOn_extChartAt x).isOpen_inter_preimage
    (isOpen_extChartAt_source x) isOpen_interior
  have hxU : ({x} : Set M) ⊆ interior U :=
    singleton_subset_iff.2 (by rw [hU.interior_eq]; exact ⟨mem_extChartAt_source x, hB hpB⟩)
  let g : C(B, U) := ⟨fun z ↦ ⟨φ.symm z, φ.map_target (interior_subset (hB z.2)), by
    show φ (φ.symm z) ∈ interior φ.target
    rw [φ.right_inv (interior_subset (hB z.2))]
    exact hB z.2⟩, (chartInverse x (hB.trans interior_subset)).continuous.subtype_mk _⟩
  let f : C(U, E) :=
    ⟨fun y ↦ φ y,
      (continuousOn_extChartAt x).comp_continuous continuous_subtype_val fun y ↦ y.2.1⟩
  have hg : MapsTo g ({⟨φ x, hpB⟩}ᶜ : Set B) ((Subtype.val : U → M) ⁻¹' {x})ᶜ :=
    fun y hy hy' ↦ hy (Subtype.ext (by
      rw [← φ.right_inv (interior_subset (hB y.2))]
      exact congrArg φ hy'))
  have hf : MapsTo f ((Subtype.val : U → M) ⁻¹' {x})ᶜ ({φ x}ᶜ : Set E) :=
    fun y hy hy' ↦ hy (φ.injOn y.2.1 (mem_extChartAt_source x) hy')
  obtain ⟨z', hz', hzz'⟩ := exists_pushChain_isNullAway_sub (U := U) isClosed_singleton hxU hz
  have h1 : IsNullAway {x}
      (pushChain (subtypeInclusion U) _ (n • pushChain g _ σ'.toChain - p • z')) := by
    rw [map_sub, map_zsmul, map_zsmul, ← pushChain_comp]
    have := (h0.sub (hnull.zsmul n)).add (hzz'.zsmul p)
    convert this using 1
    rw [zsmul_sub, zsmul_sub]
    show n • pushChain (chartInverse x (hB.trans interior_subset)) _ σ'.toChain - _ = _
    abel
  have h2 := (IsNullAway.of_pushChain isClosed_singleton hxU
    (((hσ'.pushChain g hg).zsmul n).sub (hz'.zsmul p)) h1).pushChain f hf
  rw [map_sub, map_zsmul, map_zsmul, ← pushChain_comp, pushChain_toChain,
    show (f.comp g).comp σ' = straightSimplex w from
      ContinuousMap.ext fun s ↦ φ.right_inv (interior_subset (hB (σ' s).2)), ← hpw] at h2
  refine dvd_of_isNullAway_straightSimplex_sub hE hwind ht ?_ h2
  rw [hpw]
  exact hz'.pushChain f hf

/-- At an interior point a chain with the orientation class is a signed local generator of a pair
whose second member misses the point. -/
theorem HasLocalOrientationClass.exists_sign_isRelNull {k : ℕ} (hE : finrank ℝ E = k + 2)
    {B : Set M} {x : M}
    (hx : I.IsInteriorPoint x) (hxB : x ∉ B) {c : singularChains M (k + 2)}
    (hc : HasLocalOrientationClass o x c) (hcyc : IsCycleAway {x} c)
    {g : TwistedChains M ℤ (k + 2)} (hg : IsLocalGenerator B x g) :
    ∃ a : ℤ, a * a = 1 ∧ IsRelNull B {x} (scalarChain ℤ (k + 2) c - a • g) := by
  have hcyc' : IsRelCycle B {x} (scalarChain ℤ (k + 2) c) := by
    rw [IsRelCycle, awayChains_congr_of_notMem hxB (notMem_empty x)]
    exact isRelCycle_scalarChain.2 hcyc
  obtain ⟨a, ha⟩ := hg.exists_smul _ hcyc'
  refine ⟨a, ?_, ha⟩
  obtain ⟨σ, s, hσ, hcσ⟩ := hc
  have hgc : IsCycleAway {x} (ofTwistedInt (k + 2) g) := by
    rw [← isRelCycle_scalarChain, scalarChain_ofTwistedInt, IsRelCycle,
      awayChains_congr_of_notMem (notMem_empty x) hxB]
    exact hg.isRelCycle
  have hn : IsNullAway {x} (c - a • ofTwistedInt (k + 2) g) := by
    rw [← isRelNull_scalarChain, map_sub, map_zsmul, scalarChain_ofTwistedInt]
    simp only [IsRelNull, awayChains_congr_of_notMem (R := ℤ) (notMem_empty x) hxB]
    exact ha
  have hdvd : a ∣ s := hσ.dvd_of_isNullAway_sub_of_isInteriorPoint hE hx hgc (by
    have := hn.sub hcσ
    rwa [sub_sub_sub_cancel_left] at this)
  refine Int.isUnit_mul_self (isUnit_of_dvd_unit hdvd ?_)
  obtain ⟨-, -, -, -, -, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩ := hσ <;> simp

end Interior

section HalfSpace

variable {m : ℕ} {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace (m + 2)) M] [IsManifold (𝓡∂ (m + 2)) 1 M]
  (o : ManifoldOrientation (𝓡∂ (m + 2)) M)

omit [T2Space M] [SecondCountableTopology M] [IsManifold (𝓡∂ (m + 2)) 1 M] in
/-- The inner points of the topological manifold are those of the model with corners. -/
lemma mem_manifoldInterior_iff_isInteriorPoint {x : M} :
    x ∈ manifoldInterior (m + 2) M ↔ (𝓡∂ (m + 2)).IsInteriorPoint x := by
  rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
  show _ ↔ x ∉ (𝓡∂ (m + 2)).boundary M
  rw [← manifoldBoundary_eq_boundary, manifoldBoundary, notMem_compl_iff]

/-- The chain `g` has the orientation class at the interior point `y`, modulo the boundary. -/
private def IsOrientedAt (g : TwistedChains M ℤ (m + 2)) (y : M) : Prop :=
  ∀ c : singularChains M (m + 2), IsCycleAway {y} c → HasLocalOrientationClass o y c →
    IsRelNull (manifoldBoundary (m + 2) M) {y} (scalarChain ℤ (m + 2) c - g)

/-- Near every point one chain is a local generator at all points and has the orientation class at
the interior points. -/
private theorem exists_nhds_oriented (x : M) :
    ∃ V : Set M, IsOpen V ∧ x ∈ V ∧ ∃ g : TwistedChains M ℤ (m + 2),
      IsRelCycle (manifoldBoundary (m + 2) M) V g ∧
      (∀ y ∈ V, IsLocalGenerator (manifoldBoundary (m + 2) M) y g) ∧
      ∀ y ∈ V ∩ manifoldInterior (m + 2) M, IsOrientedAt o g y := by
  have hX : IsTopologicalManifoldWithBoundary (m + 2) M :=
    isTopologicalManifoldWithBoundary_of_chartedSpace
  set B := manifoldBoundary (m + 2) M
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin (m + 2))) = m + 2 := finrank_euclideanSpace_fin
  obtain ⟨N, hN, g, hg, hgen⟩ := hX.exists_nhds_isLocalGenerator x
  obtain ⟨V, hVN, hV, hxV, hconv⟩ := hX.hasConvexNhds x N hN
  have := hconv.contractibleSpace ⟨x, hxV⟩
  set D := V ∩ manifoldInterior (m + 2) M
  have hD : IsPreconnected D := by
    have : Nonempty V := ⟨⟨x, hxV⟩⟩
    have he := hV.isOpenEmbedding_subtypeVal
    have hVint : manifoldInterior (m + 2) V = Subtype.val ⁻¹' manifoldInterior (m + 2) M :=
      Set.ext fun y ↦
        OpenPartialHomeomorph.mem_manifoldInterior_iff (he.toOpenPartialHomeomorph _) (by simp)
    have := (hX.of_isOpenEmbedding he).isPreconnected_manifoldInterior.image _
      continuous_subtype_val.continuousOn
    rwa [hVint, Subtype.image_preimage_coe] at this
  have hnB : ∀ {y}, y ∈ manifoldInterior (m + 2) M → y ∉ B := fun hy hyB ↦ hyB hy
  have hcls : ∀ y ∈ D, ∃ W ∈ 𝓝 y, ∃ c, IsCycleAway W c ∧
      ∀ z ∈ W, HasLocalOrientationClass o z c := fun y hy ↦
    exists_nhds_hasLocalOrientationClass o (m := m + 1) hE
      (mem_manifoldInterior_iff_isInteriorPoint.1 hy.2)
  have hsign : ∀ y ∈ D, ∃ a : ℤ, a * a = 1 ∧ IsOrientedAt o (a • g) y := fun y hy ↦ by
    have hyi := mem_manifoldInterior_iff_isInteriorPoint.1 hy.2
    obtain ⟨W, hW, c, hc, hcl⟩ := hcls y hy
    have hcy := hc.mono (singleton_subset_iff.2 (mem_of_mem_nhds hW))
    have hclass := hcl y (mem_of_mem_nhds hW)
    obtain ⟨a, ha, hca⟩ := hclass.exists_sign_isRelNull hE hyi (hnB hy.2) hcy
      (hgen y (hVN hy.1))
    refine ⟨a, ha, fun c' _ hclass' ↦ ?_⟩
    have h := isRelNull_scalarChain.2 (hclass'.isNullAway_sub (m := m + 1) hyi hclass)
    simp only [IsRelNull, awayChains_congr_of_notMem (R := ℤ) (notMem_empty y) (hnB hy.2)] at h
    have := IsRelNull.add h hca
    rwa [map_sub, sub_add_sub_cancel] at this
  choose! a ha hor using hsign
  have huniq : ∀ y ∈ D, ∀ c, IsCycleAway {y} c → HasLocalOrientationClass o y c → ∀ b : ℤ,
      IsRelNull B {y} (scalarChain ℤ (m + 2) c - b • g) → b = a y := fun y hy c hc hcl b hb ↦
    (hgen y (hVN hy.1)).eq_of_isRelNull_sub hb (hor y hy c hc hcl)
  have hcont : ContinuousOn a D := fun y hy ↦ by
    obtain ⟨W, hW, c, hc, hcl⟩ := hcls y hy
    obtain ⟨U, hU, hyU, hUnull⟩ := (hor y hy c (hc.mono (singleton_subset_iff.2
      (mem_of_mem_nhds hW))) (hcl y (mem_of_mem_nhds hW))).exists_isOpen
    refine continuousWithinAt_const.congr_of_eventuallyEq (g := a) (f := fun _ ↦ a y) ?_ rfl
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      (inter_mem hW (hU.mem_nhds (singleton_subset_iff.1 hyU))), self_mem_nhdsWithin] with z hz hzD
    exact (huniq z hzD c (hc.mono (singleton_subset_iff.2 hz.1)) (hcl z hz.1) _
      (hUnull.mono (singleton_subset_iff.2 hz.2))).symm
  obtain ⟨y₀, hy₀V, hy₀⟩ := hX.dense_manifoldInterior.inter_open_nonempty V hV ⟨x, hxV⟩
  refine ⟨V, hV, hxV, a y₀ • g, ?_, fun y hy ↦ (hgen y (hVN hy)).smul_sign (ha _ ⟨hy₀V, hy₀⟩),
    fun y hy ↦ ?_⟩
  · rw [IsRelCycle, map_smul]
    exact Submodule.smul_mem _ _ (hg.mono hVN)
  · rw [← hD.constant hcont hy ⟨hy₀V, hy₀⟩]
    exact hor y hy

variable [CompactSpace M]

/-- A compact oriented manifold modelled on the half-space has a fundamental cycle. -/
theorem exists_isFundamentalCycle_halfSpace :
    ∃ c : singularChains M (m + 2), IsFundamentalCycle o c := by
  have hX : IsTopologicalManifoldWithBoundary (m + 2) M :=
    isTopologicalManifoldWithBoundary_of_chartedSpace
  set B := manifoldBoundary (m + 2) M with hBdef
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin (m + 2))) = m + 2 := finrank_euclideanSpace_fin
  choose V hV hxV g hg hgen hor using fun x ↦ exists_nhds_oriented o x
  have hcls : ∀ z ∈ manifoldInterior (m + 2) M, ∃ c, IsCycleAway {z} c ∧
      HasLocalOrientationClass o z c := fun z hz ↦ by
    obtain ⟨W, hW, c, hc, hcl⟩ := exists_nhds_hasLocalOrientationClass o (m := m + 1) hE
      (mem_manifoldInterior_iff_isInteriorPoint.1 hz)
    exact ⟨c, hc.mono (singleton_subset_iff.2 (mem_of_mem_nhds hW)), hcl z (mem_of_mem_nhds hW)⟩
  have hlocal : ∀ x ∈ (univ : Set M), ∃ N ∈ 𝓝 x, ∃ c, IsRelCycle B N c ∧
      ∀ y ∈ N, y ∈ (univ : Set M) → IsRelNull B {y} (c - g y) := by
    refine fun x _ ↦ ⟨V x, (hV x).mem_nhds (hxV x), g x, hg x, fun y hy _ ↦ ?_⟩
    obtain ⟨a, -, ha⟩ := (hgen x y hy).exists_sign (hgen y y (hxV y))
    obtain ⟨U, hU, hyU, hgU⟩ := ha.exists_isOpen
    obtain ⟨z, ⟨⟨hzU, hzx⟩, hzy⟩, hz⟩ := hX.dense_manifoldInterior.inter_open_nonempty
      (U ∩ V x ∩ V y) ((hU.inter (hV x)).inter (hV y))
      ⟨y, ⟨singleton_subset_iff.1 hyU, hy⟩, hxV y⟩
    obtain ⟨c, hc, hcl⟩ := hcls z hz
    have h1 : IsRelNull B {z} (scalarChain ℤ (m + 2) c - a • g y) := by
      have := (hor x z ⟨hzx, hz⟩ c hc hcl).add (hgU.mono (singleton_subset_iff.2 hzU))
      rwa [sub_add_sub_cancel] at this
    have ha1 : a = 1 := (hgen y z hzy).eq_of_isRelNull_sub h1
      (by simpa using hor y z ⟨hzy, hz⟩ c hc hcl)
    rwa [ha1, one_smul] at ha
  obtain ⟨μ, hμ, hμs⟩ := exists_isRelCycle_of_local isCompact_univ g hlocal
    fun L hL _ ↦ hX.isRelAcyclicAbove_compact hL le_rfl
  refine ⟨ofTwistedInt (m + 2) μ, ?_, fun x hx ↦ ?_⟩
  · show singularBoundary M (m + 1) _ ∈ chainsWithin _ (m + 1)
    rw [← scalarChain_mem_within_iff, singularBoundary_ofTwistedInt, scalarChain_ofTwistedInt,
      ← manifoldBoundary_eq_boundary]
    exact isRelCycle_univ_iff.1 hμ
  · have hxi := mem_manifoldInterior_iff_isInteriorPoint.2 hx
    obtain ⟨c, hc, hcl⟩ := hcls x hxi
    have hd : IsNullAway {x} (ofTwistedInt (m + 2) μ - c) := by
      rw [← isRelNull_scalarChain, map_sub, scalarChain_ofTwistedInt]
      simp only [IsRelNull, awayChains_congr_of_notMem (R := ℤ) (notMem_empty x)
        (show x ∉ B from fun h ↦ h hxi)]
      have := (hμs x trivial).sub (hor x x ⟨hxV x, hxi⟩ c hc hcl)
      rwa [sub_sub_sub_cancel_right] at this
    obtain ⟨σ, s, hσ, b, hb⟩ := hcl.congr hd
    exact ⟨σ, s, b, hσ, hb⟩

omit [CompactSpace M] in
/-- Near a point a fundamental cycle has, modulo the boundary, the class of every chain with the
orientation class at the interior points nearby. -/
private theorem IsFundamentalCycle.isRelNull_sub_oriented
    {o : ManifoldOrientation (𝓡∂ (m + 2)) M} {c : singularChains M (m + 2)}
    (hc : IsFundamentalCycle o c) {x : M} {V : Set M} (hV : IsOpen V) (hxV : x ∈ V)
    {g : TwistedChains M ℤ (m + 2)}
    (hgen : ∀ y ∈ V, IsLocalGenerator (manifoldBoundary (m + 2) M) y g)
    (hor : ∀ y ∈ V ∩ manifoldInterior (m + 2) M, IsOrientedAt o g y) :
    IsRelNull (manifoldBoundary (m + 2) M) {x} (scalarChain ℤ (m + 2) c - g) := by
  have hX : IsTopologicalManifoldWithBoundary (m + 2) M :=
    isTopologicalManifoldWithBoundary_of_chartedSpace
  have hcyc : IsRelCycle (manifoldBoundary (m + 2) M) univ (scalarChain ℤ (m + 2) c) := by
    have hbd : singularBoundary M (m + 1) c ∈ chainsWithin ((𝓡∂ (m + 2)).boundary M) (m + 1) :=
      hc.1
    rw [isRelCycle_univ_iff, manifoldBoundary_eq_boundary]
    unfold chainBoundary
    rw [boundary_scalarChain]
    exact scalarChain_mem_within hbd
  obtain ⟨b, hb⟩ := (hgen x hxV).exists_smul _ (hcyc.mono (subset_univ _))
  obtain ⟨U, hU, hxU, hbU⟩ := hb.exists_isOpen
  obtain ⟨z, ⟨hzU, hzV⟩, hz⟩ := hX.dense_manifoldInterior.inter_open_nonempty (U ∩ V)
    (hU.inter hV) ⟨x, singleton_subset_iff.1 hxU, hxV⟩
  have hzi := mem_manifoldInterior_iff_isInteriorPoint.1 hz
  obtain ⟨σ, s, w, hσ, hw⟩ := hc.2 z hzi
  have hsub : (𝓡∂ (m + 2)).boundary M ⊆ ({z} : Set M)ᶜ := subset_compl_singleton_iff.2 fun h ↦
    (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint z).1 hzi h
  have hcz : IsCycleAway {z} c := by
    rw [IsCycleAway]
    exact chainsWithin_mono hsub hc.1
  have hb1 : b = 1 := (hgen z hzV).eq_of_isRelNull_sub (hbU.mono (singleton_subset_iff.2 hzU))
    (by simpa using hor z ⟨hzV, hz⟩ c hcz ⟨σ, s, hσ, w, hw⟩)
  rwa [hb1, one_smul] at hb

omit [CompactSpace M] in
/-- A fundamental cycle of a manifold modelled on the half-space is a local generator, with any
coefficients, at every point. -/
theorem IsFundamentalCycle.isLocalGenerator_scalarChain_halfSpace
    {o : ManifoldOrientation (𝓡∂ (m + 2)) M} {c : singularChains M (m + 2)}
    (hc : IsFundamentalCycle o c) (R : Type) [CommRing R] (x : M) :
    IsLocalGenerator (manifoldBoundary (m + 2) M) x (scalarChain R (m + 2) c) := by
  have hX : IsTopologicalManifoldWithBoundary (m + 2) M :=
    isTopologicalManifoldWithBoundary_of_chartedSpace
  suffices h : IsLocalGenerator (manifoldBoundary (m + 2) M) x (scalarChain ℤ (m + 2) c) by
    have h' := hX.mapCoeffs_isLocalGenerator (R := R) h
    rwa [mapCoeffs_scalarChain (R := R) (n := m + 2) c] at h'
  obtain ⟨V, hV, hxV, g, -, hgen, hor⟩ := exists_nhds_oriented o x
  refine (hgen x hxV).of_isRelNull_sub ?_
  simpa using (hc.isRelNull_sub_oriented hV hxV hgen hor).smul (-1)

/-- Two fundamental cycles differ by a boundary and a chain in the boundary of the manifold. -/
theorem IsFundamentalCycle.exists_sub_boundary_mem_within
    {o : ManifoldOrientation (𝓡∂ (m + 2)) M} {c c' : singularChains M (m + 2)}
    (hc : IsFundamentalCycle o c) (hc' : IsFundamentalCycle o c') :
    ∃ w, c - c' - singularBoundary M (m + 2) w ∈
      chainsWithin ((𝓡∂ (m + 2)).boundary M) (m + 2) := by
  have hX : IsTopologicalManifoldWithBoundary (m + 2) M :=
    isTopologicalManifoldWithBoundary_of_chartedSpace
  have hpt : ∀ x ∈ (univ : Set M),
      IsRelNull (manifoldBoundary (m + 2) M) {x} (scalarChain ℤ (m + 2) (c - c')) := fun x _ ↦ by
    obtain ⟨V, hV, hxV, g, -, hgen, hor⟩ := exists_nhds_oriented o x
    have := (hc.isRelNull_sub_oriented hV hxV hgen hor).sub
      (hc'.isRelNull_sub_oriented hV hxV hgen hor)
    rwa [sub_sub_sub_cancel_right, ← map_sub] at this
  have hcyc : IsRelCycle (manifoldBoundary (m + 2) M) univ (scalarChain ℤ (m + 2) (c - c')) := by
    have hbd : singularBoundary M (m + 1) (c - c') ∈
        chainsWithin ((𝓡∂ (m + 2)).boundary M) (m + 1) := by
      rw [map_sub]
      exact sub_mem hc.1 hc'.1
    rw [isRelCycle_univ_iff, manifoldBoundary_eq_boundary]
    unfold chainBoundary
    rw [boundary_scalarChain]
    exact scalarChain_mem_within hbd
  obtain ⟨w, hw⟩ := isRelNull_of_forall_singleton isCompact_univ hcyc hpt
    fun L hL _ ↦ hX.isRelAcyclicAbove_compact hL le_rfl
  refine ⟨ofTwistedInt (m + 2 + 1) w, ?_⟩
  rw [← scalarChain_mem_within_iff, map_sub, singularBoundary_ofTwistedInt,
    scalarChain_ofTwistedInt, ← manifoldBoundary_eq_boundary]
  simpa [awayChains, twistedWithin_empty] using hw

end HalfSpace

end Canon

namespace Manifold

variable {m : ℕ} {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace (m + 2)) M] [IsManifold (𝓡∂ (m + 2)) 1 M]

/-- A compact oriented manifold modelled on the half-space has a fundamental cycle. -/
theorem exists_isFundamentalCycle_halfSpace [CompactSpace M]
    (o : Orientation (𝓡∂ (m + 2)) M) :
    ∃ z : AlgebraicTopology.singularChain M (m + 2), IsFundamentalCycle o z :=
  have ⟨_, hc⟩ := Canon.exists_isFundamentalCycle_halfSpace o.toOther
  ⟨_, IsFundamentalCycle.ofOther finrank_euclideanSpace_fin hc⟩

/-- A fundamental cycle of a manifold modelled on the half-space is, read in the other part of the library
with coefficients in any ring, a local generator at every point. -/
theorem IsFundamentalCycle.isLocalGenerator_otherChainEquiv {o : Orientation (𝓡∂ (m + 2)) M}
    {z : AlgebraicTopology.singularChain M (m + 2)} (hz : IsFundamentalCycle o z)
    (R : Type) [CommRing R] (x : M) :
    Canon.IsLocalGenerator (Canon.manifoldBoundary (m + 2) M) x
      (Canon.scalarChain R (m + 2) (AlgebraicTopology.otherChainEquiv M (m + 2) z)) :=
  hz.toOther.isLocalGenerator_scalarChain_halfSpace R x

end Manifold

end
