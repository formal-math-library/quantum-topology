/-
Tests for the volume of a deformed hyperbolic structure on a link complement.
-/
import Canon.Hyperbolic.LinkConeVolume
import Canon.Hyperbolic.ConeVolume.Sanity
import Canon.Lemmas.Alexander.LinkAbelianization
import Canon.Lemmas.Checks.FundamentalShadowLinkVolume
import Canon.Lemmas.Hyperbolic.ConeAngle
import Canon.Lemmas.Hyperbolic.LinkStructure.Constant
import Canon.Lemmas.Hyperbolic.LinkStructure.OrbifoldMeridian
import Canon.Lemmas.Hyperbolic.LinkStructure.SmoothLink
import Canon.Topology.Knot.FundamentalShadowLink.Sanity

/-!
# Tests of `Hyperbolic.IsDeformedLinkStructure` and `Hyperbolic.deformedLinkVolume`

* a fundamental shadow link `L ⊂ N` with `g` blocks and `a` near `0`: `(N \ L)_a` exists, all its
  metrics have one volume, twice the sum of the volumes of the truncated tetrahedra with dihedral
  angles `π|a|`; at `a = 0` this is `2g` octahedra;
* a hyperbolic knot in `(S² × S¹) # (S² × S¹)`, the fundamental shadow link of one block glued into
  one component: for `t ≠ 0` near `0` the structure exists and has the volume of two truncated
  tetrahedra with all angles `π|t|`;
* the completion adds the components with `a ≠ 0` and is a cone manifold with the angles `2π|a|`
  there; with one parameter for all components the value is `Hyperbolic.deformedVolume`;
* the structure is complete when all parameters are `0` and incomplete when one is not;
* the structure determines the absolute values of the parameters, and not their signs;
* the distance is measured along paths;
* the regular part of an orbifold with singular axes of order two: `a = 1/2`;
* all parameters `0`: for a link in the 3-sphere the value is the hyperbolic volume of the
  complement, for the Borromean rings `16 Λ(π/4)`;
* values `⊤`: hyperbolic space, of infinite volume; a ball in it, not complete; the 3-sphere without
  a link and with the unknot at `a = 1`; a point, which has no meridian.
-/

noncomputable section

open Real Filter
open scoped ENNReal Manifold Topology

namespace Hyperbolic.LinkConeVolumeSanity

variable {N : Type*} [TopologicalSpace N] {L : Set N} {a : ConnectedComponents L → ℝ}
  {m : MetricSpace ↥Lᶜ}

/-! ### Fundamental shadow links -/

/-- For small parameters a fundamental shadow link has a deformed structure. -/
theorem eventually_exists_isDeformedLinkStructure {g : ℕ} (D : FundamentalShadowLink g) :
    ∀ᶠ a in 𝓝 (0 : ConnectedComponents D.link → ℝ), ∃ m, IsDeformedLinkStructure D.link a m := by
  filter_upwards [D.eventually_nonempty_blockModel] with a ⟨B⟩
  exact B.exists_isDeformedLinkStructure.imp fun _ h => h.1

/-- **`(N \ L)_a` for fundamental shadow links**, as Proposition 2.8 has it.  For `a` near `0` any
two structures have the same volume, so the infimum chooses nothing; and it is twice the sum, over
the blocks, of the volumes of the truncated tetrahedra whose dihedral angles are `π|a|` for the
strands at the block. -/
theorem eventually_metricVolume_eq {g : ℕ} (D : FundamentalShadowLink g) :
    ∀ᶠ a in 𝓝 (0 : ConnectedComponents D.link → ℝ),
      ∃ T : Fin g → UpperHalfSpace.TruncatedTetrahedron,
        (∀ v k, (T v).angles k =
          π * |a (D.strand v ((![3, 4, 2, 0, 1, 5] : Fin 6 → Fin 6) k))|) ∧
        deformedLinkVolume D.link a = ENNReal.ofReal (∑ v, 2 * (T v).volume) ∧
        ∀ m, IsDeformedLinkStructure D.link a m →
          @deformedVolume.metricVolume _ m = deformedLinkVolume D.link a := by
  filter_upwards [D.eventually_metricVolume_eq, D.eventually_deformedLinkVolume_eq,
    D.eventually_nonempty_blockModel] with a h1 h2 ⟨B⟩
  have := B.toSpace.secondCountableTopology
  refine ⟨B.tet, fun v k => congrFun (B.angles_eq v) k, (h2 B).trans B.metricVolume_metric,
    fun m hm => ?_⟩
  obtain ⟨m', h3, h4, -, h5, h6⟩ := hm.exists_isConeManifold
  rw [← h6, h2 B, h1 B m' h3 h4 h5]

/-- At `a = 0` the volume of `(N \ L)_a` is that of `2g` regular ideal octahedra, `8 Λ(π/4)`
each. -/
theorem deformedLinkVolume_fundamentalShadowLink_zero {g : ℕ} (D : FundamentalShadowLink g) :
    deformedLinkVolume D.link 0 = ENNReal.ofReal (2 * g * (8 * lobachevsky (π / 4))) :=
  Checks.FundamentalShadowLink.deformedLinkVolume_zero D

/-- A block whose two pairs of spheres are glued by a cycle of four corners and by a cycle of three:
the six strands join into one knot. -/
def knotBlock : FundamentalShadowLink 1 where
  partner e := (e.1, FundamentalShadowLink.Sanity.other e.2)
  gluing e := ![finRotate 4, (finRotate 4)⁻¹, Equiv.swap 1 2 * Equiv.swap 2 3,
    (Equiv.swap 1 2 * Equiv.swap 2 3)⁻¹] e.2
  partner_partner := by decide
  partner_ne := by decide
  gluing_apply := by decide
  gluing_partner := by decide
  connected v w := by rw [Subsingleton.elim v w]
  pos := one_pos

/-- The link of `knotBlock` is connected: it is a knot. -/
theorem subsingleton_knotBlock : Subsingleton (ConnectedComponents knotBlock.link) := by
  have step : ∀ i k : Fin 4, i ≠ k →
      knotBlock.strand 0 (FundamentalShadowLink.strandBetween i k) = knotBlock.strand 0
        (FundamentalShadowLink.strandBetween (knotBlock.gluing (0, i) i)
          (knotBlock.gluing (0, i) k)) :=
    fun i k h => FundamentalShadowLink.Sanity.strand_gluing knotBlock 0 h
  have s1 : knotBlock.strand 0 0 = knotBlock.strand 0 5 := step 0 1 (by decide)
  have s2 : knotBlock.strand 0 1 = knotBlock.strand 0 4 := step 0 2 (by decide)
  have s3 : knotBlock.strand 0 2 = knotBlock.strand 0 0 := step 0 3 (by decide)
  have s4 : knotBlock.strand 0 1 = knotBlock.strand 0 2 := step 2 0 (by decide)
  have s5 : knotBlock.strand 0 3 = knotBlock.strand 0 4 := step 2 3 (by decide)
  have all : ∀ j, knotBlock.strand 0 j = knotBlock.strand 0 0 := by
    intro j
    fin_cases j
    exacts [rfl, s4.trans s3, s3, s5.trans (s2.symm.trans (s4.trans s3)),
      s2.symm.trans (s4.trans s3), s1.symm]
  refine ⟨fun c d => ?_⟩
  obtain ⟨v, i, rfl⟩ := FundamentalShadowLink.Sanity.exists_strand knotBlock c
  obtain ⟨w, j, rfl⟩ := FundamentalShadowLink.Sanity.exists_strand knotBlock d
  rw [Subsingleton.elim v 0, Subsingleton.elim w 0, all i, all j]

/-- **A hyperbolic knot with a parameter other than `0`.** For `t ≠ 0` near `0` the knot of
`knotBlock` has a structure `(N \ K)_t`, whose completion keeps the knot as a singular axis; its
volume is `Vol_t` of the knot, that of two truncated tetrahedra with all dihedral angles `π|t|`. -/
theorem eventually_isDeformedLinkStructure_knot :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), (∃ m, IsDeformedLinkStructure knotBlock.link (fun _ => t) m) ∧
      deformedLinkVolume knotBlock.link (fun _ => t) = deformedVolume knotBlock.link t ∧
      ∃ T : UpperHalfSpace.TruncatedTetrahedron, (∀ k, T.angles k = π * |t|) ∧
        deformedLinkVolume knotBlock.link (fun _ => t) = ENNReal.ofReal (2 * T.volume) := by
  have hc : Tendsto (fun t : ℝ => fun _ : ConnectedComponents knotBlock.link => t) (𝓝[≠] 0)
      (𝓝 0) := ((continuous_pi fun _ => continuous_id).tendsto' 0 0 rfl).mono_left inf_le_left
  have : SecondCountableTopology knotBlock.Space := by
    obtain ⟨Y, _, h, -⟩ := FundamentalShadowLink.Sanity.exists_isConeManifold knotBlock
    have := FundamentalShadowLink.Sanity.compactSpace_space knotBlock
    have := h.compactSpace
    exact h.secondCountableTopology
  have : PathConnectedSpace ↥knotBlock.linkᶜ :=
    inferInstanceAs (PathConnectedSpace knotBlock.Complement)
  filter_upwards [hc (eventually_exists_isDeformedLinkStructure knotBlock),
    hc (eventually_metricVolume_eq knotBlock), self_mem_nhdsWithin] with t hm ⟨T, hT, hV, _⟩ ht
  refine ⟨hm, deformedLinkVolume_const knotBlock.isClosed_link ht, T 0, fun k => hT 0 k, ?_⟩
  rw [hV, Fintype.sum_unique]
  rfl

/-! ### The completion -/

/-- The structure is part of its completion, which adds the components that are no cusps, with the
cone angles `2π|a|`. -/
theorem exists_isometry_isConeManifold [SecondCountableTopology N]
    (hm : IsDeformedLinkStructure L a m) :
    ∃ m' : MetricSpace ↥(deformedLinkVolume.cusps L a)ᶜ,
      m'.toUniformSpace.toTopologicalSpace = instTopologicalSpaceSubtype ∧
      @CompleteSpace _ m'.toUniformSpace ∧
      (∃ e : ↥Lᶜ → ↥(deformedLinkVolume.cusps L a)ᶜ,
        @Isometry _ _ m.toPseudoEMetricSpace m'.toPseudoEMetricSpace e ∧ ∀ x, (e x : N) = x) ∧
      ∃ α : ↥(deformedLinkVolume.cusps L a)ᶜ → ℝ, @IsConeManifold _ m' {y | (y : N) ∈ L} α ∧
        ∀ (y : L) (h : (y : N) ∈ (deformedLinkVolume.cusps L a)ᶜ),
          α ⟨y, h⟩ = 2 * π * |a (ConnectedComponents.mk y)| := by
  obtain ⟨m', h1, h2, h3, h4, -⟩ := hm.exists_isConeManifold
  refine ⟨m', h1, h2, ⟨fun x => ⟨x, fun h => x.2 h.1⟩, ?_, fun _ => rfl⟩,
    deformedLinkVolume.angle L a, h4, fun y h => dif_pos y.2⟩
  let _ := m
  let _ := m'
  exact Isometry.of_dist_eq fun x y => h3 _ _ x.2 y.2

/-- With one parameter for all components the value is the volume of the cone structures along the
link. -/
theorem deformedLinkVolume_eq_deformedVolume [SecondCountableTopology N] [PathConnectedSpace ↥Lᶜ]
    (hL : IsClosed L) {c : ℝ} (hc : c ≠ 0) :
    deformedLinkVolume L (fun _ => c) = deformedVolume L c :=
  deformedLinkVolume_const hL hc

/-- When all parameters are `0` the structure on the complement of the link is complete. -/
theorem completeSpace_of_zero (hm : IsDeformedLinkStructure L 0 m) :
    @CompleteSpace _ m.toUniformSpace := by
  obtain ⟨-, -, ⟨m', -, hc, hext⟩, -⟩ := hm
  let e : ↥Lᶜ → ↥(deformedLinkVolume.cusps L 0)ᶜ := fun x => ⟨x, fun h => x.2 h.1⟩
  let _ := m
  let _ := m'
  have he : Isometry e := Isometry.of_dist_eq fun x y => hext _ _ x.2 y.2
  have hs : Function.Surjective e := fun x => ⟨⟨x, fun h => x.2 ⟨h, rfl⟩⟩, rfl⟩
  rw [completeSpace_iff_isComplete_range he.isUniformInducing, hs.range_eq]
  exact isComplete_univ

/-- Each point of the link is a limit of points of the complement. -/
theorem exists_tendsto {y : L} {c : ℝ} (h : IsDeformedLinkStructure.HasMeridianHolonomy L m y c) :
    ∃ x : ℕ → ↥Lᶜ, Tendsto (fun n => (x n : N)) atTop (𝓝 y) := by
  obtain ⟨φ, -, -, hy, ht, hL, -⟩ := h
  have hmem : ∀ p, p ∈ φ.target := fun p => ht ▸ Set.mem_univ p
  refine ⟨fun n => ⟨φ.symm (1 / ((n : ℂ) + 1), (φ y).2), fun hn => ?_⟩, ?_⟩
  · have := (hL _ (φ.map_target (hmem _))).1 hn
    rw [φ.right_inv (hmem _)] at this
    exact one_div_ne_zero (Nat.cast_add_one_ne_zero n) this
  · have h1 : Tendsto (fun n : ℕ => (1 / ((n : ℂ) + 1), (φ y).2)) atTop (𝓝 (φ y)) := by
      rw [show φ y = (0, (φ y).2) from Prod.ext ((hL y hy).1 y.2) rfl]
      exact tendsto_one_div_add_atTop_nhds_zero_nat.prodMk_nhds tendsto_const_nhds
    have h2 := (φ.symm.continuousAt (x := φ y) (hmem _)).tendsto.comp h1
    rwa [φ.left_inv hy] at h2

/-- The structure is incomplete as soon as the parameter of one component is not `0`. -/
theorem not_completeSpace (hm : IsDeformedLinkStructure L a m) {j : ConnectedComponents L}
    (hj : a j ≠ 0) : ¬ @CompleteSpace _ m.toUniformSpace := by
  intro hcomp
  obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe j
  obtain ⟨x, hx⟩ := exists_tendsto (hm.2.2.2.2 y)
  obtain ⟨-, -, ⟨m', htop, -, hext⟩, -⟩ := hm
  let e : ↥Lᶜ → ↥(deformedLinkVolume.cusps L a)ᶜ := fun x => ⟨x, fun h => x.2 h.1⟩
  have hcl : IsClosed (Set.range e) := by
    rw [← htop]
    let _ := m
    let _ := m'
    have he : Isometry e := Isometry.of_dist_eq fun x y => hext _ _ x.2 y.2
    exact @IsComplete.isClosed _ m'.toUniformSpace _ _
      ((completeSpace_iff_isComplete_range he.isUniformInducing).1 hcomp)
  obtain ⟨z, hz⟩ := hcl.mem_of_tendsto (f := e ∘ x) (b := atTop)
    (tendsto_subtype_rng.2 hx : Tendsto (e ∘ x) atTop (𝓝 ⟨y, fun h => hj h.2⟩))
    (Eventually.of_forall fun n => ⟨x n, rfl⟩)
  exact z.2 (by rw [show (z : N) = y from congrArg Subtype.val hz]; exact y.2)

/-- The distance is measured along paths: two points have midpoints up to any error. -/
theorem exists_dist_lt {Y : Type*} [MetricSpace Y]
    (hY : IsDeformedLinkStructure.IsHyperbolicMetric Y) (x y : Y) {ε : ℝ} (hε : 0 < ε) :
    ∃ z, dist x z < dist x y / 2 + ε ∧ dist z y < dist x y / 2 + ε := by
  have h1 : ⨅ γ : Path x y, eVariationOn γ Set.univ < edist x y + ENNReal.ofReal ε := by
    rw [← hY.2]
    exact ENNReal.lt_add_right (edist_ne_top _ _) (by simpa using hε)
  obtain ⟨γ, hγ⟩ := iInf_lt_iff.1 h1
  obtain ⟨t, ht⟩ : dist x y / 2 ∈ Set.range fun t => dist x (γ t) :=
    intermediate_value_univ 0 1 (by fun_prop)
      ⟨by simpa using div_nonneg (dist_nonneg (x := x) (y := y)) zero_le_two, by simp⟩
  have h2 : edist x (γ t) + edist (γ t) y ≤ eVariationOn γ Set.univ := by
    refine le_trans (add_le_add ?_ ?_) ((eVariationOn.add_le_union γ (s := Set.Iic t)
      (t := Set.Ici t) fun u hu v hv => le_trans hu hv).trans
        (eVariationOn.mono _ (Set.subset_univ _)))
    · simpa using eVariationOn.edist_le γ (s := Set.Iic t) (Set.mem_Iic.2 unitInterval.nonneg')
        (Set.mem_Iic.2 (le_refl t))
    · simpa using eVariationOn.edist_le γ (s := Set.Ici t) (Set.mem_Ici.2 (le_refl t))
        (Set.mem_Ici.2 unitInterval.le_one')
  have h4 := h2.trans_lt hγ
  simp only [edist_dist] at h4
  rw [← ENNReal.ofReal_add dist_nonneg dist_nonneg, ← ENNReal.ofReal_add dist_nonneg hε.le,
    ENNReal.ofReal_lt_ofReal_iff (by positivity)] at h4
  simp only at ht
  exact ⟨γ t, by linarith, by linarith⟩

/-! ### The parameters -/

/-- Every meridian may be turned round: the structure is the same when the parameters of some
components change their signs. -/
theorem isDeformedLinkStructure_congr_abs {b : ConnectedComponents L → ℝ}
    (h : ∀ j, |b j| = |a j|) (hm : IsDeformedLinkStructure L a m) :
    IsDeformedLinkStructure L b m := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hm
  have hC : deformedLinkVolume.cusps L b = deformedLinkVolume.cusps L a := by
    ext x
    simp only [deformedLinkVolume.cusps, Set.mem_ofPred_eq]
    exact exists_congr fun _ => by rw [← abs_eq_zero, h, abs_eq_zero]
  refine ⟨h1, h2, by rwa [hC], h4, fun y => ?_⟩
  rcases abs_eq_abs.1 (h (ConnectedComponents.mk y)) with e | e <;> rw [e]
  exacts [h5 y, (h5 y).neg]

/-- The value depends only on the absolute value of the parameter of each component. -/
theorem deformedLinkVolume_congr_abs {b : ConnectedComponents L → ℝ}
    (h : ∀ j, |b j| = |a j|) : deformedLinkVolume L b = deformedLinkVolume L a :=
  le_antisymm
    (le_iInf fun m => iInf_le_of_le ⟨m.1, isDeformedLinkStructure_congr_abs h m.2⟩ le_rfl)
    (le_iInf fun m => iInf_le_of_le
      ⟨m.1, isDeformedLinkStructure_congr_abs (fun j => (h j).symm) m.2⟩ le_rfl)

/-- A component that is a cusp for one choice of the parameters is one for every other. -/
theorem eq_zero_of_isDeformedLinkStructure [T2Space N] {b : ConnectedComponents L → ℝ}
    (ha : IsDeformedLinkStructure L a m) (hb : IsDeformedLinkStructure L b m)
    {j : ConnectedComponents L} (hj : a j = 0) : b j = 0 := by
  by_contra hj'
  obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe j
  obtain ⟨x, hx⟩ := exists_tendsto (ha.2.2.2.2 y)
  obtain ⟨-, -, ⟨ma, hta, hca, hda⟩, -⟩ := ha
  obtain ⟨-, -, ⟨mb, htb, hcb, hdb⟩, -⟩ := hb
  let xa : ℕ → ↥(deformedLinkVolume.cusps L a)ᶜ := fun n => ⟨x n, fun h => (x n).2 h.1⟩
  let xb : ℕ → ↥(deformedLinkVolume.cusps L b)ᶜ := fun n => ⟨x n, fun h => (x n).2 h.1⟩
  have h1 : Tendsto xb atTop (𝓝 ⟨y, fun h => hj' h.2⟩) := tendsto_subtype_rng.2 hx
  have h2 : @CauchySeq _ _ mb.toUniformSpace _ xb := by
    rw [← htb] at h1
    exact @Tendsto.cauchySeq _ _ mb.toUniformSpace _ _ _ _ h1
  have h3 : @CauchySeq _ _ ma.toUniformSpace _ xa := by
    rw [@Metric.cauchySeq_iff] at h2 ⊢
    exact fun ε hε => (h2 ε hε).imp fun n hn p hp q hq =>
      ((hda (xa p) (xa q) (x p).2 (x q).2).trans
        (hdb (xb p) (xb q) (x p).2 (x q).2).symm).trans_lt (hn p hp q hq)
  obtain ⟨z, hz⟩ := @cauchySeq_tendsto_of_complete _ _ ma.toUniformSpace _ hca _ h3
  rw [hta] at hz
  have hz' := tendsto_nhds_unique (tendsto_subtype_rng.1 hz) hx
  exact z.2 (hz' ▸ ⟨y.2, hj⟩)

/-- **The structure determines the parameters up to sign.** -/
theorem abs_eq_abs_of_isDeformedLinkStructure [T2Space N] [SecondCountableTopology N]
    {b : ConnectedComponents L → ℝ} (ha : IsDeformedLinkStructure L a m)
    (hb : IsDeformedLinkStructure L b m) (j : ConnectedComponents L) : |a j| = |b j| := by
  have h0 : ∀ j, a j = 0 ↔ b j = 0 := fun j =>
    ⟨eq_zero_of_isDeformedLinkStructure ha hb, eq_zero_of_isDeformedLinkStructure hb ha⟩
  by_cases hj : a j = 0
  · rw [hj, (h0 j).1 hj]
  obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe j
  -- the cone angles of the completions of `m`
  let P : Set N → ℝ → Prop := fun C c => ∃ m' : MetricSpace ↥Cᶜ,
    m'.toUniformSpace.toTopologicalSpace = instTopologicalSpaceSubtype ∧
    (∀ (x x' : ↥Cᶜ) (h : (x : N) ∈ Lᶜ) (h' : (x' : N) ∈ Lᶜ),
      m'.dist x x' = m.dist ⟨x, h⟩ ⟨x', h'⟩) ∧
    ∀ h, 0 < c ∧ @ConeModel.HasConeChart _ m' {y | (y : N) ∈ L} c ⟨y, h⟩
  have key : ∀ {b : ConnectedComponents L → ℝ}, IsDeformedLinkStructure L b m →
      P (deformedLinkVolume.cusps L b) (2 * π * |b (ConnectedComponents.mk y)|) := fun {b} hb => by
    obtain ⟨m', h1, -, h3, h4, -⟩ := hb.exists_isConeManifold
    refine ⟨m', h1, h3, fun h => ?_⟩
    have := h4.2 ⟨y, h⟩ y.2
    rwa [deformedLinkVolume.angle, dif_pos (show ((⟨y, h⟩ : ↥(deformedLinkVolume.cusps L b)ᶜ) : N)
      ∈ L from y.2)] at this
  obtain ⟨m₁, h1, h2, h3⟩ := key ha
  have hc : deformedLinkVolume.cusps L b = deformedLinkVolume.cusps L a := by
    ext x
    exact exists_congr fun _ => (h0 _).symm
  obtain ⟨m₂, h4, h5, h6⟩ := hc ▸ key hb
  have hm : m₁ = m₂ := by
    have hd : Dense {x : ↥(deformedLinkVolume.cusps L a)ᶜ | (x : N) ∈ Lᶜ} := fun x => by
      by_cases hx : (x : N) ∈ L
      · obtain ⟨z, hz⟩ := exists_tendsto (ha.2.2.2.2 ⟨x, hx⟩)
        exact mem_closure_of_tendsto (f := fun n => ⟨z n, fun h => (z n).2 h.1⟩)
          (tendsto_subtype_rng.2 hz) (Eventually.of_forall fun n => (z n).2)
      · exact subset_closure hx
    have hcont : ∀ m' : MetricSpace ↥(deformedLinkVolume.cusps L a)ᶜ,
        m'.toUniformSpace.toTopologicalSpace = instTopologicalSpaceSubtype →
        Continuous fun p : ↥(deformedLinkVolume.cusps L a)ᶜ × ↥(deformedLinkVolume.cusps L a)ᶜ =>
          m'.dist p.1 p.2 := fun m' h => by
      rw [← h]
      exact continuous_dist
    have := Continuous.ext_on (hd.prod hd) (hcont m₁ h1) (hcont m₂ h4) fun p hp =>
      (h2 p.1 p.2 hp.1 hp.2).trans (h5 p.1 p.2 hp.1 hp.2).symm
    exact MetricSpace.ext (Dist.ext (funext₂ fun p q => congrFun this (p, q)))
  subst hm
  have h : (y : N) ∈ (deformedLinkVolume.cusps L a)ᶜ := fun h => hj h.2
  have := @ConeModel.eq_of_coneCharts _ m₁ _ _ _ (h3 h).1 (h6 h).1 _ y.2 (h3 h).2 (h6 h).2
  exact mul_left_cancel₀ (by positivity) this

/-! ### Other examples and values -/

/-- The regular part of an orbifold whose singular axes have order two. -/
theorem exists_isDeformedLinkStructure_half : ∃ (N : Type) (_ : TopologicalSpace N) (L : Set N),
    L.Nonempty ∧ ∃ m, IsDeformedLinkStructure L (fun _ => 1 / 2) m := by
  obtain ⟨N, _, L, m, -, -, hne, h1, h2, h3, h4, h5⟩ := Picard.exists_regularPart
  refine ⟨N, inferInstance, L, hne, m, h1, h2,
    h3 _ (Set.eq_empty_of_forall_notMem fun x ⟨_, hx⟩ => by norm_num at hx), h4, fun y => ?_⟩
  obtain ⟨φ, dev, g, k1, k2, k3, k4, k5, k6, k7, k8⟩ := h5 y y.2
  exact ⟨φ, dev, g, k1, k2, k3, k4, k5, k6, k7, fun _ => k8⟩

/-- **The complete structure.** For a link in the 3-sphere the value with all parameters `0` is the
hyperbolic volume of the complement. -/
theorem deformedLinkVolume_zero {n : ℕ}
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1)) :
    deformedLinkVolume L.carrier 0 = Hyperbolic.volume ↥L.complement :=
  deformedLinkVolume_carrier_zero L

/-- A hyperbolic link: for the Borromean rings with all parameters `0` the value is
`16 Λ(π/4) = 7.327…`. -/
theorem deformedLinkVolume_borromeanRings :
    deformedLinkVolume Knot.borromeanRings.carrier 0 = ENNReal.ofReal (16 * lobachevsky (π / 4)) :=
  deformedLinkVolume_borromeanRings_zero

/-- With all parameters `0` the value is at least the hyperbolic volume of the complement. -/
theorem volume_le_deformedLinkVolume_zero [ConnectedSpace ↥Lᶜ] :
    Hyperbolic.volume ↥Lᶜ ≤ deformedLinkVolume L 0 :=
  le_iInf fun m => deformedVolume.volume_le_metricVolume m.1 m.2.1
    (completeSpace_of_zero m.2) m.2.2.1.1

/-- Without a link the value is at least the hyperbolic volume of the space. -/
theorem volume_le_deformedLinkVolume_empty [ConnectedSpace N]
    (a : ConnectedComponents (∅ : Set N) → ℝ) :
    Hyperbolic.volume N ≤ deformedLinkVolume (∅ : Set N) a := by
  let e : ↥(∅ : Set N)ᶜ ≃ₜ N := (Homeomorph.setCongr Set.compl_empty).trans (Homeomorph.Set.univ N)
  have : ConnectedSpace ↥(∅ : Set N)ᶜ := e.symm.surjective.connectedSpace e.symm.continuous
  rw [← volume_congr e, show a = 0 from funext fun j => by
    obtain ⟨x, -⟩ := ConnectedComponents.surjective_coe j
    exact absurd x.2 (Set.notMem_empty _)]
  exact volume_le_deformedLinkVolume_zero

/-- Hyperbolic 3-space carries no such structure: the complete one has infinite volume. -/
theorem not_isDeformedLinkStructure_upperHalfSpace
    (a : ConnectedComponents (∅ : Set UpperHalfSpace) → ℝ)
    (m : MetricSpace ↥(∅ : Set UpperHalfSpace)ᶜ) : ¬IsDeformedLinkStructure ∅ a m := fun h =>
  (((volume_upperHalfSpace.2.symm.le.trans (volume_le_deformedLinkVolume_empty a)).trans
    h.deformedLinkVolume_le).trans_lt h.2.2.2.1).false

/-- A ball of hyperbolic space carries none, though its own metric is hyperbolic and of finite
volume: without a link the structure is complete. -/
theorem deformedLinkVolume_ball (p : UpperHalfSpace) {r : ℝ} (hr : 0 < r)
    (a : ConnectedComponents (∅ : Set ↥(Metric.ball p r)) → ℝ) : deformedLinkVolume ∅ a = ⊤ := by
  have := UpperHalfSpace.contractibleSpace_ball p hr
  exact top_le_iff.1 ((volume_eq_top_of_simplyConnectedSpace).symm.le.trans
    (volume_le_deformedLinkVolume_empty a))

/-- Without a link the 3-sphere carries none. -/
theorem deformedLinkVolume_sphere
    (a : ConnectedComponents (∅ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) → ℝ) :
    deformedLinkVolume ∅ a = ⊤ := by
  have : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  exact top_le_iff.1 (volume_sphere.2.symm.le.trans (volume_le_deformedLinkVolume_empty a))

/-- The unknot in the 3-sphere has no such structure with `a = 1`: the 3-sphere is not
hyperbolic. -/
theorem deformedLinkVolume_unknot_one :
    deformedLinkVolume Knot.unknot.toSphere.carrier (fun _ => 1) = ⊤ := by
  have := isPathConnected_iff_pathConnectedSpace.1
    Knot.unknot.toSphere.isPathConnected_compl_carrier_sphere
  exact (deformedLinkVolume_const Knot.unknot.toSphere.isClosed_carrier one_ne_zero).trans
    deformedVolume_unknot_one

/-- A point is no link: it has no meridian. -/
theorem deformedLinkVolume_point (a : ConnectedComponents (Set.univ : Set Unit) → ℝ) :
    deformedLinkVolume Set.univ a = ⊤ := by
  refine iInf_eq_top.2 fun m => ?_
  obtain ⟨φ, -, -, -, ht, -⟩ := m.2.2.2.2.2 ⟨(), trivial⟩
  have h : ∀ p q : ℂ × ℝ, p = q := fun p q =>
    (φ.right_inv (ht ▸ Set.mem_univ p)).symm.trans (φ.right_inv (ht ▸ Set.mem_univ q))
  exact absurd (congrArg Prod.fst (h 0 1)) zero_ne_one

end Hyperbolic.LinkConeVolumeSanity

end
