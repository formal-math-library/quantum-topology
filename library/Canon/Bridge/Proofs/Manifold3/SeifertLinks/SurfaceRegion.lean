import Canon.Other.Proofs.Lemmas.Manifold.CompactDomain.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Regular.Band
import Canon.Other.Proofs.Lemmas.Manifold.Regular.PairArcs
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Smoothable
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Curves.FlatZero
import Mathlib.Order.Interval.Set.IsoIoo

/-!
# Compact regions of a surface bounded by circles

A compact set of a surface, which need be neither compact nor orientable, lies inside a compact
region whose frontier consists of finitely many circles with annuli about them that avoid a given
set meeting compact sets in finitely many points. The region is the set of points above a regular
value of a smooth function of compact support, for a smooth structure near the compact set; the
annuli are swept out by a flow that raises the function at unit speed.

## Main results

* `Manifold3.exists_compactRegion_of_isManifold`: the region in a smooth surface.
* `Manifold3.exists_compactRegion`: the region in a topological surface.
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Manifold3

section Smooth

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M] {f : M → ℝ}

/-- A point at which the derivative in some chart is not zero. -/
private theorem mfderiv_ne_zero_of_chart (hf : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ f) {x z : M}
    (hx : x ∈ (chartAt (EuclideanSpace ℝ (Fin 2)) z).source)
    (hd : fderiv ℝ (f ∘ (chartAt (EuclideanSpace ℝ (Fin 2)) z).symm)
      (chartAt (EuclideanSpace ℝ (Fin 2)) z x) ≠ 0) :
    mfderiv (𝓡 2) 𝓘(ℝ) f x ≠ 0 := by
  set c := chartAt (EuclideanSpace ℝ (Fin 2)) z
  intro h0
  refine hd ?_
  have hc : MDifferentiableAt (𝓡 2) (𝓡 2) c.symm (c x) :=
    mdifferentiableAt_atlas_symm (chart_mem_atlas _ z) (c.map_source hx)
  have hf' : MDifferentiableAt (𝓡 2) 𝓘(ℝ) f (c.symm (c x)) :=
    (hf _).mdifferentiableAt (by simp)
  rw [← mfderiv_eq_fderiv, mfderiv_comp (c x) hf' hc, c.left_inv hx, h0]
  exact ContinuousLinearMap.zero_comp _

/-- The zero set of a function regular on it has flat zeros. -/
private theorem isFlatZero_of_regular (hf : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ f) {t : ℝ}
    (hreg : ∀ x, f x = t → ∃ z, x ∈ (chartAt (EuclideanSpace ℝ (Fin 2)) z).source ∧
      fderiv ℝ (f ∘ (chartAt (EuclideanSpace ℝ (Fin 2)) z).symm)
        (chartAt (EuclideanSpace ℝ (Fin 2)) z x) ≠ 0) :
    Canon.IsFlatZero fun x => f x - t := fun x hx => by
  obtain ⟨z, hxz, hd⟩ := hreg x (sub_eq_zero.1 hx)
  set c := chartAt (EuclideanSpace ℝ (Fin 2)) z
  obtain ⟨φ, hp, -, -, -, hφ0⟩ := Canon.exists_coordinateChange_of_fderiv_ne_zero c.open_target
    (g := fun q => f (c.symm q) - t)
    ((contMDiffOn_iff_contDiffOn.1 (hf.comp_contMDiffOn contMDiffOn_chart_symm)).sub
      contDiffOn_const)
    (c.map_source hxz) (by rw [fderiv_sub_const]; exact hd)
  set w : EuclideanSpace ℝ (Fin 2) ≃ₜ ℂ :=
    Complex.orthonormalBasisOneI.repr.symm.toHomeomorph.trans
      (Homeomorph.mulLeft₀ Complex.I Complex.I_ne_zero)
  refine ⟨(c ≫ₕ φ).transHomeomorph w, ⟨hxz, hp⟩, fun y hy => ?_⟩
  have h : (w (φ (c y))).im = f y - t := by
    have := hφ0 (c y) hy.2
    rw [c.left_inv hy.1] at this
    rw [← this]
    simp [w, Complex.orthonormalBasisOneI_repr_symm_apply]
  simp [OpenPartialHomeomorph.transHomeomorph_apply, h]

/-- About a compact set of a smooth surface there is a compact region bounded by finitely many
circles, with annuli about them avoiding a set that is finite on compact sets. -/
theorem exists_compactRegion_of_isManifold [T2Space M] [SecondCountableTopology M]
    {C D : Set M} (hC : IsCompact C) (hD : ∀ K, IsCompact K → (D ∩ K).Finite) :
    ∃ (m : ℕ) (a : Fin m → Circle × ℝ → M) (B₀ : Set M), IsCompact B₀ ∧ C ⊆ interior B₀ ∧
      (∀ j, IsOpenEmbedding (a j) ∧ Disjoint (range (a j)) D) ∧
      Pairwise (Disjoint on fun j => range (a j)) ∧
      frontier B₀ = ⋃ j, range (fun u => a j (u, 0)) ∧ ∀ j p, a j p ∈ B₀ ↔ 0 ≤ p.2 := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 2)) M
  obtain ⟨K, hK, hCK⟩ := exists_compact_superset hC
  obtain ⟨F, hF1, hF0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := (⊤ : ℕ∞))
    (𝓡 2) hC.isClosed hCK
  -- rescale, so that no value at a point of `D` lies strictly between zero and one
  obtain ⟨u, hu0, hu1, huD⟩ : ∃ u : ℝ, 0 < u ∧ u ≤ 1 ∧ ∀ x ∈ D ∩ K, F x ∉ Ioo 0 u := by
    have hfin : (insert 1 (F '' (D ∩ K) ∩ Ioi 0)).Finite :=
      (((hD K hK).image _).inter_of_left _).insert _
    obtain ⟨u, hu, hmin⟩ := hfin.exists_minimalFor id _ (insert_nonempty _ _)
    have hle : ∀ v ∈ insert 1 (F '' (D ∩ K) ∩ Ioi 0), u ≤ v := fun v hv =>
      (le_total u v).elim id fun h => hmin hv h
    refine ⟨u, ?_, hle 1 (mem_insert _ _), fun x hx hxu => ?_⟩
    · rcases hu with rfl | hu
      · exact one_pos
      · exact hu.2
    · exact (hle _ (.inr ⟨mem_image_of_mem _ hx, hxu.1⟩)).not_gt hxu.2
  let g : M → ℝ := fun x => u⁻¹ * F x
  have hg : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ g := contMDiff_const.mul F.contMDiff
  obtain ⟨t, ht, hreg⟩ := Canon.exists_regularValue hg
  have hg0 : ∀ x ∉ K, g x = 0 := fun x hx => by simp [g, hF0 x hx]
  have hgD : ∀ x ∈ D, g x ∉ Ioo 0 1 := fun x hx h => by
    by_cases hxK : x ∈ K
    · refine huD x ⟨hx, hxK⟩ ⟨?_, ?_⟩
      · exact pos_of_mul_pos_right h.1 (inv_nonneg.2 hu0.le)
      · have := (inv_mul_lt_iff₀ hu0).1 h.2
        rwa [mul_one] at this
    · exact absurd h.1 (by rw [hg0 x hxK]; exact lt_irrefl _)
  have hgC : ∀ x ∈ C, t < g x := fun x hx => by
    have : F x = 1 := hF1.self_of_nhdsSet x hx
    simp only [g, this, mul_one]
    exact ht.2.trans_le ((one_le_inv₀ hu0).2 hu1)
  -- a band about the value without critical points
  set R : Set M := {x | ∃ z, x ∈ (chartAt (EuclideanSpace ℝ (Fin 2)) z).source ∧
    fderiv ℝ (g ∘ (chartAt (EuclideanSpace ℝ (Fin 2)) z).symm)
      (chartAt (EuclideanSpace ℝ (Fin 2)) z x) ≠ 0}
  have hR : IsOpen R := by
    rw [show R = ⋃ z, (chartAt (EuclideanSpace ℝ (Fin 2)) z).source ∩
      (fun x => fderiv ℝ (g ∘ (chartAt (EuclideanSpace ℝ (Fin 2)) z).symm)
        (chartAt (EuclideanSpace ℝ (Fin 2)) z x)) ⁻¹' {0}ᶜ by ext x; simp [R]]
    refine isOpen_iUnion fun z => ContinuousOn.isOpen_inter_preimage ?_
      (chartAt (EuclideanSpace ℝ (Fin 2)) z).open_source isOpen_compl_singleton
    exact ((contMDiffOn_iff_contDiffOn.1
      (hg.comp_contMDiffOn contMDiffOn_chart_symm)).continuousOn_fderiv_of_isOpen
        (chartAt (EuclideanSpace ℝ (Fin 2)) z).open_target (by simp)).comp
      (chartAt (EuclideanSpace ℝ (Fin 2)) z).continuousOn
      fun x hx => (chartAt (EuclideanSpace ℝ (Fin 2)) z).map_source hx
  obtain ⟨δ, hδ, hδ0, hδ1, hδR⟩ : ∃ δ, 0 < δ ∧ δ < t ∧ t + δ < 1 ∧
      ∀ x, g x ∈ Icc (t - δ) (t + δ) → x ∈ R := by
    have hcl : IsClosed (g '' (K \ R)) := ((hK.diff hR).image hg.continuous).isClosed
    have htn : t ∉ g '' (K \ R) := fun ⟨x, hx, hxt⟩ => hx.2 (hreg x hxt)
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl t htn
    refine ⟨min ε (min t (1 - t)) / 2, ?_, ?_, ?_, fun x hx => ?_⟩
    · have := ht.1; have := ht.2; positivity
    · linarith [(min_le_right ε (min t (1 - t))).trans (min_le_left t (1 - t)), ht.1]
    · linarith [(min_le_right ε (min t (1 - t))).trans (min_le_right t (1 - t)), ht.2]
    · have hm : min ε (min t (1 - t)) ≤ ε := min_le_left _ _
      have hxK : x ∈ K := by
        by_contra h
        rw [hg0 x h] at hx
        linarith [hx.1, (min_le_right ε (min t (1 - t))).trans (min_le_left t (1 - t)), ht.1]
      by_contra hxR
      refine hball ?_ (mem_image_of_mem g ⟨hxK, hxR⟩)
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hx.1, hx.2]
  have hbandK : g ⁻¹' Icc (t - δ) (t + δ) ⊆ K := fun x hx => by
    by_contra h
    rw [mem_preimage, hg0 x h] at hx
    linarith [hx.1]
  obtain ⟨Φ, X, hΦ⟩ := Canon.exists_isFlowCollar_band hg
    (hK.of_isClosed_subset (isClosed_Icc.preimage hg.continuous) hbandK)
    fun x hx => by
      obtain ⟨z, hxz, hd⟩ := hδR x hx
      exact mfderiv_ne_zero_of_chart hg hxz hd
  rw [show (t - δ + (t + δ)) / 2 = t by ring, show (t + δ - (t - δ)) / 2 = δ by ring] at hΦ
  -- the level and its circles
  set L : Set M := (fun x => g x - t) ⁻¹' {0}
  have hLband : ∀ x ∈ L, g x ∈ Ioo (t - δ) (t + δ) := fun x hx => by
    have : g x = t := sub_eq_zero.1 hx
    constructor <;> linarith
  have hL : IsCompact L := hK.of_isClosed_subset
    (isClosed_singleton.preimage (hg.continuous.sub continuous_const))
    fun x hx => hbandK (Ioo_subset_Icc_self (hLband x hx))
  have harc : Canon.HasArcs L := (isFlatZero_of_regular hg hreg).hasArcs
  have hfin := Canon.finite_image_connectedComponentIn hL harc
  let k := hfin.toFinset.equivFin.symm
  have hk : ∀ j, ∃ x ∈ L, connectedComponentIn L x = (k j).1 := fun j =>
    hfin.mem_toFinset.1 (k j).2
  choose x₀ hx₀ hkx using hk
  have hγ : ∀ j, ∃ γ : C(Circle, M), Injective γ ∧ range γ = connectedComponentIn L (x₀ j) :=
    fun j => Canon.exists_circle_range_eq hL harc (hx₀ j)
  choose γ hγi hγr using hγ
  have hγL : ∀ j v, γ j v ∈ L := fun j v =>
    connectedComponentIn_subset L (x₀ j) (hγr j ▸ mem_range_self v)
  let ι : ∀ j, Circle → L := fun j v => ⟨γ j v, hγL j v⟩
  have hι : ∀ j, IsOpenEmbedding (ι j) := fun j => by
    have := harc.locallyConnectedSpace
    have hc : Continuous (ι j) := (γ j).continuous.subtype_mk _
    refine ⟨(hc.isClosedEmbedding fun v w h => hγi j (congrArg Subtype.val h)).isEmbedding, ?_⟩
    convert isOpen_connectedComponent (x := (⟨x₀ j, hx₀ j⟩ : L)) using 1
    apply Subtype.val_injective.image_injective
    rw [← range_comp, ← connectedComponentIn_eq_image (hx₀ j)]
    exact hγr j
  -- the annulus over the whole level
  let sq : ℝ ≃ₜ Ioo (-1 : ℝ) 1 := (orderIsoIooNegOneOne ℝ).toHomeomorph
  have hsq0 : (sq 0 : ℝ) = 0 := by simp [sq, orderIsoIooNegOneOne, Set.codRestrict]
  have hsq : ∀ s : ℝ, 0 ≤ (sq s : ℝ) ↔ 0 ≤ s := fun s => by
    have h : sq 0 ≤ sq s ↔ 0 ≤ s := (orderIsoIooNegOneOne ℝ).le_iff_le
    rw [← Subtype.coe_le_coe, hsq0] at h
    exact h
  have hs : ∀ s, |δ * (sq s : ℝ)| < δ := fun s => by
    rw [abs_mul, abs_of_pos hδ]
    exact mul_lt_of_lt_one_right hδ (abs_lt.2 (sq s).2)
  set Ω : Set M := g ⁻¹' Ioo (t - δ) (t + δ)
  let A : L × ℝ → M := fun p => Φ (δ * (sq p.2 : ℝ)) p.1
  have hA : ∀ p, A p ∈ Ω ∧ g (A p) = t + δ * (sq p.2 : ℝ) ∧
      Canon.collarProjection (fun x => g x - t) Φ (A p) = p.1 := fun p => by
    obtain ⟨h1, h2, h3⟩ := hΦ.flow_mem (hLband _ p.1.2) p.1.2 (hs p.2)
    exact ⟨h1, eq_add_of_sub_eq' h2, h3⟩
  have hAc : Continuous A := hΦ.continuous_flow.comp <| ((continuous_const.mul
    (continuous_subtype_val.comp (sq.continuous.comp continuous_snd)))).prodMk
      (continuous_subtype_val.comp continuous_fst)
  have hsqi : ∀ x : Ω, (g x - t) / δ ∈ Ioo (-1 : ℝ) 1 := fun x => by
    have h1 := x.2.1; have h2 := x.2.2
    constructor
    · rw [lt_div_iff₀ hδ]; linarith
    · rw [div_lt_iff₀ hδ]; linarith
  let Ainv : Ω → L × ℝ := fun x =>
    (⟨_, (hΦ.projection_mem x.2).2⟩, sq.symm ⟨(g x - t) / δ, hsqi x⟩)
  let e : L × ℝ ≃ₜ Ω :=
    { toFun := fun p => ⟨A p, (hA p).1⟩
      invFun := Ainv
      left_inv := fun p => by
        refine Prod.ext (Subtype.ext (hA p).2.2) (sq.symm_apply_eq.2 (Subtype.ext ?_))
        show (g (A p) - t) / δ = _
        rw [(hA p).2.1]
        field_simp
        ring
      right_inv := fun x => Subtype.ext <| by
        show Φ (δ * (sq (sq.symm _) : ℝ)) _ = (x : M)
        rw [sq.apply_symm_apply, mul_div_cancel₀ _ hδ.ne']
        exact hΦ.flow_projection x.1
      continuous_toFun := hAc.subtype_mk _
      continuous_invFun := Continuous.prodMk
        ((hΦ.contMDiffOn_projection.continuousOn.comp_continuous continuous_subtype_val
          fun x => x.2).subtype_mk _)
        (sq.symm.continuous.comp
          ((((hg.continuous.comp continuous_subtype_val).sub continuous_const).div_const
            δ).subtype_mk _)) }
  have hAo : IsOpenEmbedding A :=
    (isOpen_Ioo.preimage hg.continuous).isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding
  refine ⟨_, fun j p => A (ι j p.1, p.2), {x | t ≤ g x}, ?_, ?_, ?_, ?_, ?_, fun j p => ?_⟩
  · exact hK.of_isClosed_subset (isClosed_le continuous_const hg.continuous)
      fun x hx => by_contra fun h => (ht.1.trans_le hx).ne' (hg0 x h)
  · exact fun x hx => interior_maximal (fun y hy => le_of_lt (show t < g y from hy))
      (isOpen_lt continuous_const hg.continuous) (hgC x hx)
  · refine fun j => ⟨hAo.comp ((hι j).prodMap IsOpenEmbedding.id), ?_⟩
    rw [disjoint_left]
    rintro _ ⟨p, rfl⟩ hp
    have h : A (ι j p.1, p.2) ∈ Ω := (hA _).1
    exact hgD _ hp ⟨by linarith [h.1], by linarith [h.2]⟩
  · refine fun i j hij => disjoint_left.2 ?_
    rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    have h := congrArg (Subtype.val ∘ Prod.fst) (hAo.injective hq)
    have hij' : connectedComponentIn L (x₀ i) = connectedComponentIn L (x₀ j) := by
      have hp : γ i p.1 ∈ connectedComponentIn L (x₀ i) := hγr i ▸ mem_range_self p.1
      have hq' : γ j q.1 ∈ connectedComponentIn L (x₀ j) := hγr j ▸ mem_range_self q.1
      rw [connectedComponentIn_eq hp, connectedComponentIn_eq hq']
      exact congrArg _ h.symm
    exact hij (k.injective (Subtype.ext (by rw [← hkx i, hij', hkx j])))
  · have hA0 : ∀ z : L, A (z, 0) = z := fun z => by simp [A, hsq0, hΦ.zero]
    have hfr : frontier {x | t ≤ g x} = L := by
      rw [(isClosed_le continuous_const hg.continuous).frontier_eq]
      ext x
      refine ⟨fun ⟨hxt, hxi⟩ => ?_, fun hx => ⟨(sub_eq_zero.1 hx).ge, fun hxi => ?_⟩⟩
      · refine sub_eq_zero.2 ((le_antisymm hxt (not_lt.1 fun h => hxi ?_)).symm)
        exact interior_maximal (fun y hy => le_of_lt (show t < g y from hy))
          (isOpen_lt continuous_const hg.continuous) h
      · have hc : Continuous fun s => Φ s x :=
          hΦ.continuous_flow.comp (continuous_id.prodMk continuous_const)
        have hn : {x | t ≤ g x} ∈ 𝓝 (Φ 0 x) := by
          rw [hΦ.zero]; exact mem_interior_iff_mem_nhds.1 hxi
        obtain ⟨ε, hε, hεB⟩ := Metric.mem_nhds_iff.1 (hc.continuousAt.preimage_mem_nhds hn)
        set s := -(min ε δ / 2) with hsdef
        have hm : 0 < min ε δ := lt_min hε hδ
        have hsδ : |s| < δ := by
          rw [hsdef, abs_neg, abs_of_pos (half_pos hm)]; linarith [min_le_right ε δ]
        have hle : t ≤ g (Φ s x) := hεB (by
          rw [Metric.mem_ball, Real.dist_0_eq_abs, hsdef, abs_neg, abs_of_pos (half_pos hm)]
          linarith [min_le_left ε δ])
        have := (hΦ.flow_mem (hLband _ hx) hx hsδ).2.1
        linarith
    rw [hfr]
    ext x
    simp only [mem_iUnion, mem_range, hA0]
    refine ⟨fun hx => ?_, fun ⟨j, v, hv⟩ => hv ▸ hγL j v⟩
    obtain ⟨j, hj⟩ := k.surjective
      ⟨connectedComponentIn L x, hfin.mem_toFinset.2 (mem_image_of_mem _ hx)⟩
    have hxj : x ∈ range (γ j) := by
      rw [hγr j, hkx j, hj]
      exact mem_connectedComponentIn hx
    obtain ⟨v, hv⟩ := hxj
    exact ⟨j, v, hv⟩
  · rw [mem_ofPred_eq, (hA _).2.1, le_add_iff_nonneg_right, mul_nonneg_iff_of_pos_left hδ, hsq]

end Smooth

/-- An open set covered by a smooth family of plane charts is a smooth surface. -/
private theorem exists_isManifold_of_isSmoothFamily {B : Type*} [TopologicalSpace B]
    {𝒜 : Set (OpenPartialHomeomorph B ℂ)} (h : Canon.IsSmoothFamily 𝒜)
    (O : TopologicalSpace.Opens B) (hO : ∀ x ∈ O, ∃ χ ∈ 𝒜, x ∈ χ.source) :
    ∃ cs : ChartedSpace (EuclideanSpace ℝ (Fin 2)) O,
      @IsManifold ℝ _ _ _ _ _ _ (𝓡 2) ∞ O _ cs := by
  rcases isEmpty_or_nonempty O with hempty | hne
  · exact ⟨ChartedSpace.empty _ _, @isManifold_of_contDiffOn ℝ _ _ _ _ _ _ (𝓡 2) ∞ O _
      (ChartedSpace.empty _ _) fun e _ he => absurd he (notMem_empty e)⟩
  set r : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr
  choose χ hχ hxχ using hO
  let to2 : OpenPartialHomeomorph B ℂ → OpenPartialHomeomorph O (EuclideanSpace ℝ (Fin 2)) :=
    fun e => (e.subtypeRestr hne).trans r.toHomeomorph.toOpenPartialHomeomorph
  let cs : ChartedSpace (EuclideanSpace ℝ (Fin 2)) O :=
    { atlas := to2 '' 𝒜
      chartAt := fun x => to2 (χ x x.2)
      mem_chart_source := fun x => by simp [to2, hxχ x x.2]
      chart_mem_atlas := fun x => mem_image_of_mem _ (hχ x x.2) }
  refine ⟨cs, @isManifold_of_contDiffOn ℝ _ _ _ _ _ _ (𝓡 2) ∞ O _ cs ?_⟩
  rintro _ _ ⟨e, he, rfl⟩ ⟨e', he', rfl⟩
  rintro z hz
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, range_id, inter_univ,
    preimage_id_eq, id_eq] at hz
  obtain ⟨hz₁, hz₂⟩ := hz
  have hz₁' : r.symm z ∈ (e.subtypeRestr hne).target := by simpa [to2] using hz₁
  have hz₁'' : r.symm z ∈ e.target := e.subtypeRestr_target_subset hne hz₁'
  have hval : ∀ w ∈ (e.subtypeRestr hne).target,
      (((e.subtypeRestr hne).symm w : O) : B) = e.symm w := fun w hw =>
    e.subtypeRestr_symm_apply hne hw
  have hz₂' : e.symm (r.symm z) ∈ e'.source := by
    rw [← hval _ hz₁']
    simpa [to2] using hz₂
  have hreg := h e' he' _ hz₂' e he (e.map_target hz₁'')
  rw [e.right_inv hz₁''] at hreg
  refine ((r.contDiff.contDiffAt.comp z (hreg.contDiffAt.comp z r.symm.contDiff.contDiffAt)
    ).congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [r.symm.continuous.continuousAt.preimage_mem_nhds
    ((e.subtypeRestr hne).open_target.mem_nhds hz₁')] with w hw
  simp [to2, hval _ hw]

/-- About a compact set of a surface there is a compact region bounded by finitely many circles,
with annuli about them avoiding a set that is finite on compact sets. -/
theorem exists_compactRegion {B : Type*} [TopologicalSpace B] [T2Space B]
    [SecondCountableTopology B] [LocallyCompactSpace B] (hB : Canon.HasPlaneCharts B)
    {C D : Set B} (hC : IsCompact C) (hD : ∀ K, IsCompact K → (D ∩ K).Finite) :
    ∃ (m : ℕ) (a : Fin m → Circle × ℝ → B) (B₀ : Set B), IsCompact B₀ ∧ C ⊆ interior B₀ ∧
      (∀ j, IsOpenEmbedding (a j) ∧ Disjoint (range (a j)) D) ∧
      Pairwise (Disjoint on fun j => range (a j)) ∧
      frontier B₀ = ⋃ j, range (fun u => a j (u, 0)) ∧ ∀ j p, a j p ∈ B₀ ↔ 0 ≤ p.2 := by
  obtain ⟨K, hK, hCK⟩ := exists_compact_superset hC
  obtain ⟨𝒜, h𝒜, hcov⟩ := Canon.exists_isSmoothFamily_of_isCompact hB hK
  let O : TopologicalSpace.Opens B := ⟨interior K, isOpen_interior⟩
  obtain ⟨cs, hcs⟩ := exists_isManifold_of_isSmoothFamily h𝒜 O
    fun x hx => hcov x (interior_subset hx)
  have hv : IsOpenEmbedding ((↑) : O → B) := O.isOpen.isOpenEmbedding_subtypeVal
  have hC' : IsCompact (Subtype.val ⁻¹' C : Set O) :=
    hv.isInducing.isCompact_preimage' hC fun x hx => ⟨⟨x, hCK hx⟩, rfl⟩
  have hD' : ∀ K' : Set O, IsCompact K' → (Subtype.val ⁻¹' D ∩ K').Finite := fun K' hK' =>
    ((hD _ (hK'.image continuous_subtype_val)).preimage hv.injective.injOn).subset
      fun x hx => ⟨hx.1, x, hx.2, rfl⟩
  obtain ⟨m, a, B₀, hB₀, hCB₀, ha, hd, hfr, hside⟩ :=
    exists_compactRegion_of_isManifold hC' hD'
  have hint : interior (Subtype.val '' B₀) = Subtype.val '' interior B₀ := by
    refine subset_antisymm (fun y hy => ?_) (hv.isOpenMap.image_interior_subset B₀)
    obtain ⟨x, hx, rfl⟩ := interior_subset hy
    refine ⟨x, ?_, rfl⟩
    have : x ∈ Subtype.val ⁻¹' interior (Subtype.val '' B₀) := hy
    rw [hv.isOpenMap.preimage_interior_eq_interior_preimage continuous_subtype_val,
      hv.injective.preimage_image] at this
    exact this
  refine ⟨m, fun j p => (a j p : B), Subtype.val '' B₀, hB₀.image continuous_subtype_val,
    fun x hx => hint ▸ ⟨⟨x, hCK hx⟩, hCB₀ hx, rfl⟩, fun j => ⟨hv.comp (ha j).1, ?_⟩, ?_, ?_,
    fun j p => hv.injective.mem_set_image.trans (hside j p)⟩
  · rw [disjoint_left]
    rintro _ ⟨p, rfl⟩ hp
    exact disjoint_left.1 (ha j).2 (mem_range_self p) hp
  · exact fun i j hij => disjoint_left.2 fun _ ⟨p, hp⟩ ⟨q, hq⟩ =>
      disjoint_left.1 (hd hij) (mem_range_self p) ⟨q, hv.injective (hq.trans hp.symm)⟩
  · rw [(hB₀.image continuous_subtype_val).isClosed.frontier_eq, hint, ← image_sdiff hv.injective,
      ← hB₀.isClosed.frontier_eq, hfr, image_iUnion]
    exact iUnion_congr fun j => (range_comp _ _).symm

end Manifold3

end
