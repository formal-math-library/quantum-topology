/-
A band for surgery along an arc of the boundary that returns to a surface.
-/
import Canon.Bridge.Proofs.Manifold3.BandSurgery.ArcStrip
import Canon.Bridge.Proofs.Manifold3.BandSurgery.Lift
import Canon.Bridge.Proofs.Manifold3.BandSurgery.Rim
import Canon.Bridge.Proofs.Manifold3.BandSurgery.SameSide

/-!
# The band along a returning arc

Over the strip along the arc the collar gives a chart of the manifold. A slab that is thin enough
meets it only next to the two lines, where the level is a multiple of the distance to the nearer
line. The two multiples have one sign, as the arc returns to the side it left and is homotopic
into the surface.

## Main results

* `Canon.exists_slabBand_of_arc`
-/

noncomputable section

open Set Filter Function Topology
open Manifold.BoundaryChart
open scoped Manifold ContDiff unitInterval

namespace Canon


private abbrev E₂ := EuclideanSpace ℝ (Fin 2)
private abbrev E₃ := EuclideanSpace ℝ (Fin 3)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M] {S : Set M}

omit [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M] in
/-- The slab at a multiple of its height. -/
private theorem exists_scaledSlab (D : CutFrame S) {s : ℝ} (hs : s ≠ 0) (hs3 : |s| ≤ 3) :
    ∃ e : S × Ioo (-1 : ℝ) 1 → M, IsOpenEmbedding e ∧
      (∀ x : S, e (x, ⟨0, by norm_num⟩) = x) ∧ (∀ p, D.level (e p) = s * p.2) ∧
      range e = {z | z ∈ range D.slab ∧ |D.level z| < |s|} ∧
      (∀ p, e p ∈ manifoldBoundary 3 M ↔ (p.1 : M) ∈ manifoldBoundary 3 M) ∧
      ∀ p, ∃ q, e p = D.slab q ∧ (q.2 : ℝ) = s * p.2 := by
  have hlt : ∀ t : Ioo (-1 : ℝ) 1, |s * t| < |s| := fun t => by
    rw [abs_mul]
    exact mul_lt_of_lt_one_right (abs_pos.2 hs) (abs_lt.2 t.2)
  let μ : Ioo (-1 : ℝ) 1 → Ioo (-3 : ℝ) 3 := fun t =>
    ⟨s * t, abs_lt.1 ((hlt t).trans_le hs3)⟩
  have hμ : IsOpenEmbedding μ := .of_comp _ isOpen_Ioo.isOpenEmbedding_subtypeVal
    ((Homeomorph.mulLeft₀ s hs).isOpenEmbedding.comp isOpen_Ioo.isOpenEmbedding_subtypeVal)
  refine ⟨fun p => D.slab (p.1, μ p.2), D.isOpenEmbedding.comp (IsOpenEmbedding.id.prodMap hμ),
    fun x => ?_, fun p => D.level_slab _, Subset.antisymm ?_ ?_, fun p => D.slab_mem_boundary _,
    fun p => ⟨_, rfl, rfl⟩⟩
  · show D.slab (x, μ _) = x
    rw [show μ ⟨0, by norm_num⟩ = ⟨0, by norm_num⟩ from Subtype.ext (mul_zero s), D.slab_zero]
  · rintro _ ⟨p, rfl⟩
    refine ⟨mem_range_self _, ?_⟩
    rw [D.level_slab]
    exact hlt p.2
  · rintro _ ⟨⟨⟨x, u⟩, rfl⟩, h⟩
    rw [D.level_slab] at h
    refine ⟨(x, ⟨(u : ℝ) / s, abs_lt.1 ?_⟩), ?_⟩
    · rwa [abs_div, div_lt_one (abs_pos.2 hs)]
    · show D.slab (x, μ _) = D.slab (x, u)
      congr 2
      exact Subtype.ext (mul_div_cancel₀ (u : ℝ) hs)

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- A thin slab misses a compact set off the surface. -/
private theorem exists_thinSlab (D : CutFrame S) (hS : IsClosed S) {K : Set M} (hK : IsCompact K)
    (hKS : Disjoint K S) :
    ∃ b > 0, ∀ z ∈ range D.slab, |D.level z| < b → z ∉ K := by
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS.isCompact
  obtain ⟨u, J, -, hJ, hu, h0J, hJK⟩ := generalized_tube_lemma (isCompact_univ (X := S))
    (isCompact_singleton (x := (⟨0, by norm_num⟩ : Ioo (-3 : ℝ) 3)))
    (hK.isClosed.isOpen_compl.preimage D.isOpenEmbedding.continuous) (by
      rintro ⟨x, t⟩ ⟨-, rfl : t = _⟩ hmem
      exact disjoint_left.1 hKS hmem (by rw [D.slab_zero]; exact x.2))
  obtain ⟨J', hJ', rfl⟩ := isOpen_induced_iff.1 hJ
  obtain ⟨b, hb, hbJ⟩ := Metric.isOpen_iff.1 hJ' 0 (h0J rfl)
  refine ⟨b, hb, ?_⟩
  rintro _ ⟨⟨x, t⟩, rfl⟩ hlev hmem
  refine hJK (mk_mem_prod (hu (mem_univ x)) (hbJ ?_)) hmem
  rw [Metric.mem_ball, Real.dist_eq, sub_zero]
  rwa [D.level_slab] at hlev

/-- **The band over a strip** on which the level is one multiple of the distance to either
line. -/
private theorem exists_slabBand_of_strip (D : CutFrame S) (hS : IsClosed S)
    {a b : manifoldBoundary 3 M}
    (Θ : OpenPartialHomeomorph ((𝓡∂ 3).boundary M) E₂) {m κ : ℝ}
    (hΘ : letI : ChartedSpace E₂ ((𝓡∂ 3).boundary M) := boundaryChartedSpace 3 M
      ContMDiffOn (𝓡 2) (𝓡 2) ∞ Θ Θ.source ∧ ContMDiffOn (𝓡 2) (𝓡 2) ∞ Θ.symm Θ.target)
    (hm : 0 < m) (hm2 : m < 1 / 2) (hκ : κ ≠ 0)
    (htarget : Θ.target = {p | p 0 ∈ Ioo (-m) (1 + m) ∧ p 1 ∈ Ioo (-1 : ℝ) 1})
    (hlines : ∀ p ∈ Θ.target, (Θ.symm p : M) ∈ S ↔ p 0 = 0 ∨ p 0 = 1)
    (h0 : ∀ p ∈ Θ.target, |p 0| < m → D.level (Θ.symm p : M) = κ * p 0)
    (h1 : ∀ p ∈ Θ.target, |1 - p 0| < m → D.level (Θ.symm p : M) = κ * (1 - p 0))
    (ax : Path a b) (hax : ∀ t : I, (ax t : M) = Θ.symm !₂[(t : ℝ), 0]) :
    ∃ B : SlabBand S, ∀ t : I, B.axis t = ax t := by
  let : ChartedSpace E₂ ((𝓡∂ 3).boundary M) := boundaryChartedSpace 3 M
  have : IsManifold (𝓡 2) ∞ ((𝓡∂ 3).boundary M) := isManifold_boundary 3 M
  -- the middle of the strip and a slab that misses it
  let Kp : Set E₂ := {p | p 0 ∈ Icc (m / 2) (1 - m / 2) ∧ p 1 ∈ Icc (-(1 / 2) : ℝ) (1 / 2)}
  have hKp : IsCompact Kp := by
    have : IsCompact ((fun q : ℝ × ℝ => (!₂[q.1, q.2] : E₂)) ''
        Icc (m / 2) (1 - m / 2) ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2)) :=
      (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
    convert this using 1
    ext v
    constructor
    · exact fun hv => ⟨(v 0, v 1), ⟨hv.1, hv.2⟩, by ext i; fin_cases i <;> simp⟩
    · rintro ⟨q, ⟨hq, hq'⟩, rfl⟩
      exact ⟨by simpa using hq, by simpa using hq'⟩
  have hKt : Kp ⊆ Θ.target := fun p ⟨⟨h, h'⟩, k, k'⟩ => htarget.ge
    ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  let K : Set M := (fun p => (Θ.symm p : M)) '' Kp
  have hK : IsCompact K := hKp.image_of_continuousOn
    (continuous_subtype_val.comp_continuousOn (Θ.continuousOn_symm.mono hKt))
  obtain ⟨d, hd, hthin⟩ := exists_thinSlab D hS hK <| disjoint_left.2 <| by
    rintro _ ⟨p, hp, rfl⟩ hpS
    rcases (hlines p (hKt hp)).1 hpS with h | h <;> linarith [hp.1.1, hp.1.2]
  set c := min d 3 / |κ| with hcdef
  have hκ' : 0 < |κ| := abs_pos.2 hκ
  have hc : 0 < c := div_pos (lt_min hd three_pos) hκ'
  have hs : |κ * c| = min d 3 := by
    rw [abs_mul, abs_of_pos hc, hcdef, mul_div_cancel₀ _ hκ'.ne']
  obtain ⟨e, he, he0, helev, herange, hebd, -⟩ :=
    exists_scaledSlab D (mul_ne_zero hκ hc.ne') (hs.trans_le (min_le_right _ _))
  -- the strip of half the width
  let A : E₂ ≃ₜ E₂ :=
    { toFun := fun v => !₂[v 0, 2 * v 1]
      invFun := fun v => !₂[v 0, v 1 / 2]
      left_inv := fun v => by ext i; fin_cases i <;> simp
      right_inv := fun v => by ext i; fin_cases i <;> simp [mul_div_cancel₀]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let T : Set E₂ := {p | p 0 ∈ Ioo (-(m / 2)) (1 + m / 2) ∧ p 1 ∈ Ioo (-1 : ℝ) 1}
  have hT : IsOpen T :=
    (isOpen_Ioo.preimage (by fun_prop : Continuous fun v : E₂ => v 0)).inter
      (isOpen_Ioo.preimage (by fun_prop : Continuous fun v : E₂ => v 1))
  let Φ := ((Θ ≫ₕ A.toOpenPartialHomeomorph).symm.restrOpen T hT).symm
  have hAT : ∀ p ∈ T, (!₂[p 0, p 1 / 2] : E₂) ∈ Θ.target := fun p hp => htarget.ge
    ⟨by simp; constructor <;> linarith [hp.1.1, hp.1.2],
      by simp; constructor <;> linarith [hp.2.1, hp.2.2]⟩
  have hΦt : Φ.target = T := inter_eq_right.2 fun p hp => ⟨mem_univ _, hAT p hp⟩
  have hΦs : Φ.source ⊆ Θ.source := fun z hz => hz.1.1
  have hA : ContDiff ℝ ∞ (A : E₂ → E₂) ∧ ContDiff ℝ ∞ (A.symm : E₂ → E₂) := by
    constructor <;> refine contDiff_euclidean.2 fun i => ?_ <;> fin_cases i
    · exact contDiff_piLp_apply 2 (i := (0 : Fin 2))
    · exact contDiff_const.mul (contDiff_piLp_apply 2 (i := (1 : Fin 2)))
    · exact contDiff_piLp_apply 2 (i := (0 : Fin 2))
    · exact (contDiff_piLp_apply 2 (i := (1 : Fin 2))).div_const 2
  obtain ⟨E, hE, hEt, hEz⟩ := D.exists_productChart
    (Homeomorph.setCongr manifoldBoundary_eq_boundary a) Φ
    ⟨hA.1.contMDiff.comp_contMDiffOn (hΘ.1.mono hΦs),
      hΘ.2.comp hA.2.contMDiff.contMDiffOn fun p hp => by
        rw [hΦt] at hp; exact hAT p hp⟩ D.depth_pos D.depth_lt.le
  let U : Set (EuclideanHalfSpace 3) := {p | BandModel.radiusSq p.1 < 1}
  have hU : IsOpen U := isOpen_Iio.preimage
    (BandModel.contDiff_radiusSq.continuous.comp continuous_subtype_val)
  have hW : IsOpen (E.source ∩ E ⁻¹' U) := E.isOpen_inter_preimage hU
  let C := E.restr (E.source ∩ E ⁻¹' U)
  have hCt : C.target = {p | p.1 1 ∈ Ioo (-(m / 2)) (1 + m / 2) ∧ BandModel.radiusSq p.1 < 1} := by
    show E.target ∩ E.symm ⁻¹' interior (E.source ∩ E ⁻¹' U) = _
    rw [hW.interior_eq]
    ext p
    constructor
    · rintro ⟨hp, hp', hpU⟩
      rw [mem_preimage, E.right_inv hp] at hpU
      rw [hEt, hΦt] at hp
      exact ⟨by simpa using hp.2.1, hpU⟩
    · rintro ⟨hp1, hp2⟩
      have hp : p ∈ E.target := by
        rw [hEt, hΦt]
        simp only [BandModel.radiusSq] at hp2
        refine ⟨by nlinarith [sq_nonneg (p.1 2), p.2], by simpa using hp1, ?_⟩
        refine abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 ?_)
        show p.1 2 ^ 2 < 1
        nlinarith [sq_nonneg (p.1 0)]
      exact ⟨hp, E.map_target hp, by rwa [mem_preimage, E.right_inv hp]⟩
  have hCs : ∀ z ∈ C.source, z ∈ E.source ∧ (E z).1 1 ∈ Ioo (-(m / 2)) (1 + m / 2) := fun z hz =>
    ⟨hz.1, (hCt.le (C.map_source hz)).1⟩
  -- a point of the chart and its point of the boundary
  have hfoot : ∀ z ∈ C.source, ∃ p ∈ Θ.target, ∃ q : manifoldBoundary 3 M × Ico (0 : ℝ) 1,
      D.collar q = z ∧ (q.2 : ℝ) ≤ D.depth ∧ (q.1 : M) = Θ.symm p ∧ p 0 = (E z).1 1 ∧
        p 1 ∈ Icc (-(1 / 2) : ℝ) (1 / 2) := by
    intro z hz
    obtain ⟨⟨q, rfl⟩, hh, -, hb, hbs, hbe⟩ := hEz z (hCs z hz).1
    rw [D.isCollar.height_apply] at hh
    set y : (𝓡∂ 3).boundary M := ⟨D.proj (D.collar q), hb⟩
    have hy : Θ y ∈ Θ.target := Θ.map_source (hΦs hbs)
    have hΦy : Φ y = !₂[Θ y 0, 2 * Θ y 1] := rfl
    rw [hΦy] at hbe
    have hT' : (!₂[Θ y 0, 2 * Θ y 1] : E₂) ∈ T := hΦy ▸ hΦt ▸ Φ.map_source hbs
    refine ⟨Θ y, hy, q, rfl, hh.le, ?_,
      by simpa using congrArg (fun w : E₂ => w 0) hbe, ?_⟩
    · rw [Θ.left_inv (hΦs hbs)]
      exact (D.isCollar.proj_apply q).symm
    · have := hT'.2
      simp at this
      constructor <;> linarith [this.1, this.2]
  have hregular : ∀ x ∈ S, ∃ v : E₃, (x ∈ (𝓡∂ 3).boundary M → v 0 = 0) ∧
      mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun z => D.level z / κ) x v ≠ (0 : ℝ) := by
    intro x hx
    obtain ⟨v, hv, hv'⟩ := D.exists_tangent_regular hx
    refine ⟨v, hv, ?_⟩
    rw [show (fun z => D.level z / κ) = κ⁻¹ • D.level from funext fun z => div_eq_inv_mul _ _,
      const_smul_mfderiv ((D.smooth_level.contMDiffAt (D.isOpenEmbedding.isOpen_range.mem_nhds
        ⟨_, D.slab_zero ⟨x, hx⟩⟩)).mdifferentiableAt (by simp))]
    exact mul_ne_zero (inv_ne_zero hκ) hv'
  have hsub : range e ⊆ range D.slab := fun z hz => (herange.le hz).1
  let B : SlabBand S :=
  { dom := range e
    level := fun z => D.level z / κ
    chart := C
    margin := m / 2
    width := c
    slab := e
    isOpen_dom := he.isOpen_range
    smooth := ((D.smooth_level.mono hsub).div_const κ)
    eq_zero := Subset.antisymm
      (fun x hx => ⟨⟨_, he0 ⟨x, hx⟩⟩, by
        show D.level x / κ = 0
        have h := helev (⟨x, hx⟩, ⟨0, by norm_num⟩)
        rw [he0, mul_zero] at h
        rw [show D.level x = 0 from h, zero_div]⟩)
      (by
        rintro _ ⟨⟨p, rfl⟩, h⟩
        have h' : D.level (e p) / κ = 0 := h
        rw [helev, div_eq_zero_iff, or_iff_left hκ, mul_eq_zero,
          or_iff_right (mul_ne_zero hκ hc.ne')] at h'
        rw [show p = (p.1, ⟨0, by norm_num⟩) from Prod.ext rfl (Subtype.ext h'), he0]
        exact p.1.2)
    regular := hregular
    mem_atlas := restr_mem_maximalAtlas (contDiffGroupoid ∞ (𝓡∂ 3)) hE hW
    margin_pos := half_pos hm
    margin_lt := by linarith
    target_eq := hCt
    level_eq := fun x hx hxd => by
      obtain ⟨p, hp, q, rfl, hqd, hqp, hp0, hp1⟩ := hfoot x hx
      obtain ⟨hxs, hlev⟩ := herange.le hxd
      have hqs : (q.1 : M) ∈ range D.slab := (D.collar_mem_slab q hqd).1 hxs
      have heq : D.level (q.1 : M) = D.level (D.collar q) :=
        (congrArg D.level (D.isCollar.proj_apply q)).symm.trans
          (D.level_proj q hqd hqs).self_of_nhds
      have hnot : (Θ.symm p : M) ∉ K := hthin _ (hqp ▸ hqs) (by
        rw [← hqp, heq]
        exact hlev.trans_le (hs.trans_le (min_le_left _ _)))
      have hr := (hCs _ hx).2
      rw [← hp0] at hr
      show ((E (D.collar q)).1 1 < m / 2 ∧ D.level (D.collar q) / κ = (E (D.collar q)).1 1) ∨
        (1 - m / 2 < (E (D.collar q)).1 1 ∧ D.level (D.collar q) / κ = 1 - (E (D.collar q)).1 1)
      rw [← hp0, ← heq, hqp]
      rcases lt_or_ge (p 0) (m / 2) with h | h
      · refine .inl ⟨h, ?_⟩
        rw [h0 p hp (abs_lt.2 ⟨by linarith [hr.1], by linarith⟩), mul_div_cancel_left₀ _ hκ]
      · have h' : 1 - m / 2 < p 0 := not_le.1 fun h' => hnot ⟨p, ⟨⟨h, h'⟩, hp1⟩, rfl⟩
        refine .inr ⟨h', ?_⟩
        rw [h1 p hp (abs_lt.2 ⟨by linarith [hr.2], by linarith⟩), mul_div_cancel_left₀ _ hκ]
    mem_of_end := fun x hx hend => by
      obtain ⟨p, hp, q, rfl, -, hqp, hp0, -⟩ := hfoot x hx
      rw [D.isCollar.mem_iff, hqp, hlines p hp, hp0]
      exact hend
    width_pos := hc
    isOpenEmbedding := he
    dom_eq := rfl
    slab_zero := he0
    level_slab := fun p => by
      show D.level (e p) / κ = c * p.2
      rw [helev, mul_assoc, mul_div_cancel_left₀ _ hκ]
    slab_mem_boundary := hebd }
  refine ⟨B, fun t => Subtype.ext ?_⟩
  set z : M := B.bottom ((t : ℝ), 0)
  have hzs : z ∈ C.source := B.bottom_mem_source t.2 (by norm_num)
  have hco : (E z).1 = !₂[0, (t : ℝ), 0] := B.coord_bottom t.2 (by norm_num)
  obtain ⟨hzc, -, hh, hb', hbs, hbe⟩ := hEz z (hCs z hzs).1
  have hzb : z ∈ manifoldBoundary 3 M := B.bottom_mem_boundary t.2 (by norm_num)
  have hpz : D.proj z = z := by
    have h := D.isCollar.proj_apply (⟨z, hzb⟩, ⟨0, le_rfl, one_pos⟩)
    rwa [D.isCollar.apply_zero] at h
  set y : (𝓡∂ 3).boundary M := ⟨D.proj z, hb'⟩
  have hy : Θ y = !₂[(t : ℝ), 0] := by
    have h : (!₂[Θ y 0, 2 * Θ y 1] : E₂) = !₂[(E z).1 1, (E z).1 2] := hbe
    rw [hco] at h
    ext i
    fin_cases i
    · simpa using congrArg (fun w : E₂ => w 0) h
    · simpa using congrArg (fun w : E₂ => w 1) h
  show z = (ax t : M)
  rw [hax, ← hy, Θ.left_inv (hΦs hbs)]
  exact hpz.symm

/-- **The band along a returning arc.** An arc of the boundary with its ends on a cut surface, its
interior off it, that is homotopic into it, is homotopic in the boundary to the axis of a band. -/
theorem exists_slabBand_of_arc (hS : NormalSurfaces.Haken.Hierarchy.IsCutSurface S)
    {a b : manifoldBoundary 3 M} (δ : Path a b) (hδ : Injective δ)
    (hfree : ∀ t, (δ t : M) ∈ S → t = 0 ∨ t = 1) (ha : (a : M) ∈ S) (hb : (b : M) ∈ S)
    (γ : Path (a : M) b) (hγ : range γ ⊆ S)
    (hhom : (δ.map continuous_subtype_val).Homotopic γ) :
    ∃ (B : SlabBand S) (h0 : B.foot₀ = a) (h1 : B.foot₁ = b),
      (B.axis.cast h0.symm h1.symm).Homotopic δ := by
  obtain ⟨hSs, -, hc, -, f, ⟨θ, hθ, hθf⟩, hno⟩ := hS
  obtain ⟨D⟩ := hSs.nonempty_cutFrame
  obtain ⟨Θ, m, κ₀, κ₁, hΘ, hm, hm2, hκ, hκκ, htarget, hlines, h0, h1, ax, hax, haxδ⟩ :=
    D.exists_boundaryStrip hSs.1 δ hδ hfree ha hb
  have hmem : ∀ t : I, (!₂[(t : ℝ), 0] : E₂) ∈ Θ.target := fun t => htarget.ge
    ⟨⟨by simp; linarith [t.2.1], by simp; linarith [t.2.2]⟩, by simp⟩
  have hκ₁ : κ₁ = κ₀ := by
    refine (abs_eq_abs.1 hκκ).resolve_right fun hneg => ?_
    have : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.1 hc.isPreconnected
    set c := min 1 (3 / |κ₀|)
    have hc0 : 0 < c := lt_min one_pos (div_pos three_pos (abs_pos.2 hκ))
    obtain ⟨e, he, he0, helev, herange, -, -⟩ := exists_scaledSlab D
      (mul_ne_zero hκ hc0.ne') (by
        rw [abs_mul, abs_of_pos hc0]
        exact ((le_div_iff₀' (abs_pos.2 hκ)).1 (min_le_right _ _)))
    have hside : ∀ (t : I) (x : ℝ), (Θ.symm !₂[(t : ℝ), 0] : M) ∈ range D.slab →
        D.level (Θ.symm !₂[(t : ℝ), 0] : M) = κ₀ * x → |x| < c →
        ∃ p, e p = ax t ∧ (p.2 : ℝ) * c = x := fun t x hs hl hx => by
      obtain ⟨p, hp⟩ : (Θ.symm !₂[(t : ℝ), 0] : M) ∈ range e := herange.ge ⟨hs, by
        rw [hl, abs_mul, abs_mul, abs_of_pos hc0]
        exact mul_lt_mul_of_pos_left hx (abs_pos.2 hκ)⟩
      refine ⟨p, hp.trans (hax t).symm, mul_left_cancel₀ hκ ?_⟩
      rw [← hl, ← hp, helev]
      ring
    refine false_of_opposite_sides hSs.1 he he0 f hθ hθf
      (fun ⟨L, hL, hLf⟩ => hno ⟨L, hL.continuousOn, fun x _ => hLf x⟩)
      (ax.map continuous_subtype_val) (fun t ht => ?_) ha hb γ hγ
      ((haxδ.map ⟨Subtype.val, continuous_subtype_val⟩).trans hhom) ?_ ?_
    · rcases (hlines _ (hmem t)).1 (hax t ▸ ht) with h | h
      · exact .inl (Subtype.ext (by simpa using h))
      · exact .inr (Subtype.ext (by simpa using h))
    · filter_upwards [Ioo_mem_nhdsGT (lt_min hm hc0)] with t ht
      have htI : t ∈ Icc (0 : ℝ) 1 :=
        ⟨ht.1.le, by linarith [ht.2.trans_le (min_le_left _ _)]⟩
      have hta : |(!₂[t, 0] : E₂) 0| < m := by
        simpa [abs_of_pos ht.1] using ht.2.trans_le (min_le_left _ _)
      obtain ⟨hs, hl⟩ := h0 _ (hmem ⟨t, htI⟩) hta
      obtain ⟨p, hp, hpx⟩ := hside ⟨t, htI⟩ t hs (by simpa using hl)
        (by rw [abs_of_pos ht.1]; exact ht.2.trans_le (min_le_right _ _))
      refine ⟨p, ?_, ?_⟩
      · show 0 < (p.2 : ℝ)
        exact pos_of_mul_pos_left (hpx ▸ ht.1) hc0.le
      · rw [Path.extend_apply _ htI]
        exact hp
    · filter_upwards [Ioo_mem_nhdsLT (sub_lt_self (1 : ℝ) (lt_min hm hc0))] with t ht
      have htI : t ∈ Icc (0 : ℝ) 1 :=
        ⟨by linarith [ht.1, min_le_left m c], ht.2.le⟩
      have hx : |1 - t| < min m c := by
        rw [abs_of_pos (sub_pos.2 ht.2)]
        linarith [ht.1]
      obtain ⟨hs, hl⟩ := h1 _ (hmem ⟨t, htI⟩) (by simpa using hx.trans_le (min_le_left _ _))
      obtain ⟨p, hp, hpx⟩ := hside ⟨t, htI⟩ (-(1 - t)) hs (by
        rw [hl, hneg]
        simp
        ring) (by rw [abs_neg]; exact hx.trans_le (min_le_right _ _))
      refine ⟨p, ?_, ?_⟩
      · show (p.2 : ℝ) < 0
        by_contra hle
        nlinarith [not_lt.1 hle, ht.2]
      · rw [Path.extend_apply _ htI]
        exact hp
  rw [hκ₁] at h1
  obtain ⟨B, hB⟩ := exists_slabBand_of_strip D hSs.1 Θ hΘ hm hm2 hκ htarget hlines
    (fun p hp h => (h0 p hp h).2) (fun p hp h => (h1 p hp h).2) ax hax
  refine ⟨B, by simpa using hB 0, by simpa using hB 1, ?_⟩
  convert haxδ
  exact Path.ext (funext hB)

end Canon

end
