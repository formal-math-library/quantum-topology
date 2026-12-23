/-
A collar of the boundary of a surface with given lines over given arcs.
-/
import Canon.Lemmas.DefectTQFT.FRS.Existence.Collar
import Canon.Lemmas.OpenClosedTFT.Smoothing.CollarExtend
import Canon.Lemmas.Bordism.Cut

/-!
# A collar through bands

Let finitely many disjoint bands stand on the boundary of a compact surface.  After a linear
change of the depth, some collar of the boundary has the transversals of the bands as its lines
over given closed arcs, stays away from a closed set of interior points, and has its other
lines away from a closed set which meets the boundary in the open arcs only.

Each band, squeezed onto the half plane, is a chart which carries the segment `[-1, 1]` of the
edge over the given arc, and vertical lines to transversals; the collar extends these charts.

## Main results

* `DefectTQFT.FRS.exists_collar_through`: the collar.
-/

open Set Filter Function Manifold
open scoped ContDiff Topology

noncomputable section

namespace DefectTQFT.FRS

open OpenClosedTFT (planeCoord planePoint planeCoord_mem planeCoord_planePoint contMDiff_planeCoord)

/-- The line squeezes smoothly into an interval, the segment `[-1, 1]` over a given subsegment. -/
theorem exists_lineSqueeze {a b a' b' : ℝ} (ha : a < a') (hab : a' ≤ b') (hb : b' < b) :
    ∃ τ : ℝ → ℝ, ContDiff ℝ ∞ τ ∧ (∀ u, 0 < deriv τ u) ∧ (∀ u, τ u ∈ Ioo a b) ∧
      Icc a' b' ⊆ τ '' Icc (-1) 1 := by
  have hL : 0 < b - a := by linarith
  set s : ℝ → ℝ := fun φ => Real.tan (Real.pi * ((φ - a) / (b - a) - 1 / 2)) with hs
  set R : ℝ := max 1 (max (s b') (-(s a'))) with hR
  have hR0 : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
  set τ : ℝ → ℝ := fun u => a + (b - a) * (1 / 2 + Real.arctan (R * u) / Real.pi) with hτ
  have hd : ∀ u, HasDerivAt τ ((b - a) * ((1 / (1 + (R * u) ^ 2) * (R * 1)) / Real.pi)) u :=
    fun u => ((((((hasDerivAt_id u).const_mul R).arctan).div_const Real.pi).const_add
      (1 / 2)).const_mul (b - a)).const_add a
  have hmem : ∀ u, τ u ∈ Ioo a b := fun u => by
    have h := Real.arctan_mem_Ioo (R * u)
    have h1 : -(1 / 2) < Real.arctan (R * u) / Real.pi := by
      rw [lt_div_iff₀ Real.pi_pos]
      linarith [h.1]
    have h2 : Real.arctan (R * u) / Real.pi < 1 / 2 := by
      rw [div_lt_iff₀ Real.pi_pos]
      linarith [h.2]
    constructor <;> simp only [hτ] <;> nlinarith
  have harg : ∀ φ ∈ Ioo a b,
      Real.arctan (s φ) = Real.pi * ((φ - a) / (b - a) - 1 / 2) := fun φ hφ => by
    have h1 : 0 < (φ - a) / (b - a) := div_pos (by linarith [hφ.1]) hL
    have h2 : (φ - a) / (b - a) < 1 := (div_lt_one hL).2 (by linarith [hφ.2])
    exact Real.arctan_tan (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  have hlow : τ (-1) ≤ a' := by
    have h1 : Real.arctan (R * -1) ≤ Real.arctan (s a') := Real.arctan_mono (by
      linarith [(le_max_right (s b') (-(s a'))).trans (le_max_right 1 _)])
    rw [harg a' ⟨ha, hab.trans_lt hb⟩] at h1
    have h2 : Real.arctan (R * -1) / Real.pi ≤ (a' - a) / (b - a) - 1 / 2 := by
      rw [div_le_iff₀ Real.pi_pos]
      linarith
    calc τ (-1) ≤ a + (b - a) * ((a' - a) / (b - a)) := by
          simp only [hτ]
          gcongr
          linarith
      _ = a' := by field_simp; ring
  have hhigh : b' ≤ τ 1 := by
    have h1 : Real.arctan (s b') ≤ Real.arctan (R * 1) := Real.arctan_mono (by
      rw [mul_one]
      exact (le_max_left (s b') (-(s a'))).trans (le_max_right 1 _))
    rw [harg b' ⟨ha.trans_le hab, hb⟩] at h1
    have h2 : (b' - a) / (b - a) - 1 / 2 ≤ Real.arctan (R * 1) / Real.pi := by
      rw [le_div_iff₀ Real.pi_pos]
      linarith
    calc b' = a + (b - a) * ((b' - a) / (b - a)) := by field_simp; ring
      _ ≤ τ 1 := by
          simp only [hτ]
          gcongr
          linarith
  have hc : ContDiff ℝ ∞ τ := contDiff_const.add (contDiff_const.mul (contDiff_const.add
    ((Real.contDiff_arctan.comp (contDiff_const.mul contDiff_id)).div_const _)))
  refine ⟨τ, hc, fun u => ?_, hmem, fun φ hφ => intermediate_value_Icc (by norm_num)
    hc.continuous.continuousOn ⟨hlow.trans hφ.1, hφ.2.trans hhigh⟩⟩
  rw [(hd u).deriv]
  positivity

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [IsManifold (𝓡∂ 2) ∞ X]

/-- **A band is a half plane chart**: vertical lines go to transversals, near the edge at the
same speed, and the segment `[-1, 1]` of the edge covers the given arc. -/
theorem exists_bandChart {q : ℝ × ℝ → X} {a b a' b' : ℝ} (ha : a < a') (hab : a' ≤ b')
    (hb : b' < b) (hq : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ q (Ico 0 1 ×ˢ Ioo a b))
    (hbd : ∀ p ∈ Ico (0 : ℝ) 1 ×ˢ Ioo a b, q p ∈ (𝓡∂ 2).boundary X ↔ p.1 = 0)
    (hinj : InjOn q (Ico 0 1 ×ˢ Ioo a b))
    (hreg : ∀ p ∈ Ico (0 : ℝ) 1 ×ˢ Ioo a b, Injective
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) q (Ico 0 1 ×ˢ Ioo a b) p)) :
    ∃ (e : EuclideanHalfSpace 2 → X) (τ : ℝ → ℝ),
      IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ e ∧ Injective e ∧
      range e ⊆ q '' (Ico 0 1 ×ˢ Ioo a b) ∧ Continuous τ ∧ Icc a' b' ⊆ τ '' Icc (-1) 1 ∧
      (∀ u t, 0 ≤ t → t ≤ 1 / 4 → e (planePoint ⟨u, t⟩) = q (t, τ u)) ∧
      ∀ x, e x ∈ (𝓡∂ 2).boundary X → e x = q (0, τ (planeCoord x).re) := by
  obtain ⟨τ, hτ, hτd, hτm, hτs⟩ := exists_lineSqueeze ha hab hb
  obtain ⟨σ, hσ, hσd, hσ0, hσ1⟩ := exists_contDiff_squeeze (zero_lt_one (α := ℝ))
  have hσz : σ 0 = 0 := hσ0 0 (by norm_num)
  have hσm := strictMono_of_deriv_pos hσd
  have hτm' := strictMono_of_deriv_pos hτd
  set g : ℂ → ℝ × ℝ := fun z => (σ z.im, τ z.re) with hg
  have hmem : ∀ x, g (planeCoord x) ∈ Ico (0 : ℝ) 1 ×ˢ Ioo a b := fun x =>
    ⟨⟨hσz ▸ hσm.monotone (planeCoord_mem x), hσ1 _⟩, hτm _⟩
  have hgs : ContDiff ℝ ∞ g := (hσ.comp Complex.imCLM.contDiff).prodMk
    (hτ.comp Complex.reCLM.contDiff)
  have hgp : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) ∞ (g ∘ planeCoord) :=
    hgs.contMDiff.comp contMDiff_planeCoord
  set e : EuclideanHalfSpace 2 → X := fun x => q (g (planeCoord x)) with he
  have hes : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ e := hq.comp_contMDiff hgp hmem
  have hei : Injective e := fun x y h => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj (hinj (hmem x) (hmem y) h)
    rw [← OpenClosedTFT.planePoint_planeCoord x, ← OpenClosedTFT.planePoint_planeCoord y,
      Complex.ext (hτm'.injective h2) (hσm.injective h1)]
  have heb : ∀ x, e x ∈ (𝓡∂ 2).boundary X ↔ (planeCoord x).im = 0 := fun x => by
    rw [hbd _ (hmem x)]
    exact ⟨fun h => hσm.injective (h.trans hσz.symm), fun h => (congrArg σ h).trans hσz⟩
  have hdi : ∀ x, Injective (mfderiv (𝓡∂ 2) (𝓡∂ 2) e x) := fun x => by
    have h1 := hasMFDerivAt_iff_hasFDerivAt.2
      (((hσ.differentiable (by simp) _).hasFDerivAt.comp (planeCoord x)
        Complex.imCLM.hasFDerivAt).prodMk
      ((hτ.differentiable (by simp) _).hasFDerivAt.comp (planeCoord x)
        Complex.reCLM.hasFDerivAt))
    have h2 := ((hq.mdifferentiableOn (by simp)) _ (hmem x)).hasMFDerivWithinAt.comp x
      (h1.comp x (contMDiff_planeCoord.mdifferentiableAt (by simp)).hasMFDerivAt
        ).hasMFDerivWithinAt (s := univ) fun y _ => hmem y
    rw [hasMFDerivWithinAt_univ] at h2
    have h3 : HasMFDerivAt (𝓡∂ 2) (𝓡∂ 2) e x _ := h2
    rw [h3.mfderiv]
    have hg' : Injective ((fderiv ℝ σ (Complex.imCLM (planeCoord x)) ∘SL Complex.imCLM).prod
        (fderiv ℝ τ (Complex.reCLM (planeCoord x)) ∘SL Complex.reCLM)) := fun v w h => by
      obtain ⟨hi, hr⟩ := Prod.mk.inj h
      refine Complex.ext ?_ ?_
      · exact mul_right_cancel₀ (hτd (planeCoord x).re).ne'
          (by simpa [fderiv_eq_smul_deriv] using hr)
      · exact mul_right_cancel₀ (hσd (planeCoord x).im).ne'
          (by simpa [fderiv_eq_smul_deriv] using hi)
    exact (hreg _ (hmem x)).comp (hg'.comp (OpenClosedTFT.injective_mfderiv_planeCoord x))
  refine ⟨e, τ, fun x => ?_, hei, ?_, hτ.continuous, hτs, fun u t h0 h1 => ?_, fun x hx => ?_⟩
  · refine isLocalDiffeomorphAt_of_bijective_mfderiv_of_boundary hes ?_
      (Eventually.of_forall fun y hy => (heb y).2 ((mem_boundary_euclideanHalfSpace_iff y).1 hy))
    let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      mfderiv (𝓡∂ 2) (𝓡∂ 2) e x
    exact ⟨hdi x, LinearMap.surjective_of_injective (f := D.toLinearMap) (hdi x)⟩
  · rintro _ ⟨x, rfl⟩
    exact mem_image_of_mem q (hmem x)
  · simp only [he, hg, planeCoord_planePoint (show (⟨u, t⟩ : ℂ) ∈ OpenClosedTFT.upperPlane from h0),
      hσ0 t (by linarith)]
  · simp only [he, hg, (heb x).1 hx, hσz]

/-- **A collar with given lines over given arcs.**  The given bands are jointly injective; for
every small `κ` some collar has the lines `t ↦ q i (κ t, φ)` over the closed arcs up to depth
`5`, is away from `K` up to that depth, and its other lines are away from `L`. -/
theorem exists_collar_through [T2Space X] [CompactSpace X]
    (o : Manifold.Orientation (𝓡∂ 2) X) {ι : Type} [Finite ι] (q : ι → ℝ × ℝ → X)
    (lo hi lo' hi' : ι → ℝ) (hord : ∀ i, lo i < lo' i ∧ lo' i < hi' i ∧ hi' i < hi i)
    (hq : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (q i) (Ico 0 1 ×ˢ Ioo (lo i) (hi i)))
    (hbd : ∀ i, ∀ p ∈ Ico (0 : ℝ) 1 ×ˢ Ioo (lo i) (hi i),
      q i p ∈ (𝓡∂ 2).boundary X ↔ p.1 = 0)
    (hinj : ∀ i, ∀ p ∈ Ico (0 : ℝ) 1 ×ˢ Ioo (lo i) (hi i), ∀ j,
      ∀ p' ∈ Ico (0 : ℝ) 1 ×ˢ Ioo (lo j) (hi j), q i p = q j p' → i = j ∧ p = p')
    (hreg : ∀ i, ∀ p ∈ Ico (0 : ℝ) 1 ×ˢ Ioo (lo i) (hi i), Function.Injective
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (q i) (Ico 0 1 ×ˢ Ioo (lo i) (hi i)) p))
    {K L : Set X} (hK : IsClosed K) (hKi : K ⊆ (𝓡∂ 2).interior X) (hL : IsClosed L)
    (hLb : L ∩ (𝓡∂ 2).boundary X ⊆ ⋃ i, (fun φ => q i (0, φ)) '' Ioo (lo' i) (hi' i)) :
    ∃ κ₀ > (0 : ℝ), ∀ κ ∈ Ioc (0 : ℝ) κ₀, ∃ c : BoundaryCollar X,
      (∀ i, ∀ φ ∈ Icc (lo' i) (hi' i), ∃ m, ∀ t ∈ Icc (0 : ℝ) 5, c.point t m = q i (κ * t, φ)) ∧
      (∀ p, halfLineCoord p.1 ≤ 5 → c.map p ∉ K) ∧
      ∀ m, (∀ i, ∀ φ ∈ Icc (lo' i) (hi' i), c.point 0 m ≠ q i (0, φ)) →
        ∀ t ∈ Icc (0 : ℝ) 5, c.point t m ∉ L := by
  let : ChartedSpace (EuclideanSpace ℝ (Fin 1)) ((𝓡∂ 2).boundary X) :=
    BoundaryChart.boundaryChartedSpace 2 X
  have : IsManifold (𝓡 1) ∞ ((𝓡∂ 2).boundary X) := BoundaryChart.isManifold_boundary 2 X
  have : CompactSpace ((𝓡∂ 2).boundary X) := compactSpace_boundary
  choose e τ he hei her hτ hτs hline hedge using fun i => exists_bandChart (hord i).1
    (hord i).2.1.le (hord i).2.2 (hq i) (hbd i)
    (fun p hp p' hp' h => (hinj i p hp i p' hp' h).2) (hreg i)
  obtain ⟨c, hc, hci, hc0, hce, -⟩ := OpenClosedTFT.exists_collar_extending (κ := PEmpty.{1}) e
    he hei (fun i j hij => disjoint_left.2 fun x hx hy => by
      obtain ⟨p, hp, rfl⟩ := her i hx
      obtain ⟨p', hp', h⟩ := her j hy
      exact hij (hinj i p hp j p' hp' h.symm).1)
    (fun k => k.elim) (fun k => k.elim) (fun k => k.elim) (fun k => k.elim)
    (fun _ k => k.elim)
  -- near the bottom the collar has the three properties
  have hev : ∀ᶠ T in 𝓝 (halfLineMk 0 : EuclideanHalfSpace 1), halfLineCoord T < 1 / 4 ∧
      (∀ i, ∀ b ∈ (Subtype.val : (𝓡∂ 2).boundary X → X) ⁻¹'
          ((fun u : ℝ => e i (planePoint u)) '' Icc (-1) 1),
        c (T, b) = e i (planePoint (OpenClosedTFT.IsCollarGerm.straight (e i) (T, b)))) ∧
      (∀ b, c (T, b) ∉ K) ∧
      ∀ b : (𝓡∂ 2).boundary X,
        c (T, b) ∉ L ∨ ∃ i, ∃ φ ∈ Icc (lo' i) (hi' i), b.1 = q i (0, φ) := by
    simp only [eventually_and]
    refine ⟨continuous_halfLineCoord.continuousAt.eventually_lt_const (by norm_num),
      eventually_all.2 fun i => ?_, ?_, ?_⟩
    · refine IsCompact.eventually_forall_of_forall_eventually (IsClosed.isCompact ?_) ?_
      · exact (isCompact_Icc.image ((he i).contMDiff.continuous.comp
          (OpenClosedTFT.continuous_planePoint.comp Complex.continuous_ofReal))).isClosed.preimage
          continuous_subtype_val
      · rintro b ⟨u, hu, hb⟩
        exact hce i b u (abs_le.2 hu) hb.symm
    · refine (isCompact_univ.eventually_forall_of_forall_eventually
        (P := fun T b => c (T, b) ∉ K) fun b _ => ?_).mono fun T h b => h b (mem_univ _)
      refine hc.contMDiff.continuous.continuousAt.eventually (hK.isOpen_compl.mem_nhds ?_)
      rw [mem_compl_iff, hc0]
      exact fun hb => ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 (hKi hb) b.2
    · refine (isCompact_univ.eventually_forall_of_forall_eventually
        (P := fun T (b : (𝓡∂ 2).boundary X) =>
          c (T, b) ∉ L ∨ ∃ i, ∃ φ ∈ Icc (lo' i) (hi' i), b.1 = q i (0, φ))
        fun b _ => ?_).mono fun T h b => h b (mem_univ _)
      by_cases hb : b.1 ∈ L
      · obtain ⟨i, φ, hφ, hbφ⟩ := mem_iUnion.1 (hLb ⟨hb, b.2⟩)
        obtain ⟨u, hu, rfl⟩ := hτs i (Ioo_subset_Icc_self hφ)
        have hU : IsOpen ((fun p : EuclideanHalfSpace 1 × (𝓡∂ 2).boundary X => p.2.1) ⁻¹'
            (e i '' {x | τ i (planeCoord x).re ∈ Ioo (lo' i) (hi' i)})) :=
          ((he i).isOpenMap _ (isOpen_Ioo.preimage ((hτ i).comp
            (Complex.continuous_re.comp OpenClosedTFT.continuous_planeCoord)))).preimage
            (continuous_subtype_val.comp continuous_snd)
        have hu0 : (u : ℂ) ∈ OpenClosedTFT.upperPlane := by simp [OpenClosedTFT.upperPlane]
        filter_upwards [hU.mem_nhds (⟨planePoint u, by
          simpa [planeCoord_planePoint hu0] using hφ,
          (hline i u 0 le_rfl (by norm_num)).trans hbφ⟩)] with p hp
        obtain ⟨x, hx, hxp⟩ := hp
        exact Or.inr ⟨i, _, Ioo_subset_Icc_self hx,
          hxp.symm.trans (hedge i x (hxp ▸ p.2.2))⟩
      · refine (hc.contMDiff.continuous.continuousAt.eventually
          (hL.isOpen_compl.mem_nhds ?_)).mono fun p hp => Or.inl hp
        rwa [mem_compl_iff, hc0]
  obtain ⟨U, hU, hUo, hU0⟩ := eventually_nhds_iff.1 hev
  obtain ⟨ε, hε, hεU⟩ := exists_halfLineCoord_lt_subset hUo hU0
  refine ⟨ε / 6, by positivity, fun κ hκ => ?_⟩
  set s : ℝ → ℝ := fun t => κ * t with hs
  have hsd : ∀ t, 0 < deriv s t := fun t => by
    rw [hs, deriv_const_mul_field, deriv_id'', mul_one]
    exact hκ.1
  have hs0 : s 0 = 0 := mul_zero _
  have hnn : ∀ t, 0 ≤ t → 0 ≤ s t := fun t ht => mul_nonneg hκ.1.le ht
  have hcoord : ∀ T, halfLineCoord (halfLineMap s T) = κ * halfLineCoord T := fun T =>
    halfLineCoord_map (hnn _ (halfLineCoord_nonneg T))
  have hsmall : ∀ T, halfLineCoord T ≤ 5 → halfLineMap s T ∈ U := fun T hT => hεU _ <| by
    rw [hcoord]
    nlinarith [hκ.1, hκ.2, halfLineCoord_nonneg T]
  obtain ⟨oM, -⟩ := exists_orientation_boundary_reverses o
  let C : BoundaryCollar X := ⟨⟨(𝓡∂ 2).boundary X, oM⟩, c ∘ Prod.map (halfLineMap s) id,
    fun p => IsLocalDiffeomorphAt.comp _ _
      (((isLocalDiffeomorph_halfLineMap_of_deriv_pos (contDiff_const.mul contDiff_id) hsd
        hs0).prodMap (Diffeomorph.refl (𝓡 1) ((𝓡∂ 2).boundary X) ∞).isLocalDiffeomorph) p) (hc _),
    hci.comp (injective_prodMap_halfLineMap (strictMono_of_deriv_pos hsd) hs0), by
      have h0 : halfLineMap s (halfLineMk 0) = halfLineMk 0 := by
        rw [halfLineMap_mk _ le_rfl, hs0]
      ext x
      constructor
      · intro hx
        refine ⟨(halfLineMk 0, ⟨x, hx⟩), by simp, ?_⟩
        simp only [Function.comp_apply, Prod.map_apply, h0, id_eq, hc0]
      · rintro ⟨⟨T, m⟩, hT, rfl⟩
        obtain rfl : T = halfLineMk 0 :=
          halfLine_ext (by simpa using show halfLineCoord T = 0 from hT)
        simp only [Function.comp_apply, Prod.map_apply, h0, id_eq, hc0]
        exact m.2⟩
  have hpoint : ∀ t, 0 ≤ t → ∀ m, C.point t m = c (halfLineMk (κ * t), m) := fun t ht m =>
    show c (halfLineMap s (halfLineMk t), m) = _ by rw [halfLineMap_mk _ ht]
  refine ⟨C, fun i φ hφ => ?_, fun p hp => (hU _ (hsmall _ hp)).2.2.1 p.2, fun m hm t ht => ?_⟩
  · obtain ⟨u, hu, rfl⟩ := hτs i hφ
    have hu0 : (u : ℂ) ∈ OpenClosedTFT.upperPlane := by simp [OpenClosedTFT.upperPlane]
    have hbu : e i (planePoint u) ∈ (𝓡∂ 2).boundary X := by
      rw [show (u : ℂ) = ⟨u, 0⟩ from rfl, hline i u 0 le_rfl (by norm_num)]
      exact (hbd i _ ⟨⟨le_rfl, one_pos⟩, (hord i).1.trans_le hφ.1,
        hφ.2.trans_lt (hord i).2.2⟩).2 rfl
    refine ⟨⟨_, hbu⟩, fun t ht => ?_⟩
    obtain ⟨hlt, hlines, -, -⟩ := hU _ (hsmall (halfLineMk t) (by simpa [ht.1] using ht.2))
    rw [hcoord, halfLineCoord_mk_of_nonneg ht.1] at hlt
    rw [hpoint t ht.1, show halfLineMk (κ * t) = halfLineMap s (halfLineMk t) from
      (halfLineMap_mk _ ht.1).symm, hlines i ⟨_, hbu⟩ ⟨u, hu, rfl⟩,
      show OpenClosedTFT.IsCollarGerm.straight (e i) (halfLineMap s (halfLineMk t),
          (⟨_, hbu⟩ : (𝓡∂ 2).boundary X)) = (⟨u, κ * t⟩ : ℂ) by
        rw [OpenClosedTFT.IsCollarGerm.straight, leftInverse_invFun (hei i),
          planeCoord_planePoint hu0, hcoord, halfLineCoord_mk_of_nonneg ht.1]
        apply Complex.ext <;> simp]
    exact hline i u _ (hnn t ht.1) hlt.le
  · have h := (hU _ (hsmall (halfLineMk t) (by simpa [ht.1] using ht.2))).2.2.2 m
    rw [hpoint t ht.1, show halfLineMk (κ * t) = halfLineMap s (halfLineMk t) from
      (halfLineMap_mk _ ht.1).symm]
    refine h.resolve_right ?_
    rintro ⟨i, φ, hφ, hmq⟩
    refine hm i φ hφ ?_
    rw [hpoint 0 le_rfl, mul_zero, hc0]
    exact hmq

end DefectTQFT.FRS

end
