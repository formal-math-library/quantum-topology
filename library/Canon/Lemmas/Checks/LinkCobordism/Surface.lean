/-
The surfaces of link cobordisms are the oriented surfaces embedded in space times an interval.
-/
import Canon.Knot.CobordismCylinder
import Canon.Lemmas.Knot.Cobordism.ChartOrientation
import Canon.Lemmas.Knot.Cobordism.OrientedSurface
import Canon.Lemmas.Knot.Cobordism.SurfaceAtlas
import Canon.Lemmas.Manifold.Orientation.OfForm

/-!
# Link cobordisms are oriented embedded surfaces

Khovanov and Rozansky take as morphisms from a link `L₀` to a link `L₁` the oriented surfaces
embedded in `ℝ³ × [0, 1]` with boundary `L₀ × {0} ∪ L₁ × {1}`. The library describes such a surface
by the set of its points, prolonged by cylinders, and by two fields of linear forms. The two
descriptions agree: a subset of `ℝ³ × ℝ` is the surface of a link cobordism exactly when it is a
compact oriented surface with boundary, smoothly embedded, with the right oriented boundary, and
a product near this boundary; and every orientation of this kind is the one given by the forms of
some link cobordism.

## Main definition

* `Checks.LinkCobordism.IsOrientedSurface`: the surfaces of the source.

## Main results

* `Checks.LinkCobordism.IsOrientedSurface.exists_linkCobordism`
* `Checks.LinkCobordism.exists_isOrientedSurface`
* `Checks.LinkCobordism.exists_surface_eq_iff`
-/

open scoped Manifold ContDiff Topology
open Set Filter Module Knot Knot.OrientedSurface

noncomputable section

namespace Checks.LinkCobordism

/-- The space of the links. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The model of the tangent planes. -/
private abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

variable {F : Set (E3 × ℝ)} [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]

/-- The differential of the inclusion of a surface in `ℝ³ × ℝ`. -/
abbrev tangentMap (x : F) : TangentSpace (𝓡∂ 2) x →L[ℝ] E3 × ℝ :=
  OrientedSurface.tangentMap (Subtype.val : F → E3 × ℝ) x

variable {n₀ n₁ : ℕ} (L₀ : Link 𝓘(ℝ, E3) E3 n₀) (L₁ : Link 𝓘(ℝ, E3) E3 n₁)

/-- Near the end of height `a`, in the direction `s = 1` or `s = -1`, the surface `F` is the
product of the link `L` with an interval, and the pair (velocity of the link, upward vector) is a
positive pair of tangent vectors. -/
def IsProductEnd (o : Manifold.Orientation (𝓡∂ 2) F) {n : ℕ} (L : Link 𝓘(ℝ, E3) E3 n)
    (a s : ℝ) : Prop :=
  ∃ ε > 0, ∀ t, s * (t - a) < ε → (∀ x, (x, t) ∈ F ↔ x ∈ L.carrier ∧ 0 ≤ s * (t - a)) ∧
    ∀ (z : F) (i : Fin n) (θ : ℝ), (z : E3 × ℝ) = (L i θ, t) →
      ∃ u v : TangentSpace (𝓡∂ 2) z, tangentMap z u = (deriv (L i) θ, 0) ∧
        tangentMap z v = (0, 1) ∧ IsPositive o z u v

/-- **The surfaces of the source.** The subset `F` of `ℝ³ × [0, 1]`, a surface with boundary
oriented by `o`, is compact and smoothly embedded, its boundary is `L₀ × {0}` together with
`L₁ × {1}`, and it is a product near its boundary, oriented there by the links and the upward
direction. -/
structure IsOrientedSurface (F : Set (E3 × ℝ)) [ChartedSpace (EuclideanHalfSpace 2) F]
    [IsManifold (𝓡∂ 2) ∞ F] (o : Manifold.Orientation (𝓡∂ 2) F) : Prop where
  /-- The surface is compact. -/
  isCompact : IsCompact F
  /-- The inclusion is smooth. -/
  contMDiff : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E3 × ℝ) ∞ (Subtype.val : F → E3 × ℝ)
  /-- The inclusion is an immersion. -/
  injective_tangentMap : ∀ x : F, Function.Injective (tangentMap x)
  /-- The boundary of the surface consists of its points of heights `0` and `1`. -/
  boundary : (𝓡∂ 2).boundary F = {x : F | x.1.2 = 0 ∨ x.1.2 = 1}
  /-- The lower end is a product over the first link. -/
  bottom : IsProductEnd o L₀ 0 1
  /-- The upper end is a product over the second link. -/
  top : IsProductEnd o L₁ 1 (-1)

variable {L₀ L₁}

/-- **From surfaces to link cobordisms.** An oriented surface of the source is the surface of a
link cobordism whose forms are positive on exactly the positive pairs of tangent vectors. -/
theorem IsOrientedSurface.exists_linkCobordism {o : Manifold.Orientation (𝓡∂ 2) F}
    (h : IsOrientedSurface L₀ L₁ F o) :
    ∃ S : LinkCobordism L₀ L₁, S.surface = F ∧ ∀ (x : F) (u v : TangentSpace (𝓡∂ 2) x),
      IsPositive o x u v ↔ 0 < wedge (S.coframe x) (tangentMap x u) (tangentMap x v) := by
  obtain ⟨ε₀, hε₀, h₀⟩ := h.bottom
  obtain ⟨ε₁, hε₁, h₁⟩ := h.top
  obtain ⟨ε, hε⟩ : ∃ ε, ε = min (min ε₀ ε₁) (1 / 2) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hεa : ε ≤ ε₀ := hε ▸ (min_le_left _ _).trans (min_le_left _ _)
  have hεb : ε ≤ ε₁ := hε ▸ (min_le_left _ _).trans (min_le_right _ _)
  have hεc : ε ≤ 1 / 2 := hε ▸ min_le_right _ _
  have hσ : ∀ x : F, sgn o x ≠ 0 := fun x => left_ne_zero_of_mul_eq_one (sgn_mul_self o x)
  choose ab hab using fun x : F => exists_forms (h.injective_tangentMap x) (hσ x)
  -- the surface prolonged by cylinders, and its forms
  let C : Set (E3 × ℝ) := F ∪ ({z | z.2 ≤ 0 ∧ z.1 ∈ L₀.carrier} ∪ {z | 1 ≤ z.2 ∧ z.1 ∈ L₁.carrier})
  classical
  let c : E3 × ℝ → ((E3 × ℝ) →L[ℝ] ℝ) × ((E3 × ℝ) →L[ℝ] ℝ) := fun z =>
    if z.2 < ε then collarCoframe (L₀.velocityAt z.1)
    else if 1 - ε < z.2 then collarCoframe (L₁.velocityAt z.1)
    else if hz : z ∈ F then ab ⟨z, hz⟩ else 0
  have hb : IsCollarOn C c (Iio ε) L₀ := by
    intro t ht
    have ht' : t < ε := ht
    refine ⟨fun x => ?_, fun i s => ?_⟩
    · have h1 := (h₀ t (by linarith)).1 x
      constructor
      · rintro (hx | hx | hx)
        · exact (h1.1 hx).1
        · exact hx.2
        · exact absurd hx.1 (by simp only; linarith)
      · intro hx
        rcases le_or_gt 0 t with h2 | h2
        · exact .inl (h1.2 ⟨hx, by linarith⟩)
        · exact .inr (.inl ⟨h2.le, hx⟩)
    · simp only [c, if_pos ht', L₀.velocityAt_apply]
  have ht : IsCollarOn C c (Ioi (1 - ε)) L₁ := by
    intro t ht
    have ht' : 1 - ε < t := ht
    refine ⟨fun x => ?_, fun i s => ?_⟩
    · have h1 := (h₁ t (by linarith)).1 x
      constructor
      · rintro (hx | hx | hx)
        · exact (h1.1 hx).1
        · exact absurd hx.1 (by simp only; linarith)
        · exact hx.2
      · intro hx
        rcases le_or_gt t 1 with h2 | h2
        · exact .inl (h1.2 ⟨hx, by linarith⟩)
        · exact .inr (.inr ⟨h2.le, hx⟩)
    · simp only [c, if_pos ht', L₁.velocityAt_apply, if_neg (show ¬ t < ε by linarith)]
  -- the forms have the sign of the orientation
  have hc : ∀ x : F, 0 < sgn o x * wedge (c x) (tangentMap x (base 0)) (tangentMap x (base 1)) := by
    intro x
    by_cases hx : x.1.2 < ε
    · obtain ⟨i, θ, hiθ⟩ := mem_iUnion.1 (((h₀ x.1.2 (by linarith)).1 x.1.1).1 x.2).1
      obtain ⟨u, v, hu, hv, huv⟩ := (h₀ x.1.2 (by linarith)).2 x i θ (Prod.ext hiθ.symm rfl)
      refine sgn_pos_of_isPositive huv ?_
      have h2 : c x = collarCoframe (deriv (L₀ i) θ) := by
        rw [← (hb x.1.2 hx).2 i θ, hiθ]
      rw [hu, hv, h2]
      exact wedge_collarCoframe_pos (L₀.deriv_ne_zero i θ)
    by_cases hx' : 1 - ε < x.1.2
    · obtain ⟨i, θ, hiθ⟩ := mem_iUnion.1 (((h₁ x.1.2 (by linarith)).1 x.1.1).1 x.2).1
      obtain ⟨u, v, hu, hv, huv⟩ := (h₁ x.1.2 (by linarith)).2 x i θ (Prod.ext hiθ.symm rfl)
      refine sgn_pos_of_isPositive huv ?_
      have h2 : c x = collarCoframe (deriv (L₁ i) θ) := by
        rw [← (ht x.1.2 hx').2 i θ, hiθ]
      rw [hu, hv, h2]
      exact wedge_collarCoframe_pos (L₁.deriv_ne_zero i θ)
    simp only [c, if_neg hx, if_neg hx', dif_pos x.2]
    exact hab x
  have hslab : ∀ z ∈ F, 0 ≤ z.2 ∧ z.2 ≤ 1 := by
    refine fun z hz => ⟨?_, ?_⟩
    · by_contra h2
      have h3 := (((h₀ z.2 (by linarith)).1 z.1).1 hz).2
      linarith
    · by_contra h2
      have h3 := (((h₁ z.2 (by linarith)).1 z.1).1 hz).2
      linarith
  have hsurf : C ∩ {p | 0 ≤ p.2 ∧ p.2 ≤ 1} = F := by
    ext z
    constructor
    · rintro ⟨hz | hz | hz, hz0, hz1⟩
      · exact hz
      · exact ((h₀ z.2 (by linarith [hz.1])).1 z.1).2 ⟨hz.2, by linarith⟩
      · exact ((h₁ z.2 (by linarith [hz.1])).1 z.1).2 ⟨hz.2, by linarith⟩
    · exact fun hz => ⟨.inl hz, hslab z hz⟩
  refine ⟨⟨C, c, fun p hp => ?_, hsurf ▸ h.isCompact, ⟨ε, hε0, fun t h2 => hb t h2⟩,
    ⟨ε, hε0, fun t h2 => ht t h2⟩⟩, hsurf, fun x => isPositive_iff_of_sgn (hc x)⟩
  by_cases hp0 : p.2 < ε
  · exact hb.exists_chart isOpen_Iio hp hp0
  by_cases hp1 : 1 - ε < p.2
  · exact ht.exists_chart isOpen_Ioi hp hp1
  have hpF : p ∈ F := by
    rw [← hsurf]
    exact ⟨hp, by linarith, by linarith⟩
  have hint : (𝓡∂ 2).IsInteriorPoint (⟨p, hpF⟩ : F) := by
    refine ((𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint _).resolve_right fun h2 => ?_
    have h3 : (⟨p, hpF⟩ : F) ∈ (𝓡∂ 2).boundary F := h2
    rw [h.boundary] at h3
    rcases h3 with h3 | h3 <;> simp only at h3 <;> linarith
  have hU : IsOpen {z : E3 × ℝ | 0 < z.2 ∧ z.2 < 1} :=
    (isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_const)
  obtain ⟨V, φ, hφ, hpφ, hVN⟩ := exists_isPositiveChart h.contMDiff .subtypeVal hc hint
    (continuous_subtype_val.continuousAt.preimage_mem_nhds
      (hU.mem_nhds (show 0 < p.2 ∧ p.2 < 1 from ⟨by linarith, by linarith⟩)))
  rw [Subtype.range_coe] at hφ
  refine ⟨V, φ, hφ.of_inter_eq hU ?_ (fun q hq => ?_) (fun _ _ => rfl), hpφ⟩
  · ext z
    constructor
    · exact fun hz => ⟨.inl hz.1, hz.2⟩
    · exact fun hz => ⟨hsurf ▸ ⟨hz.1, hz.2.1.le, hz.2.2.le⟩, hz.2⟩
  · obtain ⟨y, hy, hyq⟩ := hVN ⟨q, hq, rfl⟩
    exact hyq ▸ hy

section Converse

variable (S : LinkCobordism L₀ L₁) [ChartedSpace (EuclideanHalfSpace 2) S.surface]
  [IsManifold (𝓡∂ 2) ∞ S.surface]

/-- The value of a pair of forms of the plane of complex numbers on two vectors is a multiple of
that of the real and the imaginary part. -/
theorem wedge_complex (ab : (ℂ →L[ℝ] ℝ) × (ℂ →L[ℝ] ℝ)) (z w : ℂ) :
    wedge ab z w = wedge (Complex.reCLM, Complex.imCLM) z w * wedge ab 1 Complex.I := by
  have h : ∀ z : ℂ, z = z.re • (1 : ℂ) + z.im • Complex.I := fun z => by
    simp [Complex.re_add_im]
  conv_lhs => rw [h z, h w]
  simp only [wedge, map_add, map_smul, smul_eq_mul, Complex.reCLM_apply, Complex.imCLM_apply]
  ring

/-- The signs of the forms of a link cobordism on the standard bases of the tangent planes of its
surface are those of an orientation. -/
theorem eventually_sign
    (hι : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E3 × ℝ) ∞ (Subtype.val : S.surface → E3 × ℝ))
    (hinj : ∀ x : S.surface, Function.Injective (tangentMap x)) (x₀ : S.surface) :
    ∀ᶠ x : S.surface in 𝓝 x₀,
      0 < wedge (S.coframe x) (tangentMap x (base 0)) (tangentMap x (base 1)) *
        wedge (S.coframe x₀) (tangentMap x₀ (base 0)) (tangentMap x₀ (base 1)) *
          (tangentCoordChange (𝓡∂ 2) x x₀ x).det := by
  obtain ⟨V, χ, hχ, hx⟩ := S.exists_chart' x₀ x₀.2.1
  obtain ⟨g, hg⟩ := hχ.exists_coordinate (F := S.surface) (fun _ hz => hz.1) hι hx
  -- the determinant of the coordinate
  let δ : S.surface → ℝ := fun x => wedge (Complex.reCLM, Complex.imCLM)
    (mvfderiv (𝓡∂ 2) g x (base 0)) (mvfderiv (𝓡∂ 2) g x (base 1))
  have hform : ∀ᶠ x : S.surface in 𝓝 x₀, ∀ ab : ((E3 × ℝ) →L[ℝ] ℝ) × ((E3 × ℝ) →L[ℝ] ℝ),
      ∃ P : ℝ, (ab = S.coframe x → 0 < P) ∧
        wedge ab (tangentMap x (base 0)) (tangentMap x (base 1)) = δ x * P := by
    filter_upwards [hg, hg.eventually_nhds] with x h1 h2 ab
    set z := Complex.equivRealProdCLM (g x) with hz
    have h3 : ∀ v : E2, tangentMap x v = ((fderiv ℝ χ z).comp
        (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ)) (mvfderiv (𝓡∂ 2) g x v) := fun v =>
      mfderiv_val_eq_of_coordinate (h1.1.mdifferentiableAt (by simp)) (hχ.differentiableAt h1.2.1)
        (h2.mono fun y hy => hy.2.2) v
    refine ⟨wedge ab (fderiv ℝ χ z (1, 0)) (fderiv ℝ χ z (0, 1)), ?_, ?_⟩
    · rintro rfl
      have h4 := hχ.wedge_pos h1.2.1
      rwa [← h1.2.2] at h4
    · rw [h3, h3]
      refine (wedge_complex (ab.1.comp _, ab.2.comp _) _ _).trans ?_
      congr 1
  have h0 : δ x₀ ≠ 0 := by
    obtain ⟨ab, hab⟩ := exists_forms (hinj x₀) one_ne_zero
    obtain ⟨P, -, hP⟩ := hform.self_of_nhds ab
    intro h
    have h1 : 0 < 1 * (δ x₀ * P) := lt_of_lt_of_eq hab (congrArg (fun r => 1 * r) hP)
    rw [h, zero_mul, mul_zero] at h1
    exact lt_irrefl _ h1
  have hcont : ContinuousAt (fun x : S.surface =>
      wedge (Complex.reCLM, Complex.imCLM)
        (((mvfderiv (𝓡∂ 2) g x).comp (tangentCoordChange (𝓡∂ 2) x₀ x x)) (base 0))
        (((mvfderiv (𝓡∂ 2) g x).comp (tangentCoordChange (𝓡∂ 2) x₀ x x)) (base 1))) x₀ := by
    have h1 := Manifold.continuousAt_mvfderiv_comp_tangentCoordChange
      (hg.self_of_nhds.1.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp))
    unfold wedge
    fun_prop
  have hdet : ∀ x : S.surface, wedge (Complex.reCLM, Complex.imCLM)
        (((mvfderiv (𝓡∂ 2) g x).comp (tangentCoordChange (𝓡∂ 2) x₀ x x)) (base 0))
        (((mvfderiv (𝓡∂ 2) g x).comp (tangentCoordChange (𝓡∂ 2) x₀ x x)) (base 1)) =
      (tangentCoordChange (𝓡∂ 2) x₀ x x).det * δ x := by
    intro x
    refine (wedge_map _ (mvfderiv (𝓡∂ 2) g x) _ _).trans ?_
    congr 1
    refine (Manifold.det_pair_map base ((tangentCoordChange (𝓡∂ 2) x₀ x x : E2 →L[ℝ] E2) :
      E2 →ₗ[ℝ] E2) (base 0) (base 1)).trans ?_
    rw [Manifold.det_pair_eq]
    simp
  have hone : (tangentCoordChange (𝓡∂ 2) x₀ x₀ x₀).det = 1 := by
    have h1 : tangentCoordChange (𝓡∂ 2) x₀ x₀ x₀ = ContinuousLinearMap.id ℝ E2 :=
      ContinuousLinearMap.ext fun v => tangentCoordChange_self (mem_extChartAt_source x₀)
    have h2 := congrArg ContinuousLinearMap.det h1
    simpa [ContinuousLinearMap.det] using h2
  have hcont' := hcont.congr (.of_forall hdet)
  have hpos := continuousAt_const.eventually_lt (hcont'.mul (continuousAt_const (y := δ x₀)))
    (show (0 : ℝ) < (tangentCoordChange (𝓡∂ 2) x₀ x₀ x₀).det * δ x₀ * δ x₀ by
      rw [hone, one_mul]
      exact mul_self_pos.2 h0)
  filter_upwards [hform, hpos, chart_source_mem_nhds (EuclideanHalfSpace 2) x₀] with x h1 h2 h3
  obtain ⟨P, hP, h4⟩ := h1 (S.coframe x)
  obtain ⟨P₀, hP₀, h5⟩ := hform.self_of_nhds (S.coframe x₀)
  have h6 := Manifold.det_tangentCoordChange_mul_det (I := 𝓡∂ 2)
    (mem_chart_source (EuclideanHalfSpace 2) x) h3
  have h2' : 0 < (tangentCoordChange (𝓡∂ 2) x₀ x x).det * δ x * δ x₀ := h2
  refine lt_of_lt_of_eq ?_ (congrArg₂ (fun a b =>
    a * b * (tangentCoordChange (𝓡∂ 2) x x₀ x).det) h4 h5).symm
  set D := (tangentCoordChange (𝓡∂ 2) x x₀ x).det
  set D' := (tangentCoordChange (𝓡∂ 2) x₀ x x).det
  have h7 : δ x * P * (δ x₀ * P₀) * D = D ^ 2 * (D' * δ x * δ x₀) * (P * P₀) := by
    linear_combination (-(D * δ x * δ x₀ * P * P₀)) * h6
  have h8 : D ≠ 0 := right_ne_zero_of_mul_eq_one h6
  have h9 := hP rfl
  have h10 := hP₀ rfl
  rw [h7]
  positivity

omit [IsManifold (𝓡∂ 2) ∞ S.surface] in
/-- A vector tangent to a link cobordism is tangent to its surface. -/
theorem exists_tangentMap_eq
    (hι : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E3 × ℝ) ∞ (Subtype.val : S.surface → E3 × ℝ))
    (hinj : ∀ x : S.surface, Function.Injective (tangentMap x)) {x : S.surface}
    {Φ : ℝ × ℝ → E3 × ℝ} {q : ℝ × ℝ} (hΦ : DifferentiableAt ℝ Φ q)
    (hS : ∀ᶠ p in 𝓝 q, Φ p ∈ S.carrier) (hq : Φ q = x) (w : ℝ × ℝ) :
    ∃ u : TangentSpace (𝓡∂ 2) x, tangentMap x u = fderiv ℝ Φ q w := by
  obtain ⟨V, χ, hχ, hx⟩ := S.exists_chart' x x.2.1
  obtain ⟨g, hg⟩ := hχ.exists_coordinate (F := S.surface) (fun _ hz => hz.1) hι hx
  obtain ⟨h1, h2, h3⟩ := hg.self_of_nhds
  have h4 : ∀ v : E2, tangentMap x v = fderiv ℝ χ (Complex.equivRealProdCLM (g x))
      (Complex.equivRealProdCLM (mvfderiv (𝓡∂ 2) g x v)) := fun v =>
    mfderiv_val_eq_of_coordinate (h1.mdifferentiableAt (by simp)) (hχ.differentiableAt h2)
      (hg.mono fun y hy => hy.2.2) v
  obtain ⟨r, hr⟩ := hχ.fderiv_mem_range_of_eventually_mem hΦ hS h2 (hq.trans h3) w
  let D₀ : E2 →L[ℝ] ℂ := mvfderiv (𝓡∂ 2) g x
  let D : E2 →ₗ[ℝ] ℂ := D₀
  have hD : Function.Injective D := fun u v huv => hinj x ((h4 u).trans
    ((congrArg (fun z => fderiv ℝ χ (Complex.equivRealProdCLM (g x))
      (Complex.equivRealProdCLM z)) huv).trans (h4 v).symm))
  obtain ⟨u, hu⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [Complex.finrank_real_complex])).1 hD (Complex.equivRealProdCLM.symm r)
  refine ⟨u, (h4 u).trans ?_⟩
  have h5 : mvfderiv (𝓡∂ 2) g x u = Complex.equivRealProdCLM.symm r := hu
  rw [h5, ContinuousLinearEquiv.apply_symm_apply]
  exact hr

end Converse

/-- **From link cobordisms to surfaces.** The surface of a link cobordism is a surface of the
source, oriented so that the forms are positive on exactly the positive pairs of tangent
vectors. -/
theorem exists_isOrientedSurface (S : LinkCobordism L₀ L₁) :
    ∃ (_ : ChartedSpace (EuclideanHalfSpace 2) S.surface) (_ : IsManifold (𝓡∂ 2) ∞ S.surface)
      (o : Manifold.Orientation (𝓡∂ 2) S.surface), IsOrientedSurface L₀ L₁ S.surface o ∧
      ∀ (x : S.surface) (u v : TangentSpace (𝓡∂ 2) x),
        IsPositive o x u v ↔ 0 < wedge (S.coframe x) (tangentMap x u) (tangentMap x v) := by
  obtain ⟨cs, hM, hdom, hinj, hbd⟩ := S.exists_chartedSpace
  let _ := cs
  have _ := hM
  have hinj' : ∀ x : S.surface, Function.Injective (tangentMap x) := hinj
  obtain ⟨o, ho⟩ := Manifold.Orientation.exists_of_sign (I := 𝓡∂ 2)
    (base.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation _
    (eventually_sign S hdom.contMDiff hinj')
  have hpos : ∀ (x : S.surface) (u v : TangentSpace (𝓡∂ 2) x),
      IsPositive o x u v ↔ 0 < wedge (S.coframe x) (tangentMap x u) (tangentMap x v) := by
    intro x
    refine isPositive_iff_of_sgn ?_
    have h1 := (eventually_sign S hdom.contMDiff hinj' x).self_of_nhds
    have h2 := ho x
    set W := wedge (S.coframe x) (tangentMap x (base 0)) (tangentMap x (base 1)) with hW
    have h3 : W ≠ 0 := fun h => by
      rw [h] at h1
      simp at h1
    unfold sgn
    rcases h3.lt_or_gt with h4 | h4
    · rw [if_neg (not_lt.2 h4.le)] at h2
      rw [Manifold.Orientation.sign_of_ne
        (fun h => Module.Ray.ne_neg_self _ (h2.symm.trans h).symm)]
      linarith
    · rw [if_pos h4] at h2
      rw [Manifold.Orientation.sign_of_eq h2, one_mul]
      exact h4
  -- the ends
  have hend : ∀ {n : ℕ} (L : Link 𝓘(ℝ, E3) E3 n) (i : Fin n) (θ t : ℝ) (z : S.surface),
      (z : E3 × ℝ) = (L i θ, t) → (∀ᶠ p : ℝ × ℝ in 𝓝 (θ, t), (L i p.1, p.2) ∈ S.carrier) →
      S.coframe (L i θ, t) = collarCoframe (deriv (L i) θ) →
      ∃ u v : TangentSpace (𝓡∂ 2) z, tangentMap z u = (deriv (L i) θ, 0) ∧
        tangentMap z v = (0, 1) ∧ IsPositive o z u v := by
    intro n L i θ t z hz hev hc
    have hd : DifferentiableAt ℝ (fun q : ℝ × ℝ => (L i q.1, q.2)) (θ, t) :=
      (L.contDiff_cylinderMap i).differentiable (by simp) _
    obtain ⟨u, hu⟩ := exists_tangentMap_eq S hdom.contMDiff hinj' hd hev hz.symm (1, 0)
    obtain ⟨v, hv⟩ := exists_tangentMap_eq S hdom.contMDiff hinj' hd hev hz.symm (0, 1)
    rw [L.fderiv_cylinderMap_fst] at hu
    rw [L.fderiv_cylinderMap_snd] at hv
    refine ⟨u, v, hu, hv, (hpos z u v).2 ?_⟩
    rw [hu, hv, hz, hc]
    exact wedge_collarCoframe_pos (L.deriv_ne_zero i θ)
  refine ⟨cs, hM, o, ⟨S.isCompact', hdom.contMDiff, hinj', hbd, ?_, ?_⟩, hpos⟩
  · obtain ⟨ε, hε, h⟩ := S.bottom'
    refine ⟨min ε 1, by positivity, fun t ht => ?_⟩
    have h1 : t < ε := by linarith [min_le_left ε 1]
    have h2 : t < 1 := by linarith [min_le_right ε 1]
    refine ⟨fun x => ?_, fun z i θ hz => hend L₀ i θ t z hz ?_ ((h t h1).2 i θ)⟩
    · rw [← (h t h1).1 x]
      exact ⟨fun hx => ⟨hx.1, by linarith [hx.2.1]⟩, fun hx => ⟨hx.1, by linarith [hx.2], h2.le⟩⟩
    · filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds
        (show ((θ, t) : ℝ × ℝ).2 < ε from h1)] with p hp
      exact ((h p.2 hp).1 _).2 (mem_iUnion.2 ⟨i, p.1, rfl⟩)
  · obtain ⟨ε, hε, h⟩ := S.top'
    refine ⟨min ε 1, by positivity, fun t ht => ?_⟩
    have h1 : 1 - ε < t := by linarith [min_le_left ε 1]
    have h2 : 0 < t := by linarith [min_le_right ε 1]
    refine ⟨fun x => ?_, fun z i θ hz => hend L₁ i θ t z hz ?_ ((h t h1).2 i θ)⟩
    · rw [← (h t h1).1 x]
      exact ⟨fun hx => ⟨hx.1, by linarith [hx.2.2]⟩, fun hx => ⟨hx.1, h2.le, by linarith [hx.2]⟩⟩
    · filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds
        (show 1 - ε < ((θ, t) : ℝ × ℝ).2 from h1)] with p hp
      exact ((h p.2 hp).1 _).2 (mem_iUnion.2 ⟨i, p.1, rfl⟩)

/-- **The surfaces of link cobordisms** from `L₀` to `L₁` are the compact oriented surfaces in
`ℝ³ × [0, 1]` with boundary `L₀ × {0} ∪ L₁ × {1}` that are products near their boundary. -/
theorem exists_surface_eq_iff (F : Set (E3 × ℝ)) :
    (∃ S : LinkCobordism L₀ L₁, S.surface = F) ↔
      ∃ (_ : ChartedSpace (EuclideanHalfSpace 2) F) (_ : IsManifold (𝓡∂ 2) ∞ F)
        (o : Manifold.Orientation (𝓡∂ 2) F), IsOrientedSurface L₀ L₁ F o := by
  constructor
  · rintro ⟨S, rfl⟩
    obtain ⟨cs, hM, o, ho, -⟩ := exists_isOrientedSurface S
    exact ⟨cs, hM, o, ho⟩
  · rintro ⟨cs, hM, o, ho⟩
    obtain ⟨S, hS, -⟩ := ho.exists_linkCobordism
    exact ⟨S, hS⟩

end Checks.LinkCobordism
