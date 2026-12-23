import Canon.Geometry.Manifold.Kervaire

open Set
open scoped Manifold ContDiff ContinuousMap

noncomputable section

local notation "𝔼" d:max => EuclideanSpace ℝ (Fin d)
local notation "𝕊" d:max => Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1
local notation "𝕎" => Icc (0 : ℝ) 1 ⊕ Icc (0 : ℝ) 1

universe u

namespace Manifold.KervaireSanity

/-- The unit vector `e = (1)` of `ℝ¹`. -/
def unitOne : 𝔼 1 := EuclideanSpace.single 0 1

/-- `‖e‖ = 1`. -/
theorem norm_unitOne : ‖unitOne‖ = 1 := by simp [unitOne]

/-- The point `(1, 0, …, 0)` of `Sⁿ`. -/
def spherePoint (n : ℕ) : 𝕊 n := ⟨EuclideanSpace.single 0 1, by simp⟩

/-- A space charted on `ℝ⁰` is discrete: a chart source is open and maps injectively to a point. -/
theorem discreteTopology_of_chartedSpace_zero (X : Type*) [TopologicalSpace X]
    [ChartedSpace (𝔼 0) X] : DiscreteTopology X := by
  refine discreteTopology_iff_isOpen_singleton.2 fun x => ?_
  have h : (chartAt (𝔼 0) x).source = {x} := by
    ext y
    refine ⟨fun hy => (chartAt (𝔼 0) x).injOn hy (mem_chart_source _ x) (Subsingleton.elim _ _),
      fun hy => ?_⟩
    rw [mem_singleton_iff.1 hy]
    exact mem_chart_source _ x
  exact h ▸ (chartAt (𝔼 0) x).open_source

instance : DiscreteTopology (𝕊 0) := discreteTopology_of_chartedSpace_zero _

/-- Homotopic maps into a discrete space are equal. -/
theorem eq_of_homotopic_of_discreteTopology {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [DiscreteTopology Y] {f g : C(X, Y)} (h : f.Homotopic g) : f = g := by
  obtain ⟨H⟩ := h
  ext x
  have := PreconnectedSpace.constant (inferInstance : PreconnectedSpace unitInterval)
    (f := fun t => H (t, x)) (by fun_prop) (x := 0) (y := 1)
  simpa using this

/-- The point `-1` of `S⁰`. -/
def sphereZeroNeg : 𝕊 0 := ⟨EuclideanSpace.single 0 (-1), by simp⟩

/-- `S⁰ = {1, -1}`. -/
theorem sphereZero_eq_or (s : 𝕊 0) : s = spherePoint 0 ∨ s = sphereZeroNeg := by
  have h := s.2
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs,
    sq_abs, Real.sqrt_sq_eq_abs] at h
  rcases (abs_eq zero_le_one).1 h with h | h
  · left; ext i; fin_cases i; simp [spherePoint, h]
  · right; ext i; fin_cases i; simp [sphereZeroNeg, h]

/-- The two points of `S⁰` are distinct. -/
theorem spherePoint_ne_sphereZeroNeg : spherePoint 0 ≠ sphereZeroNeg := by
  intro h
  have := congrArg (fun s : 𝕊 0 => (s : 𝔼 1) 0) h
  norm_num [spherePoint, sphereZeroNeg] at this

/-- In dimension one a boundary point has extended-chart coordinate `0`. -/
theorem extChartAt_self_eq_zero {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 1) X] {x : X} (hx : x ∈ (𝓡∂ 1).boundary X) :
    extChartAt (𝓡∂ 1) x x = 0 := by
  have h := ModelWithCorners.isBoundaryPoint_iff.1 hx
  rw [frontier_range_modelWithCornersEuclideanHalfSpace] at h
  ext i; fin_cases i; simpa using h.symm

/-- A continuous map from a `0`-manifold onto boundary points of a `1`-manifold with boundary is an
immersion. -/
theorem isImmersion_of_mem_boundary {X Y : Type} [TopologicalSpace X] [ChartedSpace (𝔼 0) X]
    [IsManifold (𝓡 0) ∞ X] [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace 1) Y]
    [IsManifold (𝓡∂ 1) ∞ Y] {f : X → Y} (hf : Continuous f)
    (hb : ∀ x, f x ∈ (𝓡∂ 1).boundary Y) : IsImmersion (𝓡 0) (𝓡∂ 1) ∞ f := by
  refine IsImmersionOfComplement.isImmersion (F := 𝔼 1) fun x => ?_
  refine IsImmersionAtOfComplement.mk_of_continuousAt hf.continuousAt
    ((ContinuousLinearEquiv.prodComm ℝ _ _).trans (ContinuousLinearEquiv.prodUnique ℝ (𝔼 1) (𝔼 0)))
    (chartAt (𝔼 0) x) (chartAt (EuclideanHalfSpace 1) (f x)) (mem_chart_source _ x)
    (mem_chart_source _ (f x)) (IsManifold.chart_mem_maximalAtlas x)
    (IsManifold.chart_mem_maximalAtlas (f x)) fun z hz => ?_
  have hs := ((chartAt (𝔼 0) x).extend (𝓡 0)).map_target hz
  rw [OpenPartialHomeomorph.extend_source] at hs
  have hx : ((chartAt (𝔼 0) x).extend (𝓡 0)).symm z = x :=
    (chartAt (𝔼 0) x).injOn hs (mem_chart_source _ x) (Subsingleton.elim _ _)
  simp only [Function.comp_apply, hx]
  exact (extChartAt_self_eq_zero (hb x)).trans (by simp)

/-- The arc ends at `c`: `1 ↦ c` on the first arc, `-1 ↦ c` on the second. -/
def arcEnd (c : Icc (0 : ℝ) 1) : C(𝕊 0, 𝕎) :=
  ⟨fun s => if s = spherePoint 0 then .inl c else .inr c, continuous_of_discreteTopology⟩

/-- Each arc to its point of `S⁰`. -/
def arcProj : C(𝕎, 𝕊 0) :=
  ⟨Sum.elim (fun _ => spherePoint 0) (fun _ => sphereZeroNeg),
    continuous_const.sumElim continuous_const⟩

/-- Sending `S⁰` to the arc ends and each arc back to its point is the identity of `S⁰`. -/
theorem arcProj_comp_arcEnd (c : Icc (0 : ℝ) 1) : arcProj.comp (arcEnd c) = .id _ := by
  ext1 s
  rcases sphereZero_eq_or s with rfl | rfl <;>
    simp [arcEnd, arcProj, spherePoint_ne_sphereZeroNeg.symm]

/-- Distinct points of `S⁰` go to distinct arcs. -/
theorem arcEnd_injective (c : Icc (0 : ℝ) 1) : Function.Injective (arcEnd c) := by
  intro s t h
  rcases sphereZero_eq_or s with rfl | rfl <;> rcases sphereZero_eq_or t with rfl | rfl <;>
    simp_all [arcEnd, spherePoint_ne_sphereZeroNeg.symm]

/-- The image of `S⁰` is the pair of arc ends at `c`. -/
theorem range_arcEnd (c : Icc (0 : ℝ) 1) : range (arcEnd c) = {.inl c, .inr c} := by
  ext w
  refine ⟨?_, ?_⟩
  · rintro ⟨s, rfl⟩
    rcases sphereZero_eq_or s with rfl | rfl <;>
      simp [arcEnd, spherePoint_ne_sphereZeroNeg.symm]
  · rintro (rfl | rfl)
    · exact ⟨spherePoint 0, by simp [arcEnd]⟩
    · exact ⟨sphereZeroNeg, by simp [arcEnd, spherePoint_ne_sphereZeroNeg.symm]⟩

/-- The manifold boundary of the two arcs is their four ends. -/
theorem boundary_arcs :
    (𝓡∂ 1).boundary 𝕎 = {.inl ⊥, .inl ⊤, .inr ⊥, .inr ⊤} := by
  rw [ModelWithCorners.boundary_disjointUnion, boundary_Icc]
  ext (w | w) <;> simp

/-- At an end `c` of `[0, 1]`, `S⁰` goes into the boundary of the two arcs. -/
theorem arcEnd_mem_boundary {c : Icc (0 : ℝ) 1} (hc : c = ⊥ ∨ c = ⊤) (s : 𝕊 0) :
    arcEnd c s ∈ (𝓡∂ 1).boundary 𝕎 := by
  rw [boundary_arcs]
  simp only [arcEnd, ContinuousMap.coe_mk]
  rcases hc with rfl | rfl <;> split_ifs <;> simp

/-- The reflection `x ↦ -x` of `Sⁿ`. -/
def sphereNeg (n : ℕ) : C(𝕊 n, 𝕊 n) :=
  ⟨fun s => ⟨-(s : 𝔼 (n + 1)), by simp⟩, Continuous.subtype_mk continuous_subtype_val.neg _⟩

/-- The reflection of `Sⁿ` is an involution. -/
theorem sphereNeg_comp_sphereNeg (n : ℕ) : (sphereNeg n).comp (sphereNeg n) = .id _ := by
  ext1 s
  simp [sphereNeg]

/-- The straight-line path from `c` to `x` in `[0, 1]`, at time `t`. -/
def segment (c : Icc (0 : ℝ) 1) (p : unitInterval × Icc (0 : ℝ) 1) : Icc (0 : ℝ) 1 :=
  ⟨(1 - p.1) * c + p.1 * p.2, by
    obtain ⟨⟨t, ht0, ht1⟩, ⟨x, hx0, hx1⟩⟩ := p
    obtain ⟨c, hc0, hc1⟩ := c
    constructor <;> simp only <;> nlinarith [mul_nonneg (sub_nonneg.2 ht1) hc0]⟩

/-- At time `0` the segment is at `c`. -/
theorem segment_zero (c x : Icc (0 : ℝ) 1) : segment c (0, x) = c :=
  Subtype.ext (by simp [segment])

/-- At time `1` the segment is at `x`. -/
theorem segment_one (c x : Icc (0 : ℝ) 1) : segment c (1, x) = x :=
  Subtype.ext (by simp [segment])

/-- The segment depends continuously on the time and the end point. -/
theorem continuous_segment (c : Icc (0 : ℝ) 1) : Continuous (segment c) :=
  Continuous.subtype_mk (by fun_prop) _

/-- Two arcs are homotopy equivalent to `S⁰`, with `S⁰` going to the arc ends at `c`. -/
def arcsEquiv (c : Icc (0 : ℝ) 1) : 𝕊 0 ≃ₕ 𝕎 where
  toFun := arcEnd c
  invFun := arcProj
  left_inv := arcProj_comp_arcEnd c ▸ .refl _
  right_inv := ⟨{
    toFun := Sum.map (segment c) (segment c) ∘ Homeomorph.prodSumDistrib
    continuous_toFun := ((continuous_segment c).sumMap (continuous_segment c)).comp
      Homeomorph.prodSumDistrib.continuous
    map_zero_left := by
      rintro (x | x)
      · exact (congrArg Sum.inl (segment_zero c x)).trans (by simp [arcEnd, arcProj])
      · exact (congrArg Sum.inr (segment_zero c x)).trans
          (by simp [arcEnd, arcProj, spherePoint_ne_sphereZeroNeg.symm])
    map_one_left := by
      rintro (x | x)
      · exact congrArg Sum.inl (segment_one c x)
      · exact congrArg Sum.inr (segment_one c x) }⟩

/-- At the north pole `(0, 1)`, `(v, t)` is in `D(TSⁿ)` exactly when it is tangent (`t = 0`) and
`‖v‖ ≤ 1`. -/
theorem northPole_mem_diskTangentBundle_iff (n : ℕ) (v : 𝔼 n) (t : ℝ) :
    (((0 : 𝔼 n), (1 : ℝ)), (v, t)) ∈ diskTangentBundle n ↔ t = 0 ∧ ‖v‖ ≤ 1 := by
  simp only [diskTangentBundle, mem_ofPred_eq, norm_zero, inner_zero_left, one_mul, zero_add]
  constructor
  · rintro ⟨-, rfl, h⟩
    exact ⟨rfl, by nlinarith [norm_nonneg v]⟩
  · rintro ⟨rfl, h⟩
    exact ⟨by norm_num, rfl, by nlinarith [norm_nonneg v]⟩

/-- The plumbing chart lands in `D(TSⁿ)`: its fibre vector is tangent and no longer than `w`. -/
theorem plumbingChart_mem (n : ℕ) {y w : 𝔼 n} (hy : ‖y‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    plumbingChart n y w ∈ diskTangentBundle n := by
  simp only [plumbingChart, diskTangentBundle, mem_ofPred_eq]
  set a : 𝔼 n := (2 : ℝ)⁻¹ • y with ha
  have hna : ‖a‖ ≤ 2⁻¹ := by
    rw [ha, norm_smul, Real.norm_of_nonneg (by norm_num)]; nlinarith [norm_nonneg y]
  have hs : 0 ≤ 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  set c : ℝ := √(1 - ‖a‖ ^ 2) with hc
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  have hc2 : c ^ 2 = 1 - ‖a‖ ^ 2 := Real.sq_sqrt hs
  have h1c : (1 + c) ≠ 0 := by positivity
  have hfac : ‖a‖ ^ 2 = (1 - c) * (1 + c) := by nlinarith
  set b : ℝ := inner ℝ w a with hb
  have hab : inner ℝ a w = b := real_inner_comm _ _
  refine ⟨by linarith, ?_, ?_⟩
  · rw [inner_sub_right, inner_smul_right, hab, real_inner_self_eq_norm_sq]
    have key : b / (1 + c) * ‖a‖ ^ 2 = b * (1 - c) := by rw [hfac]; field_simp
    linear_combination -key
  · rw [norm_sub_sq_real, inner_smul_right, ← hb, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have key : -2 * (b / (1 + c) * b) + (b / (1 + c)) ^ 2 * ‖a‖ ^ 2 + (-b) ^ 2 = 0 := by
      rw [hfac]; field_simp; ring
    have hw2 : ‖w‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg w) hw
    linarith

/-- Over the north pole (`y = 0`) the plumbing chart is `w ↦ ((0, 1), (w, 0))`. -/
theorem plumbingChart_zero_left (n : ℕ) (w : 𝔼 n) :
    plumbingChart n 0 w = (((0 : 𝔼 n), (1 : ℝ)), (w, (0 : ℝ))) := by
  simp [plumbingChart]

/-- The first copy's chart point `(y, w) = (0, e)`: the north pole with fibre vector `e`. -/
def northChart : diskTangentBundle 1 :=
  ⟨plumbingChart 1 0 unitOne, plumbingChart_mem 1 (by simp) norm_unitOne.le⟩

/-- The second copy's chart point `(w, y) = (e, 0)`: base `x(e)`, fibre vector `0`. -/
def northChart' : diskTangentBundle 1 :=
  ⟨plumbingChart 1 unitOne 0, plumbingChart_mem 1 norm_unitOne.le (by simp)⟩

/-- `(south pole, e)`, outside the plumbing region. -/
def southPoint : diskTangentBundle 1 :=
  ⟨(((0 : 𝔼 1), (-1 : ℝ)), (unitOne, (0 : ℝ))), by
    simp [diskTangentBundle, norm_unitOne]⟩

/-- The plumbing relates `(0, e)` in the first copy to `(e, 0)` in the second. -/
theorem plumbingRel_northChart : plumbingRel 1 (.inl northChart) (.inr northChart') := by
  show ∃ y w : 𝔼 1, ‖y‖ ≤ 1 ∧ ‖w‖ ≤ 1 ∧ _ ∧ _
  exact ⟨0, unitOne, by simp, norm_unitOne.le, rfl, rfl⟩

/-- In `M²` the point `(north pole, e)` of the first copy is the point `(x(e), 0)` of the second. -/
theorem kervaireManifold_zero_identify :
    (Quot.mk _ (.inl northChart) : KervaireManifold 0) = Quot.mk _ (.inr northChart') :=
  Quot.sound plumbingRel_northChart

/-- `(north pole, e)` has a unit fibre vector in the first copy but is an interior point of `M²`:
it is not on the Kervaire sphere. -/
theorem northChart_not_mem_kervaireSphere :
    (Quot.mk _ (.inl northChart) : KervaireManifold 0) ∉ kervaireSphere 0 := by
  intro h
  have := h (.inr northChart') kervaireManifold_zero_identify.symm
  simp [northChart', plumbingChart] at this

/-- No plumbing step touches `(south pole, e)`: its class is a singleton. -/
theorem eqvGen_southPoint {x y : diskTangentBundle 1 ⊕ diskTangentBundle 1}
    (h : Relation.EqvGen (plumbingRel 1) x y) : x = .inl southPoint ↔ y = .inl southPoint := by
  induction h with
  | rel x y hxy =>
    rcases x with p | p <;> rcases y with q | q
    · exact (hxy : False).elim
    · obtain ⟨y', w', -, -, hp, -⟩ := hxy
      refine ⟨fun h => ?_, fun h => by cases h⟩
      have h2 := congrArg (fun z => z.1.2) ((congrArg Subtype.val (Sum.inl.inj h)).symm.trans hp)
      simp only [southPoint, plumbingChart] at h2
      linarith [Real.sqrt_nonneg (1 - ‖(2 : ℝ)⁻¹ • y'‖ ^ 2)]
    · exact (hxy : False).elim
    · exact (hxy : False).elim
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- `(south pole, e)` lies on the Kervaire sphere `Σ¹ = ∂M²`. -/
theorem southPoint_mem_kervaireSphere :
    (Quot.mk _ (.inl southPoint) : KervaireManifold 0) ∈ kervaireSphere 0 := by
  intro a ha
  obtain rfl := (eqvGen_southPoint (Quot.eqvGen_exact ha)).2 rfl
  simp [southPoint, norm_unitOne]

/-- The standard sphere `Sⁿ`, marked by the identity, as a homotopy `n`-sphere. -/
def standardSphere (n : ℕ) : HomotopySphere.{0} n where
  carrier := 𝕊 n
  marking := ContinuousMap.HomotopyEquiv.refl _

/-- The standard `S⁷` as a homotopy `7`-sphere. -/
def standardSphereSeven : HomotopySphere.{0} 7 := standardSphere 7

/-- A homotopy sphere is nonempty: the empty manifold is not one. -/
theorem HomotopySphere.nonempty_carrier {n : ℕ} (M : HomotopySphere.{u} n) :
    Nonempty M.carrier :=
  ⟨M.marking.symm (spherePoint n)⟩

/-- A homotopy sphere is compact (closed): `Sⁿ × ℝ`, homotopy equivalent to `Sⁿ`, is not one. -/
theorem HomotopySphere.compactSpace_carrier {n : ℕ} (M : HomotopySphere.{u} n) :
    CompactSpace M.carrier :=
  inferInstance

/-- h-cobordant homotopy spheres are homotopy equivalent by an orientation-preserving homotopy
equivalence: one carrying the marking of `M₁` back to that of `M₀`, up to homotopy. -/
theorem HomotopySphere.HCobordant.exists_homotopyEquiv {n : ℕ} {M₀ M₁ : HomotopySphere.{u} n}
    (h : HomotopySphere.HCobordant M₀ M₁) :
    ∃ e : M₀.carrier ≃ₕ M₁.carrier,
      (M₁.marking.toFun.comp e.toFun).Homotopic M₀.marking.toFun := by
  obtain ⟨W, _, _, _, _, _, i₀, i₁, g, -, -, -, -, ⟨e₀, rfl⟩, ⟨e₁, rfl⟩, h₀, h₁⟩ := h
  refine ⟨e₀.trans e₁.symm, ?_⟩
  have step₁ : (M₁.marking.toFun.comp (e₁.invFun.comp e₀.toFun)).Homotopic
      ((g.comp e₁.toFun).comp (e₁.invFun.comp e₀.toFun)) :=
    h₁.symm.comp (ContinuousMap.Homotopic.refl _)
  have step₂ : ((g.comp (e₁.toFun.comp e₁.invFun)).comp e₀.toFun).Homotopic
      ((g.comp (ContinuousMap.id W)).comp e₀.toFun) :=
    ((ContinuousMap.Homotopic.refl g).comp e₁.right_inv).comp (ContinuousMap.Homotopic.refl _)
  exact step₁.trans (step₂.trans h₀)

/-- h-cobordant homotopy spheres have the same class in `Θₙ`. -/
theorem KervaireMilnorGroup.mk_eq_of_hCobordant {n : ℕ} {M₀ M₁ : HomotopySphere.{u} n}
    (h : HomotopySphere.HCobordant M₀ M₁) :
    (Quot.mk _ M₀ : KervaireMilnorGroup.{u} n) = Quot.mk _ M₁ :=
  Quot.sound h

/-- The class of the standard `S⁷` in `Θ₇`. -/
def thetaSevenStandard : KervaireMilnorGroup.{0} 7 := Quot.mk _ (standardSphere 7)

/-- `Sⁿ` marked by the reflection `x ↦ -x` (the orientation reversal of the standard sphere). -/
def reflectedSphere (n : ℕ) : HomotopySphere.{0} n where
  carrier := 𝕊 n
  marking :=
    { toFun := sphereNeg n
      invFun := sphereNeg n
      left_inv := sphereNeg_comp_sphereNeg n ▸ .refl _
      right_inv := sphereNeg_comp_sphereNeg n ▸ .refl _ }

/-- The marking of a homotopy `0`-sphere is a bijection onto `S⁰`. -/
theorem HomotopySphere.marking_bijective_zero (M : HomotopySphere.{u} 0) :
    Function.Bijective M.marking.toFun := by
  have := discreteTopology_of_chartedSpace_zero M.carrier
  have hl := eq_of_homotopic_of_discreteTopology M.marking.left_inv
  have hr := eq_of_homotopic_of_discreteTopology M.marking.right_inv
  exact ⟨Function.LeftInverse.injective (g := M.marking.invFun) (DFunLike.congr_fun hl),
    Function.RightInverse.surjective (g := M.marking.invFun) (DFunLike.congr_fun hr)⟩

/-- Degenerate case `n = 0`: a homotopy `0`-sphere is never a single point (or empty). -/
theorem HomotopySphere.not_subsingleton_zero (M : HomotopySphere.{u} 0) :
    ¬ Subsingleton M.carrier := by
  intro h
  obtain ⟨x, hx⟩ := (HomotopySphere.marking_bijective_zero M).2 (spherePoint 0)
  obtain ⟨y, hy⟩ := (HomotopySphere.marking_bijective_zero M).2 sphereZeroNeg
  exact spherePoint_ne_sphereZeroNeg (hx.symm.trans ((congrArg _ (Subsingleton.elim x y)).trans hy))

/-- The marking of a homotopy `0`-sphere followed by the arc ends at an end of `[0, 1]` is a smooth
embedding into the two arcs. -/
theorem HomotopySphere.isSmoothEmbedding_arcs (M : HomotopySphere.{0} 0) {c : Icc (0 : ℝ) 1}
    (hc : c = ⊥ ∨ c = ⊤) :
    IsSmoothEmbedding (𝓡 0) (𝓡∂ 1) ∞ (M.marking.trans (arcsEquiv c)).toFun := by
  have hcont := (M.marking.trans (arcsEquiv c)).toFun.continuous
  exact ⟨isImmersion_of_mem_boundary hcont fun x => arcEnd_mem_boundary hc _,
    (hcont.isClosedEmbedding
      ((arcEnd_injective c).comp (HomotopySphere.marking_bijective_zero M).1)).isEmbedding⟩

/-- The image of a homotopy `0`-sphere in the two arcs is the pair of arc ends at `c`. -/
theorem HomotopySphere.range_arcs (M : HomotopySphere.{0} 0) (c : Icc (0 : ℝ) 1) :
    range (M.marking.trans (arcsEquiv c)).toFun = {.inl c, .inr c} := by
  rw [← range_arcEnd c]
  exact (HomotopySphere.marking_bijective_zero M).2.range_comp (arcEnd c)

/-- Following the embedding into the arcs by the projection to `S⁰` gives back the marking. -/
theorem HomotopySphere.arcProj_comp_arcs (M : HomotopySphere.{0} 0) (c : Icc (0 : ℝ) 1) :
    arcProj.comp (M.marking.trans (arcsEquiv c)).toFun = M.marking.toFun := by
  show arcProj.comp ((arcEnd c).comp M.marking.toFun) = _
  rw [← ContinuousMap.comp_assoc, arcProj_comp_arcEnd, ContinuousMap.id_comp]

/-- Any two homotopy `0`-spheres are h-cobordant, by two arcs: `W = [0, 1] ⊔ [0, 1]`, `M₀` at the
ends `0` and `M₁` at the ends `1`, each point going to the arc of its marking's value. -/
theorem HomotopySphere.hCobordant_zero (M₀ M₁ : HomotopySphere.{0} 0) : M₀.HCobordant M₁ := by
  refine ⟨𝕎, inferInstance, (inferInstance : ChartedSpace (EuclideanHalfSpace 1) 𝕎),
    (inferInstance : IsManifold (𝓡∂ 1) ∞ 𝕎), inferInstance, inferInstance,
    (M₀.marking.trans (arcsEquiv ⊥)).toFun, (M₁.marking.trans (arcsEquiv ⊤)).toFun, arcProj,
    HomotopySphere.isSmoothEmbedding_arcs M₀ (.inl rfl),
    HomotopySphere.isSmoothEmbedding_arcs M₁ (.inr rfl), ?_, ?_,
    ⟨_, rfl⟩, ⟨_, rfl⟩, ?_, ?_⟩
  · rw [HomotopySphere.range_arcs M₀, HomotopySphere.range_arcs M₁, Set.disjoint_left]
    have h : (⊥ : Icc (0 : ℝ) 1) ≠ ⊤ := fun h => by simpa using congrArg Subtype.val h
    rintro w (rfl | rfl) hw <;> simp [h] at hw
  · rw [HomotopySphere.range_arcs M₀, HomotopySphere.range_arcs M₁, boundary_arcs]
    ext w
    simp only [mem_union, mem_insert_iff, mem_singleton_iff]
    tauto
  · rw [HomotopySphere.arcProj_comp_arcs M₀]
  · rw [HomotopySphere.arcProj_comp_arcs M₁]

/-- `S⁰` with the identity marking is h-cobordant to itself, by two arcs. -/
theorem hCobordant_standardSphere_zero : (standardSphere 0).HCobordant (standardSphere 0) :=
  HomotopySphere.hCobordant_zero _ _

/-- `Θ₀` is a point: any two homotopy `0`-spheres have the same class. -/
theorem KervaireMilnorGroup.subsingleton_zero : Subsingleton (KervaireMilnorGroup.{0} 0) :=
  ⟨fun a b => Quot.induction_on₂ a b fun M₀ M₁ =>
    Quot.sound (HomotopySphere.hCobordant_zero M₀ M₁)⟩

/-- In `Θ₀` the class of `S⁰` marked by the identity is that of `S⁰` marked by the reflection. -/
theorem KervaireMilnorGroup.mk_standardSphere_eq_mk_reflectedSphere_zero :
    (Quot.mk _ (standardSphere 0) : KervaireMilnorGroup.{0} 0) = Quot.mk _ (reflectedSphere 0) :=
  Quot.sound (HomotopySphere.hCobordant_zero _ _)

end Manifold.KervaireSanity
