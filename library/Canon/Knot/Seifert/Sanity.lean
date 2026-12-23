/-
Tests of Seifert surfaces and of the genus of a knot.
-/
import Canon.Knot.Seifert
import Canon.Knot.Sphere
import Canon.Knot.Standard
import Canon.Knot.Torus
import Canon.Knot.Torus.Witnesses.Trefoil
import Canon.Lemmas.Knot.FiniteClass
import Canon.Lemmas.Knot.HandcuffGenus
import Canon.Lemmas.Knot.HandleSurface
import Canon.Lemmas.Knot.MobiusSurface
import Canon.Lemmas.Knot.OpenBookCharts
import Canon.Lemmas.Knot.OpenBookSeifert
import Canon.Lemmas.Knot.OpenBookGreatSphere
import Canon.Lemmas.Knot.PlaneDisc
import Canon.Lemmas.Knot.Seifert
import Canon.Lemmas.Knot.RoughEdge
import Canon.Lemmas.Knot.RoughSurface
import Canon.Lemmas.Knot.SeifertBoundary
import Canon.Lemmas.Knot.SeifertDisc
import Canon.Lemmas.Knot.SeifertExistence
import Canon.Lemmas.Knot.SeifertInvariance
import Canon.Lemmas.Knot.SeifertIsotopy
import Canon.Lemmas.Knot.SeifertSphere
import Canon.Lemmas.Knot.TrefoilFibration
import Canon.Surface.Basic.Witnesses.TypeUnique

/-!
# Tests of Seifert surfaces and of the genus

* Examples: the flat unit disc of `ℝ³` is a Seifert surface of the unknot, and so is a torus with
  one hole; half of a great 2-sphere, and every page of the open book of the 3-sphere, is a
  Seifert surface of the unknot of the 3-sphere; both unknots have genus zero, although the
  unknot of `ℝ³` has a Seifert surface of genus one; the unit circle is a knot of genus one in
  the complement of a handcuff graph.
* The trefoil: the closed Milnor fibres of `Z₁³ - Z₂²` are Seifert surfaces of genus one of the
  trefoil `T(3, 2)` of the 3-sphere, no Seifert surface of a trefoil is a disc, and the trefoils
  of the 3-sphere and of `ℝ³` have genus one.
* Non-examples: a flat disc that is too large, a punctured disc, a disc with a pyramid on it, a
  disc that is not smooth along its edge, a great 2-sphere through the unknot, a Möbius band, the
  empty set and the whole of a non-compact manifold are not Seifert surfaces.
* Properties: a Seifert surface contains its knot, is compact and connected, has exactly one
  genus and has the knot as its whole boundary, so that it determines the knot; without the knot
  it is still connected, and it is a disc as soon as its loops off the knot are contractible;
  being a Seifert surface depends only on the image of the knot and is preserved by
  diffeomorphisms of the ambient manifold; the genus is attained, is a lower bound, is the same
  for isotopic knots of `ℝ³` or of the 3-sphere and for mirror images, and is the same in `ℝ³`
  and in the 3-sphere.
* Existence: every knot of `ℝ³` and every knot of the 3-sphere has a Seifert surface whose genus
  is the genus of the knot, so that there the value zero of a knot without any Seifert surface is
  never used.
* The unknot is the only knot of genus zero: a knot of `ℝ³` or of the 3-sphere with a Seifert
  surface of genus zero is carried onto the unknot by a homeomorphism of the ambient space.
-/

namespace Knot

namespace SeifertSanity

open scoped Manifold ContDiff

variable {M M' : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M']

/-! ### Examples -/

/-- The flat unit disc `x₂ = 0`, `x₀² + x₁² ≤ 1` is a Seifert surface of the unknot of `ℝ³`, the
unit circle of the plane `x₂ = 0`. -/
theorem isSeifertSurface_unknot_disc :
    IsSeifertSurface Knot.unknot
      {x : EuclideanSpace ℝ (Fin 3) | x 2 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 ≤ 1} := by
  refine IsSeifertSurface.of_isOfType isOfType_planeDisc ?_ ?_
  · rintro p ⟨⟨hp2, hp1⟩, hpK⟩
    have hlt : p 0 ^ 2 + p 1 ^ 2 < 1 :=
      lt_of_le_of_ne hp1 fun h => hpK (mem_carrier_unknot_iff.2 ⟨h, hp2⟩)
    refine exists_chart_image_of_eq_plane
      (U := {x : EuclideanSpace ℝ (Fin 3) | x 0 ^ 2 + x 1 ^ 2 < 1})
      (isOpen_lt (by fun_prop) continuous_const) hlt ?_
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.le⟩, h.2⟩⟩
  · intro p hp
    obtain ⟨hp1, -⟩ := mem_carrier_unknot_iff.1 hp
    refine exists_chart_image_of_eq_disc (U := Set.univ) isOpen_univ (Set.mem_univ p)
      (by rw [hp1]; exact one_ne_zero) rfl ?_
    ext x
    simp [mem_carrier_unknot_iff]

/-- The unknot of `ℝ³` has genus zero. -/
theorem genus_unknot : genus Knot.unknot = 0 :=
  genus_eq_zero_of_isSeifertSurface isSeifertSurface_unknot_disc isOfType_planeDisc

/-- Every page of the open book of the 3-sphere, a closed half of a great 2-sphere through the
great circle `x₂ = x₃ = 0`, is a Seifert surface of the unknot of the 3-sphere. -/
theorem isSeifertSurface_unknot_toSphere_page (θ : Circle) :
    IsSeifertSurface Knot.unknot.toSphere (Knot.OpenBook.page θ) :=
  Knot.OpenBook.isSeifertSurface_page θ

/-- The unknot of the 3-sphere has genus zero. -/
theorem genus_unknot_toSphere : genus Knot.unknot.toSphere = 0 :=
  Knot.OpenBook.genus_unknot_toSphere

/-- The closed half `x₃ = 0`, `x₂ ≥ 0` of a great 2-sphere of the 3-sphere is a Seifert surface of
the unknot of the 3-sphere, the great circle `x₂ = x₃ = 0`. -/
theorem isSeifertSurface_unknot_toSphere_halfGreatSphere :
    IsSeifertSurface Knot.unknot.toSphere
      {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 3 = 0 ∧ 0 ≤ (x : EuclideanSpace ℝ (Fin 4)) 2} := by
  have h : {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      (x : EuclideanSpace ℝ (Fin 4)) 3 = 0 ∧ 0 ≤ (x : EuclideanSpace ℝ (Fin 4)) 2} =
      Knot.OpenBook.page 1 := Set.ext fun x => Knot.OpenBook.mem_page_one_iff.symm
  rw [h]
  exact Knot.OpenBook.isSeifertSurface_page 1

/-- The part `x₂ ≤ 0` of the surface `x₁² (7 + x₀²) = (9 - s) (s - 1)` of `ℝ³`, where
`s = 8 (1 + x₂)² + x₀²`. -/
abbrev holedTorus : Set (EuclideanSpace ℝ (Fin 3)) :=
  {q | q 1 ^ 2 * (7 + q 0 ^ 2) -
    (9 - (8 * (1 + q 2) ^ 2 + q 0 ^ 2)) * (8 * (1 + q 2) ^ 2 + q 0 ^ 2 - 1) = 0 ∧ q 2 ≤ 0}

/-- The unknot of `ℝ³` also bounds a torus with one hole.  The surface
`x₁² (7 + x₀²) = (9 - s) (s - 1)`, where `s = 8 (1 + x₂)² + x₀²`, is a torus that meets the plane
`x₂ = 0` in the unit circle, and its part `x₂ ≤ 0`, the set `holedTorus`, is a Seifert surface of
the unknot, of genus one. -/
theorem isSeifertSurface_unknot_holedTorus :
    IsSeifertSurface Knot.unknot holedTorus ∧ Surface.IsOfType holedTorus 1 1 0 := by
  refine ⟨IsSeifertSurface.of_isOfType isOfType_handleSurface ?_ ?_, isOfType_handleSurface⟩
  · rintro p ⟨⟨hp, hz⟩, hpK⟩
    exact exists_chart_handleSurface_of_neg hp
      (lt_of_le_of_ne hz fun h => hpK (mem_carrier_unknot_iff_handleFun.2 ⟨hp, h⟩))
  · exact fun p hp => exists_chart_handleSurface_of_mem_unknot hp

/-- Not every Seifert surface of a knot realises its genus: the unknot of `ℝ³` has a Seifert
surface whose genus is not the genus of the unknot. -/
theorem exists_isSeifertSurface_unknot_not_isOfType_genus :
    ∃ F : Set (EuclideanSpace ℝ (Fin 3)),
      IsSeifertSurface Knot.unknot F ∧ ¬ Surface.IsOfType F (genus Knot.unknot) 1 0 := by
  refine ⟨_, isSeifertSurface_unknot_holedTorus.1, fun h => ?_⟩
  rw [genus_unknot] at h
  exact absurd (h.genus_eq_of_isOfType isSeifertSurface_unknot_holedTorus.2) zero_ne_one

/-- The unknot of the 3-sphere, whose genus is zero, has a Seifert surface of genus one as
well. -/
theorem exists_isSeifertSurface_unknot_toSphere_genus_one :
    ∃ F : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      IsSeifertSurface Knot.unknot.toSphere F ∧ Surface.IsOfType F 1 1 0 :=
  ⟨_, isSeifertSurface_unknot_toSphere_handleSurface, isOfType_stereoInv_image_handleSurface⟩

/-- A knot of genus one.  There is an open subset `U` of `ℝ³` in which the unit circle of the
plane `x₂ = 0` is a knot of genus one, although it has genus zero as a knot of `ℝ³`: the
complement of a handcuff graph that pierces the flat unit disc and misses a torus with one hole
spanned by the circle. -/
theorem exists_genus_eq_one :
    ∃ (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))) (K : Link (𝓡 3) U 1),
      Subtype.val '' K.carrier =
          {x : EuclideanSpace ℝ (Fin 3) | x 0 ^ 2 + x 1 ^ 2 = 1 ∧ x 2 = 0} ∧
        genus K = 1 := by
  refine ⟨Knot.Handcuff.compl, Knot.Handcuff.knot, ?_, Knot.Handcuff.genus_knot⟩
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [Knot.Handcuff.knot, Link.carrier_restrict] at hy
    exact mem_carrier_unknot_iff.1 hy
  · intro hx
    have hx' : x ∈ Knot.unknot.carrier := mem_carrier_unknot_iff.2 hx
    obtain ⟨i, t, rfl⟩ : ∃ i t, Knot.unknot i t = x := by
      simpa [Link.carrier] using hx'
    refine ⟨⟨Knot.unknot i t, Knot.Handcuff.unknot_mem_compl i t⟩, ?_, rfl⟩
    rw [Knot.Handcuff.knot, Link.carrier_restrict]
    exact hx'

/-! ### Non-examples -/

/-- The flat disc of radius two is not a Seifert surface of the unknot of `ℝ³`: the unit circle
lies in its interior and is not its boundary. -/
theorem not_isSeifertSurface_unknot_disc_two :
    ¬ IsSeifertSurface Knot.unknot
      {x : EuclideanSpace ℝ (Fin 3) | x 2 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 ≤ 4} := by
  intro h
  have hp : (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∈ Knot.unknot.carrier :=
    mem_carrier_unknot_iff.2 (by simp)
  obtain ⟨φ, hφ, hpφ, hF, hC⟩ := h.2.2 _ hp
  obtain ⟨h1, h2⟩ := differentiableAt_of_mem_maximalAtlas hφ hpφ
  have hedge : φ !₂[1, 0, 0] 1 = 0 := by
    have : φ !₂[1, 0, 0] ∈ φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ y 1 = 0} :=
      hC ▸ Set.mem_image_of_mem φ ⟨hpφ, hp⟩
    exact this.2.2
  have hopen : IsOpen {y : EuclideanSpace ℝ (Fin 3) | y 0 ^ 2 + y 1 ^ 2 < 4} :=
    isOpen_lt (by fun_prop) continuous_const
  refine false_of_chart_coordPlane_halfPlane φ hpφ h1 h2 hedge 2 ?_
  filter_upwards [φ.open_source.mem_nhds hpφ,
    hopen.mem_nhds (show (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∈ _ by simp)]
    with y hy hy1 hy2
  have : φ y ∈ φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ 0 ≤ y 1} :=
    hF ▸ Set.mem_image_of_mem φ ⟨hy, by simpa using hy2, le_of_lt hy1⟩
  exact this.2

/-- The flat unit disc with its centre removed is not a Seifert surface of the unknot of `ℝ³`:
it is not compact. -/
theorem not_isSeifertSurface_unknot_punctured_disc :
    ¬ IsSeifertSurface Knot.unknot
      ({x : EuclideanSpace ℝ (Fin 3) | x 2 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 ≤ 1} \ {0}) := by
  intro h
  have hcl := h.isClosed
  have h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈
      closure ({x : EuclideanSpace ℝ (Fin 3) | x 2 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 ≤ 1} \ {0}) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hm : 0 < min (ε / 2) 1 := lt_min (by linarith) one_pos
    refine ⟨(min (ε / 2) 1) • EuclideanSpace.single 0 1, ⟨⟨by simp, ?_⟩, ?_⟩, ?_⟩
    · have : min (ε / 2) 1 ≤ 1 := min_le_right _ _
      simp only [PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
      norm_num
      rw [abs_of_pos hm]
      exact this
    · intro h0
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h0
      simp at this
      linarith
    · rw [dist_comm, dist_zero_right, norm_smul, PiLp.norm_single, Real.norm_eq_abs,
        abs_of_pos hm, norm_one, mul_one]
      have : min (ε / 2) 1 ≤ ε / 2 := min_le_left _ _
      linarith
  rw [hcl.closure_eq] at h0
  exact h0.2 rfl

/-- A surface must be smooth: the graph over the unit disc of `max 0 (1/2 - |x₀| - |x₁|)`, the
flat disc with a pyramid pushed out of its middle, is a topological disc with boundary the unknot,
but it is not a Seifert surface of the unknot.  At the top `(0, 0, 1/2)` of the pyramid a chart
would send four segments into a plane, whose directions span `ℝ³`. -/
theorem not_isSeifertSurface_unknot_creasedDisc :
    ¬ IsSeifertSurface Knot.unknot
      {x : EuclideanSpace ℝ (Fin 3) |
        x 2 = max 0 (1 / 2 - |x 0| - |x 1|) ∧ x 0 ^ 2 + x 1 ^ 2 ≤ 1} := by
  intro h
  set creasedDisc : Set (EuclideanSpace ℝ (Fin 3)) :=
    {x | x 2 = max 0 (1 / 2 - |x 0| - |x 1|) ∧ x 0 ^ 2 + x 1 ^ 2 ≤ 1}
  have hp : (!₂[0, 0, 1 / 2] : EuclideanSpace ℝ (Fin 3)) ∈ creasedDisc := by
    constructor <;> simp
  have hK : (!₂[0, 0, 1 / 2] : EuclideanSpace ℝ (Fin 3)) ∉ Knot.unknot.carrier := by
    rw [mem_carrier_unknot_iff]
    simp
  obtain ⟨φ, hφ, hpφ, hF⟩ := h.2.1 _ ⟨hp, hK⟩
  obtain ⟨h1, h2⟩ := differentiableAt_of_mem_maximalAtlas hφ hpφ
  set p : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 1 / 2] with hp_def
  set L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (0 : Fin 3)).comp (fderiv ℝ φ p) with hL_def
  have hzero : ∀ v : EuclideanSpace ℝ (Fin 3),
      (∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ici 0), p + t • v ∈ creasedDisc) → L v = 0 := by
    intro v hv
    have hline : HasDerivWithinAt (fun t : ℝ => p + t • v) v (Set.Ici 0) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p).hasDerivWithinAt
    have hd : HasFDerivAt (fun x => φ x 0) L p :=
      (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp p
        h1.hasFDerivAt
    have hcomp : HasDerivWithinAt (fun t : ℝ => φ (p + t • v) 0) (L v) (Set.Ici 0) 0 :=
      HasFDerivAt.comp_hasDerivWithinAt_of_eq 0 hd hline (by simp)
    have hsrc : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ici 0), p + t • v ∈ φ.source :=
      hline.continuousWithinAt.preimage_mem_nhdsWithin
        (φ.open_source.mem_nhds (by simpa using hpφ))
    have h0 : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ici 0), φ (p + t • v) 0 = 0 := by
      filter_upwards [hv, hsrc] with t ht hs
      exact ((hF ▸ Set.mem_image_of_mem φ ⟨hs, ht⟩ :
        φ (p + t • v) ∈ φ.target ∩ {y | y 0 = 0})).2
    have h00 : φ (p + (0 : ℝ) • v) 0 = 0 := h0.self_of_nhdsWithin Set.self_mem_Ici
    exact UniqueDiffWithinAt.eq_deriv _ (uniqueDiffWithinAt_Ici 0) hcomp
      ((hasDerivWithinAt_const 0 (Set.Ici 0) (0 : ℝ)).congr_of_eventuallyEq h0 h00)
  have hmem : ∀ a b : ℝ, |a| + |b| = 1 → ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ici 0),
      p + t • (!₂[a, b, -1] : EuclideanSpace ℝ (Fin 3)) ∈ creasedDisc := by
    intro a b hab
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))]
      with t ht ht'
    rw [Set.mem_Ici] at ht
    rw [Set.mem_Iic] at ht'
    have ha := abs_nonneg a
    have hb := abs_nonneg b
    constructor
    · simp only [hp_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      simp only [Matrix.cons_val, zero_add, abs_mul, abs_of_nonneg ht]
      have : t * |a| + t * |b| = t := by rw [← mul_add, hab, mul_one]
      rw [max_eq_right (by linarith)]
      linarith
    · simp only [hp_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      simp only [Matrix.cons_val, zero_add]
      have : (t * a) ^ 2 + (t * b) ^ 2 = t ^ 2 * (|a| ^ 2 + |b| ^ 2) := by
        rw [sq_abs, sq_abs]; ring
      rw [this]
      have h2 : |a| ^ 2 + |b| ^ 2 ≤ 1 := by nlinarith
      have h3 : t ^ 2 ≤ 1 := by nlinarith
      calc t ^ 2 * (|a| ^ 2 + |b| ^ 2) ≤ 1 * 1 := by gcongr
        _ = 1 := one_mul 1
  have e1 := hzero _ (hmem 1 0 (by simp))
  have e2 := hzero _ (hmem (-1) 0 (by simp))
  have e3 := hzero _ (hmem 0 1 (by simp))
  have e4 := hzero _ (hmem 0 (-1) (by simp))
  obtain ⟨w, hw⟩ : ∃ w, fderiv ℝ φ p w = EuclideanSpace.single 0 1 := by
    have hr : HasFDerivAt (φ ∘ φ.symm) ((fderiv ℝ φ p).comp (fderiv ℝ φ.symm (φ p))) (φ p) := by
      refine HasFDerivAt.comp (φ p) ?_ h2.hasFDerivAt
      rw [φ.left_inv hpφ]
      exact h1.hasFDerivAt
    have hid : HasFDerivAt (φ ∘ φ.symm)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) (φ p) :=
      (hasFDerivAt_id (φ p)).congr_of_eventuallyEq (φ.eventually_right_inverse (φ.map_source hpφ))
    exact ⟨fderiv ℝ φ.symm (φ p) (EuclideanSpace.single 0 1),
      DFunLike.congr_fun (hr.unique hid) (EuclideanSpace.single 0 1)⟩
  have hw1 : L w = 1 := by simp [hL_def, hw]
  have hdec : w = ((w 0 - w 2) / 2) • (!₂[1, 0, -1] : EuclideanSpace ℝ (Fin 3)) +
      ((-w 0 - w 2) / 2) • (!₂[-1, 0, -1] : EuclideanSpace ℝ (Fin 3)) +
      (w 1 / 2) • (!₂[0, 1, -1] : EuclideanSpace ℝ (Fin 3)) +
      (-w 1 / 2) • (!₂[0, -1, -1] : EuclideanSpace ℝ (Fin 3)) := by
    ext i
    fin_cases i <;> simp <;> ring
  rw [hdec, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul, e1, e2, e3, e4]
    at hw1
  simp at hw1

/-- The great 2-sphere `x₃ = 0` of the 3-sphere, a closed surface through the unknot of the
3-sphere, is not a Seifert surface of it: the knot is not its boundary. -/
theorem not_isSeifertSurface_unknot_toSphere_greatSphere :
    ¬ IsSeifertSurface Knot.unknot.toSphere
      {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 3 = 0} :=
  Knot.not_isSeifertSurface_greatSphere

/-- A surface must be smooth: the graph `y₀ = y₁ |y₁|` in `ℝ³`, a surface of class `C¹`, is not
a smooth surface at the origin. -/
theorem not_isSurfaceAt_roughGraph :
    ¬ IsSurfaceAt RoughSurface.roughGraph (0 : EuclideanSpace ℝ (Fin 3)) :=
  RoughSurface.not_exists_flattening

/-- No finite class is enough: the graph `y₀ = y₁ ^ (k + 1) |y₁|` in `ℝ³`, a surface of class
`C ^ (k + 1)`, is not a smooth surface at the origin. -/
theorem not_isSurfaceAt_graph_pow_mul_abs (k : ℕ) :
    ¬ IsSurfaceAt {y : EuclideanSpace ℝ (Fin 3) | y 0 = y 1 ^ (k + 1) * |y 1|} 0 := by
  rintro ⟨φ, hφ, h0, hF⟩
  exact FiniteClass.not_flattens_abs k hφ h0 fun y hy hy0 =>
    (hF.subset (Set.mem_image_of_mem φ ⟨hy, hy0⟩)).2

/-- Nor is it at the boundary: the surface `y₀ = y₁ ^ (k + 1) √y₁`, `y₁ ≥ 0`, of class
`C ^ (k + 1)`, is not a smooth surface with the boundary `y₀ = y₁ = 0` at the origin. -/
theorem not_isSurfaceWithEdgeAt_graph_pow_mul_sqrt (k : ℕ) :
    ¬ IsSurfaceWithEdgeAt
      {y : EuclideanSpace ℝ (Fin 3) | y 0 = y 1 ^ (k + 1) * √(y 1) ∧ 0 ≤ y 1}
      {y | y 0 = 0 ∧ y 1 = 0} 0 := by
  rintro ⟨φ, hφ, h0, hF, -⟩
  exact FiniteClass.not_flattens_sqrt k hφ h0 fun y hy hy0 hy1 =>
    (hF.subset (Set.mem_image_of_mem φ ⟨hy, hy0, hy1⟩)).2.1

/-- A Seifert surface is smooth off its knot: the graph `y₀ = y₁ |y₁|`, which is no smooth surface
at the origin, is a Seifert surface of no knot of `ℝ³` that misses the origin. -/
theorem not_isSeifertSurface_roughGraph :
    ¬ IsSurfaceAt RoughSurface.roughGraph (0 : EuclideanSpace ℝ (Fin 3)) ∧
      ∀ K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
        (0 : EuclideanSpace ℝ (Fin 3)) ∉ K.carrier →
          ¬ IsSeifertSurface K RoughSurface.roughGraph :=
  ⟨RoughSurface.not_exists_flattening, fun _ hK h => RoughSurface.not_exists_flattening
    (h.2.1 0 ⟨show (0 : ℝ) = 0 * |(0 : ℝ)| by simp, hK⟩)⟩

/-- A Seifert surface is smooth along its knot as well: the graph of `(1 - x₀² - x₁²)^(3/2)` over
the closed unit disc is a disc bounded by the unknot and smooth off it, but it is only once
differentiable at the unknot, and it is not a Seifert surface of it. -/
theorem not_isSeifertSurface_unknot_roughEdge :
    ¬ IsSeifertSurface Knot.unknot
      {x : EuclideanSpace ℝ (Fin 3) |
        x 2 = (1 - x 0 ^ 2 - x 1 ^ 2) ^ (3 / 2 : ℝ) ∧ x 0 ^ 2 + x 1 ^ 2 ≤ 1} := by
  intro h
  obtain ⟨φ, hφ, hp, hF, -⟩ := h.2.2 (EuclideanSpace.single 0 1)
    (mem_carrier_unknot_iff.2 (by simp))
  exact RoughEdge.not_exists_flattening
    ⟨φ, hφ, hp, fun y hy hy' => (hF.subset (Set.mem_image_of_mem φ ⟨hy, hy'⟩)).2.1⟩

/-- A one-sided surface is not a Seifert surface.  A segment of length two, whose midpoint moves
once around the circle of radius two of the plane `x₂ = 0` while the segment makes half a turn,
sweeps out a Möbius band.  This band is compact and connected and is a smooth surface whose
boundary is a knot, but it is not orientable, and it is not a Seifert surface of its boundary. -/
theorem exists_mobiusBand_not_isSeifertSurface :
    ∃ (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (F : Set (EuclideanSpace ℝ (Fin 3))),
      F = (fun u : ℝ × ℝ => !₂[(2 + u.2 * Real.cos (u.1 / 2)) * Real.cos u.1,
        (2 + u.2 * Real.cos (u.1 / 2)) * Real.sin u.1, u.2 * Real.sin (u.1 / 2)]) ''
          {u | |u.2| ≤ 1} ∧
      IsCompact F ∧ IsConnected F ∧ (∀ p ∈ F \ K.carrier, IsSurfaceAt F p) ∧
      (∀ p ∈ K.carrier, IsSurfaceWithEdgeAt F K.carrier p) ∧ ¬ IsSeifertSurface K F := by
  refine ⟨mobiusEdge, mobiusBand, ?_, isCompact_mobiusBand, isConnected_mobiusBand,
    fun _ => isSurfaceAt_mobiusBand, fun _ => isSurfaceWithEdgeAt_mobiusBand,
    Knot.not_isSeifertSurface_mobiusBand⟩
  ext x
  constructor
  · rintro ⟨θ, s, hs, rfl⟩
    exact ⟨(θ, s), hs, rfl⟩
  · rintro ⟨⟨θ, s⟩, hs, rfl⟩
    exact ⟨θ, s, hs, rfl⟩

/-- The empty set is not a Seifert surface of any knot. -/
theorem not_isSeifertSurface_empty (K : Link (𝓡 3) M 1) : ¬ IsSeifertSurface K (∅ : Set M) :=
  Knot.not_isSeifertSurface_empty

/-- A non-compact ambient manifold is not a Seifert surface of any knot in it. -/
theorem not_isSeifertSurface_univ [NoncompactSpace M] (K : Link (𝓡 3) M 1) :
    ¬ IsSeifertSurface K (Set.univ : Set M) :=
  Knot.not_isSeifertSurface_univ

/-! ### Properties of Seifert surfaces -/

/-- A Seifert surface of a knot contains the knot. -/
theorem carrier_subset {K : Link (𝓡 3) M 1} {F : Set M} (h : IsSeifertSurface K F) :
    K.carrier ⊆ F :=
  h.carrier_subset

/-- Near a point of the knot a Seifert surface is not a smooth surface without boundary. -/
theorem not_isSurfaceAt_of_mem_carrier {K : Link (𝓡 3) M 1} {F : Set M}
    (h : IsSeifertSurface K F) {p : M} (hp : p ∈ K.carrier) : ¬ IsSurfaceAt F p :=
  h.not_isSurfaceAt hp

/-- The boundary of a Seifert surface is the knot and nothing else: the knot is the set of the
points of the surface near which it is not a smooth surface without boundary. -/
theorem carrier_eq_setOf {K : Link (𝓡 3) M 1} {F : Set M} (h : IsSeifertSurface K F) :
    K.carrier = {p | p ∈ F ∧ ¬ IsSurfaceAt F p} :=
  h.carrier_eq_setOf

/-- A knot is determined by any of its Seifert surfaces: two knots with a common Seifert surface
have the same image. -/
theorem carrier_eq_of_isSeifertSurface {K K' : Link (𝓡 3) M 1} {F : Set M}
    (h : IsSeifertSurface K F) (h' : IsSeifertSurface K' F) : K.carrier = K'.carrier :=
  h.carrier_eq h'

/-- A Seifert surface is compact. -/
theorem isCompact {K : Link (𝓡 3) M 1} {F : Set M} (h : IsSeifertSurface K F) : IsCompact F :=
  h.isCompact

/-- A Seifert surface is connected. -/
theorem isConnected {K : Link (𝓡 3) M 1} {F : Set M} (h : IsSeifertSurface K F) :
    IsConnected F :=
  h.isConnected

/-- A Seifert surface is a connected orientable surface of some genus with one boundary circle
and no puncture. -/
theorem exists_isOfType {K : Link (𝓡 3) M 1} {F : Set M} (h : IsSeifertSurface K F) :
    ∃ g : ℕ, Surface.IsOfType F g 1 0 :=
  h.exists_isOfType

/-- The genus of a Seifert surface is well defined: a Seifert surface is a surface of genus `g`
with one boundary circle and no puncture for exactly one `g`. -/
theorem existsUnique_isOfType {K : Link (𝓡 3) M 1} {F : Set M} (h : IsSeifertSurface K F) :
    ∃! g : ℕ, Surface.IsOfType F g 1 0 := by
  obtain ⟨g, hg⟩ := h.exists_isOfType
  exact ⟨g, hg, fun g' hg' => hg'.genus_eq_of_isOfType hg⟩

/-- A Seifert surface without its boundary, the knot, is connected. -/
theorem isPreconnected_diff_carrier {K : Link (𝓡 3) M 1} {F : Set M} (h : IsSeifertSurface K F) :
    IsPreconnected (F \ K.carrier) :=
  h.isPreconnected_diff

/-- A Seifert surface in which every loop off the knot is contractible is a disc: it has genus
zero. -/
theorem isOfType_zero_of_forall_homotopic_refl {K : Link (𝓡 3) M 1} {F : Set M}
    (hF : IsSeifertSurface K F)
    (h1 : ∀ (x : F) (γ : Path x x), (∀ t, (γ t : M) ∉ K.carrier) → γ.Homotopic (Path.refl x)) :
    Surface.IsOfType F 0 1 0 :=
  hF.isOfType_zero_of_forall_homotopic_refl h1

/-- Whether a set is a Seifert surface of a knot depends only on the image of the knot. -/
theorem isSeifertSurface_congr {K K' : Link (𝓡 3) M 1} (h : K.carrier = K'.carrier)
    {F : Set M} : IsSeifertSurface K F ↔ IsSeifertSurface K' F :=
  Knot.isSeifertSurface_congr h

/-- A knot and the same knot with the opposite orientation have the same Seifert surfaces. -/
theorem isSeifertSurface_reverse_iff {K : Link (𝓡 3) M 1} {F : Set M} :
    IsSeifertSurface K.reverse F ↔ IsSeifertSurface K F :=
  Knot.isSeifertSurface_reverse_iff

/-- Being a Seifert surface is a local matter: a Seifert surface of a knot of `M` that lies in an
open subset `U` is a Seifert surface, in the manifold `U`, of the same curve seen as a knot of
`U`. -/
theorem isSeifertSurface_preimage_val {K : Link (𝓡 3) M 1} {F : Set M}
    (h : IsSeifertSurface K F) (U : TopologicalSpace.Opens M) (hF : F ⊆ U)
    (K' : Link (𝓡 3) U 1) (hK' : K'.carrier = Subtype.val ⁻¹' K.carrier) :
    IsSeifertSurface K' (Subtype.val ⁻¹' F) := by
  have hK : ∀ i t, K i t ∈ U := fun i t =>
    hF (h.carrier_subset (Set.mem_iUnion.2 ⟨i, Set.mem_range_self t⟩))
  refine (Knot.isSeifertSurface_congr ?_).1 (h.restrict U hK hF)
  rw [Link.carrier_restrict, hK']

/-- Seifert surfaces pass from `ℝ³` to the 3-sphere: the inverse stereographic projection carries
a Seifert surface of a knot of `ℝ³` onto a Seifert surface of the corresponding knot of the
3-sphere. -/
theorem isSeifertSurface_toSphere {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    {F : Set (EuclideanSpace ℝ (Fin 3))} (h : IsSeifertSurface K F) :
    IsSeifertSurface K.toSphere (stereoInv '' F) :=
  h.toSphere

/-- A diffeomorphism of the ambient manifolds carries the Seifert surfaces of a knot onto the
Seifert surfaces of the image knot. -/
theorem isSeifertSurface_mapDiffeo_iff [IsManifold (𝓡 3) ∞ M] [T2Space M'] [IsManifold (𝓡 3) ∞ M']
    (K : Link (𝓡 3) M 1) (Φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M') {F : Set M} :
    IsSeifertSurface (K.mapDiffeo Φ) (Φ '' F) ↔ IsSeifertSurface K F :=
  Knot.isSeifertSurface_image_iff Φ le_rfl (Link.carrier_mapDiffeo K Φ)

/-! ### Properties of the genus -/

/-- The genus of a knot is at most the genus of each of its Seifert surfaces. -/
theorem genus_le {K : Link (𝓡 3) M 1} {F : Set M} {g : ℕ} (h : IsSeifertSurface K F)
    (hg : Surface.IsOfType F g 1 0) : genus K ≤ g :=
  Knot.genus_le h hg

/-- A knot with a Seifert surface has a Seifert surface whose genus is the genus of the knot. -/
theorem exists_isSeifertSurface_genus {K : Link (𝓡 3) M 1} {F : Set M}
    (h : IsSeifertSurface K F) :
    ∃ F' : Set M, IsSeifertSurface K F' ∧ Surface.IsOfType F' (genus K) 1 0 :=
  Knot.exists_isSeifertSurface_genus h

/-- The genus of a knot with a Seifert surface is `g₀` exactly when the knot has a Seifert
surface of genus `g₀` and none of smaller genus. -/
theorem genus_eq_iff {K : Link (𝓡 3) M 1} {F : Set M} {g₀ : ℕ} (h : IsSeifertSurface K F) :
    genus K = g₀ ↔ (∃ F' : Set M, IsSeifertSurface K F' ∧ Surface.IsOfType F' g₀ 1 0) ∧
      ∀ (F' : Set M) (g' : ℕ), IsSeifertSurface K F' → Surface.IsOfType F' g' 1 0 → g₀ ≤ g' :=
  Knot.genus_eq_iff h

/-- The genus of a knot without any Seifert surface is zero, by convention. -/
theorem genus_eq_zero_of_forall_not {K : Link (𝓡 3) M 1}
    (h : ∀ F : Set M, ¬ IsSeifertSurface K F) : genus K = 0 :=
  Knot.genus_eq_zero_of_forall_not h

/-- Every knot of the 3-sphere has a Seifert surface whose genus is the genus of the knot: in the
3-sphere the genus of a knot is attained, and the value given to a knot without any Seifert
surface is not used. -/
theorem exists_isSeifertSurface_isOfType_genus_sphere
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ F : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      IsSeifertSurface K F ∧ Surface.IsOfType F (genus K) 1 0 := by
  obtain ⟨F, hF⟩ := Knot.exists_isSeifertSurface_sphere K
  exact Knot.exists_isSeifertSurface_genus hF

/-- Every knot of `ℝ³` has a Seifert surface whose genus is the genus of the knot. -/
theorem exists_isSeifertSurface_isOfType_genus_space
    (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ F : Set (EuclideanSpace ℝ (Fin 3)),
      IsSeifertSurface K F ∧ Surface.IsOfType F (genus K) 1 0 := by
  obtain ⟨F, hF⟩ := Knot.exists_isSeifertSurface K
  exact Knot.exists_isSeifertSurface_genus hF

/-- A knot of `ℝ³` has the same genus in `ℝ³` and, through the inverse stereographic projection,
in the 3-sphere. -/
theorem genus_toSphere (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    genus K.toSphere = genus K :=
  Knot.genus_toSphere K

/-- Reversing the orientation of a knot does not change its genus. -/
theorem genus_reverse (K : Link (𝓡 3) M 1) : genus K.reverse = genus K :=
  Knot.genus_reverse K

/-- A diffeomorphism of the ambient manifolds preserves the genus. -/
theorem genus_mapDiffeo [IsManifold (𝓡 3) ∞ M] [T2Space M']
    [IsManifold (𝓡 3) ∞ M'] (K : Link (𝓡 3) M 1)
    (Φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M') : genus (K.mapDiffeo Φ) = genus K :=
  Knot.genus_mapDiffeo K Φ

/-- The genus is an invariant of knots in the 3-sphere: isotopic knots have the same genus. -/
theorem genus_eq_of_isotopic_sphere
    {K K' : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (h : K.IsotopicB K') :
    genus K = genus K' :=
  Knot.genus_eq_of_isotopic_sphere h

/-- Isotopic knots in `ℝ³` have the same genus. -/
theorem genus_eq_of_isotopic {K K' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : K.IsotopicB K') : genus K = genus K' :=
  Knot.genus_eq_of_isotopic h

/-- A knot of `ℝ³` and its mirror image have the same genus. -/
theorem genus_mirror (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) : genus K.mirror = genus K :=
  Knot.genus_mirror K

/-- A knot of `ℝ³` has a Seifert surface exactly when its image in the 3-sphere has one. -/
theorem exists_isSeifertSurface_toSphere_iff (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    (∃ G : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), IsSeifertSurface K.toSphere G) ↔
      ∃ F : Set (EuclideanSpace ℝ (Fin 3)), IsSeifertSurface K F :=
  ⟨fun ⟨_, hG⟩ => Knot.exists_isSeifertSurface_of_toSphere hG, fun ⟨_, hF⟩ => ⟨_, hF.toSphere⟩⟩

/-! ### The unknot is the only knot of genus zero -/

/-- A knot of `ℝ³` that bounds a disc is unknotted: if it has a Seifert surface of genus zero,
then a homeomorphism of `ℝ³` carries it onto the unit circle of the plane `x₂ = 0`. -/
theorem exists_homeomorph_image_carrier_eq_circle
    {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {F : Set (EuclideanSpace ℝ (Fin 3))}
    (h : IsSeifertSurface K F) (h0 : Surface.IsOfType F 0 1 0) :
    ∃ ψ : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3),
      ψ '' K.carrier = {x | x 0 ^ 2 + x 1 ^ 2 = 1 ∧ x 2 = 0} := by
  obtain ⟨ψ, hψ⟩ := h.coarseEquivalent_unknot h0
  exact ⟨ψ, hψ.trans (Set.ext fun x => mem_carrier_unknot_iff)⟩

/-- The unknot is the only knot of genus zero in `ℝ³`: a knot of `ℝ³` which has a Seifert surface
and whose genus is zero is carried onto the unit circle of the plane `x₂ = 0` by a homeomorphism
of `ℝ³`. -/
theorem exists_homeomorph_image_carrier_eq_circle_of_genus_eq_zero
    {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {F : Set (EuclideanSpace ℝ (Fin 3))}
    (h : IsSeifertSurface K F) (hg : genus K = 0) :
    ∃ ψ : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3),
      ψ '' K.carrier = {x | x 0 ^ 2 + x 1 ^ 2 = 1 ∧ x 2 = 0} := by
  obtain ⟨ψ, hψ⟩ := coarseEquivalent_unknot_of_genus_eq_zero h hg
  exact ⟨ψ, hψ.trans (Set.ext fun x => mem_carrier_unknot_iff)⟩

/-- The unknot is the only knot of genus zero in the 3-sphere: a knot of the 3-sphere which has a
Seifert surface and whose genus is zero is carried onto the great circle `x₂ = x₃ = 0` by a
homeomorphism of the 3-sphere. -/
theorem exists_homeomorph_image_carrier_eq_greatCircle_of_genus_eq_zero
    {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {F : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (h : IsSeifertSurface K F) (hg : genus K = 0) :
    ∃ ψ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      ψ '' K.carrier = {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 2 = 0 ∧ (x : EuclideanSpace ℝ (Fin 4)) 3 = 0} := by
  obtain ⟨ψ, hψ⟩ := coarseEquivalent_unknot_toSphere_of_genus_eq_zero h hg
  refine ⟨ψ, hψ.trans ?_⟩
  rw [Knot.OpenBook.carrier_unknot_toSphere]
  exact Set.ext fun x => Knot.OpenBook.mem_axis_iff

/-! ### The trefoil -/

/-- The trefoil bounds no disc: no Seifert surface of the trefoil knot
`t ↦ ((2 + cos 3t) cos 2t, (2 + cos 3t) sin 2t, sin 3t)` of `ℝ³` has genus zero. -/
theorem not_isOfType_zero_of_isSeifertSurface_trefoil
    {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (hK : K.carrier = Set.range fun t : ℝ =>
      (!₂[(2 + Real.cos (3 * t)) * Real.cos (2 * t), (2 + Real.cos (3 * t)) * Real.sin (2 * t),
        Real.sin (3 * t)] : EuclideanSpace ℝ (Fin 3)))
    {F : Set (EuclideanSpace ℝ (Fin 3))} (h : IsSeifertSurface K F) :
    ¬ Surface.IsOfType F 0 1 0 := by
  intro h0
  have hK' : K.carrier = Knot.leftTrefoil.carrier := hK.trans carrier_leftTrefoil_eq_range.symm
  exact not_isSeifertSurface_leftTrefoil_disc ⟨F, (Knot.isSeifertSurface_congr hK').1 h, h0⟩

/-- The curve `Z₁³ = Z₂²` of the 3-sphere, the trefoil, in the complex coordinates
`Z₁ = √2 (x₀ + i x₁)`, `Z₂ = √2 (x₂ + i x₃)`. -/
abbrev cuspLink : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  {x |
    (√2 * ((x : EuclideanSpace ℝ (Fin 4)) 0 + (x : EuclideanSpace ℝ (Fin 4)) 1 * Complex.I)) ^ 3 =
      (√2 * ((x : EuclideanSpace ℝ (Fin 4)) 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 * Complex.I)) ^ 2}

/-- The closed Milnor fibre of the trefoil over the point `θ` of the unit circle: the set of
points of the 3-sphere where `Z₁³ - Z₂²` is a non-negative multiple of `θ`, in the complex
coordinates `Z₁ = √2 (x₀ + i x₁)`, `Z₂ = √2 (x₂ + i x₃)`. -/
abbrev milnorFibre (θ : Circle) : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  {x | ∃ c : ℝ, 0 ≤ c ∧
    (√2 * ((x : EuclideanSpace ℝ (Fin 4)) 0 + (x : EuclideanSpace ℝ (Fin 4)) 1 * Complex.I)) ^ 3 -
      (√2 * ((x : EuclideanSpace ℝ (Fin 4)) 2 +
        (x : EuclideanSpace ℝ (Fin 4)) 3 * Complex.I)) ^ 2 = c * θ}

/-- The closed Milnor fibres of the trefoil are Seifert surfaces of genus one.  Let `K` be a
knot of the 3-sphere whose image is the curve `cuspLink`, the trefoil `Z₁³ = Z₂²`.  For every
point `θ` of the unit circle, the set `milnorFibre θ` where `Z₁³ - Z₂²` is a non-negative multiple
of `θ` is a Seifert surface of `K`, and it is a torus with one boundary circle. -/
theorem isSeifertSurface_trefoil_milnorFibre
    {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : K.carrier = cuspLink) (θ : Circle) :
    IsSeifertSurface K (milnorFibre θ) ∧ Surface.IsOfType (milnorFibre θ) 1 1 0 := by
  have h : Int.gcd 3 2 = 1 := by decide
  have hK' : K.carrier = (Knot.torusKnot 3 2 h).carrier := by
    rw [hK, Knot.TrefoilFibre.carrier_torusKnot_three_two]
    exact Set.ext fun x => sub_eq_zero.symm
  exact ⟨(Knot.isSeifertSurface_congr hK').2 (Knot.TrefoilFibre.isSeifertSurface_closedFibre h θ),
    Knot.Milnor.isOfType_closedFibre θ⟩

/-- The genus of the trefoil is one: the torus knot `T(3, 2)` of the 3-sphere has genus one. -/
theorem genus_torusKnot_three_two (h : Int.gcd 3 2 = 1) : genus (Knot.torusKnot 3 2 h) = 1 :=
  Knot.TrefoilFibre.genus_torusKnot_three_two h

/-- The right-handed trefoil of `ℝ³` has genus one. -/
theorem genus_rightTrefoil : genus Knot.rightTrefoil = 1 := by
  rw [← Knot.genus_toSphere, Knot.genus_eq_of_isotopic_sphere
    (Knot.TrefoilTorus.rightTrefoil_toSphere_isotopic_torusKnot (by decide)),
    Knot.TrefoilFibre.genus_torusKnot_three_two]

/-- The left-handed trefoil of `ℝ³`, whose mirror image is the right-handed one, has genus
one. -/
theorem genus_leftTrefoil : genus Knot.leftTrefoil = 1 :=
  (Knot.genus_mirror Knot.leftTrefoil).symm.trans genus_rightTrefoil

/-- The genus of the trefoil knot `t ↦ ((2 + cos 3t) cos 2t, (2 + cos 3t) sin 2t, sin 3t)` of
`ℝ³` is one, for every parametrization of the curve. -/
theorem genus_trefoil
    {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (hK : K.carrier = Set.range fun t : ℝ =>
      (!₂[(2 + Real.cos (3 * t)) * Real.cos (2 * t), (2 + Real.cos (3 * t)) * Real.sin (2 * t),
        Real.sin (3 * t)] : EuclideanSpace ℝ (Fin 3))) : genus K = 1 := by
  have hK' : K.carrier = Knot.leftTrefoil.carrier := hK.trans carrier_leftTrefoil_eq_range.symm
  rw [Knot.genus_congr hK', genus_leftTrefoil]

end SeifertSanity

end Knot
