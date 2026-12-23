import Canon.Lemmas.BordismPresentation.StringNet.Cells.Cone
import Canon.Lemmas.BordismPresentation.StringNet.Cells.PlaneChart
import Canon.Lemmas.BordismPresentation.StringNet.Cells.RimLine
import Canon.Lemmas.BordismPresentation.StringNet.Cells.Sides

/-!
# Cells and edges as plane charts

The open polygon of a face is a plane chart.  The two cones of an edge in the polygons on its
sides, with apices chosen inside, make one plane chart on the open rhombus over the unit interval:
the interval is the open edge, the upper half lies in the polygon on the left of the dart.
-/

namespace BordismPresentation.StringNets

open Set Filter Topology BordismPresentation.StringNet
open scoped Manifold

universe s t

/-- The open rhombus with diagonal from `0` to `1` and corners over and under the middle. -/
def edgeRhombus : Set ℂ :=
  {z | |z.im| < z.re ∧ |z.im| < 1 - z.re}

/-- The rhombus is open. -/
theorem isOpen_edgeRhombus : IsOpen edgeRhombus :=
  (isOpen_lt Complex.continuous_im.abs Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_im.abs (continuous_const.sub Complex.continuous_re))

/-- The rhombus is convex. -/
theorem convex_edgeRhombus : Convex ℝ edgeRhombus := by
  intro x hx y hy a b ha hb hab
  have h : |(a • x + b • y).im| ≤ a * |x.im| + b * |y.im| := by
    rw [Complex.add_im, Complex.smul_im, Complex.smul_im, smul_eq_mul, smul_eq_mul]
    refine (abs_add_le _ _).trans_eq ?_
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  have hr : (a • x + b • y).re = a * x.re + b * y.re := by simp
  rcases eq_or_lt_of_le ha with rfl | ha
  · obtain rfl : b = 1 := by linarith
    simpa using hy
  · have := mul_le_mul_of_nonneg_left hy.1.le hb
    have := mul_le_mul_of_nonneg_left hy.2.le hb
    have := mul_lt_mul_of_pos_left hx.1 ha
    have := mul_lt_mul_of_pos_left hx.2 ha
    refine ⟨?_, ?_⟩ <;> (rw [hr]; linarith)

/-- The upper half of the rhombus lies in the triangle. -/
theorem mem_coneTriangle {z : ℂ} (hz : z ∈ edgeRhombus) (h : 0 ≤ z.im) : z ∈ coneTriangle :=
  ⟨h, by simpa [abs_of_nonneg h] using hz.1, by simpa [abs_of_nonneg h] using hz.2⟩

/-- The half turn about the middle carries the lower half of the rhombus into the triangle. -/
theorem similarity_mem_coneTriangle {z : ℂ} (hz : z ∈ edgeRhombus) (h : z.im ≤ 0) :
    similarity (-1) 1 z ∈ coneTriangle := by
  have h1 : -z.im < z.re ∧ -z.im < 1 - z.re := by simpa [abs_of_nonpos h, edgeRhombus] using hz
  refine ⟨by simpa using h, ?_, ?_⟩ <;> simp <;> linarith [h1.1, h1.2]

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {D V E F : Type t} [Finite D]
  {σ : SurfaceOrientation S} {M : CombinatorialMapB D V E F}
  {base : {b : F → D // ∀ f, M.face (b f) = f}}

/-- **The open polygon of a face is a plane chart.** -/
theorem isPlaneChart_cell (Δ : CellDecomposition σ M base) (f : F) :
    IsPlaneChart σ (Δ.cell f) openUnitSquare := by
  refine isPlaneChart_of_positive isOpen_openUnitSquare
    (((convex_Ioo (0 : ℝ) 1).linear_preimage Complex.reLm).inter
      ((convex_Ioo (0 : ℝ) 1).linear_preimage Complex.imLm))
    (Δ.cell_injOn f) ⟨?_, fun e he q hq => ?_⟩ (Δ.cell_positive f)
  · exact continuousOn_iff_continuous_domRestrict.1
      ((continuousOn_cell Δ f).mono openUnitSquare_subset)
  · let τ : openUnitSquare → unitSquare := fun p => ⟨p, openUnitSquare_subset p.2⟩
    refine PL.IsAffineSelectionAt.comp (κ := (Subtype.val : unitSquare → ℂ))
      ((Δ.isPLMap_cell f).2 e he (τ q) hq) ?_
      (continuous_subtype_val.subtype_mk fun p => openUnitSquare_subset p.2).continuousAt
    exact PL.isAffineSelectionAt_of_eventually_eq_affine (AffineMap.id ℝ ℂ)
      (Eventually.of_forall fun y => rfl)

/-- A polygon in cone coordinates, read in a chart, is near each point a selection among affine
maps. -/
theorem exists_cone_selection (Δ : CellDecomposition σ M base) (f : F) {q : ℂ}
    (hq : q ∈ openUnitSquare) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    {e : OpenPartialHomeomorph S ℂ} (he : e ∈ (PL.plGroupoid 𝓘(ℝ, ℂ)).maximalAtlas S) {z : ℂ}
    (hz : z ∈ coneTriangle) (hze : Δ.cell f (rimCone q a b z) ∈ e.source) :
    ∃ A : Finset (ℂ →ᵃ[ℝ] ℂ), ∀ᶠ z' in 𝓝[coneTriangle] z,
      Δ.cell f (rimCone q a b z') ∈ e.source ∧
        ∃ T ∈ A, e (Δ.cell f (rimCone q a b z')) = T z' := by
  classical
  obtain ⟨u, hu, B, hB⟩ :=
    (Δ.isPLMap_cell f).2 e he ⟨_, (rimCone_mem hq ha hab hb hz).1⟩ hze
  obtain ⟨B', -, hB'⟩ := exists_rimCone_selection hq hab
  rw [nhds_subtype_eq_comap, mem_comap] at hu
  obtain ⟨U, hU, hUu⟩ := hu
  have hc := (continuousOn_rimCone q a b) z hz
  have hc' : ContinuousWithinAt (fun z => Δ.cell f (rimCone q a b z)) coneTriangle z :=
    ((continuousOn_cell Δ f) _ (rimCone_mem hq ha hab hb hz).1).comp hc
      fun z' hz' => (rimCone_mem hq ha hab hb hz').1
  refine ⟨Finset.image₂ (fun b a => b.comp a) B B', ?_⟩
  filter_upwards [hc hU, hc' (e.open_source.mem_nhds hze), self_mem_nhdsWithin] with z' h1 h2 h3
  refine ⟨h2, ?_⟩
  obtain ⟨T, hT, hfT⟩ := hB ⟨_, (rimCone_mem hq ha hab hb h3).1⟩ (hUu h1)
  obtain ⟨T', hT', hfT'⟩ := hB' z' h3
  exact ⟨T.comp T', Finset.mem_image₂_of_mem hT hT', by
    rw [show e (Δ.cell f (rimCone q a b z')) = T (rimCone q a b z') from hfT, hfT']; rfl⟩

/-- A polygon in cone coordinates is positive above the interval. -/
theorem cone_positive (Δ : CellDecomposition σ M base) (f : F) {q : ℂ} (hq : q ∈ openUnitSquare)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) {z : ℂ} (hz : z ∈ coneTriangle)
    (hz0 : 0 < z.im) : σ.IsPositiveAt (fun z => Δ.cell f (rimCone q a b z)) z := by
  intro e he hze
  obtain ⟨A, hA, hsel⟩ := exists_rimCone_selection hq hab
  have hn : coneTriangle ∈ 𝓝 z :=
    mem_of_superset ((isOpen_edgeRhombus.inter (isOpen_lt continuous_const Complex.continuous_im)
      ).mem_nhds (show z ∈ edgeRhombus ∩ {w | 0 < w.im} from
        ⟨⟨by rw [abs_of_pos hz0]; exact hz.2.1, by rw [abs_of_pos hz0]; exact hz.2.2⟩, hz0⟩))
      fun w hw => mem_coneTriangle hw.1 hw.2.le
  have h : PL.IsSignedAffineSelectionAt (1 * 1) (id : ℂ → ℂ)
      ((e ∘ Δ.cell f) ∘ rimCone q a b) z :=
    PL.signedSelection_comp (𝓘(ℝ, ℂ))
      (Δ.cell_positive f _ ((rimCone_mem hq ha hab hb hz).2 hz0) e he hze)
      ⟨coneTriangle, hn, A, by simpa using hA, hsel⟩
      ((continuousOn_rimCone q a b).continuousAt hn)
  rwa [one_mul] at h

/-- The two cones of an edge in the polygons on its sides. -/
noncomputable def edgeMap (Δ : CellDecomposition σ M base) {f g : F}
    (j : Fin (_root_.StringNet.walk M (base.1 f)).length)
    (j' : Fin (_root_.StringNet.walk M (base.1 g)).length) (q q' : ℂ) (z : ℂ) : S :=
  if 0 ≤ z.im then
    Δ.cell f (rimCone q (j / (_root_.StringNet.walk M (base.1 f)).length)
      ((j + 1) / (_root_.StringNet.walk M (base.1 f)).length) z)
  else
    Δ.cell g (rimCone q' (j' / (_root_.StringNet.walk M (base.1 g)).length)
      ((j' + 1) / (_root_.StringNet.walk M (base.1 g)).length) (similarity (-1) 1 z))

/-- The times of a side form an interval of the rim. -/
theorem side_interval {n : ℕ} (j : Fin n) :
    (0 : ℝ) ≤ j / n ∧ (j : ℝ) / n < (j + 1) / n ∧ ((j : ℝ) + 1) / n ≤ 1 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Fin.pos j
  have : (j : ℝ) + 1 ≤ n := by exact_mod_cast j.2
  exact ⟨by positivity, div_lt_div_of_pos_right (by linarith) hn, (div_le_one hn).2 this⟩

/-- On the interval the cone of a side is the edge. -/
theorem cell_rimCone_real (Δ : CellDecomposition σ M base) {f : F}
    (j : Fin (_root_.StringNet.walk M (base.1 f)).length) {d : D}
    (hj : (_root_.StringNet.walk M (base.1 f)).get j = d) (q : ℂ) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    Δ.cell f (rimCone q (j / (_root_.StringNet.walk M (base.1 f)).length)
      ((j + 1) / (_root_.StringNet.walk M (base.1 f)).length) x) = Δ.arc d x := by
  have hn : ((_root_.StringNet.walk M (base.1 f)).length : ℝ) ≠ 0 := by
    exact_mod_cast (length_walk_pos (base := base) f).ne'
  rw [rimCone_real, ← hj, ← Δ.cell_rim f j x hx]
  congr 2
  field_simp
  ring

variable (Δ : CellDecomposition σ M base) {f g : F} {d : D}
  {j : Fin (_root_.StringNet.walk M (base.1 f)).length}
  (hj : (_root_.StringNet.walk M (base.1 f)).get j = d)
  {j' : Fin (_root_.StringNet.walk M (base.1 g)).length}
  (hj' : (_root_.StringNet.walk M (base.1 g)).get j' = M.flip d)
  {q q' : ℂ} (hq : q ∈ openUnitSquare) (hq' : q' ∈ openUnitSquare)

include hj in
/-- The diagonal of the rhombus is the open edge. -/
theorem edgeMap_real {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : edgeMap Δ j j' q q' x = Δ.arc d x := by
  rw [edgeMap, if_pos (by simp), cell_rimCone_real Δ j hj q hx]

include hj hj' in
/-- Both cones agree on the diagonal. -/
theorem edgeMap_of_im_nonpos {z : ℂ} (hz : z ∈ edgeRhombus) (h : z.im ≤ 0) :
    edgeMap Δ j j' q q' z = Δ.cell g (rimCone q'
      (j' / (_root_.StringNet.walk M (base.1 g)).length)
      ((j' + 1) / (_root_.StringNet.walk M (base.1 g)).length) (similarity (-1) 1 z)) := by
  rcases h.lt_or_eq with h | h
  · rw [edgeMap, if_neg h.not_ge]
  · have hx : z.re ∈ Icc (0 : ℝ) 1 := by
      obtain ⟨h1, h2⟩ := hz
      simp only [h, abs_zero] at h1 h2
      exact ⟨h1.le, by linarith⟩
    obtain ⟨x, rfl⟩ : ∃ x : ℝ, z = x := ⟨z.re, Complex.ext (by simp) (by simp [h])⟩
    rw [edgeMap_real Δ hj (by simpa using hx),
      show similarity (-1) 1 (x : ℂ) = ((1 - x : ℝ) : ℂ) by simp; ring,
      cell_rimCone_real Δ j' hj' q'
        ⟨by simp at hx; linarith [hx.2], by simp at hx; linarith [hx.1]⟩,
      Δ.arc_flip d (1 - x) ⟨by simp at hx; linarith [hx.2], by simp at hx; linarith [hx.1]⟩,
      sub_sub_cancel]

include hq in
/-- The upper half of the rhombus goes into the polygon on the left. -/
theorem edgeMap_mem_left {z : ℂ} (hz : z ∈ edgeRhombus) (h : 0 < z.im) :
    edgeMap Δ j j' q q' z ∈ Δ.cell f '' openUnitSquare := by
  obtain ⟨h1, h2, h3⟩ := side_interval j
  rw [edgeMap, if_pos h.le]
  exact mem_image_of_mem _ ((rimCone_mem hq h1 h2 h3 (mem_coneTriangle hz h.le)).2 h)

include hq' in
/-- The lower half of the rhombus goes into the polygon on the right. -/
theorem edgeMap_mem_right {z : ℂ} (hz : z ∈ edgeRhombus) (h : z.im < 0) :
    edgeMap Δ j j' q q' z ∈ Δ.cell g '' openUnitSquare := by
  obtain ⟨h1, h2, h3⟩ := side_interval j'
  rw [edgeMap, if_neg h.not_ge]
  exact mem_image_of_mem _
    ((rimCone_mem hq' h1 h2 h3 (similarity_mem_coneTriangle hz h.le)).2 (by simpa using h))

include hj hj' hq hq' in
/-- **The two cones of an edge make a plane chart**; the apices must agree when the two polygons
are one. -/
theorem isPlaneChart_edgeMap (hqq : f = g → q = q') :
    IsPlaneChart σ (edgeMap Δ j j' q q') edgeRhombus := by
  classical
  obtain ⟨a1, a2, a3⟩ := side_interval j
  obtain ⟨b1, b2, b3⟩ := side_interval j'
  set a := ((j : ℝ) / (_root_.StringNet.walk M (base.1 f)).length) with ha
  set b := (((j : ℝ) + 1) / (_root_.StringNet.walk M (base.1 f)).length) with hb
  set a' := ((j' : ℝ) / (_root_.StringNet.walk M (base.1 g)).length) with ha'
  set b' := (((j' : ℝ) + 1) / (_root_.StringNet.walk M (base.1 g)).length) with hb'
  have hR : ∀ z, similarity (-1) 1 z = 1 - z := fun z => by simp; ring
  have hup : ∀ z ∈ edgeRhombus, 0 ≤ z.im →
      edgeMap Δ j j' q q' z = Δ.cell f (rimCone q a b z) := fun z _ h => by
    rw [edgeMap, if_pos h]
  have hdown : ∀ z ∈ edgeRhombus, z.im ≤ 0 →
      edgeMap Δ j j' q q' z = Δ.cell g (rimCone q' a' b' (similarity (-1) 1 z)) :=
    fun z hz h => edgeMap_of_im_nonpos Δ hj hj' hz h
  -- an inner value is not a value on the diagonal
  have haxis : ∀ {z : ℂ}, z ∈ edgeRhombus → z.im = 0 →
      edgeMap Δ j j' q q' z ∈ range Δ.point ∪ ⋃ d, Δ.arc d '' Icc (0 : ℝ) 1 := by
    intro z hz h
    have hx : z.re ∈ Icc (0 : ℝ) 1 := by
      obtain ⟨h1, h2⟩ := hz
      simp only [h, abs_zero] at h1 h2
      exact ⟨h1.le, by linarith⟩
    rw [show z = (z.re : ℂ) from Complex.ext (by simp) (by simp [h]), edgeMap_real Δ hj hx]
    exact .inr (mem_iUnion.2 ⟨d, _, hx, rfl⟩)
  have hinj : InjOn (edgeMap Δ j j' q q') edgeRhombus := by
    intro z hz z' hz' he
    -- compare two points in given halves
    have hmix : ∀ {w w' : ℂ}, w ∈ edgeRhombus → w' ∈ edgeRhombus → 0 < w.im → w'.im < 0 →
        edgeMap Δ j j' q q' w ≠ edgeMap Δ j j' q q' w' := by
      intro w w' hw hw' h h' he
      rw [hup w hw h.le, hdown w' hw' h'.le] at he
      have c1 := rimCone_mem hq a1 a2 a3 (mem_coneTriangle hw h.le)
      have c2 := rimCone_mem hq' b1 b2 b3 (similarity_mem_coneTriangle hw' h'.le)
      have hfg : f = g := by
        by_contra hfg
        exact Δ.cell_disjoint f g hfg _ (c1.2 h) _ (c2.2 (by simpa using h')) he
      subst hfg
      obtain rfl := hqq rfl
      have heq := Δ.cell_injOn f (c1.2 h) (c2.2 (by simpa using h')) he
      obtain ⟨-, ht⟩ := rimCone_eq_rimCone hq a1 a2 a3 b1 b2 b3 (mem_coneTriangle hw h.le)
        (similarity_mem_coneTriangle hw' h'.le) heq
      have t1 := (cone_time_mem a1 a2 a3 (mem_coneTriangle hw h.le)).1
      have t2 := (cone_time_mem b1 b2 b3 (similarity_mem_coneTriangle hw' h'.le)).1
      have hjj : (j : ℕ) ≠ (j' : ℕ) := fun hjj => M.flip_ne d (by
        rw [← hj', ← hj, Fin.ext hjj])
      rw [ht] at t1
      have hn : (0 : ℝ) < (_root_.StringNet.walk M (base.1 f)).length := by
        exact_mod_cast length_walk_pos (base := base) f
      rcases lt_or_gt_of_ne hjj with hlt | hlt
      · have : b ≤ a' := div_le_div_of_nonneg_right (by exact_mod_cast hlt) hn.le
        linarith [t1.2, t2.1]
      · have : b' ≤ a := div_le_div_of_nonneg_right (by exact_mod_cast hlt) hn.le
        linarith [t1.1, t2.2]
    rcases lt_trichotomy z.im 0 with h | h | h <;> rcases lt_trichotomy z'.im 0 with h' | h' | h'
    · rw [hdown z hz h.le, hdown z' hz' h'.le] at he
      have := injOn_rimCone hq' b1 b2 b3 (similarity_mem_coneTriangle hz h.le)
        (similarity_mem_coneTriangle hz' h'.le)
        (Δ.cell_injOn g ((rimCone_mem hq' b1 b2 b3 (similarity_mem_coneTriangle hz h.le)).2
          (by simpa using h)) ((rimCone_mem hq' b1 b2 b3
            (similarity_mem_coneTriangle hz' h'.le)).2 (by simpa using h')) he)
      rw [hR, hR] at this
      exact sub_right_injective this
    · obtain ⟨w, hw, hwe⟩ := edgeMap_mem_right (f := f) (j := j) (q := q) Δ hq' hz h
      exact absurd (haxis hz' h') (by rw [← he, ← hwe]; exact Δ.cell_notMem g w hw)
    · exact absurd he.symm (hmix hz' hz h' h)
    · obtain ⟨w, hw, hwe⟩ := edgeMap_mem_right (f := f) (j := j) (q := q) Δ hq' hz' h'
      exact absurd (haxis hz h) (by rw [he, ← hwe]; exact Δ.cell_notMem g w hw)
    · have hre : ∀ {w : ℂ}, w ∈ edgeRhombus → w.im = 0 → w.re ∈ Ioo (0 : ℝ) 1 := fun hw h => by
        obtain ⟨h1, h2⟩ := hw
        simp only [h, abs_zero] at h1 h2
        exact ⟨h1, by linarith⟩
      have e1 : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [h])
      have e2 : z' = (z'.re : ℂ) := Complex.ext (by simp) (by simp [h'])
      rw [e1, e2, edgeMap_real Δ hj (Ioo_subset_Icc_self (hre hz h)),
        edgeMap_real Δ hj (Ioo_subset_Icc_self (hre hz' h'))] at he
      rw [e1, e2, Δ.arc_injOn d (hre hz h) (hre hz' h') he]
    · obtain ⟨w, hw, hwe⟩ := edgeMap_mem_left (g := g) (j' := j') (q' := q') Δ hq hz' h'
      exact absurd (haxis hz h) (by rw [he, ← hwe]; exact Δ.cell_notMem f w hw)
    · exact absurd he (hmix hz hz' h h')
    · obtain ⟨w, hw, hwe⟩ := edgeMap_mem_left (g := g) (j' := j') (q' := q') Δ hq hz h
      exact absurd (haxis hz' h') (by rw [← he, ← hwe]; exact Δ.cell_notMem f w hw)
    · rw [hup z hz h.le, hup z' hz' h'.le] at he
      exact injOn_rimCone hq a1 a2 a3 (mem_coneTriangle hz h.le) (mem_coneTriangle hz' h'.le)
        (Δ.cell_injOn f ((rimCone_mem hq a1 a2 a3 (mem_coneTriangle hz h.le)).2 h)
          ((rimCone_mem hq a1 a2 a3 (mem_coneTriangle hz' h'.le)).2 h') he)
  -- continuity and the selections on the two halves
  have hcont : ContinuousOn (edgeMap Δ j j' q q') edgeRhombus := by
    have hcl : closure {z : ℂ | 0 ≤ z.im} = {z | 0 ≤ z.im} :=
      (isClosed_le continuous_const Complex.continuous_im).closure_eq
    have hcl' : closure {z : ℂ | ¬0 ≤ z.im} ⊆ {z | z.im ≤ 0} :=
      closure_minimal (fun z hz => le_of_lt (not_le.1 (show ¬0 ≤ z.im from hz)))
        (isClosed_le Complex.continuous_im continuous_const)
    refine ContinuousOn.if (fun z hz => ?_) ?_ ?_
    · have h0 : z.im = 0 :=
        (frontier_le_subset_eq continuous_const Complex.continuous_im hz.2).symm
      exact (hup z hz.1 h0.ge).symm.trans (hdown z hz.1 h0.le)
    · refine (continuousOn_cell Δ f).comp ((continuousOn_rimCone q a b).mono fun z hz => ?_)
        fun z hz => (rimCone_mem hq a1 a2 a3 ?_).1
      all_goals
        rw [hcl] at hz
        exact mem_coneTriangle hz.1 hz.2
    · refine (continuousOn_cell Δ g).comp ((continuousOn_rimCone q' a' b').comp
        (AffineMap.continuous_of_finiteDimensional _).continuousOn fun z hz => ?_)
        fun z hz => (rimCone_mem hq' b1 b2 b3 ?_).1
      all_goals exact similarity_mem_coneTriangle hz.1 (hcl' hz.2)
  have hsel : ∀ e ∈ (PL.plGroupoid 𝓘(ℝ, ℂ)).maximalAtlas S, ∀ z ∈ edgeRhombus,
      edgeMap Δ j j' q q' z ∈ e.source → ∃ u, IsOpen u ∧ z ∈ u ∧ u ⊆ edgeRhombus ∧
        ∃ A : Finset (ℂ →ᵃ[ℝ] ℂ), ∀ z' ∈ u, edgeMap Δ j j' q q' z' ∈ e.source ∧
          ∃ T ∈ A, e (edgeMap Δ j j' q q' z') = T z' := by
    intro e he z hz hze
    have hsrc : ∀ᶠ z' in 𝓝 z, edgeMap Δ j j' q q' z' ∈ e.source :=
      (hcont.continuousAt (isOpen_edgeRhombus.mem_nhds hz)).eventually (e.open_source.mem_nhds hze)
    obtain ⟨A, hA⟩ : ∃ A : Finset (ℂ →ᵃ[ℝ] ℂ), ∀ᶠ z' in 𝓝 z, z' ∈ edgeRhombus → 0 ≤ z'.im →
        ∃ T ∈ A, e (edgeMap Δ j j' q q' z') = T z' := by
      by_cases h : 0 ≤ z.im
      · obtain ⟨A, hA⟩ := exists_cone_selection Δ f hq a1 a2 a3 he (mem_coneTriangle hz h)
          (hup z hz h ▸ hze)
        refine ⟨A, ?_⟩
        rw [eventually_nhdsWithin_iff] at hA
        filter_upwards [hA] with z' hz' h1 h2
        rw [hup z' h1 h2]
        exact (hz' (mem_coneTriangle h1 h2)).2
      · refine ⟨∅, ?_⟩
        filter_upwards [(isOpen_lt Complex.continuous_im continuous_const).mem_nhds
          (not_le.1 h : z.im < 0)] with z' hz' _ h2
        exact absurd h2 (not_le.2 hz')
    obtain ⟨A', hA'⟩ : ∃ A : Finset (ℂ →ᵃ[ℝ] ℂ), ∀ᶠ z' in 𝓝 z, z' ∈ edgeRhombus → z'.im ≤ 0 →
        ∃ T ∈ A, e (edgeMap Δ j j' q q' z') = T z' := by
      by_cases h : z.im ≤ 0
      · obtain ⟨A, hA⟩ := exists_cone_selection Δ g hq' b1 b2 b3 he
          (similarity_mem_coneTriangle hz h) (hdown z hz h ▸ hze)
        refine ⟨A.image fun T => T.comp (similarity (-1) 1), ?_⟩
        rw [eventually_nhdsWithin_iff] at hA
        filter_upwards [(AffineMap.continuous_of_finiteDimensional
          (similarity (-1) 1)).continuousAt.eventually hA] with z' hz' h1 h2
        obtain ⟨T, hT, hfT⟩ := (hz' (similarity_mem_coneTriangle h1 h2)).2
        exact ⟨_, Finset.mem_image_of_mem _ hT, by rw [hdown z' h1 h2, hfT]; rfl⟩
      · refine ⟨∅, ?_⟩
        filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds
          (not_le.1 h : 0 < z.im)] with z' hz' _ h2
        exact absurd h2 (not_le.2 hz')
    obtain ⟨u, hu, huo, hzu⟩ :=
      eventually_nhds_iff.1 (Eventually.and (p := (· ∈ edgeRhombus))
        (isOpen_edgeRhombus.mem_nhds hz) (hsrc.and (hA.and hA')))
    refine ⟨u, huo, hzu, fun z' hz' => (hu z' hz').1, A ∪ A', fun z' hz' => ?_⟩
    obtain ⟨h1, h2, h3, h4⟩ := hu z' hz'
    refine ⟨h2, ?_⟩
    rcases le_total 0 z'.im with h | h
    · obtain ⟨T, hT, hfT⟩ := h3 h1 h
      exact ⟨T, Finset.mem_union_left _ hT, hfT⟩
    · obtain ⟨T, hT, hfT⟩ := h4 h1 h
      exact ⟨T, Finset.mem_union_right _ hT, hfT⟩
  refine isPlaneChart_of_positive isOpen_edgeRhombus convex_edgeRhombus hinj
    ⟨continuousOn_iff_continuous_domRestrict.1 hcont, fun e he p hp => ?_⟩ fun z hz e he hze => ?_
  · obtain ⟨u, huo, hpu, -, A, hA⟩ := hsel e he p p.2 hp
    exact ⟨Subtype.val ⁻¹' u, continuous_subtype_val.continuousAt.preimage_mem_nhds
      (huo.mem_nhds hpu), A, fun y hy => (hA y hy).2⟩
  -- positivity: it holds off the diagonal, hence everywhere
  obtain ⟨u, huo, hzu, hus, A, hA⟩ := hsel e (σ.subset_maximalAtlas he) z hz hze
  refine ⟨u, huo.mem_nhds hzu, A.filter fun T => 0 < LinearMap.det T.linear,
    fun T hT => by simpa using (Finset.mem_filter.1 hT).2, fun z' hz' => ?_⟩
  have hW : IsOpen (u ∩ {w : ℂ | w.im ≠ 0}) :=
    huo.inter (isOpen_ne_fun Complex.continuous_im continuous_const)
  have hdense : u ⊆ closure (u ∩ {w : ℂ | w.im ≠ 0}) := by
    intro w hw
    refine huo.inter_closure ⟨hw, ?_⟩
    have : Dense {w : ℂ | w.im ≠ 0} :=
      (dense_compl_singleton (0 : ℝ)).preimage Complex.isOpenMap_im
    exact this w
  suffices hpos : ∀ w ∈ u ∩ {w : ℂ | w.im ≠ 0},
      PL.IsSignedAffineSelectionAt 1 (id : ℂ → ℂ) (e ∘ edgeMap Δ j j' q q') w by
    obtain ⟨T, hT, hdet, hfT⟩ := exists_pos_selection hW inter_subset_left hdense
      (e.continuousOn.comp (hcont.mono hus) fun w hw => (hA w hw).1) (A := A)
      (fun w hw => (hA w hw).2)
      hpos hz'
    exact ⟨T, Finset.mem_filter.2 ⟨hT, hdet⟩, hfT⟩
  intro w hw
  rcases lt_or_gt_of_ne (show w.im ≠ 0 from hw.2) with h | h
  · have hev : e ∘ edgeMap Δ j j' q q' =ᶠ[𝓝 w]
        (e ∘ fun z => Δ.cell g (rimCone q' a' b' z)) ∘ similarity (-1) 1 := by
      filter_upwards [isOpen_edgeRhombus.mem_nhds (hus hw.1),
        (isOpen_lt Complex.continuous_im continuous_const).mem_nhds h] with x hx hx'
      simp only [Function.comp_apply]
      rw [hdown x hx (le_of_lt hx')]
    refine PL.signedSelection_congr (𝓘(ℝ, ℂ)) ?_ hev
    have hsig : PL.IsSignedAffineSelectionAt (1 * 1) (id : ℂ → ℂ)
        ((e ∘ fun z => Δ.cell g (rimCone q' a' b' z)) ∘ similarity (-1) 1) w :=
      PL.signedSelection_comp (𝓘(ℝ, ℂ))
        (cone_positive Δ g hq' b1 b2 b3 (similarity_mem_coneTriangle (hus hw.1) h.le)
          (by simpa using h) e he (show Δ.cell g _ ∈ e.source by
            rw [← hdown w (hus hw.1) h.le]; exact (hA w hw.1).1))
        ⟨univ, univ_mem, {similarity (-1) 1}, fun T hT => by
          rw [Finset.mem_singleton] at hT
          subst hT
          simpa using det_similarity_linear_pos (by norm_num : (-1 : ℂ) ≠ 0) 1,
          fun y _ => ⟨_, Finset.mem_singleton_self _, rfl⟩⟩
        (AffineMap.continuous_of_finiteDimensional _).continuousAt
    rwa [one_mul] at hsig
  · have hev : e ∘ edgeMap Δ j j' q q' =ᶠ[𝓝 w] e ∘ fun z => Δ.cell f (rimCone q a b z) := by
      filter_upwards [isOpen_edgeRhombus.mem_nhds (hus hw.1),
        (isOpen_lt continuous_const Complex.continuous_im).mem_nhds h] with x hx hx'
      simp only [Function.comp_apply]
      rw [hup x hx (le_of_lt hx')]
    exact PL.signedSelection_congr (𝓘(ℝ, ℂ))
      (cone_positive Δ f hq a1 a2 a3 (mem_coneTriangle (hus hw.1) h.le) h e he
        (show Δ.cell f _ ∈ e.source by rw [← hup w (hus hw.1) h.le]; exact (hA w hw.1).1)) hev

end BordismPresentation.StringNets
