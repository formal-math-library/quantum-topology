/-
The compact surface with boundary on which a bordered Heegaard diagram is drawn.
-/
import Canon.FloerAnalysis.Domain.Witnesses.HalfDisc
import Canon.Lemmas.BorderedFloer.DiagramExistence.CrossingCharts
import Canon.Lemmas.FloerTheory.BorderedNice.EulerMeasure
import Canon.Lemmas.FloerAnalysis.ISO.CrossingSides
import Canon.Lemmas.TopManifold.BoundaryCharts

/-!
# The compact surface of a bordered diagram

A bordered diagram with a complex structure is drawn on the closed surface got by filling in the
puncture.  Without an open disc about the puncture this is the compact surface with one boundary
circle, on which the arcs end.  Pushing the disc away from the puncture shows that the two surfaces
have the same regions, up to homotopy.

## Main results

* `FloerAnalysis.CompactSurface.bijOn_regions`,
  `FloerAnalysis.CompactSurface.eulerCharacteristic_preimage`: the regions and their Euler
  characteristics.
* `FloerAnalysis.CompactSurface.crossingEquiv`, `FloerAnalysis.CompactSurface.endEquiv`: the
  crossings, and those with the boundary.
* `FloerAnalysis.CompactSurface.exists_endChart`: the chart at the end of an arc.
-/

open Set Metric Topology BorderedFloer BorderedFloer.DomainFiniteness

noncomputable section

namespace FloerAnalysis.CompactSurface

variable {k : ℕ} {Z : PointedMatchedCircle k} (H : AnalyticBorderedDiagram Z)

/-- The compact surface with one boundary circle: the filled surface without the open disc of
radius one half in the chart at the puncture. -/
def surface : Set H.Surface :=
  {x | x ∈ H.endChart.source → 1 / 2 ≤ ‖H.endChart x‖}

section Push

/-- The factor by which the point `z` of the disc is pushed away from the centre at the time `t`. -/
def factor (t : ℝ) (z : ℂ) : ℝ := 1 - t + t * max 1 (2 * ‖z‖)⁻¹

/-- The push does not move the points far from the centre. -/
theorem factor_of_le (t : ℝ) {z : ℂ} (hz : 1 / 2 ≤ ‖z‖) : factor t z = 1 := by
  rw [factor, max_eq_left (inv_le_one_of_one_le₀ (by linarith))]
  ring

/-- The push goes outwards and stays in the disc. -/
theorem factor_spec {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {z : ℂ} (hz : z ≠ 0) (hz1 : ‖z‖ < 1) :
    0 < factor t z ∧ ‖(factor t z : ℂ) * z‖ < 1 := by
  have h0 : 0 < ‖z‖ := norm_pos_iff.2 hz
  have h1 : 1 ≤ factor t z := by
    have := mul_le_mul_of_nonneg_left (le_max_left 1 (2 * ‖z‖)⁻¹) ht.1
    rw [factor]; linarith
  refine ⟨one_pos.trans_le h1, ?_⟩
  rcases le_or_gt (1 / 2) ‖z‖ with h | h
  · simpa [factor_of_le t h] using hz1
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans h1), factor,
      max_eq_right ((one_le_inv₀ (by positivity)).2 (by linarith))]
    have : (2 * ‖z‖)⁻¹ * ‖z‖ = 1 / 2 := by field_simp
    nlinarith [ht.1, ht.2]

/-- At the time one no point is left near the centre. -/
theorem le_norm_factor {z : ℂ} (hz : z ≠ 0) : 1 / 2 ≤ ‖(factor 1 z : ℂ) * z‖ := by
  have h0 : 0 < ‖z‖ := norm_pos_iff.2 hz
  have h1 : factor 1 z = max 1 (2 * ‖z‖)⁻¹ := by rw [factor]; ring
  have h2 : (0 : ℝ) ≤ max 1 (2 * ‖z‖)⁻¹ := zero_le_one.trans (le_max_left _ _)
  rw [h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg h2]
  calc (1 / 2 : ℝ) = (2 * ‖z‖)⁻¹ * ‖z‖ := by field_simp
    _ ≤ max 1 (2 * ‖z‖)⁻¹ * ‖z‖ := by gcongr; exact le_max_right _ _

open Classical in
/-- The push of the filled surface away from the puncture. -/
def push (t : ℝ) (x : H.Surface) : H.Surface :=
  if x ∈ H.endChart.source then H.endChart.symm (factor t (H.endChart x) * H.endChart x) else x

variable {H}

/-- The coordinate of a point of the chart other than the puncture. -/
theorem endChart_ne_zero {x : H.Surface} (hx : x ∈ H.endChart.source) (hne : x ≠ H.puncture) :
    H.endChart x ≠ 0 ∧ ‖H.endChart x‖ < 1 := by
  obtain ⟨hp, h0, ht, -⟩ := H.endChart_spec
  exact ⟨fun h => hne (H.endChart.injOn hx hp (h.trans h0.symm)),
    by simpa [ht] using H.endChart.map_source hx⟩

/-- The push does not move the points of the compact surface. -/
theorem push_of_mem (t : ℝ) {x : H.Surface} (hx : x ∈ surface H) : push H t x = x := by
  by_cases h : x ∈ H.endChart.source
  · rw [push, if_pos h, factor_of_le t (hx h), Complex.ofReal_one, one_mul, H.endChart.left_inv h]
  · rw [push, if_neg h]

/-- At the time zero nothing is moved. -/
theorem push_zero (x : H.Surface) : push H 0 x = x := by
  by_cases h : x ∈ H.endChart.source
  · rw [push, if_pos h, factor]
    simp [H.endChart.left_inv h]
  · rw [push, if_neg h]

/-- At the time one all points but the puncture are in the compact surface. -/
theorem push_one_mem {x : H.Surface} (hx : x ≠ H.puncture) : push H 1 x ∈ surface H := by
  by_cases h : x ∈ H.endChart.source
  · obtain ⟨h0, h1⟩ := endChart_ne_zero h hx
    have hb := (factor_spec (t := 1) (by simp) h0 h1).2
    rw [push, if_pos h]
    intro _
    rw [H.endChart.right_inv (by rw [H.endChart_spec.2.2.1]; simpa using hb)]
    exact le_norm_factor h0
  · rw [push, if_neg h]
    exact fun h' => absurd h' h

/-- The push keeps the curves and their complement. -/
theorem push_mem_curves_iff {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {x : H.Surface}
    (hx : x ≠ H.puncture) :
    push H t x ∈ H.alphaSet ∪ H.betaSet ↔ x ∈ H.alphaSet ∪ H.betaSet := by
  by_cases h : x ∈ H.endChart.source
  · obtain ⟨h0, h1⟩ := endChart_ne_zero h hx
    obtain ⟨hc, hb⟩ := factor_spec ht h0 h1
    have hc' : (factor t (H.endChart x) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc.ne'
    rw [push, if_pos h, symm_mem_curves_iff H (by simpa using hb) (mul_ne_zero hc' h0)]
    conv_rhs => rw [← H.endChart.left_inv h]
    rw [symm_mem_curves_iff H (by simpa using h1) h0]
    refine exists_congr fun q => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le, Complex.ofReal_mul, mul_assoc]
    exact mul_right_inj' hc'
  · rw [push, if_neg h]

/-- The points far from the puncture form an open set, which the compact surface contains. -/
theorem isOpen_far :
    IsOpen (H.endChart.symm '' closedBall 0 (1 / 2))ᶜ := by
  have : IsCompact (H.endChart.symm '' closedBall (0 : ℂ) (1 / 2)) :=
    (isCompact_closedBall 0 (1 / 2)).image_of_continuousOn
      (H.endChart.continuousOn_symm.mono (by
        rw [H.endChart_spec.2.2.1]; exact closedBall_subset_ball (by norm_num)))
  exact this.isClosed.isOpen_compl

/-- A point far from the puncture has a large coordinate. -/
theorem lt_norm_of_far {x : H.Surface} (hx : x ∉ H.endChart.symm '' closedBall 0 (1 / 2))
    (h : x ∈ H.endChart.source) : 1 / 2 < ‖H.endChart x‖ := by
  by_contra! h'
  exact hx ⟨H.endChart x, by simpa using h', H.endChart.left_inv h⟩

/-- The push is continuous off the puncture. -/
theorem continuousOn_push :
    ContinuousOn (fun q : ℝ × H.Surface => push H q.1 q.2) (Icc 0 1 ×ˢ {H.puncture}ᶜ) := by
  refine continuousOn_of_locally_continuousOn fun ⟨t, x⟩ _ => ?_
  by_cases h : x ∈ H.endChart.source
  · refine ⟨univ ×ˢ H.endChart.source, isOpen_univ.prod H.endChart.open_source, ⟨trivial, h⟩, ?_⟩
    have he : ContinuousOn (fun q : ℝ × H.Surface => H.endChart q.2)
        (Icc 0 1 ×ˢ {H.puncture}ᶜ ∩ univ ×ˢ H.endChart.source) :=
      H.endChart.continuousOn.comp continuousOn_snd fun q hq => hq.2.2
    refine (H.endChart.continuousOn_symm.comp (f := fun q : ℝ × H.Surface =>
      (factor q.1 (H.endChart q.2) : ℂ) * H.endChart q.2) ?_ fun q hq => ?_).congr
        fun q hq => if_pos hq.2.2
    · refine ContinuousOn.mul (Complex.continuous_ofReal.comp_continuousOn ?_) he
      refine (continuousOn_const.sub continuousOn_fst).add (continuousOn_fst.mul
        ((continuous_const.max continuous_id).comp_continuousOn
          ((continuousOn_const.mul he.norm).inv₀ fun q hq => ?_)))
      exact mul_ne_zero two_ne_zero (norm_ne_zero_iff.2 (endChart_ne_zero hq.2.2 hq.1.2).1)
    · obtain ⟨h0, h1⟩ := endChart_ne_zero hq.2.2 hq.1.2
      rw [H.endChart_spec.2.2.1]
      simpa using (factor_spec hq.1.1 h0 h1).2
  · refine ⟨univ ×ˢ (H.endChart.symm '' closedBall 0 (1 / 2))ᶜ, isOpen_univ.prod isOpen_far,
      ⟨trivial, ?_⟩, continuousOn_snd.congr fun q hq => push_of_mem _ fun h' =>
        (lt_norm_of_far hq.2.2 h').le⟩
    rintro ⟨z, hz, rfl⟩
    exact h (H.endChart.map_target (by
      rw [H.endChart_spec.2.2.1]; exact closedBall_subset_ball (by norm_num) hz))

end Push

section Regions

variable {H}

/-- A point off the curves is not the puncture. -/
theorem ne_puncture {x : H.Surface} (hx : x ∉ H.alphaSet ∪ H.betaSet) : x ≠ H.puncture :=
  fun h => hx (Or.inl (Or.inl (Or.inl h)))

/-- The push keeps the regions. -/
theorem push_mem_component {x y : H.Surface}
    (hy : y ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ x) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    push H t y ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ x := by
  have hyU := connectedComponentIn_subset _ _ hy
  have hpath : IsPreconnected ((fun s => push H s y) '' Icc (0 : ℝ) 1) :=
    isPreconnected_Icc.image _ (continuousOn_push.comp (continuousOn_id.prodMk continuousOn_const)
      fun s hs => ⟨hs, ne_puncture hyU⟩)
  rw [connectedComponentIn_eq hy]
  refine hpath.subset_connectedComponentIn ⟨0, by simp, push_zero y⟩ ?_ ⟨t, ht, rfl⟩
  rintro _ ⟨s, hs, rfl⟩
  exact fun h => hyU ((push_mem_curves_iff hs (ne_puncture hyU)).1 h)

/-- **The regions of the compact surface** are the parts in it of the regions of the filled
surface. -/
theorem connectedComponentIn_preimage {y : surface H}
    (hy : (y : H.Surface) ∉ H.alphaSet ∪ H.betaSet) :
    connectedComponentIn ((↑) ⁻¹' (H.alphaSet ∪ H.betaSet) : Set (surface H))ᶜ y =
      (↑) ⁻¹' connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ (y : H.Surface) := by
  have hy' : y ∈ ((↑) ⁻¹' (H.alphaSet ∪ H.betaSet) : Set (surface H))ᶜ := hy
  have hyC : (y : H.Surface) ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ (y : H.Surface) :=
    mem_connectedComponentIn hy
  refine Subset.antisymm (fun z hz => ?_) ?_
  · refine (isPreconnected_connectedComponentIn.image _
      continuous_subtype_val.continuousOn).subset_connectedComponentIn
      ⟨y, mem_connectedComponentIn hy', rfl⟩ ?_ ⟨z, hz, rfl⟩
    rintro _ ⟨w, hw, rfl⟩ h
    exact connectedComponentIn_subset _ _ hw h
  · refine IsPreconnected.subset_connectedComponentIn (IsInducing.subtypeVal.isPreconnected_image.1
      ?_) hyC fun z hz => (connectedComponentIn_subset _ _ hz : (z : H.Surface) ∈ _)
    have himg : Subtype.val '' ((↑) ⁻¹' connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ
        (y : H.Surface) : Set (surface H)) =
          push H 1 '' connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ (y : H.Surface) := by
      ext x
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨z, hz, push_of_mem 1 z.2⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨⟨_, push_one_mem (ne_puncture (connectedComponentIn_subset _ _ hz))⟩,
          push_mem_component hz (by simp), rfl⟩
    rw [himg]
    exact isPreconnected_connectedComponentIn.image _ (continuousOn_push.comp
      (continuousOn_const.prodMk continuousOn_id)
      fun z hz => ⟨by simp, ne_puncture (connectedComponentIn_subset _ _ hz)⟩)

/-- **Euler characteristics.**  A region of the filled surface is homotopy equivalent to its part in
the compact surface. -/
theorem eulerCharacteristic_preimage (x : H.Surface) :
    AlgebraicTopology.eulerCharacteristic
        ↥((↑) ⁻¹' connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ x : Set (surface H)) =
      AlgebraicTopology.eulerCharacteristic
        ↥(connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ x) := by
  set C := connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ x
  have hne : ∀ y ∈ C, y ≠ H.puncture := fun y hy => ne_puncture (connectedComponentIn_subset _ _ hy)
  have hcont : Continuous fun q : unitInterval × C => push H q.1 q.2 :=
    continuousOn_push.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)) fun q => ⟨q.1.2, hne _ q.2.2⟩
  have hone : Continuous fun y : C => push H 1 y :=
    hcont.comp (f := fun y : C => ((1 : unitInterval), y)) (by fun_prop)
  let inc : C(((↑) ⁻¹' C : Set (surface H)), C) :=
    ⟨fun y => ⟨y.1, y.2⟩, by fun_prop⟩
  let ret : C(C, ((↑) ⁻¹' C : Set (surface H))) :=
    ⟨fun y => ⟨⟨push H 1 y, push_one_mem (hne y y.2)⟩, push_mem_component y.2 (by simp)⟩,
      (hone.subtype_mk _).subtype_mk _⟩
  refine AlgebraicTopology.eulerCharacteristic_eq_of_homotopyEquiv ⟨inc, ret, ?_, ?_⟩
  · convert ContinuousMap.Homotopic.refl _
    ext y
    exact (push_of_mem 1 y.1.2).symm
  · exact ContinuousMap.Homotopic.symm
      ⟨⟨⟨fun q => ⟨push H q.1 q.2, push_mem_component q.2.2 q.1.2⟩, hcont.subtype_mk _⟩,
        fun y => Subtype.ext (push_zero _), fun y => rfl⟩⟩

end Regions

section FarFromPuncture

variable {H}

/-- The points far from the puncture lie in the compact surface. -/
theorem mem_surface_of_far {x : H.Surface}
    (hx : x ∈ (H.endChart.symm '' closedBall 0 (1 / 2))ᶜ) : x ∈ surface H :=
  fun h => (lt_norm_of_far hx h).le

open Classical in
/-- The inclusion of the compact surface, with its inverse over the points far from the
puncture. -/
def inclusion (p : surface H) : OpenPartialHomeomorph (surface H) H.Surface where
  toFun := (↑)
  invFun x := if hx : x ∈ surface H then ⟨x, hx⟩ else p
  source := (↑) ⁻¹' (H.endChart.symm '' closedBall 0 (1 / 2))ᶜ
  target := (H.endChart.symm '' closedBall 0 (1 / 2))ᶜ
  map_source' _ hx := hx
  map_target' x hx := by
    rw [mem_preimage, dif_pos (mem_surface_of_far hx)]
    exact hx
  left_inv' x _ := dif_pos x.2
  right_inv' x hx := by rw [dif_pos (mem_surface_of_far hx)]
  open_source := isOpen_far.preimage continuous_subtype_val
  open_target := isOpen_far
  continuousOn_toFun := continuous_subtype_val.continuousOn
  continuousOn_invFun := IsInducing.subtypeVal.continuousOn_iff.2 (continuousOn_id.congr fun x hx =>
    by rw [Function.comp_apply, dif_pos (mem_surface_of_far hx), id])

/-- The boundary of the compact surface lies on the circle of radius one half about the
puncture. -/
theorem exists_eq_of_mem_boundary {p : surface H} (hp : p ∈ TopManifold.boundary 2 (surface H)) :
    ∃ z : ℂ, ‖z‖ = 1 / 2 ∧ (p : H.Surface) = H.endChart.symm z := by
  by_contra! hcon
  have hfar : (p : H.Surface) ∈ (H.endChart.symm '' closedBall 0 (1 / 2))ᶜ := by
    rintro ⟨z, hz, hzp⟩
    have hz1 : z ∈ H.endChart.target := by
      rw [H.endChart_spec.2.2.1]; exact closedBall_subset_ball (by norm_num) hz
    have h := p.2 (hzp ▸ H.endChart.map_target hz1)
    rw [← hzp, H.endChart.right_inv hz1] at h
    exact hcon z (le_antisymm (by simpa using hz) h) hzp.symm
  refine TopManifold.notMem_boundary_of_mem_source (((inclusion p).trans
    (chartAt ℂ (p : H.Surface))).transHomeomorph
      Complex.orthonormalBasisOneI.repr.toHomeomorph) ?_ hp
  exact ⟨hfar, mem_chart_source ℂ _⟩

/-- A crossing chart of the filled surface gives one of the compact surface, with the same
quarters. -/
theorem exists_isCrossingChart_preimage {p : surface H}
    {c : OpenPartialHomeomorph (univ : Set H.Surface) ℂ}
    (hc : Manifold3.IsCrossingChart univ H.alphaSet H.betaSet p c) :
    ∃ c' : OpenPartialHomeomorph (univ : Set (surface H)) ℂ,
      Manifold3.IsCrossingChart univ ((↑) ⁻¹' H.alphaSet) ((↑) ⁻¹' H.betaSet) p c' ∧
        ∀ j, ((quadrantPoint c' j : surface H) : H.Surface) ∈ HeegaardFloer.cornerSet c j := by
  have hfar : (H.endChart.symm '' closedBall 0 (1 / 2))ᶜ ∈ 𝓝 (p : H.Surface) := by
    refine isOpen_far.mem_nhds ?_
    rintro ⟨z, hz, hzp⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 hc.mem_upper
    refine disjoint_left.1 (H.circle_spec.1 j).2 hj (hzp ▸ H.endChart.map_target ?_)
    rw [H.endChart_spec.2.2.1]; exact closedBall_subset_ball (by norm_num) hz
  obtain ⟨r, hr0, hr1, hr⟩ := Isotopy.exists_ball_subset hc hfar
  have hr0' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr0.ne'
  have hball : ∀ {z : ℂ}, z ∈ ball (0 : ℂ) 1 ↔ r * z ∈ ball (0 : ℂ) r := fun {z} => by
    rw [mem_ball_zero_iff, mem_ball_zero_iff, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hr0.le, mul_lt_iff_lt_one_right hr0]
  let s : ℂ ≃ₜ ℂ := (Homeomorph.mulLeft₀ (r : ℂ) hr0').symm
  let c' : OpenPartialHomeomorph (univ : Set (surface H)) ℂ :=
    ((Homeomorph.Set.univ (surface H)).toOpenPartialHomeomorph.trans ((inclusion p).trans
      ((Homeomorph.Set.univ H.Surface).symm.toOpenPartialHomeomorph.trans
        (c.trans (OpenPartialHomeomorph.ofSet (ball 0 r) isOpen_ball))))).transHomeomorph s
  have hval : ∀ z ∈ ball (0 : ℂ) 1, (((c'.symm z : (univ : Set (surface H))) : surface H) :
      H.Surface) = Isotopy.chartPoint c (r * z) := fun z hz =>
    congrArg Subtype.val (dif_pos (mem_surface_of_far (hr (hball.1 hz))))
  have hsub : ball (0 : ℂ) r ⊆ ball 0 1 := ball_subset_ball hr1
  refine ⟨c', ⟨?_, Subtype.ext ?_, fun z hz => ?_⟩, fun j => ?_⟩
  · ext z
    rw [hball]
    exact ⟨fun h => h.1.1.1.1, fun h => ⟨⟨⟨⟨h, hc.1.symm ▸ hsub h⟩, trivial⟩, hr h⟩, trivial⟩⟩
  · rw [hval 0 (by simp), mul_zero]
    exact hc.2.1
  · rw [mem_preimage, mem_preimage, hval z hz]
    have h := hc.2.2 _ (hsub (hball.1 hz))
    exact ⟨h.1.trans (by simp [hr0.ne']), h.2.trans (by simp [hr0.ne'])⟩
  · have hj := CornerChart.middle_mem_sector j
    rw [quadrantPoint, hval _ (Manifold3.sector_subset_ball j hj)]
    exact ⟨_, Manifold3.smul_mem_sector hj hr0 hr1, rfl⟩

end FarFromPuncture

section Ends

variable {H} {θ ε : ℝ}

variable (H) in
/-- The coordinates of a point near the end at the angle `θ` of an arc: the distance from the
boundary circle and the angle from the arc, rescaled. -/
def endCoord (θ ε : ℝ) (x : surface H) : EuclideanHalfSpace 2 :=
  ⟨!₂[max 0 (2 * ‖H.endChart x‖ - 1),
    Complex.arg (H.endChart x * Complex.exp (-(θ * Complex.I))) / ε], by simp⟩

/-- The complex coordinate of the point with given coordinates near the end of an arc. -/
def endPolar (θ ε : ℝ) (v : EuclideanHalfSpace 2) : ℂ :=
  ((1 + v.val 0) / 2 : ℝ) * Complex.exp ((θ + ε * v.val 1 : ℝ) * Complex.I)

/-- The complex coordinate lies in the annulus between the circle of radius one half and the unit
circle. -/
theorem norm_endPolar {v : EuclideanHalfSpace 2} (hv : ‖v.val‖ < 1) :
    ‖endPolar θ ε v‖ = (1 + v.val 0) / 2 ∧ endPolar θ ε v ∈ ball (0 : ℂ) 1 ∧
      1 / 2 ≤ ‖endPolar θ ε v‖ := by
  have h0 := (abs_lt.1 ((PiLp.norm_apply_le v.val 0).trans_lt hv)).2
  have h1 : ‖endPolar θ ε v‖ = (1 + v.val 0) / 2 := by
    rw [endPolar, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by linarith [v.2])]
  exact ⟨h1, mem_ball_zero_iff.2 (by rw [h1]; linarith), by rw [h1]; linarith [v.2]⟩

/-- The point with given coordinates near the end of an arc. -/
theorem endChart_endPolar {v : EuclideanHalfSpace 2} (hv : ‖v.val‖ < 1) :
    H.endChart (H.endChart.symm (endPolar θ ε v)) = endPolar θ ε v ∧
      H.endChart.symm (endPolar θ ε v) ∈ H.endChart.source ∧
        H.endChart.symm (endPolar θ ε v) ∈ surface H := by
  have h : endPolar θ ε v ∈ H.endChart.target := H.endChart_spec.2.2.1 ▸ (norm_endPolar hv).2.1
  refine ⟨H.endChart.right_inv h, H.endChart.map_target h, fun _ => ?_⟩
  rw [H.endChart.right_inv h]
  exact (norm_endPolar hv).2.2

/-- The angle of the point with given coordinates, measured from the arc. -/
theorem arg_endPolar (hε : 0 < ε) (hπ : ε ≤ Real.pi) {v : EuclideanHalfSpace 2} (hv : ‖v.val‖ < 1) :
    endPolar θ ε v * Complex.exp (-(θ * Complex.I)) =
        ((1 + v.val 0) / 2 : ℝ) * Complex.exp ((ε * v.val 1 : ℝ) * Complex.I) ∧
      Complex.arg (endPolar θ ε v * Complex.exp (-(θ * Complex.I))) = ε * v.val 1 := by
  have h1 : endPolar θ ε v * Complex.exp (-(θ * Complex.I)) =
      ((1 + v.val 0) / 2 : ℝ) * Complex.exp ((ε * v.val 1 : ℝ) * Complex.I) := by
    rw [endPolar, mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hv1 := abs_lt.1 ((PiLp.norm_apply_le v.val 1).trans_lt hv)
  refine ⟨h1, ?_⟩
  rw [h1, Complex.arg_real_mul _ (by linarith [v.2]), Complex.arg_exp_mul_I, toIocMod_eq_self]
  constructor <;> nlinarith [hv1.1, hv1.2, mul_pos hε (sub_pos.2 hv1.2)]

/-- The angle from the arc lies strictly between `-π` and `π`. -/
theorem endPolar_mem_slitPlane (hε : 0 < ε) (hπ : ε ≤ Real.pi) {v : EuclideanHalfSpace 2}
    (hv : ‖v.val‖ < 1) :
    endPolar θ ε v * Complex.exp (-(θ * Complex.I)) ∈ Complex.slitPlane := by
  have hv1 := abs_lt.1 ((PiLp.norm_apply_le v.val 1).trans_lt hv)
  have h := norm_pos_iff.1 ((by norm_num : (0 : ℝ) < 1 / 2).trans_le (norm_endPolar (θ := θ)
    (ε := ε) hv).2.2)
  refine Complex.mem_slitPlane_iff_arg.2 ⟨?_, mul_ne_zero h (Complex.exp_ne_zero _)⟩
  rw [(arg_endPolar hε hπ hv).2]
  nlinarith [hv1.2, mul_pos hε (sub_pos.2 hv1.2)]

/-- The point with given coordinates has these coordinates. -/
theorem endCoord_endPolar (hε : 0 < ε) (hπ : ε ≤ Real.pi) {v : EuclideanHalfSpace 2}
    (hv : ‖v.val‖ < 1) :
    endCoord H θ ε ⟨H.endChart.symm (endPolar θ ε v), (endChart_endPolar hv).2.2⟩ = v := by
  refine Subtype.ext (PiLp.ext fun i => ?_)
  fin_cases i
  · change max 0 (2 * ‖H.endChart (H.endChart.symm (endPolar θ ε v))‖ - 1) = v.val 0
    rw [(endChart_endPolar hv).1, (norm_endPolar hv).1, max_eq_right] <;> linarith [v.2]
  · change Complex.arg (H.endChart (H.endChart.symm (endPolar θ ε v)) * _) / ε = v.val 1
    rw [(endChart_endPolar hv).1, (arg_endPolar hε hπ hv).2, mul_div_cancel_left₀ _ hε.ne']

/-- A point of the chart is determined by its coordinates. -/
theorem endPolar_endCoord (hε : 0 < ε) {x : surface H} (hx : (x : H.Surface) ∈ H.endChart.source) :
    endPolar θ ε (endCoord H θ ε x) = H.endChart x := by
  have h0 : (endCoord H θ ε x).val 0 = 2 * ‖H.endChart x‖ - 1 :=
    max_eq_right (by linarith [x.2 hx])
  have h1 : ε * (endCoord H θ ε x).val 1 =
      Complex.arg (H.endChart x * Complex.exp (-(θ * Complex.I))) := mul_div_cancel₀ _ hε.ne'
  have h2 : ‖Complex.exp (-(θ * Complex.I))‖ = 1 := by
    rw [← neg_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]
  have h := Complex.norm_mul_exp_arg_mul_I (H.endChart x * Complex.exp (-(θ * Complex.I)))
  rw [norm_mul, h2, mul_one] at h
  rw [endPolar, h0, h1, Complex.ofReal_add, add_mul, Complex.exp_add, mul_left_comm,
    show (1 + (2 * ‖H.endChart x‖ - 1)) / 2 = ‖H.endChart x‖ by ring, h, mul_left_comm,
    ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]

/-- The coordinates are continuous where they are used. -/
theorem continuousOn_endCoord : ContinuousOn (endCoord H θ ε)
    {x | (x : H.Surface) ∈ H.endChart.source ∧
      H.endChart x * Complex.exp (-(θ * Complex.I)) ∈ Complex.slitPlane} := by
  have he : ContinuousOn (fun x : surface H => H.endChart x)
      {x | (x : H.Surface) ∈ H.endChart.source ∧
        H.endChart x * Complex.exp (-(θ * Complex.I)) ∈ Complex.slitPlane} :=
    H.endChart.continuousOn.comp continuous_subtype_val.continuousOn fun x hx => hx.1
  refine IsInducing.subtypeVal.continuousOn_iff.2 ?_
  refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => ?_)
  fin_cases i
  · exact (continuous_const.max continuous_id).comp_continuousOn
      ((continuousOn_const.mul he.norm).sub continuousOn_const)
  · exact ContinuousOn.div_const (fun x hx =>
      (Complex.continuousAt_arg hx.2).comp_continuousWithinAt
        ((he x hx).mul continuousWithinAt_const)) ε

variable (θ) in
open Classical in
/-- The chart of the compact surface onto the half disc at the end of an arc. -/
def endChart (hε : 0 < ε) (hπ : ε ≤ Real.pi) (p : surface H) :
    OpenPartialHomeomorph (surface H) (EuclideanHalfSpace 2) where
  toFun := endCoord H θ ε
  invFun v := if hv : ‖v.val‖ < 1 then
    ⟨H.endChart.symm (endPolar θ ε v), (endChart_endPolar hv).2.2⟩ else p
  source := {x | (x : H.Surface) ∈ H.endChart.source ∧
    H.endChart x * Complex.exp (-(θ * Complex.I)) ∈ Complex.slitPlane} ∩
      endCoord H θ ε ⁻¹' {v | ‖v.val‖ < 1}
  target := {v | ‖v.val‖ < 1}
  map_source' _ hx := hx.2
  map_target' v (hv : ‖v.val‖ < 1) := by
    have h := endChart_endPolar (H := H) (θ := θ) (ε := ε) hv
    rw [dif_pos hv]
    refine ⟨⟨h.2.1, ?_⟩, ?_⟩
    · rw [h.1]
      exact endPolar_mem_slitPlane hε hπ hv
    · rw [mem_preimage, endCoord_endPolar hε hπ hv]
      exact hv
  left_inv' x hx := by
    have h : ‖(endCoord H θ ε x).val‖ < 1 := hx.2
    rw [dif_pos h]
    exact Subtype.ext ((congrArg H.endChart.symm (endPolar_endCoord hε hx.1.1)).trans
      (H.endChart.left_inv hx.1.1))
  right_inv' v (hv : ‖v.val‖ < 1) := by rw [dif_pos hv, endCoord_endPolar hε hπ hv]
  open_source := by
    refine continuousOn_endCoord.isOpen_inter_preimage ?_
      (isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const)
    exact ((H.endChart.continuousOn.mul continuousOn_const).isOpen_inter_preimage
      H.endChart.open_source Complex.isOpen_slitPlane).preimage continuous_subtype_val
  open_target := isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const
  continuousOn_toFun := continuousOn_endCoord.mono inter_subset_left
  continuousOn_invFun := by
    have h (i : Fin 2) : Continuous fun v : EuclideanHalfSpace 2 => v.val i :=
      (PiLp.continuous_apply 2 _ i).comp continuous_subtype_val
    refine IsInducing.subtypeVal.continuousOn_iff.2 ((H.endChart.continuousOn_symm.comp
      (f := endPolar θ ε) ?_ fun v hv => ?_).congr fun v (hv : ‖v.val‖ < 1) => ?_)
    · exact (Continuous.mul
        (Complex.continuous_ofReal.comp ((continuous_const.add (h 0)).div_const 2))
        (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_const.add
          (continuous_const.mul (h 1)))).mul continuous_const))).continuousOn
    · exact H.endChart_spec.2.2.1 ▸ (norm_endPolar hv).2.1
    · exact congrArg Subtype.val (dif_pos hv)

variable (H) in
/-- The end `q` of the arcs on the boundary circle of the compact surface. -/
def endPoint (q : Fin (4 * k)) : surface H :=
  ⟨H.endChart.symm (endPolar (H.angle q) 1 0), (endChart_endPolar HalfDisc.norm_zero_lt).2.2⟩

/-- Points of a connected set off the curves lie in the same regions. -/
theorem mem_component_iff {T : Set H.Surface} (hT : IsPreconnected T)
    (hsub : T ⊆ (H.alphaSet ∪ H.betaSet)ᶜ) {y z : H.Surface} (hy : y ∈ T) (hz : z ∈ T)
    (x : H.Surface) : y ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ x ↔
      z ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ x := by
  constructor <;> intro h <;> rw [connectedComponentIn_eq h]
  · exact hT.subset_connectedComponentIn hy hsub hz
  · exact hT.subset_connectedComponentIn hz hsub hy

/-- At the end of an arc the compact surface has a chart onto the half disc in which the curves are
the axis and whose quarters lie in the two sectors beside the end. -/
theorem exists_endChart (q : Fin (4 * k)) :
    ∃ c : OpenPartialHomeomorph (surface H) (EuclideanHalfSpace 2),
      c.target = {v | ‖v.val‖ < 1} ∧ c.symm 0 = endPoint H q ∧
      (∀ v : EuclideanHalfSpace 2, ‖v.val‖ < 1 →
        ((c.symm v : H.Surface) ∈ H.alphaSet ∪ H.betaSet ↔ v.val 1 = 0)) ∧
      ∀ (j : Fin 2) (x : H.Surface),
        ((boundaryQuadrantPoint c j : surface H) : H.Surface) ∈
            connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ x ↔
          H.sectorPoint (if j = 0 then q.castSucc else q.succ) ∈
            connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ x := by
  obtain ⟨φ, hφ, hpt, hle, hlt⟩ := FloerTheory.BorderedNice.exists_sector_angle H q.castSucc
  obtain ⟨ψ, hψ, hpt', hle', hlt'⟩ := FloerTheory.BorderedNice.exists_sector_angle H q.succ
  have h1 : H.angle q < φ := hle q le_rfl
  have h2 : ψ < H.angle q := hlt' q (by simp)
  set ε := min (φ - H.angle q) (H.angle q - ψ)
  have hε1 : ε ≤ φ - H.angle q := min_le_left _ _
  have hε2 : ε ≤ H.angle q - ψ := min_le_right _ _
  have hε : 0 < ε := lt_min (by linarith) (by linarith)
  have hπ : ε ≤ Real.pi := by linarith [hφ.2, hψ.1]
  -- the two sectors beside the end
  have hup := sector_spec H (A := Ioc (H.angle q) φ) isPreconnected_Ioc
    (fun a ha => ⟨by linarith [ha.1, hψ.1], by linarith [ha.2, hφ.2]⟩) fun p hp => by
      have := hlt p (Fin.lt_def.1 (H.angle_spec.1.lt_iff_gt.1 hp.1))
      linarith [hp.2]
  have hlow := sector_spec H (A := Ico ψ (H.angle q)) isPreconnected_Ico
    (fun a ha => ⟨by linarith [ha.1, hψ.1], by linarith [ha.2, h1, hφ.2]⟩) fun p hp => by
      have := hle' p (Fin.lt_def.1 (H.angle_spec.1.lt_iff_gt.1 hp.2))
      linarith [hp.1]
  have hval : ∀ {v : EuclideanHalfSpace 2}, ‖v.val‖ < 1 →
      (((endChart (H.angle q) hε hπ (endPoint H q)).symm v : surface H) : H.Surface) =
        H.endChart.symm (endPolar (H.angle q) ε v) := fun hv => congrArg Subtype.val (dif_pos hv)
  have hmem : ∀ {v : EuclideanHalfSpace 2}, ‖v.val‖ < 1 → (0 < v.val 1 →
      H.endChart.symm (endPolar (H.angle q) ε v) ∈ sector H (Ioc (H.angle q) φ)) ∧ (v.val 1 < 0 →
      H.endChart.symm (endPolar (H.angle q) ε v) ∈ sector H (Ico ψ (H.angle q))) := by
    intro v hv
    have hv0 := abs_lt.1 ((PiLp.norm_apply_le v.val 0).trans_lt hv)
    have hv1 := abs_lt.1 ((PiLp.norm_apply_le v.val 1).trans_lt hv)
    have hr : (1 + v.val 0) / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [v.2], by linarith⟩
    exact ⟨fun h => ⟨((1 + v.val 0) / 2, H.angle q + ε * v.val 1), ⟨hr, by
        constructor <;> nlinarith [mul_pos hε h, mul_pos hε (sub_pos.2 hv1.2)]⟩, rfl⟩,
      fun h => ⟨((1 + v.val 0) / 2, H.angle q + ε * v.val 1), ⟨hr, by
        constructor <;>
          nlinarith [mul_pos hε (neg_pos.2 h), mul_pos hε (neg_lt_iff_pos_add.1 hv1.1)]⟩, rfl⟩⟩
  refine ⟨endChart (H.angle q) hε hπ (endPoint H q), rfl, ?_, fun v hv => ?_, fun j x => ?_⟩
  · have h0 : (0 : EuclideanHalfSpace 2).val 1 = 0 := rfl
    refine Subtype.ext ((hval HalfDisc.norm_zero_lt).trans ?_)
    simp only [endPoint, endPolar, h0, mul_zero]
  · rw [hval hv]
    rcases lt_trichotomy (v.val 1) 0 with h | h | h
    · exact iff_of_false (hlow.2 ((hmem hv).2 h)) h.ne
    · refine iff_of_true ((symm_mem_curves_iff H (norm_endPolar hv).2.1 ?_).2 ⟨q, ?_⟩) h
      · exact norm_pos_iff.1 ((by norm_num : (0 : ℝ) < 1 / 2).trans_le (norm_endPolar hv).2.2)
      · rw [(norm_endPolar hv).1, endPolar, h, mul_zero, add_zero]
    · exact iff_of_false (hup.2 ((hmem hv).1 h)) h.ne'
  · set v : EuclideanHalfSpace 2 := ⟨!₂[1 / 2, (-1) ^ j.val / 2], by simp⟩
    have hv1 : v.val 1 = (-1) ^ j.val / 2 := rfl
    have hv : ‖v.val‖ < 1 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_lt' one_pos, hv1,
        show v.val 0 = 1 / 2 from rfl]
      fin_cases j <;> norm_num
    rw [boundaryQuadrantPoint, hval hv]
    rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl
    · refine mem_component_iff hup.1 hup.2 ((hmem hv).1 (by rw [hv1]; simp)) ?_ x
      rw [if_pos rfl, hpt]
      exact ⟨(1 / 2, φ), ⟨by norm_num, h1, le_rfl⟩, by norm_num⟩
    · refine mem_component_iff hlow.1 hlow.2 ((hmem hv).2 (by rw [hv1]; norm_num)) ?_ x
      rw [if_neg one_ne_zero, hpt']
      exact ⟨(1 / 2, ψ), ⟨by norm_num, le_rfl, h2⟩, by norm_num⟩

/-- The ends of the arcs are different points. -/
theorem endPoint_injective : Function.Injective (endPoint H) := by
  intro q q' h
  have h0 : (0 : EuclideanHalfSpace 2).val 0 = 0 ∧ (0 : EuclideanHalfSpace 2).val 1 = 0 :=
    ⟨rfl, rfl⟩
  have ht (q : Fin (4 * k)) : endPolar (H.angle q) 1 0 ∈ H.endChart.target :=
    H.endChart_spec.2.2.1 ▸ (norm_endPolar HalfDisc.norm_zero_lt).2.1
  have h1 := H.endChart.symm.injOn (ht q) (ht q') (congrArg Subtype.val h)
  simp only [endPolar, h0, mul_zero, add_zero] at h1
  have h2 : Circle.exp (H.angle q) = Circle.exp (H.angle q') :=
    Subtype.ext (by simpa using h1)
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h2
  have hq := H.angle_spec.2 q
  have hq' := H.angle_spec.2 q'
  have hm1 : (-1 : ℝ) < m := by nlinarith [Real.pi_pos, hq.1, hq'.2]
  have hm2 : (m : ℝ) < 1 := by nlinarith [Real.pi_pos, hq.2, hq'.1]
  have hm0 : m = 0 := by
    have : (-1 : ℤ) < m := by exact_mod_cast hm1
    have : m < 1 := by exact_mod_cast hm2
    omega
  exact H.angle_spec.1.injective (by simpa [hm0] using hm)

end Ends

section Families

/-- The α-curves of the diagram on the compact surface. -/
def alpha : Fin 1 → Set (surface H) := fun _ => (↑) ⁻¹' H.alphaSet

/-- The β-circles of the diagram on the compact surface. -/
def beta : Fin 1 → Set (surface H) := fun _ => (↑) ⁻¹' H.betaSet

variable {H}

/-- The unions of the two families. -/
theorem curveUnion_eq : curveUnion (alpha H) = (↑) ⁻¹' H.alphaSet ∧
    curveUnion (beta H) = (↑) ⁻¹' H.betaSet :=
  ⟨iUnion_const _, iUnion_const _⟩

/-- The crossings are those of the α-curves with the β-circles. -/
theorem isCrossing_iff {p : surface H} :
    IsCrossing (alpha H) (beta H) p ↔ (p : H.Surface) ∈ H.alphaSet ∩ H.betaSet := by
  rw [IsCrossing, curveUnion_eq.1, curveUnion_eq.2]
  refine ⟨fun ⟨c, hc⟩ => ⟨hc.mem_lower, hc.mem_upper⟩, fun h => ?_⟩
  obtain ⟨c, hc⟩ := H.exists_isCrossingChart h
  obtain ⟨c', hc', -⟩ := exists_isCrossingChart_preimage hc
  exact ⟨c', hc'⟩

/-- The crossings with the boundary are the ends of the arcs. -/
theorem isBoundaryCrossing_iff {p : surface H} :
    IsBoundaryCrossing (alpha H) (beta H) p ↔ ∃ q, endPoint H q = p := by
  rw [IsBoundaryCrossing, curveUnion_eq.1, curveUnion_eq.2, ← preimage_union]
  constructor
  · rintro ⟨c, ht, h0, hA⟩
    obtain ⟨z, hz, hpz⟩ := exists_eq_of_mem_boundary (h0 ▸ HalfDisc.symm_zero_mem_boundary ht)
    have hp : (p : H.Surface) ∈ H.alphaSet ∪ H.betaSet :=
      h0 ▸ (hA 0 HalfDisc.norm_zero_lt).2 rfl
    rw [hpz, symm_mem_curves_iff H (mem_ball_zero_iff.2 (by rw [hz]; norm_num))
      (norm_pos_iff.1 (by rw [hz]; norm_num))] at hp
    obtain ⟨q, hq⟩ := hp
    refine ⟨q, Subtype.ext (Eq.trans ?_ hpz.symm)⟩
    have h0 : (0 : EuclideanHalfSpace 2).val 0 = 0 ∧ (0 : EuclideanHalfSpace 2).val 1 = 0 :=
      ⟨rfl, rfl⟩
    rw [hq, hz]
    simp [endPoint, endPolar, h0]
  · rintro ⟨q, rfl⟩
    obtain ⟨c, ht, h0, hA, -⟩ := exists_endChart q
    exact ⟨c, ht, h0, hA⟩

/-- The ends of the arcs number the crossings with the boundary. -/
def endEquiv : Fin (4 * k) ≃ {p : surface H // IsBoundaryCrossing (alpha H) (beta H) p} :=
  Equiv.ofBijective (fun q => ⟨endPoint H q, isBoundaryCrossing_iff.2 ⟨q, rfl⟩⟩)
    ⟨fun _ _ h => endPoint_injective (congrArg Subtype.val h), fun p =>
      (isBoundaryCrossing_iff.1 p.2).imp fun _ h => Subtype.ext h⟩

/-- The crossings on the compact surface are those on the filled surface. -/
def crossingEquiv : {p : surface H // IsCrossing (alpha H) (beta H) p} ≃
    {p : H.Surface // IsCrossing (fun _ : Fin 1 => H.alphaSet) (fun _ : Fin 1 => H.betaSet) p} where
  toFun p := ⟨p.1, (H.exists_isCrossingChart (isCrossing_iff.1 p.2)).elim fun _ hc =>
    EmbeddedDomain.isCrossing_of_chart H hc⟩
  invFun p := ⟨⟨p.1, fun h => absurd h fun h => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 (EmbeddedDomain.mem_of_isCrossing H p.2).2
    exact disjoint_left.1 (H.circle_spec.1 j).2 hj h⟩,
    isCrossing_iff.2 (EmbeddedDomain.mem_of_isCrossing H p.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The regions of the compact surface correspond to those of the filled surface. -/
theorem bijOn_regions : BijOn (fun R => ((↑) ⁻¹' R : Set (surface H)))
    (regions (fun _ : Fin 1 => H.alphaSet) (fun _ : Fin 1 => H.betaSet))
    (regions (alpha H) (beta H)) := by
  have hoff : offCurves (alpha H) (beta H) = ((↑) ⁻¹' (H.alphaSet ∪ H.betaSet))ᶜ := by
    rw [offCurves, curveUnion_eq.1, curveUnion_eq.2, preimage_union]
  have hreg : ∀ R ∈ regions (fun _ : Fin 1 => H.alphaSet) (fun _ : Fin 1 => H.betaSet),
      ∃ y : surface H, (y : H.Surface) ∈ R ∧ (y : H.Surface) ∉ H.alphaSet ∪ H.betaSet ∧
        R = connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ (y : H.Surface) := by
    intro R hR
    obtain ⟨x, hx, rfl⟩ := FloerTheory.BorderedNice.exists_eq_component hR
    have h := push_mem_component (mem_connectedComponentIn hx) (t := 1) (by simp)
    exact ⟨⟨push H 1 x, push_one_mem (ne_puncture hx)⟩, h, connectedComponentIn_subset _ _ h,
      connectedComponentIn_eq h⟩
  refine ⟨fun R hR => ?_, fun R hR R' hR' h => ?_, ?_⟩
  · obtain ⟨y, -, hy, rfl⟩ := hreg R hR
    exact ⟨y, hoff ▸ hy, by rw [hoff, connectedComponentIn_preimage hy]⟩
  · obtain ⟨y, hyR, -, hy⟩ := hreg R hR
    obtain ⟨y', -, -, hy'⟩ := hreg R' hR'
    have hyR' : (y : H.Surface) ∈ R' := (Set.ext_iff.1 h y).1 hyR
    rw [hy'] at hyR' ⊢
    exact hy.trans (connectedComponentIn_eq hyR').symm
  · rintro _ ⟨y, hy, rfl⟩
    rw [hoff] at hy ⊢
    refine ⟨_, ⟨y, ?_, rfl⟩, ?_⟩ <;> rw [BorderedFloer.offCurves_eq]
    · exact hy
    · exact (connectedComponentIn_preimage hy).symm

end Families

end FloerAnalysis.CompactSurface
