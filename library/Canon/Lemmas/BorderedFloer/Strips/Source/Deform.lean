/-
The deformed projections to the strip on a fixed source.
-/
import Canon.Lemmas.BorderedFloer.Strips.Source.Models
import Canon.Lemmas.RiemannSurface.StripCover

/-!
# The deformations of a map to the strip

A map to the strip is deformed on its own source: in discs about its branch points it is unfolded,
and elsewhere it is followed by the shift of finitely many heights.  The result depends smoothly
on the parameters and on the coordinate of the source, up to the boundary and across it.

## Main definitions

* `BorderedFloer.Strips.DeformationData`: the discs.
* `BorderedFloer.Strips.DeformationData.Parameter`: the parameters.
* `BorderedFloer.Strips.DeformationData.deform`: the deformed map.

## Main results

* `BorderedFloer.Strips.DeformationData.deform_of_mem`,
  `BorderedFloer.Strips.DeformationData.deform_of_notMem_core`: the two forms.
* `BorderedFloer.Strips.DeformationData.exists_smooth_extension`: smoothness in both variables.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric

noncomputable section

namespace StripCover.IsStripMap

open EuclideanHalfSpace DiscBranchedCover

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [BorderedRiemannSurface X] {v : X → ℂ} {P Q : Set X}

/-- In a coordinate the map extends holomorphically to a disc about any point off the punctures. -/
theorem exists_extension_near (hv : IsStripMap v P Q)
    {e : OpenPartialHomeomorph X (EuclideanHalfSpace 2)}
    (he : e ∈ atlas (EuclideanHalfSpace 2) X) {z₀ : ℂ} (hz₀ : z₀ ∈ half e)
    (hq : param e z₀ ∉ P ∪ Q) :
    ∃ r > 0, ∃ V : ℂ → ℂ, DifferentiableOn ℂ V (ball z₀ r) ∧
      ∀ z ∈ ball z₀ r, 0 ≤ z.im → z ∈ half e ∧ param e z ∉ P ∪ Q ∧ V z = v (param e z) := by
  rcases hz₀.1.lt_or_eq with hpos | h0
  · have hO : {z : ℂ | 0 < z.im ∧ ofComplex z ∈ e.target} ∈ 𝓝 z₀ :=
      ((isOpen_lt continuous_const Complex.continuous_im).inter
        (isOpen_preimage_target e)).mem_nhds ⟨hpos, hz₀.2⟩
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hO
    refine ⟨r, hr, fun z => v (param e z), (hv.holomorphic e he).mono hball, fun z hz hi =>
      ⟨⟨hi, (hball hz).2⟩, fun h => (hball hz).1.ne' ?_, rfl⟩⟩
    have h1 := (coord_im_eq_zero_iff he (param_mem_source e ⟨hi, (hball hz).2⟩)).2
      (hv.subset_boundary h)
    rwa [coord_param e ⟨hi, (hball hz).2⟩] at h1
  · have hb := (coord_im_eq_zero_iff he (param_mem_source e hz₀)).1
      (by rw [coord_param e hz₀]; exact h0.symm)
    obtain ⟨r, hr, V, a, -, hV, hVv, -⟩ :=
      hv.exists_boundary_extension he (param_mem_source e hz₀) hb hq
    rw [coord_param e hz₀] at hV hVv
    exact ⟨r, hr, V, hV, hVv⟩

end StripCover.IsStripMap

namespace BorderedFloer.Strips

open EuclideanHalfSpace DiscBranchedCover

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]

/-- Discs inside in which a map to the plane is a power of a coordinate, which hold all its critical
points, with cut-offs, and discs of the plane about given points that the map does not take in
them. -/
structure DeformationData (v : X → ℂ) (ι κ : Type*) where
  /-- The exponents. -/
  order : ι → ℕ
  /-- The values at the centres. -/
  value : ι → ℂ
  /-- The coordinates on the discs. -/
  disc : ι → OpenPartialHomeomorph X ℂ
  /-- The cut-offs. -/
  cut : ∀ _ : ι, ContDiffBump (0 : ℂ)
  /-- The points of the plane. -/
  centre : κ → ℂ
  /-- Their discs. -/
  bump : ∀ l, ContDiffBump (centre l)
  /-- The exponents are positive. -/
  order_pos : ∀ i, 0 < order i
  /-- The cut-offs are supported in the discs. -/
  closedBall_subset : ∀ i, closedBall 0 (cut i).rOut ⊆ (disc i).target
  /-- The discs lie inside. -/
  inside : ∀ i, ∀ p ∈ (disc i).source, p ∉ (𝓡∂ 2).boundary X
  /-- The map is the power of the coordinate. -/
  eq_pow : ∀ i, ∀ p ∈ (disc i).source, v p = value i + disc i p ^ order i
  /-- The coordinates are holomorphic. -/
  holomorphic : ∀ i, ∀ e ∈ atlas (EuclideanHalfSpace 2) X, ∀ z : ℂ, 0 < z.im →
    ofComplex z ∈ e.target → param e z ∈ (disc i).source →
      DifferentiableAt ℂ (fun w => disc i (param e w)) z ∧
        deriv (fun w => disc i (param e w)) z ≠ 0
  /-- The discs are disjoint. -/
  disjoint : Pairwise fun i j => Disjoint (disc i).source (disc j).source
  /-- The map stays off the discs of the plane on them. -/
  separated : ∀ i, ∀ p ∈ (disc i).source, ∀ l, (bump l).rOut ≤ dist (v p) (centre l)
  /-- The critical points are centres of discs. -/
  critical : ∀ e ∈ atlas (EuclideanHalfSpace 2) X, ∀ z : ℂ, 0 < z.im →
    ofComplex z ∈ e.target → deriv (fun w => v (param e w)) z = 0 →
      ∃ i, param e z ∈ (disc i).source ∧ disc i (param e z) = 0

namespace DeformationData

variable {v : X → ℂ} {ι κ : Type*} [Fintype κ] (D : DeformationData v ι κ)

/-- The parameters: the lower coefficients at each centre and a number for each given point. -/
abbrev Parameter : Type _ := (∀ i, Fin (D.order i - 1) → ℂ) × (κ → ℝ)

/-- The closed discs in which the map is changed by unfolding. -/
def core (i : ι) : Set X := (D.disc i).symm '' closedBall 0 (D.cut i).rOut

open Classical in
/-- The deformed map. -/
def deform (b : D.Parameter) (p : X) : ℂ :=
  if h : ∃ i, p ∈ (D.disc i).source then
    D.value h.choose + unfolding (D.cut h.choose) (D.order h.choose) (b.1 h.choose)
      (D.disc h.choose p)
  else heightShift D.bump b.2 (v p)

omit [Fintype κ] in
/-- A core is compact. -/
theorem isCompact_core (i : ι) : IsCompact (D.core i) :=
  (isCompact_closedBall _ _).image_of_continuousOn
    ((D.disc i).continuousOn_symm.mono (D.closedBall_subset i))

omit [Fintype κ] in
/-- A core lies in its disc. -/
theorem core_subset (i : ι) : D.core i ⊆ (D.disc i).source :=
  image_subset_iff.2 fun _ hz => (D.disc i).map_target (D.closedBall_subset i hz)

omit [Fintype κ] in
/-- The cores are closed. -/
theorem isClosed_iUnion_core [T2Space X] [Finite ι] : IsClosed (⋃ i, D.core i) :=
  isClosed_iUnion_of_finite fun i => (D.isCompact_core i).isClosed

omit [Fintype κ] in
/-- Off its core a point of a disc has a coordinate off the disc of the cut-off. -/
theorem rOut_le_norm_disc {i : ι} {p : X} (hp : p ∈ (D.disc i).source) (hc : p ∉ D.core i) :
    (D.cut i).rOut ≤ ‖D.disc i p‖ := by
  by_contra h
  exact hc ⟨D.disc i p, mem_closedBall_zero_iff.2 (not_le.1 h).le, (D.disc i).left_inv hp⟩

/-- In a disc the map is unfolded. -/
theorem deform_of_mem (b : D.Parameter) {i : ι} {p : X} (hp : p ∈ (D.disc i).source) :
    D.deform b p = D.value i + unfolding (D.cut i) (D.order i) (b.1 i) (D.disc i p) := by
  have hex : ∃ i, p ∈ (D.disc i).source := ⟨i, hp⟩
  have hi : hex.choose = i := by
    by_contra hne
    exact disjoint_left.1 (D.disjoint hne) hex.choose_spec hp
  rw [deform, dif_pos hex]
  generalize hex.choose = j at hi
  subst hi
  rfl

/-- Off the cores the map is followed by the shift. -/
theorem deform_of_notMem_core (b : D.Parameter) {p : X} (hp : ∀ i, p ∉ D.core i) :
    D.deform b p = heightShift D.bump b.2 (v p) := by
  by_cases hex : ∃ i, p ∈ (D.disc i).source
  · obtain ⟨i, hi⟩ := hex
    rw [D.deform_of_mem b hi, unfolding_of_rOut_le _ _ (D.rOut_le_norm_disc hi (hp i)),
      heightShift_of_forall_le _ _ (D.separated i p hi), ← D.eq_pow i p hi]
  · rw [deform, dif_neg hex]

/-- Off the cores and off the preimages of the discs of the plane nothing changes. -/
theorem deform_eq_self (b : D.Parameter) {p : X} (hp : ∀ i, p ∉ D.core i)
    (hl : ∀ l, (D.bump l).rOut ≤ dist (v p) (D.centre l)) : D.deform b p = v p := by
  rw [D.deform_of_notMem_core b hp, heightShift_of_forall_le _ _ hl]

/-- At the zero parameter the map is unchanged. -/
@[simp] theorem deform_zero : D.deform 0 = v := by
  funext p
  by_cases hex : ∃ i, p ∈ (D.disc i).source
  · obtain ⟨i, hi⟩ := hex
    simp [D.deform_of_mem 0 hi, D.eq_pow i p hi]
  · simp [deform, hex]

/-- Boundary points are off the discs. -/
theorem deform_of_mem_boundary (b : D.Parameter) {p : X} (hp : p ∈ (𝓡∂ 2).boundary X) :
    D.deform b p = heightShift D.bump b.2 (v p) :=
  D.deform_of_notMem_core b fun i h => D.inside i p (D.core_subset i h) hp

/-- In a disc the map is, in a coordinate, the unfolding of a holomorphic coordinate. -/
theorem eventually_deform_eq_unfolding (b : D.Parameter) {i : ι}
    {e : OpenPartialHomeomorph X (EuclideanHalfSpace 2)} {z : ℂ} (hz : ofComplex z ∈ e.target)
    (hp : param e z ∈ (D.disc i).source) :
    (fun w => D.deform b (param e w)) =ᶠ[𝓝 z] fun w =>
      D.value i + unfolding (D.cut i) (D.order i) (b.1 i) (D.disc i (param e w)) := by
  filter_upwards [((continuousOn_param e).continuousAt
    ((isOpen_preimage_target e).mem_nhds hz)).eventually ((D.disc i).open_source.mem_nhds hp)]
    with w hw using D.deform_of_mem b hw

variable [BorderedRiemannSurface X] [Fintype ι] {P Q : Set X}

/-- **Smoothness.** In a coordinate the deformed maps near a point off the punctures are the
values of a family of functions on an open set of the plane that is smooth in the parameter and
the point, also across the boundary. -/
theorem exists_smooth_extension (hv : StripCover.IsStripMap v P Q)
    {e : OpenPartialHomeomorph X (EuclideanHalfSpace 2)}
    (he : e ∈ atlas (EuclideanHalfSpace 2) X) {z₀ : ℂ} (hz₀ : z₀ ∈ half e)
    (hq : param e z₀ ∉ P ∪ Q) :
    ∃ O, IsOpen O ∧ z₀ ∈ O ∧ ∃ F : D.Parameter → ℂ → ℂ,
      ContDiffOn ℝ ∞ (fun q : D.Parameter × ℂ => F q.1 q.2) (univ ×ˢ O) ∧
      ∀ z ∈ O, 0 ≤ z.im → z ∈ half e ∧ param e z ∉ P ∪ Q ∧
        ∀ b, F b z = D.deform b (param e z) := by
  by_cases hex : ∃ i, param e z₀ ∈ (D.disc i).source
  · obtain ⟨i, hi⟩ := hex
    have him : 0 < z₀.im := hz₀.1.lt_of_ne' fun h0 => D.inside i _ hi
      ((coord_im_eq_zero_iff he (param_mem_source e hz₀)).1 (by rw [coord_param e hz₀]; exact h0))
    set O : Set ℂ := {z | 0 < z.im} ∩
      (ofComplex ⁻¹' e.target ∩ param e ⁻¹' (D.disc i).source)
    have hO : IsOpen O := (isOpen_lt continuous_const Complex.continuous_im).inter
      ((continuousOn_param e).isOpen_inter_preimage (isOpen_preimage_target e)
        (D.disc i).open_source)
    have hφ : ContDiffOn ℝ ∞ (fun w => D.disc i (param e w)) O :=
      (DifferentiableOn.contDiffOn (fun z hz => (D.holomorphic i e he z hz.1 hz.2.1 hz.2.2).1
        |>.differentiableWithinAt) hO).restrict_scalars ℝ
    refine ⟨O, hO, ⟨him, hz₀.2, hi⟩, fun b z =>
      D.value i + unfolding (D.cut i) (D.order i) (b.1 i) (D.disc i (param e z)),
      contDiffOn_const.add ?_, fun z hz _ => ⟨⟨hz.1.le, hz.2.1⟩, fun h => ?_,
        fun b => (D.deform_of_mem b hz.2.2).symm⟩⟩
    · refine (contDiff_unfolding (D.cut i) (m := D.order i)).comp_contDiffOn
        (ContDiffOn.prodMk ?_ (hφ.comp contDiffOn_snd fun q hq => hq.2))
      exact ((ContinuousLinearMap.proj (R := ℝ)
        (φ := fun j => Fin (D.order j - 1) → ℂ) i).contDiff.comp
        (contDiff_fst.comp contDiff_fst)).contDiffOn
    · exact D.inside i _ hz.2.2 (hv.subset_boundary h)
  · obtain ⟨r, hr, V, hV, hVv⟩ := hv.exists_extension_near he hz₀ hq
    set O : Set ℂ := ball z₀ r ∩
      (ofComplex ⁻¹' e.target ∩ param e ⁻¹' (⋃ i, D.core i)ᶜ)
    have hO : IsOpen O := isOpen_ball.inter
      ((continuousOn_param e).isOpen_inter_preimage (isOpen_preimage_target e)
        D.isClosed_iUnion_core.isOpen_compl)
    refine ⟨O, hO, ⟨mem_ball_self hr, hz₀.2, ?_⟩, fun b z => heightShift D.bump b.2 (V z), ?_,
      fun z hz hi => ⟨(hVv z hz.1 hi).1, (hVv z hz.1 hi).2.1, fun b => ?_⟩⟩
    · simp only [mem_preimage, mem_compl_iff, mem_iUnion, not_exists]
      exact fun i h => hex ⟨i, D.core_subset i h⟩
    · refine (contDiff_heightShift D.bump).comp_contDiffOn (ContDiffOn.prodMk
        (contDiff_snd.comp contDiff_fst).contDiffOn ?_)
      exact ((hV.contDiffOn isOpen_ball).restrict_scalars ℝ).comp contDiffOn_snd
        fun q hq => hq.2.1
    · show heightShift D.bump b.2 (V z) = _
      rw [(hVv z hz.1 hi).2.2, D.deform_of_notMem_core b fun i h => hz.2.2 (mem_iUnion.2 ⟨i, h⟩)]

end DeformationData

end BorderedFloer.Strips
