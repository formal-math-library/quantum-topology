/-
A torus with a hole, and the map which plugs the hole with a disc.
-/
import Canon.Bordism.ParametrizedSurface
import Canon.Lemmas.Bordism.FlatTorusCircleProduct
import Canon.Lemmas.Bordism.StereographicRotation
import Canon.Lemmas.Bordism.TorusIntersectionForm
import Canon.Lemmas.Surface.PreservesOrientation
import Canon.Lemmas.Topology.LocalDegreeTransport
import Canon.Lemmas.SingularCohomology.Simplex
import Canon.Lemmas.SingularCohomology.Basic

/-!
# A torus with a hole

The flat torus carries the round disc of radius `1/4` about the centre of the unit square, and
with any line of classes it is an extended surface with one parametrised circle.  The two sides
of the square through the origin miss a neighbourhood of the disc, so maps of the torus which
agree outside that neighbourhood act alike on classes of degree one.

## Main definitions and results

* `BordismB.TorusPlug.disc`: the disc.
* `BordismB.TorusPlug.holed`: the torus with this hole.
* `BordismB.TorusPlug.map_eq_of_eqOn`: maps that agree off the neighbourhood have the same effect
  on classes of degree one.
* `BordismB.TorusPlug.shrink`: a map of the torus collapsing the disc to its centre, the identity
  on classes of degree one.
* `BordismB.TorusPlug.plug`: the map onto the torus of the holed torus and of a capped disc,
  glued by `w ↦ -conj w` on their circles.
-/

open AlgebraicTopology Function
open scoped Manifold ContDiff Topology
open Metric Set

noncomputable section

namespace BordismB.TorusPlug

open Manifold.FlatTorus StereoSphere

/-- The centre of the unit square. -/
def centre : ℂ := ⟨1 / 2, 1 / 2⟩

/-- The torus in the coordinates of the plane. -/
def point (y : ℂ) : Manifold.FlatTorus 2 :=
  Manifold.FlatTorus.proj (Surface.CircleDomain.planeEquiv y)

theorem continuous_point : Continuous point :=
  Manifold.FlatTorus.continuous_proj.comp (ContinuousLinearEquiv.continuous _)

theorem point_eq_iff {y y' : ℂ} :
    point y = point y' ↔ (∃ m : ℤ, y'.re - y.re = m) ∧ ∃ n : ℤ, y'.im - y.im = n := by
  rw [point, point, proj_eq_proj_iff, Fin.forall_fin_two]
  simp [Surface.CircleDomain.planeEquiv, Complex.orthonormalBasisOneI_repr_apply]

/-- The disc of radius `1/4` about the centre of the square, parametrised by the unit disc. -/
def disc (z : ℂ) : Manifold.FlatTorus 2 :=
  point (centre + z / 4)

theorem continuous_disc : Continuous disc :=
  continuous_point.comp (by fun_prop)

/-- The disc is injective on the parameters of norm less than `2`. -/
theorem injOn_disc : InjOn disc (ball 0 2) := by
  intro z hz w hw h
  obtain ⟨⟨m, hm⟩, n, hn⟩ := point_eq_iff.1 h
  have key : ∀ (k : ℤ) (a : ℝ), |a| < 4 → a / 4 = k → a = 0 := fun k a ha hk => by
    have h1 : |(k : ℝ)| < 1 := by rw [← hk, abs_div]; norm_num; linarith
    obtain rfl : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
    push_cast at hk
    linarith
  rw [mem_ball_zero_iff] at hz hw
  have hr := abs_sub (w.re) z.re
  have hi := abs_sub (w.im) z.im
  have := Complex.abs_re_le_norm z
  have := Complex.abs_im_le_norm z
  have := Complex.abs_re_le_norm w
  have := Complex.abs_im_le_norm w
  refine Complex.ext ?_ ?_
  · have := key m (w.re - z.re) (by linarith) (by simp [centre] at hm; linarith)
    linarith
  · have := key n (w.im - z.im) (by linarith) (by simp [centre] at hn; linarith)
    linarith

theorem injOn_disc_closedBall {r : ℝ} (hr : r < 2) : InjOn disc (closedBall 0 r) :=
  injOn_disc.mono (closedBall_subset_ball hr)

/-- The disc preserves orientation. -/
theorem preservesOrientationAt_disc (z : ℂ) :
    Surface.PreservesOrientationAt flatTorus.orientation disc z := by
  refine Surface.PreservesOrientationAt.comp_right (g := fun w : ℂ => centre + w / 4) ?_ ?_
  · exact Surface.preservesOrientationAt_of_preservesAt Manifold.FlatTorus.continuous_proj
      ((Manifold.FlatTorus.contMDiff_proj 1 _).mdifferentiableAt one_ne_zero)
      (Manifold.FlatTorus.preserves_proj 2 _)
  · refine isOrientationPreservingAt_of_homotopy (by fun_prop) one_pos
      (fun t y => (((1 - t) / 4 + t : ℝ) : ℂ) * (y - z)) (by fun_prop)
      (fun y _ => by push_cast; ring) (fun y _ => by push_cast; ring) fun t ht y hy => ?_
    refine mul_ne_zero (Complex.ofReal_ne_zero.2 ?_) (sub_ne_zero.2 hy.2)
    linarith [ht.1, ht.2]

/-- The images of open sets are open. -/
theorem isOpen_image_disc {U : Set ℂ} (hU : IsOpen U) : IsOpen (disc '' U) := by
  have e : disc '' U = Manifold.FlatTorus.proj '' (Surface.CircleDomain.planeEquiv ''
      ((fun z => centre + z / 4) '' U)) := by
    simp only [← image_comp]
    rfl
  rw [e]
  refine Manifold.FlatTorus.isOpenMap_proj _
    (Surface.CircleDomain.planeEquiv.toHomeomorph.isOpenMap _ ?_)
  let a : ℂ ≃ₜ ℂ := (Homeomorph.mulRight₀ ((4 : ℂ)⁻¹) (by norm_num)).trans
    (Homeomorph.addLeft centre)
  exact a.isOpenMap _ hU

/-- A point of the lower side of the square is off the disc of radius `3/8`. -/
theorem point_real_notMem (t : ℝ) : point t ∉ disc '' closedBall 0 (3 / 2) := by
  rintro ⟨z, hz, h⟩
  obtain ⟨-, n, hn⟩ := point_eq_iff.1 h
  simp [centre] at hn hz
  have h1 := abs_le.1 ((Complex.abs_im_le_norm z).trans hz)
  have : (-1 : ℤ) < n ∧ n < 0 := ⟨by exact_mod_cast (by linarith : (-1 : ℝ) < n),
    by exact_mod_cast (by linarith : (n : ℝ) < 0)⟩
  omega

/-- A point of the left side of the square is off the disc of radius `3/8`. -/
theorem point_imag_notMem (t : ℝ) : point (t * Complex.I) ∉ disc '' closedBall 0 (3 / 2) := by
  rintro ⟨z, hz, h⟩
  obtain ⟨⟨n, hn⟩, -⟩ := point_eq_iff.1 h
  simp [centre] at hn hz
  have h1 := abs_le.1 ((Complex.abs_re_le_norm z).trans hz)
  have : (-1 : ℤ) < n ∧ n < 0 := ⟨by exact_mod_cast (by linarith : (-1 : ℝ) < n),
    by exact_mod_cast (by linarith : (n : ℝ) < 0)⟩
  omega

/-- Maps of the torus which agree off the disc of radius `3/8` induce one map in degree one. -/
theorem map_eq_of_eqOn {Y : Type} [TopologicalSpace Y] {f g : C(Manifold.FlatTorus 2, Y)}
    (h : EqOn f g (disc '' closedBall 0 (3 / 2))ᶜ)
    (y : singularCohomologyB ℝ Y ℝ 1) :
    singularCohomologyB.map ℝ ℝ 1 f y = singularCohomologyB.map ℝ ℝ 1 g y := by
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq y
  have hseg : ∀ P Q : EuclideanSpace ℝ (Fin 2),
      (∀ t : ℝ, Manifold.FlatTorus.proj ((1 - t) • P + t • Q) ∉ disc '' closedBall 0 (3 / 2)) →
      (singularCocycleMap ℝ ℝ 1 f φ).1 (SingularSimplex.seg (projMap 2) P Q) =
        (singularCocycleMap ℝ ℝ 1 g φ).1 (SingularSimplex.seg (projMap 2) P Q) := by
    intro P Q hoff
    rw [coe_singularCocycleMap, coe_singularCocycleMap, singularCochainMap_apply,
      singularCochainMap_apply]
    refine congrArg φ.1 (SingularSimplex.ext_toMap fun s => ?_)
    change f (projMap 2 (SingularSimplex.affine ![P, Q] s)) =
      g (projMap 2 (SingularSimplex.affine ![P, Q] s))
    rw [SingularSimplex.affine_pair]
    exact h (hoff _)
  simp only [singularCohomologyB.map_mk]
  apply eq_of_periodOne_eq_of_periodTwo_eq
  · simp only [periodOne_mk]
    refine hseg _ _ fun t => ?_
    convert point_real_notMem t using 2
    refine proj_eq_proj_iff.2 fun i => ⟨0, ?_⟩
    fin_cases i <;>
      simp [Surface.CircleDomain.planeEquiv, Complex.orthonormalBasisOneI_repr_apply, pt]
  · simp only [periodTwo_mk]
    refine hseg _ _ fun t => ?_
    convert point_imag_notMem t using 2
    refine proj_eq_proj_iff.2 fun i => ⟨0, ?_⟩
    fin_cases i <;>
      simp [Surface.CircleDomain.planeEquiv, Complex.orthonormalBasisOneI_repr_apply, pt]

/-- A map is continuous on the image of a compact set under an injective map when it is read so. -/
theorem continuousOn_comp_invFunOn {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [T2Space Y] [Nonempty X] {f : X → Y} {g : X → Z} {s : Set X}
    (hs : IsCompact s) (hf : ContinuousOn f s) (hi : InjOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (g ∘ invFunOn f s) (f '' s) := by
  have : CompactSpace s := isCompact_iff_compactSpace.1 hs
  refine continuousOn_iff_isClosed.2 fun t ht => ?_
  obtain ⟨u, hu, e⟩ := continuousOn_iff_isClosed.1 hg t ht
  refine ⟨f '' (g ⁻¹' t ∩ s), ?_, ?_⟩
  · rw [e]
    exact ((hs.inter_left hu).image_of_continuousOn (hf.mono inter_subset_right)).isClosed
  · ext y
    constructor
    · rintro ⟨hy, x, hx, rfl⟩
      refine ⟨⟨x, ⟨?_, hx⟩, rfl⟩, x, hx, rfl⟩
      rwa [mem_preimage, comp_apply, hi.leftInvOn_invFunOn hx] at hy
    · rintro ⟨⟨x, ⟨hxt, hx⟩, rfl⟩, hy⟩
      exact ⟨by rwa [mem_preimage, comp_apply, hi.leftInvOn_invFunOn hx], hy⟩

open Classical in
/-- The map which is `g` on the disc of radius `r / 4` and `f` outside. -/
def paste {Z : Type*} (r : ℝ) (g : ℂ → Z) (f : Manifold.FlatTorus 2 → Z)
    (q : Manifold.FlatTorus 2) : Z :=
  if q ∈ disc '' closedBall 0 r then g (invFunOn disc (closedBall 0 r) q) else f q

theorem paste_disc {Z : Type*} {r : ℝ} (hr : r < 2) (g : ℂ → Z)
    (f : Manifold.FlatTorus 2 → Z) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) r) :
    paste r g f (disc z) = g z := by
  rw [paste, if_pos ⟨z, hz, rfl⟩, (injOn_disc_closedBall hr).leftInvOn_invFunOn hz]

theorem paste_of_notMem {Z : Type*} (r : ℝ) (g : ℂ → Z) (f : Manifold.FlatTorus 2 → Z)
    {q : Manifold.FlatTorus 2} (hq : q ∉ disc '' closedBall 0 r) : paste r g f q = f q :=
  if_neg hq

theorem continuous_paste {Z : Type*} [TopologicalSpace Z] {r : ℝ} (hr : r < 2) {g : ℂ → Z}
    {f : Manifold.FlatTorus 2 → Z} (hg : ContinuousOn g (closedBall 0 r)) (hf : Continuous f)
    (h : ∀ z ∈ sphere (0 : ℂ) r, g z = f (disc z)) : Continuous (paste r g f) := by
  have hA : IsClosed (disc '' closedBall (0 : ℂ) r) :=
    ((isCompact_closedBall _ _).image continuous_disc).isClosed
  have hB : IsClosed (disc '' ball (0 : ℂ) r)ᶜ := (isOpen_image_disc isOpen_ball).isClosed_compl
  rw [← continuousOn_univ, ← show disc '' closedBall (0 : ℂ) r ∪ (disc '' ball (0 : ℂ) r)ᶜ = univ
    from eq_univ_of_forall fun q => (em (q ∈ disc '' ball (0 : ℂ) r)).imp
      (fun hq => image_mono ball_subset_closedBall hq) id]
  refine ContinuousOn.union_of_isClosed ?_ ?_ hA hB
  · exact (continuousOn_comp_invFunOn (isCompact_closedBall _ _) continuous_disc.continuousOn
      (injOn_disc_closedBall hr) hg).congr fun q hq => if_pos hq
  · refine hf.continuousOn.congr fun q hq => ?_
    by_cases hq' : q ∈ disc '' closedBall 0 r
    · obtain ⟨z, hz, rfl⟩ := hq'
      rw [paste_disc hr g f hz]
      refine h z ?_
      rw [← closedBall_sdiff_ball]
      exact ⟨hz, fun hb => hq ⟨z, hb, rfl⟩⟩
    · exact paste_of_notMem r g f hq'

/-- The radial map of the plane taking the unit disc to `0`, fixed on the circle of radius
`3/2`. -/
def squash (z : ℂ) : ℂ :=
  (3 * max 0 (‖z‖ - 1) / max ‖z‖ 1) • z

theorem continuous_squash : Continuous squash :=
  ((continuous_const.mul (continuous_const.max (continuous_norm.sub continuous_const))).div
    (continuous_norm.max continuous_const)
    fun _ => ne_of_gt (lt_of_lt_of_le one_pos (le_max_right _ _))).smul continuous_id

/-- The map of the torus collapsing the disc to its centre. -/
def shrink : C(Manifold.FlatTorus 2, Manifold.FlatTorus 2) :=
  ⟨paste (3 / 2) (disc ∘ squash) id, continuous_paste (by norm_num)
    (continuous_disc.comp continuous_squash).continuousOn continuous_id fun z hz => by
      rw [mem_sphere_zero_iff_norm] at hz
      simp [squash, hz]
      norm_num⟩

/-- The disc goes to the centre. -/
theorem shrink_disc {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) : shrink (disc z) = disc 0 := by
  change paste (3 / 2) (disc ∘ squash) id (disc z) = _
  rw [paste_disc (by norm_num) _ _ (closedBall_subset_closedBall (by norm_num) hz)]
  simp [squash, mem_closedBall_zero_iff.1 hz]

/-- The collapsing map is the identity in degree one. -/
theorem map_shrink (a : singularCohomologyB ℝ (Manifold.FlatTorus 2) ℝ 1) :
    singularCohomologyB.map ℝ ℝ 1 shrink a = a := by
  rw [map_eq_of_eqOn (g := ContinuousMap.id _) (fun q hq => paste_of_notMem _ _ _ hq),
    singularCohomologyB.map_id]
  rfl

/-- A map into the finite part which preserves orientation does so in the coordinate. -/
theorem isOrientationPreservingAt_of_model {ψ : ℂ → ℂ} {z : ℂ} (hψ : ContinuousAt ψ z)
    (h : Surface.PreservesOrientationAt extended.surface.orientation
      (fun w => model (ψ w : OnePoint ℂ)) z) : IsOrientationPreservingAt ψ z := by
  obtain ⟨A, hA, hd⟩ := preservesOrientationAt_model (ψ z)
  obtain ⟨A', hA', hd'⟩ := h
  let A₀ : ℂ ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := A
  let A₁ : ℂ ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := A'
  let L : ℂ ≃ₗ[ℝ] ℂ := A₀.trans A₁.symm
  have hor : _root_.Orientation.map (Fin 2) A₀ Complex.orientation =
      _root_.Orientation.map (Fin 2) A₁ Complex.orientation :=
    (_root_.Orientation.reindex ℝ _ _).injective (hA.trans hA'.symm)
  have hdet : 0 < LinearMap.det (L : ℂ →ₗ[ℝ] ℂ) := by
    refine (_root_.Orientation.map_eq_iff_det_pos Complex.orientation L
      (by simp [Complex.finrank_real_complex])).1 ?_
    have e : _root_.Orientation.map (Fin 2) L Complex.orientation =
        _root_.Orientation.map (Fin 2) A₁.symm
          (_root_.Orientation.map (Fin 2) A₀ Complex.orientation) := by
      induction Complex.orientation using Module.Ray.ind with | h v hv => rfl
    rw [e, hor]
    exact (_root_.Orientation.map (Fin 2) A₁).symm_apply_apply _
  let c : ℂ → (ClosedOrientedManifold.sphere 2).carrier := fun v => model (v : OnePoint ℂ)
  set k : ℂ → ℂ := fun v => A₁.symm (extChartAt (𝓡 2) (c (ψ z)) (c v)) with hk
  have hk1 : IsOrientationPreservingAt k (ψ z) := by
    refine (((L.toContinuousLinearEquiv : ℂ →L[ℝ] ℂ).isOrientationPreservingAt_of_det_pos
      hdet _).comp hd).congr (Filter.Eventually.of_forall fun w => ?_)
    exact congrArg A₁.symm (A₀.apply_symm_apply _)
  have hc : Continuous c := model.continuous.comp OnePoint.continuous_coe
  refine IsOrientationPreservingAt.of_comp_left (g := k) hd' hk1
    ((isOpen_extChartAt_source (c (ψ z))).preimage hc) ?_ ?_ (mem_extChartAt_source (I := 𝓡 2) (c (ψ z))) hψ
  · exact (LinearMap.toContinuousLinearMap (A₁.symm : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℂ)
      ).continuous.comp_continuousOn ((continuousOn_extChartAt _).comp hc.continuousOn
        fun v hv => hv)
  · exact fun v hv w hw e => (model.injective.comp OnePoint.coe_injective)
      ((extChartAt (𝓡 2) (c (ψ z))).injOn hv hw (A₁.symm.injective e))

section Surfaces

variable (v : singularCohomologyB ℝ (Manifold.FlatTorus 2) ℝ 1) (hv : v ≠ 0)

/-- The torus with the line of a class and no circle. -/
abbrev bare : ParametrizedSurface where
  toExtendedSurface := ⟨flatTorus, Submodule.span ℝ {v},
    ⟨_, isIntersectionForm_flatTorus_periodForm ℝ, isLagrangian_periodForm_span_singleton hv⟩⟩
  index := Empty
  disc := Empty.elim
  continuousOn_disc i := i.elim
  injOn_disc i := i.elim
  disjoint_disc i := i.elim
  preserves_disc i := i.elim

/-- The torus with the line of a class and one round hole. -/
abbrev holed : ParametrizedSurface where
  toExtendedSurface := ⟨flatTorus, Submodule.span ℝ {v},
    ⟨_, isIntersectionForm_flatTorus_periodForm ℝ, isLagrangian_periodForm_span_singleton hv⟩⟩
  index := Unit
  disc _ := disc
  continuousOn_disc _ := continuous_disc.continuousOn
  injOn_disc _ := injOn_disc_closedBall one_lt_two
  disjoint_disc i j hij := absurd (Subsingleton.elim i j) hij
  preserves_disc _ z _ := preservesOrientationAt_disc z

/-- The Riemann sphere with the unit disc as its one cap. -/
abbrev capped : ParametrizedSurface where
  toExtendedSurface := extended
  index := Unit
  disc _ w := model (w : OnePoint ℂ)
  continuousOn_disc _ := (model.continuous.comp OnePoint.continuous_coe).continuousOn
  injOn_disc _ := (model.injective.comp OnePoint.coe_injective).injOn
  disjoint_disc i j hij := absurd (Subsingleton.elim i j) hij
  preserves_disc _ z _ := preservesOrientationAt_model z

/-- The discs of the holed torus together with the capped disc. -/
def pairDisc : Unit ⊕ Unit → ℂ →
    ((holed v hv).surface.sum capped.surface).carrier :=
  Sum.elim (fun _ => Sum.inl ∘ disc) (fun _ => Sum.inr ∘ capped.disc ())

/-- The disjoint union of the holed torus and the capped disc. -/
abbrev pair : ParametrizedSurface where
  toExtendedSurface := (holed v hv).toExtendedSurface.sum capped.toExtendedSurface
  index := Unit ⊕ Unit
  disc := pairDisc v hv
  continuousOn_disc i := by
    rcases i with i | i
    · exact continuous_inl.comp_continuousOn continuous_disc.continuousOn
    · exact continuous_inr.comp_continuousOn (capped.continuousOn_disc ())
  injOn_disc i := by
    rcases i with i | i
    · exact Sum.inl_injective.comp_injOn (injOn_disc_closedBall one_lt_two)
    · exact Sum.inr_injective.comp_injOn (capped.injOn_disc ())
  disjoint_disc i j hij := by
    rcases i with i | i <;> rcases j with j | j
    · exact absurd rfl hij
    · exact disjoint_left.2 fun x ⟨w, _, hx⟩ ⟨u, _, hx'⟩ => Sum.inr_ne_inl (hx'.trans hx.symm)
    · exact disjoint_left.2 fun x ⟨w, _, hx⟩ ⟨u, _, hx'⟩ => Sum.inl_ne_inr (hx'.trans hx.symm)
    · exact absurd rfl hij
  preserves_disc i z hz := by
    rcases i with i | i
    · exact (preservesOrientationAt_disc z).inl
    · exact (capped.preserves_disc () z hz).inr

/-- The coordinate of a point of the sphere, `0` at infinity. -/
def coord (p : S2) : ℂ := (model.symm p).elim 0 id

theorem coord_model (z : ℂ) : coord (model (z : OnePoint ℂ)) = z := by
  simp [coord]

/-- On the disc the plug is the identity, on the sphere it is `u ↦ -1/u` into the disc. -/
def plug : (pair v hv).surface.carrier → Manifold.FlatTorus 2 :=
  Sum.elim id fun p => disc (coord (negate (invert p)))

theorem mem_body_inl (q : Manifold.FlatTorus 2) :
    (Sum.inl q : (pair v hv).surface.carrier) ∈ (pair v hv).body ↔
      q ∉ disc '' ball 0 1 := by
  simp only [ParametrizedSurface.body]
  refine not_congr (mem_iUnion.trans ⟨?_, fun ⟨z, hz, h⟩ => ⟨(.inl () : Unit ⊕ Unit), z, hz, congrArg Sum.inl h⟩⟩)
  rintro ⟨i | i, z, hz, h⟩
  · exact ⟨z, hz, Sum.inl_injective h⟩
  · exact absurd h Sum.inr_ne_inl

theorem mem_body_inr (p : S2) :
    (Sum.inr p : (pair v hv).surface.carrier) ∈ (pair v hv).body ↔ height p ≤ 0 := by
  obtain ⟨x, rfl⟩ := model.surjective p
  have key : (Sum.inr (model x) : (pair v hv).surface.carrier) ∈ (pair v hv).body ↔
      ∀ z ∈ ball (0 : ℂ) 1, (z : OnePoint ℂ) ≠ x := by
    simp only [ParametrizedSurface.body]
    refine Iff.trans (not_congr mem_iUnion) (not_exists.trans
      ⟨fun h z hz e => h (.inr () : Unit ⊕ Unit) ⟨z, hz, congrArg (fun y => Sum.inr (model y)) e⟩, ?_⟩)
    rintro h (i | i) ⟨z, hz, e⟩
    · exact Sum.inl_ne_inr e
    · exact h z hz (model.injective (Sum.inr_injective e))
  rw [key]
  induction x using OnePoint.rec with
  | infty => simp [height_model_infty]
  | coe u =>
    rw [← not_lt, height_model_pos]
    exact ⟨fun h hu => h u (by simpa using hu) rfl,
      fun h z hz e => h (OnePoint.coe_injective e ▸ mem_ball_zero_iff.1 hz)⟩

/-- A point of the capped disc is sent into the disc by its coordinate. -/
theorem exists_coord {p : S2} (hp : height p ≤ 0) :
    ∃ z : ℂ, ‖z‖ ≤ 1 ∧ negate (invert p) = model (z : OnePoint ℂ) ∧
      plug v hv (Sum.inr p) = disc z := by
  have h : 0 ≤ height (negate (invert p)) := by
    rw [height_negate, height_invert]; linarith
  obtain ⟨x, hx⟩ := model.surjective (negate (invert p))
  induction x using OnePoint.rec with
  | infty => rw [← hx, height_model_infty] at h; norm_num at h
  | coe z =>
    exact ⟨z, (height_model_nonneg z).1 (hx ▸ h), hx.symm,
      congrArg disc ((congrArg coord hx.symm).trans (coord_model z))⟩

theorem invert_negate_model_of_norm {w : ℂ} (hw : ‖w‖ = 1) :
    negate (invert (model ((-starRingEnd ℂ w : ℂ) : OnePoint ℂ))) = model (w : OnePoint ℂ) := by
  have hne : -starRingEnd ℂ w ≠ 0 := by
    rw [← norm_pos_iff]; simp [hw]
  rw [invert_model hne, negate_model]
  congr 2
  rw [Complex.inv_eq_conj (by simpa using hw)]
  simp

theorem continuousOn_plug : ContinuousOn (plug v hv) (pair v hv).body := by
  have hD : ContinuousOn (fun p : S2 => disc (coord p)) (range fun z : ℂ => model (z : OnePoint ℂ)) := by
    rintro _ ⟨z, rfl⟩
    refine ContinuousAt.continuousWithinAt (continuous_disc.continuousAt.comp ?_)
    change ContinuousAt ((fun x : OnePoint ℂ => x.elim 0 id) ∘ model.symm) _
    refine ContinuousAt.comp ?_ model.symm.continuous.continuousAt
    rw [model.symm_apply_apply]
    exact OnePoint.continuousAt_coe.2 continuousAt_id
  intro x hx
  rcases x with q | p
  · refine ContinuousAt.continuousWithinAt ?_
    refine (Topology.IsOpenEmbedding.inl.continuousAt_iff).1 ?_
    exact continuousAt_id
  · obtain ⟨z, -, hz, -⟩ := exists_coord v hv ((mem_body_inr v hv p).1 hx)
    refine ContinuousAt.continuousWithinAt ?_
    refine (Topology.IsOpenEmbedding.inr.continuousAt_iff).1 ?_
    have hr : range (fun z : ℂ => model (z : OnePoint ℂ)) ∈ 𝓝 (negate (invert p)) :=
      (model.isOpenEmbedding.comp OnePoint.isOpenEmbedding_coe).isOpen_range.mem_nhds
        ⟨z, hz.symm⟩
    exact ContinuousAt.comp (f := fun p => negate (invert p)) (hD.continuousAt hr)
      (negate.continuous.comp invert.continuous).continuousAt

theorem image_plug : plug v hv '' (pair v hv).body = univ := by
  refine eq_univ_of_forall fun q => ?_
  by_cases hq : q ∈ disc '' ball 0 1
  · obtain ⟨z, hz, rfl⟩ := hq
    let p₀ : S2 := negate.symm (model (z : OnePoint ℂ))
    have hp₀ : negate p₀ = model (z : OnePoint ℂ) := negate.apply_symm_apply _
    refine ⟨Sum.inr (invert.symm p₀), (mem_body_inr v hv _).2 ?_, ?_⟩
    · have h : 0 ≤ height (negate p₀) :=
        hp₀.symm ▸ (height_model_nonneg z).2 (mem_ball_zero_iff.1 hz).le
      have h' := height_invert (invert.symm p₀)
      rw [invert.apply_symm_apply] at h'
      rw [height_negate] at h
      linarith
    · exact congrArg disc ((congrArg coord
        ((congrArg negate (invert.apply_symm_apply p₀)).trans hp₀)).trans (coord_model z))
  · exact ⟨Sum.inl q, (mem_body_inl v hv q).2 hq, rfl⟩

/-- The point of the torus circle at `w` and that of the capped disc at `-conj w`, and no other
two points of the body, go to one point. -/
theorem plug_eq_iff {x y : (pair v hv).surface.carrier} (hx : x ∈ (pair v hv).body)
    (hy : y ∈ (pair v hv).body) :
    plug v hv x = plug v hv y ↔ x = y ∨
      (∃ w ∈ sphere (0 : ℂ) 1, x = (pair v hv).disc (.inl ()) w ∧
        y = (pair v hv).disc (.inr ()) (-starRingEnd ℂ w)) ∨
      ∃ w ∈ sphere (0 : ℂ) 1, y = (pair v hv).disc (.inl ()) w ∧
        x = (pair v hv).disc (.inr ()) (-starRingEnd ℂ w) := by
  have hseam : ∀ (q : Manifold.FlatTorus 2) (p : S2), q ∉ disc '' ball 0 1 → height p ≤ 0 →
      (plug v hv (Sum.inl q) = plug v hv (Sum.inr p) ↔
        ∃ w ∈ sphere (0 : ℂ) 1, q = disc w ∧
          p = model ((-starRingEnd ℂ w : ℂ) : OnePoint ℂ)) := by
    intro q p hq hp
    obtain ⟨z, hz, hm, e⟩ := exists_coord v hv hp
    constructor
    · intro h
      rw [e] at h
      change q = disc z at h
      have hz1 : ‖z‖ = 1 := le_antisymm hz (not_lt.1 fun hlt => hq ⟨z, by simpa using hlt, h.symm⟩)
      refine ⟨z, by simpa using hz1, h, invert.injective (negate.injective ?_)⟩
      rw [hm, invert_negate_model_of_norm hz1]
    · rintro ⟨w, hw, rfl, rfl⟩
      change disc w = disc (coord _)
      rw [invert_negate_model_of_norm (by simpa using hw), coord_model]
  rcases x with q | p <;> rcases y with q' | p'
  · constructor
    · exact fun h => Or.inl (congrArg Sum.inl h)
    · rintro (h | ⟨w, -, -, h⟩ | ⟨w, -, -, h⟩)
      · exact congrArg (plug v hv) h
      all_goals exact absurd h Sum.inl_ne_inr
  · rw [hseam q p' ((mem_body_inl v hv q).1 hx) ((mem_body_inr v hv p').1 hy)]
    constructor
    · rintro ⟨w, hw, h1, h2⟩
      exact Or.inr (Or.inl ⟨w, hw, congrArg Sum.inl h1, congrArg Sum.inr h2⟩)
    · rintro (h | ⟨w, hw, h1, h2⟩ | ⟨w, -, h1, -⟩)
      · exact absurd h Sum.inl_ne_inr
      · exact ⟨w, hw, Sum.inl_injective h1, Sum.inr_injective h2⟩
      · exact absurd h1 Sum.inr_ne_inl
  · rw [eq_comm, hseam q' p ((mem_body_inl v hv q').1 hy) ((mem_body_inr v hv p).1 hx)]
    constructor
    · rintro ⟨w, hw, h1, h2⟩
      exact Or.inr (Or.inr ⟨w, hw, congrArg Sum.inl h1, congrArg Sum.inr h2⟩)
    · rintro (h | ⟨w, -, h1, -⟩ | ⟨w, hw, h1, h2⟩)
      · exact absurd h Sum.inr_ne_inl
      · exact absurd h1 Sum.inr_ne_inl
      · exact ⟨w, hw, Sum.inl_injective h1, Sum.inr_injective h2⟩
  · constructor
    · intro h
      obtain ⟨z, hz, hm, e⟩ := exists_coord v hv ((mem_body_inr v hv p).1 hx)
      obtain ⟨z', hz', hm', e'⟩ := exists_coord v hv ((mem_body_inr v hv p').1 hy)
      rw [e, e'] at h
      obtain rfl := injOn_disc_closedBall one_lt_two (by simpa using hz) (by simpa using hz') h
      exact Or.inl (congrArg Sum.inr (invert.injective (negate.injective (hm.trans hm'.symm))))
    · rintro (h | ⟨w, -, h, -⟩ | ⟨w, -, h, -⟩)
      · exact congrArg (plug v hv) h
      all_goals exact absurd h Sum.inr_ne_inl

/-- The caps of the pair. -/
theorem mem_caps (i : Unit ⊕ Unit) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    (pair v hv).disc i z ∈ (pair v hv).disc (.inl ()) '' closedBall 0 1 ∪
      (pair v hv).disc (.inr ()) '' closedBall 0 1 := by
  rcases i with i | i
  · exact Or.inl ⟨z, hz, rfl⟩
  · exact Or.inr ⟨z, hz, rfl⟩

/-- The map of the pair which collapses both caps to one point. -/
def unplug : C((pair v hv).surface.carrier, Manifold.FlatTorus 2) :=
  ⟨Sum.elim shrink fun _ => disc 0, shrink.continuous.sumElim continuous_const⟩

/-- Both caps go to the centre. -/
theorem unplug_disc (i : Unit ⊕ Unit) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    unplug v hv ((pair v hv).disc i z) = disc 0 := by
  rcases i with i | i
  · exact shrink_disc hz
  · rfl

/-- A line of classes is not the whole of the classes of degree one. -/
theorem span_windingClassOne_ne_top :
    Submodule.span ℝ {windingClassOne ℝ} ≠ ⊤ := by
  intro h
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1
    (h.symm ▸ Submodule.mem_top : windingClassTwo ℝ ∈ Submodule.span ℝ {windingClassOne ℝ})
  have h2 := periodForm_windingClassOne_windingClassTwo ℝ
  rw [← hc, map_smul, periodForm_self, smul_zero] at h2
  exact zero_ne_one h2

/-- Off the open caps the plug preserves orientation. -/
theorem preserves_plug {φ : ℂ → (pair v hv).surface.carrier} {z : ℂ}
    (hz : φ z ∈ (pair v hv).body) (hc : ContinuousAt φ z)
    (h : Surface.PreservesOrientationAt (pair v hv).surface.orientation φ z) :
    Surface.PreservesOrientationAt flatTorus.orientation (plug v hv ∘ φ) z := by
  cases hz' : φ z with
  | inl q =>
    have hev : ∀ᶠ w in 𝓝 z, φ w ∈ range Sum.inl :=
      hc.preimage_mem_nhds (isOpen_range_inl.mem_nhds (by rw [hz']; exact mem_range_self q))
    let ψ : ℂ → (holed v hv).surface.carrier := fun w => Sum.elim id (fun _ => q) (φ w)
    have hψ : φ =ᶠ[𝓝 z] Sum.inl ∘ ψ := hev.mono fun w ⟨r, hr⟩ => by
      change φ w = Sum.inl (Sum.elim id (fun _ => q) (φ w))
      rw [← hr]; rfl
    obtain ⟨A, hA, hd⟩ := h.congr hψ
    have hψo : Surface.PreservesOrientationAt flatTorus.orientation ψ z :=
      ⟨A, hA, hd.congr (Filter.Eventually.of_forall fun w =>
        congrArg _ extChartAt_inl_apply)⟩
    exact hψo.congr (hψ.mono fun w hw => (congrArg (plug v hv) hw).symm)
  | inr p =>
    rw [hz'] at hz
    obtain ⟨z₀, -, hm, -⟩ := exists_coord v hv ((mem_body_inr v hv p).1 hz)
    have hev : ∀ᶠ w in 𝓝 z, φ w ∈ range Sum.inr :=
      hc.preimage_mem_nhds (isOpen_range_inr.mem_nhds (by rw [hz']; exact mem_range_self p))
    let ψ : ℂ → capped.surface.carrier := fun w => Sum.elim (fun _ => p) id (φ w)
    have hψ : φ =ᶠ[𝓝 z] Sum.inr ∘ ψ := hev.mono fun w ⟨r, hr⟩ => by
      change φ w = Sum.inr (Sum.elim (fun _ => p) id (φ w))
      rw [← hr]; rfl
    have hψc : ContinuousAt ψ z := (continuous_const.sumElim continuous_id).continuousAt.comp hc
    have hψo : Surface.PreservesOrientationAt capped.surface.orientation ψ z := by
      obtain ⟨A, hA, hd⟩ := h.congr hψ
      exact ⟨A, hA, hd.congr (Filter.Eventually.of_forall fun w =>
        congrArg _ extChartAt_inr_apply)⟩
    have hχo := (hψo.comp_homeomorph hψc preserves_invert).comp_homeomorph
      (invert.continuous.continuousAt.comp hψc) preserves_negate
    have hp : ψ z = p := by simp [ψ, hz']
    set χ : ℂ → S2 := negate ∘ invert ∘ ψ with hχ
    have hχc : ContinuousAt χ z :=
      negate.continuous.continuousAt.comp (invert.continuous.continuousAt.comp hψc)
    have hχz : χ z = model (z₀ : OnePoint ℂ) :=
      (congrArg (fun q : S2 => negate (invert q)) hp).trans hm
    have hcc : ContinuousAt coord (χ z) := by
      rw [hχz]
      change ContinuousAt ((fun x : OnePoint ℂ => x.elim 0 id) ∘ model.symm) _
      refine ContinuousAt.comp ?_ model.symm.continuous.continuousAt
      rw [model.symm_apply_apply]
      exact OnePoint.continuousAt_coe.2 continuousAt_id
    have hχev : χ =ᶠ[𝓝 z] fun w => model (coord (χ w) : OnePoint ℂ) := by
      have hr : range (fun v : ℂ => model (v : OnePoint ℂ)) ∈ 𝓝 (χ z) :=
        (model.isOpenEmbedding.comp OnePoint.isOpenEmbedding_coe).isOpen_range.mem_nhds
          ⟨z₀, hχz.symm⟩
      filter_upwards [hχc.preimage_mem_nhds hr] with w ⟨u, hu⟩
      rw [← hu, coord_model]
    have hco := isOrientationPreservingAt_of_model (hcc.comp hχc)
      ((show Surface.PreservesOrientationAt capped.surface.orientation χ z from hχo).congr hχev)
    exact ((preservesOrientationAt_disc _).comp_right hco).congr
      (hψ.mono fun w hw => (congrArg (plug v hv) hw).symm)

end Surfaces

end BordismB.TorusPlug
