/-
Slides of the disc with legs and discs drawn above the legs by turned products.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Pattern.Embeddings
import Canon.Bridge.Proofs.FactorizationHomology.Pattern.SteadyJoin

/-!
# Slides and boxes

A slide moves every column of the disc with legs to a column weakly to its left, increasingly in
both coordinates, and fixes the legs; it is a positive open embedding of the surface in itself.  A
box is a turned product of increasing maps of the squeezed plane; one above the legs is a disc of
the surface.

## Main definitions

* `FactorizationHomology.Bridge.Slide`, `Slide.map`: the slides and their maps of the surface.
* `FactorizationHomology.Bridge.Box`, `Box.disc`: the boxes and their discs.

## Main results

* `Slide.isLeftward_map`, `Slide.exists_of_map_eq_discMap`.
* `Box.isAxisRightward`.
-/

open Set Canon Canon.GluingPattern Topology Complex
open scoped unitInterval

noncomputable section

namespace FactorizationHomology.Bridge

/-- The radial identification of the open disc with the plane preserves orientation. -/
theorem isPlaneOrientationPreservingAt_spread {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    IsPlaneOrientationPreservingAt (OpenPartialHomeomorph.univUnitBall (E := ℂ)).symm z := by
  set s := OpenPartialHomeomorph.univUnitBall (E := ℂ) with hs
  have hsd : Differentiable ℝ s :=
    (OpenPartialHomeomorph.contDiff_univUnitBall (n := 1)).differentiable (by simp)
  have hzd : DifferentiableAt ℝ s.symm z :=
    ((OpenPartialHomeomorph.contDiffOn_univUnitBall_symm (n := 1)).differentiableOn
      one_ne_zero).differentiableAt (Metric.isOpen_ball.mem_nhds hz)
  have hsq : 0 < LinearMap.det (fderiv ℝ s (s.symm z) : ℂ →ₗ[ℝ] ℂ) := by
    have := isPlaneEmbedding_squeeze_one.det_pos (s.symm z)
    rwa [squeeze_one_eq] at this
  have h1 : fderiv ℝ (s ∘ s.symm) z = ContinuousLinearMap.id ℝ ℂ := by
    rw [Filter.EventuallyEq.fderiv_eq (f := id) ?_, fderiv_id]
    filter_upwards [Metric.isOpen_ball.mem_nhds hz] with v hv using s.right_inv hv
  rw [fderiv_comp z (hsd _) hzd] at h1
  have h2 := congrArg (fun L : ℂ →L[ℝ] ℂ => LinearMap.det (L : ℂ →ₗ[ℝ] ℂ)) h1
  simp only [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp,
    show ((ContinuousLinearMap.id ℝ ℂ : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) = LinearMap.id from rfl,
    LinearMap.det_id] at h2
  have hdet : 0 < LinearMap.det (fderiv ℝ s.symm z : ℂ →ₗ[ℝ] ℂ) :=
    pos_of_mul_pos_right (h2 ▸ zero_lt_one) hsq.le
  refine (Canon.StringNet.PlanarWords.isPlaneOrientationPreservingAt_iff_det_pos
    (A := (LinearMap.equivOfDetNeZero _ hdet.ne').toContinuousLinearEquiv)
    (hzd.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun v => rfl)) ?_).2 hdet
  filter_upwards [Metric.isOpen_ball.mem_nhds hz] with v hv
  exact s.symm.continuousAt hv

/-- A map of the disc with legs which moves columns left, increasingly, and fixes the legs. -/
structure Slide (n : ℕ) where
  /-- The move of the columns. -/
  column : ℝ → ℝ
  /-- The move inside a column. -/
  height : ℝ → ℝ → ℝ
  continuous_column : Continuous column
  continuous_height : Continuous fun q : ℝ × ℝ => height q.1 q.2
  strictMono_column : StrictMono column
  strictMono_height : ∀ x, StrictMono (height x)
  column_le : ∀ x, column x ≤ x
  column_eq : ∀ {x : ℝ}, x ≤ 4 * n → column x = x
  height_eq : ∀ {x y : ℝ}, x ≤ 4 * n → y ≤ 0 → height x y = y
  height_pos : ∀ {x y : ℝ}, 0 < y → 0 < height x y

namespace Slide

variable {n : ℕ} (S : Slide n)

/-- The map of the plane of a slide. -/
def plane (z : ℂ) : ℂ :=
  ⟨S.column z.re, S.height z.re z.im⟩

theorem plane_eq : S.plane = fun z : ℂ =>
    ((S.column z.re : ℝ) : ℂ) + ((S.height z.re z.im : ℝ) : ℂ) * Complex.I :=
  funext fun z => Complex.ext (by simp [plane]) (by simp [plane])

theorem continuous_plane : Continuous S.plane := by
  rw [S.plane_eq]
  exact (continuous_ofReal.comp (S.continuous_column.comp continuous_re)).add
    ((continuous_ofReal.comp
      (S.continuous_height.comp (continuous_re.prodMk continuous_im))).mul continuous_const)

theorem injective_plane : Function.Injective S.plane := fun z w h => by
  obtain ⟨hr, hi⟩ := Complex.ext_iff.1 h
  simp only [plane] at hr hi
  have hre := S.strictMono_column.injective hr
  rw [hre] at hi
  exact Complex.ext hre ((S.strictMono_height _).injective hi)

theorem isPlaneOrientationPreservingAt_plane (p : ℂ) :
    IsPlaneOrientationPreservingAt S.plane p := by
  refine isPlaneOrientationPreservingAt_of_isotopy
    (fun t z => ((1 - t : ℝ) : ℂ) * z + ((t : ℝ) : ℂ) * S.plane z) ?_ (fun t ht => ?_) ?_ ?_ p
  · have := S.continuous_plane
    fun_prop
  · obtain ⟨h₀, h₁⟩ := ht
    rcases h₁.eq_or_lt with rfl | h₁
    · exact fun z w h => S.injective_plane (by simpa using h)
    have key : ∀ f : ℝ → ℝ, StrictMono f → StrictMono fun x => (1 - t) * x + t * f x :=
      fun f hf x y hxy => add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hxy (by linarith))
        (mul_le_mul_of_nonneg_left (hf.monotone hxy.le) h₀)
    intro z w h
    obtain ⟨hr, hi⟩ := Complex.ext_iff.1 h
    simp only [plane, add_re, add_im, re_ofReal_mul, im_ofReal_mul] at hr hi
    have hre := (key _ S.strictMono_column).injective hr
    rw [hre] at hi
    exact Complex.ext hre ((key _ (S.strictMono_height w.re)).injective hi)
  · funext z
    simp
  · funext z
    simp

theorem re_le_of_mem {z : ℂ} (hz : z ∈ gluingDisc n) (hy : z.im ≤ 0) : z.re ≤ 4 * n := by
  obtain ⟨k, ⟨-, hk⟩, -, -⟩ := mem_iUnion.1 (hz.resolve_left (not_lt.2 hy))
  have : ((k : ℕ) : ℝ) + 1 ≤ 2 * n := by exact_mod_cast k.2
  linarith

theorem plane_of_im_nonpos {z : ℂ} (hz : z ∈ gluingDisc n) (hy : z.im ≤ 0) : S.plane z = z :=
  Complex.ext (S.column_eq (re_le_of_mem hz hy)) (S.height_eq (re_le_of_mem hz hy) hy)

theorem plane_mem (z : gluingDisc n) : S.plane z ∈ gluingDisc n := by
  rcases lt_or_ge 0 (z : ℂ).im with h | h
  · exact Or.inl (S.height_pos h)
  · rw [S.plane_of_im_nonpos z.2 h]
    exact z.2

/-- The map of the disc with legs. -/
def move (z : gluingDisc n) : gluingDisc n :=
  ⟨S.plane z, S.plane_mem z⟩

theorem coe_move (z : gluingDisc n) : (S.move z : ℂ) = S.plane z :=
  rfl

theorem continuous_move : Continuous S.move :=
  (S.continuous_plane.comp continuous_subtype_val).subtype_mk _

theorem injective_move : Function.Injective S.move := fun _ _ h =>
  Subtype.ext (S.injective_plane (congrArg Subtype.val h))

theorem isOpenEmbedding_move : IsOpenEmbedding S.move := by
  refine .of_continuous_injective_isOpenMap S.continuous_move S.injective_move fun V hV => ?_
  refine (isOpen_gluingDisc n).isOpenEmbedding_subtypeVal.isOpen_iff_image_isOpen.2 ?_
  rw [← image_comp, show Subtype.val ∘ S.move = S.plane ∘ Subtype.val from rfl, image_comp]
  exact Canon.isOpen_image_of_continuousOn_injOn
    ((isOpen_gluingDisc n).isOpenEmbedding_subtypeVal.isOpenMap _ hV)
    S.continuous_plane.continuousOn S.injective_plane.injOn

variable (Q : Canon.GluingPattern n)

theorem move_eq_of_bandMap_eq_discMap {i : Fin n} {w : handleBand} {z : gluingDisc n}
    (e : Q.bandMap (i, w) = Q.discMap z) : S.move z = z := by
  refine Subtype.ext (S.plane_of_im_nonpos z.2 ?_)
  rcases Q.bandMap_eq_discMap_iff.1 e with ⟨h, e'⟩ | ⟨h, e'⟩ <;>
    simp [e', lowerEnd, upperEnd] <;> linarith [w.2.2.1, w.2.2.2]

/-- The map of the surface, leaving the bands fixed. -/
def mapFun : Q.Surface → Q.Surface :=
  Quot.lift (Sum.elim (fun z => Q.discMap (S.move z)) fun p => Q.bandMap p) (by
    rintro _ _ ⟨i, w, z, rfl, rfl, e⟩
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [S.move_eq_of_bandMap_eq_discMap Q (Q.bandMap_eq_discMap_iff.2 e)]
    exact Q.bandMap_eq_discMap_iff.2 e)

theorem continuous_mapFun {X : Type*} [TopologicalSpace X] (F : X → Slide n)
    (hF : Continuous fun q : X × ℂ => (F q.1).plane q.2) :
    Continuous fun q : X × Q.Surface => (F q.1).mapFun Q q.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨t, x⟩ => ?_
  rcases Q.exists_discMap_or_bandMap x with ⟨z, rfl⟩ | ⟨i, w, rfl⟩
  · refine (IsOpenEmbedding.id.prodMap Q.isOpenEmbedding_discMap).continuousAt_iff.1
      (Continuous.continuousAt (x := (t, z)) ?_)
    exact Q.discMap.continuous.comp
      ((hF.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _)
  · refine (IsOpenEmbedding.id.prodMap Q.isOpenEmbedding_bandMap).continuousAt_iff.1
      (Continuous.continuousAt (x := (t, (i, w))) ?_)
    exact Q.bandMap.continuous.comp continuous_snd

/-- The map of the surface of a slide. -/
def map : C(Q.Surface, Q.Surface) :=
  ⟨S.mapFun Q, (continuous_mapFun Q (fun _ : Unit => S)
    (S.continuous_plane.comp continuous_snd)).comp
      ((continuous_const (y := ())).prodMk continuous_id)⟩

theorem map_discMap (z : gluingDisc n) : S.map Q (Q.discMap z) = Q.discMap (S.move z) :=
  rfl

theorem map_bandMap (p : Fin n × handleBand) : S.map Q (Q.bandMap p) = Q.bandMap p :=
  rfl

theorem continuous_map {X : Type*} [TopologicalSpace X] (F : X → Slide n)
    (hF : Continuous fun q : X × ℂ => (F q.1).plane q.2) : Continuous fun t => (F t).map Q :=
  ContinuousMap.continuous_of_continuous_uncurry _ (continuous_mapFun Q F hF)

theorem isOpenEmbedding_map : IsOpenEmbedding (S.map Q) := by
  refine .of_continuous_injective_isOpenMap (S.map Q).continuous ?_ fun U hU => ?_
  · have key : ∀ z p, Q.discMap (S.move z) = Q.bandMap p → Q.discMap z = Q.bandMap p :=
      fun z p e => by
        rwa [← S.injective_move (S.move_eq_of_bandMap_eq_discMap Q e.symm)]
    intro x y e
    rcases Q.exists_discMap_or_bandMap x with ⟨z, rfl⟩ | ⟨i, w, rfl⟩ <;>
      rcases Q.exists_discMap_or_bandMap y with ⟨z', rfl⟩ | ⟨j, v, rfl⟩
    · exact congrArg Q.discMap (S.injective_move (Q.discMap_injective e))
    · exact key z _ e
    · exact (key z' _ e.symm).symm
    · exact e
  · have e : S.map Q '' U =
        Q.discMap '' (S.move '' (Q.discMap ⁻¹' U)) ∪ Q.bandMap '' (Q.bandMap ⁻¹' U) := by
      refine Subset.antisymm ?_ (union_subset ?_ ?_)
      · rintro _ ⟨x, hx, rfl⟩
        rcases Q.exists_discMap_or_bandMap x with ⟨z, rfl⟩ | ⟨i, w, rfl⟩
        · exact .inl ⟨_, ⟨z, hx, rfl⟩, rfl⟩
        · exact .inr ⟨_, hx, rfl⟩
      · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        exact ⟨_, hz, rfl⟩
      · rintro _ ⟨p, hp, rfl⟩
        exact ⟨_, hp, rfl⟩
    rw [e]
    exact (Q.isOpenEmbedding_discMap.isOpenMap _ (S.isOpenEmbedding_move.isOpenMap _
      (hU.preimage Q.discMap.continuous))).union
        (Q.isOpenEmbedding_bandMap.isOpenMap _ (hU.preimage Q.bandMap.continuous))

theorem isPositiveAt_map_comp {f : ℂ → Q.Surface} {p : ℂ}
    (hh : Q.orientation.IsPositiveAt f p) :
    Q.orientation.IsPositiveAt (fun u => S.map Q (f u)) p := by
  have hc := hh.2.1
  rcases Q.exists_discMap_or_bandMap (f p) with ⟨z, hz⟩ | ⟨i, w, hw⟩
  · have hps : f p ∈ Q.discChart.source := by
      rw [discChart, planeChart_source]
      exact ⟨z, hz⟩
    have hf : IsPlaneOrientationPreservingAt (Q.discChart ∘ f) p :=
      hh.2.2 _ (mem_insert _ _) hps
    have hfc : ContinuousAt (Q.discChart ∘ f) p := (Q.discChart.continuousAt hps).comp hc
    have hg : IsPlaneOrientationPreservingAt (S.plane ∘ (Q.discChart ∘ f)) p :=
      SurfaceOrientation.IsPositiveAt.preserves
        ((SurfaceOrientation.isPositiveAt_plane S.continuous_plane.continuousAt
          (S.isPlaneOrientationPreservingAt_plane _)).comp hf hfc Filter.univ_mem
            S.continuous_plane.continuousOn S.injective_plane.injOn)
    have hp' : (S.plane ∘ (Q.discChart ∘ f)) p ∈ gluingDisc n := by
      rw [Function.comp_apply, Function.comp_apply, ← hz, discChart, planeChart_apply]
      exact S.plane_mem z
    refine (Q.isPositiveAt_discChart_symm_comp hg
      (S.continuous_plane.continuousAt.comp hfc) hp').congr ?_
    filter_upwards [hc.eventually (Q.discChart.open_source.eventually_mem hps)] with u hu
    obtain ⟨z', hz'⟩ : f u ∈ range Q.discMap := by
      rwa [discChart, planeChart_source] at hu
    simp only [Function.comp_apply, ← hz']
    rw [show Q.discChart (Q.discMap z') = (z' : ℂ) from planeChart_apply _ _ z']
    exact Q.discChart_symm_apply (S.move z')
  · refine hh.congr ?_
    filter_upwards [hc.eventually ((Q.isOpenEmbedding_bandMap.isOpen_range).eventually_mem
      ⟨_, hw⟩)] with u hu
    obtain ⟨q, hq⟩ := hu
    rw [← hq]
    rfl

theorem position_map {x : Q.Surface} (hx : 0 < (Q.position x).im) :
    Q.position (S.map Q x) = S.plane (Q.position x) := by
  have e : x = Q.discMap ⟨Q.position x, Or.inl hx⟩ := Q.injective_position rfl
  rw [e, map_discMap]
  rfl

theorem isLeftward_map : IsLeftward Q (S.map Q) := by
  refine ⟨fun x hx => ?_, fun x y hx hy h => ?_⟩
  · rw [S.position_map Q hx]
    exact ⟨S.height_pos hx, S.column_le _⟩
  · rw [S.position_map Q hx, S.position_map Q hy]
    exact S.strictMono_column.monotone h

/-- A point above the legs in the image comes from a point above the legs. -/
theorem exists_of_map_eq_discMap {x : Q.Surface} {u : gluingDisc n} (hu : 0 < (u : ℂ).im)
    (h : S.map Q x = Q.discMap u) : ∃ z : ℂ, 0 < z.im ∧ S.plane z = u := by
  rcases Q.exists_discMap_or_bandMap x with ⟨z, rfl⟩ | ⟨i, w, rfl⟩
  · have e := congrArg Subtype.val (Q.discMap_injective h)
    refine ⟨z, not_le.1 fun hz => ?_, e⟩
    rw [coe_move, S.plane_of_im_nonpos z.2 hz] at e
    rw [← e] at hu
    exact hu.not_ge hz
  · rcases Q.bandMap_eq_discMap_iff.1 h with ⟨hw, e⟩ | ⟨hw, e⟩ <;>
      simp [e, lowerEnd, upperEnd] at hu <;> linarith [w.2.2.1, w.2.2.2]

end Slide

/-- The radial squeeze increases along the axis. -/
theorem strictMono_squeeze_axis (k : ℝ) : StrictMono fun x : ℝ => (√(1 + (k * x) ^ 2))⁻¹ * x := by
  intro x y hxy
  have hx : (0 : ℝ) < √(1 + (k * x) ^ 2) := by positivity
  have hy : (0 : ℝ) < √(1 + (k * y) ^ 2) := by positivity
  simp only [inv_mul_eq_div]
  rw [div_lt_div_iff₀ hx hy]
  have hx2 : √(1 + (k * x) ^ 2) ^ 2 = 1 + (k * x) ^ 2 := Real.sq_sqrt (by positivity)
  have hy2 : √(1 + (k * y) ^ 2) ^ 2 = 1 + (k * y) ^ 2 := Real.sq_sqrt (by positivity)
  rcases le_or_gt 0 x with h | h
  · refine lt_of_pow_lt_pow_left₀ 2 (mul_nonneg (h.trans hxy.le) hx.le) ?_
    rw [mul_pow x, mul_pow y, hx2, hy2]
    nlinarith [mul_self_lt_mul_self h hxy]
  · rcases le_or_gt 0 y with h' | h'
    · exact (mul_neg_of_neg_of_pos h hy).trans_le (mul_nonneg h' hx.le)
    · have : (-y * √(1 + (k * x) ^ 2)) ^ 2 < (-x * √(1 + (k * y) ^ 2)) ^ 2 := by
        rw [mul_pow (-y), mul_pow (-x), hx2, hy2]
        nlinarith
      have := lt_of_pow_lt_pow_left₀ 2 (mul_nonneg (by linarith) hy.le) this
      linarith

/-- A turned product of increasing maps of the squeezed plane. -/
structure Box where
  /-- The centre of the turn. -/
  centre : ℂ
  /-- The angle of the turn. -/
  angle : ℝ
  /-- The strength of the squeeze. -/
  strength : ℝ
  /-- The map along the axis. -/
  along : ℝ → ℝ
  /-- The map across the axis. -/
  across : ℝ → ℝ
  continuous_along : Continuous along
  continuous_across : Continuous across
  strictMono_along : StrictMono along
  strictMono_across : StrictMono across

namespace Box

variable {n : ℕ} (B : Box)

/-- The map of the plane of a box. -/
def plane (v : ℂ) : ℂ :=
  B.centre + Complex.exp ((B.angle : ℂ) * Complex.I) *
    (((B.along (squeeze B.strength v).re : ℝ) : ℂ) +
      ((B.across (squeeze B.strength v).im : ℝ) : ℂ) * Complex.I)

/-- Boxes with continuous data have continuous maps. -/
theorem continuous_plane_family {X : Type*} [TopologicalSpace X] (F : X → Box)
    (hc : Continuous fun t => (F t).centre) (ha : Continuous fun t => (F t).angle)
    (hk : Continuous fun t => (F t).strength)
    (hl : Continuous fun q : X × ℝ => (F q.1).along q.2)
    (hx : Continuous fun q : X × ℝ => (F q.1).across q.2) :
    Continuous fun q : X × ℂ => (F q.1).plane q.2 := by
  have h : Continuous fun q : X × ℂ => squeeze (F q.1).strength q.2 :=
    continuous_squeeze (hk.comp continuous_fst) continuous_snd
  have h1 : Continuous fun q : X × ℂ => Complex.exp (((F q.1).angle : ℂ) * Complex.I) :=
    Complex.continuous_exp.comp ((continuous_ofReal.comp (ha.comp continuous_fst)).mul
      continuous_const)
  have h2 : Continuous fun q : X × ℂ => (F q.1).along (squeeze (F q.1).strength q.2).re :=
    hl.comp (f := fun q : X × ℂ => (q.1, (squeeze (F q.1).strength q.2).re))
      (continuous_fst.prodMk (continuous_re.comp h))
  have h3 : Continuous fun q : X × ℂ => (F q.1).across (squeeze (F q.1).strength q.2).im :=
    hx.comp (f := fun q : X × ℂ => (q.1, (squeeze (F q.1).strength q.2).im))
      (continuous_fst.prodMk (continuous_im.comp h))
  have h4 : Continuous fun q : X × ℂ => (F q.1).centre := hc.comp continuous_fst
  simp only [plane]
  exact h4.add (h1.mul ((continuous_ofReal.comp h2).add
    ((continuous_ofReal.comp h3).mul continuous_const)))

theorem continuous_plane : Continuous B.plane := by
  have h := continuous_plane_family (fun _ : Unit => B) continuous_const continuous_const
    continuous_const (B.continuous_along.comp continuous_snd)
    (B.continuous_across.comp continuous_snd)
  exact h.comp (f := fun v : ℂ => ((), v)) (continuous_const.prodMk continuous_id)

theorem injective_plane : Function.Injective B.plane := fun v w h => by
  have h' := mul_left_cancel₀ (Complex.exp_ne_zero _) (add_left_cancel h)
  refine (isPlaneEmbedding_squeeze B.strength).injective (Complex.ext ?_ ?_)
  · exact B.strictMono_along.injective (by simpa using congrArg Complex.re h')
  · exact B.strictMono_across.injective (by simpa using congrArg Complex.im h')

/-- A stage of the straightening of a box to the identity. -/
def straighten (t : I) : Box where
  centre := ((t : ℝ) : ℂ) * B.centre
  angle := t * B.angle
  strength := t * B.strength
  along x := (1 - (t : ℝ)) * x + t * B.along x
  across x := (1 - (t : ℝ)) * x + t * B.across x
  continuous_along := by
    have := B.continuous_along
    fun_prop
  continuous_across := by
    have := B.continuous_across
    fun_prop
  strictMono_along x y hxy := by
    rcases t.2.1.eq_or_lt with h | h
    · simpa [← h] using hxy
    · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hxy.le (by linarith [t.2.2]))
        (mul_lt_mul_of_pos_left (B.strictMono_along hxy) h)
  strictMono_across x y hxy := by
    rcases t.2.1.eq_or_lt with h | h
    · simpa [← h] using hxy
    · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hxy.le (by linarith [t.2.2]))
        (mul_lt_mul_of_pos_left (B.strictMono_across hxy) h)

theorem isPlaneOrientationPreservingAt_plane (p : ℂ) :
    IsPlaneOrientationPreservingAt B.plane p := by
  refine isPlaneOrientationPreservingAt_of_isotopy
    (fun t => (B.straighten (Set.projIcc 0 1 zero_le_one t)).plane) ?_
    (fun t _ => (B.straighten _).injective_plane) ?_ ?_ p
  · have := B.continuous_along
    have := B.continuous_across
    refine (continuous_plane_family B.straighten ?_ ?_ ?_ ?_ ?_).comp
      (f := fun q : ℝ × ℂ => (Set.projIcc 0 1 zero_le_one q.1, q.2))
      ((continuous_projIcc.comp continuous_fst).prodMk continuous_snd) <;>
      simp only [straighten] <;> fun_prop
  · funext v
    simp [plane, straighten, squeeze_zero_left]
  · funext v
    simp [plane, straighten]

variable (Q : Canon.GluingPattern n) (hpos : ∀ v, 0 < (B.plane v).im)

/-- The disc of a box, as a map. -/
def discFun : C(Fin 1 × PlaneDisc, Q.Surface) :=
  ⟨fun q => Q.discMap ⟨B.plane (spreadDisc q.2), Or.inl (hpos _)⟩,
    Q.discMap.continuous.comp
      ((B.continuous_plane.comp (spreadDisc.continuous.comp continuous_snd)).subtype_mk _)⟩

theorem isPositiveEmbedding_discFun :
    IsPositiveEmbedding Q.orientation (B.discFun Q hpos) := by
  have hinj : Function.Injective fun z : PlaneDisc => B.discFun Q hpos (0, z) := fun z w h =>
    spreadDisc.injective (B.injective_plane (congrArg Subtype.val (Q.discMap_injective h)))
  refine isPositiveEmbedding_of_slices (fun i => ?_) ?_ fun i z hz => ?_
  · obtain rfl := Fin.eq_zero i
    have hop : IsOpenEmbedding B.plane :=
      .of_continuous_injective_isOpenMap B.continuous_plane B.injective_plane fun V hV =>
        Canon.isOpen_image_of_continuousOn_injOn hV B.continuous_plane.continuousOn
          B.injective_plane.injOn
    exact Q.isOpenEmbedding_discMap.comp (IsOpenEmbedding.of_comp _
      (isOpen_gluingDisc n).isOpenEmbedding_subtypeVal
      (hop.comp spreadDisc.isOpenEmbedding))
  · rintro ⟨i, z⟩ ⟨j, w⟩ h
    exact Prod.ext (Subsingleton.elim _ _) (hinj (by
      obtain rfl := Fin.eq_zero i
      obtain rfl := Fin.eq_zero j
      exact h))
  · obtain rfl := Fin.eq_zero i
    set s := OpenPartialHomeomorph.univUnitBall (E := ℂ)
    have hc : ContinuousAt s.symm z := s.symm.continuousAt hz
    have hg : IsPlaneOrientationPreservingAt (B.plane ∘ s.symm) z :=
      SurfaceOrientation.IsPositiveAt.preserves
        ((SurfaceOrientation.isPositiveAt_plane B.continuous_plane.continuousAt
          (B.isPlaneOrientationPreservingAt_plane _)).comp
            (isPlaneOrientationPreservingAt_spread hz) hc Filter.univ_mem
            B.continuous_plane.continuousOn B.injective_plane.injOn)
    refine (Q.isPositiveAt_discChart_symm_comp hg (B.continuous_plane.continuousAt.comp hc)
      (Or.inl (hpos _))).congr ?_
    filter_upwards [Metric.isOpen_ball.eventually_mem hz] with u hu
    rw [Function.comp_apply, discToPlane, dif_pos hu]
    exact Q.discChart_symm_apply ⟨_, Or.inl (hpos (s.symm u))⟩

/-- The disc of a box above the legs. -/
def disc : DiscEmbeddings Q.orientation 1 :=
  ⟨B.discFun Q hpos, B.isPositiveEmbedding_discFun Q hpos⟩

theorem continuous_disc {X : Type*} [TopologicalSpace X] (F : X → Box)
    (hF : Continuous fun q : X × ℂ => (F q.1).plane q.2) (hp : ∀ t v, 0 < ((F t).plane v).im) :
    Continuous fun t => (F t).disc Q (hp t) :=
  (ContinuousMap.continuous_of_continuous_uncurry
    (fun t => (F t).discFun Q (hp t)) (Q.discMap.continuous.comp
    ((hF.comp (continuous_fst.prodMk
      (spreadDisc.continuous.comp (continuous_snd.comp continuous_snd)))).subtype_mk
        fun q => Or.inl (hp q.1 _)))).subtype_mk _

theorem isAxisRightward (hcos : 0 ≤ Real.cos B.angle) :
    IsAxisRightward Q fun z => (B.disc Q hpos).1 (0, z) := by
  intro a b ha hb hab
  refine ⟨hpos _, hpos _, ?_⟩
  change (B.plane (spreadDisc a)).re ≤ (B.plane (spreadDisc b)).re
  have hs : ∀ {c : PlaneDisc}, (c : ℂ).im = 0 →
      (spreadDisc c).im = 0 ∧ squeeze 1 (spreadDisc c) = c := fun {c} hc => by
    refine ⟨?_, squeeze_spreadDisc c⟩
    have h := congrArg Complex.im (squeeze_spreadDisc c)
    rw [squeeze, smul_im, smul_eq_mul, hc] at h
    exact (mul_eq_zero.1 h).resolve_left (inv_ne_zero (by positivity))
  have hsq : ∀ (k : ℝ) {c : PlaneDisc}, (c : ℂ).im = 0 → squeeze k (spreadDisc c) =
      ((√(1 + (k * (spreadDisc c).re) ^ 2))⁻¹ * (spreadDisc c).re : ℝ) := fun k {c} hc => by
    have e : spreadDisc c = ((spreadDisc c).re : ℂ) := Complex.ext rfl (by simp [(hs hc).1])
    rw [squeeze, e]
    simp only [real_smul, ← ofReal_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs, ofReal_re]
  have hre : (spreadDisc a).re ≤ (spreadDisc b).re := by
    rw [← (strictMono_squeeze_axis 1).le_iff_le]
    rwa [← (hs ha).2, ← (hs hb).2, hsq 1 ha, hsq 1 hb, ofReal_re, ofReal_re] at hab
  have hsm : (squeeze B.strength (spreadDisc a)).re ≤ (squeeze B.strength (spreadDisc b)).re := by
    rw [hsq _ ha, hsq _ hb, ofReal_re, ofReal_re]
    exact (strictMono_squeeze_axis _).monotone hre
  have him : ∀ {c : PlaneDisc}, (c : ℂ).im = 0 → (squeeze B.strength (spreadDisc c)).im = 0 :=
    fun {c} hc => by rw [hsq _ hc, ofReal_im]
  simp only [plane, add_re, mul_re, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, him ha, him hb,
    ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one, sub_zero, add_im, mul_im, zero_add,
    add_zero]
  linarith [mul_le_mul_of_nonneg_left (B.strictMono_along.monotone hsm) hcos]

end Box

end FactorizationHomology.Bridge

end
