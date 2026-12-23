import Canon.Lemmas.RiemannSurface.Bordered
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic

/-!
# Flat tori as Riemann surfaces with empty boundary

For a point `τ` of the upper half-plane, the torus `ℂ / (ℤ + τ ℤ)` is the product of two circles
`ℝ / ℤ` with the complex coordinate `x + τ y`.  Its charts have values in the half-plane, so that it
is a Riemann surface with boundary in the sense of `BorderedRiemannSurface`, and its boundary is
empty.

## Main results

* `ComplementaryLemmas.FlatTorus`: the torus, a compact `BorderedRiemannSurface`.
* `ComplementaryLemmas.FlatTorus.boundary_eq_empty`: it has no boundary.
* `ComplementaryLemmas.FlatTorus.apply_eq_apply`: functions on it which are holomorphic in the charts are
  constant.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace ComplementaryLemmas

open EuclideanHalfSpace BorderedRiemannSurface BorderedRiemannSurface.HalfCylinder

/-- The torus `ℂ / (ℤ + τ ℤ)`: two circles `ℝ / ℤ`, with the complex coordinate `x + τ y`. -/
def FlatTorus (_ : UpperHalfPlane) : Type := AddCircle (1 : ℝ) × AddCircle (1 : ℝ)

namespace FlatTorus

variable (τ : UpperHalfPlane)

instance : TopologicalSpace (FlatTorus τ) :=
  inferInstanceAs (TopologicalSpace (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)))

instance : T2Space (FlatTorus τ) :=
  inferInstanceAs (T2Space (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)))

instance : CompactSpace (FlatTorus τ) :=
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  inferInstanceAs (CompactSpace (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)))

/-- The second real coordinate `y` of `x + τ y`, read off a point of the half-plane in a chart whose
second cut is at `b`. -/
def coordSnd (b : ℝ) (v : EuclideanSpace ℝ (Fin 2)) : ℝ := (v 0 - 1) / τ.im + b

/-- The first real coordinate `x` of `x + τ y`. -/
def coordFst (b : ℝ) (v : EuclideanSpace ℝ (Fin 2)) : ℝ := v 1 - τ.re * coordSnd τ b v

/-- The point of the half-plane with the coordinates `x` and `y`. -/
def ofCoord (b x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![τ.im * (y - b) + 1, x + τ.re * y]

/-- The second coordinate of a point given by its coordinates. -/
theorem coordSnd_ofCoord (b x y : ℝ) : coordSnd τ b (ofCoord τ b x y) = y := by
  have := τ.im_pos.ne'
  simp [coordSnd, ofCoord, this]

/-- The first coordinate of a point given by its coordinates. -/
theorem coordFst_ofCoord (b x y : ℝ) : coordFst τ b (ofCoord τ b x y) = x := by
  rw [coordFst, coordSnd_ofCoord]
  simp [ofCoord]

/-- A point is given by its coordinates. -/
theorem ofCoord_coord (b : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    ofCoord τ b (coordFst τ b v) (coordSnd τ b v) = v := by
  have := τ.im_pos.ne'
  refine PiLp.ext <| Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · simp only [ofCoord, coordSnd, add_sub_cancel_right, mul_div_cancel₀ _ this]
    simp
  · simp [ofCoord, coordFst]

/-- The second coordinate is continuous. -/
theorem continuous_coordSnd (b : ℝ) : Continuous (coordSnd τ b) :=
  (((PiLp.continuous_apply 2 _ 0).sub continuous_const).div_const _).add continuous_const

/-- The first coordinate is continuous. -/
theorem continuous_coordFst (b : ℝ) : Continuous (coordFst τ b) :=
  (PiLp.continuous_apply 2 _ 1).sub (continuous_const.mul (continuous_coordSnd τ b))

/-- A point depends continuously on its coordinates. -/
theorem continuous_ofCoord (b : ℝ) : Continuous fun q : ℝ × ℝ => ofCoord τ b q.1 q.2 :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi (Fin.forall_fin_two.2
    ⟨(continuous_const.mul (continuous_snd.sub continuous_const)).add continuous_const,
      continuous_fst.add (continuous_const.mul continuous_snd)⟩))

/-- The chart cut open at `a` in the first and at `b` in the second coordinate. -/
def chart (a b : ℝ) : OpenPartialHomeomorph (FlatTorus τ) (EuclideanHalfSpace 2) where
  toFun p := ⟨ofCoord τ b (rep a p.1) (rep b p.2), by
    have h : b ≤ rep b p.2 := (Subtype.coe_prop (AddCircle.equivIco 1 b p.2)).1
    have := mul_nonneg τ.im_pos.le (sub_nonneg.2 h)
    simp only [ofCoord]
    exact add_nonneg this zero_le_one⟩
  invFun v := ((coordFst τ b v.val : ℝ), (coordSnd τ b v.val : ℝ))
  source := {p | p.1 ≠ a ∧ p.2 ≠ b}
  target := {v | coordFst τ b v.val ∈ Ioo a (a + 1) ∧ coordSnd τ b v.val ∈ Ioo b (b + 1)}
  map_source' p hp := by
    simpa only [mem_ofPred_eq, coordFst_ofCoord, coordSnd_ofCoord] using
      ⟨rep_mem hp.1, rep_mem hp.2⟩
  map_target' v hv := ⟨coe_ne hv.1, coe_ne hv.2⟩
  left_inv' p _ := Prod.ext (by simp only [coordFst_ofCoord, coe_rep])
    (by simp only [coordSnd_ofCoord, coe_rep])
  right_inv' v hv := Subtype.ext <| by
    simp only [rep_of_mem hv.1, rep_of_mem hv.2, ofCoord_coord]
  open_source := (isOpen_ne.preimage continuous_fst).inter (isOpen_ne.preimage continuous_snd)
  open_target :=
    (isOpen_Ioo.preimage ((continuous_coordFst τ b).comp continuous_subtype_val)).inter
      (isOpen_Ioo.preimage ((continuous_coordSnd τ b).comp continuous_subtype_val))
  continuousOn_toFun p hp := by
    refine ContinuousAt.continuousWithinAt ?_
    refine (Topology.IsInducing.subtypeVal.continuousAt_iff.2 ?_)
    refine (continuous_ofCoord τ b).continuousAt.comp (f := fun p : FlatTorus τ =>
      (rep a p.1, rep b p.2)) (ContinuousAt.prodMk ?_ ?_)
    · exact (continuous_subtype_val.continuousAt.comp
        (AddCircle.continuousAt_equivIco 1 a hp.1)).comp continuous_fst.continuousAt
    · exact (continuous_subtype_val.continuousAt.comp
        (AddCircle.continuousAt_equivIco 1 b hp.2)).comp continuous_snd.continuousAt
  continuousOn_invFun :=
    (((AddCircle.continuous_mk' 1).comp ((continuous_coordFst τ b).comp
      continuous_subtype_val)).prodMk ((AddCircle.continuous_mk' 1).comp
        ((continuous_coordSnd τ b).comp continuous_subtype_val))).continuousOn

/-- An angle is not half a turn away from itself. -/
theorem ne_rep_add_half (x : AddCircle (1 : ℝ)) :
    x ≠ ((rep 0 x + 1 / 2 : ℝ) : AddCircle (1 : ℝ)) := by
  intro h
  have e : ((rep 0 x : ℝ) : AddCircle (1 : ℝ)) = ((rep 0 x + 1 / 2 : ℝ) : AddCircle (1 : ℝ)) :=
    (coe_rep 0 x).trans h
  rw [AddCircle.coe_eq_coe_iff_of_mem_Ico (a := rep 0 x)
    ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩] at e
  linarith

instance : ChartedSpace (EuclideanHalfSpace 2) (FlatTorus τ) where
  atlas := range fun c : ℝ × ℝ => chart τ c.1 c.2
  chartAt p := chart τ (rep 0 p.1 + 1 / 2) (rep 0 p.2 + 1 / 2)
  mem_chart_source p := ⟨ne_rep_add_half p.1, ne_rep_add_half p.2⟩
  chart_mem_atlas _ := ⟨(_, _), rfl⟩

/-- Near a point, two charts differ by a translation. -/
theorem exists_translation (b : ℝ) {a' b' : ℝ} {v : EuclideanSpace ℝ (Fin 2)}
    (h₁ : ((coordFst τ b v : ℝ) : AddCircle (1 : ℝ)) ≠ a')
    (h₂ : ((coordSnd τ b v : ℝ) : AddCircle (1 : ℝ)) ≠ b') :
    ∃ t : EuclideanSpace ℝ (Fin 2), ∀ᶠ w in 𝓝 v,
      ofCoord τ b' (rep a' ((coordFst τ b w : ℝ) : AddCircle (1 : ℝ)))
        (rep b' ((coordSnd τ b w : ℝ) : AddCircle (1 : ℝ))) = w + t := by
  obtain ⟨k, hk⟩ := rep_eventually h₁
  obtain ⟨l, hl⟩ := rep_eventually h₂
  refine ⟨WithLp.toLp 2 ![τ.im * (b - l - b'), -k - τ.re * l], ?_⟩
  filter_upwards [(continuous_coordFst τ b).continuousAt.eventually hk,
    (continuous_coordSnd τ b).continuousAt.eventually hl] with w hw hw'
  rw [hw, hw']
  conv_rhs => rw [← ofCoord_coord τ b w]
  refine PiLp.ext <| Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · simp only [ofCoord, PiLp.add_apply]
    simp
    ring
  · simp only [ofCoord, PiLp.add_apply]
    simp
    ring

instance : IsManifold (𝓡∂ 2) ∞ (FlatTorus τ) := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨⟨a, b⟩, rfl⟩ ⟨⟨a', b'⟩, rfl⟩ v ⟨hv, hvr⟩
  rw [OpenPartialHomeomorph.trans_source] at hv
  have hu : ((𝓡∂ 2).symm v).val = v := (𝓡∂ 2).right_inv hvr
  have hne := hv.2
  change ((coordFst τ b ((𝓡∂ 2).symm v).val : ℝ) : AddCircle (1 : ℝ)) ≠ a' ∧
    ((coordSnd τ b ((𝓡∂ 2).symm v).val : ℝ) : AddCircle (1 : ℝ)) ≠ b' at hne
  rw [hu] at hne
  obtain ⟨t, ht⟩ := exists_translation τ b hne.1 hne.2
  refine ((contDiffAt_id.add contDiffAt_const (g := fun _ => t)
    ).contDiffWithinAt).congr_of_eventuallyEq_of_mem ?_ ⟨hv, hvr⟩
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds ht] with w hw hw'
  have hw0 : ((𝓡∂ 2).symm w).val = w := (𝓡∂ 2).right_inv hw.2
  show ofCoord τ b' (rep a' ((coordFst τ b ((𝓡∂ 2).symm w).val : ℝ) : AddCircle (1 : ℝ)))
    (rep b' ((coordSnd τ b ((𝓡∂ 2).symm w).val : ℝ) : AddCircle (1 : ℝ))) = _
  rw [hw0, hw']
  rfl

/-- The coordinates of the point of the half-plane with a given complex coordinate. -/
theorem ofComplex_val_eq {z : ℂ} (hz : 0 ≤ z.im) :
    (ofComplex z).val = WithLp.toLp 2 ![z.im, z.re] :=
  PiLp.ext <| Fin.forall_fin_two.2 (ofComplex_val hz)

instance : BorderedRiemannSurface (FlatTorus τ) where
  toIsManifold := inferInstance
  toT2Space := inferInstance
  isHolomorphicInside := by
    rintro _ ⟨⟨a, b⟩, rfl⟩ _ ⟨⟨a', b'⟩, rfl⟩
    refine isHolomorphicInside_of_eventuallyEq fun z hz hs => ?_
    rw [OpenPartialHomeomorph.trans_source] at hs
    have hne := hs.2
    change ((coordFst τ b (ofComplex z).val : ℝ) : AddCircle (1 : ℝ)) ≠ a' ∧
      ((coordSnd τ b (ofComplex z).val : ℝ) : AddCircle (1 : ℝ)) ≠ b' at hne
    obtain ⟨t, ht⟩ := exists_translation τ b hne.1 hne.2
    refine ⟨fun u => u + ⟨t 1, t 0⟩, differentiableAt_id.add_const _, ?_⟩
    filter_upwards [Complex.continuous_im.continuousAt.eventually (lt_mem_nhds hz),
      (continuous_subtype_val.comp continuous_ofComplex).continuousAt.eventually ht] with u hu hu'
    show toComplex ⟨ofCoord τ b' (rep a' ((coordFst τ b (ofComplex u).val : ℝ) : AddCircle (1 : ℝ)))
      (rep b' ((coordSnd τ b (ofComplex u).val : ℝ) : AddCircle (1 : ℝ))), _⟩ = _
    obtain ⟨v0, v1⟩ := ofComplex_val hu.le
    simp only [Function.comp_apply] at hu'
    apply Complex.ext <;> simp [toComplex, v0, v1, hu']

/-- The torus has no boundary. -/
theorem boundary_eq_empty : (𝓡∂ 2).boundary (FlatTorus τ) = ∅ := by
  refine eq_empty_of_forall_notMem fun p hp => ?_
  change (𝓡∂ 2).IsBoundaryPoint p at hp
  rw [ModelWithCorners.isBoundaryPoint_iff,
    frontier_range_modelWithCornersEuclideanHalfSpace] at hp
  have h : (0 : ℝ) = τ.im * (rep (rep 0 p.2 + 1 / 2) p.2 - (rep 0 p.2 + 1 / 2)) + 1 := hp
  have h' : rep 0 p.2 + 1 / 2 ≤ rep (rep 0 p.2 + 1 / 2) p.2 :=
    (Subtype.coe_prop (AddCircle.equivIco 1 (rep 0 p.2 + 1 / 2) p.2)).1
  linarith [mul_nonneg τ.im_pos.le (sub_nonneg.2 h')]

/-! ### The universal cover -/

/-- The second real coordinate of a complex number in the basis `1`, `τ`. -/
def liftSnd (z : ℂ) : ℝ := z.im / τ.im

/-- The first real coordinate of a complex number in the basis `1`, `τ`. -/
def liftFst (z : ℂ) : ℝ := z.re - τ.re * liftSnd τ z

/-- The quotient map from the plane to the torus. -/
def mk (z : ℂ) : FlatTorus τ := ((liftFst τ z : ℝ), (liftSnd τ z : ℝ))

/-- A complex number is given by its coordinates in the basis `1`, `τ`. -/
theorem liftFst_add_mul_liftSnd (z : ℂ) : (liftFst τ z : ℂ) + τ * liftSnd τ z = z := by
  have := τ.im_pos.ne'
  apply Complex.ext
  · simp [liftFst]
  · simp [liftSnd, mul_div_cancel₀ _ this]

/-- The second coordinate of `x + τ y` is `y`. -/
theorem liftSnd_add (x y : ℝ) : liftSnd τ (x + τ * y) = y := by
  have := τ.im_pos.ne'
  simp [liftSnd, this]

/-- The first coordinate of `x + τ y` is `x`. -/
theorem liftFst_add (x y : ℝ) : liftFst τ (x + τ * y) = x := by
  rw [liftFst, liftSnd_add]
  simp

/-- The second coordinate is continuous on the plane. -/
theorem continuous_liftSnd : Continuous (liftSnd τ) := Complex.continuous_im.div_const _

/-- The first coordinate is continuous on the plane. -/
theorem continuous_liftFst : Continuous (liftFst τ) :=
  Complex.continuous_re.sub (continuous_const.mul (continuous_liftSnd τ))

/-- The quotient map is continuous. -/
theorem continuous_mk : Continuous (mk τ) :=
  ((AddCircle.continuous_mk' 1).comp (continuous_liftFst τ)).prodMk
    ((AddCircle.continuous_mk' 1).comp (continuous_liftSnd τ))

/-- The angles of the image of `x + τ y` are `x` and `y`. -/
theorem mk_coord (x y : ℝ) :
    mk τ (x + τ * y) = ((x : AddCircle (1 : ℝ)), (y : AddCircle (1 : ℝ))) := by
  rw [mk, liftFst_add, liftSnd_add]

/-- The quotient map is surjective. -/
theorem mk_surjective : Function.Surjective (mk τ) := fun p =>
  ⟨rep 0 p.1 + τ * rep 0 p.2, (mk_coord τ _ _).trans (Prod.ext (coe_rep 0 p.1) (coe_rep 0 p.2))⟩

/-- The quotient map is invariant under the lattice. -/
theorem mk_add (z : ℂ) (m n : ℤ) : mk τ (z + (m + τ * n)) = mk τ z := by
  have h : z + (m + τ * n) = ((liftFst τ z + m : ℝ) : ℂ) + τ * ((liftSnd τ z + n : ℝ) : ℂ) := by
    conv_lhs => rw [← liftFst_add_mul_liftSnd τ z]
    push_cast
    ring
  rw [h, mk_coord]
  exact Prod.ext (by simp [mk]) (by simp [mk])

/-- In the charts of the torus the quotient map is a translation, into the open half-plane. -/
theorem exists_chart_mk {z : ℂ} {e : OpenPartialHomeomorph (FlatTorus τ) (EuclideanHalfSpace 2)}
    (he : e ∈ atlas (EuclideanHalfSpace 2) (FlatTorus τ)) (hz : mk τ z ∈ e.source) :
    ∃ c : ℂ, 0 < (z + c).im ∧ ∀ᶠ u in 𝓝 z, toComplex (e (mk τ u)) = u + c := by
  obtain ⟨⟨a, b⟩, rfl⟩ := he
  obtain ⟨k, hk⟩ := rep_eventually (hz.1 : ((liftFst τ z : ℝ) : AddCircle (1 : ℝ)) ≠ a)
  obtain ⟨l, hl⟩ := rep_eventually (hz.2 : ((liftSnd τ z : ℝ) : AddCircle (1 : ℝ)) ≠ b)
  have h : ∀ᶠ u in 𝓝 z, toComplex (chart τ a b (mk τ u)) =
      u + ⟨-k - τ.re * l, 1 - τ.im * (l + b)⟩ := by
    filter_upwards [(continuous_liftFst τ).continuousAt.eventually hk,
      (continuous_liftSnd τ).continuousAt.eventually hl] with u hu hu'
    show toComplex ⟨ofCoord τ b (rep a ((liftFst τ u : ℝ) : AddCircle (1 : ℝ)))
      (rep b ((liftSnd τ u : ℝ) : AddCircle (1 : ℝ))), _⟩ = _
    have := τ.im_pos.ne'
    apply Complex.ext
    · simp only [toComplex, hu, hu', ofCoord]
      simp [liftFst]
      ring
    · simp only [toComplex, hu, hu', ofCoord]
      simp [liftSnd]
      field_simp
      ring
  refine ⟨_, ?_, h⟩
  rw [← h.self_of_nhds]
  show 0 < τ.im * (rep b (mk τ z).2 - b) + 1
  have h' : b ≤ rep b (mk τ z).2 := (Subtype.coe_prop (AddCircle.equivIco 1 b (mk τ z).2)).1
  linarith [mul_nonneg τ.im_pos.le (sub_nonneg.2 h')]

/-- A function on an open set of the torus which is holomorphic in the charts is holomorphic on the
plane. -/
theorem differentiableAt_comp_mk {F : FlatTorus τ → ℂ} {U : Set (FlatTorus τ)} (hU : IsOpen U)
    (hF : ∀ e ∈ atlas (EuclideanHalfSpace 2) (FlatTorus τ), DifferentiableOn ℂ
      (F ∘ e.symm ∘ ofComplex) {w | 0 < w.im ∧ ofComplex w ∈ e.target ∩ e.symm ⁻¹' U})
    {z : ℂ} (hz : mk τ z ∈ U) : DifferentiableAt ℂ (F ∘ mk τ) z := by
  set e := chartAt (EuclideanHalfSpace 2) (mk τ z)
  have hs : mk τ z ∈ e.source := mem_chart_source _ _
  obtain ⟨c, hc, h⟩ := exists_chart_mk τ (chart_mem_atlas _ _) hs
  have hzc : ofComplex (z + c) = e (mk τ z) := by
    rw [← h.self_of_nhds, ofComplex_toComplex]
  have hn : {w : ℂ | 0 < w.im ∧ ofComplex w ∈ e.target ∩ e.symm ⁻¹' U} ∈ 𝓝 (z + c) := by
    refine IsOpen.mem_nhds ((isOpen_lt continuous_const Complex.continuous_im).inter
      ((e.isOpen_inter_preimage_symm hU).preimage continuous_ofComplex)) ⟨hc, ?_⟩
    show ofComplex (z + c) ∈ e.target ∩ e.symm ⁻¹' U
    rw [hzc]
    exact ⟨e.map_source hs, by rwa [mem_preimage, e.left_inv hs]⟩
  have hd := ((hF e (chart_mem_atlas _ _)).differentiableAt hn).comp z
    (differentiableAt_id.add_const c)
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [h, (continuous_mk τ).continuousAt.eventually (e.open_source.mem_nhds hs)]
    with u hu hu'
  simp only [Function.comp_apply, id_eq]
  rw [← hu, ofComplex_toComplex, e.left_inv hu']

/-- A continuous function on the plane which comes from a function on the torus is bounded. -/
theorem isBounded_range {g : ℂ → ℂ} (hg : Continuous g) (h : ∀ z w, mk τ z = mk τ w → g z = g w) :
    Bornology.IsBounded (range g) := by
  have hc : Continuous fun q : ℝ × ℝ => g (q.1 + τ * q.2) := hg.comp
    ((Complex.continuous_ofReal.comp continuous_fst).add
      (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)))
  refine (((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))).image hc).isBounded.subset ?_
  rintro _ ⟨z, rfl⟩
  have h' : ∀ x : AddCircle (1 : ℝ), rep 0 x ∈ Icc (0 : ℝ) 1 := fun x => by
    have := Subtype.coe_prop (AddCircle.equivIco 1 0 x)
    exact ⟨this.1, this.2.le.trans (zero_add 1).le⟩
  refine ⟨(rep 0 (mk τ z).1, rep 0 (mk τ z).2), ⟨h' (mk τ z).1, h' (mk τ z).2⟩, h _ _ ?_⟩
  exact (mk_coord τ _ _).trans (Prod.ext (coe_rep 0 (mk τ z).1) (coe_rep 0 (mk τ z).2))

/-- A function on the torus which is holomorphic in the charts is constant. -/
theorem apply_eq_apply {F : FlatTorus τ → ℂ}
    (hF : ∀ e ∈ atlas (EuclideanHalfSpace 2) (FlatTorus τ), DifferentiableOn ℂ
      (F ∘ e.symm ∘ ofComplex) {w | 0 < w.im ∧ ofComplex w ∈ e.target}) (p q : FlatTorus τ) :
    F p = F q := by
  have hd : Differentiable ℂ (F ∘ mk τ) := fun z =>
    differentiableAt_comp_mk τ isOpen_univ (by simpa using hF) (mem_univ _)
  obtain ⟨z, rfl⟩ := mk_surjective τ p
  obtain ⟨w, rfl⟩ := mk_surjective τ q
  exact hd.apply_eq_apply_of_bounded
    (isBounded_range τ hd.continuous fun z w h => congrArg F h) z w

end FlatTorus

end ComplementaryLemmas
