/-
Bicoloured segments of the line and bicoloured smooth oriented intervals form equivalent
categories.
-/
import Canon.Lemmas.Analysis.MorseModel
import Canon.Lemmas.Checks.ConformalNet.IntervalCategory
import Canon.Lemmas.Manifold.Orientation.DiffeomorphSign
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Tangle.GraphVelocity

/-!
# The category of bicoloured intervals

A genuinely bicoloured interval is a smooth oriented interval covered by a white and a black
part, closed connected sets of more than one point whose interiors are disjoint, with a local
coordinate where they meet that is negative on the white side.  The segments `[a, b]` with
`a < 0 < b`, whose coordinate is that of the line and whose orientation is that of the line or the
opposite one, are an equivalent category, and orientations are respected.

## Main definitions

* `Checks.ConformalIntervals.BicolouredInterval`: the category of manifolds.
* `Checks.ConformalIntervals.toBicoloured`: the functor from segments to manifolds.

## Main results

* `Checks.ConformalIntervals.isEquivalence_toBicoloured`: this functor is an equivalence.
* `Checks.ConformalIntervals.preserves_toBicoloured_iff`: an embedding preserves the orientation
  exactly when the two bits agree.
* `Checks.ConformalIntervals.exists_bicoloured_iso_preserves`: every bicoloured interval is
  isomorphic to a segment, orientation preserved.
-/

open Set CategoryTheory ConformalNet Filter
open scoped Manifold ContDiff Fact.Manifold Topology

noncomputable section

namespace Checks.ConformalIntervals

attribute [local instance] SmoothInterval.topologicalSpace SmoothInterval.chartedSpace
  SmoothInterval.isManifold intervalCategory

local instance (I : Interval) : Fact (I.lo < I.hi) := ⟨I.lt⟩

/-- A smooth oriented interval with a white part and a black part, neither of them a point, and a
local coordinate where they meet. -/
structure BicolouredInterval where
  /-- The interval. -/
  interval : SmoothInterval
  /-- The white part. -/
  white : Set interval.carrier
  /-- The black part. -/
  black : Set interval.carrier
  /-- The white part is closed. -/
  isClosed_white : IsClosed white
  /-- The black part is closed. -/
  isClosed_black : IsClosed black
  /-- The white part is connected. -/
  isPreconnected_white : IsPreconnected white
  /-- The black part is connected. -/
  isPreconnected_black : IsPreconnected black
  /-- The white part is neither empty nor a point. -/
  nontrivial_white : white.Nontrivial
  /-- The black part is neither empty nor a point. -/
  nontrivial_black : black.Nontrivial
  /-- The two parts cover the interval. -/
  union_eq : white ∪ black = univ
  /-- The interiors are disjoint. -/
  disjoint_interior : Disjoint (interior white) (interior black)
  /-- The local coordinate, near `0`. -/
  coordinate : ℝ → interval.carrier
  /-- The coordinate is smooth with injective differentials, and white on the negative side. -/
  eventually_coordinate : ∀ᶠ t in 𝓝 (0 : ℝ), ContMDiffAt 𝓘(ℝ, ℝ) (𝓡∂ 1) ∞ coordinate t ∧
    Function.Injective (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 1) coordinate t) ∧
      (t ≤ 0 → coordinate t ∈ white) ∧ (0 ≤ t → coordinate t ∈ black)

namespace BicolouredInterval

/-- A smooth embedding which keeps the colours and the local coordinate. -/
@[ext]
structure Emb (X Y : BicolouredInterval) extends SmoothInterval.Emb X.interval Y.interval where
  /-- The white points are those which go to white ones. -/
  preimage_white : toFun ⁻¹' Y.white = X.white
  /-- The black points are those which go to black ones. -/
  preimage_black : toFun ⁻¹' Y.black = X.black
  /-- The local coordinate is kept. -/
  coordinate_eq : (fun t => toFun (X.coordinate t)) =ᶠ[𝓝 (0 : ℝ)] Y.coordinate

instance : Category BicolouredInterval where
  Hom := Emb
  id X := ⟨𝟙 X.interval, rfl, rfl, EventuallyEq.rfl⟩
  comp {X Y Z} f g := ⟨(f.toEmb ≫ g.toEmb : X.interval ⟶ Z.interval), by
      show f.toFun ⁻¹' (g.toFun ⁻¹' Z.white) = X.white
      rw [g.preimage_white, f.preimage_white], by
      show f.toFun ⁻¹' (g.toFun ⁻¹' Z.black) = X.black
      rw [g.preimage_black, f.preimage_black], by
      filter_upwards [f.coordinate_eq, g.coordinate_eq] with t h h'
      exact (congrArg g.toFun h).trans h'⟩

end BicolouredInterval

/-- The category of bicoloured segments of the line and their embeddings. -/
@[reducible]
def biIntervalCategory : Category BiInterval where
  Hom := BiInterval.Emb
  id := BiInterval.Emb.id
  comp f g := g.comp f

attribute [local instance] biIntervalCategory

/-- A bicoloured segment as a smooth interval, with the orientation which its bit says. -/
def orientedSegment (I : BiInterval) : SmoothInterval where
  carrier := Icc I.lo I.hi
  orientation := if I.positive then .icc I.lo I.hi else -.icc I.lo I.hi
  nonempty_diffeomorph := (toSmooth.obj I.toInterval).nonempty_diffeomorph

/-- The point `0` of a bicoloured segment. -/
def colourChange (I : BiInterval) : Icc I.lo I.hi := ⟨0, I.lo_neg.le, I.hi_pos.le⟩

/-- The differential of the projection to a segment is injective at an inner point. -/
theorem injective_mfderiv_projIcc {a b : ℝ} [hab : Fact (a < b)] {t : ℝ} (ht : t ∈ Ioo a b) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 1) (projIcc a b hab.out.le) t) := by
  have hn : Icc a b ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
  have hp : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 1) (projIcc a b hab.out.le) t :=
    ((contMDiffOn_projIcc (n := 1)).contMDiffAt hn).mdifferentiableAt one_ne_zero
  have e : (Subtype.val : Icc a b → ℝ) ∘ projIcc a b hab.out.le =ᶠ[𝓝 t] id := by
    filter_upwards [hn] with s hs
    simp [projIcc_of_mem _ hs]
  have h := mfderiv_comp t (mdifferentiableAt_val _) hp
  rw [e.mfderiv_eq, mfderiv_id] at h
  intro v w hvw
  have hv := congrArg (fun T : TangentSpace 𝓘(ℝ, ℝ) t →L[ℝ] _ => T v) h
  have hw := congrArg (fun T : TangentSpace 𝓘(ℝ, ℝ) t →L[ℝ] _ => T w) h
  exact hv.trans ((congrArg _ hvw).trans hw.symm)

/-- The part of a segment on one side of a point is connected. -/
theorem isPreconnected_side {a b : ℝ} [hab : Fact (a < b)] {c : ℝ} (hc : c ∈ Icc a b) :
    IsPreconnected {x : Icc a b | (x : ℝ) ≤ c} ∧ IsPreconnected {x : Icc a b | c ≤ (x : ℝ)} := by
  have key : ∀ {u v : ℝ}, Icc u v ⊆ Icc a b →
      IsPreconnected {x : Icc a b | (x : ℝ) ∈ Icc u v} := fun {u v} h => by
    convert isPreconnected_Icc.image (projIcc a b hab.out.le) continuous_projIcc.continuousOn
      using 1
    refine Subset.antisymm (fun x hx => ⟨x, hx, projIcc_val _ x⟩) ?_
    rintro _ ⟨t, ht, rfl⟩
    simpa [projIcc_of_mem _ (h ht)] using ht
  constructor
  · convert key (Icc_subset_Icc_right hc.2) using 3 with x
    exact ⟨fun h => ⟨x.2.1, h⟩, And.right⟩
  · convert key (Icc_subset_Icc_left hc.1) using 3 with x
    exact ⟨fun h => ⟨h, x.2.2⟩, And.left⟩

/-- Near the colour change the projection to a bicoloured segment is the identity of the
coordinate. -/
theorem eventually_projIcc (I : BiInterval) :
    ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ Ioo I.lo I.hi ∧ (projIcc I.lo I.hi I.lt.le t : ℝ) = t := by
  filter_upwards [Ioo_mem_nhds I.lo_neg I.hi_pos] with t ht
  exact ⟨ht, by rw [projIcc_of_mem _ (Ioo_subset_Icc_self ht)]⟩

/-- A bicoloured segment as a bicoloured interval. -/
def bicolouredSegment (I : BiInterval) : BicolouredInterval where
  interval := orientedSegment I
  white := {x : Icc I.lo I.hi | (x : ℝ) ≤ 0}
  black := {x : Icc I.lo I.hi | 0 ≤ (x : ℝ)}
  isClosed_white := isClosed_le continuous_subtype_val continuous_const
  isClosed_black := isClosed_le continuous_const continuous_subtype_val
  isPreconnected_white := (isPreconnected_side (colourChange I).2).1
  isPreconnected_black := (isPreconnected_side (colourChange I).2).2
  nontrivial_white := ⟨⟨I.lo, I.lo_mem⟩, I.lo_neg.le, colourChange I, le_refl (0 : ℝ),
    fun h => I.lo_neg.ne (congrArg Subtype.val h)⟩
  nontrivial_black := ⟨colourChange I, le_refl (0 : ℝ), ⟨I.hi, I.hi_mem⟩, I.hi_pos.le,
    fun h => I.hi_pos.ne (congrArg Subtype.val h)⟩
  union_eq := eq_univ_of_forall fun x => le_total (x : Icc I.lo I.hi).1 0
  disjoint_interior := Set.disjoint_left.2 fun (x : Icc I.lo I.hi) hw hb => by
    have hx : x = colourChange I :=
      Subtype.ext (le_antisymm (interior_subset (s := {x : Icc I.lo I.hi | (x : ℝ) ≤ 0}) hw)
        (interior_subset (s := {x : Icc I.lo I.hi | 0 ≤ (x : ℝ)}) hb))
    have h := ((continuous_projIcc (h := I.lt.le)).tendsto' 0 x
      ((projIcc_of_mem _ (colourChange I).2).trans hx.symm)).eventually
      (inter_mem (mem_interior_iff_mem_nhds.1 hw) (mem_interior_iff_mem_nhds.1 hb))
    obtain ⟨t, ⟨⟨h1, h2⟩, -, e⟩, hne⟩ := (((h.and (eventually_projIcc I)).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin (a := (0 : ℝ)) (s := {0}ᶜ))).exists
    exact hne (le_antisymm (e.symm.trans_le h1) (e.symm.trans_ge h2))
  coordinate := projIcc I.lo I.hi I.lt.le
  eventually_coordinate := by
    filter_upwards [eventually_projIcc I] with t ⟨ht, e⟩
    exact ⟨contMDiffOn_projIcc.contMDiffAt (Icc_mem_nhds ht.1 ht.2), injective_mfderiv_projIcc ht,
      fun h => e.trans_le h, fun h => h.trans_eq e.symm⟩

/-- An embedding of bicoloured segments keeps the colour change. -/
theorem apply_colourChange {I J : BiInterval} (f : BiInterval.Emb I J) :
    f.toFun (colourChange I) = colourChange J := by
  obtain ⟨ε, hε, h⟩ := f.eq_self_near
  exact Subtype.ext (h (colourChange I) (by simpa [colourChange] using hε))

/-- The functor from bicoloured segments to bicoloured intervals. -/
def toBicoloured : BiInterval ⥤ BicolouredInterval where
  obj := bicolouredSegment
  map {I J} f :=
    { toFun := f.toFun
      contMDiff := (toSmooth.map (X := I.toInterval) (Y := J.toInterval) f.toEmb).contMDiff
      injective := (toSmooth.map (X := I.toInterval) (Y := J.toInterval) f.toEmb).injective
      injective_mfderiv :=
        (toSmooth.map (X := I.toInterval) (Y := J.toInterval) f.toEmb).injective_mfderiv
      preimage_white := Set.ext fun x => by
        have h := f.strictMono.le_iff_le (a := x) (b := colourChange I)
        rwa [apply_colourChange] at h
      preimage_black := Set.ext fun x => by
        have h := f.strictMono.le_iff_le (a := colourChange I) (b := x)
        rwa [apply_colourChange] at h
      coordinate_eq := by
        obtain ⟨ε, hε, h⟩ := f.eq_self_near
        filter_upwards [eventually_projIcc I, eventually_projIcc J,
          Ioo_mem_nhds (neg_lt_zero.2 hε) hε] with t h1 h2 h3
        exact Subtype.ext ((h (projIcc I.lo I.hi I.lt.le t)
          (by rw [h1.2]; exact abs_lt.2 h3)).trans (h1.2.trans h2.2.symm)) }

/-- **An embedding of bicoloured intervals preserves the orientation exactly when the two bits
agree.** -/
theorem preserves_toBicoloured_iff {I J : BiInterval} (f : BiInterval.Emb I J) :
    (bicolouredSegment I).interval.orientation.Preserves
      (bicolouredSegment J).interval.orientation f.toFun ↔ f.IsPreserving := by
  let g : Icc I.lo I.hi → Icc J.lo J.hi := f.toFun
  have h : (Manifold.Orientation.icc I.lo I.hi).Preserves (.icc J.lo J.hi) g :=
    (preserves_toSmooth_iff f.toEmb).2 f.strictMono
  have h' : ¬ (Manifold.Orientation.icc I.lo I.hi).Preserves (-.icc J.lo J.hi) g :=
    fun h1 => (h (colourChange I)).not_neg (h1 (colourChange I))
  show (if I.positive then Manifold.Orientation.icc I.lo I.hi else -.icc I.lo I.hi).Preserves
    (if J.positive then Manifold.Orientation.icc J.lo J.hi else -.icc J.lo J.hi) g ↔
      I.positive = J.positive
  cases I.positive <;> cases J.positive
  · simpa [Manifold.Orientation.preserves_neg_neg_iff] using h
  · simpa [Manifold.Orientation.neg_preserves_iff, Manifold.Orientation.Reverses] using h'
  · simpa using h'
  · simpa using h

/-- An increasing smooth function of the line with positive derivative gives an isomorphism of
segments. -/
theorem exists_iso_of_deriv_pos {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (hd : ∀ t, 0 < deriv h t)
    {I J : Interval} (h0 : h I.lo = J.lo) (h1 : h I.hi = J.hi) :
    ∃ e : I ≅ J, ∀ x : I.carrier, ((e.hom : Interval.Emb I J).toFun x : ℝ) = h x := by
  have hm := strictMono_of_deriv_pos hd
  obtain ⟨G, hG, hGs⟩ := exists_leftInverse_of_deriv_pos hh hd
  have hsurj : ∀ y ∈ J.carrier, ∃ x ∈ I.carrier, h x = y := fun y hy =>
    intermediate_value_Icc I.lt.le hh.continuous.continuousOn (h0 ▸ h1 ▸ hy)
  obtain ⟨g, hg, hgG⟩ := Skein.KRel.exists_contDiff_extension_Icc J.lt (f := G) fun y hy => by
    obtain ⟨x, -, rfl⟩ := hsurj y hy
    exact (hGs x).contDiffWithinAt
  have hmem : ∀ x ∈ I.carrier, h x ∈ J.carrier := fun x hx =>
    ⟨h0 ▸ hm.monotone hx.1, h1 ▸ hm.monotone hx.2⟩
  have hgh : ∀ x ∈ I.carrier, g (h x) = x := fun x hx => (hgG _ (hmem x hx)).trans (hG x)
  have hgd : ∀ y ∈ J.carrier, deriv g y ≠ 0 := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := hsurj y hy
    have h2 : HasDerivWithinAt id (deriv g (h x) * deriv h x) (Icc I.lo I.hi) x :=
      ((hg.differentiable (by simp) _).hasDerivAt.comp x
        (hh.differentiable (by simp) x).hasDerivAt).hasDerivWithinAt.congr
        (fun z hz => (hgh z hz).symm) (hgh x hx).symm
    exact left_ne_zero_of_mul_eq_one
      ((uniqueDiffOn_Icc I.lt x hx).eq_deriv _ h2 (hasDerivWithinAt_id x _))
  refine ⟨⟨Interval.Emb.ofFun h hh (fun x _ => (hd x).ne') hmem,
    Interval.Emb.ofFun g hg hgd fun y hy => ?_, ?_, ?_⟩, fun x => rfl⟩
  · obtain ⟨x, hx, rfl⟩ := hsurj y hy
    exact (hgh x hx).symm ▸ hx
  · exact Interval.Emb.ext (funext fun x => Subtype.ext (hgh x x.2))
  · refine Interval.Emb.ext (funext fun y => Subtype.ext ?_)
    obtain ⟨x, hx, hy⟩ := hsurj y y.2
    show h (g y) = y
    rw [← hy, hgh x hx]

/-- The unit interval. -/
def unitSegment : Interval := ⟨0, 1, one_pos⟩

/-- The reflection of the unit interval. -/
def unitFlip : unitSegment ≅ unitSegment where
  hom := Interval.Emb.reflect 1 (by norm_num [unitSegment]) (by norm_num [unitSegment])
  inv := Interval.Emb.reflect 1 (by norm_num [unitSegment]) (by norm_num [unitSegment])
  hom_inv_id := Interval.Emb.ext (funext fun x => Subtype.ext (sub_sub_cancel 1 (x : ℝ)))
  inv_hom_id := Interval.Emb.ext (funext fun x => Subtype.ext (sub_sub_cancel 1 (x : ℝ)))

variable (X : BicolouredInterval)

/-- The local coordinate of a bicoloured interval, read in a segment. -/
def coordinateIn {I : Interval} (u : toSmooth.obj I ≅ X.interval) (t : ℝ) : ℝ :=
  Subtype.val (p := (· ∈ Icc I.lo I.hi)) (u.inv.toFun (X.coordinate t))

/-- In a segment the local coordinate is smooth with a derivative which does not vanish. -/
theorem eventually_coordinateIn {I : Interval} (u : toSmooth.obj I ≅ X.interval) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ ∞ (coordinateIn X u) t ∧ deriv (coordinateIn X u) t ≠ 0 := by
  filter_upwards [X.eventually_coordinate] with t ⟨hc, hi, _⟩
  let v : X.interval.carrier → Icc I.lo I.hi := u.inv.toFun
  have hv : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ v := u.inv.contMDiff
  have hvi : ∀ x, Function.Injective (mfderiv (𝓡∂ 1) (𝓡∂ 1) v x) := u.inv.injective_mfderiv
  have h1 : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡∂ 1) ∞ (v ∘ X.coordinate) t := hv.contMDiffAt.comp t hc
  have h2 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (coordinateIn X u) t :=
    contMDiff_subtypeVal_Icc.contMDiffAt.comp t h1
  refine ⟨h2.contDiffAt, fun h0 => ?_⟩
  have h3 : Function.Injective (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (coordinateIn X u) t) := by
    show Function.Injective (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Subtype.val ∘ v ∘ X.coordinate) t)
    rw [mfderiv_comp t (mdifferentiableAt_val _) (h1.mdifferentiableAt (by simp)),
      mfderiv_comp t (hv.contMDiffAt.mdifferentiableAt (by simp)) (hc.mdifferentiableAt (by simp))]
    exact (bijective_mfderiv_val _).injective.comp ((hvi _).comp hi)
  rw [mfderiv_eq_fderiv] at h3
  have h4 : ∀ s : ℝ, fderiv ℝ (coordinateIn X u) t s = 0 := fun s => by
    rw [fderiv_eq_smul_deriv, h0, smul_zero]
  exact one_ne_zero (α := ℝ) (h3 ((h4 1).trans (h4 0).symm))

/-- The local coordinate increases in the unit interval, for one of its two directions. -/
theorem exists_coordinateIn_pos : ∃ u : toSmooth.obj unitSegment ≅ X.interval,
    ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ ∞ (coordinateIn X u) t ∧ 0 < deriv (coordinateIn X u) t := by
  obtain ⟨ψ⟩ := X.interval.nonempty_diffeomorph
  let u : toSmooth.obj unitSegment ≅ X.interval :=
    SmoothInterval.isoOfDiffeomorph (X := toSmooth.obj unitSegment) ψ
  have h := eventually_coordinateIn X u
  have hc : ContinuousAt (deriv (coordinateIn X u)) 0 :=
    (h.self_of_nhds.1.derivWithin (m := 0) (by simp)).continuousAt
  rcases lt_or_gt_of_ne h.self_of_nhds.2 with h0 | h0
  · refine ⟨toSmooth.mapIso unitFlip ≪≫ u, ?_⟩
    have e : coordinateIn X (toSmooth.mapIso unitFlip ≪≫ u) = fun t => 1 - coordinateIn X u t := rfl
    filter_upwards [h, hc.eventually_lt_const h0] with t ht ht0
    rw [e]
    refine ⟨contDiffAt_const.sub ht.1, ?_⟩
    rw [deriv_const_sub]
    exact neg_pos.2 ht0
  · exact ⟨u, by filter_upwards [h, hc.eventually_const_lt h0] with t ht ht0 using ⟨ht.1, ht0⟩⟩

/-- The segment `[-1, 1]`. -/
def symmetricSegment : Interval := ⟨-1, 1, by norm_num⟩

/-- A bicoloured interval is isomorphic to `[-1, 1]` in such a way that its local coordinate becomes
that of the line. -/
theorem exists_iso_coordinateIn : ∃ e : toSmooth.obj symmetricSegment ≅ X.interval,
    ∀ᶠ t in 𝓝 (0 : ℝ), coordinateIn X e t = t := by
  obtain ⟨u, hu⟩ := exists_coordinateIn_pos X
  set g := coordinateIn X u with hg
  have hmem : ∀ t, g t ∈ Icc (0 : ℝ) 1 := fun t => Subtype.property (p := (· ∈ Icc (0 : ℝ) 1)) _
  have h0 : 0 < g 0 := (hmem 0).1.lt_of_ne fun h => hu.self_of_nhds.2.ne'
    (IsLocalMin.deriv_eq_zero (Eventually.of_forall fun t => h.symm.trans_le (hmem t).1))
  have h1 : g 0 < 1 := (hmem 0).2.lt_of_ne fun h => hu.self_of_nhds.2.ne'
    (IsLocalMax.deriv_eq_zero (Eventually.of_forall fun t => (hmem t).2.trans_eq h.symm))
  obtain ⟨h, hh, hd, e0, e1, e2⟩ := MorseModel.exists_contDiff_deriv_pos_eventuallyEq₃
    (κ₀ := fun t => t + 1) (κ₁ := g) (κ₂ := id) (u₀ := -1) (u₁ := 0) (u₂ := 1) (by norm_num)
    one_pos (Eventually.of_forall fun t => ⟨contDiffAt_id.add contDiffAt_const, by simp⟩) hu
    (Eventually.of_forall fun t => ⟨contDiffAt_id, by simp⟩) (by simpa using h0) h1
  obtain ⟨e, he⟩ := exists_iso_of_deriv_pos hh hd (I := symmetricSegment) (J := unitSegment)
    (e0.self_of_nhds.trans (neg_add_cancel 1)) e2.self_of_nhds
  refine ⟨toSmooth.mapIso e ≪≫ u, ?_⟩
  filter_upwards [e1, Icc_mem_nhds (neg_lt_zero.2 one_pos) one_pos] with t ht ht'
  let x : symmetricSegment.carrier := ⟨t, ht'⟩
  have h2 : u.inv.toFun (X.coordinate t) = (e.hom : Interval.Emb _ _).toFun x :=
    Subtype.ext (ht.symm.trans (he x).symm)
  have h3 := congrArg (fun f : Interval.Emb symmetricSegment symmetricSegment => f.toFun x)
    e.hom_inv_id
  show ((e.inv : Interval.Emb _ _).toFun (u.inv.toFun (X.coordinate t)) : ℝ) = t
  rw [h2]
  exact congrArg Subtype.val h3

variable {X}

/-- When the local coordinate is that of the line, white is the negative side and black the
positive one. -/
theorem mem_white_iff (e : toSmooth.obj symmetricSegment ≅ X.interval)
    (he : ∀ᶠ t in 𝓝 (0 : ℝ), coordinateIn X e t = t) (x : Icc (-1 : ℝ) 1) :
    (e.hom.toFun x ∈ X.white ↔ (x : ℝ) ≤ 0) ∧ (e.hom.toFun x ∈ X.black ↔ 0 ≤ (x : ℝ)) := by
  let p : Icc (-1 : ℝ) 1 → X.interval.carrier := e.hom.toFun
  let q : X.interval.carrier → Icc (-1 : ℝ) 1 := e.inv.toFun
  have hpq : ∀ y, p (q y) = y := fun y =>
    congrArg (fun f : SmoothInterval.Emb X.interval X.interval => f.toFun y) e.inv_hom_id
  have hqp : ∀ x, q (p x) = x := fun x =>
    congrArg (fun f : SmoothInterval.Emb (toSmooth.obj symmetricSegment)
      (toSmooth.obj symmetricSegment) => f.toFun x) e.hom_inv_id
  have hq : Continuous q := e.inv.contMDiff.continuous
  -- near the colour change
  obtain ⟨δ, hδ, hn⟩ := Metric.eventually_nhds_iff.1
    ((he.and X.eventually_coordinate).and (Icc_mem_nhds (neg_lt_zero.2 one_pos) one_pos))
  have hnear : ∀ x : Icc (-1 : ℝ) 1, |(x : ℝ)| < δ →
      ((x : ℝ) ≤ 0 → p x ∈ X.white) ∧ (0 ≤ (x : ℝ) → p x ∈ X.black) := fun x hx => by
    obtain ⟨⟨h1, -, -, h2⟩, -⟩ := hn (y := x) (by simpa [Real.dist_eq] using hx)
    have h3 : X.coordinate x = p x := (hpq _).symm.trans (congrArg p (Subtype.ext h1))
    exact h3 ▸ h2
  -- no interval has both colours
  have hno : ∀ a b : ℝ, -1 ≤ a → a < b → b ≤ 1 →
      ¬ ∀ x : Icc (-1 : ℝ) 1, a < x → (x : ℝ) < b → p x ∈ X.white ∧ p x ∈ X.black := by
    intro a b ha hab hb h
    let O : Set X.interval.carrier := {y | a < q y ∧ (q y : ℝ) < b}
    have hO : IsOpen O := (isOpen_lt continuous_const (continuous_subtype_val.comp hq)).inter
      (isOpen_lt (continuous_subtype_val.comp hq) continuous_const)
    have hOm : ∀ y ∈ O, y ∈ X.white ∧ y ∈ X.black := fun y hy => hpq y ▸ h (q y) hy.1 hy.2
    let m : Icc (-1 : ℝ) 1 := ⟨(a + b) / 2, by linarith, by linarith⟩
    have hm : p m ∈ O := by
      show a < q (p m) ∧ (q (p m) : ℝ) < b
      rw [hqp]
      exact ⟨by show a < (a + b) / 2; linarith, by show (a + b) / 2 < b; linarith⟩
    exact Set.disjoint_left.1 X.disjoint_interior
      (interior_maximal (fun y hy => (hOm y hy).1) hO hm)
      (interior_maximal (fun y hy => (hOm y hy).2) hO hm)
  have hpre : ∀ S : Set X.interval.carrier, IsPreconnected S → IsPreconnected (p ⁻¹' S) :=
    fun S hS => by
      convert hS.image q hq.continuousOn using 1
      exact Set.ext fun x => ⟨fun hx => ⟨p x, hx, hqp x⟩, by
        rintro ⟨y, hy, rfl⟩
        show p (q y) ∈ S
        rwa [hpq]⟩
  let o : Icc (-1 : ℝ) 1 := ⟨0, by norm_num⟩
  have ho := hnear o (by simpa [o] using hδ)
  have hw : ∀ x : Icc (-1 : ℝ) 1, p x ∈ X.white → (x : ℝ) ≤ 0 := fun x hx => by
    by_contra! h
    refine hno 0 (min x δ) (by norm_num) (lt_min h hδ) (min_le_of_left_le x.2.2)
      fun y hy hy' => ⟨(hpre _ X.isPreconnected_white).Icc_subset (ho.1 le_rfl) hx
        ⟨hy.le, (hy'.trans_le (min_le_left _ _)).le⟩, (hnear y ?_).2 hy.le⟩
    exact (abs_of_pos hy).trans_lt (hy'.trans_le (min_le_right _ _))
  have hb : ∀ x : Icc (-1 : ℝ) 1, p x ∈ X.black → 0 ≤ (x : ℝ) := fun x hx => by
    by_contra! h
    refine hno (max x (-δ)) 0 (le_max_of_le_left x.2.1) (max_lt h (neg_lt_zero.2 hδ)) (by norm_num)
      fun y hy hy' => ⟨(hnear y ?_).1 hy'.le, (hpre _ X.isPreconnected_black).Icc_subset hx
        (ho.2 le_rfl) ⟨((le_max_left _ _).trans_lt hy).le, hy'.le⟩⟩
    exact (abs_of_neg hy').trans_lt (neg_lt.1 ((le_max_right _ _).trans_lt hy))
  have hu : p x ∈ X.white ∨ p x ∈ X.black := (X.union_eq.symm ▸ mem_univ (p x) :)
  refine ⟨⟨hw x, fun h => ?_⟩, hb x, fun h => ?_⟩
  · rcases h.lt_or_eq with h | h
    · exact hu.resolve_right fun h' => (hb x h').not_gt h
    · exact (hnear x (by simpa [h] using hδ)).1 h.le
  · rcases h.lt_or_eq with h | h
    · exact hu.resolve_left fun h' => (hw x h').not_gt h
    · exact (hnear x (by simpa [← h] using hδ)).2 h.le

variable (X)

/-- Every bicoloured interval is isomorphic to a bicoloured segment, by an embedding which preserves
the orientation. -/
theorem exists_bicoloured_iso_preserves : ∃ (I : BiInterval) (e : toBicoloured.obj I ≅ X),
    (toBicoloured.obj I).interval.orientation.Preserves X.interval.orientation e.hom.toFun := by
  obtain ⟨e, he⟩ := exists_iso_coordinateIn X
  let p : Icc (-1 : ℝ) 1 → X.interval.carrier := e.hom.toFun
  let q : X.interval.carrier → Icc (-1 : ℝ) 1 := e.inv.toFun
  have hpq : ∀ y, p (q y) = y := fun y =>
    congrArg (fun f : SmoothInterval.Emb X.interval X.interval => f.toFun y) e.inv_hom_id
  have hqp : ∀ x, q (p x) = x := fun x =>
    congrArg (fun f : SmoothInterval.Emb (toSmooth.obj symmetricSegment)
      (toSmooth.obj symmetricSegment) => f.toFun x) e.hom_inv_id
  have : Fact ((-1 : ℝ) < 1) := ⟨symmetricSegment.lt⟩
  have : ConnectedSpace (Icc (-1 : ℝ) 1) :=
    isConnected_iff_connectedSpace.1 (isConnected_Icc symmetricSegment.lt.le)
  let d : Icc (-1 : ℝ) 1 ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ X.interval.carrier :=
    ⟨⟨p, q, hqp, hpq⟩, e.hom.contMDiff, e.inv.contMDiff⟩
  obtain ⟨b, hb⟩ : ∃ b : Bool, (if b then Manifold.Orientation.icc (-1 : ℝ) 1 else
      -.icc (-1 : ℝ) 1).Preserves X.interval.orientation p := by
    rcases (Manifold.Orientation.icc (-1 : ℝ) 1).preserves_or_neg_of_diffeomorph
      X.interval.orientation d with h | h
    · exact ⟨true, h⟩
    · exact ⟨false, Manifold.Orientation.neg_preserves_iff.2 h⟩
  let I : BiInterval := ⟨symmetricSegment, neg_lt_zero.2 one_pos, one_pos, b⟩
  have hc : ∀ᶠ t in 𝓝 (0 : ℝ), q (X.coordinate t) = projIcc (-1 : ℝ) 1 I.lt.le t := by
    filter_upwards [he, eventually_projIcc I] with t h h'
    exact Subtype.ext (h.trans h'.2.symm)
  let f : BicolouredInterval.Emb (bicolouredSegment I) X :=
    { toFun := p
      contMDiff := e.hom.contMDiff
      injective := e.hom.injective
      injective_mfderiv := e.hom.injective_mfderiv
      preimage_white := Set.ext fun x => (mem_white_iff e he x).1
      preimage_black := Set.ext fun x => (mem_white_iff e he x).2
      coordinate_eq := hc.mono fun t h => (congrArg p h.symm).trans (hpq _) }
  let g : BicolouredInterval.Emb X (bicolouredSegment I) :=
    { toFun := q
      contMDiff := e.inv.contMDiff
      injective := e.inv.injective
      injective_mfderiv := e.inv.injective_mfderiv
      preimage_white := Set.ext fun y => by
        have h := (mem_white_iff e he (q y)).1.symm
        rwa [show e.hom.toFun (q y) = y from hpq y] at h
      preimage_black := Set.ext fun y => by
        have h := (mem_white_iff e he (q y)).2.symm
        rwa [show e.hom.toFun (q y) = y from hpq y] at h
      coordinate_eq := hc }
  exact ⟨I, ⟨f, g, BicolouredInterval.Emb.ext (funext hqp),
    BicolouredInterval.Emb.ext (funext hpq)⟩, hb⟩

/-- **The bicoloured segments of the line form a category equivalent to that of bicoloured smooth
oriented intervals.** -/
theorem isEquivalence_toBicoloured : toBicoloured.IsEquivalence where
  faithful := ⟨fun {I J f g} h => BiInterval.Emb.ext (congrArg (fun k => k.toFun) h)⟩
  full := ⟨fun {I J} f => by
    let v : Icc I.lo I.hi → Icc J.lo J.hi := f.toFun
    obtain ⟨F, hF, h⟩ := exists_extension (f := v) f.contMDiff
    obtain ⟨ε, hε, hn⟩ := Metric.eventually_nhds_iff.1
      ((f.coordinate_eq.and (eventually_projIcc I)).and (eventually_projIcc J))
    exact ⟨⟨⟨v, F, hF, fun x => ⟨h x, (injective_mfderiv_iff hF h x).1 (f.injective_mfderiv x)⟩⟩,
      ε, hε, fun x hx => by
        obtain ⟨⟨h1, -, h2⟩, -, h3⟩ := hn (y := x) (by simpa [Real.dist_eq] using hx)
        have h4 : v x = projIcc J.lo J.hi J.lt.le x :=
          (congrArg v (Subtype.ext h2).symm).trans h1
        exact (congrArg Subtype.val h4).trans h3⟩, rfl⟩⟩
  essSurj := ⟨fun X => let ⟨I, e, _⟩ := exists_bicoloured_iso_preserves X; ⟨I, ⟨e⟩⟩⟩

end Checks.ConformalIntervals
