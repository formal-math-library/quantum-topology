/-
Classes of paths in the torus with one hole.
-/
import Canon.Lemmas.BordismPresentation.Markings.OneHoledTorus.Chart
import Canon.Lemmas.FundamentalGroup.HoledTorus
import Canon.Lemmas.FundamentalGroup.PuncturedTorusBasis
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Paths in the torus with one hole

The surface is the torus without a disc about the point `(1, 1)`.  Two strips below and beside the
hole carry the classes of its paths, and its fundamental group is free on two loops.

## Main definitions

* `AdditionalLemmas.Lego.imageClass`: classes of paths which lift to a simply connected space.
* `AdditionalLemmas.Lego.wide`, `AdditionalLemmas.Lego.tall`: the two strips.
* `AdditionalLemmas.Lego.curveClass`, `AdditionalLemmas.Lego.seamClass`: the loops along the curve and the
  seam.

## Main results

* `AdditionalLemmas.Lego.exists_mulEquiv_freeGroup`: the fundamental group is free on the two loops.
-/

open scoped Manifold ContDiff unitInterval Real
open Set Function Surface Surface.Planar
open BordismPresentation BordismPresentation.OneHoledTorus

noncomputable section

namespace AdditionalLemmas.Lego

section ImageClass

variable {E E' X : Type*} [TopologicalSpace E] [TopologicalSpace E'] [TopologicalSpace X]
  [SimplyConnectedSpace E] [SimplyConnectedSpace E'] {f f' : C(E, X)} {a b c : E} {x y z : X}

/-- The class of the images of the paths from `a` to `b` in a simply connected space. -/
def imageClass (f : C(E, X)) (ha : f a = x) (hb : f b = y) : Path.Homotopic.Quotient x y :=
  .mk (((PathConnectedSpace.somePath a b).map f.continuous).cast ha.symm hb.symm)

/-- A path which lifts has this class. -/
theorem mk_eq_imageClass (ha : f a = x) (hb : f b = y) (γ : Path x y) (g : Path a b)
    (h : ∀ t, γ t = f (g t)) : .mk γ = imageClass f ha hb := by
  subst ha hb
  have : γ = g.map f.continuous := Path.ext (funext h)
  rw [this]
  exact Path.Homotopic.Quotient.eq.2
    ((SimplyConnectedSpace.paths_homotopic g (PathConnectedSpace.somePath a b)).map f)

theorem imageClass_trans (ha : f a = x) (hb : f b = y) (hc : f c = z) :
    (imageClass f ha hb).trans (imageClass f hb hc) = imageClass f ha hc := by
  subst ha hb hc
  refine mk_eq_imageClass rfl rfl _
    ((PathConnectedSpace.somePath a b).trans (PathConnectedSpace.somePath b c)) fun t => ?_
  simp only [Path.trans_apply]
  split_ifs <;> rfl

theorem imageClass_symm (ha : f a = x) (hb : f b = y) :
    (imageClass f ha hb).symm = imageClass f hb ha := by
  subst ha hb
  exact mk_eq_imageClass rfl rfl _ (PathConnectedSpace.somePath a b).symm fun t => rfl

/-- Two maps which agree along a path give one class. -/
theorem imageClass_congr (g : Path a b) (h : ∀ t, f (g t) = f' (g t)) (ha : f a = x)
    (hb : f b = y) (ha' : f' a = x) (hb' : f' b = y) :
    imageClass f ha hb = imageClass f' ha' hb' := by
  subst ha hb
  rw [← mk_eq_imageClass rfl rfl (g.map f.continuous) g fun _ => rfl]
  exact mk_eq_imageClass ha' hb' _ g h

/-- The class after a change of parameters. -/
theorem imageClass_comp {f' : C(E', X)} (u : C(E, E')) (h : ∀ p, f' (u p) = f p) {a' b' : E'}
    (ua : u a = a') (ub : u b = b') (ha : f a = x) (hb : f b = y) (ha' : f' a' = x)
    (hb' : f' b' = y) : imageClass f ha hb = imageClass f' ha' hb' := by
  subst ha hb ua ub
  exact mk_eq_imageClass _ _ _ ((PathConnectedSpace.somePath a b).map u.continuous)
    fun t => (h _).symm

end ImageClass

/-! ### Two strips -/

/-- The height of the marked point. -/
def height : ℝ := Real.arccos (13 / 19)

theorem cos_height : Real.cos height = 13 / 19 :=
  Real.cos_arccos (by norm_num) (by norm_num)

theorem height_mem : height ∈ Ioo 0 (π / 2) :=
  ⟨Real.arccos_pos.2 (by norm_num), Real.arccos_lt_pi_div_two.2 (by norm_num)⟩

/-- Maps to the surface are continuous if they are so as maps to the torus. -/
theorem continuous_ofTorus {Y : Type*} [TopologicalSpace Y] {g : Y → Circle × Circle}
    (hg : Continuous g) (h : ∀ y, 0 ≤ level (coords (g y))) :
    Continuous fun y => ofTorus (g y) := by
  refine isEmbedding_toTorus.continuous_iff.2 ?_
  have : toTorus ∘ (fun y => ofTorus (g y)) = g := funext fun y => toTorus_ofTorus (h y)
  rwa [this]

theorem level_exp (s t : ℝ) :
    level (coords (Circle.exp s, Circle.exp t)) = 39 - 13 * Real.cos s - 38 * Real.cos t := by
  simp [level, coords, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]

theorem cos_clamp_le (t : ℝ) : Real.cos (max height (min (2 * π - height) t)) ≤ 13 / 19 := by
  have h := height_mem
  have hπ := Real.pi_pos
  rw [← cos_height]
  set s := max height (min (2 * π - height) t)
  have h1 : height ≤ s := le_max_left _ _
  have h2 : s ≤ 2 * π - height := max_le (by linarith [h.2]) (min_le_left _ _)
  rcases le_total s π with hs | hs
  · exact Real.cos_le_cos_of_nonneg_of_le_pi h.1.le hs h1
  · rw [← Real.cos_two_pi_sub s]
    exact Real.cos_le_cos_of_nonneg_of_le_pi h.1.le (by linarith) (by linarith)

theorem cos_clamp_nonpos (t : ℝ) : Real.cos (max (π / 2) (min (3 * π / 2) t)) ≤ 0 := by
  have := Real.pi_pos
  refine Real.cos_nonpos_of_pi_div_two_le_of_le (le_max_left _ _) (max_le (by linarith) ?_)
  exact (min_le_left _ _).trans (by linarith)

/-- The strip below the hole: all first angles. -/
def wide : C(ℝ × ℝ, Body) :=
  ⟨fun p => ofTorus (Circle.exp p.1, Circle.exp (max height (min (2 * π - height) p.2))),
    continuous_ofTorus (by fun_prop) fun p => by
      rw [level_exp]
      linarith [Real.cos_le_one p.1, cos_clamp_le p.2]⟩

/-- The strip beside the hole: all second angles. -/
def tall : C(ℝ × ℝ, Body) :=
  ⟨fun p => ofTorus (Circle.exp (max (π / 2) (min (3 * π / 2) p.1)), Circle.exp p.2),
    continuous_ofTorus (by fun_prop) fun p => by
      rw [level_exp]
      linarith [Real.cos_le_one p.2, cos_clamp_nonpos p.1]⟩

theorem toTorus_wide {s t : ℝ} (h : t ∈ Icc height (2 * π - height)) :
    toTorus (wide (s, t)) = (Circle.exp s, Circle.exp t) := by
  refine (toTorus_ofTorus ?_).trans ?_
  · rw [level_exp]
    linarith [Real.cos_le_one s, cos_clamp_le t]
  · rw [min_eq_right h.2, max_eq_right h.1]

theorem toTorus_tall {s t : ℝ} (h : s ∈ Icc (π / 2) (3 * π / 2)) :
    toTorus (tall (s, t)) = (Circle.exp s, Circle.exp t) := by
  refine (toTorus_ofTorus ?_).trans ?_
  · rw [level_exp]
    linarith [Real.cos_le_one t, cos_clamp_nonpos s]
  · rw [min_eq_right h.2, max_eq_right h.1]

/-- The strips agree where they meet. -/
theorem wide_eq_tall {s t : ℝ} (hs : s ∈ Icc (π / 2) (3 * π / 2))
    (ht : t ∈ Icc height (2 * π - height)) : wide (s, t) = tall (s, t) :=
  injective_toTorus ((toTorus_wide ht).trans (toTorus_tall hs).symm)

theorem wide_add (s t : ℝ) : wide (s + 2 * π, t) = wide (s, t) := by
  show ofTorus _ = ofTorus _
  rw [Circle.exp_add_two_pi]

theorem tall_add (s t : ℝ) : tall (s, t + 2 * π) = tall (s, t) := by
  show ofTorus _ = ofTorus _
  rw [Circle.exp_add_two_pi]

/-- The marked point. -/
theorem wide_height : wide (0, height) = chart outerPoint := by
  have hh := height_mem
  have hmem : outerPoint ∈ holedDisc 2 pantsHoles := outer_subset (by simp [outerPoint])
  have hw : weight outerPoint = 19 / 4 := by norm_num [weight, outerPoint]
  have hre : outerPoint.re = 0 := by simp [outerPoint]
  have him : outerPoint.im = -2 := by simp [outerPoint]
  have hs : spread outerPoint = 19 / 4 := by
    rw [spread, hw, hre, show (19 / 4 : ℝ) ^ 2 - 3 * 0 ^ 2 = (19 / 4) ^ 2 by ring]
    exact Real.sqrt_sq (by norm_num)
  have hraw := coords_raw hmem
  have h1 : ((raw outerPoint).1 : ℂ) = 1 := by
    rw [show ((raw outerPoint).1 : ℂ) = rawU outerPoint from congrArg Prod.fst hraw]
    refine Complex.ext ?_ ?_
    · norm_num [rawU, radial, hw, hs]
    · simp [rawU, hre]
  have h2 : ((raw outerPoint).2 : ℂ) = ⟨13 / 19, 8 * √3 / 19⟩ := by
    rw [show ((raw outerPoint).2 : ℂ) = rawW outerPoint from congrArg Prod.snd hraw]
    refine Complex.ext ?_ ?_
    · norm_num [rawW, hw, hs]
    · simp only [rawW, him, hs]
      ring
  have hst : straighten (raw outerPoint) = raw outerPoint :=
    (straighten_of_outside (.inr (by rw [h2]; norm_num [bandRadius]))).1
  refine injective_toTorus ?_
  rw [toTorus_wide ⟨le_rfl, by linarith [hh.2, Real.pi_pos]⟩, toTorus_chart hmem, hst]
  refine Prod.ext (Circle.ext ?_) (Circle.ext ?_)
  · rw [h1]; simp
  · rw [h2]
    refine Complex.ext ?_ ?_
    · rw [Circle.re_exp]
      exact cos_height
    · rw [Circle.im_exp, height, Real.sin_arccos]
      rw [show (1 - (13 / 19 : ℝ) ^ 2) = (8 / 19) ^ 2 * 3 by norm_num,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
      show _ = 8 * √3 / 19
      ring

/-- Where the strips meet. -/
def box : Set (ℝ × ℝ) :=
  Icc (π / 2) (3 * π / 2) ×ˢ Icc height (2 * π - height)

/-- Paths where the strips meet. -/
theorem imageClass_wide {a b : ℝ × ℝ} (ha : a ∈ box) (hb : b ∈ box) {x y : Body} (hx : wide a = x)
    (hy : wide b = y) (hx' : tall a = x) (hy' : tall b = y) :
    imageClass wide hx hy = imageClass tall hx' hy' := by
  refine imageClass_congr (Path.segment a b) (fun t => ?_) _ _ _ _
  have h : Path.segment a b t ∈ box := ((convex_Icc _ _).prod (convex_Icc _ _)).segment_subset ha hb
    (Path.range_segment a b ▸ mem_range_self t)
  exact wide_eq_tall h.1 h.2

theorem wide_two_pi : wide (2 * π, height) = chart outerPoint := by
  rw [← wide_height, ← wide_add 0 height, zero_add]

theorem pi_div_two_mem : π / 2 ∈ Icc (π / 2) (3 * π / 2) :=
  ⟨le_rfl, by linarith [Real.pi_pos]⟩

theorem height_mem_Icc : height ∈ Icc height (2 * π - height) :=
  ⟨le_rfl, by linarith [height_mem.2, Real.pi_pos]⟩

/-- From the marked point to the side. -/
def sidePath : Path.Homotopic.Quotient (chart outerPoint) (tall (π / 2, height)) :=
  imageClass wide wide_height (wide_eq_tall pi_div_two_mem height_mem_Icc)

/-- The loop around the circle through the side, which is parallel to the curve. -/
def curveClass : FundamentalGroup Body (chart outerPoint) :=
  sidePath.trans ((imageClass tall (x := tall (π / 2, height)) rfl
    (tall_add (π / 2) height)).trans sidePath.symm)

/-- The loop along the seam. -/
def seamClass : FundamentalGroup Body (chart outerPoint) :=
  imageClass wide wide_height wide_two_pi

/-- The surface as a subset of the torus. -/
def holed : Set (Circle × Circle) :=
  {p | 0 ≤ level (coords p)}

/-- The surface is homeomorphic to a subset of the torus. -/
def holedHomeo : holed ≃ₜ Body where
  toFun p := ofTorus p
  invFun x := ⟨toTorus x, by
    show 0 ≤ level (coords (toTorus x))
    rw [coords_toTorus]
    exact x.2.2⟩
  left_inv p := Subtype.ext (toTorus_ofTorus p.2)
  right_inv x := injective_toTorus (toTorus_ofTorus (by rw [coords_toTorus]; exact x.2.2))
  continuous_toFun := continuous_ofTorus continuous_subtype_val fun p => p.2
  continuous_invFun := isEmbedding_toTorus.continuous.subtype_mk fun x => by
    show 0 ≤ level (coords (toTorus x))
    rw [coords_toTorus]
    exact x.2.2

theorem left_mem (a : Circle) : (a, Circle.exp π * 1) ∈ holed := by
  show 0 ≤ level _
  have := Circle.re_mem_Icc a
  simp only [level, coords, mul_one, Circle.re_exp, Real.cos_pi]
  linarith [this.2]

theorem right_mem (b : Circle) : (Circle.exp π * 1, b) ∈ holed := by
  show 0 ≤ level _
  have := Circle.re_mem_Icc b
  simp only [level, coords, mul_one, Circle.re_exp, Real.cos_pi]
  linarith [this.2]

open FundamentalGroup in
/-- The common point of the two circles. -/
theorem wide_pi {s t : ℝ} (hs : s = π ∨ s = 3 * π) (ht : t = π) :
    wide (s, t) = holedHomeo (holedTorusLoopFst left_mem 1) := by
  have hπ := Real.pi_pos
  have hh := height_mem
  refine injective_toTorus ?_
  rw [toTorus_wide ⟨by linarith [hh.2], by linarith [hh.2]⟩]
  refine Eq.trans ?_ (toTorus_ofTorus (holedTorusLoopFst left_mem 1).2).symm
  have h3 : Circle.exp (3 * π) = Circle.exp π := by
    rw [show 3 * π = π + 2 * π by ring, Circle.exp_add_two_pi]
  rcases hs with rfl | rfl <;> simp [holedTorusLoopFst, ht, h3]

open FundamentalGroup in
/-- A change of base point. -/
theorem exists_mulEquiv_holed :
    ∃ φ : FundamentalGroup holed (holedTorusLoopFst left_mem 1) ≃*
        FundamentalGroup Body (chart outerPoint),
      φ (circleClass (holedTorusLoopFst left_mem)) = seamClass ∧
        φ (holedTorusClassSnd left_mem right_mem) = curveClass := by
  have hπ := Real.pi_pos
  have hh := height_mem
  -- the change of base point
  obtain ⟨δ, hδ⟩ := Path.Homotopic.Quotient.mk_surjective
    (imageClass wide (wide_pi (.inl rfl) rfl) wide_height)
  set φ := (fundamentalGroupMulEquivOfPath δ).toMonoidHom.comp
    (FundamentalGroup.map (holedHomeo : C(holed, Body)) (holedTorusLoopFst left_mem 1))
  have hφ : Bijective φ := (fundamentalGroupMulEquivOfPath δ).bijective.comp
    (map_homeomorph_bijective holedHomeo _)
  have key (γ : C(Circle, holed)) (hγ : γ 1 = holedTorusLoopFst left_mem 1) :
      fundamentalGroupMulEquivOfPath δ (FundamentalGroup.map (holedHomeo : C(holed, Body))
        (holedTorusLoopFst left_mem 1) (fromPath (.mk ((circleLoop γ).cast hγ.symm hγ.symm)))) =
      (Path.Homotopic.Quotient.mk δ).symm.trans ((Path.Homotopic.Quotient.mk
        (((circleLoop γ).cast hγ.symm hγ.symm).map holedHomeo.continuous)).trans (.mk δ)) := by
    rw [fundamentalGroupMulEquivOfPath_apply]
    rfl
  have h1 : φ (circleClass (holedTorusLoopFst left_mem)) = seamClass := by
    refine (key (holedTorusLoopFst left_mem) rfl).trans ?_
    rw [mk_eq_imageClass (f := wide) (wide_pi (.inl rfl) rfl) (wide_pi (.inr rfl) rfl) _
      (Path.segment (π, π) (3 * π, π)) ?_]
    · rw [hδ, imageClass_symm, imageClass_comp (f' := wide) (b' := (2 * π, height))
        (a' := (3 * π, π)) ⟨fun p => (p.1 + 2 * π, p.2), by fun_prop⟩ (fun p => wide_add _ _)
        (Prod.ext (by show π + 2 * π = 3 * π; ring) rfl) (Prod.ext (zero_add _) rfl)
        (wide_pi (.inl rfl) rfl) wide_height (wide_pi (.inr rfl) rfl) wide_two_pi,
        imageClass_trans, imageClass_trans]
      rfl
    · intro t
      refine injective_toTorus (.trans (toTorus_ofTorus (left_mem _)) ?_)
      rw [show Path.segment (π, π) (3 * π, π) t = (π + 2 * π * t, π) from
        Prod.ext (by simp [AffineMap.lineMap_apply]; ring) (by simp [AffineMap.lineMap_apply]),
        toTorus_wide ⟨by linarith [hh.2], by linarith [hh.2]⟩, Circle.exp_add]
      exact Prod.ext rfl (mul_one _)
  have hπ2 : π ∈ Icc (π / 2) (3 * π / 2) := ⟨by linarith, by linarith⟩
  have hπh : π ∈ Icc height (2 * π - height) := ⟨by linarith [hh.2], by linarith [hh.2]⟩
  have ht : tall (π, π) = holedHomeo (holedTorusLoopFst left_mem 1) :=
    (wide_eq_tall hπ2 hπh).symm.trans (wide_pi (.inl rfl) rfl)
  have ht' : tall (π, π + 2 * π) = holedHomeo (holedTorusLoopFst left_mem 1) :=
    (tall_add _ _).trans ht
  have hcongr : imageClass wide (wide_pi (.inl rfl) rfl)
      (wide_eq_tall pi_div_two_mem height_mem_Icc) = imageClass tall ht rfl :=
    imageClass_wide ⟨hπ2, hπh⟩ ⟨pi_div_two_mem, height_mem_Icc⟩ _ _ _ _
  have hδ' : Path.Homotopic.Quotient.mk δ = (imageClass tall ht rfl).trans sidePath.symm := by
    rw [hδ, sidePath, imageClass_symm, ← hcongr, imageClass_trans]
  have hδs : (Path.Homotopic.Quotient.mk δ).symm = sidePath.trans (imageClass tall rfl ht) := by
    rw [hδ, sidePath, imageClass_symm, ← imageClass_symm ht rfl, ← hcongr, imageClass_symm,
      imageClass_trans]
  have h2 : φ (holedTorusClassSnd left_mem right_mem) = curveClass := by
    refine (key (holedTorusLoopSnd right_mem) rfl).trans ?_
    rw [mk_eq_imageClass (f := tall) ht ht' _ (Path.segment (π, π) (π, π + 2 * π)) ?_]
    · rw [hδs, hδ', curveClass, imageClass_comp (f := tall) (f' := tall)
        (a' := (π, π + 2 * π)) (b' := (π / 2, height + 2 * π))
        ⟨fun p => (p.1, p.2 + 2 * π), by fun_prop⟩ (fun p => tall_add _ _) rfl rfl ht rfl ht'
        (tall_add (π / 2) height), ← Path.Homotopic.Quotient.trans_assoc (imageClass tall ht ht'),
        imageClass_trans, Path.Homotopic.Quotient.trans_assoc,
        ← Path.Homotopic.Quotient.trans_assoc (imageClass tall _ ht), imageClass_trans]
    · intro t
      refine injective_toTorus (.trans (toTorus_ofTorus (right_mem _)) ?_)
      rw [show Path.segment (π, π) (π, π + 2 * π) t = (π, π + 2 * π * t) from
        Prod.ext (by simp [AffineMap.lineMap_apply]) (by simp [AffineMap.lineMap_apply]; ring),
        toTorus_tall hπ2, Circle.exp_add]
      exact Prod.ext (mul_one _) rfl
  exact ⟨.ofBijective φ hφ, h1, h2⟩

open FundamentalGroup in
/-- **The fundamental group** is free on the two loops. -/
theorem exists_mulEquiv_freeGroup :
    ∃ e : FreeGroup (Fin 2) ≃* FundamentalGroup Body (chart outerPoint),
      e (.of 0) = curveClass ∧ e (.of 1) = seamClass := by
  obtain ⟨φ, h1, h2⟩ := exists_mulEquiv_holed
  obtain ⟨ψ, k1, k2⟩ := Surface.puncturedTorus.exists_mulEquiv_freeGroup
  have hgen := holedTorus_closure_eq_top (X := holed)
    (fun p q hp h1 h2 => by
      have hp' : 0 ≤ 39 - 13 * (p.1 : ℂ).re - 38 * (p.2 : ℂ).re := hp
      show 0 ≤ 39 - 13 * (q.1 : ℂ).re - 38 * (q.2 : ℂ).re
      linarith) (by
      show ¬ (0 ≤ 39 - 13 * ((1 : Circle) : ℂ).re - 38 * ((1 : Circle) : ℂ).re)
      norm_num) left_mem right_mem
  set g : FreeGroup (Fin 2) →* FundamentalGroup holed (holedTorusLoopFst left_mem 1) :=
    FreeGroup.lift ![holedTorusClassSnd left_mem right_mem,
      circleClass (holedTorusLoopFst left_mem)]
  have h11 {p : Circle × Circle} (hp : p ∈ holed) : p ≠ 1 := by
    rintro rfl
    have : 0 ≤ 39 - 13 * ((1 : Circle) : ℂ).re - 38 * ((1 : Circle) : ℂ).re := hp
    norm_num at this
  have hι : (⟨fun p => ⟨p, h11 p.2⟩, by fun_prop⟩ : C(holed, Surface.puncturedTorus))
      (holedTorusLoopFst left_mem 1) = Surface.puncturedTorus.basePoint :=
    Subtype.ext (Prod.ext (mul_one _) (mul_one _))
  have hk1 : mapOfEq _ hι (circleClass (holedTorusLoopFst left_mem)) =
      fromPath (.mk Surface.puncturedTorus.loopFst) := by
    rw [mapOfEq_apply]
    refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => Subtype.ext ?_))
    show (Circle.exp π * Circle.exp (2 * π * t), Circle.exp π * 1) =
      Surface.puncturedTorus.expPair (Path.segment (π, π) (3 * π, π) t)
    rw [show Path.segment (π, π) (3 * π, π) t = (π + 2 * π * t, π) from
      Prod.ext (by simp [AffineMap.lineMap_apply]; ring) (by simp [AffineMap.lineMap_apply])]
    simp [Circle.exp_add]
  have hk2 : mapOfEq _ hι (holedTorusClassSnd left_mem right_mem) =
      fromPath (.mk Surface.puncturedTorus.loopSnd) := by
    rw [mapOfEq_apply]
    refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => Subtype.ext ?_))
    show (Circle.exp π * 1, Circle.exp π * Circle.exp (2 * π * t)) =
      Surface.puncturedTorus.expPair (Path.segment (π, π) (π, 3 * π) t)
    rw [show Path.segment (π, π) (π, 3 * π) t = (π, π + 2 * π * t) from
      Prod.ext (by simp [AffineMap.lineMap_apply]) (by simp [AffineMap.lineMap_apply]; ring)]
    simp [Circle.exp_add]
  have hχ : ((FreeGroup.lift ![FreeGroup.of 1, FreeGroup.of 0]).comp
      (ψ.toMonoidHom.comp (mapOfEq _ hι))).comp g = .id (FreeGroup (Fin 2)) := by
    ext i
    fin_cases i <;> simp [g, hk1, hk2, k1, k2]
  have hg : Bijective g := by
    constructor
    · intro v w h
      have hv := DFunLike.congr_fun hχ v
      rw [MonoidHom.comp_apply, h, ← MonoidHom.comp_apply, hχ] at hv
      exact hv.symm
    · refine MonoidHom.range_eq_top.1 (top_le_iff.1 (hgen.ge.trans ?_))
      rw [Subgroup.closure_le]
      rintro _ (rfl | rfl)
      exacts [⟨.of 1, by simp [g]⟩, ⟨.of 0, by simp [g]⟩]
  exact ⟨(MulEquiv.ofBijective g hg).trans φ, by simpa [g] using h2, by simpa [g] using h1⟩

end AdditionalLemmas.Lego
