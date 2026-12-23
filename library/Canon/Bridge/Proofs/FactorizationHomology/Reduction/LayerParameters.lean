/-
Convex spaces of radial maps which give gluings of layers.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.GapMaps
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedLayerSplit
import Mathlib.Topology.ContinuousMap.Algebra

/-!
# Spaces of radial maps

The radial maps which glue layers form convex subsets of spaces of continuous functions, and the
gluings are continuous in them.  A map which extends to the origin is taken with its extension, so
that the gluings at the marked point are continuous too.  So paths of gluings which come from
paths of radial maps with the same ends are homotopic.

* `FactorizationHomology.Bridge.leftSteps`, `rightSteps`, `middleSteps`: the radial maps of two
  layers; `leftHom`, `firstHom`, `rightHom`, `secondHom`, `middleHom`: their gluings.
* `leftTriples`, `rightTriples`: those of three layers; `firstLeft`, `middleLeft`, `secondRight`,
  `middleRight`: two steps in turn.
* `straightPath`, `homotopic_of_convex`: paths in a convex set.
-/

universe u

open CategoryTheory Set Topology InfinityCat InfinityCat.OperadicNerve
open scoped unitInterval ContDiff

noncomputable section

namespace FactorizationHomology.Bridge

open FactorizationHomology.Surface MarkedPointSurface IncreasingMap

/-! ### Paths in convex sets -/

section Convex

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E]
  [ContinuousSMul ℝ E] {s : Set E}

/-- The straight path in a convex set. -/
def straightPath (hs : Convex ℝ s) (a b : s) : Path a b where
  toFun t := ⟨(1 - (t : ℝ)) • (a : E) + (t : ℝ) • (b : E),
    hs a.2 b.2 (sub_nonneg.2 t.2.2) t.2.1 (sub_add_cancel _ _)⟩
  continuous_toFun := by fun_prop
  source' := Subtype.ext (by simp)
  target' := Subtype.ext (by simp)

theorem straightPath_apply (hs : Convex ℝ s) (a b : s) (t : I) :
    (straightPath hs a b t : E) = (1 - (t : ℝ)) • (a : E) + (t : ℝ) • (b : E) :=
  rfl

/-- Paths in a convex set with the same ends are homotopic. -/
theorem homotopic_of_convex (hs : Convex ℝ s) {a b : s} (p q : Path a b) : p.Homotopic q :=
  ⟨{ toFun := fun z => ⟨(1 - (z.1 : ℝ)) • (p z.2 : E) + (z.1 : ℝ) • (q z.2 : E),
      hs (p z.2).2 (q z.2).2 (sub_nonneg.2 z.1.2.2) z.1.2.1 (sub_add_cancel _ _)⟩
     continuous_toFun := by fun_prop
     map_zero_left := fun t => Subtype.ext (by simp)
     map_one_left := fun t => Subtype.ext (by simp)
     prop' := fun r t ht => Subtype.ext (by
       rcases ht with rfl | rfl <;>
         simp [← add_smul]) }⟩

/-- Images of paths in a convex set with the same ends are homotopic. -/
theorem homotopic_image_of_convex {Z : Type*} [TopologicalSpace Z] (hs : Convex ℝ s) {f : s → Z}
    (hf : Continuous f) {a b : s} (p q : Path a b) {x y : Z} {P Q : Path x y}
    (hP : ∀ t, P t = f (p t)) (hQ : ∀ t, Q t = f (q t)) : P.Homotopic Q :=
  homotopic_of_image hf (homotopic_of_convex hs p q) hP hQ

end Convex

/-! ### The conditions -/

/-- The function is an increasing map. -/
def IsIncreasing (f : C(ℝ, ℝ)) : Prop :=
  ContDiff ℝ ∞ f ∧ ∀ x, 0 < deriv f x

theorem IsIncreasing.combo {f g : C(ℝ, ℝ)} (hf : IsIncreasing f) (hg : IsIncreasing g) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) : IsIncreasing (a • f + b • g) := by
  have h : ∀ x, HasDerivAt (⇑(a • f + b • g)) (a * deriv f x + b * deriv g x) x := fun x =>
    (((hf.1.differentiable (by simp)) x).hasDerivAt.const_mul a).add
      (((hg.1.differentiable (by simp)) x).hasDerivAt.const_mul b)
  refine ⟨(contDiff_const.mul hf.1).add (contDiff_const.mul hg.1), fun x => ?_⟩
  rw [(h x).deriv]
  rcases ha.eq_or_lt with e | e
  · obtain rfl : b = 1 := by linarith
    subst e
    simpa using hg.2 x
  · exact add_pos_of_pos_of_nonneg (mul_pos e (hf.2 x)) (mul_nonneg hb (hg.2 x).le)

/-- The increasing map. -/
def IsIncreasing.map {f : C(ℝ, ℝ)} (hf : IsIncreasing f) : IncreasingMap :=
  ⟨f, hf⟩

theorem isIncreasing_continuousMap (a : IncreasingMap) :
    IsIncreasing ⟨a, a.differentiable.continuous⟩ :=
  a.2

/-- The values of the first function are below those of the second. -/
def IsBelow (f g : C(ℝ, ℝ)) : Prop :=
  ∀ x y, f y < g x

theorem IsBelow.combo {f g f' g' : C(ℝ, ℝ)} (h : IsBelow f g) (h' : IsBelow f' g') {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) : IsBelow (a • f + b • f') (a • g + b • g') :=
  fun x y => by
    change a * f y + b * f' y < a * g x + b * g' x
    rcases ha.eq_or_lt with e | e
    · obtain rfl : b = 1 := by linarith
      subst e
      simpa using h' x y
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (h x y) e)
        (mul_le_mul_of_nonneg_left (h' x y).le hb)

/-- The second function extends the move of the depth by the first to the origin. -/
def IsExtension (f : C(ℝ, ℝ)) (h : C(ℂ, ℝ)) : Prop :=
  ContDiff ℝ ∞ h ∧ ∀ z, z ≠ 0 → h z = f (-Real.log ‖z‖) + Real.log ‖z‖

theorem IsExtension.combo {f f' : C(ℝ, ℝ)} {h h' : C(ℂ, ℝ)} (he : IsExtension f h)
    (he' : IsExtension f' h') {a b : ℝ} (hab : a + b = 1) :
    IsExtension (a • f + b • f') (a • h + b • h') := by
  refine ⟨(contDiff_const.mul he.1).add (contDiff_const.mul he'.1), fun z hz => ?_⟩
  change a * h z + b * h' z =
    a * f (-Real.log ‖z‖) + b * f' (-Real.log ‖z‖) + Real.log ‖z‖
  rw [he.2 z hz, he'.2 z hz]
  obtain rfl : b = 1 - a := by linarith
  ring

theorem IsExtension.extendsToOrigin {f : C(ℝ, ℝ)} (hf : IsIncreasing f) {h : C(ℂ, ℝ)}
    (he : IsExtension f h) : ExtendsToOrigin hf.map :=
  ⟨h, he.1, he.2⟩

theorem exists_isExtension {a : IncreasingMap} (ha : ExtendsToOrigin a) :
    ∃ h : C(ℂ, ℝ), IsExtension ⟨a, a.differentiable.continuous⟩ h := by
  obtain ⟨h, hc, hh⟩ := ha
  exact ⟨⟨h, hc.continuous⟩, hc, hh⟩

theorem IsExtension.eq {f : C(ℝ, ℝ)} {h h' : C(ℂ, ℝ)} (he : IsExtension f h)
    (he' : IsExtension f h') : h = h' :=
  ContinuousMap.ext (congrFun (Continuous.ext_on (dense_compl_singleton (0 : ℂ)) h.continuous
    h'.continuous fun z hz => (he.2 z hz).trans (he'.2 z hz).symm))

/-- The function fixes the nonpositive numbers. -/
def IsIdentityBelow (f : C(ℝ, ℝ)) : Prop :=
  ∀ x ≤ 0, f x = x

theorem IsIdentityBelow.combo {f g : C(ℝ, ℝ)} (hf : IsIdentityBelow f) (hg : IsIdentityBelow g)
    {a b : ℝ} (hab : a + b = 1) : IsIdentityBelow (a • f + b • g) := fun x hx => by
  change a * f x + b * g x = x
  rw [hf x hx, hg x hx, ← add_mul, hab, one_mul]

/-- A function which moves depths as a composite of two which extend to the origin. -/
def extensionComp (h h' : C(ℂ, ℝ)) : C(ℂ, ℝ) :=
  ⟨fun z => h' (Real.exp (-h z) • z) + h z, by fun_prop⟩

theorem IsExtension.comp {f f' : C(ℝ, ℝ)} (hf : IsIncreasing f) {h h' : C(ℂ, ℝ)}
    (he : IsExtension f h) (he' : IsExtension f' h') :
    IsExtension (f'.comp f) (extensionComp h h') := by
  have key : ∀ z : ℂ, z ≠ 0 → Real.exp (-h z) • z = radialScale hf.map z := fun z hz => by
    rw [he.2 z hz]
    rfl
  refine ⟨(he'.1.comp ((Real.contDiff_exp.comp he.1.neg).smul contDiff_id)).add he.1,
    fun z hz => ?_⟩
  change h' (Real.exp (-h z) • z) + h z = f' (f (-Real.log ‖z‖)) + Real.log ‖z‖
  rw [key z hz, he'.2 _ (radialScale_ne_zero _ hz), depth_radialScale _ hz, he.2 z hz,
    show Real.log ‖radialScale hf.map z‖ = -hf.map (-Real.log ‖z‖) by
      rw [← depth_radialScale hf.map hz, neg_neg]]
  change f' (f (-Real.log ‖z‖)) + -f (-Real.log ‖z‖) + (f (-Real.log ‖z‖) + Real.log ‖z‖) = _
  ring

theorem continuous_extensionComp :
    Continuous fun p : C(ℂ, ℝ) × C(ℂ, ℝ) => extensionComp p.1 p.2 := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  have h₁ : Continuous fun q : (C(ℂ, ℝ) × C(ℂ, ℝ)) × ℂ => q.1.1 q.2 :=
    continuous_eval.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
  exact (continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk
    ((Real.continuous_exp.comp h₁.neg).smul continuous_snd))).add h₁

theorem IsIncreasing.comp {f g : C(ℝ, ℝ)} (hf : IsIncreasing f) (hg : IsIncreasing g) :
    IsIncreasing (g.comp f) :=
  IncreasingMap.comp_mem hf.map hg.map

theorem IsBelow.comp_right {f g k : C(ℝ, ℝ)} (h : IsBelow f g) (hk : IsIncreasing k) :
    IsBelow (k.comp f) (k.comp g) :=
  fun x y => hk.map.strictMono (h x y)

/-! ### Two layers -/

/-- The radial maps of two layers at a marked point, with an extension. -/
def leftSteps : Set ((C(ℝ, ℝ) × C(ℂ, ℝ)) × C(ℝ, ℝ)) :=
  {p | (IsIncreasing p.1.1 ∧ IsExtension p.1.1 p.1.2) ∧ IsIncreasing p.2 ∧ IsBelow p.2 p.1.1}

theorem convex_leftSteps : Convex ℝ leftSteps := fun _ hp _ hq _ _ ha hb hab =>
  ⟨⟨hp.1.1.combo hq.1.1 ha hb hab, hp.1.2.combo hq.1.2 hab⟩, hp.2.1.combo hq.2.1 ha hb hab,
    hp.2.2.combo hq.2.2 ha hb hab⟩

/-- The radial maps of two layers at a puncture. -/
def rightSteps : Set (C(ℝ, ℝ) × C(ℝ, ℝ)) :=
  {p | (IsIncreasing p.1 ∧ IsIdentityBelow p.1) ∧ IsIncreasing p.2 ∧ IsBelow p.1 p.2}

theorem convex_rightSteps : Convex ℝ rightSteps := fun _ hp _ hq _ _ ha hb hab =>
  ⟨⟨hp.1.1.combo hq.1.1 ha hb hab, hp.1.2.combo hq.1.2 hab⟩, hp.2.1.combo hq.2.1 ha hb hab,
    hp.2.2.combo hq.2.2 ha hb hab⟩

/-- The radial maps of two layers of the punctured plane. -/
def middleSteps : Set (C(ℝ, ℝ) × C(ℝ, ℝ)) :=
  {p | IsIncreasing p.1 ∧ IsIncreasing p.2 ∧ IsBelow p.1 p.2}

theorem convex_middleSteps : Convex ℝ middleSteps := fun _ hp _ hq _ _ ha hb hab =>
  ⟨hp.1.combo hq.1 ha hb hab, hp.2.1.combo hq.2.1 ha hb hab, hp.2.2.combo hq.2.2 ha hb hab⟩

/-- Two layers at a marked point given by increasing maps. -/
def leftStep (b a : IncreasingMap) (hb : ExtendsToOrigin b) (h : ∀ x y, a y < b x) : leftSteps :=
  ⟨((⟨b, b.differentiable.continuous⟩, (exists_isExtension hb).choose),
      ⟨a, a.differentiable.continuous⟩),
    ⟨isIncreasing_continuousMap b, (exists_isExtension hb).choose_spec⟩,
    isIncreasing_continuousMap a, h⟩

/-- Two layers at a puncture given by increasing maps. -/
def rightStep (β a : IncreasingMap) (hβ : β.FixesNonpos) (h : ∀ x y, β y < a x) : rightSteps :=
  ⟨(⟨β, β.differentiable.continuous⟩, ⟨a, a.differentiable.continuous⟩),
    ⟨isIncreasing_continuousMap β, hβ⟩, isIncreasing_continuousMap a, h⟩

/-- Two layers of the punctured plane given by increasing maps. -/
def middleStep (a₁ a₂ : IncreasingMap) (h : ∀ x y, a₁ y < a₂ x) : middleSteps :=
  ⟨(⟨a₁, a₁.differentiable.continuous⟩, ⟨a₂, a₂.differentiable.continuous⟩),
    isIncreasing_continuousMap a₁, isIncreasing_continuousMap a₂, h⟩

/-! ### Three layers -/

/-- The radial maps of three layers at a marked point, with an extension. -/
def leftTriples : Set ((C(ℝ, ℝ) × C(ℂ, ℝ)) × (C(ℝ, ℝ) × C(ℝ, ℝ))) :=
  {p | (IsIncreasing p.1.1 ∧ IsExtension p.1.1 p.1.2) ∧ p.2 ∈ middleSteps ∧
    IsBelow p.2.2 p.1.1}

theorem convex_leftTriples : Convex ℝ leftTriples := fun _ hp _ hq _ _ ha hb hab =>
  ⟨⟨hp.1.1.combo hq.1.1 ha hb hab, hp.1.2.combo hq.1.2 hab⟩,
    convex_middleSteps hp.2.1 hq.2.1 ha hb hab, hp.2.2.combo hq.2.2 ha hb hab⟩

theorem leftTriples_ext {p q : leftTriples} (h : p.1.1.1 = q.1.1.1)
    (h' : p.1.2 = q.1.2) : p = q :=
  Subtype.ext (Prod.ext (Prod.ext h (p.2.1.2.eq (h ▸ q.2.1.2))) h')

/-- The radial maps of three layers at a puncture. -/
def rightTriples : Set (C(ℝ, ℝ) × (C(ℝ, ℝ) × C(ℝ, ℝ))) :=
  {p | (IsIncreasing p.1 ∧ IsIdentityBelow p.1) ∧ p.2 ∈ middleSteps ∧ IsBelow p.1 p.2.1}

theorem convex_rightTriples : Convex ℝ rightTriples := fun _ hp _ hq _ _ ha hb hab =>
  ⟨⟨hp.1.1.combo hq.1.1 ha hb hab, hp.1.2.combo hq.1.2 hab⟩,
    convex_middleSteps hp.2.1 hq.2.1 ha hb hab, hp.2.2.combo hq.2.2 ha hb hab⟩

/-- The inner two layers, then with the outer one at the marked point. -/
def firstLeft (p : leftSteps × leftSteps) : leftTriples :=
  ⟨((p.2.1.1.1.comp p.1.1.1.1, extensionComp p.1.1.1.2 p.2.1.1.2),
      (p.2.1.2, p.2.1.1.1.comp p.1.1.2)),
    ⟨p.1.2.1.1.comp p.2.2.1.1, p.1.2.1.2.comp p.1.2.1.1 p.2.2.1.2⟩,
    ⟨p.2.2.2.1, p.1.2.2.1.comp p.2.2.1.1, fun x y => p.2.2.2.2 (p.1.1.2 x) y⟩,
    p.1.2.2.2.comp_right p.2.2.1.1⟩

/-- The middle two layers, then at the marked point. -/
def middleLeft (p : middleSteps × leftSteps) : leftTriples :=
  ⟨(p.2.1.1, (p.2.1.2.comp p.1.1.1, p.2.1.2.comp p.1.1.2)),
    p.2.2.1,
    ⟨p.1.2.1.comp p.2.2.2.1, p.1.2.2.1.comp p.2.2.2.1, p.1.2.2.2.comp_right p.2.2.2.1⟩,
    fun x y => p.2.2.2.2 x (p.1.1.2 y)⟩

/-- The outer two layers, then with the inner one at the puncture. -/
def secondRight (p : rightSteps × rightSteps) : rightTriples :=
  ⟨(p.2.1.1.comp p.1.1.1, (p.2.1.1.comp p.1.1.2, p.2.1.2)),
    ⟨p.1.2.1.1.comp p.2.2.1.1, fun x hx => (congrArg p.2.1.1 (p.1.2.1.2 x hx)).trans
      (p.2.2.1.2 x hx)⟩,
    ⟨p.1.2.2.1.comp p.2.2.1.1, p.2.2.2.1, fun x y => p.2.2.2.2 x (p.1.1.2 y)⟩,
    p.1.2.2.2.comp_right p.2.2.1.1⟩

/-- The middle two layers, then at the puncture. -/
def middleRight (p : middleSteps × rightSteps) : rightTriples :=
  ⟨(p.2.1.1, (p.2.1.2.comp p.1.1.1, p.2.1.2.comp p.1.1.2)),
    p.2.2.1,
    ⟨p.1.2.1.comp p.2.2.2.1, p.1.2.2.1.comp p.2.2.2.1, p.1.2.2.2.comp_right p.2.2.2.1⟩,
    fun x y => p.2.2.2.2 (p.1.1.1 x) y⟩

theorem continuous_firstLeft : Continuous firstLeft := by
  have hv : Continuous fun p : leftSteps × leftSteps => (p.1.1, p.2.1) :=
    (continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)
  refine Continuous.subtype_mk (Continuous.prodMk (Continuous.prodMk ?_ ?_) (Continuous.prodMk ?_ ?_)) _
  · exact ContinuousMap.continuous_comp'.comp ((continuous_fst.comp (continuous_fst.comp
      (continuous_fst.comp hv))).prodMk (continuous_fst.comp (continuous_fst.comp
        (continuous_snd.comp hv))))
  · exact continuous_extensionComp.comp ((continuous_snd.comp (continuous_fst.comp
      (continuous_fst.comp hv))).prodMk (continuous_snd.comp (continuous_fst.comp
        (continuous_snd.comp hv))))
  · exact continuous_snd.comp (continuous_snd.comp hv)
  · exact ContinuousMap.continuous_comp'.comp ((continuous_snd.comp
      (continuous_fst.comp hv)).prodMk (continuous_fst.comp (continuous_fst.comp
        (continuous_snd.comp hv))))

theorem continuous_middleLeft : Continuous middleLeft := by
  have hv : Continuous fun p : middleSteps × leftSteps => (p.1.1, p.2.1) :=
    (continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)
  have ha := continuous_snd.comp (continuous_snd.comp hv)
  refine Continuous.subtype_mk (Continuous.prodMk (continuous_fst.comp (continuous_snd.comp hv))
    (Continuous.prodMk ?_ ?_)) _
  · exact ContinuousMap.continuous_comp'.comp
      ((continuous_fst.comp (continuous_fst.comp hv)).prodMk ha)
  · exact ContinuousMap.continuous_comp'.comp
      ((continuous_snd.comp (continuous_fst.comp hv)).prodMk ha)

theorem continuous_secondRight : Continuous secondRight := by
  have hv : Continuous fun p : rightSteps × rightSteps => (p.1.1, p.2.1) :=
    (continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)
  have hβ := continuous_fst.comp (continuous_snd.comp hv)
  refine Continuous.subtype_mk (Continuous.prodMk ?_
    (Continuous.prodMk ?_ (continuous_snd.comp (continuous_snd.comp hv)))) _
  · exact ContinuousMap.continuous_comp'.comp
      ((continuous_fst.comp (continuous_fst.comp hv)).prodMk hβ)
  · exact ContinuousMap.continuous_comp'.comp
      ((continuous_snd.comp (continuous_fst.comp hv)).prodMk hβ)

theorem continuous_middleRight : Continuous middleRight := by
  have hv : Continuous fun p : middleSteps × rightSteps => (p.1.1, p.2.1) :=
    (continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)
  have ha := continuous_snd.comp (continuous_snd.comp hv)
  refine Continuous.subtype_mk (Continuous.prodMk (continuous_fst.comp (continuous_snd.comp hv))
    (Continuous.prodMk ?_ ?_)) _
  · exact ContinuousMap.continuous_comp'.comp
      ((continuous_fst.comp (continuous_fst.comp hv)).prodMk ha)
  · exact ContinuousMap.continuous_comp'.comp
      ((continuous_snd.comp (continuous_fst.comp hv)).prodMk ha)

/-! ### The gluings -/

variable {S S' : Surface.{u} false} {e : Surface.plane.{u} false ⟶ S} {j : S' ⟶ S}
  (hr : range ((Surface.forget false).map j) =
    {(Surface.forget false).map e (ModelDisk.ofPlane 0)}ᶜ)

theorem continuous_eval_map {T : Type*} [TopologicalSpace T] {f : T → C(ℝ, ℝ)}
    (hf : Continuous f) : Continuous fun q : T × ℝ => f q.1 q.2 :=
  continuous_eval.comp ((hf.comp continuous_fst).prodMk continuous_snd)

theorem continuous_extensionHom {T : Type*} [TopologicalSpace T] {f : T → C(ℝ, ℝ) × C(ℂ, ℝ)}
    (hf : Continuous f) (hi : ∀ t, IsIncreasing (f t).1)
    (he : ∀ t, IsExtension (f t).1 (f t).2) :
    Continuous fun t => planeRadial.{u} (hi t).map ((he t).extendsToOrigin (hi t)) :=
  continuous_planeRadial _ _ (fun t z => (f t).2 z)
    (continuous_eval.comp (((continuous_snd.comp hf).comp continuous_fst).prodMk continuous_snd))
    fun t z hz => (he t).2 z hz

theorem continuousOn_depth {T : Type*} [TopologicalSpace T] {f : T → C(ℝ, ℝ)}
    (hf : Continuous f) (hi : ∀ t, IsIncreasing (f t)) (hz : ∀ t, IsIdentityBelow (f t)) :
    ContinuousOn (fun q : T × ℂ => (RadialDepth.ofRadial (hi q.1).map (hz q.1)).depth q.2)
      (univ ×ˢ {0}ᶜ) :=
  (continuous_eval_map hf).comp_continuousOn (continuousOn_fst.prodMk
    ((Real.continuousOn_log.comp continuous_norm.continuousOn
      fun _ hz => norm_ne_zero_iff.2 hz).neg.comp continuousOn_snd fun _ hq => hq.2))

/-- Two layers glued at the marked point, next to the punctured surface. -/
def leftHom (S' : Surface.{u} false) (p : leftSteps) :
    markedTriple (unmarked S') (unmarked puncturedPlane.{u}) markedPlane ⟶
      markedPair (unmarked S') markedPlane :=
  gapBesideLeft S' p.2.1.1.map p.2.2.1.map (p.2.1.2.extendsToOrigin p.2.1.1) p.2.2.2

theorem continuous_leftHom : Continuous (leftHom.{u} S') :=
  continuous_gapBesideLeft _ _ _ (continuous_extensionHom (f := fun p : leftSteps => p.1.1)
      (continuous_fst.comp continuous_subtype_val) _ fun p => p.2.1.2)
    (continuous_eval_map (f := fun p : leftSteps => p.1.2)
      (continuous_snd.comp continuous_subtype_val)) _

/-- Two layers glued at the puncture, next to the marked plane. -/
def rightHom (p : rightSteps) :
    markedTriple (unmarked S') (unmarked puncturedPlane.{u}) markedPlane ⟶
      markedPair (unmarked S') markedPlane :=
  gapBesideRight hr p.2.1.1.map p.2.2.1.map p.2.1.2 p.2.2.2

theorem continuous_rightHom : Continuous (rightHom hr) :=
  continuous_gapBesideRight hr _ _ _ (continuous_eval_map (f := fun p : rightSteps => p.1.1)
      (continuous_fst.comp continuous_subtype_val))
    (continuous_eval_map (f := fun p : rightSteps => p.1.2)
      (continuous_snd.comp continuous_subtype_val)) _

/-- The inner two of three layers glued at the marked point. -/
def firstHom (S' : Surface.{u} false) (p : leftSteps) :
    markedQuad (unmarked S') (unmarked puncturedPlane.{u}) (unmarked puncturedPlane) markedPlane ⟶
      markedTriple (unmarked S') (unmarked puncturedPlane) markedPlane :=
  quadFirstAt S' p.2.1.1.map p.2.2.1.map (p.2.1.2.extendsToOrigin p.2.1.1) p.2.2.2

theorem continuous_firstHom : Continuous (firstHom.{u} S') := by
  unfold firstHom quadFirstAt
  exact continuous_quadHom (Y := markedTriple (unmarked S') (unmarked puncturedPlane) markedPlane)
      _ _ _ _ _ continuous_const continuous_const
      (((Surface.continuous_comp false _ _ _).comp
        ((continuous_radialPunctured _ (continuous_eval_map (f := fun p : leftSteps => p.1.2)
          (continuous_snd.comp continuous_subtype_val))).prodMk continuous_const)).subtype_mk _)
      ((continuous_extensionHom (f := fun p : leftSteps => p.1.1)
        (continuous_fst.comp continuous_subtype_val) _ fun p => p.2.1.2).subtype_mk _) _ _

/-- The outer two of three layers glued at the puncture. -/
def secondHom (p : rightSteps) :
    markedQuad (unmarked S') (unmarked puncturedPlane.{u}) (unmarked puncturedPlane) markedPlane ⟶
      markedTriple (unmarked S') (unmarked puncturedPlane) markedPlane :=
  quadSecondAt hr p.2.1.1.map p.2.2.1.map p.2.1.2 p.2.2.2

theorem continuous_secondHom : Continuous (secondHom hr) := by
  unfold secondHom quadSecondAt
  exact continuous_quadHom (Y := markedTriple (unmarked S') (unmarked puncturedPlane) markedPlane)
      _ _ _ _ _
      ((continuous_unmarkedFunctor_map _ _).comp (continuous_radialPush hr _
        (continuousOn_depth (f := fun p : rightSteps => p.1.1)
          (continuous_fst.comp continuous_subtype_val) (fun p => p.2.1.1) fun p => p.2.1.2)))
      ((continuous_unmarkedFunctor_map _ _).comp ((Surface.continuous_comp false _ _ _).comp
        ((continuous_radialPunctured _ (continuous_eval_map (f := fun p : rightSteps => p.1.2)
          (continuous_snd.comp continuous_subtype_val))).prodMk continuous_const)))
      continuous_const continuous_const _ _

/-- The middle two of three layers glued. -/
def middleHom (S' : Surface.{u} false) (p : middleSteps) :
    markedQuad (unmarked S') (unmarked puncturedPlane.{u}) (unmarked puncturedPlane) markedPlane ⟶
      markedTriple (unmarked S') (unmarked puncturedPlane) markedPlane :=
  quadMiddleAt S' p.2.1.map p.2.2.1.map p.2.2.2

theorem continuous_middleHom : Continuous (middleHom.{u} S') := by
  unfold middleHom quadMiddleAt
  exact continuous_quadHom (Y := markedTriple (unmarked S') (unmarked puncturedPlane) markedPlane)
      _ _ _ _ _ continuous_const
      ((continuous_unmarkedFunctor_map _ _).comp
        (continuous_radialPunctured _ (continuous_eval_map (f := fun p : middleSteps => p.1.1)
          (continuous_fst.comp continuous_subtype_val))))
      ((continuous_unmarkedFunctor_map _ _).comp
        (continuous_radialPunctured _ (continuous_eval_map (f := fun p : middleSteps => p.1.2)
          (continuous_snd.comp continuous_subtype_val))))
      continuous_const _ _

/-- Three layers at the marked point. -/
def leftTripleHom (S' : Surface.{u} false) (p : leftTriples) :
    markedQuad (unmarked S') (unmarked puncturedPlane.{u}) (unmarked puncturedPlane) markedPlane ⟶
      markedPair (unmarked S') markedPlane :=
  quadLeft S' p.2.1.1.map p.2.2.1.1.map p.2.2.1.2.1.map (p.2.1.2.extendsToOrigin p.2.1.1)
    p.2.2.2 p.2.2.1.2.2

theorem continuous_leftTripleHom : Continuous (leftTripleHom.{u} S') := by
  unfold leftTripleHom quadLeft
  exact continuous_quadHom (Y := markedPair (unmarked S') markedPlane) _ _ _ _ _ continuous_const
      (((Surface.continuous_comp false _ _ _).comp
        ((continuous_radialPunctured _ (continuous_eval_map (f := fun p : leftTriples => p.1.2.1)
          (continuous_fst.comp (continuous_snd.comp continuous_subtype_val)))).prodMk
            continuous_const)).subtype_mk _)
      (((Surface.continuous_comp false _ _ _).comp
        ((continuous_radialPunctured _ (continuous_eval_map (f := fun p : leftTriples => p.1.2.2)
          (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)))).prodMk
            continuous_const)).subtype_mk _)
      ((continuous_extensionHom (f := fun p : leftTriples => p.1.1)
        (continuous_fst.comp continuous_subtype_val) _ fun p => p.2.1.2).subtype_mk _) _ _

/-- Three layers at the puncture. -/
def rightTripleHom (p : rightTriples) :
    markedQuad (unmarked S') (unmarked puncturedPlane.{u}) (unmarked puncturedPlane) markedPlane ⟶
      markedPair (unmarked S') markedPlane :=
  quadRight hr p.2.1.1.map p.2.2.1.1.map p.2.2.1.2.1.map p.2.1.2 p.2.2.2 p.2.2.1.2.2

theorem continuous_rightTripleHom : Continuous (rightTripleHom hr) := by
  unfold rightTripleHom quadRight
  exact continuous_quadHom (Y := markedPair (unmarked S') markedPlane) _ _ _ _ _
      ((continuous_unmarkedFunctor_map _ _).comp (continuous_radialPush hr _
        (continuousOn_depth (f := fun p : rightTriples => p.1.1)
          (continuous_fst.comp continuous_subtype_val) (fun p => p.2.1.1) fun p => p.2.1.2)))
      ((continuous_unmarkedFunctor_map _ _).comp ((Surface.continuous_comp false _ _ _).comp
        ((continuous_radialPunctured _ (continuous_eval_map (f := fun p : rightTriples => p.1.2.1)
          (continuous_fst.comp (continuous_snd.comp continuous_subtype_val)))).prodMk
            continuous_const)))
      ((continuous_unmarkedFunctor_map _ _).comp ((Surface.continuous_comp false _ _ _).comp
        ((continuous_radialPunctured _ (continuous_eval_map (f := fun p : rightTriples => p.1.2.2)
          (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)))).prodMk
            continuous_const)))
      continuous_const _ _

theorem firstHom_leftHom (p q : leftSteps) :
    firstHom S' p ≫ leftHom S' q = leftTripleHom S' (firstLeft (p, q)) :=
  quadFirstAt_gapBesideLeft _ _ _ _

theorem middleHom_leftHom (p : middleSteps) (q : leftSteps) :
    middleHom S' p ≫ leftHom S' q = leftTripleHom S' (middleLeft (p, q)) :=
  quadMiddleAt_gapBesideLeft _ _ _

theorem secondHom_rightHom (p q : rightSteps) :
    secondHom hr p ≫ rightHom hr q = rightTripleHom hr (secondRight (p, q)) :=
  quadSecondAt_gapBesideRight hr _ _ _ _

theorem middleHom_rightHom (p : middleSteps) (q : rightSteps) :
    middleHom S' p ≫ rightHom hr q = rightTripleHom hr (middleRight (p, q)) :=
  quadMiddleAt_gapBesideRight hr _ _ _

theorem firstHom_rightHom (p : leftSteps) (q : rightSteps) :
    firstHom S' p ≫ rightHom hr q = secondHom hr q ≫ leftHom S' p :=
  quadFirstAt_gapBesideRight hr _ _ _ _

end FactorizationHomology.Bridge

end
