/-
Paths of almost complex structures carried by a diffeomorphism of open sets.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Pullback
import Canon.Lemmas.FloerAnalysis.TR.PathSpace.Complete

/-!
# Paths carried by a partial diffeomorphism

A diffeomorphism `Φ` of an open set of `X` onto an open set of `X'` carries a path `J` to the path
that is its conjugate on the image and a fixed path `c` elsewhere.  Where the conjugates are `c`
on an open set that covers the rest of `X'`, the carried path is smooth and depends continuously
on `J`; holomorphic discs in the open set go to holomorphic discs.

## Main definitions and results

* `FloerAnalysis.Stab.pushPath`: the carried path.
* `FloerAnalysis.Stab.isAlmostComplexPath_pushPath`: it is a path of almost complex structures.
* `FloerAnalysis.Stab.tendsto_pushPath`: it depends continuously on the path.
* `FloerAnalysis.Stab.isHolomorphicDisk_of_intertwinesOn`: holomorphic discs are carried.
* `FloerAnalysis.Stab.dense_preimage_of_inverse`: generic sets pull back along mutually inverse
  continuous maps of path spaces.
-/

open scoped Manifold ContDiff Topology
open HeegaardFloer HeegaardFloer.PathCoefficients Set Filter

noncomputable section

namespace FloerAnalysis.Stab

/-- Maps that are inverse to each other up to inseparable points pull a dense countable
intersection of open sets back to one. -/
theorem dense_preimage_of_inverse {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {f : A → B} {k : B → A} (hk : Continuous k) (hfk : ∀ b, Inseparable (f (k b)) b)
    (hkf : ∀ a, Inseparable (k (f a)) a) {G : Set B} (hG : IsGδ G) (hd : Dense G) :
    Dense (f ⁻¹' G) := by
  rw [dense_iff_inter_open]
  rintro O hO ⟨a, ha⟩
  obtain ⟨b, hb, hbG⟩ := hd.inter_open_nonempty (k ⁻¹' O) (hO.preimage hk)
    ⟨f a, ((hkf a).mem_open_iff hO).2 ha⟩
  refine ⟨k b, hb, ?_⟩
  obtain ⟨T, hTo, -, rfl⟩ := hG
  exact fun t ht => ((hfk b).mem_open_iff (hTo t ht)).2 (hbG t ht)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X X' : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [TopologicalSpace X'] [ChartedSpace E X']

/-- A diffeomorphism of open sets carries a path to its conjugate on the image, continued by
`c`. -/
def pushPath (Φ : OpenPartialHomeomorph X X') (c : EndomorphismPath 𝓘(ℝ, E) X')
    (J : EndomorphismPath 𝓘(ℝ, E) X) : EndomorphismPath 𝓘(ℝ, E) X' := fun s y =>
  open Classical in
  if y ∈ Φ.target then
    (show E →L[ℝ] E from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ (Φ.symm y)).comp
      ((show E →L[ℝ] E from J s (Φ.symm y)).comp
        (show E →L[ℝ] E from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ.symm y))
  else c s y

variable {Φ : OpenPartialHomeomorph X X'} {c : EndomorphismPath 𝓘(ℝ, E) X'}
  {J : EndomorphismPath 𝓘(ℝ, E) X}

/-- The carried path on the image is the conjugate. -/
theorem pushPath_apply {s : ℝ} {y : X'} (hy : y ∈ Φ.target) (v : E) :
    pushPath Φ c J s y v = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ (Φ.symm y)
      (J s (Φ.symm y) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ.symm y v)) := by
  have h : (show E →L[ℝ] E from pushPath Φ c J s y) =
      (show E →L[ℝ] E from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ (Φ.symm y)).comp
        ((show E →L[ℝ] E from J s (Φ.symm y)).comp
          (show E →L[ℝ] E from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ.symm y)) := if_pos hy
  exact ContinuousLinearMap.ext_iff.1 h v

/-- Off the image the carried path is the fixed one. -/
theorem pushPath_of_notMem {s : ℝ} {y : X'} (hy : y ∉ Φ.target) :
    pushPath Φ c J s y = c s y := if_neg hy

variable (hΦ : Φ.MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, E))

include hΦ in
/-- The derivative carries the path to the carried path. -/
theorem mfderiv_apply_pushPath (s : ℝ) {x : X} (hx : x ∈ Φ.source) (v : TangentSpace 𝓘(ℝ, E) x) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ x (J s x v) =
      pushPath Φ c J s (Φ x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ x v) := by
  refine Eq.trans ?_ (pushPath_apply (Φ.map_source hx) _).symm
  have key : ∀ z, z = x →
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ z
        (J s z (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ.symm (Φ x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ x v))) =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ x (J s x v) := by
    rintro z rfl
    exact congrArg (fun w => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ z (J s z w))
      (ContinuousLinearMap.ext_iff.1 (hΦ.symm_comp_deriv hx) v)
  exact (key _ (Φ.left_inv hx)).symm

include hΦ in
/-- Carried back, the carried path is the path on the domain. -/
theorem pushPath_symm_pushPath (c₀ : EndomorphismPath 𝓘(ℝ, E) X) (s : ℝ) {x : X}
    (hx : x ∈ Φ.source) : pushPath Φ.symm c₀ (pushPath Φ c J) s x = J s x := by
  refine ContinuousLinearMap.ext fun v => ?_
  refine Eq.trans (pushPath_apply (Φ := Φ.symm) (show x ∈ Φ.symm.target from hx) (show E from v)) ?_
  refine (congrArg (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ.symm (Φ x))
    (mfderiv_apply_pushPath (c := c) (J := J) hΦ s hx v).symm).trans ?_
  exact ContinuousLinearMap.ext_iff.1 (hΦ.symm_comp_deriv hx) (J s x v)

include hΦ in
/-- Where the path squares to `-1`, so does the carried one. -/
theorem pushPath_sq {s : ℝ} (hs : ∀ x v, J s x (J s x v) = -v) {y : X'} (hy : y ∈ Φ.target)
    (v : E) : pushPath Φ c J s y (pushPath Φ c J s y v) = -v := by
  obtain ⟨x, hx, rfl⟩ : ∃ x ∈ Φ.source, Φ x = y := ⟨_, Φ.map_target hy, Φ.right_inv hy⟩
  obtain ⟨w, rfl⟩ := hΦ.mfderiv_surjective hx v
  have h₁ := mfderiv_apply_pushPath (c := c) (J := J) hΦ s hx w
  have h₂ := mfderiv_apply_pushPath (c := c) (J := J) hΦ s hx (J s x w)
  refine (congrArg (pushPath Φ c J s (Φ x)) h₁.symm).trans (h₂.symm.trans ?_)
  exact (congrArg (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ x) (hs x w)).trans (map_neg _ w)

/-- A disc in the domain is carried to a holomorphic disc by a map that carries the structures. -/
theorem isHolomorphicDisk_of_intertwinesOn {J' : EndomorphismPath 𝓘(ℝ, E) X'}
    (hd : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ Φ Φ.source)
    (hJ : ∀ s, ∀ x ∈ Φ.source, ∀ v, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ x (J s x v) =
      J' s (Φ x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ x v))
    {u : C(Metric.closedBall (0 : ℂ) 1, X)} {v : C(Metric.closedBall (0 : ℂ) 1, X')}
    (hu : ∀ z, u z ∈ Φ.source) (hv : ∀ z, v z = Φ (u z))
    (hol : IsHolomorphicDisk 𝓘(ℝ, E) J u) : IsHolomorphicDisk 𝓘(ℝ, E) J' v := by
  have hsrc : ∀ z, diskExtension u z ∈ Φ.source := fun z => by
    simp only [diskExtension]
    split_ifs <;> exact hu _
  have hext : diskExtension v = Φ ∘ diskExtension u := funext fun z => by
    simp only [diskExtension, Function.comp_apply]
    split_ifs <;> exact hv _
  show ContMDiffOn _ _ _ (diskExtension v) _ ∧ _
  rw [hext]
  refine ⟨hd.comp hol.1 fun z _ => hsrc z, fun z hz => ?_⟩
  have h1 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension u) z :=
    (hol.1.contMDiffAt (Metric.isOpen_ball.mem_nhds hz)).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) Φ (diskExtension u z) :=
    (hd.contMDiffAt (Φ.open_source.mem_nhds (hsrc z))).mdifferentiableAt (by simp)
  rw [mfderiv_comp z h2 h1]
  change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ (diskExtension u z)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension u) z Complex.I) =
    J' (stripCoordinate z) (Φ (diskExtension u z)) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ (diskExtension u z)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension u) z (1 : ℂ)))
  rw [hol.2 z hz]
  exact hJ _ _ (hsrc z) _

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X] [IsManifold 𝓘(ℝ, E) ∞ X']
  (hd : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ Φ Φ.source)
  (hd' : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ Φ.symm Φ.target)

omit [FiniteDimensional ℝ E] in
/-- The chain rule for a map between charts. -/
theorem fderiv_chartMap_apply' {f : X' → X} {x₀ : X'} {x₁ : X} {y : E}
    (hy : y ∈ chartMapDomain (E := E) f x₀ x₁)
    (hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) f ((extChartAt 𝓘(ℝ, E) x₀).symm y)) (v : E) :
    fderiv ℝ (chartMap f x₀ x₁) y v =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₁) (f ((extChartAt 𝓘(ℝ, E) x₀).symm y))
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f ((extChartAt 𝓘(ℝ, E) x₀).symm y)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm y v)) := by
  have h1 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm y :=
    ((contMDiffOn_extChartAt_symm (n := ∞) x₀).contMDiffAt
      ((isOpen_extChartAt_target x₀).mem_nhds hy.1)).mdifferentiableAt (by simp)
  have h3 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₁)
      (f ((extChartAt 𝓘(ℝ, E) x₀).symm y)) := mdifferentiableAt_extChartAt hy.2
  rw [← mfderiv_eq_fderiv, chartMap, mfderiv_comp y h3 (hf.comp y h1), mfderiv_comp y hf h1]
  rfl

/-- The coordinates in the chart at `y₀` of the image points that come from the chart at `x₁`. -/
def pushChartDomain (Φ : OpenPartialHomeomorph X X') (y₀ : X') (x₁ : X) : Set E :=
  chartMapDomain (E := E) Φ.symm y₀ x₁ ∩
    (extChartAt 𝓘(ℝ, E) y₀).symm ⁻¹' Φ.target

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X] [IsManifold 𝓘(ℝ, E) ∞ X'] in
/-- The domain is open. -/
theorem isOpen_pushChartDomain (y₀ : X') (x₁ : X) : IsOpen (pushChartDomain (E := E) Φ y₀ x₁) := by
  have h : IsOpen ((extChartAt 𝓘(ℝ, E) y₀).target ∩
      (extChartAt 𝓘(ℝ, E) y₀).symm ⁻¹' (Φ.target ∩ Φ.symm ⁻¹' (chartAt E x₁).source)) :=
    (continuousOn_extChartAt_symm y₀).isOpen_inter_preimage (isOpen_extChartAt_target y₀)
      (Φ.continuousOn_symm.isOpen_inter_preimage Φ.open_target (chartAt E x₁).open_source)
  convert h using 1
  ext q
  simp only [pushChartDomain, chartMapDomain, mem_inter_iff, mem_preimage, Function.comp_apply]
  tauto

/-- The conjugation of coefficients by the derivatives of the chart maps. -/
def conjugation (Φ : OpenPartialHomeomorph X X') (y₀ : X') (x₁ : X) (q : ℝ × E) :
    (E →L[ℝ] E) →L[ℝ] E →L[ℝ] E :=
  (ContinuousLinearMap.compL ℝ E E E
      (fderiv ℝ (chartMap Φ x₁ y₀) (chartMap Φ.symm y₀ x₁ q.2))).comp
    ((ContinuousLinearMap.compL ℝ E E E).flip (fderiv ℝ (chartMap Φ.symm y₀ x₁) q.2))

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X] [IsManifold 𝓘(ℝ, E) ∞ X'] in
/-- The image of a coordinate in the domain. -/
theorem chartMap_mem {y₀ : X'} {x₁ : X} {y : E} (hy : y ∈ pushChartDomain (E := E) Φ y₀ x₁) :
    chartMap Φ.symm y₀ x₁ y ∈ (extChartAt 𝓘(ℝ, E) x₁).target ∧
      (extChartAt 𝓘(ℝ, E) x₁).symm (chartMap Φ.symm y₀ x₁ y) =
        Φ.symm ((extChartAt 𝓘(ℝ, E) y₀).symm y) ∧
      chartMap Φ.symm y₀ x₁ y ∈ (extChartAt 𝓘(ℝ, E) x₁).target ∩
        (extChartAt 𝓘(ℝ, E) x₁).symm ⁻¹' Φ.source ∧
      chartMap Φ.symm y₀ x₁ y ∈ chartMapDomain (E := E) Φ x₁ y₀ := by
  have hx : Φ.symm ((extChartAt 𝓘(ℝ, E) y₀).symm y) ∈ (extChartAt 𝓘(ℝ, E) x₁).source := by
    rw [extChartAt_source]
    exact hy.1.2
  have h1 := (extChartAt 𝓘(ℝ, E) x₁).map_source hx
  have h2 := (extChartAt 𝓘(ℝ, E) x₁).left_inv hx
  refine ⟨h1, h2, ⟨h1, ?_⟩, h1, ?_⟩
  · rw [mem_preimage]
    exact h2.symm ▸ Φ.map_target hy.2
  · rw [mem_preimage, Function.comp_apply]
    simp only [chartMap, Function.comp_apply] at h2 ⊢
    rw [h2, Φ.right_inv hy.2, ← extChartAt_source 𝓘(ℝ, E) y₀]
    exact (extChartAt 𝓘(ℝ, E) y₀).map_target hy.1.1

include hd hd' in
omit [FiniteDimensional ℝ E] in
/-- The coefficients of the carried path are those of the path, conjugated. -/
theorem coefficients_pushPath {y₀ : X'} {x₁ : X} {q : ℝ × E}
    (hq : q.2 ∈ pushChartDomain (E := E) Φ y₀ x₁) :
    coefficients (pushPath Φ c J) y₀ q = conjugation Φ y₀ x₁ q
      (coefficients J x₁ (q.1, chartMap Φ.symm y₀ x₁ q.2)) := by
  have : IsManifold 𝓘(ℝ, E) 1 X := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  set y' := (extChartAt 𝓘(ℝ, E) y₀).symm q.2 with hy'
  have hyt : y' ∈ Φ.target := hq.2
  obtain ⟨hz, hzx, -, hzd⟩ := chartMap_mem hq
  set z := chartMap Φ.symm y₀ x₁ q.2 with hzdef
  have hxs : Φ.symm y' ∈ Φ.source := Φ.map_target hyt
  have hx₁ : Φ.symm y' ∈ (extChartAt 𝓘(ℝ, E) x₁).source := by
    rw [extChartAt_source]
    exact hq.1.2
  have hB := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := 𝓘(ℝ, E)) hx₁
  rw [modelWithCornersSelf_coe, range_id, mfderivWithin_univ] at hB
  refine ContinuousLinearMap.ext fun v => ?_
  show mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) y₀) y'
      (pushPath Φ c J q.1 y' (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) y₀).symm q.2 v)) =
    fderiv ℝ (chartMap Φ x₁ y₀) z
      (coefficients J x₁ (q.1, z) (fderiv ℝ (chartMap Φ.symm y₀ x₁) q.2 v))
  set w : E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ.symm y'
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) y₀).symm q.2 v) with hw
  have hin : fderiv ℝ (chartMap Φ.symm y₀ x₁) q.2 v =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₁) (Φ.symm y') w :=
    fderiv_chartMap_apply' hq.1
      ((hd'.contMDiffAt (Φ.open_target.mem_nhds hyt)).mdifferentiableAt (by simp)) v
  have hout : ∀ u : E, fderiv ℝ (chartMap Φ x₁ y₀) z u =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) y₀) (Φ ((extChartAt 𝓘(ℝ, E) x₁).symm z))
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ ((extChartAt 𝓘(ℝ, E) x₁).symm z)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₁).symm z u)) :=
    fderiv_chartMap_apply' (f := Φ) hzd ((hd.contMDiffAt
      (Φ.open_source.mem_nhds (hzx.symm ▸ hxs))).mdifferentiableAt (by simp))
  have hmid : ∀ a : X, a = Φ.symm y' →
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) y₀) (Φ a)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ a (J q.1 a
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₁).symm z
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₁) (Φ.symm y') w)))) =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) y₀) y'
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ (Φ.symm y') (J q.1 (Φ.symm y') w)) := by
    rintro a rfl
    rw [Φ.right_inv hyt]
    exact congrArg (fun u => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) y₀) y'
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ (Φ.symm y') (J q.1 (Φ.symm y') u)))
      (ContinuousLinearMap.ext_iff.1 hB w)
  refine (congrArg (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) y₀) y')
    (pushPath_apply (c := c) (J := J) hyt _)).trans ?_
  refine Eq.trans ?_ ((congrArg (fun u => fderiv ℝ (chartMap Φ x₁ y₀) z
    (coefficients J x₁ (q.1, z) u)) hin).symm)
  rw [hout]
  have hBA := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt (I := 𝓘(ℝ, E)) hz
  rw [modelWithCornersSelf_coe, range_id, mfderivWithin_univ] at hBA
  refine ((hmid _ hzx).symm.trans ?_)
  exact congrArg (fun u => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) y₀) _
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ _ u))
    (ContinuousLinearMap.ext_iff.1 hBA _).symm

include hd hd' in
omit [FiniteDimensional ℝ E] in
/-- The chart map and the conjugation are smooth. -/
theorem contDiffOn_conjugation (y₀ : X') (x₁ : X) :
    ContDiffOn ℝ ∞ (fun q : ℝ × E => (q.1, chartMap Φ.symm y₀ x₁ q.2))
        (Icc (0 : ℝ) 1 ×ˢ pushChartDomain (E := E) Φ y₀ x₁) ∧
      ContDiffOn ℝ ∞ (conjugation Φ y₀ x₁) (Icc (0 : ℝ) 1 ×ˢ pushChartDomain (E := E) Φ y₀ x₁) := by
  have hg : ContDiffOn ℝ ∞ (chartMap (E := E) Φ.symm y₀ x₁) (pushChartDomain Φ y₀ x₁) :=
    contMDiffOn_iff_contDiffOn.1 <| contMDiffOn_extChartAt.comp
      (hd'.comp ((contMDiffOn_extChartAt_symm y₀).mono fun _ h => h.1.1) fun _ h => h.2)
      fun _ h => h.1.2
  set V : Set E := chartMapDomain (E := E) Φ x₁ y₀ ∩
    (extChartAt 𝓘(ℝ, E) x₁).symm ⁻¹' Φ.source with hV
  have hVo : IsOpen V := by
    have h : IsOpen ((extChartAt 𝓘(ℝ, E) x₁).target ∩
        (extChartAt 𝓘(ℝ, E) x₁).symm ⁻¹' (Φ.source ∩ Φ ⁻¹' (chartAt E y₀).source)) :=
      (continuousOn_extChartAt_symm x₁).isOpen_inter_preimage (isOpen_extChartAt_target x₁)
        (Φ.continuousOn.isOpen_inter_preimage Φ.open_source (chartAt E y₀).open_source)
    convert h using 1
    ext w
    simp only [hV, chartMapDomain, mem_inter_iff, mem_preimage, Function.comp_apply]
    tauto
  have hf : ContDiffOn ℝ ∞ (chartMap (E := E) Φ x₁ y₀) V :=
    contMDiffOn_iff_contDiffOn.1 <| contMDiffOn_extChartAt.comp
      (hd.comp ((contMDiffOn_extChartAt_symm x₁).mono fun _ h => h.1.1) fun _ h => h.2)
      fun _ h => h.1.2
  have hm : MapsTo (chartMap (E := E) Φ.symm y₀ x₁) (pushChartDomain Φ y₀ x₁) V := fun y hy =>
    ⟨(chartMap_mem hy).2.2.2, (chartMap_mem hy).2.2.1.2⟩
  have hg' : ContDiffOn ℝ ∞ (fun q : ℝ × E => chartMap (E := E) Φ.symm y₀ x₁ q.2)
      (Icc (0 : ℝ) 1 ×ˢ pushChartDomain Φ y₀ x₁) :=
    hg.comp contDiff_snd.contDiffOn fun q hq => hq.2
  refine ⟨contDiff_fst.contDiffOn.prodMk hg', ?_⟩
  have hA := (hf.fderiv_of_isOpen hVo (m := ∞) le_rfl).comp hg' fun q hq => hm hq.2
  have hB : ContDiffOn ℝ ∞ (fun q : ℝ × E => fderiv ℝ (chartMap (E := E) Φ.symm y₀ x₁) q.2)
      (Icc (0 : ℝ) 1 ×ˢ pushChartDomain Φ y₀ x₁) :=
    (hg.fderiv_of_isOpen (isOpen_pushChartDomain y₀ x₁) (m := ∞) le_rfl).comp
      contDiff_snd.contDiffOn fun q hq => hq.2
  exact ((ContinuousLinearMap.compL ℝ E E E).contDiff.comp_contDiffOn hA).clm_comp
    ((ContinuousLinearMap.compL ℝ E E E).flip.contDiff.comp_contDiffOn hB)

variable (hc : IsAlmostComplexPath 𝓘(ℝ, E) c) {N : Set X'} (hN : IsOpen N)
  (hcov : ∀ y, y ∈ Φ.target ∨ y ∈ N)

include hd hd' hc hN hcov

/-- **The carried path is a path of almost complex structures.** -/
theorem isAlmostComplexPath_pushPath (hJ : IsAlmostComplexPath 𝓘(ℝ, E) J)
    (hJN : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ N, pushPath Φ c J s y = c s y) :
    IsAlmostComplexPath 𝓘(ℝ, E) (pushPath Φ c J) := by
  have hmd : Φ.MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, E) :=
    ⟨hd.mdifferentiableOn (by simp), hd'.mdifferentiableOn (by simp)⟩
  refine isAlmostComplexPath_of_contDiffOn_coefficients (fun s hs y v => ?_) fun y₀ q hq => ?_
  · by_cases hy : y ∈ Φ.target
    · exact pushPath_sq hmd (hJ.1 s hs) hy v
    · rw [pushPath_of_notMem hy]
      exact hc.1 s hs y v
  set y := (extChartAt 𝓘(ℝ, E) y₀).symm q.2 with hy
  rcases hcov y with hyt | hyN
  · set x₁ := Φ.symm y
    set s : Set (ℝ × E) := Icc (0 : ℝ) 1 ×ˢ pushChartDomain Φ y₀ x₁
    have hqT : q.2 ∈ pushChartDomain (E := E) Φ y₀ x₁ := ⟨⟨hq.2, mem_chart_source E x₁⟩, hyt⟩
    obtain ⟨hH, hL⟩ := contDiffOn_conjugation hd hd' y₀ x₁
    have hsm : ContDiffOn ℝ ∞ (coefficients (pushPath Φ c J) y₀) s :=
      (hL.clm_apply ((contDiffOn_coefficients hJ.2 x₁).comp hH fun p hp =>
        ⟨hp.1, (chartMap_mem hp.2).1⟩)).congr fun p hp => coefficients_pushPath hd hd' hp.2
    refine (hsm q ⟨hq.1, hqT⟩).mono_of_mem_nhdsWithin ?_
    exact inter_mem_nhdsWithin _ ((isOpen_univ.prod (isOpen_pushChartDomain y₀ x₁)).mem_nhds
      (⟨trivial, hqT⟩ : q ∈ (univ : Set ℝ) ×ˢ _)) |> mem_of_superset <| fun p hp =>
        ⟨hp.1.1, hp.2.2⟩
  · set T : Set E := (extChartAt 𝓘(ℝ, E) y₀).target ∩ (extChartAt 𝓘(ℝ, E) y₀).symm ⁻¹' N
    have hT : IsOpen T := (continuousOn_extChartAt_symm y₀).isOpen_inter_preimage
      (isOpen_extChartAt_target y₀) hN
    refine ((contDiffOn_coefficients hc.2 y₀) q hq).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [inter_mem_nhdsWithin (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, E) y₀).target)
        ((isOpen_univ.prod hT).mem_nhds (⟨trivial, hq.2, hyN⟩ : q ∈ (univ : Set ℝ) ×ˢ T))]
        with p hp
      simp only [coefficients]
      rw [hJN p.1 hp.1.1 _ hp.2.2.2]
    · simp only [coefficients]
      rw [hJN q.1 hq.1 _ hyN]

omit hc in
/-- **The carried path depends continuously on the path.** -/
theorem tendsto_pushPath {ι : Type*} {l : Filter ι} {F : ι → EndomorphismPath 𝓘(ℝ, E) X}
    (hF : ∀ᶠ i in l, IsAlmostComplexPath 𝓘(ℝ, E) (F i))
    (hJ : IsAlmostComplexPath 𝓘(ℝ, E) J)
    (hFN : ∀ᶠ i in l, ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ N, pushPath Φ c (F i) s y = c s y)
    (hJN : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ N, pushPath Φ c J s y = c s y)
    (hlim : Tendsto F l (𝓝 J)) :
    Tendsto (fun i => pushPath Φ c (F i)) l (𝓝 (pushPath Φ c J)) := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  have hlim' := PathSpace.tendsto_nhds_iff.1 hlim
  rw [PathSpace.tendsto_nhds_iff]
  intro y₀ k K hK hKS
  rw [PathSpace.tendstoUniformlyOn_deriv_iff]
  intro ε hε
  refine hK.induction_on (p := fun A => ∀ᶠ i in l, ∀ q ∈ A,
      dist (PathSpace.coeffDeriv (pushPath Φ c J) y₀ k q)
        (PathSpace.coeffDeriv (pushPath Φ c (F i)) y₀ k q) < ε)
    (Eventually.of_forall fun i q hq => hq.elim)
    (fun A B hAB hB => hB.mono fun i hi q hq => hi q (hAB hq))
    (fun A B hA hB => (hA.and hB).mono fun i hi q hq => hq.elim (hi.1 q) (hi.2 q))
    fun q₀ hq₀ => ?_
  rcases hcov ((extChartAt 𝓘(ℝ, E) y₀).symm q₀.2) with hyt | hyN
  swap
  · set T : Set E := (extChartAt 𝓘(ℝ, E) y₀).target ∩ (extChartAt 𝓘(ℝ, E) y₀).symm ⁻¹' N
    have hT : IsOpen T := (continuousOn_extChartAt_symm y₀).isOpen_inter_preimage
      (isOpen_extChartAt_target y₀) hN
    refine ⟨K ∩ univ ×ˢ T, inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds
      ((isOpen_univ.prod hT).mem_nhds ⟨trivial, (hKS hq₀).2, hyN⟩)), ?_⟩
    filter_upwards [hFN] with i hi q hq
    have heq : EqOn (coefficients (pushPath Φ c J) y₀) (coefficients (pushPath Φ c (F i)) y₀)
        (Icc (0 : ℝ) 1 ×ˢ T) := fun p hp => by
      simp only [coefficients]
      rw [hJN p.1 hp.1 _ hp.2.2, hi p.1 hp.1 _ hp.2.2]
    simp only [PathSpace.coeffDeriv, PathSpace.chartDomain]
    rw [← iteratedFDerivWithin_Icc_prod_of_subset hT inter_subset_left _ k hq.2.2,
      ← iteratedFDerivWithin_Icc_prod_of_subset hT inter_subset_left _ k hq.2.2,
      iteratedFDerivWithin_congr heq ⟨(hKS hq.1).1, hq.2.2⟩, dist_self]
    exact hε
  set x₁ := Φ.symm ((extChartAt 𝓘(ℝ, E) y₀).symm q₀.2)
  set T : Set E := pushChartDomain (E := E) Φ y₀ x₁
  have hT : IsOpen T := isOpen_pushChartDomain y₀ x₁
  have hTsub : T ⊆ (extChartAt 𝓘(ℝ, E) y₀).target := fun y hy => hy.1.1
  obtain ⟨r, hr, hrT⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (hT.mem_nhds ⟨⟨(hKS hq₀).2, mem_chart_source E x₁⟩, hyt⟩)
  refine ⟨K ∩ univ ×ˢ Metric.closedBall q₀.2 r, inter_mem self_mem_nhdsWithin
    (nhdsWithin_le_nhds (prod_mem_nhds univ_mem (Metric.closedBall_mem_nhds _ hr))), ?_⟩
  set s : Set (ℝ × E) := Icc (0 : ℝ) 1 ×ˢ T
  set t : Set (ℝ × E) := Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, E) x₁).target
  have hus : UniqueDiffOn ℝ s := (uniqueDiffOn_Icc zero_lt_one).prod hT.uniqueDiffOn
  have hut : UniqueDiffOn ℝ t :=
    (uniqueDiffOn_Icc zero_lt_one).prod (isOpen_extChartAt_target x₁).uniqueDiffOn
  obtain ⟨hH, hL⟩ := contDiffOn_conjugation hd hd' y₀ x₁
  set H : ℝ × E → ℝ × E := fun q => (q.1, chartMap Φ.symm y₀ x₁ q.2)
  set L := conjugation (E := E) Φ y₀ x₁
  have hHt : MapsTo H s t := fun q hq => ⟨hq.1, (chartMap_mem hq.2).1⟩
  have hsm₀ : ContDiffOn ℝ ∞ (coefficients J x₁) t := contDiffOn_coefficients hJ.2 x₁
  have hsm : ∀ᶠ i in l, ContDiffOn ℝ ∞ (coefficients (F i) x₁ - coefficients J x₁) t :=
    hF.mono fun i hi => (contDiffOn_coefficients hi.2 x₁).sub hsm₀
  have hzero : ∀ (j : ℕ) (A : Set (ℝ × E)), IsCompact A → A ⊆ t → ∀ δ > 0, ∀ᶠ i in l, ∀ z ∈ A,
      ‖iteratedFDerivWithin ℝ j (coefficients (F i) x₁ - coefficients J x₁) t z‖ < δ := by
    intro j A hA hAt δ hδ
    filter_upwards [hF, PathSpace.tendstoUniformlyOn_deriv_iff.1 (hlim' x₁ j A hA hAt) δ hδ]
      with i hi hdi z hz
    rw [iteratedFDerivWithin_sub_apply
      (((contDiffOn_coefficients hi.2 x₁) z (hAt hz)).of_le (by exact_mod_cast le_top))
      ((hsm₀ z (hAt hz)).of_le (by exact_mod_cast le_top)) hut (hAt hz), ← dist_eq_norm,
      dist_comm]
    exact hdi z hz
  set K' : Set (ℝ × E) := K ∩ univ ×ˢ Metric.closedBall q₀.2 r
  have hK' : IsCompact K' := hK.inter_right (isClosed_univ.prod Metric.isClosed_closedBall)
  have hK's : K' ⊆ s := fun q hq => ⟨(hKS hq.1).1, hrT hq.2.2⟩
  have hmain := eventually_norm_iteratedFDerivWithin_apply_comp_lt hus hut hL hH hHt hsm hzero k
    hK' hK's hε
  filter_upwards [hF, hmain] with i hi hmi q hq
  have hqs := hK's hq
  have hsmooth : ∀ A : EndomorphismPath 𝓘(ℝ, E) X, IsAlmostComplexPath 𝓘(ℝ, E) A →
      ContDiffOn ℝ ∞ (fun q => L q (coefficients A x₁ (H q))) s := fun A hA =>
    hL.clm_apply ((contDiffOn_coefficients hA.2 x₁).comp hH hHt)
  have hform : ∀ A, EqOn (coefficients (pushPath Φ c A) y₀)
      (fun q => L q (coefficients A x₁ (H q))) s := fun A p hp =>
    coefficients_pushPath hd hd' hp.2
  simp only [PathSpace.coeffDeriv, PathSpace.chartDomain]
  rw [← iteratedFDerivWithin_Icc_prod_of_subset hT hTsub _ k hqs.2,
    ← iteratedFDerivWithin_Icc_prod_of_subset hT hTsub _ k hqs.2,
    iteratedFDerivWithin_congr (hform J) hqs, iteratedFDerivWithin_congr (hform (F i)) hqs,
    dist_comm]
  refine lt_of_eq_of_lt (dist_eq_norm
    (E := ContinuousMultilinearMap ℝ (fun _ : Fin k => ℝ × E) (E →L[ℝ] E)) _ _) ?_
  rw [← iteratedFDerivWithin_sub_apply
      (((hsmooth _ hi) q hqs).of_le (by exact_mod_cast le_top))
      (((hsmooth _ hJ) q hqs).of_le (by exact_mod_cast le_top)) hus hqs]
  have heq : (fun q => L q (coefficients (F i) x₁ (H q))) -
      (fun q => L q (coefficients J x₁ (H q))) =
      fun q => L q ((coefficients (F i) x₁ - coefficients J x₁) (H q)) := by
    funext p
    simp only [Pi.sub_apply, map_sub]
  rw [heq]
  exact hmi q hq

end FloerAnalysis.Stab
