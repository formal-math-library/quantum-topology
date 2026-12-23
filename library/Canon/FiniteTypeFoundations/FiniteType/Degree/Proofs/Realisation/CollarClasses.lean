/-
The circles of the colours and their classes, also after a push into a collar.
-/
import Canon.FiniteTypeFoundations.FiniteType.Degree.Proofs.Realisation.LeafModel
import Canon.FiniteTypeFoundations.FiniteType.Realisation
import Canon.Lemmas.FiniteTypeFoundations.BottomTopTangle.SurfaceLoops
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.SurfaceBasis
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.LinkingInvariance
import Canon.Lemmas.FiniteTypeFoundations.Topology.ModelPieces
import Canon.Lemmas.FiniteTypeFoundations.Topology.TangleHomology

/-!
# The circles of the colours

The curve of a colour is a circle of the model surface whose class is the meridian of the colour,
and the curves of different colours do not meet.  A circle homotopic to it, pushed into a collar
of the boundary along segments which avoid a set `A`, has in the complement of `A` the class of
that meridian.

## Main results

* `FiniteTypeFoundations.circleClass_comp_inv`: a circle run backwards has the opposite class.
* `FiniteTypeFoundations.exists_colourCircle`: the circle of a colour and its class.
* `FiniteTypeFoundations.disjoint_range_colourCurve`: different colours have disjoint curves.
* `FiniteTypeFoundations.circleClass_eq_meridian_of_collar`: the class of a pushed circle.
-/

open Set Topology AlgebraicTopology SingularHomology
open scoped unitInterval Real

noncomputable section

namespace FiniteTypeFoundations

open Windings HandleTwist

variable {g f : ℕ}

/-- The classes of the parallel and of `βᵢ` agree. -/
theorem parallelClass_eq_loopClassInt_betaLoop (i : Fin g) :
    parallelClass i = loopClassInt (betaLoop i) :=
  sub_eq_zero.1 (eq_zero_of_windings
    (fun k => by simp [core_parallelClass, core_betaLoop])
    fun k => by simp [along_parallelClass, along_betaLoop])

/-- The classes of the meridian and of `αᵢ` agree. -/
theorem meridianClass_eq_loopClassInt_alphaLoop (i : Fin g) :
    meridianClass i = loopClassInt (alphaLoop i) :=
  sub_eq_zero.1 (eq_zero_of_windings
    (fun k => by simp [core_meridianClass, core_alphaLoop])
    fun k => by simp [along_meridianClass, along_alphaLoop])

/-- A periodic curve read on the circle has the class of the curve. -/
theorem circleClass_eq_loopHomology (y : C(Circle, standardSurface g)) {γ : ℝ → Space}
    {hc : Continuous γ} {hmem : ∀ t, γ t ∈ standardSurface g} {hp : γ (2 * π) = γ 0}
    (h : ∀ t, (y (Circle.exp t) : Space) = γ t) :
    circleClass y = loopHomology γ hc hmem hp := by
  have h0 : y (Circle.exp 0) = ⟨γ 0, hmem 0⟩ := Subtype.ext (h 0)
  rw [circleClass, firstHomologyMap_loopClassInt]
  refine Eq.trans (loopClassInt_cast ((Circle.loop 0 1).map y.continuous) h0.symm).symm ?_
  show loopClassInt _ = loopClassInt _
  congr 1
  ext1
  funext t
  refine Subtype.ext ((h _).trans (congrArg γ ?_))
  push_cast
  ring

/-- A circle run backwards has the opposite class. -/
theorem circleClass_comp_inv {X : Type} [TopologicalSpace X] (γ : C(Circle, X)) :
    circleClass (γ.comp ⟨fun z => z⁻¹, continuous_inv⟩) = -circleClass γ := by
  have h : firstHomologyMap (⟨fun z => z⁻¹, continuous_inv⟩ : C(Circle, Circle))
      (loopClassInt (Circle.loop 0 1)) = -loopClassInt (Circle.loop 0 1) := by
    rw [firstHomologyMap_loopClassInt_of_forall _ (γ' := Circle.loop 0 (-1)) fun s => ?_,
      loopClassInt_circleLoop 0 (-1), neg_one_zsmul]
    show (Circle.exp _)⁻¹ = Circle.exp _
    rw [← Circle.exp_neg]
    congr 1
    push_cast
    ring
  exact (integralH1.map_comp_apply γ _ _).trans
    ((congrArg (firstHomologyMap γ) h).trans (map_neg (firstHomologyMap γ) _))

/-- The circle of a colour on the standard surface, followed into the model surface. -/
theorem exists_colourCircle (col : Fin g ⊕ Fin f) :
    ∃ y : C(Circle, modelSurface g f), (∀ t, y (Circle.exp t) = colourCurve col t) ∧
      circleClass y = modelMeridian col := by
  rcases col with j | j
  · have hmem : ∀ z : Circle, handlePoint j ((z : ℂ).re / 3) (min 0 ((z : ℂ).im / 3))
        (max 0 ((z : ℂ).im / 3)) ∈ standardSurface g := fun z => by
      obtain ⟨t, rfl⟩ := Circle.exp_surjective z
      simpa [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
        parallelPoint] using parallelPoint_mem j t
    let p : C(Circle, standardSurface g) :=
      ⟨fun z => ⟨_, hmem z⟩, by unfold handlePoint; fun_prop⟩
    have hp : ∀ t, (p (Circle.exp t) : Space) = parallelPoint j t := fun t => by
      simp [p, parallelPoint, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im]
    refine ⟨(modelTop g f).comp p, fun t => congrArg (modelTop g f) (Subtype.ext (hp t)), ?_⟩
    refine (integralH1.map_comp_apply (modelTop g f) p _).trans ?_
    refine congrArg (integralH1.map (modelTop g f)) ?_
    exact (circleClass_eq_loopHomology p hp).trans (parallelClass_eq_loopClassInt_betaLoop j)
  · have hmem : ∀ z : Circle, handlePoint j 0 ((z : ℂ).im / 12) (1 / 4 + (z : ℂ).re / 12) ∈
        standardSurface f := fun z => by
      obtain ⟨t, rfl⟩ := Circle.exp_surjective z
      simpa [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
        meridianPoint] using meridianPoint_mem j t
    let p : C(Circle, standardSurface f) :=
      ⟨fun z => ⟨_, hmem z⟩, by unfold handlePoint; fun_prop⟩
    have hp : ∀ t, (p (Circle.exp t) : Space) = meridianPoint j t := fun t => by
      simp [p, meridianPoint, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im]
    refine ⟨(modelBottom g f).comp p, fun t => congrArg (modelBottom g f) (Subtype.ext (hp t)), ?_⟩
    refine (integralH1.map_comp_apply (modelBottom g f) p _).trans ?_
    refine congrArg (integralH1.map (modelBottom g f)) ?_
    exact (circleClass_eq_loopHomology p hp).trans (meridianClass_eq_loopClassInt_alphaLoop j)

/-- Curves in the windows of different handles do not meet. -/
theorem eq_of_abs_handleCoord_le {i j : Fin g} {q : Space} (hi : |handleCoord g i q| ≤ 1 / 3)
    (hj : |handleCoord g j q| ≤ 1 / 3) : i = j := by
  by_contra h
  have := one_le_abs_handleCoord_add h q
  linarith

/-- The curves of different colours do not meet. -/
theorem disjoint_range_colourCurve {c c' : Fin g ⊕ Fin f} (h : c ≠ c') :
    Disjoint (range (colourCurve c)) (range (colourCurve c')) := by
  rw [Set.disjoint_iff]
  rintro _ ⟨⟨t, rfl⟩, s, hs⟩
  rcases c with j | j <;> rcases c' with j' | j' <;> simp only [colourCurve] at hs
  · have e : parallelPoint j' s = parallelPoint j t :=
      congrArg Subtype.val (modelTop_injective hs)
    exact h (congrArg Sum.inl (eq_of_abs_handleCoord_le (q := parallelPoint j t)
      (abs_handleCoord_parallelPoint j t) (e ▸ abs_handleCoord_parallelPoint j' s)))
  · exact modelTop_ne_modelBottom _ _ hs.symm
  · exact modelTop_ne_modelBottom _ _ hs
  · have e : meridianPoint j' s = meridianPoint j t :=
      congrArg Subtype.val (modelBottom_injective hs)
    have h0 : ∀ (i : Fin f) (θ : ℝ), |handleCoord f i (meridianPoint i θ)| ≤ 1 / 3 := fun i θ => by
      rw [abs_handleCoord_meridianPoint, abs_zero]
      norm_num
    exact h (congrArg Sum.inr (eq_of_abs_handleCoord_le (q := meridianPoint j t)
      (h0 j t) (e ▸ h0 j' s)))

/-- A circle homotopic to the curve of a colour, pushed into a collar off a set `A`, has in the
complement of `A` the class of the meridian of the colour. -/
theorem circleClass_eq_meridian_of_collar {M : Cobordism g f} {A : Set M.carrier}
    {c : modelSurface g f × ℝ → M.carrier}
    (hc : Topology.IsOpenEmbedding ((univ ×ˢ Ico (0 : ℝ) 1).domRestrict c))
    (hc0 : ∀ x, c (x, 0) = M.param x) (col : Fin g ⊕ Fin f) {d : ℝ} (hd : d ∈ Ioo (0 : ℝ) 1)
    (m : C(modelSurface g f, {y : M.carrier // y ∉ A})) (hm : ∀ x, (m x).1 = M.param x)
    (y₀ y : C(Circle, modelSurface g f)) (hy₀ : ∀ t, y₀ (Circle.exp t) = colourCurve col t)
    (hy : y₀.Homotopic y)
    (hA : ∀ z, ∀ u ∈ Icc (0 : ℝ) d, c (y z, u) ∉ A)
    (γ : C(Circle, {y : M.carrier // y ∉ A})) (hγ : ∀ z, (γ z).1 = c (y z, d)) :
    circleClass γ = firstHomologyMap m (modelMeridian col) := by
  obtain ⟨w, hw, hwc⟩ := exists_colourCircle col
  obtain rfl : y₀ = w := ContinuousMap.ext fun z => by
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    rw [hy₀, hw]
  have hcont : ContinuousOn c (univ ×ˢ Ico (0 : ℝ) 1) :=
    continuousOn_iff_continuous_domRestrict.2 hc.continuous
  have hu : ∀ s : I, (s : ℝ) * d ∈ Icc (0 : ℝ) d := fun s =>
    ⟨mul_nonneg s.2.1 hd.1.le, mul_le_of_le_one_left hd.1.le s.2.2⟩
  let H : ContinuousMap.Homotopy (m.comp y) γ :=
    { toFun := fun p => ⟨c (y p.2, (p.1 : ℝ) * d), hA _ _ (hu p.1)⟩
      continuous_toFun := Continuous.subtype_mk (hcont.comp_continuous (by fun_prop) fun p =>
        ⟨mem_univ _, (hu p.1).1, (hu p.1).2.trans_lt hd.2⟩) _
      map_zero_left := fun z => Subtype.ext (by simp [hc0, hm])
      map_one_left := fun z => Subtype.ext (by simp [hγ]) }
  have hhom : γ.Homotopic (m.comp y₀) :=
    ContinuousMap.Homotopic.trans ⟨H.symm⟩ ((ContinuousMap.Homotopic.refl m).comp hy.symm)
  rw [← hwc]
  exact (LinearMap.congr_fun (integralH1.map_eq_of_homotopic hhom) _).trans
    (integralH1.map_comp_apply m y₀ _)

end FiniteTypeFoundations

end
