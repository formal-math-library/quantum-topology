/-
The class of the parallel of a push-off of a boundary curve.
-/
import Canon.FiniteTypeFoundations.FiniteType.Degree.Proofs.Realisation.CollarClasses
import Canon.FiniteTypeFoundations.FiniteType.Degree.Proofs.Realisation.ComplementClasses

/-!
# The parallels of push-offs

A push-off of the curve of a colour lies in a level of a collar with a band round it.  Off the core
of a push-off, the same one or another, its parallel slides down the collar to the meridian of the
colour, run backwards.

## Main results

* `FiniteTypeFoundations.circleClass_eq_of_slide`: circles of a family off a set have one class.
* `FiniteTypeFoundations.circleClass_eq_meridian_of_isPushOff`: the class of the parallel.
-/

open Set Topology Function
open SingularHomology
open scoped unitInterval

noncomputable section

namespace FiniteTypeFoundations

/-- A family of circles which avoids a set keeps the class in the complement of the set. -/
theorem circleClass_eq_of_slide {X : Type} [TopologicalSpace X] {A : Set X}
    {F : ℝ → Circle → X} {a b : ℝ} (hab : a ≤ b)
    (hF : ContinuousOn (uncurry F) (Icc a b ×ˢ univ)) (hA : ∀ r ∈ Icc a b, ∀ z, F r z ∉ A)
    {γ γ' : C(Circle, {y : X // y ∉ A})} (hγ : ∀ z, (γ z).1 = F a z)
    (hγ' : ∀ z, (γ' z).1 = F b z) : circleClass γ = circleClass γ' := by
  have hr : ∀ t ∈ Icc (0 : ℝ) 1, a + t * (b - a) ∈ Icc a b := fun t ht =>
    ⟨le_add_of_nonneg_right (mul_nonneg ht.1 (by linarith)), by
      linarith [mul_le_of_le_one_left (show (0 : ℝ) ≤ b - a by linarith) ht.2]⟩
  refine circleClass_eq_of_family (fun t z => F (a + t * (b - a)) z) ?_
    (fun t ht z => hA _ (hr t ht) z) (fun z => by simp [hγ]) fun z => by simp [hγ']
  exact hF.comp (f := fun p : ℝ × Circle => (a + p.1 * (b - a), p.2))
    (Continuous.continuousOn (by fun_prop)) fun p hp => ⟨hr p.1 hp.1, mem_univ _⟩

variable {g f : ℕ} {M : Cobordism g f} {P : M.InteriorPiece}

/-- **The parallel of a push-off.**  In the complement of the core of a push-off `χ'` of the curve
of a colour, the parallel of a push-off `χ`, run counterclockwise, has the class of the meridian of
its own colour with the opposite sign. -/
theorem circleClass_eq_meridian_of_isPushOff {c : modelSurface g f × ℝ → M.carrier}
    (hc : IsOpenEmbedding ((univ ×ˢ Ico (0 : ℝ) 1).domRestrict c))
    (hc0 : ∀ x, c (x, 0) = M.param x) {i i' : Fin g ⊕ Fin f} {d d' : ℝ}
    (hd : d ∈ Ioo (0 : ℝ) 1) (hd' : d' ∈ Ioo (0 : ℝ) 1) {χ χ' : ℝ × ℂ → P.space.carrier}
    (h : IsPushOff P c d (colourCurve i) χ) (h' : IsPushOff P c d' (colourCurve i') χ')
    (hχ : ContinuousOn (fun q : ℝ × Circle => χ (0, (q.1 : ℂ) * q.2))
      (Icc (1 : ℝ) (3 / 2) ×ˢ univ))
    (hne : ∀ z z' : Circle, χ (0, ((101 / 100 : ℝ) : ℂ) * z) ≠ χ (0, (z' : ℂ)))
    {A : Set M.carrier} (hA' : A ⊆ range fun z : Circle => P.map (χ' (0, (z : ℂ))))
    (hA : ∀ r ∈ Ioc (1 : ℝ) (101 / 100), ∀ z : Circle, P.map (χ (0, (r : ℂ) * z)) ∉ A)
    (m : C(modelSurface g f, {y : M.carrier // y ∉ A})) (hm : ∀ x, (m x).1 = M.param x)
    (γ : C(Circle, {y : M.carrier // y ∉ A}))
    (hγ : ∀ z : Circle, (γ z).1 = P.map (χ (0, ((101 / 100 : ℝ) : ℂ) * z))) :
    circleClass γ = -firstHomologyMap m (modelMeridian i) := by
  let F : ℝ → Circle → M.carrier := fun r z => P.map (χ (0, (r : ℂ) * z))
  have hF : ContinuousOn (uncurry F) (Icc (1 : ℝ) (3 / 2) ×ˢ univ) :=
    P.isOrientedPiece.1.continuous.comp_continuousOn hχ
  -- the push-off read in the level of the collar
  have hlev : ∀ q : Circle × Icc (1 : ℝ) (3 / 2), ∃ y, c (y, d) = F q.2 q.1 := by
    rintro ⟨z, r, hr⟩
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    obtain ⟨⟨y, _⟩, ⟨-, rfl⟩, hy⟩ := (h (-t)).2 r hr
    exact ⟨y, by simpa [F, Circle.coe_exp] using hy⟩
  choose Y hY using hlev
  have hdI : d ∈ Ico (0 : ℝ) 1 := ⟨hd.1.le, hd.2⟩
  have hYc : Continuous Y := by
    let G : Circle × Icc (1 : ℝ) (3 / 2) → ((univ : Set (modelSurface g f)) ×ˢ Ico (0 : ℝ) 1 :
        Set (modelSurface g f × ℝ)) := fun q => ⟨(Y q, d), mem_univ _, hdI⟩
    have hG : Continuous G := hc.isInducing.continuous_iff.2 (by
      show Continuous fun q => c (Y q, d)
      simp only [hY]
      exact hF.comp_continuous (f := fun q : Circle × Icc (1 : ℝ) (3 / 2) => ((q.2 : ℝ), q.1))
        (by fun_prop) fun q => ⟨q.2.2, mem_univ _⟩)
    exact continuous_fst.comp (continuous_subtype_val.comp hG)
  have hcinj : ∀ y y' : modelSurface g f, ∀ a ∈ Ico (0 : ℝ) 1, ∀ a' ∈ Ico (0 : ℝ) 1,
      c (y, a) = c (y', a') → y = y' := fun y y' a ha a' ha' e =>
    congrArg Prod.fst (congrArg Subtype.val (hc.injective (a₁ := ⟨(y, a), mem_univ _, ha⟩)
      (a₂ := ⟨(y', a'), mem_univ _, ha'⟩) e))
  have hcurve : ∀ t : ℝ, Y ((Circle.exp t)⁻¹, ⟨1, le_rfl, by norm_num⟩) = colourCurve i t := by
    refine fun t => hcinj _ _ _ hdI _ hdI ((hY _).trans ?_)
    simpa [F, Circle.coe_exp, Complex.exp_neg] using (h t).1
  obtain ⟨y₀, hy₀, -⟩ := exists_colourCircle i
  obtain ⟨y₁, hy₁, -⟩ := exists_colourCircle i'
  -- a radius near `1` which avoids the curve of the other colour
  obtain ⟨ρ, hρ1, hρ2, hρ⟩ : ∃ ρ : Icc (1 : ℝ) (3 / 2), 1 < (ρ : ℝ) ∧ (ρ : ℝ) ≤ 101 / 100 ∧
      ∀ z, Y (z, ρ) ∉ range (colourCurve i') := by
    by_cases hi : i' = i
    · refine ⟨⟨101 / 100, by norm_num, by norm_num⟩, by norm_num, le_rfl, fun z ⟨t, ht⟩ => ?_⟩
      refine hne z (Circle.exp t)⁻¹ (P.isOrientedPiece.1.injective ?_)
      have e : F (101 / 100) z = F 1 (Circle.exp t)⁻¹ := by
        refine (hY (z, ⟨101 / 100, by norm_num, by norm_num⟩)).symm.trans
          ((congrArg (fun y => c (y, d)) ?_).trans
            (hY ((Circle.exp t)⁻¹, ⟨1, le_rfl, by norm_num⟩)))
        rw [← ht, hi, hcurve t]
      simpa [F] using e
    · have hcl : IsClosed (range (colourCurve i')) := by
        have e : range (colourCurve i') = range y₁ := by
          rw [← Circle.exp_surjective.range_comp y₁]
          exact congrArg range (funext fun t => (hy₁ t).symm)
        rw [e]
        exact (isCompact_range y₁.continuous).isClosed
      have h1 : ∀ᶠ r in 𝓝 (⟨1, le_rfl, by norm_num⟩ : Icc (1 : ℝ) (3 / 2)),
          ∀ z ∈ (univ : Set Circle), Y (z, r) ∉ range (colourCurve i') := by
        refine isCompact_univ.eventually_forall_of_forall_eventually fun z _ => ?_
        refine (show Continuous fun p : Icc (1 : ℝ) (3 / 2) × Circle => Y (p.2, p.1) by
          fun_prop).continuousAt.preimage_mem_nhds (hcl.isOpen_compl.mem_nhds ?_)
        obtain ⟨t, rfl⟩ := (inv_surjective.comp Circle.exp_surjective) z
        rw [Function.comp_apply, hcurve t]
        exact fun h => disjoint_left.1 (disjoint_range_colourCurve (Ne.symm hi)) ⟨t, rfl⟩ h
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 h1
      have hm : min (101 / 100) (1 + ε / 2) ∈ Icc (1 : ℝ) (3 / 2) :=
        ⟨le_min (by norm_num) (by linarith), (min_le_left _ _).trans (by norm_num)⟩
      refine ⟨⟨_, hm⟩, lt_min (by norm_num) (by linarith), min_le_left _ _,
        fun z => hball ?_ z (mem_univ z)⟩
      rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hm.1)]
      linarith [min_le_right (101 / 100 : ℝ) (1 + ε / 2)]
  have hρI : (ρ : ℝ) ∈ Icc (1 : ℝ) (3 / 2) := ρ.2
  -- slide the parallel to this radius
  let δ : C(Circle, {y : M.carrier // y ∉ A}) :=
    ⟨fun z => ⟨F ρ z, hA ρ ⟨hρ1, hρ2⟩ z⟩, (hF.comp_continuous
      (f := fun z : Circle => ((ρ : ℝ), z)) (by fun_prop) fun z => ⟨hρI, mem_univ _⟩).subtype_mk _⟩
  rw [← circleClass_eq_of_slide (γ := δ) hρ2
    (hF.mono (prod_mono (Icc_subset_Icc hρI.1 (by norm_num)) subset_rfl))
    (fun r hr => hA r ⟨hρ1.trans_le hr.1, hr.2⟩) (fun z => rfl) hγ]
  let yρ : C(Circle, modelSurface g f) := ⟨fun z => Y (z⁻¹, ρ), by fun_prop⟩
  have hhom : y₀.Homotopic yρ := by
    have hr : ∀ a : I, 1 + (a : ℝ) * ((ρ : ℝ) - 1) ∈ Icc (1 : ℝ) (3 / 2) := fun a =>
      ⟨le_add_of_nonneg_right (mul_nonneg a.2.1 (by linarith)), by
        linarith [mul_le_of_le_one_left (show (0 : ℝ) ≤ (ρ : ℝ) - 1 by linarith) a.2.2, hρI.2]⟩
    refine ⟨{ toFun := fun q => Y (q.2⁻¹, ⟨1 + (q.1 : ℝ) * ((ρ : ℝ) - 1), hr q.1⟩)
              continuous_toFun := by fun_prop
              map_zero_left := fun z => ?_
              map_one_left := fun z => ?_ }⟩
    · obtain ⟨t, rfl⟩ := Circle.exp_surjective z
      rw [hy₀ t, ← hcurve t]
      simp
    · simp [yρ]
  rw [← neg_eq_iff_eq_neg, ← circleClass_comp_inv]
  refine circleClass_eq_meridian_of_collar hc hc0 i hd m hm y₀ yρ hy₀ hhom (fun z u hu hz => ?_) _
    fun z => (hY (z⁻¹, ρ)).symm
  obtain ⟨z', hz'⟩ := hA' hz
  obtain ⟨t, rfl⟩ := (inv_surjective.comp Circle.exp_surjective) z'
  refine hρ z⁻¹ ⟨t, (hcinj _ _ _ ⟨hu.1, hu.2.trans_lt hd.2⟩ _ ⟨hd'.1.le, hd'.2⟩ ?_).symm⟩
  refine hz'.symm.trans ?_
  simpa [Circle.coe_exp, Complex.exp_neg] using (h' t).1

end FiniteTypeFoundations

end
