/-
The cup value of the two classes of the middle of a bubble.
-/
import Canon.Lemmas.Bordism.EuclideanPlane
import Canon.Lemmas.Bordism.FlatTorusCircleProduct
import Canon.Lemmas.Bordism.OpenSurgery.PuncturedPlane
import Canon.Lemmas.BordismPresentation.Signature.Model.BubbleLines
import Canon.Lemmas.BordismPresentation.Signature.Model.PlanarWinding
import Canon.Lemmas.BordismPresentation.Signature.Model.TorusDegree

/-!
# The cup value on the middle of a bubble

In a planar model of the second surface the map of the lifts of `a` and the winding map `q` is
made one which has a single point over some point of the torus, near the first leg, where it is
`z ↦ 1 + i / 2 - log (12 (z + 1 / 4)) / 2π` followed by the covering.  So the cup product of the
classes of `a` and `q` takes the value `1` on a fundamental cycle of the closed-up surface.

## Main results

* `BordismPresentation.Signature.cupValue_bubble`.
-/

open Set Function Manifold AlgebraicTopology BordismB BordismB.CSig
open scoped Manifold ContDiff Topology
open BordismPresentation.SignatureLayer BordismPresentation.Model

noncomputable section

namespace BordismPresentation.Signature

/-- Maps which agree through a local diffeomorphism preserving orientation are differentiable and
preserve orientation together. -/
theorem mdifferentiableAt_and_preservesAt_of_comp {E E' E'' H H' H'' M M' M'' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M'] [NormedAddCommGroup E'']
    [NormedSpace ℝ E''] [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''}
    [TopologicalSpace M''] [ChartedSpace H'' M''] [IsManifold I'' 1 M'']
    {o : Orientation I M} {o' : Orientation I' M'} {o'' : Orientation I'' M''}
    {i : M → M'} {f : M' → M''} {k : M → M''} {p : M} (hi : IsLocalDiffeomorphAt I I' ∞ i p)
    (hio : o.PreservesAt o' i p) (hfk : f ∘ i =ᶠ[𝓝 p] k) (hk : MDifferentiableAt I I'' k p)
    (hko : o.PreservesAt o'' k p) :
    MDifferentiableAt I' I'' f (i p) ∧ o'.PreservesAt o'' f (i p) := by
  have hid : MDifferentiableAt I I' i p := hi.mdifferentiableAt (by simp)
  have hl : MDifferentiableAt I' I hi.localInverse (i p) :=
    hi.localInverse_isLocalDiffeomorphAt.mdifferentiableAt (by simp)
  have hlp : hi.localInverse (i p) = p := hi.localInverse_left_inv hi.localInverse_mem_target
  have hev : f =ᶠ[𝓝 (i p)] k ∘ hi.localInverse := by
    have ht : Filter.Tendsto hi.localInverse (𝓝 (i p)) (𝓝 p) := by
      conv_rhs => rw [← hlp]
      exact hl.continuousAt.tendsto
    filter_upwards [ht.eventually hfk, hi.localInverse_eventuallyEq_right] with y hy hy'
    exact (congrArg f hy'.symm).trans hy
  have hf : MDifferentiableAt I' I'' f (i p) :=
    ((hlp.symm ▸ hk : MDifferentiableAt I I'' k (hi.localInverse (i p))).comp _
      hl).congr_of_eventuallyEq hev
  exact ⟨hf, hio.of_comp_right (hko.congr_of_eventuallyEq hfk.symm) hf hid⟩

/-- The target of the local model: `z ↦ 1 + i / 2 - log (12 (z + 1 / 4)) / 2π`. -/
def legChart (z : ℂ) : EuclideanSpace ℝ (Fin 2) :=
  Complex.orthonormalBasisOneI.repr
    (1 + Complex.I / 2 - Complex.log (12 * (z - -1 / 4)) / (2 * Real.pi))

/-- The local model at the point at radius `1 / 10` to the right of the first leg. -/
theorem legChart_preservesAt :
    MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 2) legChart (-1 / 4 + 1 / 10) ∧
      PlanarDomain.planeOrientation.PreservesAt (Orientation.euclidean 2) legChart
        (-1 / 4 + 1 / 10) := by
  let h : ℂ → ℂ := fun z => 1 + Complex.I / 2 - Complex.log (12 * (z - -1 / 4)) / (2 * Real.pi)
  have hs : (12 * ((-1 / 4 + 1 / 10) - -1 / 4) : ℂ) ∈ Complex.slitPlane := by
    norm_num [Complex.mem_slitPlane_iff]
  have hd := (((((hasDerivAt_id (-1 / 4 + 1 / 10 : ℂ)).sub_const (-1 / 4)).const_mul 12).clog
    hs).div_const (2 * (Real.pi : ℂ))).const_sub (1 + Complex.I / 2)
  have hne : -((12 * 1) / (12 * ((-1 / 4 + 1 / 10 : ℂ) - -1 / 4)) / (2 * (Real.pi : ℂ))) ≠ 0 := by
    norm_num [Real.pi_ne_zero]
  have hh : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h (-1 / 4 + 1 / 10) :=
    mdifferentiableAt_iff_differentiableAt.2 (hd.differentiableAt.restrictScalars ℝ)
  have hr : ∀ w, MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 2)
      (Complex.orthonormalBasisOneI.repr : ℂ → EuclideanSpace ℝ (Fin 2)) w := fun w =>
    mdifferentiableAt_iff_differentiableAt.2
      (Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv.differentiableAt)
  exact ⟨(hr _).comp _ hh, (preserves_complexToEuclidean _).comp
    (preservesAt_of_hasDerivAt_complex hd hne _) (hr _) hh⟩

/-- The radial height near the first leg: `1` at it, decreasing, `1 / 2` from the radius `1 / 8`
on. -/
def legHeight (r : ℝ) : ℝ :=
  1 - min (1 / 2)
    (max (Real.log (12 * max r (1 / 12)) / (2 * Real.pi)) (40 * (r - 11 / 100)))

/-- The height takes its value at `1 / 10` there only. -/
theorem legHeight_eq_iff {r : ℝ} (hr : 1 / 12 ≤ r) :
    legHeight r = legHeight (1 / 10) → r = 1 / 10 := by
  intro h
  have hlog : ∀ s : ℝ, 1 ≤ s → Real.log s ≤ s - 1 := fun s hs =>
    Real.log_le_sub_one_of_pos (by linarith)
  have hπ : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have h0 : 0 < Real.log (12 * (1 / 10 : ℝ)) := Real.log_pos (by norm_num)
  have h1 : Real.log (12 * (1 / 10 : ℝ)) / (2 * Real.pi) < 1 / 2 := by
    rw [div_lt_iff₀ (by linarith)]
    nlinarith [hlog (12 * (1 / 10)) (by norm_num)]
  have e10 : legHeight (1 / 10) = 1 - Real.log (12 * (1 / 10)) / (2 * Real.pi) := by
    rw [legHeight, max_eq_left (show (1 : ℝ) / 12 ≤ 1 / 10 by norm_num),
      max_eq_left (le_trans (by norm_num) (div_nonneg h0.le (by linarith))),
      min_eq_right h1.le]
  rw [e10, legHeight, max_eq_left hr] at h
  have hmin : min (1 / 2) (max (Real.log (12 * r) / (2 * Real.pi)) (40 * (r - 11 / 100))) =
      Real.log (12 * (1 / 10)) / (2 * Real.pi) := by linarith
  rcases lt_trichotomy r (1 / 10) with hlt | heq | hgt
  · exfalso
    have hl : Real.log (12 * r) < Real.log (12 * (1 / 10)) :=
      Real.log_lt_log (by linarith) (by linarith)
    have : max (Real.log (12 * r) / (2 * Real.pi)) (40 * (r - 11 / 100)) <
        Real.log (12 * (1 / 10)) / (2 * Real.pi) :=
      max_lt ((div_lt_div_iff_of_pos_right (by linarith)).2 hl)
        (lt_of_lt_of_le (by linarith) (div_nonneg h0.le (by linarith)))
    exact absurd ((min_le_right _ _).trans_lt this) hmin.not_lt
  · exact heq
  · exfalso
    have hl : Real.log (12 * (1 / 10)) < Real.log (12 * r) :=
      Real.log_lt_log (by norm_num) (by linarith)
    exact hmin.not_gt (lt_min h1 (lt_of_lt_of_le ((div_lt_div_iff_of_pos_right (by linarith)).2 hl)
      (le_max_left _ _)))

variable {A A₂ : Obj} {R : Hom A A₂} {P : Hom A₂ A} {S : Hom A A}
  {a₁ : R.bordism.carrier → S.bordism.carrier} {a₂ : P.bordism.carrier → S.bordism.carrier}
  {k₁ : R.bounding.carrier → S.bounding.carrier} {k₂ : P.bounding.carrier → S.bounding.carrier}

/-- A point of the second surface off its ends has the closed-up surface locally diffeomorphic
around it, with the same orientation. -/
theorem isLocalDiffeomorphAt_inclBordism (hS : R.IsGluing P S a₁ a₂ k₁ k₂) {p : P.bordism.carrier}
    (hin : ∀ y, P.bordism.inEnd y ≠ p) (hout : ∀ y, P.bordism.outEnd y ≠ p) :
    IsLocalDiffeomorphAt (𝓡∂ (1 + 1)) (𝓡∂ (1 + 1)) ∞ (fun x => S.inclBordism (a₂ x)) p ∧
      P.bordism.orientation.PreservesAt S.closed.orientation
        (fun x => S.inclBordism (a₂ x)) p := by
  obtain ⟨G, b₁, b₂, c, hG, hC, -, hS'⟩ := S.isClosedUp
  have h0 : ∀ t : EuclideanHalfSpace 1, t.1 0 = 0 → t = halfLineMk 0 := fun t ht =>
    Manifold.halfLine_ext (ht.trans (by simp))
  have hp : p ∉ P.bordism.inCollar '' {q | q.1.1 0 = 0} := by
    rintro ⟨⟨t, y⟩, ht, rfl⟩
    exact hin y (by rw [h0 t ht]; rfl)
  obtain ⟨d₁, o₁⟩ := hS.1.2.2.2.2.1 p hp
  have hp₂ : a₂ p ∉ S.bordism.inCollar '' {q | q.1.1 0 = 0} := by
    rintro ⟨⟨t, y⟩, ht, e⟩
    obtain ⟨ε, hε, he⟩ := hS.1.exists_inCollar
    rw [h0 t ht, ← he _ (Unoriented.BordismB.TwoBordism.halfLineMk_zero_lt hε y)] at e
    obtain ⟨z, -, hz⟩ := (hS.1.eq_iff _ _).1 e
    exact hin z hz.symm
  obtain ⟨d₂, o₂⟩ := hG.2.2.2.2.1 _ hp₂
  have hp₃ : b₂ (a₂ p) ∉ G.outCollar '' {q | q.1.1 0 = 0} := by
    rintro ⟨⟨t, y⟩, ht, e⟩
    obtain ⟨ε, hε, he⟩ := hG.exists_outCollar
    obtain ⟨ε', hε', he'⟩ := hS.1.exists_outCollar
    rw [h0 t ht, ← he _ (Unoriented.BordismB.TwoBordism.halfLineMk_zero_lt hε y)] at e
    have e' := hG.injective_right e
    rw [← he' _ (Unoriented.BordismB.TwoBordism.halfLineMk_zero_lt hε' y)] at e'
    exact hout y (hS.1.injective_right e')
  obtain ⟨d₃, o₃⟩ := hC.2.2.2.1 _ hp₃
  have e : (fun x => S.inclBordism (a₂ x)) = c ∘ b₂ ∘ a₂ := by rw [hS']; rfl
  have d₂₁ : IsLocalDiffeomorphAt (𝓡∂ (1 + 1)) (𝓡∂ (1 + 1)) ∞ (b₂ ∘ a₂) p :=
    IsLocalDiffeomorphAt.comp _ _ d₁ d₂
  have o₂₁ := Orientation.PreservesAt.comp o₂ o₁ (d₂.mdifferentiableAt (by simp))
    (d₁.mdifferentiableAt (by simp))
  rw [e]
  exact ⟨IsLocalDiffeomorphAt.comp _ _ d₂₁ d₃,
    Orientation.PreservesAt.comp o₃ o₂₁ (d₃.mdifferentiableAt (by simp))
    (d₂₁.mdifferentiableAt (by simp))⟩

/-- **The cup value on the middle of a bubble.** -/
theorem cupValue_bubble (hS : R.IsGluing P S a₁ a₂ k₁ k₂) (χ : C(A₂.bounding.carrier, ℝ))
    (hχ : ∀ p, χ p = 0 ∨ χ p = 1 / 2) {ι : P.bordism.carrier → ℂ}
    (hι : P.bordism.IsPlanarEmbedding ι) (hrange : range ι = planePants)
    (hout : ∀ y, 1 / 8 ≤ ‖ι (P.bordism.outEnd y) - -1 / 4‖)
    (hleft : ∀ y, χ (A₂.bounding.outEnd y) = 0 → ‖ι (P.bordism.inEnd y) - -1 / 4‖ = 1 / 12)
    (hright : ∀ y, χ (A₂.bounding.outEnd y) = 1 / 2 → 1 / 8 ≤ ‖ι (P.bordism.inEnd y) - -1 / 4‖)
    (q a : C(S.closed.carrier, UnitAddCircle))
    (hq : ∀ p, q (S.inclBordism (a₂ p)) = circleCoord (unitDir (shearValue (ι p))))
    (rI : C(A.bounding.carrier, ℝ)) (rR : C(R.bordism.carrier, ℝ)) (rP : C(P.bordism.carrier, ℝ))
    (rO : C(A.bounding.carrier, ℝ))
    (ha : (∀ p, a (S.inclIn p) = rI p) ∧ (∀ p, a (S.inclOut p) = rO p) ∧
      (∀ p, a (S.inclBordism (a₁ p)) = rR p) ∧ ∀ p, a (S.inclBordism (a₂ p)) = rP p)
    (hIR : ∀ y, rI (A.bounding.outEnd y) = rR (R.bordism.inEnd y))
    (hRm : ∀ y, rR (R.bordism.outEnd y) = χ (A₂.bounding.outEnd y))
    (hPm : ∀ y, rP (P.bordism.inEnd y) = 1 - χ (A₂.bounding.outEnd y))
    (hPO : ∀ y, rP (P.bordism.outEnd y) = rO (A.bounding.outEnd y))
    {σ : singularChain S.closed.carrier 2} (hσ : IsFundamentalCycle S.closed.orientation σ)
    (hc : singularChainBoundary S.closed.carrier 2 σ = 0)
    {B : LinearMap.BilinForm ℝ (singularCohomologyB ℝ S.closed.carrier ℝ 1)}
    (hB : ∀ φ ψ : singularCocyclesB ℝ S.closed.carrier ℝ 1,
      B (Submodule.Quotient.mk φ) (Submodule.Quotient.mk ψ) =
        Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 1 1 φ.1 ψ.1) σ) :
    B (circleClass a) (circleClass q) = 1 := by
  have hιc : Continuous ι := hι.2.1.continuous
  let cl : ℝ → ℝ := fun r => max 0 (min (1 / 2) r)
  have hcl : ∀ r, cl r ∈ Icc (0 : ℝ) (1 / 2) := fun r =>
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hclχ : ∀ p, cl (χ p) = χ p := fun p => by
    rcases hχ p with h | h <;> rw [h] <;> norm_num [cl]
  have hLH : Continuous fun p => legHeight ‖ι p - -1 / 4‖ := by
    unfold legHeight
    refine continuous_const.sub (continuous_const.min (Continuous.max ?_ (by fun_prop)))
    refine Continuous.div_const (Real.continuousOn_log.comp_continuous (by fun_prop) fun p => ?_) _
    exact mem_compl_singleton_iff.2
      (by linarith [le_max_right ‖ι p - -1 / 4‖ (1 / 12 : ℝ)] :
        (0 : ℝ) < 12 * max ‖ι p - -1 / 4‖ (1 / 12)).ne'
  have h8 : ∀ r : ℝ, 1 / 8 ≤ r → legHeight r = 1 / 2 := fun r hr => by
    rw [legHeight, min_eq_left (le_trans (by linarith) (le_max_right _ _))]
    norm_num
  have h12 : legHeight (1 / 12) = 1 := by
    rw [legHeight, max_self, show (12 : ℝ) * (1 / 12) = 1 by norm_num, Real.log_one, zero_div,
      max_eq_left (by norm_num), min_eq_right (by norm_num), sub_zero]
  -- the explicit map with the same class
  obtain ⟨b, bI, bO, bR, bP⟩ := exists_compositeMap hS
    (vI := fun p => (cl (rI p) : UnitAddCircle)) (vR := fun p => (cl (rR p) : UnitAddCircle))
    (vP := fun p => (legHeight ‖ι p - -1 / 4‖ : UnitAddCircle))
    (vO := fun _ => ((1 / 2 : ℝ) : UnitAddCircle))
    (by fun_prop) (by fun_prop) ((AddCircle.continuous_mk' 1).comp hLH) continuous_const
    (fun y => by simp only [hIR])
    (fun y => by
      rcases hχ (A₂.bounding.outEnd y) with h | h
      · rw [hleft y h, h12, hRm, hclχ, h, AddCircle.coe_period, QuotientAddGroup.mk_zero]
      · rw [h8 _ (hright y h), hRm, hclχ, h])
    fun y => by rw [h8 _ (hout y)]
  obtain ⟨L, LI, LO, LR, LP⟩ := exists_compositeMap hS
    (vI := fun p => rI p - cl (rI p)) (vR := fun p => rR p - cl (rR p))
    (vP := fun p => rP p - legHeight ‖ι p - -1 / 4‖) (vO := fun p => rO p - 1 / 2)
    (by fun_prop) (by fun_prop) (rP.continuous.sub hLH) (by fun_prop)
    (fun y => by simp only [hIR])
    (fun y => by
      rcases hχ (A₂.bounding.outEnd y) with h | h
      · rw [hleft y h, h12, hPm, hRm, hclχ, h]; norm_num
      · rw [h8 _ (hright y h), hPm, hRm, hclχ, h]; norm_num)
    fun y => by rw [h8 _ (hout y), hPO]
  have hcls : circleClass b = circleClass a := by
    refine circleClass_eq_of_lift L fun x => ?_
    refine forall_closed_composite
      (p := fun x => a x = b x + ((L x : ℝ) : UnitAddCircle)) hS ?_ ?_ ?_ ?_ x <;> intro p
    · rw [ha.1, bI, LI, ← AddCircle.coe_add, add_sub_cancel]
    · rw [ha.2.2.1, bR, LR, ← AddCircle.coe_add, add_sub_cancel]
    · rw [ha.2.2.2, bP, LP, ← AddCircle.coe_add, add_sub_cancel]
    · rw [ha.2.1, bO, LO, ← AddCircle.coe_add, add_sub_cancel]
  rw [← hcls]
  -- the point
  set z₀ : ℂ := -1 / 4 + 1 / 10 with hz₀
  have hr₀ : ‖z₀ - -1 / 4‖ = 1 / 10 := by norm_num [hz₀]
  obtain ⟨p₀, hp₀⟩ : z₀ ∈ range ι := by
    rw [hrange]
    exact ⟨by norm_num [hz₀], by rw [hr₀]; norm_num, by norm_num [hz₀]⟩
  have hin₀ : ∀ y, P.bordism.inEnd y ≠ p₀ := fun y e => by
    rcases hχ (A₂.bounding.outEnd y) with h | h
    · have := hleft y h
      rw [e, hp₀, hr₀] at this
      norm_num at this
    · have := hright y h
      rw [e, hp₀, hr₀] at this
      norm_num at this
  have hout₀ : ∀ y, P.bordism.outEnd y ≠ p₀ := fun y e => by
    have := hout y
    rw [e, hp₀, hr₀] at this
    norm_num at this
  obtain ⟨hi, hio⟩ := isLocalDiffeomorphAt_inclBordism hS hin₀ hout₀
  -- the map near the point
  have hloc : (FlatTorus.ofProd.comp (b.prodMk q) : S.closed.carrier → FlatTorus 2) ∘
      (fun x => S.inclBordism (a₂ x)) =ᶠ[𝓝 p₀] FlatTorus.proj ∘ legChart ∘ ι := by
    have hr : ∀ᶠ p in 𝓝 p₀, ‖ι p - -1 / 4‖ ∈ Ioo (1 / 12 : ℝ) (11 / 100) := by
      refine (show Continuous fun p => ‖ι p - -1 / 4‖ by fun_prop).continuousAt.preimage_mem_nhds
        (Ioo_mem_nhds ?_ ?_) <;> · rw [hp₀, hr₀]; norm_num
    filter_upwards [hr] with p ⟨hp₁, hp₂⟩
    have hz : ι p - -1 / 4 ≠ 0 := norm_pos_iff.1 (by linarith)
    set r := ‖ι p - -1 / 4‖
    set t := Complex.arg (ι p - -1 / 4) / (2 * Real.pi)
    have hπ : (2 : ℝ) * Real.pi ≠ 0 := by positivity
    have hv : ι p = -1 / 4 + (r : ℂ) * (Circle.exp (2 * Real.pi * t) : ℂ) := by
      rw [Circle.coe_exp, mul_div_cancel₀ _ hπ, Complex.norm_mul_exp_arg_mul_I, add_sub_cancel]
    have hlog : Real.log (12 * r) / (2 * Real.pi) < 1 / 2 := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 12 * r by linarith),
        Real.pi_gt_three]
    have e0 : legHeight r = 1 - Real.log (12 * r) / (2 * Real.pi) := by
      rw [legHeight, max_eq_left hp₁.le, max_eq_left, min_eq_right hlog.le]
      exact le_trans (by linarith) (div_nonneg (Real.log_nonneg (by linarith)) (by positivity))
    have e1 : circleCoord (unitDir (shearValue (ι p))) = ((1 / 2 - t : ℝ) : UnitAddCircle) := by
      rw [show unitDir (shearValue (ι p)) = Circle.exp (2 * Real.pi * (1 / 2 - t)) from
        Subtype.ext ((unitDir_shearValue_left (by linarith) (by linarith) hv).trans
          ((coe_unitDir_neg_conj _).symm.trans (congrArg _ (unitDir_neg_conj t)))), circleCoord_exp]
    have hlc : Complex.log (12 * (ι p - -1 / 4)) =
        Real.log (12 * r) + (2 * Real.pi * t : ℝ) * Complex.I := by
      rw [show (12 : ℂ) = ((12 : ℝ) : ℂ) by norm_num, Complex.log_ofReal_mul (by norm_num) hz,
        Real.log_mul (by norm_num) (by linarith), Complex.log, mul_div_cancel₀ _ hπ]
      push_cast
      ring
    have hchart : legChart (ι p) 0 = legHeight r ∧ legChart (ι p) 1 = 1 / 2 - t := by
      rw [legChart, hlc, Complex.orthonormalBasisOneI_repr_apply, e0,
        show (2 : ℂ) * Real.pi = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl]
      constructor <;> simp [Complex.div_re, Complex.div_im, Complex.normSq] <;> field_simp
    change FlatTorus.ofProd (b (S.inclBordism (a₂ p)), q (S.inclBordism (a₂ p))) =
      FlatTorus.proj (legChart (ι p))
    rw [bP, hq, e1]
    refine funext fun i => ?_
    fin_cases i
    · exact congrArg (fun s : ℝ => (s : UnitAddCircle)) hchart.1.symm
    · exact congrArg (fun s : ℝ => (s : UnitAddCircle)) hchart.2.symm
  obtain ⟨hcd, hco⟩ := legChart_preservesAt
  have hιd : MDifferentiableAt (𝓡∂ (1 + 1)) 𝓘(ℝ, ℂ) ι p₀ :=
    hι.2.1.mdifferentiableAt (by simp)
  have hkd : MDifferentiableAt (𝓡∂ (1 + 1)) (𝓡 2) (legChart ∘ ι) p₀ :=
    MDifferentiableAt.comp p₀ (hp₀ ▸ hcd) hιd
  have hko : P.bordism.orientation.PreservesAt (Orientation.euclidean 2) (legChart ∘ ι) p₀ :=
    Orientation.PreservesAt.comp (hp₀ ▸ hco) (hι.2.2.2 p₀) (hp₀ ▸ hcd) hιd
  obtain ⟨hfd, hfo⟩ := mdifferentiableAt_and_preservesAt_of_comp hi hio hloc
    (((FlatTorus.contMDiff_proj 1 _).mdifferentiableAt one_ne_zero).comp p₀ hkd)
    ((FlatTorus.preserves_proj 2 _).comp hko
      ((FlatTorus.contMDiff_proj 1 _).mdifferentiableAt one_ne_zero) hkd)
  have hint : (𝓡∂ (1 + 1)).IsInteriorPoint (S.inclBordism (a₂ p₀)) := by
    refine ((𝓡∂ (1 + 1)).isInteriorPoint_iff_not_isBoundaryPoint _).2 fun hb => ?_
    have hb' : S.inclBordism (a₂ p₀) ∈ (𝓡∂ (1 + 1)).boundary S.closed.carrier := hb
    rw [S.closed.boundary_eq] at hb'
    rcases hb' with ⟨⟨-, e⟩, -, -⟩ | ⟨⟨-, e⟩, -, -⟩ <;> exact isEmptyElim e
  refine cupValue_eq_one hσ hc hB b q _ hint hfd hfo fun x => ?_
  -- it is the only point over its image
  have hb₀ : b (S.inclBordism (a₂ p₀)) = (legHeight (1 / 10) : UnitAddCircle) := by
    rw [bP, hp₀, hr₀]
  have hlev : legHeight (1 / 10) ∈ Ioo (1 / 2 : ℝ) 1 := by
    have h0 : 0 < Real.log (12 * (1 / 10 : ℝ)) := Real.log_pos (by norm_num)
    have h1 : Real.log (12 * (1 / 10 : ℝ)) / (2 * Real.pi) < 1 / 2 := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 12 * (1 / 10) by norm_num),
        Real.pi_gt_three]
    have h2 := div_pos h0 (show (0 : ℝ) < 2 * Real.pi by positivity)
    rw [legHeight, max_eq_left (show (1 : ℝ) / 12 ≤ 1 / 10 by norm_num),
      max_eq_left (le_trans (by norm_num) h2.le), min_eq_right h1.le]
    exact ⟨by linarith, by linarith⟩
  have coeinj : ∀ {u v : ℝ}, u ∈ Icc (0 : ℝ) 1 → v ∈ Ioo (0 : ℝ) 1 →
      (u : UnitAddCircle) = v → u = v := by
    intro u v hu hv e
    rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff] at e
    obtain ⟨n, hn⟩ := e
    rw [zsmul_eq_mul, mul_one] at hn
    have h1 : n < 1 := by exact_mod_cast (show (n : ℝ) < 1 by linarith [hu.2, hv.1])
    have h2 : -1 < n := by exact_mod_cast (show (-1 : ℝ) < n by linarith [hu.1, hv.2])
    obtain rfl : n = 0 := by omega
    simp at hn
    linarith
  have far : ∀ {r : ℝ}, r ∈ Icc (0 : ℝ) (1 / 2) →
      (r : UnitAddCircle) ≠ (legHeight (1 / 10) : UnitAddCircle) := fun hr e => by
    have := coeinj ⟨hr.1, by linarith [hr.2]⟩ ⟨by linarith [hlev.1], hlev.2⟩ e
    linarith [hr.2, hlev.1]
  refine forall_closed_composite (p := fun x => b x = b (S.inclBordism (a₂ p₀)) →
    q x = q (S.inclBordism (a₂ p₀)) → x = S.inclBordism (a₂ p₀)) hS ?_ ?_ ?_ ?_ x <;> intro p
  · intro e
    rw [bI, hb₀] at e
    exact absurd e (far (hcl _))
  · intro e
    rw [bR, hb₀] at e
    exact absurd e (far (hcl _))
  · intro e e'
    obtain ⟨hp₁, hp₂, -⟩ : ι p ∈ planePants := hrange ▸ mem_range_self p
    rw [bP, hb₀] at e
    have hH : legHeight ‖ι p - -1 / 4‖ ∈ Icc (0 : ℝ) 1 := by
      rw [legHeight, max_eq_left hp₂]
      have h := min_le_left (1 / 2 : ℝ)
        (max (Real.log (12 * ‖ι p - -1 / 4‖) / (2 * Real.pi)) (40 * (‖ι p - -1 / 4‖ - 11 / 100)))
      have h' : 0 ≤ min (1 / 2 : ℝ)
          (max (Real.log (12 * ‖ι p - -1 / 4‖) / (2 * Real.pi))
            (40 * (‖ι p - -1 / 4‖ - 11 / 100))) :=
        le_min (by norm_num) (le_max_of_le_left
          (div_nonneg (Real.log_nonneg (by linarith)) (by positivity)))
      exact ⟨by linarith, by linarith⟩
    have hr := legHeight_eq_iff hp₂ (coeinj hH ⟨by linarith [hlev.1], hlev.2⟩ e)
    rw [hq, hq, hp₀] at e'
    have hv : ι p = -1 / 4 + ((1 / 10 : ℝ) : ℂ) * (unitDir (ι p - -1 / 4) : ℂ) := by
      rw [coe_unitDir (norm_pos_iff.1 (by linarith)), ← hr,
        mul_div_cancel₀ _ (by rw [hr]; norm_num), add_sub_cancel]
    have hv₀ : z₀ = -1 / 4 + ((1 / 10 : ℝ) : ℂ) * ((1 : Circle) : ℂ) := by norm_num [hz₀]
    have e2 := congrArg (fun v : Circle => (v : ℂ))
      ((AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm.injective e')
    simp only [unitDir_shearValue_left (by norm_num) (by norm_num) hv,
      unitDir_shearValue_left (by norm_num) (by norm_num) hv₀, neg_inj] at e2
    have e3 := (starRingEnd ℂ).injective e2
    have : p = p₀ := hι.1 (by rw [hv, e3, ← hv₀, hp₀])
    rw [this]
  · intro e
    rw [bO, hb₀] at e
    exact absurd e (far ⟨by norm_num, le_refl _⟩)

end BordismPresentation.Signature
