import Canon.Lemmas.ComplementaryLemmas.TransferMaps.CircleWirthmuller.Transfer

/-!
# The transfer followed by the collapse

The transfer of a representative for the roots of unity, followed by the collapse from `S^1 ⋉ Y` to
`Y ∧ S^1`, is homotopic to the stabilisation of the representative.

## Main results

* `ComplementaryLemmas.TransferMaps.stab_homot_restrictRep`: the homotopy.
-/

open CategoryTheory OrthogonalGSpectrum Topology unitInterval

noncomputable section

namespace ComplementaryLemmas.TransferMaps

open CoordinateFree CoordinateFree.GPrespectrum OrthogonalSpectrum.ShiftBuild UnderlyingPrespectrum

section Phase

variable (s : ℕ+)

/-- The point `exp (i t u / (s (1 + |u|)))` of the circle for the point `x + i u` of the plane, and
`1` for infinity. -/
def rootPhase (p : I × OnePoint ℂ) : Circle :=
  p.2.elim 1 fun w => Circle.exp ((s : ℝ)⁻¹ * (p.1 * squeeze 1 w.im))

theorem continuousAt_rootPhase (t : I) (w : ℂ) : ContinuousAt (rootPhase s) (t, .some w) := by
  have ho : IsOpenEmbedding fun p : I × ℂ => (p.1, (p.2 : OnePoint ℂ)) :=
    IsOpenEmbedding.id.prodMap OnePoint.isOpenEmbedding_coe
  have h : Continuous fun p : I × ℂ => squeeze 1 p.2.im :=
    (Complex.continuous_im.comp continuous_snd).div (by fun_prop)
      fun p => (one_add_mul_abs_pos zero_le_one _).ne'
  refine (ho.continuousAt_iff (x := (t, w))).1 (Continuous.continuousAt ?_)
  exact Circle.exp.continuous.comp (by fun_prop)

theorem rootPhase_zero (w : OnePoint ℂ) : rootPhase s (0, w) = 1 := by
  induction w using OnePoint.rec with
  | infty => rfl
  | coe w =>
    show Circle.exp ((s : ℝ)⁻¹ * (0 * _)) = 1
    rw [zero_mul, mul_zero, Circle.exp_zero]

theorem sectorMap_one_eq (w : ℂ) :
    sectorMap (1, w) = (rootPhase s (1, .some w) ^ (s : ℕ) : Circle) * Complex.exp w.re := by
  have h : rootPhase s (1, .some w) ^ (s : ℕ) = Circle.exp (squeeze 1 w.im) := by
    show Circle.exp ((s : ℝ)⁻¹ * (1 * squeeze 1 w.im)) ^ (s : ℕ) = _
    rw [← Circle.exp_nsmul, nsmul_eq_mul, mul_inv_cancel_left₀ (by simp), one_mul]
  rw [h, sectorMap_one, Complex.exp_add, mul_comm, Circle.coe_exp]

/-- The points of the arc of the slice. -/
theorem exists_slice (u : ℝ) : ∃ l : EuclideanSpace ℝ (Fin 1), ‖l‖ < 1 ∧
    (1 - ‖l‖)⁻¹ * l 0 = u ∧ (rootsSlice s).s l = Circle.exp ((s : ℝ)⁻¹ * squeeze 1 u) := by
  have h : ‖EuclideanSpace.single (0 : Fin 1) (squeeze 1 u)‖ = |squeeze 1 u| := by simp
  have h' : (EuclideanSpace.single (0 : Fin 1) (squeeze 1 u)) 0 = squeeze 1 u := by simp
  refine ⟨EuclideanSpace.single 0 (squeeze 1 u), ?_, ?_, ?_⟩
  · rw [h, ← one_mul (squeeze 1 u)]
    exact abs_mul_squeeze_lt zero_le_one u
  · rw [h, h', ← div_eq_inv_mul, ← one_mul |squeeze 1 u|]
    exact unsqueeze_squeeze zero_le_one u
  · show Circle.exp (rootsAngle s _) = _
    rw [rootsAngle_apply, h']

theorem sectorCollapse_tube {l : EuclideanSpace ℝ (Fin 1)} (hl : ‖l‖ < 1) (k : rootsOfUnity s)
    (x : ℝ) : sectorCollapse (1, .some ((((rootsSlice s).s l * k) ^ (s : ℕ) : Circle) *
      Complex.exp x)) ≠ .infty := by
  have hk : (k : Circle) ^ (s : ℕ) = 1 := k.2
  have h : (1 : ℝ) * |l 0| < 1 := by
    rw [one_mul]
    exact (PiLp.norm_apply_le l 0).trans_lt hl
  have e : ((((rootsSlice s).s l * k) ^ (s : ℕ) : Circle) : ℂ) * Complex.exp x =
      sectorMap (1, ⟨x, unsqueeze 1 (l 0)⟩) := by
    rw [sectorMap_one, squeeze_unsqueeze h, mul_pow, hk, mul_one]
    show ((Circle.exp (rootsAngle s l) ^ (s : ℕ) : Circle) : ℂ) * _ = _
    rw [rootsAngle_apply, ← Circle.exp_nsmul, nsmul_eq_mul, mul_inv_cancel_left₀ (by simp),
      Circle.coe_exp, Complex.exp_add, mul_comm]
  rw [e, sectorCollapse_sectorMap]
  exact OnePoint.coe_ne_infty _

/-- The phase that belongs to the collapse of a point of the sphere. -/
def collapsePhase (p : I × OnePoint ℂ) : Circle := rootPhase s (p.1, sectorCollapse p)

theorem continuousAt_collapsePhase {p : I × OnePoint ℂ} (h : sectorCollapse p ≠ .infty) :
    ContinuousAt (collapsePhase s) p := by
  obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 h
  have h₁ : ContinuousAt (rootPhase s) (p.1, sectorCollapse p) :=
    hw ▸ continuousAt_rootPhase s p.1 w
  have h₂ : Continuous fun p : I × OnePoint ℂ => (p.1, sectorCollapse p) := by fun_prop
  exact Filter.Tendsto.comp h₁ (h₂.tendsto p)

variable {s} {Y : OrthogonalGSpectrum.{0} (rootsOfUnity s)} {n : ℕ}

theorem collapseLevel_rootPhase (w : ℂ) (y : Y.obj.V.X n) :
    collapseLevel (rootsSlice s) Y n (inductionMk (Y := Y) (rootPhase s (1, .some w)) y) =
      SmashProduct.mk _ _ y (.some fun _ => w.im) := by
  obtain ⟨l, hl, e, e'⟩ := exists_slice s w.im
  have h := collapseLevel_tube (rootsSlice s) Y hl 1 y
  have h₁ : (rootsSlice s).s l * (1 : rootsOfUnity s) = rootPhase s (1, .some w) := by
    refine (mul_one _).trans (e'.trans ?_)
    show _ = Circle.exp ((s : ℝ)⁻¹ * (1 * squeeze 1 w.im))
    rw [one_mul]
  have h₂ : (1 - ‖l‖)⁻¹ • l.ofLp = fun _ => w.im := funext fun i => by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact e
  rwa [h₁, h₂, one_smul] at h

theorem collapseLevel_eq_base {z : Circle} {x : ℝ}
    (h : sectorCollapse (1, .some ((z ^ (s : ℕ) : Circle) * Complex.exp x)) = .infty)
    (y : Y.obj.V.X n) :
    collapseLevel (rootsSlice s) Y n (inductionMk (Y := Y) z y) = SmashProduct.base _ _ := by
  refine collapseLevel_of_notMem (rootsSlice s) Y ?_ y
  rintro ⟨⟨l, k⟩, hl, rfl⟩
  exact sectorCollapse_tube s hl k x h

theorem collapseLevel_inv_eq_base {z : Circle} {x : ℝ}
    (h : sectorCollapse (1, .some ((z ^ (s : ℕ) : Circle) * Complex.exp x)) = .infty)
    (y : Y.obj.V.X n) :
    collapseLevel (rootsSlice s) Y n (inductionMk (Y := Y) z⁻¹ y) = SmashProduct.base _ _ := by
  refine collapseLevel_of_notMem (rootsSlice s) Y ?_ y
  rintro ⟨⟨l, k⟩, hl, e⟩
  have hl' : ‖-l‖ < 1 := by rwa [norm_neg]
  refine sectorCollapse_tube s hl' k⁻¹ x ?_
  rwa [(rootsSlice s).s_neg l hl.le, Subgroup.coe_inv, ← mul_inv, ← e, inv_inv]

end Phase

section Restriction

variable {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {𝒰 : GUniverse Circle U}
  {s : ℕ+} {Y : OrthogonalGSpectrum.{0} (rootsOfUnity s)} {T W : 𝒰.indexingSet}
  (E : PlaneExtension s W) {A : Type} [TopologicalSpace A] {B : Set A}

variable (Y) in
/-- The spectrum `Y ∧ S^1`. -/
abbrev smashSpectrum : OrthogonalGSpectrum.{0} (rootsOfUnity s) :=
  (sphereSmash (m := 1) 1 continuous_const).obj Y

/-- The value of the homotopy `returnMap` for the phase `γ`. -/
def returnFun (g : RootsRep Y T W B)
    (x : Circle × (OnePoint ↥(W.1 ⊓ T.1ᗮ) × (I × A)) × OnePoint ℂ) :
    SmashLevel Y.obj.V 1 (nn E.V) :=
  turnLevel (smashSpectrum Y) E.V x.1 (turnMap Y E
    (repMap g (sphereAct W T x.1⁻¹ x.2.1.1, x.2.1.2.2), x.2.1.2.1,
      sectorCollapse (x.2.1.2.1, x.2.2)))

theorem continuous_returnFun (g : RootsRep Y T W B) : Continuous (returnFun E g) := by
  have h : Continuous fun x : Circle × (OnePoint ↥(W.1 ⊓ T.1ᗮ) × (I × A)) × OnePoint ℂ =>
      sphereAct W T x.1⁻¹ x.2.1.1 := continuous_sphereAct W T (by fun_prop) (by fun_prop)
  exact continuous_turnLevel (smashSpectrum Y) continuous_fst
    ((turnMap Y E).continuous.comp (by fun_prop))

theorem returnFun_infty (g : RootsRep Y T W B) (z : Circle)
    {x : (OnePoint ↥(W.1 ⊓ T.1ᗮ) × (I × A)) × OnePoint ℂ}
    (h : sectorCollapse (x.1.2.1, x.2) = .infty) :
    returnFun E g (z, x) = SmashProduct.base _ _ := by
  refine (congrArg (fun v => turnLevel (smashSpectrum Y) E.V z (turnMap Y E (_, _, v))) h).trans ?_
  exact (congrArg (turnLevel (smashSpectrum Y) E.V z) (turnMap_infty Y E _ _)).trans
    (turnLevel_base (smashSpectrum Y) z)

/-- The homotopy from the stabilisation to the transfer followed by the collapse. -/
def returnMap (g : RootsRep Y T W B) :
    C((OnePoint ↥(W.1 ⊓ T.1ᗮ) × (I × A)) × OnePoint ℂ, SmashLevel Y.obj.V 1 (nn E.V)) where
  toFun x := returnFun E g (collapsePhase s (x.1.2.1, x.2), x)
  continuous_toFun := by
    refine continuous_of_constant (continuous_returnFun E g) fun x => ?_
    by_cases h : sectorCollapse (x.1.2.1, x.2) = .infty
    · exact .inr fun z z' => (returnFun_infty E g z h).trans (returnFun_infty E g z' h).symm
    · exact .inl ((continuousAt_collapsePhase s h).comp (f := fun x : (OnePoint ↥(W.1 ⊓ T.1ᗮ) ×
        (I × A)) × OnePoint ℂ => (x.1.2.1, x.2)) (by fun_prop))

theorem turnMap_base (t : I) (v : OnePoint ℂ) :
    turnMap Y E (SmashProduct.base _ _, t, v) = SmashProduct.base _ _ :=
  wedgeMap_base Y E _

theorem returnFun_base (g : RootsRep Y T W B) (z : Circle)
    {x : (OnePoint ↥(W.1 ⊓ T.1ᗮ) × (I × A)) × OnePoint ℂ}
    (h : repMap g (sphereAct W T z⁻¹ x.1.1, x.1.2.2) = SmashProduct.base _ _) :
    returnFun E g (z, x) = SmashProduct.base _ _ := by
  refine (congrArg (fun q => turnLevel (smashSpectrum Y) E.V z (turnMap Y E (q, _, _))) h).trans ?_
  exact (congrArg (turnLevel (smashSpectrum Y) E.V z) (turnMap_base E _ _)).trans
    (turnLevel_base (smashSpectrum Y) z)

theorem turnLevel_smashPre_act (V : 𝒰.indexingSet) (z : Circle) (h : rootsOfUnity s)
    (x : (smashSpectrum Y).obj.V.X (nn V)) : turnLevel (smashSpectrum Y) V z
      ((smashPre 𝒰 Y).act (restrictIndex _ V) h x) =
        (smashPre 𝒰 Y).act (restrictIndex _ V) h (turnLevel (smashSpectrum Y) V z x) := by
  show turnLevel (smashSpectrum Y) V z (turnLevel (smashSpectrum Y) V h (h • x)) =
    turnLevel (smashSpectrum Y) V h (h • turnLevel (smashSpectrum Y) V z x)
  rw [← turnLevel_mul, mul_comm, turnLevel_mul, turnLevel_smul]

theorem isJoinable_return (g : RootsRep Y T W B) :
    IsJoinable (X := smashPre 𝒰 Y) (T := restrictIndex _ T) (W := restrictIndex _ W)
      (V := restrictIndex _ E.V) (Prod.snd ⁻¹' B) (coordMap (T := T) E (returnMap E g)) :=
  isJoinable_roots E (fun y v => returnFun_base E g _ (g.map_infty y.2))
    (fun p => returnFun_infty E g _ rfl)
    (fun q y hy v => returnFun_base E g _ (g.map_base _ y.2 hy)) fun h q y v => by
      let γ := collapsePhase s (y.1, v)
      have e : sphereAct W T γ⁻¹ (sphereAct W T h q) = sphereAct W T h (sphereAct W T γ⁻¹ q) := by
        rw [← sphereAct_mul, mul_comm, sphereAct_mul]
      refine (congrArg (fun q => turnLevel (smashSpectrum Y) E.V γ
        (turnMap Y E (q, y.1, sectorCollapse (y.1, v))))
          ((congrArg (fun q => repMap g (q, y.2)) e).trans (repMap_act g h _ y.2))).trans ?_
      exact (congrArg (turnLevel (smashSpectrum Y) E.V γ) (turnMap_act Y E h _ _ _)).trans
        (turnLevel_smashPre_act E.V γ h _)

variable (𝒰 Y) in
/-- The collapse from `S^1 ⋉ Y_W` to `Y_W ∧ S^1`. -/
def collapseMap (W : 𝒰.indexingSet) :
    C((inducedPre 𝒰 Y).space W, (smashPre 𝒰 Y).space (restrictIndex _ W)) :=
  ⟨collapseLevel (rootsSlice s) Y (nn W), continuous_collapseLevel _ _ _⟩

variable (𝒰 Y) in
theorem isRestrictionMap_collapse :
    IsRestrictionMap (X := inducedPre 𝒰 Y) (Y := smashPre 𝒰 Y) (collapseMap 𝒰 Y) :=
  let F := (underlyingPrespectrum (restrictUniverse (rootsOfUnity s) 𝒰)).functor.map
    ((collapse (rootsSlice s) continuous_const).app Y)
  ⟨fun W => F.toHom.map_base (restrictIndex _ W), fun W => F.map_act (restrictIndex _ W),
    fun V W h x r => F.toHom.map_structureMap (restrictIndex _ V) (restrictIndex _ W) h (x, r)⟩

theorem collapseMap_transferMap (g : RootsRep Y T W B) (q : OnePoint ↥(W.1 ⊓ T.1ᗮ)) (y : A)
    (v : OnePoint ℂ) : collapseMap 𝒰 Y E.V (transferMap E g ((q, y), v)) =
      returnMap E g ((q, 1, y), v) := by
  have h₀ := (isRestrictionMap_collapse 𝒰 Y).1 E.V
  induction h : sectorCollapse (1, v) using OnePoint.rec with
  | infty =>
    refine Eq.trans ?_ (returnFun_infty E g _ (x := ((q, 1, y), v)) h).symm
    induction v using polar_ind s with
    | infty => exact (congrArg _ (polarLift_infty _ _ _ _)).trans h₀
    | zero => exact (congrArg _ (polarLift_zero _ _ _ _)).trans h₀
    | polar z x =>
      exact (congrArg _ (polarLift_polar _ _ _ _ _ _)).trans (collapseLevel_eq_base h _)
  | coe w =>
    obtain rfl := eq_sectorMap_of_sectorCollapse h
    let γ := rootPhase s (1, .some w)
    have hγ : collapsePhase s (1, .some (sectorMap (1, w))) = γ :=
      congrArg (fun v => rootPhase s (1, v)) h
    have e₁ : transferMap E g ((q, y), .some (sectorMap (1, w))) =
        twistMap E g (γ, (q, y), .some w.re) :=
      (congrArg (fun v : ℂ => transferMap E g ((q, y), .some v)) (sectorMap_one_eq s w)).trans
        (polarLift_polar _ _ _ _ _ _)
    have e₂ : returnMap E g ((q, 1, y), .some (sectorMap (1, w))) =
        turnLevel (smashSpectrum Y) E.V γ
          (turnMap Y E (repMap g (sphereAct W T γ⁻¹ q, y), 1, .some w)) :=
      congrArg₂ (fun z v => turnLevel (smashSpectrum Y) E.V z
        (turnMap Y E (repMap g (sphereAct W T z⁻¹ q, y), 1, v))) hγ h
    exact (congrArg _ e₁).trans ((collapseLevel_rootPhase w _).trans
      ((congrArg (turnLevel (smashSpectrum Y) E.V γ) (turnMap_one Y E _ w)).symm.trans e₂.symm))

theorem returnMap_zero (g : RootsRep Y T W B) (q : OnePoint ↥(W.1 ⊓ T.1ᗮ)) (y : A)
    (v : OnePoint ℂ) : returnMap E g ((q, 0, y), v) =
      (smashPre 𝒰 Y).structureMap (restrictIndex _ W) (restrictIndex _ E.V) E.le
        (repMap g (q, y), E.coord.onePointCongr v) := by
  refine Eq.trans ?_ (turnMap_zero Y E (repMap g (q, y)) v)
  show turnLevel (smashSpectrum Y) E.V (rootPhase s (0, sectorCollapse (0, v))) (turnMap Y E
    (repMap g (sphereAct W T (rootPhase s (0, sectorCollapse (0, v)))⁻¹ q, y), 0,
      sectorCollapse (0, v))) = _
  rw [rootPhase_zero, inv_one, sphereAct_one, sectorCollapse_zero]
  exact turnLevel_one (smashSpectrum Y) _

/-- The restriction of the transfer of a representative is homotopic to its stabilisation. -/
theorem stab_homot_restrictRep (g : RootsRep Y T W B) :
    (g.stab (W := restrictIndex _ E.V) E.le).Homot
      (restrictRep (isRestrictionMap_collapse 𝒰 Y) (transferRep E g)) :=
  homot_of_isJoinable (T := restrictIndex _ T) (W := restrictIndex _ W)
    (V := restrictIndex _ E.V) g.le E.le (isJoinable_return E g)
      (fun _ y => (returnMap_zero E g _ y _).trans (congrArg (fun r : ↥(E.V.1 ⊓ W.1ᗮ) =>
        (smashPre 𝒰 Y).structureMap (restrictIndex _ W) (restrictIndex _ E.V) E.le
          (repMap g (_, y), .some r)) (E.coord.apply_symm_apply _)))
      fun _ y => (collapseMap_transferMap E g _ y _).symm

end Restriction

end ComplementaryLemmas.TransferMaps
