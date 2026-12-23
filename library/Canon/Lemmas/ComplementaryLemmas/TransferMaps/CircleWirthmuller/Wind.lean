import Canon.Lemmas.ComplementaryLemmas.TransferMaps.CircleWirthmuller.Return

/-!
# The homotopy on the induced spectrum

The homotopy from the structure map of `S^1 ⋉ Y` to the map that the collapse, followed by the
transfer, gives on representatives.

## Main definitions

* `ComplementaryLemmas.TransferMaps.windMap`: the homotopy.
-/

open CategoryTheory OrthogonalGSpectrum Topology unitInterval

noncomputable section

namespace ComplementaryLemmas.TransferMaps

open CoordinateFree CoordinateFree.GPrespectrum OrthogonalSpectrum.ShiftBuild UnderlyingPrespectrum

variable {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {𝒰 : GUniverse Circle U}
  {s : ℕ+} (Y : OrthogonalGSpectrum.{0} (rootsOfUnity s)) {W : 𝒰.indexingSet}
  (E : PlaneExtension s W)

/-- The value of the homotopy `windMap` for the phase `γ`. -/
def windFun (x : Circle × (Circle × Y.obj.V.X (nn W)) × I × OnePoint ℂ) :
    InductionLevel Y (nn E.V) :=
  inductionMk (Y := Y) (x.2.1.1 * x.1) (planeMap Y E (x.2.1.2,
    turnSphere ((x.2.1.1 * x.1) ^ (s : ℕ))
      (sectorCollapse (x.2.2.1, turnSphere (x.2.1.1 ^ (s : ℕ))⁻¹ x.2.2.2))))

theorem continuous_windFun : Continuous (windFun Y E) := by
  have h : Continuous fun x : Circle × (Circle × Y.obj.V.X (nn W)) × I × OnePoint ℂ =>
      turnSphere (x.2.1.1 ^ (s : ℕ))⁻¹ x.2.2.2 := continuous_turnSphere (by fun_prop) (by fun_prop)
  exact continuous_inductionMk (by fun_prop) ((planeMap Y E).continuous.comp
    ((continuous_snd.comp (continuous_fst.comp continuous_snd)).prodMk
      (continuous_turnSphere (by fun_prop) (by fun_prop))))

/-- The phase in the homotopy `windMap`. -/
def windPhase (x : (Circle × Y.obj.V.X (nn W)) × I × OnePoint ℂ) : Circle :=
  collapsePhase s (x.2.1, turnSphere (x.1.1 ^ (s : ℕ))⁻¹ x.2.2)

theorem windFun_infty (z : Circle) {x : (Circle × Y.obj.V.X (nn W)) × I × OnePoint ℂ}
    (h : sectorCollapse (x.2.1, turnSphere (x.1.1 ^ (s : ℕ))⁻¹ x.2.2) = .infty) :
    windFun Y E (z, x) = (inducedPre 𝒰 Y).base E.V := by
  refine (congrArg (fun v => inductionMk (Y := Y) (x.1.1 * z) (planeMap Y E (x.1.2,
    turnSphere ((x.1.1 * z) ^ (s : ℕ)) v))) h).trans ?_
  exact (congrArg (inductionMk (Y := Y) (x.1.1 * z)) (planeMap_infty Y E _)).trans
    (inductionMk_base _ _ _)

theorem continuous_windFun_phase : Continuous fun x => windFun Y E (windPhase Y x, x) := by
  refine continuous_of_constant (continuous_windFun Y E) fun x => ?_
  by_cases h : sectorCollapse (x.2.1, turnSphere (x.1.1 ^ (s : ℕ))⁻¹ x.2.2) = .infty
  · exact .inr fun z z' => (windFun_infty Y E z h).trans (windFun_infty Y E z' h).symm
  · have h₁ : Continuous fun x : (Circle × Y.obj.V.X (nn W)) × I × OnePoint ℂ =>
        turnSphere (x.1.1 ^ (s : ℕ))⁻¹ x.2.2 := continuous_turnSphere (by fun_prop) (by fun_prop)
    exact .inl (Filter.Tendsto.comp (continuousAt_collapsePhase s h)
      (((continuous_fst.comp continuous_snd).prodMk h₁).tendsto x))

theorem windFun_base (z g : Circle) (x : I × OnePoint ℂ) :
    windFun Y E (z, (g, Y.obj.V.base _), x) = (inducedPre 𝒰 Y).base E.V :=
  (congrArg (inductionMk (Y := Y) (g * z)) (planeMap_base Y E _)).trans (inductionMk_base _ _ _)

theorem windFun_mul (g : Circle) (h : rootsOfUnity s) (y : Y.obj.V.X (nn W))
    (x : I × OnePoint ℂ) : windFun Y E (windPhase Y ((g * h, y), x), (g * h, y), x) =
      windFun Y E (windPhase Y ((g, h • y), x), (g, h • y), x) := by
  have hh : (h : Circle) ^ (s : ℕ) = 1 := h.2
  have e : (g * h) ^ (s : ℕ) = g ^ (s : ℕ) := by rw [mul_pow, hh, mul_one]
  have e₁ : windPhase Y ((g * h, y), x) = windPhase Y ((g, h • y), x) :=
    congrArg (fun z => collapsePhase s (x.1, turnSphere z⁻¹ x.2)) e
  rw [e₁]
  generalize windPhase Y ((g, h • y), x) = γ
  have e₂ : (g * h * γ) ^ (s : ℕ) = (g * γ) ^ (s : ℕ) := by rw [mul_pow, e, ← mul_pow]
  show inductionMk (Y := Y) (g * h * γ) (planeMap Y E (y, turnSphere ((g * h * γ) ^ (s : ℕ))
    (sectorCollapse (x.1, turnSphere ((g * h) ^ (s : ℕ))⁻¹ x.2)))) = inductionMk (Y := Y) (g * γ)
      (planeMap Y E (h • y, turnSphere ((g * γ) ^ (s : ℕ))
        (sectorCollapse (x.1, turnSphere (g ^ (s : ℕ))⁻¹ x.2))))
  rw [e, e₂, planeMap_smul, ← inductionMk_mul, mul_right_comm]

/-- The homotopy that takes `[g, y]` and `v` at the time `t` to `[g γ, y ((g γ) ^ s v')]`. Here the
collapse of the sphere at the time `t` takes `g ^ (-s) v` to `v'`, and `γ` is the phase of `v'`. -/
def windMap : C(InductionLevel Y (nn W) × I × OnePoint ℂ, InductionLevel Y (nn E.V)) where
  toFun x := inductionLift (fun g y => windFun Y E (windPhase Y ((g, y), x.2), (g, y), x.2))
    (fun g g' => (windFun_base Y E _ g _).trans (windFun_base Y E _ g' _).symm)
    (fun g h y => windFun_mul Y E g h y x.2) x.1
  continuous_toFun := (isQuotientMap_inductionMk (Y := Y) (nn W)).continuous_lift_prod_left
    (continuous_windFun_phase Y E)

theorem windMap_infty (x : InductionLevel Y (nn W)) (t : I) :
    windMap Y E (x, t, .infty) = (inducedPre 𝒰 Y).base E.V := by
  induction x using inductionLevel_ind with | h g y => ?_
  exact windFun_infty Y E _ rfl

theorem windMap_base (x : I × OnePoint ℂ) :
    windMap Y E ((inducedPre 𝒰 Y).base W, x) = (inducedPre 𝒰 Y).base E.V :=
  windFun_base Y E _ 1 x

theorem windMap_act (z : Circle) (x : InductionLevel Y (nn W)) (t : I) (v : OnePoint ℂ) :
    windMap Y E ((inducedPre 𝒰 Y).act W z x, t, turnSphere (z ^ (s : ℕ)) v) =
      (inducedPre 𝒰 Y).act E.V z (windMap Y E (x, t, v)) := by
  induction x using inductionLevel_ind with | h g y => ?_
  have e : turnSphere ((z * g) ^ (s : ℕ))⁻¹ (turnSphere (z ^ (s : ℕ)) v) =
      turnSphere (g ^ (s : ℕ))⁻¹ v := by
    rw [← turnSphere_mul, mul_pow, mul_inv, mul_right_comm, inv_mul_cancel, one_mul]
  refine (congrArg (fun u => inductionMk (Y := Y) (z * g * collapsePhase s (t, u)) (planeMap Y E
    (turnLevel Y W z y, turnSphere ((z * g * collapsePhase s (t, u)) ^ (s : ℕ))
      (sectorCollapse (t, u))))) e).trans ?_
  rw [mul_assoc, mul_pow z, turnSphere_mul, planeMap_turn]
  rfl

theorem windMap_zero (x : InductionLevel Y (nn W)) (v : OnePoint ℂ) :
    windMap Y E (x, 0, v) =
      (inducedPre 𝒰 Y).structureMap W E.V E.le (x, E.coord.onePointCongr v) := by
  induction x using inductionLevel_ind with | h g y => ?_
  show inductionMk (Y := Y) (g * rootPhase s (0, sectorCollapse (0, _))) (planeMap Y E (y,
    turnSphere ((g * rootPhase s (0, sectorCollapse (0, _))) ^ (s : ℕ)) (sectorCollapse (0,
      turnSphere (g ^ (s : ℕ))⁻¹ v)))) = inductionMk (Y := Y) g (planeMap Y E (y, v))
  rw [rootPhase_zero, mul_one, sectorCollapse_zero, ← turnSphere_mul, mul_inv_cancel,
    turnSphere_one]

end ComplementaryLemmas.TransferMaps
