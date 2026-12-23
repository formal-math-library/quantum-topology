/-
Two circle connections on the cylinder over the two-torus that agree on the boundary.
-/
import Canon.Bordism.Bend
import Canon.Bordism.Cylinder
import Canon.Lemmas.Bordism.OutEndBoundary
import Canon.Lemmas.ChernSimons.ActionVariation
import Canon.Lemmas.ChernSimons.CircleAction.TorusValue
import Canon.Lemmas.ChernSimons.SumCycles
import Canon.Lemmas.ChernSimons.TorusCylinder
import Canon.Lemmas.Gauge.ConnectionPullback
import Canon.Lemmas.Manifold.DifferentialForm.FunctionWedge

/-!
# Actions on the cylinder over the torus

The cylinder `[0, 1] × T²` maps to the three-torus by `(t, x) ↦ (t, x)`. The one-form
`c (sin (2π x₀) dx₁ + (cos (2π x₀) - 1) dx₂)` vanishes on the image of both ends, so its
connection and the product connection restrict to the product connection on the boundary. Their
actions differ by the phase of `c² / (2π)`, and by `i` for `c = √(π / 2)`.

## Main definitions

* `ChernSimons.CircleAction.slab`, `ChernSimons.CircleAction.slabEnds`: the cylinder and its
  boundary.
* `ChernSimons.CircleAction.slabConnection`, `ChernSimons.CircleAction.endConnection`: the
  connections.

## Main results

* `ChernSimons.CircleAction.endMap_mem_connectionMaps`: the connections agree on the boundary.
* `ChernSimons.CircleAction.eq_smul_of_isExponentiatedAction`: the quotient of the actions.
* `ChernSimons.CircleAction.eq_I_smul_of_isExponentiatedAction`: the quotient `i`.
* `ChernSimons.CircleAction.ne_of_isExponentiatedAction`: the two actions differ.
-/

open Bundle MulOpposite Set Manifold
open scoped Manifold ContDiff Real
open ChernSimons.TrivialisedFields (product isSmooth_product)

set_option maxSynthPendingDepth 3

noncomputable section

namespace ChernSimons.CircleAction

attribute [local instance] PrincipalBundle.rightMulAction

/-- The two-torus. -/
abbrev slabTorus : BordismB.ClosedOrientedManifold 2 where
  carrier := FlatTorus 2
  orientation := FlatTorus.orientation 2

/-- The boundary of the cylinder over the two-torus. -/
abbrev slabEnds : BordismB.ClosedOrientedManifold 2 :=
  slabTorus.sum slabTorus.reverse

/-- The cylinder over the two-torus, bordism of nothing to its two ends. -/
abbrev slab : BordismB (BordismB.ClosedOrientedManifold.empty 2) slabEnds :=
  (BordismB.cylinder slabTorus).bendIn

/-- The coordinates of the cylinder in `ℝ × T²`. -/
def slabCoords (p : slab.carrier) : ℝ × FlatTorus 2 :=
  (((BordismB.cylinderDiffeomorph slabTorus p).1 : ℝ),
    (BordismB.cylinderDiffeomorph slabTorus p).2)

/-- The coordinates are smooth. -/
theorem contMDiff_slabCoords : ContMDiff (𝓡∂ 3) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ slabCoords :=
  (contMDiff_subtypeVal_Icc.comp (contMDiff_fst.comp
    (BordismB.cylinderDiffeomorph slabTorus).contMDiff)).prodMk
    (contMDiff_snd.comp (BordismB.cylinderDiffeomorph slabTorus).contMDiff)

/-- The coordinates of the end at one. -/
theorem slabCoords_outEnd_inl (x : FlatTorus 2) :
    slabCoords (slab.outEnd (Sum.inl x)) = (1, x) := by
  change (((BordismB.cylinderOutCollar (FlatTorus 2) (Manifold.halfLineMk 0, x)).1 : ℝ), x) = _
  simp [BordismB.cylinderOutCollar, BordismB.collarProfile, Manifold.halfLineMk,
    Manifold.halfLineCoord]

/-- The coordinates of the end at zero. -/
theorem slabCoords_outEnd_inr (x : FlatTorus 2) :
    slabCoords (slab.outEnd (Sum.inr x)) = (0, x) := by
  change (((BordismB.cylinderInCollar (FlatTorus 2) (Manifold.halfLineMk 0, x)).1 : ℝ), x) = _
  simp [BordismB.cylinderInCollar, BordismB.collarProfile, Manifold.halfLineMk,
    Manifold.halfLineCoord]

/-- The map of the cylinder to the three-torus. -/
def wrap (p : slab.carrier) : FlatTorus 3 := ThreeLattice.sweep (slabCoords p)

/-- The map to the three-torus is smooth. -/
theorem contMDiff_wrap : ContMDiff (𝓡∂ 3) (𝓡 3) ∞ wrap :=
  ThreeLattice.contMDiff_sweep.comp contMDiff_slabCoords

/-- Both ends go to the torus at zero. -/
theorem wrap_outEnd_zero (y : slabEnds.carrier) : wrap (slab.outEnd y) 0 = 0 := by
  rcases y with x | x
  · refine (congrArg (fun p => ThreeLattice.sweep p 0) (slabCoords_outEnd_inl x)).trans ?_
    exact (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨1, by simp⟩
  · exact congrArg (fun p => ThreeLattice.sweep p 0) (slabCoords_outEnd_inr x)

/-- The one-form `c (sin (2π x₀) dx₁ + (cos (2π x₀) - 1) dx₂)`. -/
def loopPotential (c : ℝ) (q : FlatTorus 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  potential c q - c • EuclideanSpace.proj (2 : Fin 3)

/-- The one-form is smooth. -/
theorem contMDiff_loopPotential (c : ℝ) :
    ContMDiff (𝓡 3) 𝓘(ℝ, (EuclideanSpace ℝ (Fin 3)) →L[ℝ] ℝ) ∞ (loopPotential c) :=
  (contMDiff_potential c).sub contMDiff_const

/-- The one-form vanishes over the torus at zero. -/
theorem loopPotential_eq_zero (c : ℝ) {q : FlatTorus 3} (hq : q 0 = 0) :
    loopPotential c q = 0 := by
  refine ContinuousLinearMap.ext fun v => ?_
  simp [loopPotential, potential, hq]

/-- The one-form of amplitude zero vanishes. -/
theorem loopPotential_zero (q : FlatTorus 3) : loopPotential 0 q = 0 := by
  simp [loopPotential, potential]

/-- The bundle map to the three-torus. -/
def wrapMap (p : (product Circle slab.carrier).E) : (product Circle (FlatTorus 3)).E :=
  (wrap p.1, p.2)

/-- The bundle map is smooth. -/
theorem contMDiff_wrapMap : ContMDiff ((𝓡∂ 3).prod (𝓡 1)) ((𝓡 3).prod (𝓡 1)) ∞ wrapMap :=
  (contMDiff_wrap.comp contMDiff_fst).prodMk contMDiff_snd

/-- The connection on the cylinder of the one-form of amplitude `c`. -/
def slabConnection (c : ℝ) (p : (product Circle slab.carrier).E) :
    TangentSpace ((𝓡∂ 3).prod (𝓡 1)) p →L[ℝ] GroupLieAlgebra (𝓡 1) Circle :=
  potentialConnection (loopPotential c) (wrapMap p) ∘L
    mfderiv ((𝓡∂ 3).prod (𝓡 1)) ((𝓡 3).prod (𝓡 1)) wrapMap p

/-- It is a connection. -/
theorem isConnection_slabConnection (c : ℝ) :
    (product Circle slab.carrier).IsConnection (𝓡 1) ((𝓡∂ 3).prod (𝓡 1))
      (isSmooth_product (𝓡 1) Circle (𝓡∂ 3)) (slabConnection c) :=
  PrincipalBundle.isConnection_comp_mfderiv (isSmooth_product (𝓡 1) Circle (𝓡∂ 3))
    contMDiff_wrapMap (fun _ _ => rfl)
    (isConnection_potentialConnection (contMDiff_loopPotential c))

/-- The product connection of the boundary. -/
abbrev endConnection : ∀ q : (product Circle slabEnds.carrier).E,
    TangentSpace ((𝓡 2).prod (𝓡 1)) q →L[ℝ] GroupLieAlgebra (𝓡 1) Circle :=
  TrivialisedFields.form (𝓡 1) (𝓡 2) fun _ : slabEnds.carrier => (1 : Circle)

/-- It is a connection. -/
theorem isConnection_endConnection :
    (product Circle slabEnds.carrier).IsConnection (𝓡 1) ((𝓡 2).prod (𝓡 1))
      (isSmooth_product (𝓡 1) Circle (𝓡 2)) endConnection :=
  TrivialisedFields.isConnection_form (𝓡 1) (𝓡 2) contMDiff_const

/-- The inclusion of the bundle of the boundary. -/
def endMap (q : (product Circle slabEnds.carrier).E) : (product Circle slab.carrier).E :=
  (slab.outEnd q.1, q.2)

/-- The inclusion of the bundle of the boundary is smooth. -/
theorem contMDiff_endMap : ContMDiff ((𝓡 2).prod (𝓡 1)) ((𝓡∂ 3).prod (𝓡 1)) ∞ endMap :=
  (slab.contMDiff_outEnd.comp contMDiff_fst).prodMk contMDiff_snd

/-- All these connections restrict to the product connection on the boundary. -/
theorem endMap_mem_connectionMaps (c : ℝ) :
    endMap ∈ PrincipalBundle.connectionMaps (slabConnection c) endConnection := by
  refine ⟨contMDiff_endMap, fun _ _ => rfl, fun q => ?_⟩
  have hF : ContMDiff ((𝓡 2).prod (𝓡 1)) ((𝓡 3).prod (𝓡 1)) ∞ (wrapMap ∘ endMap) :=
    contMDiff_wrapMap.comp contMDiff_endMap
  have h := (TrivialisedFields.mem_connectionMaps (𝓡 1) (𝓡 3) (𝓡 2)
    (contMDiff_const (c := (1 : Circle))) (v := fun _ : slabEnds.carrier => (1 : Circle))
    (F := wrapMap ∘ endMap) hF (fun _ _ => rfl) fun _ => rfl).2.2 q
  refine ContinuousLinearMap.ext fun v => Eq.trans ?_ (DFunLike.congr_fun h v)
  show potentialConnection (loopPotential c) (wrapMap (endMap q))
    (mfderiv ((𝓡∂ 3).prod (𝓡 1)) ((𝓡 3).prod (𝓡 1)) wrapMap (endMap q)
      (mfderiv ((𝓡 2).prod (𝓡 1)) ((𝓡∂ 3).prod (𝓡 1)) endMap q v)) = _
  refine (congrArg (potentialConnection (loopPotential c) (wrapMap (endMap q)))
    (mfderiv_comp_apply (g := wrapMap) q (contMDiff_wrapMap.mdifferentiableAt (by simp))
      (contMDiff_endMap.mdifferentiableAt (by simp)) v).symm).trans ?_
  have hz : loopPotential c (wrapMap (endMap q)).1 = 0 :=
    loopPotential_eq_zero c (wrap_outEnd_zero q.1)
  show TrivialisedFields.form (𝓡 1) (𝓡 3) (fun _ : FlatTorus 3 => (1 : Circle)) _ _ +
    (loopPotential c (wrapMap (endMap q)).1 _) • CircleLevel.expVector = _
  rw [hz]
  exact (congrArg (_ + ·) (zero_smul ℝ CircleLevel.expVector)).trans (add_zero _)

/-- The scaled one-form along the cylinder over the torus. -/
def loopForm (c : ℝ) : CircleLevel.OneForm 4 := fun y =>
  cylinderForm c y - (y 0 * c) • ContinuousLinearMap.proj 3

/-- The derivative of the scaled one-form. -/
theorem fderiv_loopForm (c : ℝ) (y u w : Fin 4 → ℝ) :
    fderiv ℝ (loopForm c) y u w = fderiv ℝ (cylinderForm c) y u w - c * u 0 * w 3 := by
  have hi : ∀ i : Fin 4, ContDiff ℝ ∞ fun y : Fin 4 → ℝ => y i := fun i => contDiff_apply ℝ ℝ i
  have h1 : DifferentiableAt ℝ (cylinderForm c) y :=
    ((((hi 0).mul contDiff_const).smul (((contDiff_const.mul (hi 1)).sin.smul contDiff_const).add
      ((contDiff_const.mul (hi 1)).cos.smul contDiff_const))).differentiable (by simp)) y
  have h2 : HasFDerivAt (fun y : Fin 4 → ℝ =>
      (y 0 * c) • (ContinuousLinearMap.proj 3 : (Fin 4 → ℝ) →L[ℝ] ℝ)) _ y :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).hasFDerivAt.mul_const
      c).smul_const _
  have h : HasFDerivAt (loopForm c) _ y := h1.hasFDerivAt.sub h2
  rw [h.fderiv]
  simp

/-- The four-form of the curvature of the scaled one-form. -/
theorem pfaffian_loopForm (c : ℝ) (y : Fin 4 → ℝ) :
    CircleLevel.curl (loopForm c) y (Pi.single 0 1) (Pi.single 1 1) *
          CircleLevel.curl (loopForm c) y (Pi.single 2 1) (Pi.single 3 1) -
        CircleLevel.curl (loopForm c) y (Pi.single 0 1) (Pi.single 2 1) *
          CircleLevel.curl (loopForm c) y (Pi.single 1 1) (Pi.single 3 1) +
        CircleLevel.curl (loopForm c) y (Pi.single 0 1) (Pi.single 3 1) *
          CircleLevel.curl (loopForm c) y (Pi.single 1 1) (Pi.single 2 1) =
      2 * π * c ^ 2 * y 0 * (1 - Real.cos (2 * π * y 1)) := by
  simp only [CircleLevel.curl, fderiv_loopForm, fderiv_cylinderForm]
  simp
  linear_combination (2 * π * c ^ 2 * y 0) * Real.sin_sq_add_cos_sq (2 * π * y 1)

/-- The one-form scaled along the cylinder over the torus. -/
theorem smul_loopPotential_spatial (c : ℝ) (y : Fin 4 → ℝ) :
    y 0 • (loopPotential c (FlatTorus.proj (spatial y))).comp spatial = loopForm c y := by
  refine ContinuousLinearMap.ext fun e => ?_
  have h := DFunLike.congr_fun (smul_potential_spatial c y) e
  simp only [smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul] at h
  simp only [loopForm, loopPotential, smul_apply, ContinuousLinearMap.comp_apply,
    sub_apply, smul_eq_mul, mul_sub, h, ContinuousLinearMap.proj_apply]
  show _ - y 0 * (c * spatial e 2) = _
  rw [spatial_apply]
  show _ - y 0 * (c * e 3) = _ - y 0 * c * e 3
  ring

/-- The density `a (1 - cos (2π x₀))` times the volume form. -/
def loopVolume (a : ℝ) (q : FlatTorus 3) : TangentSpace (𝓡 3) q [⋀^Fin 3]→L[ℝ] ℝ :=
  (1 - ((AddCircle.toCircle (q 0) : Circle) : ℂ).re) • ThreeLattice.volume a q

/-- The density over a point of space. -/
theorem re_toCircle_proj (z : (EuclideanSpace ℝ (Fin 3))) :
    ((AddCircle.toCircle (FlatTorus.proj z 0) : Circle) : ℂ).re = Real.cos (2 * π * z 0) := by
  show ((AddCircle.toCircle ((z 0 : ℝ) : AddCircle (1 : ℝ)) : Circle) : ℂ).re = _
  rw [AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]

/-- The form is smooth. -/
theorem isSmoothForm_loopVolume (a : ℝ) : IsSmoothForm (𝓡 3) (loopVolume a) := by
  refine IsSmoothForm.fun_smul ?_ (ThreeLattice.isSmoothForm_volume a)
  refine ((FlatTorus.isLocalDiffeomorph_proj ∞).contMDiff_comp_iff
    FlatTorus.proj_surjective).1 ?_
  refine ContDiff.contMDiff ?_
  simp only [Function.comp_def, re_toCircle_proj]
  exact contDiff_const.sub
    (contDiff_const.mul
      (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff).cos

variable {lam : AlgebraicTopology.singularCohomologyB ℤ (MilnorJoin.Base Circle) ℤ 4}
  (D : UniversalData (𝓡 1) Circle (MilnorJoin.proj Circle) lam)

variable {D} in
/-- The integral over a cylinder of the Chern–Weil form of a segment map from the product
connection to that of the loop is the integral of the density. -/
theorem chainIntegral_crossOne_segment (hD : D.form = CircleLevel.levelForm) {c : ℝ}
    {K : ℝ × (product Circle (FlatTorus 3)).E → D.bundle.E}
    (hK : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 1))) D.IP ∞ K)
    (hKA : ∀ q v, D.connection (K q) (mfderiv (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 1))) D.IP K q v) =
      LieGroup.universalConnectionSegment (𝒜 := ⊤)
        ⟨potentialConnection (loopPotential 0), AffineSubspace.mem_top _ _ _⟩
        ⟨potentialConnection (loopPotential c), AffineSubspace.mem_top _ _ _⟩ q v)
    {k : ℝ × FlatTorus 3 → D.B} (hk : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) D.IB ∞ k)
    (hkK : ∀ t p, k (t, p.1) = D.bundle.proj (K (t, p)))
    (z : SmoothSimplex (𝓡 3) (FlatTorus 3) 3 →₀ ℤ) :
    chainIntegral (𝓘(ℝ, ℝ).prod (𝓡 3))
        (Manifold.pullback (𝓘(ℝ, ℝ).prod (𝓡 3)) D.IB k D.chernWeilForm)
        (crossOne 3 (Finsupp.single SmoothSimplex.unitPath 1) z) =
      chainIntegral (𝓡 3) (loopVolume (c ^ 2 / (2 * π))) z := by
  refine chainIntegral_crossOne_unitPath (D.isSmoothForm.pullback hk) ?_ z
  intro m v
  obtain ⟨z, rfl⟩ := FlatTorus.proj_surjective m
  let φ : (Fin 4 → ℝ) → D.bundle.E := fun y =>
    K ((cylinderPoint y).1, unitSection (cylinderPoint y).2)
  have hφ : ContMDiff 𝓘(ℝ, Fin 4 → ℝ) D.IP ∞ φ :=
    hK.comp ((contMDiff_fst.prodMk (contMDiff_unitSection.comp contMDiff_snd)).comp
      contMDiff_cylinderPoint)
  have hkφ : k ∘ cylinderPoint = D.bundle.proj ∘ φ := funext fun y =>
    hkK (cylinderPoint y).1 (unitSection (cylinderPoint y).2)
  have h₀ : ∀ m v, potentialConnection (loopPotential 0) (unitSection m)
      (mfderiv (𝓡 3) ((𝓡 3).prod (𝓡 1)) unitSection m v) = 0 := fun m v => by
    refine (potentialConnection_section _ m v).trans ?_
    rw [loopPotential_zero]
    exact zero_smul ℝ CircleLevel.expVector
  have hframe : ∀ t : ℝ, (show (ℝ × (EuclideanSpace ℝ (Fin 3))) [⋀^Fin 4]→L[ℝ] ℝ from
      Manifold.pullback (𝓘(ℝ, ℝ).prod (𝓡 3)) D.IB k D.chernWeilForm (t, FlatTorus.proj z))
        (Matrix.vecCons ((1, 0) : ℝ × (EuclideanSpace ℝ (Fin 3)))
          fun i => (0, (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis i)) =
      c ^ 2 * t / π * (1 - Real.cos (2 * π * z 0)) := by
    intro t
    rw [frame_value hφ hk hkφ t z, hD]
    refine (CircleLevel.chernWeilForm_lift D.isConnection hφ _).trans ?_
    rw [show CircleLevel.connForm (P := D.bundle) D.connection φ = loopForm c from
      (connForm_cylinder h₀ hK hKA).trans (funext (smul_loopPotential_spatial c)),
      pfaffian_loopForm]
    show (1 / (4 * π ^ 2) * (2 * (2 * π * c ^ 2 * t * (1 - Real.cos (2 * π * z 0)))) =
      c ^ 2 * t / π * (1 - Real.cos (2 * π * z 0)))
    field_simp
    ring
  refine Eq.trans ?_ (integral_frame_det hframe v).symm
  show (1 - ((AddCircle.toCircle (FlatTorus.proj z 0) : Circle) : ℂ).re) *
    (c ^ 2 / (2 * π) * ThreeLattice.det v) = _
  rw [re_toCircle_proj]
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_div,
    intervalIntegral.integral_const_mul, integral_id]
  ring

/-- The integral of the density over the image of a chain of the cylinder whose boundary is a
fundamental cycle of the ends is the amplitude. -/
theorem chainIntegral_loopVolume (a : ℝ) {x : SmoothSimplex (𝓡∂ 3) slab.carrier 3 →₀ ℤ}
    (y : SmoothFundamentalCycle slabEnds.orientation 2)
    (hx : chainBoundary 2 x = pushChain slab.contMDiff_outEnd 2 y.chain) :
    chainIntegral (𝓡 3) (loopVolume a) (pushChain contMDiff_wrap 3 x) = a := by
  let α := Manifold.pullback (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) ThreeLattice.sweep (loopVolume a)
  have hα : IsSmoothForm (𝓘(ℝ, ℝ).prod (𝓡 2)) α :=
    (isSmoothForm_loopVolume a).pullback ThreeLattice.contMDiff_sweep
  obtain ⟨η, hη, hdη, hslice⟩ := exists_extDeriv_eq_of_finrank (J := 𝓡 2) (by simp) hα
  have hcontr : ∀ t, sliceContraction α t = fun x =>
      show TangentSpace (𝓡 2) x [⋀^Fin 2]→L[ℝ] ℝ from
        (a * (1 - Real.cos (2 * π * t))) • CircleTorus.area := fun t => by
    funext x
    refine ContinuousAlternatingMap.ext fun u => ?_
    have h := DFunLike.congr_fun (congrFun (ThreeLattice.sliceContraction_sweep a t) x) u
    show (1 - ((AddCircle.toCircle (ThreeLattice.sweep (t, x) 0) : Circle) : ℂ).re) * _ = _
    refine (congrArg₂ (· * ·) (show _ = 1 - Real.cos (2 * π * t) from ?_) h).trans ?_
    · show (1 - ((AddCircle.toCircle ((t : ℝ) : AddCircle (1 : ℝ)) : Circle) : ℂ).re) =
        1 - Real.cos (2 * π * t)
      rw [AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
    · show (1 - Real.cos (2 * π * t)) * (a * CircleTorus.area u) =
        a * (1 - Real.cos (2 * π * t)) * CircleTorus.area u
      ring
  have hcos : ∫ t in (0 : ℝ)..1, a * (1 - Real.cos (2 * π * t)) = a := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (by simp)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const,
      intervalIntegral.integral_comp_mul_left (fun t => Real.cos t) (by positivity)]
    simp [integral_cos]
  have hend : ∀ T : ℝ, Manifold.pullback (𝓡 2) (𝓘(ℝ, ℝ).prod (𝓡 2))
      (fun q : FlatTorus 2 => (T, q)) η = fun x => show TangentSpace (𝓡 2) x [⋀^Fin 2]→L[ℝ] ℝ from
        (∫ t in (0 : ℝ)..T, a * (1 - Real.cos (2 * π * t))) • CircleTorus.area := fun T => by
    rw [hslice T]
    funext q
    show (∫ t in (0 : ℝ)..T, (show EuclideanSpace ℝ (Fin 2) [⋀^Fin 2]→L[ℝ] ℝ from
      sliceContraction α t q)) = _
    simp only [hcontr]
    exact intervalIntegral.integral_smul_const _ _
  have hslab : pushChain contMDiff_wrap 3 x =
      pushChain ThreeLattice.contMDiff_sweep 3 (pushChain contMDiff_slabCoords 3 x) :=
    (pushChain_pushChain contMDiff_slabCoords ThreeLattice.contMDiff_sweep 3 x).symm
  obtain ⟨y₁, y₂, hy⟩ := y.exists_eq_sum
  rw [hslab, chainIntegral_pushChain]
  change chainIntegral _ α _ = a
  rw [← hdη, chainIntegral_extDeriv_three hη, chainBoundary_pushChain, hx, pushChain_pushChain]
  have hg : ContMDiff (𝓡 2) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ (slabCoords ∘ slab.outEnd) :=
    contMDiff_slabCoords.comp slab.contMDiff_outEnd
  refine (congrArg (fun z => chainIntegral (𝓘(ℝ, ℝ).prod (𝓡 2)) η (pushChain hg 2 z)) hy).trans ?_
  refine (congrArg (chainIntegral (𝓘(ℝ, ℝ).prod (𝓡 2)) η)
    ((map_add (pushChain hg 2) _ _).trans (congrArg₂ (· + ·)
      ((pushChain_pushChain ContMDiff.inl hg 2 y₁.chain).trans
        (pushChain_congr _ (contMDiff_const.prodMk contMDiff_id)
          (fun q : FlatTorus 2 => slabCoords_outEnd_inl q) 2 _))
      ((pushChain_pushChain ContMDiff.inr hg 2 y₂.chain).trans
        (pushChain_congr _ (contMDiff_const.prodMk contMDiff_id)
          (fun q : FlatTorus 2 => slabCoords_outEnd_inr q) 2 _))))).trans ?_
  refine (map_add (chainIntegral (𝓘(ℝ, ℝ).prod (𝓡 2)) η) _ _).trans ?_
  refine (congrArg₂ (· + ·) ((chainIntegral_pushChain _ _ _).trans
      (congrArg (fun β => chainIntegral (𝓡 2) β y₁.chain) (hend 1)))
    ((chainIntegral_pushChain _ _ _).trans
      (congrArg (fun β => chainIntegral (𝓡 2) β y₂.chain) (hend 0)))).trans ?_
  simp only [hcos, intervalIntegral.integral_same]
  have hsq := CircleTorus.chainIntegral_eq_square (β := fun x =>
    show TangentSpace (𝓡 2) x [⋀^Fin 2]→L[ℝ] ℝ from a • CircleTorus.area)
    ((FlatTorus.isSmoothForm_iff _).2 contDiff_const) y₁
  simp only [zero_smul]
  rw [hsq, CircleTorus.chainIntegral_square]
  exact add_eq_left.2 (chainIntegral_zero (I := 𝓡 2) y₂.chain)

variable {D} in
/-- **The quotient of the actions.** For universal data of the circle with the form of the level
the action of the connection of amplitude `c` on the cylinder is that of the product connection
times the exponential of `c² / (2π)`. -/
theorem eq_smul_of_isExponentiatedAction (hD : D.form = CircleLevel.levelForm) (c : ℝ)
    {s₀ s₁ : D.line slabEnds.orientation endConnection}
    (hs₀ : D.IsExponentiatedAction slab.orientation slab.contMDiff_outEnd endMap
      (slabConnection 0) slab.isBoundary_outEnd (endMap_mem_connectionMaps 0) (fun _ => rfl) s₀)
    (hs₁ : D.IsExponentiatedAction slab.orientation slab.contMDiff_outEnd endMap
      (slabConnection c) slab.isBoundary_outEnd (endMap_mem_connectionMaps c) (fun _ => rfl) s₁) :
    s₁ = (AddCircle.toCircle ((c ^ 2 / (2 * π) : ℝ) : AddCircle (1 : ℝ)) : ℂ) • s₀ := by
  obtain ⟨K, k, hK, hKg, hKA, hk, hkK⟩ := D.exists_segmentMap (IX := 𝓡 3) (by simp)
    (isConnection_potentialConnection (contMDiff_loopPotential 0))
    (isConnection_potentialConnection (contMDiff_loopPotential c))
  have hk' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) D.IB ∞ fun z : ℝ × slab.carrier =>
      k (z.1, wrap z.2) :=
    hk.comp (contMDiff_fst.prodMk (contMDiff_wrap.comp contMDiff_snd))
  obtain ⟨y⟩ := SmoothFundamentalCycle.nonempty_surface slabEnds.orientation
  obtain ⟨x, hx⟩ := y.exists_chainBoundary_eq_push slab.contMDiff_outEnd slab.isBoundary_outEnd
  have h := hs₀.eq_smul_of_segment isConnection_endConnection hs₁
    (K := fun z : ℝ × (product Circle slab.carrier).E => K (z.1, wrapMap z.2))
    (hK.comp (contMDiff_fst.prodMk (contMDiff_wrapMap.comp contMDiff_snd)))
    (fun g t p => hKg g t (wrapMap p))
    (fun q v => UniversalData.segment_comp_apply hK hKA contMDiff_wrapMap q v)
    hk' (fun t p => hkK t (wrapMap p)) hx
  rw [h]
  congr 4
  have hc : pushChain hk' 4 (crossOne 3 (Finsupp.single SmoothSimplex.unitPath 1) x.chain) =
      pushChain hk 4 (crossOne 3 (Finsupp.single SmoothSimplex.unitPath 1)
        (pushChain contMDiff_wrap 3 x.chain)) :=
    ((pushChain_crossOne_pushChain hk contMDiff_wrap 3 x.chain).trans
      (pushChain_congr _ _ (fun _ => rfl) 4 _)).symm
  rw [← chainIntegral_pushChain hk', hc, chainIntegral_pushChain hk,
    chainIntegral_crossOne_segment hD hK hKA hk hkK, chainIntegral_loopVolume _ y hx]

/-- **The quotient `i`.** For every universal data of the circle at the square of the winding
cocycle the action of the connection of amplitude `√(π / 2)` on the cylinder is `i` times that of
the product connection. -/
theorem eq_I_smul_of_isExponentiatedAction
    (D : UniversalData (𝓡 1) Circle (MilnorJoin.proj Circle)
      (Submodule.Quotient.mk (CircleLevel.windingSquare MilnorJoin.isPrincipalBundle_proj)))
    {s₀ s₁ : D.line slabEnds.orientation endConnection}
    (hs₀ : D.IsExponentiatedAction slab.orientation slab.contMDiff_outEnd endMap
      (slabConnection 0) slab.isBoundary_outEnd (endMap_mem_connectionMaps 0) (fun _ => rfl) s₀)
    (hs₁ : D.IsExponentiatedAction slab.orientation slab.contMDiff_outEnd endMap
      (slabConnection (Real.sqrt (π / 2))) slab.isBoundary_outEnd
      (endMap_mem_connectionMaps (Real.sqrt (π / 2))) (fun _ => rfl) s₁) :
    s₁ = Complex.I • s₀ := by
  refine (eq_smul_of_isExponentiatedAction (form_eq_levelForm D) _ hs₀ hs₁).trans
    (congrArg (· • s₀) ?_)
  rw [Real.sq_sqrt (by positivity), AddCircle.toCircle_apply_mk, Circle.coe_exp,
    show 2 * π / 1 * (π / 2 / (2 * π)) = π / 2 by field_simp]
  push_cast
  exact Complex.exp_pi_div_two_mul_I

/-- **The two actions differ**, so the action of a manifold with boundary depends on the
connection in the interior. -/
theorem ne_of_isExponentiatedAction
    (D : UniversalData (𝓡 1) Circle (MilnorJoin.proj Circle)
      (Submodule.Quotient.mk (CircleLevel.windingSquare MilnorJoin.isPrincipalBundle_proj)))
    {s₀ s₁ : D.line slabEnds.orientation endConnection}
    (hs₀ : D.IsExponentiatedAction slab.orientation slab.contMDiff_outEnd endMap
      (slabConnection 0) slab.isBoundary_outEnd (endMap_mem_connectionMaps 0) (fun _ => rfl) s₀)
    (hs₁ : D.IsExponentiatedAction slab.orientation slab.contMDiff_outEnd endMap
      (slabConnection (Real.sqrt (π / 2))) slab.isBoundary_outEnd
      (endMap_mem_connectionMaps (Real.sqrt (π / 2))) (fun _ => rfl) s₁) :
    s₁ ≠ s₀ := by
  intro h
  have e := smul_left_injective ℂ (hs₀.ne_zero (isConnection_slabConnection 0))
    (((eq_I_smul_of_isExponentiatedAction D hs₀ hs₁).symm.trans h).trans (one_smul ℂ s₀).symm)
  simpa using congrArg Complex.im e

end ChernSimons.CircleAction

end
