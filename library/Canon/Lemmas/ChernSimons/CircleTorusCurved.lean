/-
A curved connection of the circle bundle on the torus with the constants as stabiliser.
-/
import Canon.Lemmas.ChernSimons.CircleTorusClasses
import Canon.Lemmas.ChernSimons.UnitsTorus

/-!
# A curved circle connection on the torus

The variations of the circle bundle on the torus are pulled back from the base and the group is
abelian, so a gauge transformation that fixes a translate of the product connection fixes the
product connection, and is a constant. The translate by `sin 2πx dy` is not flat.

## Main results

* `ChernSimons.CircleTorus.exists_curvedConnection`: a connection that is not flat and whose
  stabiliser is the constants.
-/

open Bundle MulOpposite
open scoped Manifold ContDiff
open Manifold (FlatTorus)

set_option maxSynthPendingDepth 3

noncomputable section

namespace ChernSimons.CircleTorus

attribute [local instance] torusAction

/-- The gauge transformations that fix a translate of the product connection fix it. -/
theorem isPullback_flatConnection_of_translate {a : torusBundle.Variation}
    {A : torusBundle.Connection} (hA : A.1 = flatConnection.1 + a.1) {φ : torusBundle.Gauge}
    (h : torusBundle.IsPullback φ A A) :
    torusBundle.IsPullback φ flatConnection flatConnection := by
  refine funext fun q => ContinuousLinearMap.ext fun u => ?_
  set u' := mfderiv torusBundle.IQ torusBundle.IQ φ.toDiffeomorph q u with hu'
  have hbase : (φ.toDiffeomorph q).1 = q.1 := φ.proj_apply q
  have hd : @Eq (EuclideanSpace ℝ (Fin 2))
      (u' : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)).1
      (u : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)).1 := by
    have hc := mfderiv_comp_apply_of_eq (g := (Prod.fst : FlatTorus 2 × Circle → FlatTorus 2))
      (f := φ.toDiffeomorph) q mdifferentiableAt_fst
      (φ.toDiffeomorph.contMDiff.mdifferentiableAt (by simp)) rfl u
    rw [show ((Prod.fst : FlatTorus 2 × Circle → FlatTorus 2) ∘ φ.toDiffeomorph) = Prod.fst from
      funext φ.proj_apply] at hc
    erw [mfderiv_fst, mfderiv_fst] at hc
    exact hc.symm
  have ha : @Eq (EuclideanSpace ℝ (Fin 1)) (a.1 (φ.toDiffeomorph q) u') (a.1 q u) := by
    refine PiLp.ext fun l => ?_
    rw [Subsingleton.elim l 0]
    refine ((scalarForm_spec a (φ.toDiffeomorph q) u').trans ?_).trans
      (scalarForm_spec a q u).symm
    rw [hbase, hd]
  have hq : A.1 q u = A.1 (φ.toDiffeomorph q) u' := congrArg (fun L => L u) (congrFun h q)
  rw [hA] at hq
  show flatConnection.1 q u = flatConnection.1 (φ.toDiffeomorph q) u'
  refine add_right_cancel (b := @id (GroupLieAlgebra (𝓡 1) Circle) (a.1 q u))
    (hq.trans ?_)
  exact congrArg (flatConnection.1 (φ.toDiffeomorph q) u' + ·) ha

/-- The gauge transformations that fix a translate of the product connection are constants. -/
theorem isLocallyConstantCentral_of_translate {a : torusBundle.Variation}
    {A : torusBundle.Connection} (hA : A.1 = flatConnection.1 + a.1) {φ : torusBundle.Gauge}
    (h : torusBundle.IsPullback φ A A) : torusBundle.IsLocallyConstantCentral φ := by
  refine isLocallyConstantCentral_of_isPullback (c := 0) ?_
  have h0 : shiftedConnection 0 = flatConnection :=
    Subtype.ext (by simp [shiftedConnection])
  rw [h0]
  exact isPullback_flatConnection_of_translate hA h

/-- The form `sin 2πx dy` on the bundle. -/
def waveVector (q : torusProduct.E) :
    TangentSpace ((𝓡 2).prod (𝓡 1)) q →L[ℝ] GroupLieAlgebra (𝓡 1) Circle :=
  UnitsTorus.wave q.1 • coordVector 1 q

/-- Adding `sin 2πx dy` gives a connection. -/
theorem isConnection_add_waveVector :
    torusProduct.IsConnection (𝓡 1) ((𝓡 2).prod (𝓡 1)) isSmooth_torusProduct
      (flatConnection.1 + waveVector) := by
  have hc := isConnection_add_coordVector 1
  refine ⟨?_, fun g p v => ?_, fun p η => ?_⟩
  · refine (ContMDiff.add (G := EuclideanSpace ℝ (Fin 1)) flatConnection.2.contMDiff
      (((UnitsTorus.contMDiff_wave.comp contMDiff_fst).comp (Bundle.contMDiff_proj _)).smul
        (hc.contMDiff.sub flatConnection.2.contMDiff))).congr fun v => ?_
    show @id (EuclideanSpace ℝ (Fin 1)) (flatConnection.1 v.1 v.2) + UnitsTorus.wave v.1.1 •
        @id (EuclideanSpace ℝ (Fin 1)) (coordVector 1 v.1 v.2) =
      @id (EuclideanSpace ℝ (Fin 1)) (flatConnection.1 v.1 v.2) + UnitsTorus.wave v.1.1 •
        ((@id (EuclideanSpace ℝ (Fin 1)) (flatConnection.1 v.1 v.2) +
          @id (EuclideanSpace ℝ (Fin 1)) (coordVector 1 v.1 v.2)) -
          @id (EuclideanSpace ℝ (Fin 1)) (flatConnection.1 v.1 v.2))
    rw [add_sub_cancel_left]
  · have e := hc.equivariant g p v
    simp only [Pi.add_apply, add_apply, map_add, flatConnection.2.equivariant,
      add_right_inj] at e
    show flatConnection.1 _ _ + UnitsTorus.wave p.1 • coordVector 1 _ _ =
      LieGroup.adjoint (𝓡 1) Circle g⁻¹
        (flatConnection.1 p v + UnitsTorus.wave p.1 • coordVector 1 p v)
    rw [flatConnection.2.equivariant, map_add, map_smul, e]
  · have e := hc.vertical p η
    have hf := flatConnection.2.vertical p η
    let ξ : TangentSpace ((𝓡 2).prod (𝓡 1)) p :=
      mfderiv (𝓡 1) ((𝓡 2).prod (𝓡 1)) (fun a : Circle => op a • p) 1 η
    have h1 : coordVector 1 p ξ = 0 :=
      add_left_cancel (e.trans (hf.symm.trans (add_zero _).symm))
    show flatConnection.1 p ξ + UnitsTorus.wave p.1 • coordVector 1 p ξ = η
    rw [h1, smul_zero, add_zero]
    exact hf

/-- The variation `sin 2πx dy`. -/
def waveVariation : torusBundle.Variation :=
  ⟨waveVector, by
    have h := AffineSubspace.vsub_mem_direction
      (s := torusBundle.bundle.connections (𝓡 1) torusBundle.IQ torusBundle.isSmooth)
      isConnection_add_waveVector flatConnection.2
    rwa [vsub_eq_sub, add_sub_cancel_left] at h⟩

/-- The translate by `sin 2πx dy` in the coordinate in which the derivative of the exponential is
one. -/
theorem levelCoord_waveTranslate (p w : EuclideanSpace ℝ (Fin 2) × ℝ) :
    CircleLevel.levelCoord ((flatConnection.1 + waveVector) (torusCover p)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) torusBundle.IQ torusCover p w)) =
      w.2 + CircleLevel.expSpeed⁻¹ * (Real.sin (2 * Real.pi * p.1 0) * w.1 1) := by
  set u := mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) torusBundle.IQ torusCover p w
  have h0 : CircleLevel.levelCoord (flatConnection.1 (torusCover p) u) = w.2 := by
    have h := levelCoord_shiftedConnection 0 p w
    rw [zero_mul, add_zero] at h
    rw [← h]
    congr 1
    simp [shiftedConnection, u]
  have h1 : coordVector 1 (torusCover p) u =
      (w.1 1 • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) : EuclideanSpace ℝ (Fin 1)) := by
    have hr := contMDiff_torusCover.mdifferentiableAt (x := p) (by simp)
    have h := mfderiv_comp_apply (g := (Prod.fst : FlatTorus 2 × Circle → FlatTorus 2))
      (f := torusCover) p mdifferentiableAt_fst hr w
    rw [show ((Prod.fst : FlatTorus 2 × Circle → FlatTorus 2) ∘ torusCover) =
      FlatTorus.proj ∘ Prod.fst from rfl] at h
    have hf : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) (𝓡 2)
        (FlatTorus.proj ∘ Prod.fst) p w = w.1 := by
      refine (mfderiv_comp_apply (g := FlatTorus.proj) (f := Prod.fst) p
        ((FlatTorus.contMDiff_proj 1 _).mdifferentiableAt one_ne_zero)
        differentiableAt_fst.mdifferentiableAt w).trans ?_
      rw [FlatTorus.mfderiv_proj, mfderiv_eq_fderiv, fderiv_fst]
      rfl
    rw [hf] at h
    exact congrArg (fun v : EuclideanSpace ℝ (Fin 2) =>
      v 1 • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) h.symm
  show CircleLevel.levelCoord (flatConnection.1 (torusCover p) u +
    UnitsTorus.wave (FlatTorus.proj p.1) • coordVector 1 (torusCover p) u) = _
  rw [map_add, h0, map_smul, h1, UnitsTorus.wave_proj, smul_eq_mul]
  show w.2 + Real.sin _ * (CircleLevel.expSpeed⁻¹ *
    (w.1 1 * (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0)) = _
  rw [PiLp.single_apply, if_pos rfl, mul_one]
  ring

/-- The derivative of the coefficient of `sin 2πx dy`. -/
theorem hasFDerivAt_waveCoeff (p : EuclideanSpace ℝ (Fin 2) × ℝ) (b a c : ℝ) :
    HasFDerivAt (fun p' : EuclideanSpace ℝ (Fin 2) × ℝ =>
        b + a * (Real.sin (2 * Real.pi * p'.1 0) * c))
      (a • c • Real.cos (2 * Real.pi * p.1 0) • (2 * Real.pi) •
        (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).comp
          (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ)) p := by
  have h0 : HasFDerivAt (fun p' : EuclideanSpace ℝ (Fin 2) × ℝ => p'.1 0)
      ((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ)) p :=
    ((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ)).hasFDerivAt
  exact (((h0.const_mul (2 * Real.pi)).sin.mul_const c).const_mul a).const_add b

/-- There is a connection that is not flat and is fixed by the constants alone. -/
theorem exists_curvedConnection :
    ∃ A : torusBundle.Connection,
      A.1 ∉ torusBundle.bundle.flatConnections (𝓡 1) torusBundle.IQ torusBundle.isSmooth ∧
        ∀ φ, torusBundle.IsPullback φ A A → torusBundle.IsLocallyConstantCentral φ := by
  refine ⟨⟨_, isConnection_add_waveVector⟩, fun hflat => ?_,
    fun φ => isLocallyConstantCentral_of_translate (a := waveVariation) rfl⟩
  let p : EuclideanSpace ℝ (Fin 2) × ℝ := 0
  let v : EuclideanSpace ℝ (Fin 2) × ℝ := (EuclideanSpace.single 0 1, 0)
  let w : EuclideanSpace ℝ (Fin 2) × ℝ := (EuclideanSpace.single 1 1, 0)
  have h := (LieGroup.curvatureForm_mfderiv (r := torusCover)
    isConnection_add_waveVector.contMDiff contMDiff_torusCover.contMDiffAt (p₀ := p) v w).symm.trans
    (hflat.2 _ _ _)
  rw [CircleLevel.lie_eq_zero, add_zero] at h
  have hval : ∀ u : EuclideanSpace ℝ (Fin 2) × ℝ,
      (fun p' => @id (EuclideanSpace ℝ (Fin 1)) ((flatConnection.1 + waveVector) (torusCover p')
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) torusBundle.IQ torusCover p' u))) =
      fun p' : EuclideanSpace ℝ (Fin 2) × ℝ => @id (EuclideanSpace ℝ (Fin 1))
        ((u.2 + CircleLevel.expSpeed⁻¹ * (Real.sin (2 * Real.pi * p'.1 0) * u.1 1)) •
          CircleLevel.expVector) :=
    fun u => funext fun p' => (CircleLevel.eq_levelCoord_smul _).trans
      (congrArg (fun a : ℝ => a • CircleLevel.expVector) (levelCoord_waveTranslate p' u))
  have hsin := fun u : EuclideanSpace ℝ (Fin 2) × ℝ =>
    hasFDerivAt_waveCoeff p u.2 CircleLevel.expSpeed⁻¹ (u.1 1)
  have hd : ∀ u u' : EuclideanSpace ℝ (Fin 2) × ℝ,
      fderiv ℝ (fun p' => @id (EuclideanSpace ℝ (Fin 1))
        ((flatConnection.1 + waveVector) (torusCover p')
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) torusBundle.IQ torusCover p' u))) p u' =
      (CircleLevel.expSpeed⁻¹ * (u.1 1 * (Real.cos (2 * Real.pi * p.1 0) *
        (2 * Real.pi * u'.1 0)))) • @id (EuclideanSpace ℝ (Fin 1)) CircleLevel.expVector :=
    fun u u' => (congrArg (fun F => fderiv ℝ F p u') (hval u)).trans
      (congrArg (fun L => L u')
        ((hsin u).smul_const (@id (EuclideanSpace ℝ (Fin 1)) CircleLevel.expVector)).fderiv)
  have h' := ((congrArg₂ (fun a b : EuclideanSpace ℝ (Fin 1) => a - b) (hd w v) (hd v w)).symm.trans
    h).trans (zero_smul ℝ (@id (EuclideanSpace ℝ (Fin 1)) CircleLevel.expVector)).symm
  have e : v.1 0 = 1 ∧ v.1 1 = 0 ∧ w.1 1 = 1 ∧ p.1 0 = 0 := by simp [p, v, w]
  obtain ⟨e1, e2, e3, e4⟩ := e
  dsimp only at h'
  rw [e1, e2, e3, e4, ← sub_smul] at h'
  have hne : @id (EuclideanSpace ℝ (Fin 1)) CircleLevel.expVector ≠ 0 := fun hz => by
    have := CircleLevel.levelCoord_expVector
    rw [show CircleLevel.expVector = 0 from hz, map_zero] at this
    exact zero_ne_one this
  have h2 := smul_left_injective ℝ hne h'
  simp [CircleLevel.expSpeed_ne_zero, Real.pi_ne_zero] at h2

end ChernSimons.CircleTorus

end
