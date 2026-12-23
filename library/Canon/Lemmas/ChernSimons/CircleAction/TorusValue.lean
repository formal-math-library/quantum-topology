/-
The Chern–Simons invariant of circle connections on the three-torus.
-/
import Canon.ChernSimons.Classical.Action
import Canon.Lemmas.ChernSimons.ActionVariation
import Canon.Lemmas.ChernSimons.CircleAction.TorusConnection
import Canon.Lemmas.ChernSimons.CircleLevel.TorusPeriod
import Canon.Lemmas.ChernSimons.SectionFormula
import Canon.Lemmas.ChernSimons.TorusVolume

/-!
# A circle connection on the three-torus with a non-zero invariant

For universal data of the circle at the level of the square of the winding cocycle the connection
of the rotating potential of amplitude `c` on the three-torus has the invariant `c² / (2π)`,
whatever the data. In particular the amplitude `√(π / 2)` gives a quarter.

## Main results

* `ChernSimons.CircleAction.form_eq_levelForm`: the form of such data.
* `ChernSimons.CircleAction.isClosedActionValue_torusConnection`: the invariant.
* `ChernSimons.CircleAction.isClosedActionValue_quarter`: the value a quarter.
-/

open Bundle MulOpposite Set Manifold
open scoped Manifold ContDiff Real
open ChernSimons.TrivialisedFields (product isSmooth_product)

set_option maxSynthPendingDepth 3

noncomputable section

namespace ChernSimons.CircleAction

attribute [local instance] PrincipalBundle.rightMulAction

/-- An invariant form of the circle is a multiple of the form of the level. -/
theorem exists_eq_smul_levelForm (pol : LieGroup.invariantForms (𝓡 1) Circle 2) :
    ∃ r : ℝ, pol = r • CircleLevel.levelForm := by
  refine ⟨pol.1 ![CircleLevel.expVector, CircleLevel.expVector] * (4 * π ^ 2),
    Subtype.ext (MultilinearMap.ext fun m => ?_)⟩
  have hm : m = ![m 0, m 1] := funext fun i => by fin_cases i <;> rfl
  have hp : pol.1 m = (CircleLevel.levelCoord (m 0) * CircleLevel.levelCoord (m 1)) *
      pol.1 ![CircleLevel.expVector, CircleLevel.expVector] := by
    have h := pol.1.map_smul_univ (fun i => CircleLevel.levelCoord (m i))
      ![CircleLevel.expVector, CircleLevel.expVector]
    rw [Fin.prod_univ_two, smul_eq_mul] at h
    refine Eq.trans (congrArg pol.1 (funext fun i => ?_)) h
    fin_cases i <;> exact CircleLevel.eq_levelCoord_smul _
  show pol.1 m = _ * CircleLevel.levelForm.1 m
  conv_rhs => rw [hm, CircleLevel.levelForm_apply]
  rw [hp]
  field_simp

/-- The form of universal data at the square of the winding cocycle is the form of the level. -/
theorem form_eq_levelForm (D : UniversalData (𝓡 1) Circle (MilnorJoin.proj Circle)
    (Submodule.Quotient.mk (CircleLevel.windingSquare MilnorJoin.isPrincipalBundle_proj))) :
    D.form = CircleLevel.levelForm := by
  obtain ⟨r, hr⟩ := exists_eq_smul_levelForm D.form
  rcases eq_or_ne r 1 with h1 | h1
  · rw [hr, h1, one_smul]
  · exact absurd (hr ▸ D.isFormOfLevel) (CircleLevel.not_isFormOfLevel_windingSquare_smul h1)

/-- The last three coordinates of four. -/
def spatial : (Fin 4 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj i.succ)

/-- The coordinates of the last three of four. -/
theorem spatial_apply (y : Fin 4 → ℝ) (i : Fin 3) : spatial y i = y i.succ := rfl

/-- The point of the cylinder over the torus with the given four coordinates. -/
def cylinderPoint (y : Fin 4 → ℝ) : ℝ × FlatTorus 3 := (y 0, FlatTorus.proj (spatial y))

/-- The coordinates of the cylinder are smooth. -/
theorem contMDiff_cylinderPoint :
    ContMDiff 𝓘(ℝ, Fin 4 → ℝ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ cylinderPoint :=
  (contDiff_apply ℝ ℝ (0 : Fin 4)).contMDiff.prodMk
    ((FlatTorus.contMDiff_proj ∞).comp spatial.contDiff.contMDiff)

/-- The differential of the coordinates of the cylinder. -/
theorem mfderiv_cylinderPoint (y e : Fin 4 → ℝ) :
    (mfderiv 𝓘(ℝ, Fin 4 → ℝ) (𝓘(ℝ, ℝ).prod (𝓡 3)) cylinderPoint y e :
      ℝ × EuclideanSpace ℝ (Fin 3)) =
      (e 0, spatial e) := by
  have h0 : MDifferentiableAt 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, ℝ) (fun y : Fin 4 → ℝ => y 0) y :=
    ((contDiff_apply ℝ ℝ (0 : Fin 4)).differentiable (n := ∞) (by simp) y).mdifferentiableAt
  have h1 : MDifferentiableAt (𝓡 3) (𝓡 3) FlatTorus.proj (spatial y) :=
    (FlatTorus.contMDiff_proj 1 _).mdifferentiableAt one_ne_zero
  have h2 : MDifferentiableAt 𝓘(ℝ, Fin 4 → ℝ) (𝓡 3) spatial y :=
    spatial.differentiableAt.mdifferentiableAt
  refine (DFunLike.congr_fun (mfderiv_prodMk (f := fun y : Fin 4 → ℝ => y 0)
    (g := FlatTorus.proj ∘ spatial) h0 (h1.comp y h2)) e).trans (Prod.ext ?_ ?_)
  · show mfderiv 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, ℝ) (fun y : Fin 4 → ℝ => y 0) y e = e 0
    rw [mfderiv_eq_fderiv]
    exact congrArg (fun L : (Fin 4 → ℝ) →L[ℝ] ℝ => L e)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).fderiv
  · show mfderiv 𝓘(ℝ, Fin 4 → ℝ) (𝓡 3) (FlatTorus.proj ∘ spatial) y e = spatial e
    rw [mfderiv_comp y h1 h2, FlatTorus.mfderiv_proj, mfderiv_eq_fderiv, spatial.fderiv]
    rfl

/-- The connection along the cylinder of the segment to the rotating potential. -/
def cylinderForm (c : ℝ) : CircleLevel.OneForm 4 := fun y =>
  (y 0 * c) • (Real.sin (2 * π * y 1) • ContinuousLinearMap.proj 2 +
    Real.cos (2 * π * y 1) • ContinuousLinearMap.proj 3)

/-- The derivative of the connection along the cylinder. -/
theorem fderiv_cylinderForm (c : ℝ) (y u w : Fin 4 → ℝ) :
    fderiv ℝ (cylinderForm c) y u w =
      c * u 0 * (Real.sin (2 * π * y 1) * w 2 + Real.cos (2 * π * y 1) * w 3) +
        y 0 * c * (2 * π * u 1) *
          (Real.cos (2 * π * y 1) * w 2 - Real.sin (2 * π * y 1) * w 3) := by
  have hi : ∀ i : Fin 4, HasFDerivAt (fun y : Fin 4 → ℝ => y i)
      (ContinuousLinearMap.proj i : (Fin 4 → ℝ) →L[ℝ] ℝ) y := fun i =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).hasFDerivAt
  have h : HasFDerivAt (cylinderForm c) _ y :=
    ((hi 0).mul_const c).smul
      (((((hi 1).const_mul (2 * π)).sin).smul_const
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 2)).add
        ((((hi 1).const_mul (2 * π)).cos).smul_const
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3)))
  rw [h.fderiv]
  simp
  ring

/-- The four-form of the curvature of the connection along the cylinder. -/
theorem pfaffian_cylinderForm (c : ℝ) (y : Fin 4 → ℝ) :
    CircleLevel.curl (cylinderForm c) y (Pi.single 0 1) (Pi.single 1 1) *
          CircleLevel.curl (cylinderForm c) y (Pi.single 2 1) (Pi.single 3 1) -
        CircleLevel.curl (cylinderForm c) y (Pi.single 0 1) (Pi.single 2 1) *
          CircleLevel.curl (cylinderForm c) y (Pi.single 1 1) (Pi.single 3 1) +
        CircleLevel.curl (cylinderForm c) y (Pi.single 0 1) (Pi.single 3 1) *
          CircleLevel.curl (cylinderForm c) y (Pi.single 1 1) (Pi.single 2 1) =
      2 * π * c ^ 2 * y 0 := by
  simp only [CircleLevel.curl, fderiv_cylinderForm]
  simp
  linear_combination (2 * π * c ^ 2 * y 0) * Real.sin_sq_add_cos_sq (2 * π * y 1)

variable {lam : AlgebraicTopology.singularCohomologyB ℤ (MilnorJoin.Base Circle) ℤ 4}
  (D : UniversalData (𝓡 1) Circle (MilnorJoin.proj Circle) lam)

variable {D} in
/-- A map that pulls the universal connection back to the segment from a connection that vanishes
on the section at one to the connection of a one-form gives the scaled one-form along the cylinder. -/
theorem connForm_cylinder {P : FlatTorus 3 → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {A₀ : ∀ p : (product Circle (FlatTorus 3)).E,
      TangentSpace ((𝓡 3).prod (𝓡 1)) p →L[ℝ] GroupLieAlgebra (𝓡 1) Circle}
    (h₀ : ∀ m v, A₀ (unitSection m) (mfderiv (𝓡 3) ((𝓡 3).prod (𝓡 1)) unitSection m v) = 0)
    {K : ℝ × (product Circle (FlatTorus 3)).E → D.bundle.E}
    (hK : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 1))) D.IP ∞ K)
    (hKA : ∀ q v, D.connection (K q) (mfderiv (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 1))) D.IP K q v) =
      LieGroup.universalConnectionSegment (𝒜 := ⊤) ⟨A₀, AffineSubspace.mem_top _ _ _⟩
        ⟨potentialConnection P, AffineSubspace.mem_top _ _ _⟩ q v) :
    CircleLevel.connForm (P := D.bundle) D.connection
        (fun y => K ((cylinderPoint y).1, unitSection (cylinderPoint y).2)) =
      fun y => y 0 • (P (FlatTorus.proj (spatial y))).comp spatial := by
  let S : ℝ × FlatTorus 3 → ℝ × (product Circle (FlatTorus 3)).E := fun q => (q.1, unitSection q.2)
  have hS : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 1))) ∞ S :=
    contMDiff_fst.prodMk (contMDiff_unitSection.comp contMDiff_snd)
  have hdS : ∀ q (v : ℝ × EuclideanSpace ℝ (Fin 3)),
      mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 1))) S q v =
      ((v.1, mfderiv (𝓡 3) ((𝓡 3).prod (𝓡 1)) unitSection q.2 v.2) :
        ℝ × ((EuclideanSpace ℝ (Fin 3)) × EuclideanSpace ℝ (Fin 1))) := fun q v => by
    show mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 1)))
      (fun r => (r.1, (unitSection ∘ Prod.snd) r)) q v = _
    rw [mfderiv_prodMk (contMDiff_fst.mdifferentiableAt (n := ∞) (by simp))
      ((contMDiff_unitSection.comp contMDiff_snd).mdifferentiableAt (by simp)), mfderiv_fst,
      mfderiv_comp q (contMDiff_unitSection.mdifferentiableAt (by simp))
        (contMDiff_snd.mdifferentiableAt (n := ∞) (by simp)), mfderiv_snd]
    rfl
  funext y
  refine ContinuousLinearMap.ext fun e => ?_
  show CircleLevel.levelCoord (D.connection (K (S (cylinderPoint y)))
    (mfderiv 𝓘(ℝ, Fin 4 → ℝ) D.IP (K ∘ S ∘ cylinderPoint) y e)) =
    y 0 * P (FlatTorus.proj (spatial y)) (spatial e)
  have hd : mfderiv 𝓘(ℝ, Fin 4 → ℝ) (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 1))) (S ∘ cylinderPoint) y e =
      ((e 0, mfderiv (𝓡 3) ((𝓡 3).prod (𝓡 1)) unitSection (cylinderPoint y).2 (spatial e)) :
        ℝ × ((EuclideanSpace ℝ (Fin 3)) × EuclideanSpace ℝ (Fin 1))) := by
    refine (mfderiv_comp_apply (g := S) y (hS.mdifferentiableAt (by simp))
      (contMDiff_cylinderPoint.mdifferentiableAt (by simp)) e).trans ?_
    refine (congrArg
      (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 1))) S (cylinderPoint y))
      (mfderiv_cylinderPoint y e)).trans ?_
    exact hdS _ _
  rw [mfderiv_comp_apply (g := K) y (hK.mdifferentiableAt (by simp))
    ((hS.comp contMDiff_cylinderPoint).mdifferentiableAt (by simp)) e, hd]
  refine (congrArg CircleLevel.levelCoord (hKA (S (cylinderPoint y)) _)).trans ?_
  show CircleLevel.levelCoord ((AffineMap.lineMap A₀ (potentialConnection P) (y 0) :
    ∀ p : (product Circle (FlatTorus 3)).E,
      TangentSpace ((𝓡 3).prod (𝓡 1)) p →L[ℝ] GroupLieAlgebra (𝓡 1) Circle)
        (unitSection (cylinderPoint y).2)
      (mfderiv (𝓡 3) ((𝓡 3).prod (𝓡 1)) unitSection (cylinderPoint y).2 (spatial e))) = _
  simp only [AffineMap.lineMap_apply_module, Pi.add_apply, Pi.smul_apply, add_apply, smul_apply]
  refine (congrArg CircleLevel.levelCoord (congrArg₂ (· + ·) (congrArg ((1 - y 0) • ·) (h₀ _ _))
    (congrArg (y 0 • ·) (potentialConnection_section P _ _)))).trans ?_
  rw [smul_zero, zero_add, map_smul, map_smul, CircleLevel.levelCoord_expVector]
  show y 0 • (P (FlatTorus.proj (spatial y)) (spatial e) • (1 : ℝ)) = _
  rw [smul_eq_mul, smul_eq_mul, mul_one]

/-- The scaled potential along the cylinder is the connection along the cylinder. -/
theorem smul_potential_spatial (c : ℝ) (y : Fin 4 → ℝ) :
    y 0 • (potential c (FlatTorus.proj (spatial y))).comp spatial = cylinderForm c y := by
  refine ContinuousLinearMap.ext fun e => ?_
  show y 0 * potential c (FlatTorus.proj (spatial y)) (spatial e) = _
  rw [potential_proj]
  simp only [spatial_apply, cylinderForm, smul_apply, add_apply, smul_eq_mul,
    ContinuousLinearMap.proj_apply]
  show y 0 * (c * (Real.sin (2 * π * y 1) * e 2 + Real.cos (2 * π * y 1) * e 3)) = _
  ring

variable {D} in
/-- The pullback of the Chern–Weil form by a map of bases at the frame of the cylinder over a
point of space is the Chern–Weil form at the derivatives of a lift. -/
theorem frame_value {φ : (Fin 4 → ℝ) → D.bundle.E} (hφ : ContMDiff 𝓘(ℝ, Fin 4 → ℝ) D.IP ∞ φ)
    {k : ℝ × FlatTorus 3 → D.B} (hk : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) D.IB ∞ k)
    (hkφ : k ∘ cylinderPoint = D.bundle.proj ∘ φ) (t : ℝ) (z : (EuclideanSpace ℝ (Fin 3))) :
    (show (ℝ × (EuclideanSpace ℝ (Fin 3))) [⋀^Fin 4]→L[ℝ] ℝ from
      Manifold.pullback (𝓘(ℝ, ℝ).prod (𝓡 3)) D.IB k D.chernWeilForm (t, FlatTorus.proj z))
        (Matrix.vecCons ((1, 0) : ℝ × (EuclideanSpace ℝ (Fin 3)))
          fun i => (0, (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis i)) =
      LieGroup.invariantForms.chernWeilForm (𝓡 1) D.IP D.form D.connection
        (φ (Fin.cons t fun i => z i)) (fun i : Fin 4 => mfderiv 𝓘(ℝ, Fin 4 → ℝ) D.IP φ
          (Fin.cons t fun i => z i) (Pi.single i 1)) := by
  have hpull : Manifold.pullback 𝓘(ℝ, Fin 4 → ℝ) (𝓘(ℝ, ℝ).prod (𝓡 3)) cylinderPoint
        (Manifold.pullback (𝓘(ℝ, ℝ).prod (𝓡 3)) D.IB k D.chernWeilForm) =
      Manifold.pullback 𝓘(ℝ, Fin 4 → ℝ) D.IP φ
        (LieGroup.invariantForms.chernWeilForm (𝓡 1) D.IP D.form D.connection) := by
    rw [← Manifold.pullback_comp (hk.mdifferentiable (by simp))
      (contMDiff_cylinderPoint.mdifferentiable (by simp)), hkφ,
      Manifold.pullback_comp (D.isSmooth.contMDiff_proj.mdifferentiable (by simp))
        (hφ.mdifferentiable (by simp)), D.pullback_chernWeilForm]
  let y : Fin 4 → ℝ := Fin.cons t fun i => z i
  have hy : cylinderPoint y = (t, FlatTorus.proj z) :=
    Prod.ext rfl (congrArg FlatTorus.proj (WithLp.ofLp_injective 2 (funext fun i => rfl)))
  have hd : ∀ j : Fin 4, (mfderiv 𝓘(ℝ, Fin 4 → ℝ) (𝓘(ℝ, ℝ).prod (𝓡 3)) cylinderPoint y
      (Pi.single j 1) : ℝ × EuclideanSpace ℝ (Fin 3)) =
    Matrix.vecCons ((1, 0) : ℝ × EuclideanSpace ℝ (Fin 3))
        (fun i => (0, (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis i)) j := by
    intro j
    refine (mfderiv_cylinderPoint y _).trans ?_
    refine Fin.cases ?_ (fun i => ?_) j
    · refine Prod.ext (by simp) (WithLp.ofLp_injective 2 (funext fun l => ?_))
      show (Pi.single (0 : Fin 4) (1 : ℝ) : Fin 4 → ℝ) l.succ = 0
      simp [Fin.succ_ne_zero]
    · refine Prod.ext ?_ (WithLp.ofLp_injective 2 (funext fun l => ?_))
      · show (Pi.single i.succ (1 : ℝ) : Fin 4 → ℝ) 0 = 0
        simp [(Fin.succ_ne_zero i).symm]
      · show (Pi.single i.succ (1 : ℝ) : Fin 4 → ℝ) l.succ = _
        simp [Pi.single_apply, Fin.succ_inj]
  have e := DFunLike.congr_fun (congrFun hpull y) fun j => Pi.single j (1 : ℝ)
  refine Eq.trans ?_ e
  exact (Manifold.form_apply_congr_point _ hy.symm _).trans
    (congrArg _ (funext fun j => (hd j).symm))

/-- The integral along the line of a four-form on the cylinder over the torus, at three vectors,
from its values at the frame. -/
theorem integral_frame_det
    {Ω : (p : ℝ × FlatTorus 3) → TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) p [⋀^Fin 4]→L[ℝ] ℝ}
    {m : FlatTorus 3} {h : ℝ → ℝ}
    (hframe : ∀ t, (show (ℝ × (EuclideanSpace ℝ (Fin 3))) [⋀^Fin 4]→L[ℝ] ℝ from Ω (t, m))
      (Matrix.vecCons ((1, 0) : ℝ × (EuclideanSpace ℝ (Fin 3)))
        fun i => (0, (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis i)) = h t)
    (v : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    (∫ t in (0 : ℝ)..1, (show (ℝ × (EuclideanSpace ℝ (Fin 3))) [⋀^Fin 4]→L[ℝ] ℝ from Ω (t, m))
        (Matrix.vecCons ((1, 0) : ℝ × (EuclideanSpace ℝ (Fin 3))) fun i => (0, v i))) =
      (∫ t in (0 : ℝ)..1, h t) * ThreeLattice.det v := by
  rw [← intervalIntegral.integral_mul_const]
  refine intervalIntegral.integral_congr fun t _ => ?_
  let J : (EuclideanSpace ℝ (Fin 3)) [⋀^Fin 3]→L[ℝ] ℝ := sliceContraction Ω t m
  have e := congrArg (fun g : (EuclideanSpace ℝ (Fin 3)) [⋀^Fin 3]→ₗ[ℝ] ℝ => g v)
    (AlternatingMap.eq_smul_basis_det (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      J.toAlternatingMap)
  refine ((sliceContraction_apply Ω t m v).symm.trans e).trans ?_
  show J (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis * ThreeLattice.det v = _
  rw [show J (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis = h t from
    (sliceContraction_apply Ω t m _).trans (hframe t)]

/-- **The invariant of the rotating potential.** For universal data of the circle with the form of
the level, the connection of amplitude `c` on the three-torus has the invariant `c² / (2π)`. -/
theorem isClosedActionValue_torusConnection (hD : D.form = CircleLevel.levelForm) (c : ℝ) :
    D.IsClosedActionValue (P := product Circle (FlatTorus 3)) (FlatTorus.orientation 3)
      (torusConnection c) ((c ^ 2 / (2 * π) : ℝ) : AddCircle (1 : ℝ)) := by
  have hP := isSmooth_product (𝓡 1) Circle (𝓡 3) (M := FlatTorus 3)
  have hA := isConnection_torusConnection c
  refine ⟨ModelWithCorners.Boundaryless.boundary_eq_empty, ?_, fun F x f hf hfF => ?_⟩
  · obtain ⟨F, hF⟩ := D.exists_connectionMap (𝓡 3)
      (show Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) ≤ 4 by simp) ((𝓡 3).prod (𝓡 1))
      (product Circle (FlatTorus 3)) hP (torusConnection c) hA
    obtain ⟨f, hf, hfF⟩ := hP.exists_baseMap D.isSmooth hF.1 hF.2.1
    exact ⟨⟨F, hF⟩, ⟨_, ThreeLattice.isFundamentalCycle_sweepCycle⟩, f, hf, hfF⟩
  have hx : chainBoundary 2 x.chain = 0 := x.chainBoundary_eq_zero
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) ≤ 3 := by simp
  obtain ⟨A₀, hA₀, h₀, F₀, hF₀⟩ :=
    D.exists_trivial_connectionMap hP (F.1 (unitSection 0)) contMDiff_unitSection fun _ => rfl
  obtain ⟨K, k, hK, hKg, hKA, hk, hkK⟩ := D.exists_segmentMap hdim hA₀ hA
  have hk0 := D.cochain_pushChain_eq hA₀ hdim
    ⟨_, D.slice_mem_connectionMaps hK hKg hKA 0 (B := A₀) fun p v => by simp⟩ F₀
    (f₀ := fun m => k (0, m)) (hk.comp (contMDiff_const.prodMk contMDiff_id))
    (f₁ := fun _ => D.bundle.proj (F.1 (unitSection 0))) contMDiff_const (fun p => hkK 0 p)
    (fun p => (hF₀ p).symm) hx
  rw [D.cochain_pushChain_const] at hk0
  have hk1 := D.cochain_pushChain_eq hA hdim
    ⟨_, D.slice_mem_connectionMaps hK hKg hKA 1 (B := torusConnection c) fun p v => by simp⟩ F
    (f₀ := fun m => k (1, m)) (hk.comp (contMDiff_const.prodMk contMDiff_id)) hf
    (fun p => hkK 1 p) hfF hx
  have h := D.cochain_ends_sub hk hx
  rw [← hk1, ← hk0, sub_zero] at h
  rw [h]
  congr 1
  rw [chainIntegral_crossOne_unitPath (β := ThreeLattice.volume (c ^ 2 / (2 * π)))
    (D.isSmoothForm.pullback hk) ?_ x.chain]
  · exact ThreeLattice.chainIntegral_volume (c ^ 2 / (2 * π)) x
  intro m v
  obtain ⟨z, rfl⟩ := FlatTorus.proj_surjective m
  let φ : (Fin 4 → ℝ) → D.bundle.E := fun y =>
    K ((cylinderPoint y).1, unitSection (cylinderPoint y).2)
  have hφ : ContMDiff 𝓘(ℝ, Fin 4 → ℝ) D.IP ∞ φ :=
    hK.comp ((contMDiff_fst.prodMk (contMDiff_unitSection.comp contMDiff_snd)).comp
      contMDiff_cylinderPoint)
  have hkφ : k ∘ cylinderPoint = D.bundle.proj ∘ φ := funext fun y =>
    hkK (cylinderPoint y).1 (unitSection (cylinderPoint y).2)
  have hframe : ∀ t : ℝ, (show (ℝ × (EuclideanSpace ℝ (Fin 3))) [⋀^Fin 4]→L[ℝ] ℝ from
      Manifold.pullback (𝓘(ℝ, ℝ).prod (𝓡 3)) D.IB k D.chernWeilForm (t, FlatTorus.proj z))
        (Matrix.vecCons ((1, 0) : ℝ × (EuclideanSpace ℝ (Fin 3)))
          fun i => (0, (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis i)) = c ^ 2 * t / π := by
    intro t
    rw [frame_value hφ hk hkφ t z, hD]
    refine (CircleLevel.chernWeilForm_lift D.isConnection hφ _).trans ?_
    rw [show CircleLevel.connForm (P := D.bundle) D.connection φ = cylinderForm c from
      (connForm_cylinder h₀ hK hKA).trans (funext (smul_potential_spatial c)),
      pfaffian_cylinderForm]
    show (1 / (4 * π ^ 2) * (2 * (2 * π * c ^ 2 * t)) = c ^ 2 * t / π)
    field_simp
    ring
  refine Eq.trans ?_ (integral_frame_det hframe v).symm
  show c ^ 2 / (2 * π) * ThreeLattice.det v = _
  rw [intervalIntegral.integral_div, intervalIntegral.integral_const_mul, integral_id]
  ring

/-- **A non-zero invariant.** For every universal data of the circle at the square of the winding
cocycle the connection of amplitude `√(π / 2)` has the invariant a quarter. -/
theorem isClosedActionValue_quarter
    (D : UniversalData (𝓡 1) Circle (MilnorJoin.proj Circle)
      (Submodule.Quotient.mk (CircleLevel.windingSquare MilnorJoin.isPrincipalBundle_proj))) :
    D.IsClosedActionValue (P := product Circle (FlatTorus 3)) (FlatTorus.orientation 3)
      (torusConnection (Real.sqrt (π / 2))) (((1 / 4 : ℝ)) : AddCircle (1 : ℝ)) := by
  have h := isClosedActionValue_torusConnection D (form_eq_levelForm D) (Real.sqrt (π / 2))
  rwa [Real.sq_sqrt (by positivity), show π / 2 / (2 * π) = (1 / 4 : ℝ) by field_simp; ring] at h

end ChernSimons.CircleAction

end
