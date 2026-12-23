/-
The scalar form of a connection along a lift of a simplex.
-/
import Canon.Geometry.Manifold.ChernSimons.Form
import Canon.Lemmas.ChernSimons.CircleLevel.ConeGauge
import Canon.Lemmas.ChernSimons.CircleLevel.Logarithm
import Canon.Lemmas.ChernSimons.CircleTorus
import Canon.Lemmas.Gauge.ChernWeilPullback
import Canon.Lemmas.Gauge.FormInChart
import Canon.Lemmas.Manifold.DifferentialForm.WedgeLeibniz
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.Manifold.TangentBundleModelSpaceMk
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# The connection along a lift

The invariant form of the level is `1 / (4π²)` times the square of the coordinate in which the
derivative of `exp` is `1`.  Along a lift of a map of a coordinate space a circle connection is a
real one-form, changed by the differential of a phase, and its Chern–Weil form is the square of
the exterior derivative.

## Main definitions

* `CircleLevel.levelCoord`, `CircleLevel.levelForm`, `CircleLevel.connForm`.

## Main results

* `CircleLevel.connForm_congr`, `CircleLevel.chernWeilForm_lift`.
-/

open Set Filter Manifold MulOpposite Bundle
open scoped ContDiff Topology Real

set_option maxSynthPendingDepth 3

noncomputable section

namespace CircleLevel

variable {k m : ℕ}

/-- The derivative of the exponential at the origin, in the Lie algebra. -/
def expVector : GroupLieAlgebra (𝓡 1) Circle :=
  mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp 0 (1 : ℝ)

/-- The coordinate of the derivative of the exponential. -/
def expSpeed : ℝ :=
  ChernSimons.CircleTorus.lieCoord expVector

/-- The speed of the exponential is not zero. -/
theorem expSpeed_ne_zero : expSpeed ≠ 0 := fun h => by
  refine mfderiv_circleExp_ne_zero (0 : ℝ) (ContinuousLinearMap.ext_ring (PiLp.ext fun l => ?_))
  rw [Subsingleton.elim l 0]
  exact h

/-- The coordinate in which the derivative of the exponential is one. -/
def levelCoord : GroupLieAlgebra (𝓡 1) Circle →L[ℝ] ℝ :=
  expSpeed⁻¹ • (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)

/-- The coordinate at the derivative of the exponential is one. -/
theorem levelCoord_expVector : levelCoord expVector = 1 :=
  inv_mul_cancel₀ expSpeed_ne_zero

/-- The Lie algebra is the line of the derivative of the exponential. -/
theorem eq_levelCoord_smul (z : GroupLieAlgebra (𝓡 1) Circle) :
    z = levelCoord z • expVector := by
  refine PiLp.ext (p := 2) (α := fun _ : Fin 1 => ℝ) fun l => ?_
  rw [Subsingleton.elim l 0]
  show (@id (EuclideanSpace ℝ (Fin 1)) z) 0 =
    expSpeed⁻¹ * (@id (EuclideanSpace ℝ (Fin 1)) z) 0 * expSpeed
  rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ expSpeed_ne_zero, one_mul]

/-- The invariant form of the level: the square of the coordinate over `4π²`. -/
def levelForm : LieGroup.invariantForms (𝓡 1) Circle 2 :=
  (1 / (4 * π ^ 2) / expSpeed ^ 2) • ChernSimons.CircleTorus.circleForm

/-- The values of the invariant form of the level. -/
theorem levelForm_apply (y z : GroupLieAlgebra (𝓡 1) Circle) :
    levelForm.1 ![y, z] = 1 / (4 * π ^ 2) * (levelCoord y * levelCoord z) := by
  show (1 / (4 * π ^ 2) / expSpeed ^ 2) * ((MultilinearMap.mkPiAlgebra ℝ (Fin 2) ℝ).compLinearMap
    fun _ => ChernSimons.CircleTorus.lieCoord) ![y, z] = _
  rw [MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply, Fin.prod_univ_two]
  show (1 / (4 * π ^ 2) / expSpeed ^ 2) *
      (@id (EuclideanSpace ℝ (Fin 1)) y 0 * @id (EuclideanSpace ℝ (Fin 1)) z 0) =
    1 / (4 * π ^ 2) * ((expSpeed⁻¹ * @id (EuclideanSpace ℝ (Fin 1)) y 0) *
      (expSpeed⁻¹ * @id (EuclideanSpace ℝ (Fin 1)) z 0))
  field_simp

/-- The bracket of the circle vanishes. -/
theorem lie_eq_zero (y z : GroupLieAlgebra (𝓡 1) Circle) : ⁅y, z⁆ = 0 := by
  rw [eq_levelCoord_smul y, eq_levelCoord_smul z, smul_lie, lie_smul, lie_self, smul_zero,
    smul_zero]

variable {X : Type} [TopologicalSpace X] {EX HX : Type} [NormedAddCommGroup EX] [NormedSpace ℝ EX]
  [TopologicalSpace HX] {IX : ModelWithCorners ℝ EX HX} [ChartedSpace HX X] [IsManifold IX ∞ X]
  {EP HP : Type} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} {P : PrincipalBundle.{0} Circle X} [ChartedSpace HP P.E]
  [IsManifold IP ∞ P.E] {hP : P.IsSmooth IX (𝓡 1) IP}
  {Θ : ∀ p : P.E, TangentSpace IP p →L[ℝ] GroupLieAlgebra (𝓡 1) Circle}

variable (Θ) in
/-- The connection along a map to the total space, as a real one-form. -/
def connForm (s : (Fin k → ℝ) → P.E) : OneForm k := fun x =>
  (levelCoord.comp ((Θ (s x)).comp (mfderiv 𝓘(ℝ, Fin k → ℝ) IP s x)) : (Fin k → ℝ) →L[ℝ] ℝ)

/-- The connection along a smooth map is a smooth one-form. -/
theorem contDiff_connForm (hΘ : P.IsConnection (𝓡 1) IP hP Θ) {s : (Fin k → ℝ) → P.E}
    (hs : ContMDiff 𝓘(ℝ, Fin k → ℝ) IP ∞ s) : ContDiff ℝ ∞ (connForm Θ s) := by
  refine contDiff_clm_apply_iff.2 fun e => ?_
  have hsec : ContMDiff 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, Fin k → ℝ).tangent ∞
      fun z : Fin k → ℝ => (⟨z, e⟩ : TangentBundle 𝓘(ℝ, Fin k → ℝ) (Fin k → ℝ)) :=
    contMDiffOn_univ.1 (Manifold.contMDiffOn_tangentBundle_modelSpace_mk_iff.2
      ⟨contMDiffOn_id, contMDiffOn_const⟩)
  have hT := (hs.contMDiff_tangentMap (m := ∞) le_rfl).comp hsec
  exact ((levelCoord : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contMDiff.comp
    (hΘ.contMDiff.comp hT)).contDiff

omit [IsManifold IP ∞ P.E] in
/-- The connection along a composite with an affine map. -/
theorem connForm_comp_affMap {s : (Fin k → ℝ) → P.E}
    (hs : ContMDiff 𝓘(ℝ, Fin k → ℝ) IP ∞ s) (f : Fin (m + 1) → Fin (k + 1)) :
    connForm Θ (s ∘ affMap f) = pullForm f (connForm Θ s) := by
  funext x
  refine ContinuousLinearMap.ext fun v => ?_
  have h : mfderiv 𝓘(ℝ, Fin m → ℝ) IP (s ∘ affMap f) x v =
      mfderiv 𝓘(ℝ, Fin k → ℝ) IP s (affMap f x) (affLin f v) := by
    refine (mfderiv_comp_apply x (hs.mdifferentiableAt (by simp))
      (hasFDerivAt_affMap f x).differentiableAt.mdifferentiableAt v).trans ?_
    refine congrArg (mfderiv 𝓘(ℝ, Fin k → ℝ) IP s (affMap f x)) ?_
    rw [mfderiv_eq_fderiv, (hasFDerivAt_affMap f x).fderiv]
    rfl
  exact congrArg (fun w => levelCoord (Θ (s (affMap f x)) w)) h

/-- The connection on the velocity of an orbit of the exponential. -/
theorem levelCoord_connection_orbit (hΘ : P.IsConnection (𝓡 1) IP hP Θ) (p : P.E) (r b : ℝ) :
    levelCoord (Θ (op (Circle.exp r) • p)
      (mfderiv 𝓘(ℝ, ℝ) IP (fun r' : ℝ => op (Circle.exp r') • p) r b)) = b := by
  set q : P.E := op (Circle.exp r) • p
  have hfun : (fun r' : ℝ => op (Circle.exp r') • p) =
      (fun a : Circle => op a • q) ∘ fun r' => Circle.exp (r' - r) := by
    funext r'
    show _ = op (Circle.exp (r' - r)) • op (Circle.exp r) • p
    rw [smul_smul, ← op_mul, ← Circle.exp_add, add_sub_cancel]
  have hinner : mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (fun r' : ℝ => Circle.exp (r' - r)) r b =
      b • expVector := by
    have hd : HasFDerivAt (fun r' : ℝ => r' - r) (ContinuousLinearMap.id ℝ ℝ) r :=
      (hasFDerivAt_id r).sub_const r
    refine (mfderiv_comp_apply_of_eq (f := fun r' : ℝ => r' - r) (g := Circle.exp) (y := (0 : ℝ)) r
      ((contMDiff_circleExp (m := 1)).mdifferentiableAt one_ne_zero)
      hd.differentiableAt.mdifferentiableAt (sub_self r) b).trans ?_
    have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun r' : ℝ => r' - r) r b = b := by
      rw [mfderiv_eq_fderiv, hd.fderiv]
      rfl
    rw [h1]
    refine Eq.trans ?_ ((mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp 0).map_smul b (1 : ℝ))
    exact congrArg _ (mul_one b).symm
  have ho : MDifferentiableAt (𝓡 1) IP (fun a : Circle => op a • q) 1 :=
    (hP.contMDiff_smul.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp)
  have he : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) (fun r' : ℝ => Circle.exp (r' - r)) r :=
    (contMDiff_circleExp.comp (contDiff_id.sub contDiff_const :
      ContDiff ℝ ∞ fun r' : ℝ => r' - r).contMDiff).mdifferentiableAt (by simp)
  rw [hfun]
  have hc := (mfderiv_comp_apply_of_eq (f := fun r' : ℝ => Circle.exp (r' - r))
    (g := fun a : Circle => op a • q) r ho he (by simp) b).trans
      (congrArg (mfderiv (𝓡 1) IP (fun a : Circle => op a • q) 1) hinner)
  refine (congrArg levelCoord ((congrArg (Θ q) hc).trans (hΘ.vertical q (b • expVector)))).trans ?_
  rw [map_smul, levelCoord_expVector, smul_eq_mul, mul_one]

/-- A phase changes the connection along a map by its differential. -/
theorem connForm_congr (hΘ : P.IsConnection (𝓡 1) IP hP Θ) {s s' : (Fin k → ℝ) → P.E}
    {θ : (Fin k → ℝ) → ℝ} {x : Fin k → ℝ} (hs : MDifferentiableAt 𝓘(ℝ, Fin k → ℝ) IP s x)
    (hθ : DifferentiableAt ℝ θ x)
    (he : s' =ᶠ[𝓝 x] fun y => op (Circle.exp (θ y)) • s y) :
    connForm Θ s' x = connForm Θ s x + fderiv ℝ θ x := by
  set Ψ : P.E × ℝ → P.E := fun z => op (Circle.exp z.2) • z.1
  have hΨ : ContMDiff (IP.prod 𝓘(ℝ, ℝ)) IP ∞ Ψ :=
    hP.contMDiff_smul.comp (contMDiff_fst.prodMk (contMDiff_circleExp.comp contMDiff_snd))
  refine ContinuousLinearMap.ext fun v => ?_
  have h1 : mfderiv 𝓘(ℝ, Fin k → ℝ) IP s' x v =
      mfderiv IP IP (fun z => Ψ (z, θ x)) (s x) (mfderiv 𝓘(ℝ, Fin k → ℝ) IP s x v) +
        mfderiv 𝓘(ℝ, ℝ) IP (fun r => Ψ (s x, r)) (θ x) (fderiv ℝ θ x v) := by
    refine (congrArg (fun T : (Fin k → ℝ) →L[ℝ] EP => T v) he.mfderiv_eq).trans ?_
    refine (mfderiv_comp_apply (g := Ψ) (f := fun y => (s y, θ y)) x
      (hΨ.mdifferentiableAt (by simp)) (hs.prodMk hθ.mdifferentiableAt) v).trans ?_
    refine (mfderiv_prod_eq_add_apply (hΨ.mdifferentiableAt (by simp))).trans ?_
    have hp : mfderiv 𝓘(ℝ, Fin k → ℝ) (IP.prod 𝓘(ℝ, ℝ)) (fun y => (s y, θ y)) x v =
        (mfderiv 𝓘(ℝ, Fin k → ℝ) IP s x v, fderiv ℝ θ x v) := by
      rw [mfderiv_prodMk hs hθ.mdifferentiableAt, mfderiv_eq_fderiv]
      rfl
    rw [hp]
  have hpt : s' x = op (Circle.exp (θ x)) • s x := he.self_of_nhds
  show levelCoord (Θ (s' x) (mfderiv 𝓘(ℝ, Fin k → ℝ) IP s' x v)) =
    levelCoord (Θ (s x) (mfderiv 𝓘(ℝ, Fin k → ℝ) IP s x v)) + fderiv ℝ θ x v
  rw [h1]
  have hcast : ∀ (p p' : P.E), p = p' → ∀ w : EP, (Θ p) w = (Θ p') w := by
    rintro p _ rfl w
    rfl
  refine (congrArg levelCoord (hcast _ _ hpt _)).trans ?_
  erw [map_add, map_add]
  refine congrArg₂ (· + ·) (congrArg levelCoord ?_)
    (levelCoord_connection_orbit hΘ (s x) (θ x) _)
  have h := hΘ.equivariant (Circle.exp (θ x)) (s x) (mfderiv 𝓘(ℝ, Fin k → ℝ) IP s x v)
  rw [ChernSimons.CircleTorus.adjoint_circle] at h
  exact h

/-- The alternation of a product of two antisymmetric pairs over four indices. -/
theorem sum_sign_perm_four (G : Fin 4 → Fin 4 → ℝ) (hG : ∀ i j, G j i = -G i j) :
    ∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℝ) * (G (σ 0) (σ 1) * G (σ 2) (σ 3)) =
      8 * (G 0 1 * G 2 3 - G 0 2 * G 1 3 + G 0 3 * G 1 2) := by
  let key : Equiv.Perm (Fin 4) → ℤ × Fin 4 × Fin 4 × Fin 4 × Fin 4 := fun σ =>
    ((Equiv.Perm.sign σ : ℤ), σ 0, σ 1, σ 2, σ 3)
  let F : ℤ × Fin 4 × Fin 4 × Fin 4 × Fin 4 → ℝ := fun e =>
    (e.1 : ℝ) * (G e.2.1 e.2.2.1 * G e.2.2.2.1 e.2.2.2.2)
  have h : (Finset.univ : Finset (Equiv.Perm (Fin 4))).val.map key =
      (([(1, 0, 1, 2, 3), (-1, 0, 1, 3, 2), (-1, 0, 2, 1, 3), (1, 0, 2, 3, 1),
      (1, 0, 3, 1, 2), (-1, 0, 3, 2, 1), (-1, 1, 0, 2, 3), (1, 1, 0, 3, 2),
      (1, 1, 2, 0, 3), (-1, 1, 2, 3, 0), (-1, 1, 3, 0, 2), (1, 1, 3, 2, 0),
      (1, 2, 0, 1, 3), (-1, 2, 0, 3, 1), (-1, 2, 1, 0, 3), (1, 2, 1, 3, 0),
      (1, 2, 3, 0, 1), (-1, 2, 3, 1, 0), (-1, 3, 0, 1, 2), (1, 3, 0, 2, 1),
      (1, 3, 1, 0, 2), (-1, 3, 1, 2, 0), (-1, 3, 2, 0, 1), (1, 3, 2, 1, 0)] :
      List (ℤ × Fin 4 × Fin 4 × Fin 4 × Fin 4)) : Multiset (ℤ × Fin 4 × Fin 4 × Fin 4 × Fin 4))
          := by
    decide +kernel
  show (Finset.univ.val.map (F ∘ key)).sum = _
  rw [← Multiset.map_map, h, Multiset.map_coe, Multiset.sum_coe]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, F]
  rw [hG 0 1, hG 0 2, hG 0 3, hG 1 2, hG 1 3, hG 2 3]
  push_cast
  ring

/-- **The Chern–Weil form of the level along a lift** of a four-dimensional map. -/
theorem chernWeilForm_lift (hΘ : P.IsConnection (𝓡 1) IP hP Θ) {s : (Fin 4 → ℝ) → P.E}
    (hs : ContMDiff 𝓘(ℝ, Fin 4 → ℝ) IP ∞ s) (x : Fin 4 → ℝ) :
    LieGroup.invariantForms.chernWeilForm (𝓡 1) IP levelForm Θ (s x)
        (fun i : Fin 4 => mfderiv 𝓘(ℝ, Fin 4 → ℝ) IP s x (Pi.single i 1)) =
      1 / (4 * π ^ 2) * (2 *
        (curl (connForm Θ s) x (Pi.single 0 1) (Pi.single 1 1) *
            curl (connForm Θ s) x (Pi.single 2 1) (Pi.single 3 1) -
          curl (connForm Θ s) x (Pi.single 0 1) (Pi.single 2 1) *
            curl (connForm Θ s) x (Pi.single 1 1) (Pi.single 3 1) +
          curl (connForm Θ s) x (Pi.single 0 1) (Pi.single 3 1) *
            curl (connForm Θ s) x (Pi.single 1 1) (Pi.single 2 1))) := by
  set Θ' : ∀ y : Fin 4 → ℝ,
      TangentSpace 𝓘(ℝ, Fin 4 → ℝ) y →L[ℝ] GroupLieAlgebra (𝓡 1) Circle :=
    fun y => (Θ (s y)).comp (mfderiv 𝓘(ℝ, Fin 4 → ℝ) IP s y)
  have hn := congrFun (LieGroup.chernWeilForm_comp_mfderiv hs levelForm (Θ := Θ)
    (fun p => LieGroup.differentiableWithinAt_formInChart hΘ.contMDiff p)) x
  have hv := congrArg (fun η : (Fin 4 → ℝ) [⋀^Fin 4]→L[ℝ] ℝ => η fun i => Pi.single i 1) hn
  refine hv.symm.trans ?_
  -- the curvature on the model space
  set a : OneForm 4 := connForm Θ s
  let b : (Fin 4 → ℝ) → (Fin 4 → ℝ) [⋀^Fin 1]→L[ℝ] EuclideanSpace ℝ (Fin 1) := fun y =>
    ContinuousAlternatingMap.ofSubsingleton ℝ (Fin 4 → ℝ) (EuclideanSpace ℝ (Fin 1)) (0 : Fin 1)
      ((a y).smulRight (@id (EuclideanSpace ℝ (Fin 1)) expVector))
  have hchart : LieGroup.formInChart (𝓡 1) 𝓘(ℝ, Fin 4 → ℝ) Θ' x = b := by
    funext y
    refine ContinuousAlternatingMap.ext fun v => ?_
    simp only [LieGroup.formInChart, b, ContinuousAlternatingMap.ofSubsingleton_apply_apply,
      modelWithCornersSelf_coe, range_id, mfderivWithin_univ]
    have key : ∀ c : (Fin 4 → ℝ) → Fin 4 → ℝ, c = id →
        ((Θ' (c y) : (Fin 4 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 1)) ∘L
          (mfderiv 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) c y : (Fin 4 → ℝ) →L[ℝ] Fin 4 → ℝ)) (v 0) =
          (Θ' y : (Fin 4 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 1)) (v 0) := by
      rintro c rfl
      rw [mfderiv_id]
      rfl
    exact (key _ (by funext z; simp [chartAt_self_eq])).trans (eq_levelCoord_smul (Θ' y (v 0)))
  have ha : ContDiff ℝ ∞ a := contDiff_connForm hΘ hs
  have hd : ∀ u v : Fin 4 → ℝ,
      levelCoord (extDerivWithin (LieGroup.formInChart (𝓡 1) 𝓘(ℝ, Fin 4 → ℝ) Θ' x)
        (range 𝓘(ℝ, Fin 4 → ℝ)) (extChartAt 𝓘(ℝ, Fin 4 → ℝ) x x) ![u, v]) = curl a x u v := by
    intro u v
    rw [hchart]
    simp only [modelWithCornersSelf_coe, range_id, extChartAt_model_space_eq_id,
      PartialEquiv.refl_coe, id_eq]
    rw [Manifold.extDerivWithin_apply_pair, fderivWithin_univ]
    have hb : ∀ u v : Fin 4 → ℝ, (fderiv ℝ b x u) ![v] =
        fderiv ℝ a x u v • (@id (EuclideanSpace ℝ (Fin 1)) expVector) := fun u v => by
      have hev : (fun y => b y ![v]) =
          fun y => a y v • (@id (EuclideanSpace ℝ (Fin 1)) expVector) := rfl
      have hbd : ContDiff ℝ ∞ b :=
        ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := Fin 4 → ℝ)
          (F := EuclideanSpace ℝ (Fin 1)) (0 : Fin 1)).toContinuousLinearEquiv.contDiff).comp
              (ha.smulRight contDiff_const)
      have h1 : fderiv ℝ (fun y => b y ![v]) x u = fderiv ℝ b x u ![v] := by
        rw [show (fun y => b y ![v]) =
          (ContinuousAlternatingMap.apply ℝ (Fin 4 → ℝ) (EuclideanSpace ℝ (Fin 1)) ![v]) ∘
              b from rfl,
          ((ContinuousAlternatingMap.apply ℝ (Fin 4 → ℝ) (EuclideanSpace ℝ (Fin 1))
            ![v]).hasFDerivAt.comp x (hbd.differentiable (by simp) x).hasFDerivAt).fderiv]
        rfl
      rw [← h1, hev, fderiv_smul_const ((ha.clm_apply contDiff_const).differentiable (by simp) x),
        fderiv_clm_apply (ha.differentiable (by simp) x) (differentiableAt_const v)]
      simp
    rw [hb, hb, ← sub_smul]
    erw [map_smul, levelCoord_expVector]
    simp [curl]
  -- the alternation
  show (2 ^ 2 : ℝ)⁻¹ • MultilinearMap.alternatization
      (LieGroup.chernWeilProduct (𝓡 1) 𝓘(ℝ, Fin 4 → ℝ) levelForm Θ' x).1
        (fun i : Fin 4 => Pi.single i (1 : ℝ)) = _
  refine (congrArg ((2 ^ 2 : ℝ)⁻¹ • ·) (MultilinearMap.alternatization_apply _ _)).trans ?_
  have hterm : ∀ w : Fin 4 → Fin 4 → ℝ,
      (LieGroup.chernWeilProduct (𝓡 1) 𝓘(ℝ, Fin 4 → ℝ) levelForm Θ' x).1 w =
        1 / (4 * π ^ 2) * (curl a x (w 0) (w 1) * curl a x (w 2) (w 3)) := by
    intro w
    show levelForm.1 _ = _
    let T : Fin 2 → GroupLieAlgebra (𝓡 1) Circle :=
      ![@id (GroupLieAlgebra (𝓡 1) Circle)
          (extDerivWithin (LieGroup.formInChart (𝓡 1) 𝓘(ℝ, Fin 4 → ℝ) Θ' x)
            (range 𝓘(ℝ, Fin 4 → ℝ)) (extChartAt 𝓘(ℝ, Fin 4 → ℝ) x x) ![w 0, w 1]) + 0,
        @id (GroupLieAlgebra (𝓡 1) Circle)
          (extDerivWithin (LieGroup.formInChart (𝓡 1) 𝓘(ℝ, Fin 4 → ℝ) Θ' x)
            (range 𝓘(ℝ, Fin 4 → ℝ)) (extChartAt 𝓘(ℝ, Fin 4 → ℝ) x x) ![w 2, w 3]) + 0]
    refine Eq.trans (congrArg levelForm.1 (?_ : _ = T)) ?_
    · funext i
      fin_cases i
      · refine (add_apply _ _ _).trans ?_
        refine congrArg₂ (· + ·) ?_ (lie_eq_zero _ _)
        refine congrArg (fun t => extDerivWithin (LieGroup.formInChart (𝓡 1) 𝓘(ℝ, Fin 4 → ℝ) Θ' x)
          (range 𝓘(ℝ, Fin 4 → ℝ)) (extChartAt 𝓘(ℝ, Fin 4 → ℝ) x x) t) (funext fun j => ?_)
        fin_cases j <;> rfl
      · refine (add_apply _ _ _).trans ?_
        refine congrArg₂ (· + ·) ?_ (lie_eq_zero _ _)
        refine congrArg (fun t => extDerivWithin (LieGroup.formInChart (𝓡 1) 𝓘(ℝ, Fin 4 → ℝ) Θ' x)
          (range 𝓘(ℝ, Fin 4 → ℝ)) (extChartAt 𝓘(ℝ, Fin 4 → ℝ) x x) t) (funext fun j => ?_)
        fin_cases j <;> rfl
    · rw [levelForm_apply, map_add, map_add, map_zero, add_zero, add_zero]
      erw [hd, hd]
  refine (congrArg ((2 ^ 2 : ℝ)⁻¹ • ·) (Finset.sum_congr rfl fun σ _ =>
    congrArg (Equiv.Perm.sign σ • ·) (hterm fun i => Pi.single (σ i) 1))).trans ?_
  have hperm := sum_sign_perm_four (fun i j => curl a x (Pi.single i 1) (Pi.single j 1))
    fun i j => by simp only [curl]; ring
  have hsum : ∑ σ : Equiv.Perm (Fin 4), Equiv.Perm.sign σ •
      (1 / (4 * π ^ 2) * (curl a x (Pi.single (σ 0) 1) (Pi.single (σ 1) 1) *
        curl a x (Pi.single (σ 2) 1) (Pi.single (σ 3) 1))) =
      1 / (4 * π ^ 2) * ∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        (curl a x (Pi.single (σ 0) 1) (Pi.single (σ 1) 1) *
          curl a x (Pi.single (σ 2) 1) (Pi.single (σ 3) 1)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul]
    ring
  rw [smul_eq_mul]
  erw [hsum, hperm]
  ring

end CircleLevel
