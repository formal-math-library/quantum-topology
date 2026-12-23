import Canon.Topology.VectorBundle.Clutching
import Canon.Topology.VectorBundle.Clutching.Sanity

open Bundle Topology Matrix

local notation "𝔼" n:max => EuclideanSpace ℝ (Fin n)
local notation "𝕊" n:max => Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) (1 : ℝ)

noncomputable section

namespace HT.Witnesses.Topology.VectorBundle.Clutching

section Core

variable {R B F ι : Type*} [NontriviallyNormedField R] [NormedAddCommGroup F] [NormedSpace R F]
  [TopologicalSpace B]

/-- A fibrewise linear map between two bundles built from cores with the same base sets is
continuous on total spaces once its local forms in every chart are continuous. -/
theorem continuous_coreMap (Z₁ Z₂ : VectorBundleCore R B F ι) (M : B → F →L[R] F)
    (hbase : ∀ i, Z₁.baseSet i = Z₂.baseSet i)
    (h : ∀ i, ContinuousOn (fun x => Z₂.coordChange (Z₂.indexAt x) i x ∘L M x ∘L
      Z₁.coordChange i (Z₁.indexAt x) x) (Z₁.baseSet i)) :
    Continuous fun p : TotalSpace F Z₁.Fiber =>
      TotalSpace.mk' F (E := Z₂.Fiber) p.proj (M p.proj p.snd) := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  have hp : p.proj ∈ Z₁.baseSet (Z₁.indexAt p.proj) := Z₁.mem_baseSet_at p.proj
  refine (Z₁.localTriv (Z₁.indexAt p.proj)).continuousAt_of_comp_right hp ?_
  refine (Z₂.localTriv (Z₁.indexAt p.proj)).continuousAt_of_comp_left
    continuous_fst.continuousAt ?_ ?_
  · show p.proj ∈ Z₂.baseSet _
    rw [← hbase]; exact hp
  · have hL := (h (Z₁.indexAt p.proj)).continuousAt ((Z₁.isOpen_baseSet _).mem_nhds hp)
    exact continuous_fst.continuousAt.prodMk
      ((hL.comp_of_eq continuous_fst.continuousAt rfl).clm_apply continuous_snd.continuousAt)

end Core

section Sphere

variable {𝕜 : Type*} [RCLike 𝕜] {k n : ℕ}

/-- The first `k + 1` coordinates `x'` of `x ∈ S^{k+1}`. -/
def sphereProj (x : 𝕊 (k + 1)) : 𝔼 (k + 1) :=
  WithLp.toLp 2 fun i => (x : 𝔼 (k + 2)) (Fin.castSucc i)

theorem continuous_sphereProj : Continuous (sphereProj (k := k)) := by
  unfold sphereProj; fun_prop

theorem continuous_sphereHeight : Continuous (sphereHeight (k := k)) := by
  unfold sphereHeight; fun_prop

/-- Off the poles `x' ≠ 0`. -/
theorem sphereProj_ne_zero (x : 𝕊 (k + 1)) (h1 : -1 < sphereHeight x) (h2 : sphereHeight x < 1) :
    sphereProj x ≠ 0 := by
  intro h0
  have hx : ‖(x : 𝔼 (k + 2))‖ ^ 2 = 1 := by simp only [norm_eq_of_mem_sphere x, one_pow]
  have h0' : ∀ i : Fin (k + 1), (x : 𝔼 (k + 2)) (Fin.castSucc i) = 0 := fun i => by
    have h0 : (WithLp.toLp 2 fun i => (x : 𝔼 (k + 2)) (Fin.castSucc i) : 𝔼 (k + 1)) = 0 := h0
    simpa only [PiLp.zero_apply] using congrArg (fun y : 𝔼 (k + 1) => y i) h0
  simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc, h0'] at hx
  simp only [sphereHeight] at h1 h2
  norm_num at hx
  rcases hx with hx | hx <;> linarith

/-- The retraction onto the equator is continuous off the poles. -/
theorem continuousAt_equatorRetraction (x : 𝕊 (k + 1)) (hx : sphereProj x ≠ 0) :
    ContinuousAt (equatorRetraction (k := k)) x := by
  have hU : IsOpen {x : 𝕊 (k + 1) | sphereProj x ≠ 0} :=
    isOpen_ne_fun continuous_sphereProj continuous_const
  have hr : ContinuousOn (equatorRetraction (k := k)) {x | sphereProj x ≠ 0} := by
    refine IsInducing.subtypeVal.continuousOn_iff.2 (ContinuousOn.congr
      ((continuous_sphereProj.norm.continuousOn.inv₀ fun x hx => norm_ne_zero_iff.2 hx).smul
        continuous_sphereProj.continuousOn) fun x hx => ?_)
    have hx' : (WithLp.toLp 2 fun i => (x : 𝔼 (k + 2)) (Fin.castSucc i) : 𝔼 (k + 1)) ≠ 0 := hx
    simp only [Function.comp_apply, equatorRetraction, hx', ↓reduceDIte, Pi.smul_apply',
      Pi.inv_apply, sphereProj]
  exact hr.continuousAt (hU.mem_nhds hx)

/-- Matrices act continuously on `𝕜ⁿ`. -/
theorem continuous_toEuclideanCLM :
    Continuous fun A : Matrix (Fin n) (Fin n) 𝕜 => toEuclideanCLM (n := Fin n) (𝕜 := 𝕜) A :=
  LinearMap.continuous_of_finiteDimensional
    { toFun A := toEuclideanCLM (n := Fin n) (𝕜 := 𝕜) A
      map_add' := map_add _
      map_smul' := map_smul _ }

/-- `T(A⁻¹) T(A) = 1` for `A ∈ GLₙ(𝕜)`. -/
theorem toEuclideanCLM_inv_mul (A : GL (Fin n) 𝕜) :
    toEuclideanCLM (n := Fin n) (𝕜 := 𝕜) ↑A⁻¹ ∘L toEuclideanCLM (n := Fin n) (𝕜 := 𝕜) ↑A = 1 := by
  rw [← ContinuousLinearMap.mul_def, ← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
    map_one]

/-- The fibre map over `x` of the isomorphism `E_f ≅ E_g`: `A(x)` in `D₊`-coordinates over
`height ≥ 0`, the identity in `D₋`-coordinates over `height < 0`. -/
def isoCLM (A : 𝕊 (k + 1) → GL (Fin n) 𝕜) (x : 𝕊 (k + 1)) :
    EuclideanSpace 𝕜 (Fin n) →L[𝕜] EuclideanSpace 𝕜 (Fin n) :=
  if 0 ≤ sphereHeight x then toEuclideanCLM (n := Fin n) (𝕜 := 𝕜) (A x : Matrix _ _ 𝕜) else 1

theorem isoCLM_inv_apply (A : 𝕊 (k + 1) → GL (Fin n) 𝕜) (x : 𝕊 (k + 1))
    (v : EuclideanSpace 𝕜 (Fin n)) : isoCLM (fun y => (A y)⁻¹) x (isoCLM A x v) = v := by
  unfold isoCLM
  split_ifs
  · exact congrArg (fun T : EuclideanSpace 𝕜 (Fin n) →L[𝕜] EuclideanSpace 𝕜 (Fin n) => T v)
      (toEuclideanCLM_inv_mul (A x))
  · rfl

theorem indexAt_clutchingCore (f : C(𝕊 k, GL (Fin n) 𝕜)) (x : 𝕊 (k + 1)) :
    (clutchingCore 𝕜 f).indexAt x = decide (0 ≤ sphereHeight x) := rfl

/-- The isomorphism `E_f → E_g` with `D₊`-matrix `A`, `A = g f⁻¹` over the overlap, is
continuous on total spaces. -/
theorem continuous_isoCLM (f g : C(𝕊 k, GL (Fin n) 𝕜)) (A : 𝕊 (k + 1) → GL (Fin n) 𝕜)
    (hA : ContinuousOn A {x | -(1 / 2) < sphereHeight x})
    (hband : ∀ x, -(1 / 2) < sphereHeight x → sphereHeight x < 1 / 2 →
      A x = g (equatorRetraction x) * (f (equatorRetraction x))⁻¹) :
    Continuous fun p : TotalSpace (EuclideanSpace 𝕜 (Fin n)) (clutchingCore 𝕜 f).Fiber =>
      TotalSpace.mk' (EuclideanSpace 𝕜 (Fin n)) (E := (clutchingCore 𝕜 g).Fiber) p.proj
        (isoCLM A p.proj p.snd) := by
  refine continuous_coreMap _ _ _ (fun i => rfl) fun i => ?_
  cases i
  · refine (continuousOn_const (c := (1 : EuclideanSpace 𝕜 (Fin n) →L[𝕜] _))).congr
      fun x hx => ?_
    have hx : sphereHeight x < 1 / 2 := hx
    simp only [indexAt_clutchingCore]
    by_cases h0 : 0 ≤ sphereHeight x
    · simp only [h0, decide_true, isoCLM, if_true]
      show toEuclideanCLM (n := Fin n) (𝕜 := 𝕜) ↑(g (equatorRetraction x))⁻¹ ∘L
        toEuclideanCLM (n := Fin n) (𝕜 := 𝕜) ↑(A x) ∘L
          toEuclideanCLM (n := Fin n) (𝕜 := 𝕜) ↑(f (equatorRetraction x)) = 1
      rw [hband x (by linarith) hx, ← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def,
        ← map_mul, ← map_mul, ← Units.val_mul, ← Units.val_mul]
      simp
    · simp only [h0, decide_false, isoCLM, if_false]
      rfl
  · refine ((continuous_toEuclideanCLM.comp Units.continuous_val).comp_continuousOn hA).congr
      fun x hx => ?_
    have hx : -(1 / 2) < sphereHeight x := hx
    simp only [indexAt_clutchingCore]
    by_cases h0 : 0 ≤ sphereHeight x
    · simp only [h0, decide_true, isoCLM, if_true]
      rfl
    · simp only [h0, decide_false, isoCLM, if_false]
      show toEuclideanCLM (n := Fin n) (𝕜 := 𝕜) ↑(g (equatorRetraction x)) ∘L 1 ∘L
        toEuclideanCLM (n := Fin n) (𝕜 := 𝕜) ↑(f (equatorRetraction x))⁻¹ =
          toEuclideanCLM (n := Fin n) (𝕜 := 𝕜) ↑(A x)
      rw [hband x hx (by linarith), ← ContinuousLinearMap.mul_def,
        ← ContinuousLinearMap.mul_def, one_mul, ← map_mul, ← Units.val_mul]

/-- The bundle isomorphism `E_f ≅ E_g` given by a `D₊`-matrix `A` with `A = g f⁻¹` over the
overlap. -/
def clutchingIso (f g : C(𝕊 k, GL (Fin n) 𝕜)) (A : 𝕊 (k + 1) → GL (Fin n) 𝕜)
    (hA : ContinuousOn A {x | -(1 / 2) < sphereHeight x})
    (hband : ∀ x, -(1 / 2) < sphereHeight x → sphereHeight x < 1 / 2 →
      A x = g (equatorRetraction x) * (f (equatorRetraction x))⁻¹) :
    VectorBundleIso 𝕜 (EuclideanSpace 𝕜 (Fin n)) (clutchingCore 𝕜 f).Fiber
      (EuclideanSpace 𝕜 (Fin n)) (clutchingCore 𝕜 g).Fiber where
  fiberEquiv x :=
    { toFun := isoCLM A x
      invFun := isoCLM (fun y => (A y)⁻¹) x
      map_add' := map_add _
      map_smul' := map_smul _
      left_inv := isoCLM_inv_apply A x
      right_inv := fun v => by
        have h := isoCLM_inv_apply (fun y => (A y)⁻¹) x v
        simp only [inv_inv] at h
        exact h }
  continuous_toFun := continuous_isoCLM f g A hA hband
  continuous_invFun := continuous_isoCLM g f (fun y => (A y)⁻¹) hA.inv
    fun x h1 h2 => by rw [hband x h1 h2, _root_.mul_inv_rev, inv_inv]

/-- The height parameter `τ = clamp(3 - 4 · height)`: `1` for `height ≤ 1/2`, `0` for
`height ≥ 3/4`. -/
def homotopyTime (x : 𝕊 (k + 1)) : unitInterval :=
  Set.projIcc 0 1 zero_le_one (3 - 4 * sphereHeight x)

theorem continuous_homotopyTime : Continuous (homotopyTime (k := k)) :=
  continuous_projIcc.comp (continuous_const.sub (continuous_const.mul continuous_sphereHeight))

/-- The `D₊`-matrix `H(τ(x), r x) f(r x)⁻¹` of the isomorphism `E_f ≅ E_g` built from a homotopy
`H : f ≃ g`. -/
def homotopyMatrix (f g : C(𝕊 k, GL (Fin n) 𝕜)) (H : f.Homotopy g) (x : 𝕊 (k + 1)) :
    GL (Fin n) 𝕜 :=
  H (homotopyTime x, equatorRetraction x) * (f (equatorRetraction x))⁻¹

theorem homotopyMatrix_band (f g : C(𝕊 k, GL (Fin n) 𝕜)) (H : f.Homotopy g) (x : 𝕊 (k + 1))
    (hx : sphereHeight x < 1 / 2) :
    homotopyMatrix f g H x = g (equatorRetraction x) * (f (equatorRetraction x))⁻¹ := by
  have : homotopyTime x = 1 := by
    unfold homotopyTime
    rw [Set.projIcc_of_right_le _ (by linarith)]
    rfl
  rw [homotopyMatrix, this, H.apply_one]

theorem homotopyMatrix_top (f g : C(𝕊 k, GL (Fin n) 𝕜)) (H : f.Homotopy g) (x : 𝕊 (k + 1))
    (hx : 3 / 4 < sphereHeight x) : homotopyMatrix f g H x = 1 := by
  have : homotopyTime x = 0 := by
    unfold homotopyTime
    rw [Set.projIcc_of_le_left _ (by linarith)]
    rfl
  rw [homotopyMatrix, this, H.apply_zero, mul_inv_cancel]

theorem continuousOn_homotopyMatrix (f g : C(𝕊 k, GL (Fin n) 𝕜)) (H : f.Homotopy g) :
    ContinuousOn (homotopyMatrix f g H) {x | -(1 / 2) < sphereHeight x} := by
  intro x hx
  have hx : -(1 / 2) < sphereHeight x := hx
  refine ContinuousAt.continuousWithinAt ?_
  by_cases h1 : sphereHeight x < 1
  · have hr := continuousAt_equatorRetraction x (sphereProj_ne_zero x (by linarith) h1)
    exact (H.continuous.continuousAt.comp
      (continuous_homotopyTime.continuousAt.prodMk hr)).mul
      ((f.continuous.continuousAt.comp hr).inv)
  · refine ContinuousAt.congr (f := fun _ => (1 : GL (Fin n) 𝕜)) continuousAt_const ?_
    refine Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_sphereHeight).mem_nhds
      (show (3 / 4 : ℝ) < sphereHeight x by linarith)) fun y hy => ?_
    exact (homotopyMatrix_top f g H y hy).symm

/-- Homotopic clutching functions give isomorphic bundles: `E_f ≅ E_g` for `f ≃ g` (Hatcher §1.2,
the well-definedness of `Φ`). -/
def clutchingIsoOfHomotopy (f g : C(𝕊 k, GL (Fin n) 𝕜)) (H : f.Homotopy g) :
    VectorBundleIso 𝕜 (EuclideanSpace 𝕜 (Fin n)) (clutchingCore 𝕜 f).Fiber
      (EuclideanSpace 𝕜 (Fin n)) (clutchingCore 𝕜 g).Fiber :=
  clutchingIso f g (homotopyMatrix f g H) (continuousOn_homotopyMatrix f g H)
    fun x _ h2 => homotopyMatrix_band f g H x h2

variable (𝕜 k n) in
/-- The clutching map `Φ : [Sᵏ, GLₙ(𝕜)] → Vectⁿ(S^{k+1})`, `Φ[f] = [E_f]`, in every rank.
Original citation: Hatcher, Vector Bundles and K-Theory, §1.2.
See more: Randal-Williams, Characteristic classes and K-theory, §1.6; proof of Lemma 3.2.1 (basic
property of clutching functions). -/
def clutchingMap : ClutchingMap 𝕜 k n where
  toFun := Quotient.lift (fun f => Quotient.mk _ f) fun f g h =>
    Quotient.sound (Relation.EqvGen.rel f g ⟨clutchingIsoOfHomotopy f g h.some⟩)
  toFun_mk _ := rfl

/-- The clutching map `Φ : [S¹, GL₁(ℂ)] → Vect¹_ℂ(S²)` of complex line bundles over `S²`
(`[z] ↦ H`, the canonical line bundle).
Original citation: Hatcher, Vector Bundles and K-Theory, §1.2.
See more: Randal-Williams, Characteristic classes and K-theory, §1.6; May, A Concise Course in
Algebraic Topology (basic property of clutching functions). -/
def clutchingMapComplexLine : ClutchingMap ℂ 1 1 := clutchingMap ℂ 1 1

end Sphere

/-- The linear clutching function `ℓ(x, z) = x z + 3` (`a(x) = x`, `b(x) = 3`) of the trivial line
bundle over `S¹`, invertible since `|x z| = 1 < 3`.
Original citation: Hatcher, Vector Bundles and K-Theory, §2.1.
See more: Randal-Williams, Characteristic classes and K-theory, §4.4; May, A Concise Course in
Algebraic Topology. -/
def linearClutchingCircle : LinearClutchingFunction ℂ (Trivial Circle ℂ) where
  toClutchingFunction := trivialSmulClutching (fun p => (p.1 : ℂ) * (p.2 : ℂ) + 3) (by fun_prop)
    (fun p => by
      simpa using norm_add_three_ne_zero (a := (p.1 : ℂ) * p.2) (b := 0)
        (by simp [Circle.norm_coe]) (by simp))
  a := trivialSmulEnd (fun x => (x : ℂ)) (by fun_prop)
  b := trivialSmulEnd (fun _ => 3) continuous_const
  fiberEquiv_apply := fun x z v => by
    simp [trivialSmulClutching, trivialSmulEnd]
    show (_ : ℂ) * (v : ℂ) = _
    ring

end HT.Witnesses.Topology.VectorBundle.Clutching
