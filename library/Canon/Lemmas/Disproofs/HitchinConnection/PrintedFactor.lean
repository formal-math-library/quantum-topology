/-
The factor in Hitchin's connection on the moduli space of flat SU(n)-connections.
-/
import Canon.Lemmas.Disproofs.HitchinConnection.Variation

/-!
# The factor in Hitchin's connection

The printed formula for Hitchin's connection (Andersen, Asymptotic faithfulness of the quantum
`SU(n)` representations, (2) and (3)) is `v[·] - u(v)` with
`u(v) s = (Δ_G s - 2∇_{G∂F} s + k v[F] s) / 2(k + n)` at level `k`, where `v[I] = G·ω` for the
curvature form `ω`.  With this factor the operators are not those of a connection in the Verlinde
bundles, whatever the functions `F` and `v[F]` and the factors of the terms of lower order are, as
soon as the complex structure varies: if the operators
`(Δ_G s + a ∇_{G∂F} s + b k f s) / r(k + l)` satisfy the equation for such a connection at all
levels, then `r = -4` or `v[I] = 0` (`Disproofs.variation_eq_zero_of_isBivectorOperator`).

The reason is that `G(∇s, ∇s)` is a combination of the values of the operators at the levels `k` and
`2k` on `s` and `s²`, and the curvature fixes its derivative of type `(0, 1)` at a critical point.
-/

open FlatConnection QuantumRep.SUn Filter
open scoped Manifold ContDiff MatrixGroups Topology

noncomputable section

namespace Disproofs

variable {g n : ℕ} {d : ZMod n} (Q : QuantumModuli g n d)

/-- The symplectic form `Ω` at a point of the moduli space. -/
def formBilin (m : irreducibleModuli g n d) : EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ]
    EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℝ :=
  letI := Q.charted
  Q.symplecticForm m

/-- The curvature form `ω = 2πΩ` of the line bundle at a point of the moduli space. -/
def curvatureBilin (m : irreducibleModuli g n d) : EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ]
    EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℝ :=
  (2 * Real.pi) • formBilin Q m

/-- The operator `U` on the sections of the `k`-th power is
`(Δ_G s + a ∇_{G∂F} s + b k f s) / r(k + l)` for the bivector field `G`: with
`G = ∑ c i j X_i ⊗ X_j` near a point, for vectors `X_i` that are Hamiltonian for the curvature form
and have lifts `W i`, the trace `Δ_G s` is `∑ ∇_{X_i} (c i j ∇_{X_j} s)` and `G∂F` is
`∑ c i j dF(X_j) X_i`. -/
def IsBivectorOperator (r a b : ℂ) (l : ℕ)
    (G : irreducibleModuli g n d →
      LinearMap.BilinForm ℂ (EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℂ))
    (F : irreducibleModuli g n d → ℝ) (f : irreducibleModuli g n d → ℂ) (k : ℕ+)
    (U : ({p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ) →
      {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ) : Prop :=
  ∀ s ∈ Q.smoothSections k, ∀ (p : {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d}) (N : ℕ)
    (c : Fin N → Fin N → irreducibleModuli g n d → ℂ) (H : Fin N → irreducibleModuli g n d → ℝ)
    (W : Fin N → {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} →
      EuclideanSpace ℝ (Fin (moduliDim g n + 1))),
    (∀ i j, Q.IsSmoothFunction (fun m => (c i j m).re) ∧
      Q.IsSmoothFunction fun m => (c i j m).im) →
    (∀ i, Q.IsSmoothFunction (H i)) →
    (∀ᶠ q in 𝓝 p, ∀ i Y, curvatureBilin Q (Q.projIrr q) (Q.dproj q (W i q)) Y =
      Q.dFunction (H i) (Q.projIrr q) Y) →
    (∀ᶠ q in 𝓝 p, IsBivectorDecomposition (G (Q.projIrr q))
      (complexCovector (curvatureBilin Q (Q.projIrr q)))
      (fun X Y => curvatureBilin Q (Q.projIrr q) X Y) (fun i j => c i j (Q.projIrr q))
      fun i => Q.dproj q (W i q)) →
    U s p = (∑ i, ∑ j, Q.cov k (fun q => c i j (Q.projIrr q) * Q.cov k s q (W j q)) p (W i p) +
      a * ∑ i, ∑ j, c i j (Q.projIrr p) *
        Q.dFunction F (Q.projIrr p) (Q.dproj p (W j p)) * Q.cov k s p (W i p) +
      b * k * f (Q.projIrr p) * s p) / (r * (k + l))

/-- The square of a section of the `k`-th power is one of the power `k + k`. -/
theorem mul_self_mem_smoothSections {k : ℕ+}
    {s : {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ} (hs : s ∈ Q.smoothSections k) :
    (fun q => s q * s q) ∈ Q.smoothSections (k + k) := by
  refine ⟨contDiff_mul.contMDiff.comp (hs.1.prodMk_space hs.1), fun c p q hpq => ?_⟩
  change s q * s q * _ = s p * s p
  rw [PNat.add_coe, pow_add, ← hs.2 c p q hpq]
  ring

/-- The value of the bivector at two copies of the derivative of a section, from operators of the
same shape at the levels `k` and `2k`: the terms of lower order drop out. -/
theorem isQuadraticValue_of_isBivectorOperator {r a b : ℂ} {l : ℕ}
    {G : irreducibleModuli g n d →
      LinearMap.BilinForm ℂ (EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℂ)}
    {F : irreducibleModuli g n d → ℝ} {f : irreducibleModuli g n d → ℂ} {k : ℕ+}
    {U U' : ({p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ) →
      {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ} (hr : r ≠ 0)
    (hU : IsBivectorOperator Q r a b l G F f k U)
    (hU' : IsBivectorOperator Q r a b l G F f (k + k) U')
    {s : {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ} (hs : s ∈ Q.smoothSections k) :
    letI := Q.charted
    IsQuadraticValue (E := EuclideanSpace ℝ (Fin (moduliDim g n))) (𝓡 (moduliDim g n + 1))
      Q.projIrr Q.θ
      (formBilin Q) (fun m => (2 * Real.pi : ℂ) • G m) k s fun p => 2 * Real.pi *
        (r * (k + k + l) / 2 * U' (fun q => s q * s q) p - r * (k + l) * s p * U s p) := by
  let := Q.charted
  intro p N c h W hc hh h1 h2 h3
  have hπ : (2 * Real.pi : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have hc' : ∀ i j, Q.IsSmoothFunction (fun m => ((2 * Real.pi : ℂ)⁻¹ * c i j m).re) ∧
      Q.IsSmoothFunction fun m => ((2 * Real.pi : ℂ)⁻¹ * c i j m).im := fun i j => by
    have h4 : ContMDiff (𝓡 (moduliDim g n)) 𝓘(ℝ, ℂ) ∞ fun m => (2 * Real.pi : ℂ)⁻¹ * c i j m :=
      (ContinuousLinearMap.mul ℝ ℂ (2 * Real.pi : ℂ)⁻¹).contMDiff.comp (hc i j)
    exact ⟨Complex.reCLM.contMDiff.comp h4, Complex.imCLM.contMDiff.comp h4⟩
  have hh' : ∀ i, Q.IsSmoothFunction fun m => 2 * Real.pi * h i m := fun i =>
    contMDiff_const.mul (hh i)
  have h1' : ∀ᶠ q in 𝓝 p, ∀ i Y, curvatureBilin Q (Q.projIrr q) (Q.dproj q (W i q)) Y =
      Q.dFunction (fun m => 2 * Real.pi * h i m) (Q.projIrr q) Y := by
    filter_upwards [h1] with q hq i Y
    have h4 : mfderiv (𝓡 (moduliDim g n)) 𝓘(ℝ) (fun m => 2 * Real.pi * h i m) (Q.projIrr q) =
        (2 * Real.pi) • mfderiv (𝓡 (moduliDim g n)) 𝓘(ℝ) (h i) (Q.projIrr q) :=
      (((hh i).mdifferentiableAt (by simp)).hasMFDerivAt.const_smul (2 * Real.pi)).mfderiv
    have h5 : Q.dFunction (fun m => 2 * Real.pi * h i m) (Q.projIrr q) Y =
        2 * Real.pi * Q.dFunction (h i) (Q.projIrr q) Y :=
      congrArg (fun L : EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℝ => L Y) h4
    rw [h5]
    exact congrArg (2 * Real.pi * ·) (hq i Y)
  have h2' : ∀ᶠ q in 𝓝 p, IsBivectorDecomposition (G (Q.projIrr q))
      (complexCovector (curvatureBilin Q (Q.projIrr q)))
      (fun X Y => curvatureBilin Q (Q.projIrr q) X Y)
      (fun i j => (2 * Real.pi : ℂ)⁻¹ * c i j (Q.projIrr q)) fun i => Q.dproj q (W i q) := by
    filter_upwards [h2] with q hq α Z
    have h4 : complexCovector (curvatureBilin Q (Q.projIrr q)) Z =
        (2 * Real.pi : ℂ) • complexCovector (formBilin Q (Q.projIrr q)) Z := by
      ext v
      simp [complexCovector, curvatureBilin]
    rw [h4, map_smul]
    refine (hq α Z).trans (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
    simp only [curvatureBilin, smul_apply, smul_eq_mul]
    push_cast
    field_simp
    rfl
  have e1 := hU s hs p N (fun i j m => (2 * Real.pi : ℂ)⁻¹ * c i j m)
    (fun i m => 2 * Real.pi * h i m) W hc' hh' h1' h2'
  have e2 := hU' _ (mul_self_mem_smoothSections Q hs) p N
    (fun i j m => (2 * Real.pi : ℂ)⁻¹ * c i j m) (fun i m => 2 * Real.pi * h i m) W hc' hh' h1' h2'
  have hsd : ∀ q, MDifferentiableAt (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) s q := fun q =>
    hs.1.mdifferentiableAt (by simp)
  have e3 := sum_covDeriv_sq Q.θ (k := k) (W := W)
    (a := fun i j q => (2 * Real.pi : ℂ)⁻¹ * c i j (Q.projIrr q)) (Eventually.of_forall hsd)
    (p := p) (fun i j => by
      have h4 := ((ContinuousLinearMap.mul ℝ ℂ (2 * Real.pi : ℂ)⁻¹).hasMFDerivAt.comp p
        (h3 i j).hasMFDerivAt).mdifferentiableAt
      refine h4.congr_of_eventuallyEq (Eventually.of_forall fun q => ?_)
      simp [mul_assoc])
  have e4 : ∀ i, Q.cov (k + k) (fun q => s q * s q) p (W i p) = 2 * s p * Q.cov k s p (W i p) :=
    fun i => (covDeriv_mul_apply Q.θ (hsd p) (hsd p) k k (W i p)).trans (by
      change s p * Q.cov k s p (W i p) + Q.cov k s p (W i p) * s p = _
      ring)
  have e5 : ∑ i, ∑ j, Q.cov (k + k) (fun q => (2 * Real.pi : ℂ)⁻¹ * c i j (Q.projIrr q) *
        Q.cov (k + k) (fun q => s q * s q) q (W j q)) p (W i p) =
      2 * s p * ∑ i, ∑ j, Q.cov k (fun q => (2 * Real.pi : ℂ)⁻¹ * c i j (Q.projIrr q) *
        Q.cov k s q (W j q)) p (W i p) + 2 * ∑ i, ∑ j, (2 * Real.pi : ℂ)⁻¹ * c i j (Q.projIrr p) *
          Q.cov k s p (W i p) * Q.cov k s p (W j p) := e3
  have e6 : ∑ i, ∑ j, (2 * Real.pi : ℂ)⁻¹ * c i j (Q.projIrr p) *
        Q.dFunction F (Q.projIrr p) (Q.dproj p (W j p)) *
          Q.cov (k + k) (fun q => s q * s q) p (W i p) =
      2 * s p * ∑ i, ∑ j, (2 * Real.pi : ℂ)⁻¹ * c i j (Q.projIrr p) *
        Q.dFunction F (Q.projIrr p) (Q.dproj p (W j p)) * Q.cov k s p (W i p) := by
    simp only [e4, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have e7 : ∑ i, ∑ j, c i j (Q.projIrr p) * Q.cov k s p (W i p) * Q.cov k s p (W j p) =
      2 * Real.pi * ∑ i, ∑ j, (2 * Real.pi : ℂ)⁻¹ * c i j (Q.projIrr p) *
        Q.cov k s p (W i p) * Q.cov k s p (W j p) := by
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    field_simp
  rw [e5, e6] at e2
  refine Eq.trans ?_ e7.symm
  change 2 * Real.pi * (r * (k + k + l) / 2 * U' (fun q => s q * s q) p -
    r * (k + l) * s p * U s p) = _
  rw [e1, e2]
  have hk : ((k : ℕ) : ℂ) + l ≠ 0 := by
    exact_mod_cast (Nat.add_pos_left k.pos l).ne'
  have hkk : ((k : ℕ) : ℂ) + k + l ≠ 0 := by
    exact_mod_cast (Nat.add_pos_left (Nat.add_pos_left k.pos k) l).ne'
  have alg : ∀ K L x y z : ℂ, K ≠ 0 → L ≠ 0 → 2 * Real.pi * (r * L / 2 * ((2 * s p * x + 2 * z +
      a * (2 * s p * y) + b * (k + k) * f (Q.projIrr p) * (s p * s p)) / (r * L)) -
        r * K * s p * ((x + a * y + b * k * f (Q.projIrr p) * s p) / (r * K))) =
          2 * Real.pi * z := fun K L x y z hK hL => by
    field_simp
    ring
  have e8 : (((k + k : ℕ+) : ℕ) : ℂ) = k + k := by push_cast; rfl
  rw [e8]
  exact alg _ _ _ _ _ hk hkk

/-- The square of a holomorphic section of the `k`-th power is one of the power `k + k`. -/
theorem mul_self_mem_verlindeFibre {k : ℕ+} {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    {hh : IsTeichmullerPoint h} {s : {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ}
    (hs : s ∈ Q.verlindeFibre k h hh) : (fun q => s q * s q) ∈ Q.verlindeFibre (k + k) h hh := by
  refine ⟨mul_self_mem_smoothSections Q hs.1, fun p v w hvw => ?_, ?_⟩
  · have h1 := hs.1.1.mdifferentiableAt (by simp) (x := p)
    have h2 := fun v => covDeriv_mul_apply Q.θ h1 h1 k k v
    refine (h2 w).trans (Eq.trans ?_ (congrArg _ (h2 v).symm))
    have h3 : covDeriv (𝓡 (moduliDim g n + 1)) Q.θ k s p w =
        Complex.I * covDeriv (𝓡 (moduliDim g n + 1)) Q.θ k s p v := hs.2.1 p v w hvw
    rw [h3]
    ring
  · obtain ⟨F, hF, hFs⟩ := hs.2.2
    exact ⟨fun x => F x * F x, hF.mul hF, fun q => congrArg₂ (· * ·) (hFs q) (hFs q)⟩

/-- The value of the bivector satisfies the equation that the deformation equations of the operators
at the levels `k` and `2k` give, in which the terms with the operators drop out. -/
theorem cov_quadraticValue {c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)}
    (hc : IsSmoothMarkingCurve c) (t : ℝ) {k : ℕ+}
    {u u' : (SurfaceGroupExtension g →* SL(2, ℝ)) → (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
      ({p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ) →ₗ[ℂ]
      ({p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ)}
    (hu : Q.IsConnectionForm k u) (hu' : Q.IsConnectionForm (k + k) u')
    {s : {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ}
    (hs : s ∈ Q.verlindeFibre k (c t) (hc.1 t)) (r : ℂ) (l : ℕ)
    (q : {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d})
    (w w' w'' : EuclideanSpace ℝ (Fin (moduliDim g n + 1)))
    (hw' : Q.dproj q w' = Q.complexStructure (c t) (hc.1 t) (Q.projIrr q) (Q.dproj q w))
    (hw'' : Q.dproj q w'' = Q.complexStructureVariation c hc t (Q.projIrr q) (Q.dproj q w)) :
    let A : {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ := fun p => 2 * Real.pi *
      (r * (k + k + l) / 2 * u' (c t) (markingVelocity c t) (fun q => s q * s q) p -
        r * (k + l) * s p * u (c t) (markingVelocity c t) s p)
    Q.cov (k + k) A q w' - Complex.I * Q.cov (k + k) A q w =
      -(2 * Real.pi * r * k * s q * Q.cov k s q w'') := by
  intro A
  set B := u' (c t) (markingVelocity c t) fun q => s q * s q with hB
  set U := u (c t) (markingVelocity c t) s with hU
  have hs2 := mul_self_mem_verlindeFibre Q hs
  have hBs : B ∈ Q.smoothSections (k + k) := hu'.mem_smoothSections c hc t _ hs2.1
  have hUs : U ∈ Q.smoothSections k := hu.mem_smoothSections c hc t _ hs.1
  have hsd := hs.1.1.mdifferentiableAt (by simp) (x := q)
  have hsU : ContMDiff (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) ∞ fun q => s q * U q :=
    contDiff_mul.contMDiff.comp (hs.1.1.prodMk_space hUs.1)
  have hA : A = (2 * Real.pi * (r * (k + k + l) / 2)) • B +
      (-(2 * Real.pi * (r * (k + l)))) • fun q => s q * U q := by
    funext p
    simp only [A, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have h1 : ∀ v, Q.cov (k + k) A q v = 2 * Real.pi * (r * (k + k + l) / 2) * Q.cov (k + k) B q v -
      2 * Real.pi * (r * (k + l)) * (s q * Q.cov k U q v + Q.cov k s q v * U q) := fun v => by
    have h6 : Q.cov (k + k) (fun q => s q * U q) q v = s q * Q.cov k U q v + Q.cov k s q v * U q :=
      covDeriv_mul_apply Q.θ hsd (hUs.1.mdifferentiableAt (by simp)) k k v
    have h7 : ContMDiff (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) ∞
        ((-(2 * Real.pi * (r * (k + l)))) • fun q => s q * U q) :=
      (ContinuousLinearMap.mul ℝ ℂ (-(2 * Real.pi * (r * (k + l))))).contMDiff.comp hsU
    rw [hA, Q.cov_add (k + k) (Submodule.smul_mem _ _ hBs).1 h7, Q.cov_smul _ hBs.1,
      Q.cov_smul _ hsU, h6]
    ring
  have h2 : Q.cov k s q w'' + Q.cov k U q w' - Complex.I * Q.cov k U q w = 0 :=
    hu.dbar_eq c hc t s hs q w w' w'' hw' hw''
  have h3 : Q.cov (k + k) (fun q => s q * s q) q w'' + Q.cov (k + k) B q w' -
      Complex.I * Q.cov (k + k) B q w = 0 :=
    hu'.dbar_eq c hc t _ hs2 q w w' w'' hw' hw''
  have h4 : Q.cov (k + k) (fun q => s q * s q) q w'' = 2 * s q * Q.cov k s q w'' :=
    (covDeriv_mul_apply Q.θ hsd hsd k k w'').trans (by
      change s q * Q.cov k s q w'' + Q.cov k s q w'' * s q = _
      ring)
  have h5 : Q.cov k s q w' = Complex.I * Q.cov k s q w := hs.2.1 q w w' hw'
  rw [h4] at h3
  rw [h1, h1, h5]
  linear_combination (2 * Real.pi * (r * (k + k + l) / 2)) * h3 -
    2 * Real.pi * (r * (k + l)) * s q * h2

/-- **The factor in Hitchin's connection.**  Let the line bundle be ample, and let `J'` be the
derivative of the complex structure along a path `c` in Teichmüller space, with the bivector field
`G`: `J' = G·ω` for the curvature form `ω`.  Suppose that at every level `k` the operator
`(Δ_G s + a ∇_{G∂F} s + b k f s) / r(k + l)`, with `a`, `b`, `l`, `r`, `F` and `f` the same for all
`k`, satisfies the equation for a connection in the Verlinde bundle.  If `r` is not `-4` then
`J' = 0`. -/
theorem variation_eq_zero_of_isBivectorOperator [T2Space (irreducibleModuli g n d)]
    (hQ : Q.IsAmple) {c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)} (hc : IsSmoothMarkingCurve c)
    (t : ℝ)
    (K : letI := Q.charted
      letI := Q.isManifold
      Manifold.KahlerStructure (𝓡 (moduliDim g n)) fun m => (2 * Real.pi) • Q.symplecticForm m)
    (hK : letI := Q.charted
      letI := Q.isManifold
      K.J = Q.J (c t) (hc.1 t))
    (hJ' : letI := Q.charted
      letI := Q.isManifold
      ∀ X : Π m : irreducibleModuli g n d, TangentSpace (𝓡 (moduliDim g n)) m,
        ContMDiff (𝓡 (moduliDim g n)) (𝓡 (moduliDim g n)).tangent ∞
          (fun m => (⟨m, X m⟩ : TangentBundle (𝓡 (moduliDim g n)) (irreducibleModuli g n d))) →
        ContMDiff (𝓡 (moduliDim g n)) (𝓡 (moduliDim g n)).tangent ∞
          (fun m => (⟨m, Q.complexStructureVariation c hc t m (X m)⟩ :
            TangentBundle (𝓡 (moduliDim g n)) (irreducibleModuli g n d))))
    {G : irreducibleModuli g n d →
      LinearMap.BilinForm ℂ (EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℂ)}
    (hG : ∀ m, IsContractedBivector (Q.complexStructure (c t) (hc.1 t) m)
      (Q.complexStructureVariation c hc t m) (complexCovector (curvatureBilin Q m)) (G m))
    {F : irreducibleModuli g n d → ℝ} {f : irreducibleModuli g n d → ℂ} {r a b : ℂ} {l : ℕ}
    (hr0 : r ≠ 0) (hr : r ≠ -4)
    {u : ℕ+ → (SurfaceGroupExtension g →* SL(2, ℝ)) → (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
      ({p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ) →ₗ[ℂ]
      ({p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ)}
    (hu : ∀ k, Q.IsConnectionForm k (u k))
    (hf : ∀ k, IsBivectorOperator Q r a b l G F f k fun s => u k (c t) (markingVelocity c t) s)
    (m : irreducibleModuli g n d) (X : EuclideanSpace ℝ (Fin (moduliDim g n))) :
    Q.complexStructureVariation c hc t m X = 0 := by
  let := Q.charted
  have := Q.isManifold
  obtain ⟨k, hnz, hsep⟩ := (hQ (c t) (hc.1 t)).exists
  obtain ⟨p, hp⟩ := Q.isQuotientMap_proj.surjective m.1
  have hpm : Q.projIrr ⟨p, hp ▸ m.2⟩ = m := Subtype.ext hp
  rw [← hpm]
  have hπ : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  refine variation_eq_zero_of_separates (π := Q.projIrr) (θ := Q.θ) (Ω := formBilin Q)
    (J := Q.complexStructure (c t) (hc.1 t)) (J' := Q.complexStructureVariation c hc t)
    (G := fun m => (2 * Real.pi : ℂ) • G m) (k := k) (V := Q.verlindeFibre k (c t) (hc.1 t))
    (κ := 2 * Real.pi * r * k) Q.contMDiff_proj Q.surjective_mfderiv_proj Q.contMDiff_θ Q.curvature
    ?_ ?_ hJ' ?_ ?_ ?_ k.pos.ne' (fun s hs => hs.1.1) ?_ ?_ ?_ ?_ ?_ _ X
  · -- the form is non-degenerate
    intro m v hv
    by_contra hne
    have h1 := K.Ω_pos m v hne
    have h2 : formBilin Q m v (K.J m v) = 0 := hv _
    have h3 : ((2 * Real.pi) • Q.symplecticForm m) v (K.J m v) =
        2 * Real.pi * formBilin Q m v (K.J m v) := rfl
    rw [h3, h2, mul_zero] at h1
    exact lt_irrefl _ h1
  · intro X hX
    have h1 := K.contMDiff_J X hX
    rw [hK] at h1
    exact h1
  · intro m v
    have h1 := K.J_J m v
    rw [hK] at h1
    exact h1
  · intro m v w
    have h1 := K.Ω_J m v w
    rw [hK] at h1
    exact mul_left_cancel₀ hπ h1
  · intro m
    have h1 : ∀ Y, complexCovector (curvatureBilin Q m) Y =
        (2 * Real.pi : ℂ) • complexCovector (formBilin Q m) Y := fun Y => by
      ext v
      simp [complexCovector, curvatureBilin]
    refine ⟨fun α β => ?_, fun α β h => ?_, fun α Y => ?_⟩
    · exact congrArg (_ * ·) ((hG m).symm α β)
    · exact (congrArg (_ * ·) ((hG m).vanish α β h)).trans (mul_zero _)
    · rw [← (hG m).contract α Y, h1, map_smul]
      rfl
  · exact fun s hs q w w' hw => hs.2.1 q w w' hw
  · intro q
    obtain ⟨S, hS, hne⟩ := hnz q.1
    exact ⟨_, hS.2, hne⟩
  · intro q q' hqq'
    obtain ⟨S, hS, h0, hne⟩ := hsep q.1 q'.1 fun h => hqq' (Subtype.ext h)
    exact ⟨_, hS.2, h0, hne⟩
  · intro h
    refine hr (mul_left_cancel₀ (a := (2 * Real.pi * k : ℂ)) ?_ ?_)
    · simp [Real.pi_ne_zero]
    · linear_combination h
  · intro s hs
    have hk : ((k + k : ℕ+) : ℕ) = 2 * k := by rw [PNat.add_coe, two_mul]
    have h1 := (hu (k + k)).mem_smoothSections c hc t _ (mul_self_mem_smoothSections Q hs.1)
    have h2 := (hu k).mem_smoothSections c hc t _ hs.1
    refine ⟨_, ?_, isQuadraticValue_of_isBivectorOperator Q hr0 (hf k) (hf (k + k)) hs.1, ?_⟩
    · have h3 : ContDiff ℝ ∞ fun z : ℂ × ℂ × ℂ => 2 * Real.pi *
          (r * (k + k + l) / 2 * z.1 - r * (k + l) * z.2.1 * z.2.2) := by fun_prop
      exact h3.contMDiff.comp (h1.1.prodMk_space (hs.1.1.prodMk_space h2.1))
    · intro q w w' w'' hw' hw''
      rw [← hk]
      exact cov_quadraticValue Q hc t (hu k) (hu (k + k)) hs r l q w w' w'' hw' hw''

end Disproofs

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
