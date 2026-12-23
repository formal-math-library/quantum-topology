/-
Tests for anti-self-dual connections, the energy density and the second Chern form on bundles
over four-manifolds.
-/
import Canon.Gauge.MatrixBundle.FourManifold
import Canon.Gauge.MatrixBundle.Sanity
import Canon.Lemmas.Gauge.MatrixBundle.ChernWeil
import Canon.Lemmas.Gauge.MatrixBundle.EnergyDensity
import Canon.Lemmas.Gauge.MatrixBundle.EnergyIdentity
import Canon.Lemmas.Gauge.MatrixBundle.TorusFlux
import Canon.Lemmas.Gauge.MatrixBundle.TorusFluxStar
import Canon.Lemmas.Manifold.HodgeStarFour
import Canon.Manifold.HodgeStar.Sanity

/-!
# Tests for connections over four-manifolds

On oriented Euclidean `ℝ⁴` the connection `(a x₀ dx₁ + b x₂ dx₃) ξ`, `ξ = diag (i, -i)`, is
anti-self-dual exactly when `b = -a`, its density is `2 a² + 2 b²` and its form `tr (F ∧ F)` is
`-4 a b` times the volume form; so `tr (F ∧ F) = |F|² vol` exactly in the anti-self-dual case.

Over `ℝ⁴ / ℤ⁴` the bundle of flux `1`, `s` has second Chern number `-2 s` and no other integer, in
particular `2` for `s = -1`; the product bundle has zero.
-/

noncomputable section

universe w

namespace Gauge.MatrixBundle.FourManifoldSanity

open Set Module
open scoped Manifold ContDiff Bundle Matrix.Norms.L2Operator

set_option maxSynthPendingDepth 3

/-- Euclidean four-space. -/
abbrev R4 : Type := EuclideanSpace ℝ (Fin 4)
/-- The group `SU(2)`. -/
abbrev SU2 : Submonoid (Matrix (Fin 2) (Fin 2) ℂ) := Matrix.specialUnitaryGroup (Fin 2) ℂ
/-- The standard frame of `ℝ⁴`. -/
abbrev e₄ : Fin 4 → R4 := fun i => EuclideanSpace.single i (1 : ℝ)

/-- The diagonal matrix with entries `i`, `-i`. -/
def xi : Matrix (Fin 2) (Fin 2) ℂ := !![Complex.I, 0; 0, -Complex.I]

/-- The bilinear map `(x, v) ↦ (a x₀ v₁ + b x₂ v₃) ξ`. -/
def coeffMap (a b : ℝ) : R4 →L[ℝ] R4 →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  (EuclideanSpace.proj (0 : Fin 4) : R4 →L[ℝ] ℝ).smulRight
      ((EuclideanSpace.proj (1 : Fin 4) : R4 →L[ℝ] ℝ).smulRight (a • xi)) +
    (EuclideanSpace.proj (2 : Fin 4) : R4 →L[ℝ] ℝ).smulRight
      ((EuclideanSpace.proj (3 : Fin 4) : R4 →L[ℝ] ℝ).smulRight (b • xi))

theorem coeffMap_apply (a b : ℝ) (x v : R4) :
    coeffMap a b x v = (a * x 0 * v 1 + b * x 2 * v 3) • xi := by
  simp [coeffMap, smul_smul, add_smul]
  congr 1 <;> (congr 1; ring)

theorem exists_abelian_connection (a b : ℝ) :
    ∃ A : Gauge.Connection (𝓡 4) R4 SU2, ∀ x v : R4,
      A x ![v] = (0 : R4 →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ) v + coeffMap a b x v :=
  ConnectionSanity.exists_connection_affine 0 _ fun x v => by
    rw [coeffMap_apply, zero_apply, zero_add]
    exact ConnectionSanity.smul_mem_lieAlgebra ConnectionSanity.diag_mem_lieAlgebra _

/-- The connection `(a x₀ dx₁ + b x₂ dx₃) ξ` on the product bundle over `ℝ⁴`. -/
def model (a b : ℝ) : (MatrixBundleSanity.product (𝓡 4) R4 SU2).Connection :=
  MatrixBundleSanity.ofForm (exists_abelian_connection a b).choose

/-- The member of the cover of the product bundle. -/
def idx : (MatrixBundleSanity.product (𝓡 4) R4 SU2).ι := PUnit.unit

/-- Its curvature is `(a dx₀ ∧ dx₁ + b dx₂ ∧ dx₃) ξ`. -/
theorem curvature_model (a b : ℝ) (x u v : R4) :
    (model a b).curvature idx x ![u, v] =
      (a * (u 0 * v 1 - v 0 * u 1) + b * (u 2 * v 3 - v 2 * u 3)) • xi := by
  rw [model, idx, MatrixBundleSanity.curvature_ofForm]
  refine (ConnectionSanity.curvature_apply_of_affine _
    (exists_abelian_connection a b).choose_spec x u v).trans ?_
  simp only [zero_apply, zero_add, coeffMap_apply]
  rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (a * x 0 * u 1 + b * x 2 * u 3), sub_self,
    add_zero, ← sub_smul]
  congr 1
  ring

/-- The standard basis of `ℝ⁴` as a basis of a tangent space. -/
def stdBasis (x : R4) : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) x) :=
  (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis

/-- The coefficient of `dx_p ∧ dx_q` in the curvature. -/
def coef (a b : ℝ) (p q : Fin 4) : ℝ :=
  if p = 0 ∧ q = 1 then a else if p = 1 ∧ q = 0 then -a else
    if p = 2 ∧ q = 3 then b else if p = 3 ∧ q = 2 then -b else 0

theorem curvature_stdBasis (a b : ℝ) (i : (MatrixBundleSanity.product (𝓡 4) R4 SU2).ι) (x : R4)
    (p q : Fin 4) :
    (model a b).curvature i x ![stdBasis x p, stdBasis x q] = coef a b p q • xi := by
  obtain rfl : i = idx := rfl
  refine (curvature_model a b x _ _).trans ?_
  congr 1
  have h : ∀ r k : Fin 4, (show R4 from stdBasis x r) k = if k = r then 1 else 0 := fun r k => by
    show (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis r k = _
    simp
  rw [h, h, h, h, h, h, h, h]
  fin_cases p <;> fin_cases q <;> simp [coef]

/-- **An example and non-examples.** The connection `(a x₀ dx₁ + b x₂ dx₃) ξ` is anti-self-dual on
oriented Euclidean space exactly when `b = -a`. -/
theorem isAntiSelfDual_model_iff (a b : ℝ) :
    (model a b).IsAntiSelfDual (Manifold.flatMetric R4) (Manifold.Orientation.euclidean 4) ↔
      b = -a := by
  have hB : ∀ (x : R4) (i j : Fin 4), (Manifold.flatMetric R4).inner x (stdBasis x i)
      (stdBasis x j) = if i = j then 1 else 0 := fun x i j =>
    (EuclideanSpace.basisFun (Fin 4) ℝ).inner_eq_ite i j
  have ho : ∀ x : R4, ((stdBasis x).reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation
      = (Manifold.Orientation.euclidean 4).toFun x := fun x => by
    exact Basis.orientation_reindex _ _
  constructor
  · intro h
    obtain ⟨⟨h1, -⟩, -⟩ := Manifold.hodgeStar_two_form_four_values (Manifold.flatMetric R4)
      (Manifold.Orientation.euclidean 4) finrank_euclideanSpace_fin (stdBasis 0) (hB 0) (ho 0)
      ((model a b).curvature idx)
    have h0 := h idx 0 trivial
    rw [h0, ContinuousAlternatingMap.neg_apply, curvature_stdBasis, curvature_stdBasis] at h1
    have h3 := congrFun (congrFun h1 0) 0
    simp [coef, xi, Complex.ext_iff] at h3
    linarith
  · rintro rfl i x -
    obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, ⟨a5, a6⟩⟩ :=
      Manifold.hodgeStar_two_form_four_values (Manifold.flatMetric R4)
        (Manifold.Orientation.euclidean 4) finrank_euclideanSpace_fin (stdBasis x) (hB x) (ho x)
        ((model a (-a)).curvature i)
    have a7 := congrArg Neg.neg a3
    rw [← ContinuousAlternatingMap.apply_pair_swap] at a7
    rw [curvature_stdBasis] at a1 a2 a4 a5 a6 a7
    refine ContinuousAlternatingMap.ext_pair_of_basis (stdBasis x) fun p q hpq => ?_
    rw [ContinuousAlternatingMap.neg_apply, curvature_stdBasis]
    fin_cases p <;> fin_cases q <;> first
      | exact absurd hpq (by decide)
      | exact a1.trans (by simp [coef])
      | exact a2.trans (by simp [coef])
      | exact a4.trans (by simp [coef])
      | exact a5.trans (by simp [coef])
      | exact a6.trans (by simp [coef])
      | exact a7.trans (by simp [coef])

/-- The density of that connection is `2 a² + 2 b²`. -/
theorem curvatureDensity_model (a b : ℝ) (x : R4) :
    (model a b).curvatureDensity (Manifold.flatMetric R4) x = 2 * a ^ 2 + 2 * b ^ 2 := by
  rw [Connection.curvatureDensity_eq_sum_gram (Manifold.flatMetric R4) (model a b)
    (i := idx) trivial (stdBasis x) (G := fun p q => if p = q then 1 else 0)
    (fun p q => by simp [eq_comm]) fun p r => by
      rw [Finset.sum_congr rfl fun q _ => congrArg₂ (· * ·) rfl
        (show (Manifold.flatMetric R4).inner x (stdBasis x q) (stdBasis x r) = if q = r then 1 else 0
          from (EuclideanSpace.basisFun (Fin 4) ℝ).inner_eq_ite q r)]
      simp]
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    if_true, ChartBridge.frobForm_self, curvature_stdBasis]
  simp [Fin.sum_univ_four, Fin.sum_univ_two, coef, xi]
  ring

/-- For that connection `tr (F ∧ F) = -4 a b dx₀ ∧ dx₁ ∧ dx₂ ∧ dx₃`. -/
theorem traceFormSq_model (a b : ℝ) :
    (model a b).traceFormSq 0 e₄ = -4 * a * b := by
  let F : R4 [⋀^Fin 2]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ := (model a b).curvature idx (0 : R4)
  have key : ∀ p q : Fin 4,
      F ![EuclideanSpace.single p 1, EuclideanSpace.single q 1] = coef a b p q • xi := fun p q => by
    refine Eq.trans ?_ (curvature_stdBasis a b idx 0 p q)
    refine congrArg F ?_
    funext k
    fin_cases k <;>
      exact (((EuclideanSpace.basisFun (Fin 4) ℝ).coe_toBasis ▸
        EuclideanSpace.basisFun_apply (Fin 4) ℝ _ :
          (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis _ = _)).symm
  show traceRe 2 (Manifold.wedgeAt F F e₄) = _
  refine (map_wedgeAt_two_two (traceRe 2) F _).trans ?_
  simp only [EnergyQuantization.alt4, EnergyQuantization.alt3, key]
  simp [coef, xi, traceRe, Matrix.trace_fin_two]
  ring

/-- The anti-self-dual case: `tr (F ∧ F)` on the oriented frame is the density. -/
theorem traceFormSq_eq_density (a : ℝ) :
    (model a (-a)).traceFormSq 0 e₄ =
      (model a (-a)).curvatureDensity (Manifold.flatMetric R4) 0 := by
  rw [traceFormSq_model, curvatureDensity_model]
  ring

/-- An anti-self-dual connection which is not flat, and connections which are not anti-self-dual. -/
theorem exists_isAntiSelfDual_not_isFlat :
    ((model 1 (-1)).IsAntiSelfDual (Manifold.flatMetric R4) (Manifold.Orientation.euclidean 4) ∧
      ¬ (model 1 (-1)).IsFlat) ∧
    ¬ (model 1 1).IsAntiSelfDual (Manifold.flatMetric R4) (Manifold.Orientation.euclidean 4) ∧
    ¬ (model 1 0).IsAntiSelfDual (Manifold.flatMetric R4) (Manifold.Orientation.euclidean 4) := by
  refine ⟨⟨(isAntiSelfDual_model_iff 1 (-1)).2 rfl, fun h => ?_⟩,
    fun h => absurd ((isAntiSelfDual_model_iff 1 1).1 h) (by norm_num),
    fun h => absurd ((isAntiSelfDual_model_iff 1 0).1 h) (by norm_num)⟩
  have h1 := curvature_stdBasis 1 (-1) idx 0 0 1
  rw [h idx 0 trivial] at h1
  simpa [coef, xi] using congrFun (congrFun h1.symm 0) 0

section General

variable {M : Type*} [TopologicalSpace M] [ChartedSpace R4 M] [IsManifold (𝓡 4) ∞ M]
  (g : Bundle.ContMDiffRiemannianMetric (𝓡 4) ∞ R4 (fun x : M => TangentSpace (𝓡 4) x))
  (o : Manifold.Orientation (𝓡 4) M)

/-- On the product bundle anti-self-duality is that of the curvature form on the manifold. -/
theorem isAntiSelfDual_ofForm_iff (A : Gauge.Connection (𝓡 4) M SU2) :
    (MatrixBundleSanity.ofForm A).IsAntiSelfDual g o ↔
      Manifold.IsAntiSelfDual g o A.curvature :=
  ⟨fun h => funext fun x => h PUnit.unit x trivial, fun h _ x _ => congrFun h x⟩

/-- A flat connection is anti-self-dual and has density zero. -/
theorem isAntiSelfDual_of_isFlat {N : ℕ}
    {P : MatrixBundle.{w} (𝓡 4) M (Matrix.specialUnitaryGroup (Fin N) ℂ)} (A : P.Connection)
    (h : A.IsFlat) : A.IsAntiSelfDual g o ∧ A.curvatureDensity g = 0 := by
  refine ⟨fun i x hx => ?_, funext fun x => ?_⟩
  · rw [h i x hx, neg_zero]
    refine (Manifold.hodgeStar_congr_at (η' := 0) g o (h i x hx)).trans ?_
    rw [map_zero]
    rfl
  · obtain ⟨i, hi⟩ := P.exists_mem x
    have : Nonempty {k // x ∈ P.baseSet k} := ⟨⟨i, hi⟩⟩
    refine (iSup_congr fun k => ?_).trans ciSup_const
    simp [h k.1 x k.2]

/-- The density is read in any one trivialisation: all give the same value. -/
theorem curvatureDensity_eq_of_mem {N : ℕ}
    {P : MatrixBundle.{w} (𝓡 4) M (Matrix.specialUnitaryGroup (Fin N) ℂ)} (A : P.Connection)
    {i j : P.ι} {x : M} (hi : x ∈ P.baseSet i) (hj : x ∈ P.baseSet j)
    (v w : TangentSpace (𝓡 4) x) :
    ∑ p, ∑ q, ‖A.curvature j x ![v, w] p q‖ ^ 2 = ∑ p, ∑ q, ‖A.curvature i x ![v, w] p q‖ ^ 2 := by
  rw [← ChartBridge.frobForm_self, ← ChartBridge.frobForm_self,
    A.frobForm_curvature_change hi hj]

/-- The density is the same in every orthonormal basis of the tangent space. -/
theorem curvatureDensity_eq_sum_orthonormal {N : ℕ}
    {P : MatrixBundle.{w} (𝓡 4) M (Matrix.specialUnitaryGroup (Fin N) ℂ)} (A : P.Connection)
    {i : P.ι} {x : M} (hi : x ∈ P.baseSet i) (d : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) x))
    (hd : ∀ a b, g.inner x (d a) (d b) = if a = b then 1 else 0) :
    A.curvatureDensity g x =
      2⁻¹ * ∑ a, ∑ b, ∑ p, ∑ q, ‖A.curvature i x ![d a, d b] p q‖ ^ 2 := by
  rw [Connection.curvatureDensity_eq_sum_gram g A hi d
    (G := fun a b => if a = b then (1 : ℝ) else 0) (fun a b => by simp [eq_comm])
    fun a c => by simp [hd]]
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    if_true, ChartBridge.frobForm_self]

/-- For an anti-self-dual connection `tr (F ∧ F)` on a positive orthonormal frame is the density. -/
theorem traceFormSq_eq_curvatureDensity {N : ℕ}
    {P : MatrixBundle.{w} (𝓡 4) M (Matrix.specialUnitaryGroup (Fin N) ℂ)} (A : P.Connection)
    (hA : A.IsAntiSelfDual g o) {x : M} (B : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) x))
    (hB : ∀ a b, g.inner x (B a) (B b) = if a = b then 1 else 0)
    (ho : (B.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x) :
    A.traceFormSq x B = A.curvatureDensity g x := by
  have h : (Matrix.of fun a b => g.inner x (B a) (B b)) = (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
    ext a b
    rw [Matrix.of_apply, hB, Matrix.one_apply]
  rw [Connection.traceFormSq_apply_of_antiSelfDual g hA B ho, h, Matrix.det_one, Real.sqrt_one,
    one_mul]

/-- The form `tr (F ∧ F)` is read in any trivialisation at the point: the choice made in its
definition does not matter. -/
theorem traceFormSq_eq_of_mem {N : ℕ}
    {P : MatrixBundle.{w} (𝓡 4) M (Matrix.specialUnitaryGroup (Fin N) ℂ)} (A : P.Connection)
    {i : P.ι} {x : M} (hi : x ∈ P.baseSet i) (v : Fin (2 + 2) → TangentSpace (𝓡 4) x) :
    A.traceFormSq x v =
      (Manifold.wedgeForms (J := 𝓡 4) (A.curvature i) (A.curvature i) x v).trace.re := by
  have hj : x ∈ P.baseSet (P.exists_mem x).choose := (P.exists_mem x).choose_spec
  have hmul : P.transition i (P.exists_mem x).choose x * P.transition (P.exists_mem x).choose i x =
      1 :=
    (P.transition_mul i _ i x ⟨⟨hi, hj⟩, hi⟩).trans (P.transition_self i x hi)
  let τ : Matrix (Fin N) (Fin N) ℂ →L[ℝ] ℝ :=
    Complex.reCLM.comp (LinearMap.toContinuousLinearMap (Matrix.traceLinearMap (Fin N) ℝ ℂ))
  let F : R4 [⋀^Fin 2]→L[ℝ] Matrix (Fin N) (Fin N) ℂ := A.curvature (P.exists_mem x).choose x
  let F' : R4 [⋀^Fin 2]→L[ℝ] Matrix (Fin N) (Fin N) ℂ := A.curvature i x
  let v' : Fin (2 + 2) → R4 := v
  refine (map_wedgeAt_two_two τ F v').trans (Eq.trans ?_ (map_wedgeAt_two_two τ F' v').symm)
  congr 2
  funext a b c d
  have h := fun y z => A.curvature_change hi hj y z
  show (Matrix.trace (F ![v a, v b] * F ![v c, v d])).re =
    (Matrix.trace (F' ![v a, v b] * F' ![v c, v d])).re
  rw [show F ![v a, v b] = _ from h (v a) (v b), show F ![v c, v d] = _ from h (v c) (v d)]
  simp only [mul_assoc]
  rw [← mul_assoc (P.transition i _ x) (P.transition _ i x), hmul, one_mul, Matrix.trace_mul_comm]
  simp only [mul_assoc, hmul, mul_one]
  rfl

end General

/-! ### The second Chern number -/

section SecondChern

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [CompactSpace M] [T2Space M]

/-- Asking one connection is asking all: each connection of a bundle of number `k` integrates
`tr (F ∧ F)` to `8π² k`. -/
theorem hasSecondChernNumber_iff_forall {N : ℕ}
    (P : MatrixBundle (𝓡 4) M (Matrix.specialUnitaryGroup (Fin N) ℂ))
    (o : Manifold.Orientation (𝓡 4) M) (A : P.Connection) (k : ℤ) :
    P.HasSecondChernNumber o k ↔
      ∀ B : P.Connection, Manifold.integral (𝓡 4) o B.traceFormSq = 8 * Real.pi ^ 2 * k :=
  ⟨fun h B => h.integral_eq B, fun h => ⟨A, h A⟩⟩

/-- The number is unique. -/
theorem hasSecondChernNumber_unique {N : ℕ}
    (P : MatrixBundle (𝓡 4) M (Matrix.specialUnitaryGroup (Fin N) ℂ))
    (o : Manifold.Orientation (𝓡 4) M) {k k' : ℤ} (h : P.HasSecondChernNumber o k)
    (h' : P.HasSecondChernNumber o k') : k = k' :=
  h.unique h'

/-- The form `tr (F ∧ F)` of the constant curvature connection on the torus has integral
`-16π² s`. -/
theorem integral_traceFormSq_flux (s : ℤ) :
    Manifold.integral (𝓡 4) (Manifold.FlatTorus.orientation 4)
        (TorusFlux.connection s).traceFormSq = -(16 * Real.pi ^ 2 * s) :=
  TorusFlux.integral_trace_curvature_sq s (fun q => ((TorusFlux.bundle s).exists_mem q).choose)
    fun q => ((TorusFlux.bundle s).exists_mem q).choose_spec

/-- **The sign and the normalisation.**  The bundle of flux `1`, `s` on the four-torus has second
Chern number `-2 s` and no other. -/
theorem hasSecondChernNumber_flux_iff (s k : ℤ) :
    (TorusFlux.bundle s).HasSecondChernNumber (Manifold.FlatTorus.orientation 4) k ↔
      k = -2 * s := by
  have h : (TorusFlux.bundle s).HasSecondChernNumber (Manifold.FlatTorus.orientation 4) (-2 * s) :=
    ⟨TorusFlux.connection s, by rw [integral_traceFormSq_flux]; push_cast; ring⟩
  exact ⟨fun hk => hk.unique h, fun hk => hk ▸ h⟩

/-- A bundle of second Chern number two, which does not have the number zero. -/
theorem exists_hasSecondChernNumber_two :
    ∃ P : MatrixBundle.{0} (𝓡 4) (Manifold.FlatTorus 4) (Matrix.specialUnitaryGroup (Fin 2) ℂ),
      P.HasSecondChernNumber (Manifold.FlatTorus.orientation 4) 2 ∧
        ¬ P.HasSecondChernNumber (Manifold.FlatTorus.orientation 4) 0 :=
  ⟨TorusFlux.bundle (-1), (hasSecondChernNumber_flux_iff _ _).2 rfl,
    fun h => absurd ((hasSecondChernNumber_flux_iff _ _).1 h) (by norm_num)⟩

/-- The product bundle has the second Chern number zero and no other. -/
theorem hasSecondChernNumber_product_iff {N : ℕ} (o : Manifold.Orientation (𝓡 4) M) (k : ℤ) :
    (MatrixBundleSanity.product (𝓡 4) M (Matrix.specialUnitaryGroup (Fin N) ℂ)).HasSecondChernNumber
        o k ↔ k = 0 := by
  let P := MatrixBundleSanity.product (𝓡 4) M (Matrix.specialUnitaryGroup (Fin N) ℂ)
  let A : P.Connection := MatrixBundleSanity.ofForm
    (Gauge.Connection.trivial (𝓡 4) M (Matrix.specialUnitaryGroup (Fin N) ℂ))
  have hflat : A.IsFlat := MatrixBundleSanity.isFlat_trivial
  have hz : A.traceFormSq = fun _ => 0 := by
    funext x
    have hF : A.curvature (P.exists_mem x).choose x = 0 :=
      hflat _ x (P.exists_mem x).choose_spec
    refine ContinuousAlternatingMap.ext fun v => ?_
    let F : EuclideanSpace ℝ (Fin 4) [⋀^Fin 2]→L[ℝ] Matrix (Fin N) (Fin N) ℂ :=
      A.curvature (P.exists_mem x).choose x
    refine (Gauge.map_wedgeAt_two_two
      (Complex.reCLM.comp (LinearMap.toContinuousLinearMap (Matrix.traceLinearMap (Fin N) ℝ ℂ)))
      F _).trans ?_
    have hF0 : F = 0 := hF
    simp [hF0, Gauge.EnergyQuantization.alt4, Gauge.EnergyQuantization.alt3]
  have h0 : P.HasSecondChernNumber o 0 := ⟨A, by
    rw [hz]
    exact (CechDeRham.integral_zero o).trans (by simp)⟩
  exact ⟨fun h => h.unique h0, fun h => h ▸ h0⟩

/-- The choice of trivialisations in `tr (F ∧ F)` is harmless: any member of the cover at each
point gives the same number. -/
theorem hasSecondChernNumber_iff_of_choice {N : ℕ}
    (P : MatrixBundle.{w} (𝓡 4) M (Matrix.specialUnitaryGroup (Fin N) ℂ))
    (o : Manifold.Orientation (𝓡 4) M) (i : M → P.ι) (hi : ∀ x, x ∈ P.baseSet (i x)) (k : ℤ) :
    P.HasSecondChernNumber o k ↔ ∃ A : P.Connection, Manifold.integral (𝓡 4) o (fun x =>
      (Complex.reCLM.comp (LinearMap.toContinuousLinearMap
        (Matrix.traceLinearMap (Fin N) ℝ ℂ))).compContinuousAlternatingMap
        (Manifold.wedgeForms (J := 𝓡 4) (A.curvature (i x)) (A.curvature (i x)) x)) =
      8 * Real.pi ^ 2 * k :=
  exists_congr fun A => by
    rw [show A.traceFormSq = fun x => (Complex.reCLM.comp (LinearMap.toContinuousLinearMap
      (Matrix.traceLinearMap (Fin N) ℝ ℂ))).compContinuousAlternatingMap
        (Manifold.wedgeForms (J := 𝓡 4) (A.curvature (i x)) (A.curvature (i x)) x) from
      funext fun x => ContinuousAlternatingMap.ext fun v => traceFormSq_eq_of_mem A (hi x) v]

end SecondChern

/-! ### Constant flux on the four-torus -/

/-- **A compact example and non-examples.** On the flat four-torus the connection of flux `1`, `s`
is anti-self-dual exactly for `s = -1`; its bundle then has the number `2`. -/
theorem isAntiSelfDual_flux_iff (s : ℤ) :
    (TorusFlux.connection s).IsAntiSelfDual (Manifold.FlatTorus.metric 4)
      (Manifold.FlatTorus.orientation 4) ↔ s = -1 := by
  constructor
  · intro h
    obtain ⟨c, hc⟩ := TorusFlux.exists_mem_member (0 : Manifold.FlatTorus 4)
    exact (TorusFlux.hodgeStar_curvature_eq_neg_iff s hc).1 (h c _ hc)
  · exact fun h c q hq => (TorusFlux.hodgeStar_curvature_eq_neg_iff s hq).2 h

/-- Its density is `8π² (1 + s²)`: for `s = -1` the energy of the unit torus is `8π²` times the
number `2`. -/
theorem curvatureDensity_flux (s : ℤ) (q : Manifold.FlatTorus 4) :
    (TorusFlux.connection s).curvatureDensity (Manifold.FlatTorus.metric 4) q =
      8 * Real.pi ^ 2 * (1 + (s : ℝ) ^ 2) := by
  obtain ⟨c, hc⟩ := TorusFlux.exists_mem_member q
  have : Nonempty {i // q ∈ (TorusFlux.bundle s).baseSet i} := ⟨⟨c, hc⟩⟩
  refine (iSup_congr fun i => congrArg ((2 : ℝ)⁻¹ * ·)
    (TorusFlux.sum_norm_sq_curvature s i.2)).trans (ciSup_const.trans ?_)
  ring

end Gauge.MatrixBundle.FourManifoldSanity

end
