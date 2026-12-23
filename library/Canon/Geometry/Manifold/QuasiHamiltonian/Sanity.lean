/-
Tests for quasi-Hamiltonian spaces.
-/
import Canon.Geometry.Manifold.QuasiHamiltonian
import Canon.AlgebraicGeometry.CharacterVariety.InvariantFunction.Sanity
import Canon.Lemmas.Gauge.UnitsLieAlgebra
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.ConjugacyClassSpace
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.Criterion
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.DefectModels
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.Double
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.FusionProductSpace
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.Quaternion
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.Translation
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.UnitsForms
import Canon.Lemmas.Geometry.Manifold.LieGroup.WessZuminoForm
import Canon.Lemmas.Manifold.DifferentialForm.WedgeLeibniz
import Canon.Lemmas.Manifold.DifferentialForm.WedgeSmooth
import Canon.Lemmas.Manifold.Parallelizable

/-!
# Tests for quasi-Hamiltonian spaces

Values on the units `Rˣ` of a normed algebra: the Maurer–Cartan forms are `u⁻¹ du` and `du u⁻¹`,
the generating field of conjugation is `ξ u - u ξ`, the Cartan form is
`(1/2) (θ u, [θ v, θ w])`, which is `-1` on `(i, j, k)` for the form `Re (X Y)` of the quaternions.

On the compact group of unit quaternions, with the inner product of imaginary quaternions, the
double, a conjugacy class and a fusion product are quasi-Hamiltonian; fusion has the point as
unit and is associative; reduction by one factor of a product group leaves the other factor.
-/

namespace LieGroup.QuasiHamiltonianSanity

open scoped Manifold ContDiff Quaternion

noncomputable section

section Units

variable {R : Type} [NormedRing R] [CompleteSpace R] [NormedAlgebra ℝ R]

/-- The left Maurer–Cartan form of `Rˣ` is `u⁻¹ du`. -/
theorem leftMaurerCartan_units (u : Rˣ) (v : R) :
    @id R (leftMaurerCartan 𝓘(ℝ, R) u ![v]) = ((u⁻¹ : Rˣ) : R) * v :=
  Units.maurerCartan_apply u v

/-- The right Maurer–Cartan form of `Rˣ` is `du u⁻¹`. -/
theorem rightMaurerCartan_units (u : Rˣ) (v : R) :
    @id R (rightMaurerCartan 𝓘(ℝ, R) u ![v]) = v * ((u⁻¹ : Rˣ) : R) := by
  have h := Units.mfderiv_mul_mul_apply (𝕜 := ℝ) 1 u⁻¹ u v
  have e : (fun k : Rˣ => 1 * k * u⁻¹) = fun k : Rˣ => k * u⁻¹ := funext fun k => by rw [one_mul]
  rw [e] at h
  refine h.trans ?_
  simp
  rfl

/-- For conjugation on `Rˣ` the generating field of `ξ` at `u` is `ξ u - u ξ`, the right-invariant
field minus the left-invariant one. -/
theorem generatingVectorField_conj (u : Rˣ) (ξ : R) :
    letI : MulAction Rˣ Rˣ := MulAction.compHom _ (ConjAct.toConjAct (G := Rˣ)).toMonoidHom
    @id R (generatingVectorField (G := Rˣ) 𝓘(ℝ, R) 𝓘(ℝ, R) ξ u) = ξ * u - u * ξ := by
  show @id R (mfderiv 𝓘(ℝ, R) 𝓘(ℝ, R) (fun g : Rˣ => g * u * g⁻¹) 1 ξ) = _
  have hi : HasFDerivAt (Ring.inverse : R → R) (-ContinuousLinearMap.mulLeftRight ℝ R
      ((1⁻¹ : Rˣ) : R) ((1⁻¹ : Rˣ) : R)) ((1 : Rˣ) : R) := hasFDerivAt_ringInverse 1
  have h := LieGroup.Sanity.hasMFDerivAt_units (1 : Rˣ) (f := fun g : Rˣ => g * u * g⁻¹)
    (g := fun r : R => r * (u : R) * Ring.inverse r) (fun g => by simp)
    (((hasFDerivAt_id _).mul_const' (u : R)).mul' hi)
  rw [h.mfderiv]
  show ((1 : Rˣ) : R) * (u : R) * (-(((1⁻¹ : Rˣ) : R) * ξ * ((1⁻¹ : Rˣ) : R))) +
    ξ * (u : R) * Ring.inverse ((1 : Rˣ) : R) = _
  simp
  abel

/-- For the left multiplication of `Rˣ` on itself the generating field of `ξ` at `u` is `ξ u`. -/
theorem generatingVectorField_mul (u : Rˣ) (ξ : R) :
    @id R (generatingVectorField (G := Rˣ) 𝓘(ℝ, R) 𝓘(ℝ, R) ξ u) = ξ * u := by
  have h := Units.mfderiv_mul_mul_apply (𝕜 := ℝ) 1 u 1 ξ
  have e : (fun k : Rˣ => 1 * k * u) = fun k : Rˣ => k • u := funext fun k => by
    rw [one_mul, smul_eq_mul]
  rw [e] at h
  refine h.trans ?_
  simp
  rfl

/-- For a trivial action the generating fields vanish. -/
theorem generatingVectorField_trivial {F K : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace K] (J : ModelWithCorners ℝ F K) {M : Type} [TopologicalSpace M]
    [ChartedSpace K M] [MulAction Rˣ M] (htriv : ∀ (g : Rˣ) (x : M), g • x = x) (x : M)
    (ξ : R) : generatingVectorField (G := Rˣ) 𝓘(ℝ, R) J ξ x = 0 := by
  show mfderiv 𝓘(ℝ, R) J (fun g : Rˣ => g • x) 1 ξ = 0
  rw [show (fun g : Rˣ => g • x) = fun _ => x from funext fun g => htriv g x, mfderiv_const]
  rfl

end Units

section CartanForm

variable {E H G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace G] [ChartedSpace H G]
  [Group G] [LieGroup I ∞ G] (m : OrthogonalStructure I G)

/-- On three tangent vectors the Cartan form is the antisymmetrisation
`(1/6) ∑ ± (1/2) (θ u, [θ v, θ w])`. -/
theorem cartanThreeForm_apply (g : G) (u v w : TangentSpace I g) :
    m.cartanThreeForm g ![u, v, w] =
      (let θ : TangentSpace I g → E := fun x => mfderiv I I (fun h : G => g⁻¹ * h) g x
      let β : E → E → E := fun a b => lieBracketCLM I G a b
      12⁻¹ * (m.formCLM (θ u) (β (θ v) (θ w) - β (θ w) (θ v)) -
        m.formCLM (θ v) (β (θ u) (θ w) - β (θ w) (θ u)) +
        m.formCLM (θ w) (β (θ u) (θ v) - β (θ v) (θ u)))) := by
  show (12 : ℝ)⁻¹ * (Manifold.wedgeOne I m.formCLM (leftMaurerCartan I)
    (Manifold.wedgeOne I (lieBracketCLM I G) (leftMaurerCartan I) (leftMaurerCartan I)) g
      ![u, v, w]) = _
  rw [Manifold.wedgeOne_apply_two, Manifold.wedgeOne_apply_one, Manifold.wedgeOne_apply_one,
    Manifold.wedgeOne_apply_one]
  rfl

end CartanForm

/-- The form `Re (X Y)` on the Lie algebra of `ℍˣ`. -/
def quatForm : OrthogonalStructure 𝓘(ℝ, ℍ[ℝ]) ℍ[ℝ]ˣ := LieGroup.Sanity.quatOrth

/-- The form `X Y` on the Lie algebra of `ℝˣ`. -/
def realForm : OrthogonalStructure 𝓘(ℝ, ℝ) ℝˣ := LieGroup.Sanity.realOrth

/-- The unit quaternion `i`. -/
def unitI : ℍ[ℝ]ˣ :=
  ⟨Quaternion.ofFour 0 1 0 0, Quaternion.ofFour 0 (-1) 0 0, by ext <;> simp, by ext <;> simp⟩

/-- At `1` the Cartan form of `ℍˣ` takes the value `(1/2) Re (i [j, k]) = -1` on `(i, j, k)`. -/
theorem cartanThreeForm_quaternion :
    quatForm.cartanThreeForm (1 : ℍ[ℝ]ˣ) ![Quaternion.ofFour 0 1 0 0, Quaternion.ofFour 0 0 1 0,
      Quaternion.ofFour 0 0 0 1] = -1 := by
  refine (cartanThreeForm_apply quatForm (1 : ℍ[ℝ]ˣ) (Quaternion.ofFour 0 1 0 0)
    (Quaternion.ofFour 0 0 1 0) (Quaternion.ofFour 0 0 0 1)).trans ?_
  have hθ : ∀ x : ℍ[ℝ],
      (mfderiv 𝓘(ℝ, ℍ[ℝ]) 𝓘(ℝ, ℍ[ℝ]) (fun h : ℍ[ℝ]ˣ => (1 : ℍ[ℝ]ˣ)⁻¹ * h) 1 x : ℍ[ℝ]) = x :=
    fun x => (Units.maurerCartan_apply 1 x).trans (by simp)
  have hβ : ∀ a b : ℍ[ℝ],
      lieBracketCLM 𝓘(ℝ, ℍ[ℝ]) ℍ[ℝ]ˣ a b = a * b - b * a := fun a b =>
    Units.lie_eq_mul_sub_mul (R := ℍ[ℝ]) a b
  have hm : ∀ a b : ℍ[ℝ], quatForm.formCLM a b = (a * b).re := fun _ _ => rfl
  simp only [hθ, hβ, hm]
  norm_num [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]

/-- On the abelian group `ℝˣ` the Cartan form vanishes. -/
theorem cartanThreeForm_real (g : ℝˣ) (u v w : ℝ) :
    realForm.cartanThreeForm g ![u, v, w] = 0 := by
  refine (cartanThreeForm_apply realForm g u v w).trans ?_
  have hβ : ∀ a b : ℝ, lieBracketCLM 𝓘(ℝ, ℝ) ℝˣ a b = 0 := fun a b =>
    Units.lie_real_eq_zero a b
  have key : ∀ p q r : ℝ, 12⁻¹ *
      (realForm.formCLM p (lieBracketCLM 𝓘(ℝ, ℝ) ℝˣ q r - lieBracketCLM 𝓘(ℝ, ℝ) ℝˣ r q) -
        realForm.formCLM q (lieBracketCLM 𝓘(ℝ, ℝ) ℝˣ p r - lieBracketCLM 𝓘(ℝ, ℝ) ℝˣ r p) +
        realForm.formCLM r (lieBracketCLM 𝓘(ℝ, ℝ) ℝˣ p q - lieBracketCLM 𝓘(ℝ, ℝ) ℝˣ q p)) =
      (0 : ℝ) := fun p q r => by
    simp [hβ]
  exact key _ _ _

/-- The orthogonal sum adds the values of the two forms. -/
theorem prod_form (X Y : ℍ[ℝ]) (x y : ℝ) :
    (quatForm.prod realForm).form (X, x) (Y, y) = (X * Y).re + x * y :=
  rfl

/-- The two factors are orthogonal in the orthogonal sum. -/
theorem prod_form_cross (X : ℍ[ℝ]) (y : ℝ) :
    (quatForm.prod realForm).form (X, (0 : ℝ)) ((0 : ℍ[ℝ]), y) = 0 := by
  rw [prod_form]
  simp

/-- The sum of two copies of the form `X Y` takes the value `2` on `(1, 1)`: no sign is changed. -/
theorem prod_form_one_one :
    ∀ (m : OrthogonalStructure 𝓘(ℝ, ℝ) ℝˣ), (∀ X Y : ℝ, m.form X Y = X * Y) →
      (m.prod m).form ((1 : ℝ), (1 : ℝ)) ((1 : ℝ), (1 : ℝ)) = 2 := by
  intro m hm
  show m.form (1 : ℝ) (1 : ℝ) + m.form (1 : ℝ) (1 : ℝ) = 2
  rw [hm]
  norm_num

/-- The fusion form adds to a two-form a term that does not depend on it. -/
theorem fusionForm_eq_add {E H G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace G]
    [ChartedSpace H G] [Group G] [LieGroup I ∞ G] (m : OrthogonalStructure I G) {F K : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K] (J : ModelWithCorners ℝ F K)
    {M : Type} [TopologicalSpace M] [ChartedSpace K M] [IsManifold J ∞ M]
    (σ : (x : M) → TangentSpace J x [⋀^Fin 2]→L[ℝ] ℝ) (Φ₁ Φ₂ : M → G) :
    m.fusionForm J σ Φ₁ Φ₂ = σ + m.fusionForm J 0 Φ₁ Φ₂ :=
  congrArg (σ + ·) (zero_add _).symm

/-- On `ℍˣ × ℍˣ`, with the projections as maps, the fusion form of the zero form at `(a, b)` on
`u` and `v` is `(1/2) Re ((a⁻¹ u₁) (v₂ b⁻¹) - (a⁻¹ v₁) (u₂ b⁻¹))`. -/
theorem fusionForm_quaternion (m : OrthogonalStructure 𝓘(ℝ, ℍ[ℝ]) ℍ[ℝ]ˣ)
    (hm : ∀ X Y : ℍ[ℝ], m.form X Y = (X * Y).re) (a b : ℍ[ℝ]ˣ) (u v : ℍ[ℝ] × ℍ[ℝ]) :
    m.fusionForm (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])) 0 (fun p : ℍ[ℝ]ˣ × ℍ[ℝ]ˣ => p.1)
        (fun p => p.2) (a, b) ![u, v] =
      1 / 2 * ((((a⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ]) * u.1 * (v.2 * ((b⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ]))).re -
        (((a⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ]) * v.1 * (u.2 * ((b⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ]))).re) := by
  show (0 : ℝ) + (1 / 2 : ℝ) * Manifold.wedgeOne (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])) m.formCLM
    (Manifold.pullback _ 𝓘(ℝ, ℍ[ℝ]) (fun p : ℍ[ℝ]ˣ × ℍ[ℝ]ˣ => p.1) (leftMaurerCartan 𝓘(ℝ, ℍ[ℝ])))
    (Manifold.pullback _ 𝓘(ℝ, ℍ[ℝ]) (fun p : ℍ[ℝ]ˣ × ℍ[ℝ]ˣ => p.2) (rightMaurerCartan 𝓘(ℝ, ℍ[ℝ])))
    (a, b) _ = _
  erw [Manifold.wedgeOne_apply_one]
  have h1 : ∀ x : ℍ[ℝ] × ℍ[ℝ], @id ℍ[ℝ] (Manifold.pullback (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ]))
      𝓘(ℝ, ℍ[ℝ]) (fun p : ℍ[ℝ]ˣ × ℍ[ℝ]ˣ => p.1) (leftMaurerCartan 𝓘(ℝ, ℍ[ℝ])) (a, b)
      ![x]) = ((a⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ]) * x.1 := fun x => by
    refine Eq.trans ?_ (leftMaurerCartan_units a x.1)
    show leftMaurerCartan 𝓘(ℝ, ℍ[ℝ]) a (fun i => mfderiv _ _
      (fun p : ℍ[ℝ]ˣ × ℍ[ℝ]ˣ => p.1) (a, b) (![x] i)) = _
    refine congrArg _ (funext fun i => ?_)
    fin_cases i
    rw [show (fun p : ℍ[ℝ]ˣ × ℍ[ℝ]ˣ => p.1) = Prod.fst from rfl, mfderiv_fst]
    rfl
  have h2 : ∀ x : ℍ[ℝ] × ℍ[ℝ], @id ℍ[ℝ] (Manifold.pullback (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ]))
      𝓘(ℝ, ℍ[ℝ]) (fun p : ℍ[ℝ]ˣ × ℍ[ℝ]ˣ => p.2) (rightMaurerCartan 𝓘(ℝ, ℍ[ℝ])) (a, b)
      ![x]) = x.2 * ((b⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ]) := fun x => by
    refine Eq.trans ?_ (rightMaurerCartan_units b x.2)
    show rightMaurerCartan 𝓘(ℝ, ℍ[ℝ]) b (fun i => mfderiv _ _
      (fun p : ℍ[ℝ]ˣ × ℍ[ℝ]ˣ => p.2) (a, b) (![x] i)) = _
    refine congrArg _ (funext fun i => ?_)
    fin_cases i
    rw [show (fun p : ℍ[ℝ]ˣ × ℍ[ℝ]ˣ => p.2) = Prod.snd from rfl, mfderiv_snd]
    rfl
  have key : ∀ (P₁ P₂ : ℍ[ℝ] × ℍ[ℝ] → ℍ[ℝ]),
      (∀ x, P₁ x = ((a⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ]) * x.1) →
      (∀ x, P₂ x = x.2 * ((b⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ])) →
      (0 : ℝ) + 1 / 2 * (m.formCLM (P₁ u) (P₂ v) - m.formCLM (P₁ v) (P₂ u)) =
        1 / 2 * ((((a⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ]) * u.1 * (v.2 * ((b⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ]))).re -
          (((a⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ]) * v.1 * (u.2 * ((b⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ]))).re) := fun P₁ P₂ e₁ e₂ => by
    rw [zero_add, ← e₁, ← e₁, ← e₂, ← e₂]
    exact congrArg₂ (fun s t : ℝ => 1 / 2 * (s - t)) (hm _ _) (hm _ _)
  exact key
    (fun x => @id ℍ[ℝ] (Manifold.pullback (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])) 𝓘(ℝ, ℍ[ℝ])
      (fun p : ℍ[ℝ]ˣ × ℍ[ℝ]ˣ => p.1) (leftMaurerCartan 𝓘(ℝ, ℍ[ℝ])) (a, b) ![x]))
    (fun x => @id ℍ[ℝ] (Manifold.pullback (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])) 𝓘(ℝ, ℍ[ℝ])
      (fun p : ℍ[ℝ]ˣ × ℍ[ℝ]ˣ => p.2) (rightMaurerCartan 𝓘(ℝ, ℍ[ℝ])) (a, b) ![x])) h1 h2

/-- The product of the inner products of the factors of `ℍˣ × ℍˣ`. -/
def quatPairForm : OrthogonalStructure (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])) (ℍ[ℝ]ˣ × ℍ[ℝ]ˣ) :=
  quatForm.prod quatForm

/-- The action `(g₁, g₂) • (a, b) = (g₁ a g₂⁻¹, g₂ b g₁⁻¹)` of `G × G` on the double. -/
@[instance_reducible]
def doubleAction : MulAction (ℍ[ℝ]ˣ × ℍ[ℝ]ˣ) (ℍ[ℝ]ˣ × ℍ[ℝ]ˣ) where
  smul g p := (g.1 * p.1 * g.2⁻¹, g.2 * p.2 * g.1⁻¹)
  one_smul p := by
    show ((1 : ℍ[ℝ]ˣ) * p.1 * 1⁻¹, (1 : ℍ[ℝ]ˣ) * p.2 * 1⁻¹) = p
    simp
  mul_smul g h p := by
    show (g.1 * h.1 * p.1 * (g.2 * h.2)⁻¹, g.2 * h.2 * p.2 * (g.1 * h.1)⁻¹) =
      (g.1 * (h.1 * p.1 * h.2⁻¹) * g.2⁻¹, g.2 * (h.2 * p.2 * h.1⁻¹) * g.1⁻¹)
    simp [mul_assoc]

/-- The two-form `(1/2) (a^*θ, b^*θ̄) + (1/2) (a^*θ̄, b^*θ)` of the double. -/
def doubleForm : (p : ℍ[ℝ]ˣ × ℍ[ℝ]ˣ) →
    TangentSpace (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])) p [⋀^Fin 2]→L[ℝ] ℝ :=
  (1 / 2 : ℝ) •
    (Manifold.wedgeOne _ quatForm.formCLM
        (Manifold.pullback _ 𝓘(ℝ, ℍ[ℝ]) Prod.fst (leftMaurerCartan 𝓘(ℝ, ℍ[ℝ])))
        (Manifold.pullback _ 𝓘(ℝ, ℍ[ℝ]) Prod.snd (rightMaurerCartan 𝓘(ℝ, ℍ[ℝ]))) +
      Manifold.wedgeOne _ quatForm.formCLM
        (Manifold.pullback _ 𝓘(ℝ, ℍ[ℝ]) Prod.fst (rightMaurerCartan 𝓘(ℝ, ℍ[ℝ])))
        (Manifold.pullback _ 𝓘(ℝ, ℍ[ℝ]) Prod.snd (leftMaurerCartan 𝓘(ℝ, ℍ[ℝ]))))

/-- The moment map `(a, b) ↦ (a b, a⁻¹ b⁻¹)` of the double. -/
def doubleMoment (p : ℍ[ℝ]ˣ × ℍ[ℝ]ˣ) : ℍ[ℝ]ˣ × ℍ[ℝ]ˣ := (p.1 * p.2, p.1⁻¹ * p.2⁻¹)

/-- The derivative of the inversion of the units is `v ↦ -u⁻¹ v u⁻¹`. -/
theorem mfderiv_inv_units (u : ℍ[ℝ]ˣ) (v : ℍ[ℝ]) :
    @id ℍ[ℝ] (mfderiv 𝓘(ℝ, ℍ[ℝ]) 𝓘(ℝ, ℍ[ℝ]) (fun g : ℍ[ℝ]ˣ => g⁻¹) u v) =
      -(((u⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ]) * v * ((u⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ])) := by
  have h := LieGroup.Sanity.hasMFDerivAt_units u (f := fun g : ℍ[ℝ]ˣ => g⁻¹)
    (g := (Ring.inverse : ℍ[ℝ] → ℍ[ℝ])) (fun g => by simp) (hasFDerivAt_ringInverse u)
  rw [h.mfderiv]
  show -(ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] _ _ v) = _
  rw [ContinuousLinearMap.mulLeftRight_apply]

/-- Values of a pulled back one-form of the first factor. -/
theorem pullback_fst_apply (η : (u : ℍ[ℝ]ˣ) → TangentSpace 𝓘(ℝ, ℍ[ℝ]) u [⋀^Fin 1]→L[ℝ] ℍ[ℝ])
    (p : ℍ[ℝ]ˣ × ℍ[ℝ]ˣ) (v : ℍ[ℝ] × ℍ[ℝ]) :
    Manifold.pullback (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])) 𝓘(ℝ, ℍ[ℝ]) Prod.fst η p ![v] =
      η p.1 ![v.1] := by
  refine congrArg (η p.1) (funext fun i => ?_)
  fin_cases i
  rw [mfderiv_fst]
  rfl

/-- Values of a pulled back one-form of the second factor. -/
theorem pullback_snd_apply (η : (u : ℍ[ℝ]ˣ) → TangentSpace 𝓘(ℝ, ℍ[ℝ]) u [⋀^Fin 1]→L[ℝ] ℍ[ℝ])
    (p : ℍ[ℝ]ˣ × ℍ[ℝ]ˣ) (v : ℍ[ℝ] × ℍ[ℝ]) :
    Manifold.pullback (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])) 𝓘(ℝ, ℍ[ℝ]) Prod.snd η p ![v] =
      η p.2 ![v.2] := by
  refine congrArg (η p.2) (funext fun i => ?_)
  fin_cases i
  rw [mfderiv_snd]
  rfl

/-- Values of a pulled back two-form of the first factor. -/
theorem pullback_fst_apply_two
    (η : (u : ℍ[ℝ]ˣ) → TangentSpace 𝓘(ℝ, ℍ[ℝ]) u [⋀^Fin 2]→L[ℝ] ℍ[ℝ])
    (p : ℍ[ℝ]ˣ × ℍ[ℝ]ˣ) (v w : ℍ[ℝ] × ℍ[ℝ]) :
    Manifold.pullback (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])) 𝓘(ℝ, ℍ[ℝ]) Prod.fst η p ![v, w] =
      η p.1 ![v.1, w.1] := by
  refine congrArg (η p.1) (funext fun i => ?_)
  fin_cases i <;> (rw [mfderiv_fst]; rfl)

/-- Values of a pulled back two-form of the second factor. -/
theorem pullback_snd_apply_two
    (η : (u : ℍ[ℝ]ˣ) → TangentSpace 𝓘(ℝ, ℍ[ℝ]) u [⋀^Fin 2]→L[ℝ] ℍ[ℝ])
    (p : ℍ[ℝ]ˣ × ℍ[ℝ]ˣ) (v w : ℍ[ℝ] × ℍ[ℝ]) :
    Manifold.pullback (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])) 𝓘(ℝ, ℍ[ℝ]) Prod.snd η p ![v, w] =
      η p.2 ![v.2, w.2] := by
  refine congrArg (η p.2) (funext fun i => ?_)
  fin_cases i <;> (rw [mfderiv_snd]; rfl)

/-- The value of the two-form of the double, in the coordinates `A = a⁻¹`, `B = b⁻¹`. -/
theorem doubleForm_apply (p : ℍ[ℝ]ˣ × ℍ[ℝ]ˣ) (v w : ℍ[ℝ] × ℍ[ℝ]) :
    doubleForm p ![v, w] =
      (let A : ℍ[ℝ] := ((p.1⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ])
      let B : ℍ[ℝ] := ((p.2⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ])
      1 / 2 * ((A * v.1 * (w.2 * B)).re - (A * w.1 * (v.2 * B)).re +
        ((v.1 * A * (B * w.2)).re - (w.1 * A * (B * v.2)).re))) := by
  show (1 / 2 : ℝ) * (Manifold.wedgeOne _ _ _ _ p _ + Manifold.wedgeOne _ _ _ _ p _) = _
  erw [Manifold.wedgeOne_apply_one, Manifold.wedgeOne_apply_one]
  have key : ∀ {a b c d a' b' c' d' : ℍ[ℝ]} {A B C D A' B' C' D' : ℍ[ℝ]},
      a = A → b = B → c = C → d = D → a' = A' → b' = B' → c' = C' → d' = D' →
      1 / 2 * (quatForm.formCLM a b - quatForm.formCLM c d +
          (quatForm.formCLM a' b' - quatForm.formCLM c' d')) =
        1 / 2 * ((A * B).re - (C * D).re + ((A' * B').re - (C' * D').re)) := by
    intros
    subst_vars
    rfl
  exact key ((pullback_fst_apply _ p v).trans (leftMaurerCartan_units p.1 v.1))
    ((pullback_snd_apply _ p w).trans (rightMaurerCartan_units p.2 w.2))
    ((pullback_fst_apply _ p w).trans (leftMaurerCartan_units p.1 w.1))
    ((pullback_snd_apply _ p v).trans (rightMaurerCartan_units p.2 v.2))
    ((pullback_fst_apply _ p v).trans (rightMaurerCartan_units p.1 v.1))
    ((pullback_snd_apply _ p w).trans (leftMaurerCartan_units p.2 w.2))
    ((pullback_fst_apply _ p w).trans (rightMaurerCartan_units p.1 w.1))
    ((pullback_snd_apply _ p v).trans (leftMaurerCartan_units p.2 v.2))

/-- The derivative of the moment map of the double. -/
theorem mfderiv_doubleMoment (p : ℍ[ℝ]ˣ × ℍ[ℝ]ˣ) (v : ℍ[ℝ] × ℍ[ℝ]) :
    @id (ℍ[ℝ] × ℍ[ℝ]) (mfderiv (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])) (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ]))
        doubleMoment p v) =
      (let a : ℍ[ℝ] := (p.1 : ℍ[ℝ])
      let b : ℍ[ℝ] := (p.2 : ℍ[ℝ])
      let A : ℍ[ℝ] := ((p.1⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ])
      let B : ℍ[ℝ] := ((p.2⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ])
      (v.1 * b + a * v.2, -(A * v.1 * A) * B + A * -(B * v.2 * B))) := by
  let II := 𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])
  have hf : MDifferentiableAt II 𝓘(ℝ, ℍ[ℝ]) (Prod.fst : ℍ[ℝ]ˣ × ℍ[ℝ]ˣ → ℍ[ℝ]ˣ) p :=
    mdifferentiableAt_fst
  have hs : MDifferentiableAt II 𝓘(ℝ, ℍ[ℝ]) (Prod.snd : ℍ[ℝ]ˣ × ℍ[ℝ]ˣ → ℍ[ℝ]ˣ) p :=
    mdifferentiableAt_snd
  have hfi : MDifferentiableAt II 𝓘(ℝ, ℍ[ℝ]) (fun q : ℍ[ℝ]ˣ × ℍ[ℝ]ˣ => q.1⁻¹) p :=
    (contMDiff_fst.inv : ContMDiff II 𝓘(ℝ, ℍ[ℝ]) ∞
      (fun q : ℍ[ℝ]ˣ × ℍ[ℝ]ˣ => q.1⁻¹)).mdifferentiableAt (by simp)
  have hsi : MDifferentiableAt II 𝓘(ℝ, ℍ[ℝ]) (fun q : ℍ[ℝ]ˣ × ℍ[ℝ]ˣ => q.2⁻¹) p :=
    (contMDiff_snd.inv : ContMDiff II 𝓘(ℝ, ℍ[ℝ]) ∞
      (fun q : ℍ[ℝ]ˣ × ℍ[ℝ]ˣ => q.2⁻¹)).mdifferentiableAt (by simp)
  have hinv : ∀ u : ℍ[ℝ]ˣ, MDifferentiableAt 𝓘(ℝ, ℍ[ℝ]) 𝓘(ℝ, ℍ[ℝ]) (fun g : ℍ[ℝ]ˣ => g⁻¹) u :=
    fun u => (contMDiff_id.inv : ContMDiff 𝓘(ℝ, ℍ[ℝ]) 𝓘(ℝ, ℍ[ℝ]) ∞
      (fun g : ℍ[ℝ]ˣ => g⁻¹)).mdifferentiableAt (by simp)
  have h₁ : @id ℍ[ℝ] (mfderiv II 𝓘(ℝ, ℍ[ℝ]) (fun q : ℍ[ℝ]ˣ × ℍ[ℝ]ˣ => q.1 * q.2) p v) =
      v.1 * (p.2 : ℍ[ℝ]) + (p.1 : ℍ[ℝ]) * v.2 := by
    refine (mfderiv_mul_apply' hf hs v).trans (congrArg₂ (· + ·) ?_ ?_)
    · refine (Units.mfderiv_mul_mul_apply (𝕜 := ℝ) 1 p.2 p.1 _).trans ?_
      rw [mfderiv_fst]
      show ((1 : ℍ[ℝ]ˣ) : ℍ[ℝ]) * v.1 * (p.2 : ℍ[ℝ]) = _
      rw [Units.val_one, one_mul]
    · refine (Units.mfderiv_mul_mul_apply (𝕜 := ℝ) p.1 1 p.2 _).trans ?_
      rw [mfderiv_snd]
      show (p.1 : ℍ[ℝ]) * v.2 * ((1 : ℍ[ℝ]ˣ) : ℍ[ℝ]) = _
      rw [Units.val_one, mul_one]
  have hA : @id ℍ[ℝ] (mfderiv II 𝓘(ℝ, ℍ[ℝ]) (fun q : ℍ[ℝ]ˣ × ℍ[ℝ]ˣ => q.1⁻¹) p v) =
      -(((p.1⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ]) * v.1 * ((p.1⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ])) := by
    have h := mfderiv_comp_apply (g := fun g : ℍ[ℝ]ˣ => g⁻¹)
      (f := (Prod.fst : ℍ[ℝ]ˣ × ℍ[ℝ]ˣ → ℍ[ℝ]ˣ)) p (hinv p.1) hf v
    refine h.trans ?_
    rw [mfderiv_fst]
    exact mfderiv_inv_units p.1 v.1
  have hB : @id ℍ[ℝ] (mfderiv II 𝓘(ℝ, ℍ[ℝ]) (fun q : ℍ[ℝ]ˣ × ℍ[ℝ]ˣ => q.2⁻¹) p v) =
      -(((p.2⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ]) * v.2 * ((p.2⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ])) := by
    have h := mfderiv_comp_apply (g := fun g : ℍ[ℝ]ˣ => g⁻¹)
      (f := (Prod.snd : ℍ[ℝ]ˣ × ℍ[ℝ]ˣ → ℍ[ℝ]ˣ)) p (hinv p.2) hs v
    refine h.trans ?_
    rw [mfderiv_snd]
    exact mfderiv_inv_units p.2 v.2
  have h₂ : @id ℍ[ℝ] (mfderiv II 𝓘(ℝ, ℍ[ℝ]) (fun q : ℍ[ℝ]ˣ × ℍ[ℝ]ˣ => q.1⁻¹ * q.2⁻¹) p v) =
      -(((p.1⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ]) * v.1 * ((p.1⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ])) *
          ((p.2⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ]) +
        ((p.1⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ]) *
          -(((p.2⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ]) * v.2 * ((p.2⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ])) := by
    refine (mfderiv_mul_apply' hfi hsi v).trans (congrArg₂ (· + ·) ?_ ?_)
    · refine (Units.mfderiv_mul_mul_apply (𝕜 := ℝ) 1 p.2⁻¹ p.1⁻¹ _).trans ?_
      refine congrArg (· * ((p.2⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ])) (Eq.trans ?_ hA)
      exact one_mul (_ : ℍ[ℝ])
    · refine (Units.mfderiv_mul_mul_apply (𝕜 := ℝ) p.1⁻¹ 1 p.2⁻¹ _).trans ?_
      refine Eq.trans (mul_one (_ : ℍ[ℝ])) ?_
      exact congrArg (((p.1⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ]) * ·) hB
  show @id (ℍ[ℝ] × ℍ[ℝ]) (mfderiv II II
    (fun q : ℍ[ℝ]ˣ × ℍ[ℝ]ˣ => (q.1 * q.2, q.1⁻¹ * q.2⁻¹)) p v) = _
  erw [mfderiv_prodMk
    ((contMDiff_fst.mul contMDiff_snd : ContMDiff II 𝓘(ℝ, ℍ[ℝ]) ∞
      fun q : ℍ[ℝ]ˣ × ℍ[ℝ]ˣ => q.1 * q.2).mdifferentiableAt (by simp))
    ((contMDiff_fst.inv.mul contMDiff_snd.inv : ContMDiff II 𝓘(ℝ, ℍ[ℝ]) ∞
      fun q : ℍ[ℝ]ˣ × ℍ[ℝ]ˣ => q.1⁻¹ * q.2⁻¹).mdifferentiableAt (by simp))]
  exact Prod.ext h₁ h₂

/-- The left Maurer–Cartan form of `ℍˣ × ℍˣ` is that of each factor. -/
theorem leftMaurerCartan_pair (q : ℍ[ℝ]ˣ × ℍ[ℝ]ˣ) (v : ℍ[ℝ] × ℍ[ℝ]) :
    @id (ℍ[ℝ] × ℍ[ℝ]) (leftMaurerCartan (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])) q ![v]) =
      (((q.1⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ]) * v.1, ((q.2⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ]) * v.2) := by
  show @id (ℍ[ℝ] × ℍ[ℝ]) (mfderiv (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])) (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ]))
    (Prod.map (fun h : ℍ[ℝ]ˣ => q.1⁻¹ * h) fun h : ℍ[ℝ]ˣ => q.2⁻¹ * h) q v) = _
  rw [mfderiv_prodMap (mdifferentiableAt_const_mul q.1⁻¹ q.1)
    (mdifferentiableAt_const_mul q.2⁻¹ q.2)]
  exact Prod.ext (leftMaurerCartan_units q.1 v.1) (leftMaurerCartan_units q.2 v.2)

/-- The right Maurer–Cartan form of `ℍˣ × ℍˣ` is that of each factor. -/
theorem rightMaurerCartan_pair (q : ℍ[ℝ]ˣ × ℍ[ℝ]ˣ) (v : ℍ[ℝ] × ℍ[ℝ]) :
    @id (ℍ[ℝ] × ℍ[ℝ]) (rightMaurerCartan (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])) q ![v]) =
      (v.1 * ((q.1⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ]), v.2 * ((q.2⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ])) := by
  show @id (ℍ[ℝ] × ℍ[ℝ]) (mfderiv (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])) (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ]))
    (Prod.map (fun h : ℍ[ℝ]ˣ => h * q.1⁻¹) fun h : ℍ[ℝ]ˣ => h * q.2⁻¹) q v) = _
  rw [mfderiv_prodMap (mdifferentiableAt_mul_const q.1⁻¹ q.1)
    (mdifferentiableAt_mul_const q.2⁻¹ q.2)]
  exact Prod.ext (rightMaurerCartan_units q.1 v.1) (rightMaurerCartan_units q.2 v.2)

/-- The bracket of the Lie algebra of `ℍˣ × ℍˣ` is the commutator in each factor. -/
theorem lie_pair (x y : ℍ[ℝ] × ℍ[ℝ]) :
    lieBracketCLM (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])) (ℍ[ℝ]ˣ × ℍ[ℝ]ˣ) x y =
      (x.1 * y.1 - y.1 * x.1, x.2 * y.2 - y.2 * x.2) := by
  let II := 𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])
  have h1 : ∀ c : ℍ[ℝ] × ℍ[ℝ],
      algebraDeriv II ((Units.coeHom ℍ[ℝ]).comp (MonoidHom.fst ℍ[ℝ]ˣ ℍ[ℝ]ˣ)) c = c.1 := fun c => by
    have h := ((Units.hasMFDerivAt_val (𝕜 := ℝ) (1 : ℍ[ℝ]ˣ)).comp (1 : ℍ[ℝ]ˣ × ℍ[ℝ]ˣ)
      (hasMFDerivAt_fst (I := 𝓘(ℝ, ℍ[ℝ])) (I' := 𝓘(ℝ, ℍ[ℝ])) (1 : ℍ[ℝ]ˣ × ℍ[ℝ]ˣ))).mfderiv
    show mfderiv II 𝓘(ℝ, ℍ[ℝ]) (Units.val ∘ Prod.fst) 1 c = c.1
    rw [h]
    rfl
  have h2 : ∀ c : ℍ[ℝ] × ℍ[ℝ],
      algebraDeriv II ((Units.coeHom ℍ[ℝ]).comp (MonoidHom.snd ℍ[ℝ]ˣ ℍ[ℝ]ˣ)) c = c.2 := fun c => by
    have h := ((Units.hasMFDerivAt_val (𝕜 := ℝ) (1 : ℍ[ℝ]ˣ)).comp (1 : ℍ[ℝ]ˣ × ℍ[ℝ]ˣ)
      (hasMFDerivAt_snd (I := 𝓘(ℝ, ℍ[ℝ])) (I' := 𝓘(ℝ, ℍ[ℝ])) (1 : ℍ[ℝ]ˣ × ℍ[ℝ]ˣ))).mfderiv
    show mfderiv II 𝓘(ℝ, ℍ[ℝ]) (Units.val ∘ Prod.snd) 1 c = c.2
    rw [h]
    rfl
  refine Prod.ext ?_ ?_
  · have h := algebraDeriv_lie (I := II) ((Units.coeHom ℍ[ℝ]).comp (MonoidHom.fst ℍ[ℝ]ˣ ℍ[ℝ]ˣ))
      (Units.contMDiff_val.comp contMDiff_fst :
        ContMDiff II 𝓘(ℝ, ℍ[ℝ]) ∞ fun q : ℍ[ℝ]ˣ × ℍ[ℝ]ˣ => (q.1 : ℍ[ℝ])) x y
    rw [h1, h1] at h
    exact (h1 _).symm.trans h
  · have h := algebraDeriv_lie (I := II) ((Units.coeHom ℍ[ℝ]).comp (MonoidHom.snd ℍ[ℝ]ˣ ℍ[ℝ]ˣ))
      (Units.contMDiff_val.comp contMDiff_snd :
        ContMDiff II 𝓘(ℝ, ℍ[ℝ]) ∞ fun q : ℍ[ℝ]ˣ × ℍ[ℝ]ˣ => (q.2 : ℍ[ℝ])) x y
    rw [h2, h2] at h
    exact (h2 _).symm.trans h

/-- The product rule for maps from the double to `ℍˣ`. -/
theorem mfderiv_mul_pair {f g : ℍ[ℝ]ˣ × ℍ[ℝ]ˣ → ℍ[ℝ]ˣ}
    (hf : ContMDiff (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])) 𝓘(ℝ, ℍ[ℝ]) ∞ f)
    (hg : ContMDiff (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])) 𝓘(ℝ, ℍ[ℝ]) ∞ g)
    (p : ℍ[ℝ]ˣ × ℍ[ℝ]ˣ) (v : ℍ[ℝ] × ℍ[ℝ]) :
    @id ℍ[ℝ] (mfderiv (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])) 𝓘(ℝ, ℍ[ℝ]) (fun q => f q * g q) p v) =
      @id ℍ[ℝ] (mfderiv (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])) 𝓘(ℝ, ℍ[ℝ]) f p v) * (g p : ℍ[ℝ]) +
        (f p : ℍ[ℝ]) * @id ℍ[ℝ] (mfderiv (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])) 𝓘(ℝ, ℍ[ℝ]) g p v) := by
  refine (mfderiv_mul_apply' (hf.mdifferentiableAt (by simp)) (hg.mdifferentiableAt (by simp))
    v).trans (congrArg₂ (· + ·) ?_ ?_)
  · refine (Units.mfderiv_mul_mul_apply (𝕜 := ℝ) 1 (g p) (f p) _).trans ?_
    exact congrArg (· * (g p : ℍ[ℝ])) (one_mul (_ : ℍ[ℝ]))
  · exact (Units.mfderiv_mul_mul_apply (𝕜 := ℝ) (f p) 1 (g p) _).trans (mul_one (_ : ℍ[ℝ]))

/-- The derivative of the inverse of a map from the double to `ℍˣ`. -/
theorem mfderiv_inv_pair {f : ℍ[ℝ]ˣ × ℍ[ℝ]ˣ → ℍ[ℝ]ˣ}
    (hf : ContMDiff (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])) 𝓘(ℝ, ℍ[ℝ]) ∞ f)
    (p : ℍ[ℝ]ˣ × ℍ[ℝ]ˣ) (v : ℍ[ℝ] × ℍ[ℝ]) :
    @id ℍ[ℝ] (mfderiv (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])) 𝓘(ℝ, ℍ[ℝ]) (fun q => (f q)⁻¹) p v) =
      -(((f p)⁻¹ : ℍ[ℝ]ˣ) * @id ℍ[ℝ] (mfderiv (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])) 𝓘(ℝ, ℍ[ℝ]) f p v) *
        ((f p)⁻¹ : ℍ[ℝ]ˣ)) := by
  have h := mfderiv_comp_apply (g := fun g : ℍ[ℝ]ˣ => g⁻¹) (f := f) p
    ((contMDiff_id.inv : ContMDiff 𝓘(ℝ, ℍ[ℝ]) 𝓘(ℝ, ℍ[ℝ]) ∞
      (fun g : ℍ[ℝ]ˣ => g⁻¹)).mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp)) v
  exact h.trans (mfderiv_inv_units (f p) _)

/-- The generating field of `(ξ₁, ξ₂)` on the double is `(ξ₁ a - a ξ₂, ξ₂ b - b ξ₁)`. -/
theorem generatingVectorField_double (p : ℍ[ℝ]ˣ × ℍ[ℝ]ˣ) (ξ : ℍ[ℝ] × ℍ[ℝ]) :
    letI := doubleAction
    @id (ℍ[ℝ] × ℍ[ℝ]) (generatingVectorField (G := ℍ[ℝ]ˣ × ℍ[ℝ]ˣ)
        (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])) (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])) ξ p) =
      (ξ.1 * p.1 - (p.1 : ℍ[ℝ]) * ξ.2, ξ.2 * p.2 - (p.2 : ℍ[ℝ]) * ξ.1) := by
  let II := 𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])
  let J := 𝓘(ℝ, ℍ[ℝ])
  show @id (ℍ[ℝ] × ℍ[ℝ]) (mfderiv II II
    (fun g : ℍ[ℝ]ˣ × ℍ[ℝ]ˣ => (g.1 * p.1 * g.2⁻¹, g.2 * p.2 * g.1⁻¹)) 1 ξ) = _
  have c1 : ContMDiff II J ∞ fun g : ℍ[ℝ]ˣ × ℍ[ℝ]ˣ => g.1 * p.1 :=
    contMDiff_fst.mul contMDiff_const
  have c2 : ContMDiff II J ∞ fun g : ℍ[ℝ]ˣ × ℍ[ℝ]ˣ => g.2 * p.2 :=
    contMDiff_snd.mul contMDiff_const
  have i1 : ContMDiff II J ∞ fun g : ℍ[ℝ]ˣ × ℍ[ℝ]ˣ => g.2⁻¹ := contMDiff_snd.inv
  have i2 : ContMDiff II J ∞ fun g : ℍ[ℝ]ˣ × ℍ[ℝ]ˣ => g.1⁻¹ := contMDiff_fst.inv
  erw [mfderiv_prodMk ((c1.mul i1).mdifferentiableAt (by simp))
    ((c2.mul i2).mdifferentiableAt (by simp))]
  have d0 : ∀ c : ℍ[ℝ]ˣ,
      @id ℍ[ℝ] (mfderiv II J (fun _ : ℍ[ℝ]ˣ × ℍ[ℝ]ˣ => c) 1 ξ) = 0 := fun c => by
    rw [mfderiv_const]
    rfl
  have f1 : @id ℍ[ℝ] (mfderiv II J (fun g : ℍ[ℝ]ˣ × ℍ[ℝ]ˣ => g.1) 1 ξ) = ξ.1 := by
    rw [show (fun g : ℍ[ℝ]ˣ × ℍ[ℝ]ˣ => g.1) = Prod.fst from rfl, mfderiv_fst]
    rfl
  have f2 : @id ℍ[ℝ] (mfderiv II J (fun g : ℍ[ℝ]ˣ × ℍ[ℝ]ˣ => g.2) 1 ξ) = ξ.2 := by
    rw [show (fun g : ℍ[ℝ]ˣ × ℍ[ℝ]ˣ => g.2) = Prod.snd from rfl, mfderiv_snd]
    rfl
  refine Prod.ext ?_ ?_
  · refine (mfderiv_mul_pair c1 i1 1 ξ).trans ?_
    rw [mfderiv_mul_pair contMDiff_fst contMDiff_const, mfderiv_inv_pair contMDiff_snd, d0, f1, f2]
    simp [sub_eq_add_neg]
  · refine (mfderiv_mul_pair c2 i2 1 ξ).trans ?_
    rw [mfderiv_mul_pair contMDiff_snd contMDiff_const, mfderiv_inv_pair contMDiff_fst, d0, f1, f2]
    simp [sub_eq_add_neg]

/-- A translation of the double has the derivative `v ↦ (g₁ v₁ g₂⁻¹, g₂ v₂ g₁⁻¹)`. -/
theorem mfderiv_doubleAction (g p : ℍ[ℝ]ˣ × ℍ[ℝ]ˣ) (v : ℍ[ℝ] × ℍ[ℝ]) :
    @id (ℍ[ℝ] × ℍ[ℝ]) (mfderiv (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])) (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ]))
        (fun q : ℍ[ℝ]ˣ × ℍ[ℝ]ˣ => (g.1 * q.1 * g.2⁻¹, g.2 * q.2 * g.1⁻¹)) p v) =
      ((g.1 : ℍ[ℝ]) * v.1 * ((g.2⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ]),
        (g.2 : ℍ[ℝ]) * v.2 * ((g.1⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ])) := by
  show @id (ℍ[ℝ] × ℍ[ℝ]) (mfderiv (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])) (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ]))
    (Prod.map (fun a : ℍ[ℝ]ˣ => g.1 * a * g.2⁻¹) fun b : ℍ[ℝ]ˣ => g.2 * b * g.1⁻¹) p v) = _
  rw [mfderiv_prodMap (mdifferentiableAt_mul_mul g.1 g.2⁻¹ p.1)
    (mdifferentiableAt_mul_mul g.2 g.1⁻¹ p.2)]
  exact Prod.ext (Units.mfderiv_mul_mul_apply (𝕜 := ℝ) g.1 g.2⁻¹ p.1 v.1)
    (Units.mfderiv_mul_mul_apply (𝕜 := ℝ) g.2 g.1⁻¹ p.2 v.2)

/-- The trilinear form `(1/2) Re (x [y, z])` on quaternions. -/
def triple (x y z : ℍ[ℝ]) : ℝ := 1 / 2 * (x * (y * z - z * y)).re

/-- The antisymmetrised expression in the Cartan form is `triple`. -/
theorem triple_eq (x y z : ℍ[ℝ]) :
    12⁻¹ * ((x * ((y * z - z * y) - (z * y - y * z))).re -
        (y * ((x * z - z * x) - (z * x - x * z))).re +
        (z * ((x * y - y * x) - (y * x - x * y))).re) = triple x y z := by
  simp [triple, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
  ring

/-- Conjugation preserves `triple`. -/
theorem triple_conj (c : ℍ[ℝ]ˣ) (x y z : ℍ[ℝ]) :
    triple ((c : ℍ[ℝ]) * x * ((c⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ])) ((c : ℍ[ℝ]) * y * ((c⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ]))
      ((c : ℍ[ℝ]) * z * ((c⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ])) = triple x y z := by
  have h : (c : ℍ[ℝ]) * x * ((c⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ]) *
      ((c : ℍ[ℝ]) * y * ((c⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ]) * ((c : ℍ[ℝ]) * z * ((c⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ])) -
        (c : ℍ[ℝ]) * z * ((c⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ]) *
          ((c : ℍ[ℝ]) * y * ((c⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ]))) =
      (c : ℍ[ℝ]) * (x * (y * z - z * y)) * ((c⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ]) := by
    simp only [mul_sub, sub_mul, mul_assoc, Units.inv_mul_cancel_left]
  rw [triple, triple, h, LieGroup.Sanity.quat_re_mul_comm, ← mul_assoc, Units.inv_mul, one_mul]

/-- Negating the three arguments negates `triple`. -/
theorem triple_neg (x y z : ℍ[ℝ]) : triple (-x) (-y) (-z) = -triple x y z := by
  simp only [triple, neg_mul, mul_neg, neg_neg, Quaternion.re_neg]

/-- The Leibniz rule for the pairing of two Maurer–Cartan forms is the cross term of `triple`. -/
theorem triple_add (x y z x' y' z' : ℍ[ℝ]) :
    -((x * y - y * x) * z').re + ((x * z - z * x) * y').re - ((y * z - z * y) * x').re -
        ((x * (y' * z' - z' * y')).re - (y * (x' * z' - z' * x')).re +
          (z * (x' * y' - y' * x')).re) =
      -2 * (triple (x + x') (y + y') (z + z') - triple x y z - triple x' y' z') := by
  simp [triple, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
  ring

/-- The same with the two equations exchanged. -/
theorem triple_add' (x y z x' y' z' : ℍ[ℝ]) :
    ((x * y - y * x) * z').re - ((x * z - z * x) * y').re + ((y * z - z * y) * x').re -
        (-(x * (y' * z' - z' * y')).re + (y * (x' * z' - z' * x')).re -
          (z * (x' * y' - y' * x')).re) =
      2 * (triple (x + x') (y + y') (z + z') - triple x y z - triple x' y' z') := by
  simp [triple, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
  ring

/-- The Cartan form of `ℍˣ × ℍˣ` is the sum over the factors. -/
theorem cartanThreeForm_pair (q : ℍ[ℝ]ˣ × ℍ[ℝ]ˣ) (u v w : ℍ[ℝ] × ℍ[ℝ]) :
    quatPairForm.cartanThreeForm q ![u, v, w] =
      (let A : ℍ[ℝ] := ((q.1⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ])
      let B : ℍ[ℝ] := ((q.2⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ])
      triple (A * u.1) (A * v.1) (A * w.1) + triple (B * u.2) (B * v.2) (B * w.2)) := by
  refine (cartanThreeForm_apply quatPairForm q u v w).trans ?_
  have key : ∀ (θ : ℍ[ℝ] × ℍ[ℝ] → ℍ[ℝ] × ℍ[ℝ]),
      (∀ x, θ x = (((q.1⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ]) * x.1, ((q.2⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ]) * x.2)) →
      (let β : ℍ[ℝ] × ℍ[ℝ] → ℍ[ℝ] × ℍ[ℝ] → ℍ[ℝ] × ℍ[ℝ] := fun a b =>
          lieBracketCLM (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])) (ℍ[ℝ]ˣ × ℍ[ℝ]ˣ) a b
      12⁻¹ * (quatPairForm.formCLM (θ u) (β (θ v) (θ w) - β (θ w) (θ v)) -
          quatPairForm.formCLM (θ v) (β (θ u) (θ w) - β (θ w) (θ u)) +
          quatPairForm.formCLM (θ w) (β (θ u) (θ v) - β (θ v) (θ u)))) =
        (let A : ℍ[ℝ] := ((q.1⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ])
        let B : ℍ[ℝ] := ((q.2⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ])
        triple (A * u.1) (A * v.1) (A * w.1) + triple (B * u.2) (B * v.2) (B * w.2)) := by
    intro θ hθ
    have hm : ∀ a b : ℍ[ℝ] × ℍ[ℝ], quatPairForm.formCLM a b = (a.1 * b.1).re + (a.2 * b.2).re :=
      fun _ _ => rfl
    simp only [hθ, lie_pair, hm, Prod.fst_sub, Prod.snd_sub, ← triple_eq]
    ring
  exact key _ fun x => leftMaurerCartan_pair q x

/-- The form `u⁻¹ du` of `ℍˣ` is smooth. -/
theorem isSmoothForm_leftMaurerCartan :
    Manifold.IsSmoothForm 𝓘(ℝ, ℍ[ℝ]) (leftMaurerCartan 𝓘(ℝ, ℍ[ℝ]) (G := ℍ[ℝ]ˣ)) :=
  Units.isSmoothForm_inv_mul _ leftMaurerCartan_units

/-- The form `du u⁻¹` of `ℍˣ` is smooth. -/
theorem isSmoothForm_rightMaurerCartan :
    Manifold.IsSmoothForm 𝓘(ℝ, ℍ[ℝ]) (rightMaurerCartan 𝓘(ℝ, ℍ[ℝ]) (G := ℍ[ℝ]ˣ)) :=
  Units.isSmoothForm_mul_inv _ rightMaurerCartan_units

/-- The differential of the wedge product of two one-forms on the double, from the values and
differentials of the forms. -/
theorem extDeriv_pairing_eq
    {α β : (p : ℍ[ℝ]ˣ × ℍ[ℝ]ˣ) →
      TangentSpace (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])) p [⋀^Fin 1]→L[ℝ] ℍ[ℝ]}
    (hα : Manifold.IsSmoothForm (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])) α)
    (hβ : Manifold.IsSmoothForm (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])) β) (p : ℍ[ℝ]ˣ × ℍ[ℝ]ˣ)
    (a b : ℍ[ℝ] × ℍ[ℝ] → ℍ[ℝ]) (da db : ℍ[ℝ] × ℍ[ℝ] → ℍ[ℝ] × ℍ[ℝ] → ℍ[ℝ])
    (ha : ∀ x, α p ![x] = a x) (hb : ∀ x, β p ![x] = b x)
    (hda : ∀ x y, Manifold.extDeriv _ α p ![x, y] = da x y)
    (hdb : ∀ x y, Manifold.extDeriv _ β p ![x, y] = db x y) (u v w : ℍ[ℝ] × ℍ[ℝ]) :
    Manifold.extDeriv (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ]))
        (Manifold.wedgeOne _ quatForm.formCLM α β) p ![u, v, w] =
      (da u v * b w).re - (da u w * b v).re + (da v w * b u).re -
        ((a u * db v w).re - (a v * db u w).re + (a w * db u v).re) := by
  refine (Manifold.extDeriv_wedgeOne_apply_one _ hα hβ p u v w).trans ?_
  erw [hda u v, hda u w, hda v w, hdb v w, hdb u w, hdb u v, ha u, ha v, ha w, hb u, hb v, hb w]
  rfl

/-- The differential of the two-form of the double, in the forms `P`, `P'`, `Q`, `Q'` given by
`θ a`, `θ̄ a`, `θ b`, `θ̄ b`. -/
theorem extDeriv_doubleForm (p : ℍ[ℝ]ˣ × ℍ[ℝ]ˣ) (u v w : ℍ[ℝ] × ℍ[ℝ]) :
    Manifold.extDeriv (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])) doubleForm p ![u, v, w] =
      (let P : ℍ[ℝ] × ℍ[ℝ] → ℍ[ℝ] := fun x => ((p.1⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ]) * x.1
      let P' : ℍ[ℝ] × ℍ[ℝ] → ℍ[ℝ] := fun x => x.1 * ((p.1⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ])
      let Q : ℍ[ℝ] × ℍ[ℝ] → ℍ[ℝ] := fun x => ((p.2⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ]) * x.2
      let Q' : ℍ[ℝ] × ℍ[ℝ] → ℍ[ℝ] := fun x => x.2 * ((p.2⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ]);
      -(triple (P u + Q' u) (P v + Q' v) (P w + Q' w) - triple (P u) (P v) (P w) -
          triple (Q' u) (Q' v) (Q' w)) +
        (triple (P' u + Q u) (P' v + Q v) (P' w + Q w) - triple (P' u) (P' v) (P' w) -
          triple (Q u) (Q v) (Q w))) := by
  let II := 𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])
  let J := 𝓘(ℝ, ℍ[ℝ])
  have sP : Manifold.IsSmoothForm II (Manifold.pullback II J (Prod.fst : ℍ[ℝ]ˣ × ℍ[ℝ]ˣ → ℍ[ℝ]ˣ)
      (leftMaurerCartan J (G := ℍ[ℝ]ˣ))) := isSmoothForm_leftMaurerCartan.pullback contMDiff_fst
  have sP' : Manifold.IsSmoothForm II (Manifold.pullback II J (Prod.fst : ℍ[ℝ]ˣ × ℍ[ℝ]ˣ → ℍ[ℝ]ˣ)
      (rightMaurerCartan J (G := ℍ[ℝ]ˣ))) := isSmoothForm_rightMaurerCartan.pullback contMDiff_fst
  have sQ : Manifold.IsSmoothForm II (Manifold.pullback II J (Prod.snd : ℍ[ℝ]ˣ × ℍ[ℝ]ˣ → ℍ[ℝ]ˣ)
      (leftMaurerCartan J (G := ℍ[ℝ]ˣ))) := isSmoothForm_leftMaurerCartan.pullback contMDiff_snd
  have sQ' : Manifold.IsSmoothForm II (Manifold.pullback II J (Prod.snd : ℍ[ℝ]ˣ × ℍ[ℝ]ˣ → ℍ[ℝ]ˣ)
      (rightMaurerCartan J (G := ℍ[ℝ]ˣ))) := isSmoothForm_rightMaurerCartan.pullback contMDiff_snd
  have h := Manifold.extDeriv_smul (1 / 2 : ℝ)
    (Manifold.wedgeOne II quatForm.formCLM
        (Manifold.pullback II J (Prod.fst : ℍ[ℝ]ˣ × ℍ[ℝ]ˣ → ℍ[ℝ]ˣ) (leftMaurerCartan J (G := ℍ[ℝ]ˣ)))
        (Manifold.pullback II J (Prod.snd : ℍ[ℝ]ˣ × ℍ[ℝ]ˣ → ℍ[ℝ]ˣ) (rightMaurerCartan J (G := ℍ[ℝ]ˣ))) +
      Manifold.wedgeOne II quatForm.formCLM
        (Manifold.pullback II J (Prod.fst : ℍ[ℝ]ˣ × ℍ[ℝ]ˣ → ℍ[ℝ]ˣ) (rightMaurerCartan J (G := ℍ[ℝ]ˣ)))
        (Manifold.pullback II J (Prod.snd : ℍ[ℝ]ˣ × ℍ[ℝ]ˣ → ℍ[ℝ]ˣ) (leftMaurerCartan J (G := ℍ[ℝ]ˣ))))
  rw [Manifold.extDeriv_add (sP.wedgeOne quatForm.formCLM sQ')
    (sP'.wedgeOne quatForm.formCLM sQ)] at h
  refine (congrFun (congrArg DFunLike.coe (congrFun h p)) ![u, v, w]).trans ?_
  have h1 := extDeriv_pairing_eq sP sQ' p _ _ _ _
    (fun x => (pullback_fst_apply _ p x).trans (leftMaurerCartan_units p.1 x.1))
    (fun x => (pullback_snd_apply _ p x).trans (rightMaurerCartan_units p.2 x.2))
    (fun x y => ((congrFun (congrArg DFunLike.coe (congrFun (Manifold.extDeriv_pullback
      isSmoothForm_leftMaurerCartan contMDiff_fst) p)) ![x, y]).trans
        (pullback_fst_apply_two _ p x y)).trans
      (Units.extDeriv_inv_mul _ leftMaurerCartan_units p.1 x.1 y.1))
    (fun x y => ((congrFun (congrArg DFunLike.coe (congrFun (Manifold.extDeriv_pullback
      isSmoothForm_rightMaurerCartan contMDiff_snd) p)) ![x, y]).trans
        (pullback_snd_apply_two _ p x y)).trans
      (Units.extDeriv_mul_inv _ rightMaurerCartan_units p.2 x.2 y.2)) u v w
  have h2 := extDeriv_pairing_eq sP' sQ p _ _ _ _
    (fun x => (pullback_fst_apply _ p x).trans (rightMaurerCartan_units p.1 x.1))
    (fun x => (pullback_snd_apply _ p x).trans (leftMaurerCartan_units p.2 x.2))
    (fun x y => ((congrFun (congrArg DFunLike.coe (congrFun (Manifold.extDeriv_pullback
      isSmoothForm_rightMaurerCartan contMDiff_fst) p)) ![x, y]).trans
        (pullback_fst_apply_two _ p x y)).trans
      (Units.extDeriv_mul_inv _ rightMaurerCartan_units p.1 x.1 y.1))
    (fun x y => ((congrFun (congrArg DFunLike.coe (congrFun (Manifold.extDeriv_pullback
      isSmoothForm_leftMaurerCartan contMDiff_snd) p)) ![x, y]).trans
        (pullback_snd_apply_two _ p x y)).trans
      (Units.extDeriv_inv_mul _ leftMaurerCartan_units p.2 x.2 y.2)) u v w
  refine (congrArg ((1 / 2 : ℝ) * ·) (congrArg₂ (· + ·) h1 h2)).trans ?_
  have key : ∀ x y z x' y' z' a b c a' b' c' : ℍ[ℝ],
      1 / 2 * ((-(x * y - y * x) * c').re - (-(x * z - z * x) * b').re +
            (-(y * z - z * y) * a').re -
          ((x * (b' * c' - c' * b')).re - (y * (a' * c' - c' * a')).re +
            (z * (a' * b' - b' * a')).re) +
        (((x' * y' - y' * x') * c).re - ((x' * z' - z' * x') * b).re +
            ((y' * z' - z' * y') * a).re -
          ((x' * -(b * c - c * b)).re - (y' * -(a * c - c * a)).re +
            (z' * -(a * b - b * a)).re))) =
      -(triple (x + a') (y + b') (z + c') - triple x y z - triple a' b' c') +
        (triple (x' + a) (y' + b) (z' + c) - triple x' y' z' - triple a b c) := by
    intro x y z x' y' z' a b c a' b' c'
    have h1 := triple_add x y z a' b' c'
    have h2 := triple_add' x' y' z' a b c
    simp only [neg_mul, mul_neg, Quaternion.re_neg]
    linarith
  exact key _ _ _ _ _ _ _ _ _ _ _ _

/-- The two-form and the moment map of the double satisfy `dσ = -Φ^*χ`. -/
theorem extDeriv_double :
    Manifold.extDeriv (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])) doubleForm =
      -Manifold.pullback (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])) (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ]))
        doubleMoment quatPairForm.cartanThreeForm := by
  funext p
  ext z
  obtain ⟨u, v, w, rfl⟩ : ∃ u v w : ℍ[ℝ] × ℍ[ℝ], z = ![u, v, w] :=
    ⟨z 0, z 1, z 2, funext fun i => by fin_cases i <;> rfl⟩
  refine (extDeriv_doubleForm p u v w).trans ?_
  let D : ℍ[ℝ] × ℍ[ℝ] → ℍ[ℝ] × ℍ[ℝ] := fun x => @id (ℍ[ℝ] × ℍ[ℝ]) (mfderiv (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ]))
    (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])) doubleMoment p x)
  have hpull : Manifold.pullback (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])) (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ]))
      doubleMoment quatPairForm.cartanThreeForm p ![u, v, w] =
      quatPairForm.cartanThreeForm (doubleMoment p) ![D u, D v, D w] := by
    refine congrArg (quatPairForm.cartanThreeForm (doubleMoment p)) (funext fun i => ?_)
    fin_cases i <;> rfl
  refine Eq.trans ?_ (congrArg Neg.neg (hpull.trans (cartanThreeForm_pair _ _ _ _))).symm
  obtain ⟨a, b⟩ := p
  have eD : ∀ x : ℍ[ℝ] × ℍ[ℝ], D x = _ := fun x => mfderiv_doubleMoment (a, b) x
  rw [eD u, eD v, eD w]
  dsimp only [doubleMoment]
  set A : ℍ[ℝ] := ((a⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ]) with hA
  set B : ℍ[ℝ] := ((b⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ]) with hB
  have e1 : ∀ x : ℍ[ℝ] × ℍ[ℝ], (((a * b)⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ]) * (x.1 * b + a * x.2) =
      ((b⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ]) * (A * x.1 + x.2 * B) * ((b⁻¹⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ]) := fun x => by
    simp only [hA, hB, mul_inv_rev, inv_inv, Units.val_mul, mul_add, add_mul, mul_assoc,
      Units.inv_mul_cancel_left, Units.inv_mul, mul_one]
  have e2 : ∀ x : ℍ[ℝ] × ℍ[ℝ], (((a⁻¹ * b⁻¹)⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ]) *
      (-(A * x.1 * A) * B + A * -(B * x.2 * B)) =
      -((b : ℍ[ℝ]) * (x.1 * A + B * x.2) * ((b⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ])) := fun x => by
    simp only [hA, hB, mul_inv_rev, inv_inv, Units.val_mul, mul_add, add_mul, mul_assoc, neg_mul,
      mul_neg, Units.mul_inv_cancel_left, neg_add]
  simp only [e1, e2, triple_conj, triple_neg]
  have cP : triple (u.1 * A) (v.1 * A) (w.1 * A) = triple (A * u.1) (A * v.1) (A * w.1) := by
    refine Eq.trans ?_ (triple_conj a _ _ _)
    simp only [hA, Units.mul_inv_cancel_left]
  have cQ : triple (u.2 * B) (v.2 * B) (w.2 * B) = triple (B * u.2) (B * v.2) (B * w.2) := by
    refine Eq.trans ?_ (triple_conj b _ _ _)
    simp only [hB, Units.mul_inv_cancel_left]
  rw [cP, cQ]
  ring

/-- Cyclicity of `Re` in three factors. -/
theorem re_rotate (x y z : ℍ[ℝ]) : (x * (y * z)).re = (y * (z * x)).re := by
  rw [LieGroup.Sanity.quat_re_mul_comm, mul_assoc]

/-- The two-form of the double is invariant. -/
theorem doubleForm_smul (g p : ℍ[ℝ]ˣ × ℍ[ℝ]ˣ) (v w : ℍ[ℝ] × ℍ[ℝ]) :
    doubleForm (g.1 * p.1 * g.2⁻¹, g.2 * p.2 * g.1⁻¹)
        ![((g.1 : ℍ[ℝ]) * v.1 * ((g.2⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ]),
            (g.2 : ℍ[ℝ]) * v.2 * ((g.1⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ])),
          ((g.1 : ℍ[ℝ]) * w.1 * ((g.2⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ]),
            (g.2 : ℍ[ℝ]) * w.2 * ((g.1⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ]))] =
      doubleForm p ![v, w] := by
  rw [doubleForm_apply]
  erw [doubleForm_apply p v w]
  obtain ⟨a, b⟩ := p
  obtain ⟨g, k⟩ := g
  have cyc : ∀ (c : ℍ[ℝ]ˣ) (x : ℍ[ℝ]),
      ((c : ℍ[ℝ]) * x * ((c⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ])).re = x.re := fun c x => by
    rw [LieGroup.Sanity.quat_re_mul_comm, ← mul_assoc, Units.inv_mul, one_mul]
  have l : ∀ x y : ℍ[ℝ], (((g * a * k⁻¹)⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ]) *
      ((g : ℍ[ℝ]) * x * ((k⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ])) * ((k : ℍ[ℝ]) * y * ((g⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ]) *
        (((k * b * g⁻¹)⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ])) =
      (k : ℍ[ℝ]) * (((a⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ]) * x * (y * ((b⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ]))) *
        ((k⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ]) := fun x y => by
    simp only [mul_inv_rev, inv_inv, Units.val_mul, mul_assoc, Units.inv_mul_cancel_left]
  have r : ∀ x y : ℍ[ℝ], (g : ℍ[ℝ]) * x * ((k⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ]) *
      (((g * a * k⁻¹)⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ]) * ((((k * b * g⁻¹)⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ]) *
        ((k : ℍ[ℝ]) * y * ((g⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ]))) =
      (g : ℍ[ℝ]) * (x * ((a⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ]) * (((b⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ]) * y)) *
        ((g⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ]) := fun x y => by
    simp only [mul_inv_rev, inv_inv, Units.val_mul, mul_assoc, Units.inv_mul_cancel_left]
  simp only [l, r, cyc]

/-- The moment map condition of the double, in coordinates. -/
theorem double_moment_identity (a b : ℍ[ℝ]ˣ) (x y : ℍ[ℝ]) (w : ℍ[ℝ] × ℍ[ℝ]) :
    (let A : ℍ[ℝ] := ((a⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ])
    let B : ℍ[ℝ] := ((b⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ])
    let v : ℍ[ℝ] × ℍ[ℝ] := (x * a - (a : ℍ[ℝ]) * y, y * b - (b : ℍ[ℝ]) * x)
    1 / 2 * ((A * v.1 * (w.2 * B)).re - (A * w.1 * (v.2 * B)).re +
        ((v.1 * A * (B * w.2)).re - (w.1 * A * (B * v.2)).re))) =
      (let A : ℍ[ℝ] := ((a⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ])
      let B : ℍ[ℝ] := ((b⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ])
      let d₁ : ℍ[ℝ] := w.1 * b + (a : ℍ[ℝ]) * w.2
      let d₂ : ℍ[ℝ] := -(A * w.1 * A) * B + A * -(B * w.2 * B)
      1 / 2 * (((B * A * d₁ + d₁ * (B * A)) * x).re +
        (((b : ℍ[ℝ]) * a * d₂ + d₂ * ((b : ℍ[ℝ]) * a)) * y).re)) := by
  simp only [mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_assoc,
    Units.inv_mul_cancel_left, Units.mul_inv_cancel_left, Units.mul_inv, Units.inv_mul,
    mul_one, Quaternion.re_add, Quaternion.re_sub, Quaternion.re_neg]
  set A : ℍ[ℝ] := ((a⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ]) with hA
  set B : ℍ[ℝ] := ((b⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ]) with hB
  have cm := LieGroup.Sanity.quat_re_mul_comm
  have e1 : (A * (x * ((a : ℍ[ℝ]) * (w.2 * B)))).re = ((a : ℍ[ℝ]) * (w.2 * (B * (A * x)))).re := by
    rw [cm A, mul_assoc, re_rotate x]
    simp only [mul_assoc]
  have e2 : (A * (w.1 * ((b : ℍ[ℝ]) * (x * B)))).re = (B * (A * (w.1 * ((b : ℍ[ℝ]) * x)))).re := by
    rw [cm B]
    simp only [mul_assoc]
  have e3 : (x * (B * w.2)).re = (B * (w.2 * x)).re := re_rotate x B w.2
  have e4 : ((a : ℍ[ℝ]) * (y * (A * (B * w.2)))).re = (A * (B * (w.2 * ((a : ℍ[ℝ]) * y)))).re := by
    rw [re_rotate, cm (A * (B * w.2) * (a : ℍ[ℝ])) y |>.symm]
    simp only [mul_assoc]
  have e5 : (w.1 * (A * (B * (y * b)))).re = ((b : ℍ[ℝ]) * (w.1 * (A * (B * y)))).re := by
    rw [cm (b : ℍ[ℝ])]
    simp only [mul_assoc]
  have e6 : (y * (w.2 * B)).re = (w.2 * (B * y)).re := re_rotate y w.2 B
  have e7 : (A * (w.1 * y)).re = (A * (w.1 * y)).re := rfl
  have e8 : (w.1 * (A * x)).re = (w.1 * (A * x)).re := rfl
  linarith

/-- The kernel of the two-form of the double at `(a, b)`. -/
theorem double_kernel (a b : ℍ[ℝ]ˣ) (v : ℍ[ℝ] × ℍ[ℝ]) :
    (∀ w, doubleForm (a, b) ![v, w] = 0) ↔
      ∃ x y : ℍ[ℝ],
        (a : ℍ[ℝ]) * b * x * (((b⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ]) * ((a⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ])) = -x ∧
        ((a⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ]) * ((b⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ]) * y * ((b : ℍ[ℝ]) * a) = -y ∧
        (x * a - (a : ℍ[ℝ]) * y, y * b - (b : ℍ[ℝ]) * x) = v := by
  set A : ℍ[ℝ] := ((a⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ]) with hA
  set B : ℍ[ℝ] := ((b⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ]) with hB
  have pairing : ∀ w : ℍ[ℝ] × ℍ[ℝ], doubleForm (a, b) ![v, w] =
      1 / 2 * ((w.2 * (B * A * v.1 + v.1 * A * B)).re -
        (w.1 * (v.2 * B * A + A * B * v.2)).re) := fun w => by
    rw [doubleForm_apply]
    have cm := LieGroup.Sanity.quat_re_mul_comm
    have c1 : (A * v.1 * (w.2 * B)).re = (w.2 * (B * A * v.1)).re := by
      rw [cm (A * v.1)]
      simp only [mul_assoc]
    have c2 : (A * w.1 * (v.2 * B)).re = (w.1 * (v.2 * B * A)).re := by
      rw [mul_assoc A w.1, cm A]
      simp only [mul_assoc]
    have c3 : (v.1 * A * (B * w.2)).re = (w.2 * (v.1 * A * B)).re := by
      rw [cm w.2]
      simp only [mul_assoc]
    simp only [← hA, ← hB, c1, c2, c3, mul_add, Quaternion.re_add, mul_assoc w.1 A, mul_assoc A B]
    ring
  have nondeg : ∀ z : ℍ[ℝ], (∀ x : ℍ[ℝ], (x * z).re = 0) → z = 0 :=
    fun z hz => quatForm.nondegenerate.2 z hz
  refine Iff.trans
    (⟨fun h w => (pairing w).symm.trans (h w), fun h w => (pairing w).trans (h w)⟩ :
      _ ↔ ∀ w : ℍ[ℝ] × ℍ[ℝ], 1 / 2 * ((w.2 * (B * A * v.1 + v.1 * A * B)).re -
        (w.1 * (v.2 * B * A + A * B * v.2)).re) = 0) ?_
  constructor
  · intro h
    have h1 : B * A * v.1 + v.1 * A * B = 0 := nondeg _ fun x => by
      have := h (0, x)
      simp only [zero_mul, Quaternion.re_zero, sub_zero] at this
      linarith
    have h2 : v.2 * B * A + A * B * v.2 = 0 := nondeg _ fun x => by
      have := h (x, 0)
      simp only [zero_mul, Quaternion.re_zero, zero_sub] at this
      linarith
    have k1 : v.1 * A * B = -(B * A * v.1) := eq_neg_of_add_eq_zero_right h1
    have k2 : v.2 * B * A = -(A * B * v.2) := eq_neg_of_add_eq_zero_left h2
    refine ⟨(1 / 2 : ℝ) • (v.1 * A - B * v.2), -((1 / 2 : ℝ) • (A * v.1 + A * B * v.2 * a)),
      ?_, ?_, ?_⟩
    · have p1 : (a : ℍ[ℝ]) * b * (v.1 * A) * (B * A) = -(v.1 * A) := by
        calc (a : ℍ[ℝ]) * b * (v.1 * A) * (B * A) = (a : ℍ[ℝ]) * b * (v.1 * A * B) * A := by
              simp only [mul_assoc]
          _ = -(v.1 * A) := by
              rw [k1]
              simp only [hA, hB, mul_neg, neg_mul, mul_assoc, Units.mul_inv_cancel_left]
      have p2 : (a : ℍ[ℝ]) * b * (B * v.2) * (B * A) = -(B * v.2) := by
        calc (a : ℍ[ℝ]) * b * (B * v.2) * (B * A) = (a : ℍ[ℝ]) * (v.2 * B * A) := by
              simp only [hB, mul_assoc, Units.mul_inv_cancel_left]
          _ = -(B * v.2) := by
              rw [k2]
              simp only [hA, mul_neg, mul_assoc, Units.mul_inv_cancel_left]
      rw [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, p1, p2]
      simp only [smul_sub, smul_neg]
      abel
    · have q1 : A * B * (A * v.1) * ((b : ℍ[ℝ]) * a) = -(A * v.1) := by
        have e : B * A * v.1 = -(v.1 * A * B) := eq_neg_of_add_eq_zero_left h1
        calc A * B * (A * v.1) * ((b : ℍ[ℝ]) * a) = A * (B * A * v.1) * ((b : ℍ[ℝ]) * a) := by
              simp only [mul_assoc]
          _ = -(A * v.1) := by
              rw [e]
              simp only [hA, hB, mul_neg, neg_mul, mul_assoc, Units.inv_mul_cancel_left,
                Units.inv_mul, mul_one]
      have q2 : A * B * (A * B * v.2 * a) * ((b : ℍ[ℝ]) * a) = -(A * B * v.2 * a) := by
        have e : A * B * v.2 = -(v.2 * B * A) := eq_neg_of_add_eq_zero_right h2
        calc A * B * (A * B * v.2 * a) * ((b : ℍ[ℝ]) * a)
            = A * B * (-(v.2 * B * A)) * a * ((b : ℍ[ℝ]) * a) := by
              rw [← e]
              simp only [mul_assoc]
          _ = -(A * B * v.2 * a) := by
              simp only [hA, hB, mul_neg, neg_mul, mul_assoc, Units.inv_mul_cancel_left]
      rw [mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, q1, q2]
      simp only [smul_add, smul_neg]
      abel
    · refine Prod.ext ?_ ?_
      · simp only [sub_mul, mul_neg, smul_sub, smul_add, mul_add, smul_mul_assoc, mul_smul_comm,
          hA, mul_assoc, Units.inv_mul, mul_one, Units.mul_inv_cancel_left]
        module
      · have e : A * v.1 * b = -((b : ℍ[ℝ]) * v.1 * A) := by
          calc A * v.1 * (b : ℍ[ℝ]) = (b : ℍ[ℝ]) * (B * A * v.1) * b := by
                simp only [hB, mul_assoc, Units.mul_inv_cancel_left]
            _ = -((b : ℍ[ℝ]) * v.1 * A) := by
                rw [eq_neg_of_add_eq_zero_left h1]
                simp only [hB, mul_neg, neg_mul, mul_assoc, Units.inv_mul, mul_one]
        have e' : A * B * v.2 * a * b = -v.2 := by
          rw [eq_neg_of_add_eq_zero_right h2]
          simp only [hA, hB, neg_mul, mul_assoc, Units.inv_mul, mul_one]
        simp only [mul_sub, neg_mul, smul_sub, smul_add, add_mul, smul_mul_assoc, mul_smul_comm]
        rw [e, e']
        simp only [hB, mul_assoc, Units.mul_inv_cancel_left, smul_neg]
        module
  · rintro ⟨x, y, hx, hy, rfl⟩ w
    have hx' : B * A * x = -(x * (B * A)) := by
      have := congrArg (fun z => B * A * z) hx
      simp only [hA, hB, mul_neg, mul_assoc, Units.inv_mul_cancel_left] at this ⊢
      rw [this, neg_neg]
    have hy' : A * B * y = -(y * (A * B)) := by
      have := congrArg (fun z => z * (A * B)) hy
      simp only [hA, hB, neg_mul, mul_assoc, Units.mul_inv_cancel_left, Units.mul_inv,
        mul_one] at this ⊢
      exact this
    have f1 : B * A * (x * a - (a : ℍ[ℝ]) * y) + (x * a - (a : ℍ[ℝ]) * y) * A * B = 0 := by
      have g1 : B * y = -((a : ℍ[ℝ]) * y * A * B) := by
        calc B * y = (a : ℍ[ℝ]) * (A * B * y) := by
              simp only [hA, mul_assoc, Units.mul_inv_cancel_left]
          _ = _ := by rw [hy']; simp only [mul_neg, mul_assoc]
      have g2 : B * A * x * a = -(x * B) := by
        rw [hx']
        simp only [hA, neg_mul, mul_assoc, Units.inv_mul, mul_one]
      calc B * A * (x * a - (a : ℍ[ℝ]) * y) + (x * a - (a : ℍ[ℝ]) * y) * A * B
          = B * A * x * a - B * y + (x * B - (a : ℍ[ℝ]) * y * A * B) := by
            simp only [hA, mul_sub, sub_mul, mul_assoc, Units.inv_mul_cancel_left,
              Units.mul_inv_cancel_left]
        _ = 0 := by rw [g1, g2]; abel
    have f2 : (y * b - (b : ℍ[ℝ]) * x) * B * A + A * B * (y * b - (b : ℍ[ℝ]) * x) = 0 := by
      have g1 : (b : ℍ[ℝ]) * x * B * A = -(A * x) := by
        calc (b : ℍ[ℝ]) * x * B * A = (b : ℍ[ℝ]) * (x * (B * A)) := by simp only [mul_assoc]
          _ = (b : ℍ[ℝ]) * -(B * A * x) := by rw [hx', neg_neg]
          _ = _ := by simp only [hB, mul_neg, mul_assoc, Units.mul_inv_cancel_left]
      have g2 : A * B * y * b = -(y * A) := by
        rw [hy']
        simp only [hB, neg_mul, mul_assoc, Units.inv_mul, mul_one]
      calc (y * b - (b : ℍ[ℝ]) * x) * B * A + A * B * (y * b - (b : ℍ[ℝ]) * x)
          = y * A - (b : ℍ[ℝ]) * x * B * A + (A * B * y * b - A * x) := by
            simp only [hB, mul_sub, sub_mul, mul_assoc, Units.inv_mul_cancel_left,
              Units.mul_inv_cancel_left]
        _ = 0 := by rw [g1, g2]; abel
    simp only [f1, f2, mul_zero, Quaternion.re_zero, sub_zero]

/-- The value `((θ + θ̄) (dΦ w), ξ)` for the moment map of the double. -/
theorem doubleMoment_pairing (p : ℍ[ℝ]ˣ × ℍ[ℝ]ˣ) (ξ w : ℍ[ℝ] × ℍ[ℝ]) :
    quatPairForm.form (show ℍ[ℝ] × ℍ[ℝ] from
        Manifold.pullback (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])) (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])) doubleMoment
          (leftMaurerCartan (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])) +
            rightMaurerCartan (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ]))) p ![w]) ξ =
      (let A : ℍ[ℝ] := ((p.1⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ])
      let B : ℍ[ℝ] := ((p.2⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ])
      let d₁ : ℍ[ℝ] := w.1 * p.2 + (p.1 : ℍ[ℝ]) * w.2
      let d₂ : ℍ[ℝ] := -(A * w.1 * A) * B + A * -(B * w.2 * B)
      ((B * A * d₁ + d₁ * (B * A)) * ξ.1).re +
        (((p.2 : ℍ[ℝ]) * p.1 * d₂ + d₂ * ((p.2 : ℍ[ℝ]) * p.1)) * ξ.2).re) := by
  have e1 : Manifold.pullback (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])) (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])) doubleMoment (V := ℍ[ℝ] × ℍ[ℝ])
        (leftMaurerCartan (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])) (G := ℍ[ℝ]ˣ × ℍ[ℝ]ˣ) + rightMaurerCartan (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ]))) p ![w] =
      (leftMaurerCartan (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])) (doubleMoment p) + rightMaurerCartan (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])) (doubleMoment p))
        ![mfderiv (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])) (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])) doubleMoment p w] :=
    congrArg (⇑(leftMaurerCartan (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])) (doubleMoment p) + rightMaurerCartan (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])) (doubleMoment p)))
      (funext fun i => by fin_cases i; rfl)
  refine (congrArg (fun X => quatPairForm.form X ξ) e1).trans ?_
  have key : ∀ L R : ℍ[ℝ] × ℍ[ℝ],
      quatPairForm.form (L + R) ξ = ((L.1 + R.1) * ξ.1).re + ((L.2 + R.2) * ξ.2).re :=
    fun _ _ => rfl
  refine (key (@id (ℍ[ℝ] × ℍ[ℝ]) (leftMaurerCartan (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])) (doubleMoment p)
      ![mfderiv (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])) (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])) doubleMoment p w]))
    (@id (ℍ[ℝ] × ℍ[ℝ]) (rightMaurerCartan (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])) (doubleMoment p)
      ![mfderiv (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])) (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])) doubleMoment p w]))).trans ?_
  refine (congrArg₂ (fun L R : ℍ[ℝ] × ℍ[ℝ] => ((L.1 + R.1) * ξ.1).re + ((L.2 + R.2) * ξ.2).re)
    (leftMaurerCartan_pair (doubleMoment p) _) (rightMaurerCartan_pair (doubleMoment p) _)).trans ?_
  have hd := mfderiv_doubleMoment p w
  have key2 : ∀ D D' : ℍ[ℝ] × ℍ[ℝ], D = D' →
      (((((doubleMoment p).1⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ]) * D.1 +
            D.1 * (((doubleMoment p).1⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ])) * ξ.1).re +
        (((((doubleMoment p).2⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ]) * D.2 +
            D.2 * (((doubleMoment p).2⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ])) * ξ.2).re =
      (((((doubleMoment p).1⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ]) * D'.1 +
            D'.1 * (((doubleMoment p).1⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ])) * ξ.1).re +
        (((((doubleMoment p).2⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ]) * D'.2 +
            D'.2 * (((doubleMoment p).2⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ])) * ξ.2).re := fun _ _ h => by rw [h]
  refine (key2 _ _ hd).trans ?_
  simp only [doubleMoment, mul_inv_rev, inv_inv, Units.val_mul]

/-- **The double of `ℍˣ` is a quasi-Hamiltonian `ℍˣ × ℍˣ`-space.** -/
theorem isQuasiHamiltonian_double :
    @IsQuasiHamiltonian (ℍ[ℝ] × ℍ[ℝ]) (ModelProd ℍ[ℝ] ℍ[ℝ]) (ℍ[ℝ]ˣ × ℍ[ℝ]ˣ) _ _ _
      (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])) _ _ _ _ (ℍ[ℝ] × ℍ[ℝ]) (ModelProd ℍ[ℝ] ℍ[ℝ])
      (ℍ[ℝ]ˣ × ℍ[ℝ]ˣ) _ _ _ (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])) _ _ doubleAction _ _
      quatPairForm doubleForm doubleMoment := by
  let _ : MulAction (ℍ[ℝ]ˣ × ℍ[ℝ]ˣ) (ℍ[ℝ]ˣ × ℍ[ℝ]ˣ) := doubleAction
  let II := 𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])
  let J := 𝓘(ℝ, ℍ[ℝ])
  refine ⟨?_, ?_, ?_, ?_, ?_, extDeriv_double, ?_, ?_⟩
  · let _ : SMul (ℍ[ℝ]ˣ × ℍ[ℝ]ˣ) (ℍ[ℝ]ˣ × ℍ[ℝ]ˣ) := doubleAction.toSMul
    apply @ContMDiffSMul.mk
    exact (((contMDiff_fst.comp contMDiff_fst).mul (contMDiff_fst.comp contMDiff_snd)).mul
      (contMDiff_snd.comp contMDiff_fst).inv).prodMk
      (((contMDiff_snd.comp contMDiff_fst).mul (contMDiff_snd.comp contMDiff_snd)).mul
        (contMDiff_fst.comp contMDiff_fst).inv)
  · exact (((isSmoothForm_leftMaurerCartan.pullback contMDiff_fst).wedgeOne quatForm.formCLM
      (isSmoothForm_rightMaurerCartan.pullback contMDiff_snd)).add
      ((isSmoothForm_rightMaurerCartan.pullback contMDiff_fst).wedgeOne quatForm.formCLM
      (isSmoothForm_leftMaurerCartan.pullback contMDiff_snd))).const_smul _
  · exact (contMDiff_fst.mul contMDiff_snd).prodMk (contMDiff_fst.inv.mul contMDiff_snd.inv)
  · intro g p
    show (g.1 * p.1 * g.2⁻¹ * (g.2 * p.2 * g.1⁻¹),
      (g.1 * p.1 * g.2⁻¹)⁻¹ * (g.2 * p.2 * g.1⁻¹)⁻¹) =
      (g.1 * (p.1 * p.2) * g.1⁻¹, g.2 * (p.1⁻¹ * p.2⁻¹) * g.2⁻¹)
    simp [mul_assoc]
  · intro g
    funext p
    ext z
    obtain ⟨v, w, rfl⟩ : ∃ v w : ℍ[ℝ] × ℍ[ℝ], z = ![v, w] :=
      ⟨z 0, z 1, funext fun i => by fin_cases i <;> rfl⟩
    refine Eq.trans ?_ (doubleForm_smul g p v w)
    refine congrArg (doubleForm (g.1 * p.1 * g.2⁻¹, g.2 * p.2 * g.1⁻¹)) (funext fun i => ?_)
    fin_cases i
    · exact mfderiv_doubleAction g p v
    · exact mfderiv_doubleAction g p w
  · intro ξ p w
    obtain ⟨a, b⟩ := p
    have hv := generatingVectorField_double (a, b) ξ
    refine Eq.trans (congrArg (fun v => doubleForm (a, b) ![v, w]) hv) ?_
    refine (doubleForm_apply (a, b) _ w).trans ((double_moment_identity a b ξ.1 ξ.2 w).trans ?_)
    exact congrArg ((1 / 2 : ℝ) * ·) (doubleMoment_pairing (a, b) ξ w).symm
  · intro p v
    obtain ⟨a, b⟩ := p
    refine (double_kernel a b v).trans ?_
    have had : ∀ (c : ℍ[ℝ]ˣ × ℍ[ℝ]ˣ) (X : ℍ[ℝ] × ℍ[ℝ]),
        @id (ℍ[ℝ] × ℍ[ℝ]) (adjointRep II c X) =
          ((c.1 : ℍ[ℝ]) * X.1 * ((c.1⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ]),
            (c.2 : ℍ[ℝ]) * X.2 * ((c.2⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ])) := fun c X =>
      (adjointRep_prod c X).trans (Prod.ext (LieGroup.Sanity.adjointRep_units c.1 X.1)
        (LieGroup.Sanity.adjointRep_units c.2 X.2))
    constructor
    · rintro ⟨x, y, hx, hy, hv⟩
      refine ⟨((x, y) : ℍ[ℝ] × ℍ[ℝ]), (had _ _).trans ?_,
        (generatingVectorField_double (a, b) (x, y)).trans hv⟩
      show ((((a * b : ℍ[ℝ]ˣ)) : ℍ[ℝ]) * x * (((a * b)⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ]),
        (((a⁻¹ * b⁻¹ : ℍ[ℝ]ˣ)) : ℍ[ℝ]) * y * (((a⁻¹ * b⁻¹)⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ])) = (-x, -y)
      simp only [mul_inv_rev, inv_inv, Units.val_mul]
      exact Prod.ext hx hy
    · rintro ⟨ξ, hξ, hv⟩
      have e := (had _ ξ).symm.trans hξ
      refine ⟨(@id (ℍ[ℝ] × ℍ[ℝ]) ξ).1, (@id (ℍ[ℝ] × ℍ[ℝ]) ξ).2, ?_, ?_,
        (generatingVectorField_double (a, b) ξ).symm.trans hv⟩
      · refine Eq.trans ?_ (congrArg Prod.fst e)
        simp [doubleMoment, mul_assoc]
        rfl
      · refine Eq.trans ?_ (congrArg Prod.snd e)
        simp [doubleMoment, mul_assoc]
        rfl

/-- The Cartan form of `ℍˣ` is left invariant: at every `g` its value on `(g u, g v, g w)` is
`(1/2) Re (u [v, w])`. -/
theorem cartanThreeForm_leftInvariant (m : OrthogonalStructure 𝓘(ℝ, ℍ[ℝ]) ℍ[ℝ]ˣ)
    (hm : ∀ X Y : ℍ[ℝ], m.form X Y = (X * Y).re) (g : ℍ[ℝ]ˣ) (u v w : ℍ[ℝ]) :
    m.cartanThreeForm g ![(g : ℍ[ℝ]) * u, (g : ℍ[ℝ]) * v, (g : ℍ[ℝ]) * w] =
      1 / 2 * (u * (v * w - w * v)).re := by
  refine (cartanThreeForm_apply m g _ _ _).trans ?_
  have hθ : ∀ x : ℍ[ℝ], (mfderiv 𝓘(ℝ, ℍ[ℝ]) 𝓘(ℝ, ℍ[ℝ]) (fun h : ℍ[ℝ]ˣ => g⁻¹ * h) g
      ((g : ℍ[ℝ]) * x) : ℍ[ℝ]) = x :=
    fun x => (Units.maurerCartan_apply g _).trans (Units.inv_mul_cancel_left g x)
  have hβ : ∀ a b : ℍ[ℝ],
      lieBracketCLM 𝓘(ℝ, ℍ[ℝ]) ℍ[ℝ]ˣ a b = a * b - b * a := fun a b =>
    Units.lie_eq_mul_sub_mul (R := ℍ[ℝ]) a b
  have hf : ∀ a b : ℍ[ℝ], m.formCLM a b = (a * b).re := hm
  simp only [hθ, hβ, hf]
  simp [Quaternion.re_mul]
  ring

/-- On the plane with the trivial action of `ℍˣ`, a nowhere vanishing multiple `f dx ∧ dy` of the
area form and a constant map `c` make a quasi-Hamiltonian space exactly when `f` is smooth and
`c` is central: symplectic manifolds with trivial action and central moment value, and no more. -/
theorem plane_isQuasiHamiltonian_iff (m : OrthogonalStructure 𝓘(ℝ, ℍ[ℝ]) ℍ[ℝ]ˣ) (c : ℍ[ℝ]ˣ)
    (f : ℝ × ℝ → ℝ) (hf : ∀ x, f x ≠ 0) [MulAction ℍ[ℝ]ˣ (ℝ × ℝ)]
    (htriv : ∀ (g : ℍ[ℝ]ˣ) (x : ℝ × ℝ), g • x = x) :
    IsQuasiHamiltonian 𝓘(ℝ, ℝ × ℝ) m (fun x => f x • planeArea) (fun _ => c) ↔
      ContDiff ℝ ∞ f ∧ ∀ g : ℍ[ℝ]ˣ, g * c = c * g := by
  constructor
  · intro h
    refine ⟨?_, fun g => ?_⟩
    · have h1 := (Manifold.isSmoothForm_self_iff _).1 h.isSmoothForm
      have h2 := (ContinuousAlternatingMap.apply ℝ (ℝ × ℝ) ℝ ![((1 : ℝ), (0 : ℝ)), (0, 1)]).contDiff
        (n := ∞) |>.comp h1
      convert h2 using 1
      funext x
      show f x = f x * planeArea ![((1 : ℝ), (0 : ℝ)), (0, 1)]
      rw [planeArea_apply]
      simp
    · have h1 : c = g * c * g⁻¹ := h.momentMap_smul g (0, 0)
      calc g * c = g * c * g⁻¹ * g := by group
        _ = c * g := by rw [← h1]
  rintro ⟨hs, hc⟩
  have hg : ∀ (ξ : ℍ[ℝ]) (x : ℝ × ℝ),
      generatingVectorField (G := ℍ[ℝ]ˣ) 𝓘(ℝ, ℍ[ℝ]) 𝓘(ℝ, ℝ × ℝ) ξ x = 0 :=
    fun ξ x => generatingVectorField_trivial (R := ℍ[ℝ]) 𝓘(ℝ, ℝ × ℝ) htriv x ξ
  have hz : ∀ x : ℝ × ℝ, ∀ v : ℝ × ℝ,
      mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℍ[ℝ]) (fun _ : ℝ × ℝ => c) x v = 0 := fun x v => by
    rw [mfderiv_const]; rfl
  refine ⟨⟨?_⟩, ?_, contMDiff_const, fun g x => ?_, fun g => ?_, ?_, fun ξ x v => ?_,
    fun x v => ?_⟩
  · exact contMDiff_snd.congr fun p => htriv p.1 p.2
  · exact (Manifold.isSmoothForm_self_iff _).2 (hs.smul contDiff_const)
  · show c = g * c * g⁻¹
    rw [hc g, mul_inv_cancel_right]
  · funext x
    ext z
    show f (g • x) * planeArea (fun i => mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ)
      (fun y : ℝ × ℝ => g • y) x (z i)) = f x * planeArea z
    rw [show (fun y : ℝ × ℝ => g • y) = id from funext (htriv g), mfderiv_id, htriv]
    rfl
  · funext x
    exact (threeForm_plane_eq_zero _).trans (threeForm_plane_eq_zero _).symm
  · have e : (show ℍ[ℝ] from Manifold.pullback 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℍ[ℝ]) (fun _ => c)
        (leftMaurerCartan 𝓘(ℝ, ℍ[ℝ]) + rightMaurerCartan 𝓘(ℝ, ℍ[ℝ])) x ![v]) = 0 := by
      refine Eq.trans (congrArg (⇑(leftMaurerCartan 𝓘(ℝ, ℍ[ℝ]) c +
        rightMaurerCartan 𝓘(ℝ, ℍ[ℝ]) c)) (funext fun i => ?_))
        (ContinuousAlternatingMap.map_coord_zero _ (m := fun _ => 0) 0 rfl)
      fin_cases i
      exact hz x v
    rw [e]
    refine (congrArg (fun u : ℝ × ℝ => f x * planeArea ![u, v]) (hg ξ x)).trans ?_
    refine Eq.trans ?_ (mul_eq_zero_of_right _ (LinearMap.congr_fun (map_zero m.form) ξ)).symm
    exact mul_eq_zero_of_right _ (planeArea.map_coord_zero (0 : Fin 2) rfl)
  · constructor
    · intro h
      have h0 : v = 0 := planeArea_kernel v fun w => (mul_eq_zero.1 (h w)).resolve_left (hf x)
      refine ⟨0, ?_, (hg 0 x).trans h0.symm⟩
      rw [map_zero, neg_zero]
    · rintro ⟨ξ, -, rfl⟩ w
      refine (congrArg (fun u : ℝ × ℝ => f x * planeArea ![u, w]) (hg ξ x)).trans ?_
      exact mul_eq_zero_of_right _ (planeArea.map_coord_zero (0 : Fin 2) rfl)

/-- The zero form on the plane with trivial action is too degenerate. -/
theorem not_isQuasiHamiltonian_zero (m : OrthogonalStructure 𝓘(ℝ, ℍ[ℝ]) ℍ[ℝ]ˣ)
    [MulAction ℍ[ℝ]ˣ (ℝ × ℝ)] (htriv : ∀ (g : ℍ[ℝ]ˣ) (x : ℝ × ℝ), g • x = x) :
    ¬ IsQuasiHamiltonian 𝓘(ℝ, ℝ × ℝ) m (fun _ : ℝ × ℝ => (0 : (ℝ × ℝ) [⋀^Fin 2]→L[ℝ] ℝ))
      (fun _ => (1 : ℍ[ℝ]ˣ)) := fun h => by
  obtain ⟨ξ, -, hξ⟩ := (h.kernel_eq (0, 0) ((1 : ℝ), (0 : ℝ))).1 fun _ => rfl
  have := hξ.symm.trans (generatingVectorField_trivial (R := ℍ[ℝ]) 𝓘(ℝ, ℝ × ℝ) htriv _ ξ)
  exact one_ne_zero (congrArg Prod.fst (show ((1 : ℝ), (0 : ℝ)) = 0 from this))

/-- On the plane with its area form and constant moment map, a group element acting linearly has
determinant one: the two-form is invariant. -/
theorem planeArea_linear_action_det (m : OrthogonalStructure 𝓘(ℝ, ℝ) ℝˣ)
    [action : MulAction ℝˣ (ℝ × ℝ)] (g : ℝˣ) (A : (ℝ × ℝ) →L[ℝ] ℝ × ℝ)
    (hA : ∀ x, action.toSMul.smul g x = A x)
    (h : IsQuasiHamiltonian 𝓘(ℝ, ℝ × ℝ) m (fun _ : ℝ × ℝ => planeArea) (fun _ => (1 : ℝˣ))) :
    (A (1, 0)).1 * (A (0, 1)).2 - (A (0, 1)).1 * (A (1, 0)).2 = 1 := by
  have hd : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun x => action.toSMul.smul g x) 0 = A := by
    rw [funext hA, mfderiv_eq_fderiv]
    exact A.fderiv
  have e := DFunLike.congr_fun (congrFun (h.pullback_smul g) 0) ![((1 : ℝ), (0 : ℝ)), (0, 1)]
  have hA' : (fun i => mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun x => action.toSMul.smul g x) 0
      (![((1 : ℝ), (0 : ℝ)), (0, 1)] i)) = ![A (1, 0), A (0, 1)] := funext fun i => by
    rw [hd]; fin_cases i <;> rfl
  have e' : planeArea ![A (1, 0), A (0, 1)] = planeArea ![((1 : ℝ), (0 : ℝ)), (0, 1)] :=
    (congrArg planeArea hA').symm.trans ((Manifold.pullback_apply _ _ _ _).symm.trans e)
  simpa [planeArea_apply] using e'

/-- With a constant moment map the form has to be closed: the non-degenerate form
`(1 + x₂²) dx₀dx₁ + dx₂dx₃` of four-space gives no quasi-Hamiltonian space. -/
theorem not_isQuasiHamiltonian_fourForm (m : OrthogonalStructure 𝓘(ℝ, ℝ) ℝˣ)
    [MulAction ℝˣ (Fin 4 → ℝ)] :
    ¬ IsQuasiHamiltonian 𝓘(ℝ, Fin 4 → ℝ) m fourForm (fun _ => (1 : ℝˣ)) := by
  intro h
  refine extDeriv_fourForm_ne_zero (h.extDeriv_eq.trans (funext fun x => ?_))
  ext v
  show -(Manifold.pullback 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, ℝ) (fun _ => (1 : ℝˣ)) m.cartanThreeForm x v) = 0
  rw [pullback_const_apply, neg_zero]

/-- For a trivial action the reduced space is the level set, with the subspace topology. -/
theorem reducedSpace_trivial {G M : Type} [TopologicalSpace G] [Group G] [TopologicalSpace M]
    [MulAction G M] (htriv : ∀ (g : G) (x : M), g • x = x) (Φ : M → G) (μ : G) :
    ∃ e : {x : M // Φ x = μ} ≃ₜ reducedSpace Φ μ, ∀ z, e z = Quotient.mk _ z := by
  have hr : ∀ z z' : {x : M // Φ x = μ},
      (Quotient.mk _ z : reducedSpace Φ μ) = Quotient.mk _ z' → z = z' := fun z z' h => by
    obtain ⟨g, hg⟩ := Quotient.exact h
    exact Subtype.ext ((htriv g.1 z'.1).symm.trans hg).symm
  exact ⟨(Equiv.ofBijective _ ⟨hr, Quotient.mk_surjective⟩).toHomeomorphOfContinuousOpen
    continuous_quotient_mk' (fun U hU => isOpen_coinduced.2 (by
      convert hU using 1
      ext z
      exact ⟨fun ⟨z', h, e⟩ => hr _ _ e ▸ h, fun h => ⟨z, h, rfl⟩⟩)), fun _ => rfl⟩

/-- For conjugation, with the identity as map, the reduced space at every value is a point. -/
theorem reducedSpace_conj (μ : ℍ[ℝ]ˣ) :
    letI : MulAction ℍ[ℝ]ˣ ℍ[ℝ]ˣ :=
      MulAction.compHom _ (ConjAct.toConjAct (G := ℍ[ℝ]ˣ)).toMonoidHom
    Nonempty (Unique (reducedSpace (id : ℍ[ℝ]ˣ → ℍ[ℝ]ˣ) μ)) := by
  let _ : MulAction ℍ[ℝ]ˣ ℍ[ℝ]ˣ := MulAction.compHom _ (ConjAct.toConjAct (G := ℍ[ℝ]ˣ)).toMonoidHom
  refine ⟨⟨⟨Quotient.mk _ ⟨μ, rfl⟩⟩, fun q => ?_⟩⟩
  induction q using Quotient.inductionOn with
  | h z => exact congrArg _ (Subtype.ext z.2)

/-- Reduction divides by the centraliser, not by the whole group: for left multiplication of
`ℍˣ` on itself and a constant map `c`, the points `x` and `y` are identified exactly when
`x y⁻¹` commutes with `c`. -/
theorem reducedSpace_centralizer : ∀ c : ℍ[ℝ]ˣ,
    ∃ π : {_z : ℍ[ℝ]ˣ // c = c} → reducedSpace (fun _ : ℍ[ℝ]ˣ => c) c, Function.Surjective π ∧
      ∀ x y, π x = π y ↔ x.1 * y.1⁻¹ * c = c * (x.1 * y.1⁻¹) := by
  refine fun c => ⟨fun z => Quotient.mk _ z, Quotient.mk_surjective, fun x y =>
    ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨g, hg⟩ := Quotient.exact h
    have hgx : g.1 = x.1 * y.1⁻¹ := eq_mul_inv_of_mul_eq hg
    rw [← hgx]
    exact (g.2 c rfl).symm
  · have hmem : x.1 * y.1⁻¹ ∈ Subgroup.centralizer ({c} : Set ℍ[ℝ]ˣ) := fun k hk => by
      rw [Set.mem_singleton_iff.1 hk, h]
    exact Quotient.sound (show x.1 ∈ MulAction.orbit
      (Subgroup.centralizer ({c} : Set ℍ[ℝ]ˣ)) y.1 from
        ⟨⟨x.1 * y.1⁻¹, hmem⟩, inv_mul_cancel_right x.1 y.1⟩)

/-- The non-zero reals translating the plane, `g • (x, y) = (x + log |g|, y)`, with the area form
and the map `exp y`: for an abelian group a quasi-Hamiltonian space is a Hamiltonian space read
through the exponential. -/
theorem isQuasiHamiltonian_translation (m : OrthogonalStructure 𝓘(ℝ, ℝ) ℝˣ)
    (hm : ∀ X Y : ℝ, m.form X Y = X * Y) [action : MulAction ℝˣ (ℝ × ℝ)]
    (hact : ∀ (g : ℝˣ) (x : ℝ × ℝ), action.toSMul.smul g x = (x.1 + Real.log g, x.2)) :
    IsQuasiHamiltonian 𝓘(ℝ, ℝ × ℝ) m (fun _ : ℝ × ℝ => planeArea) expUnit := by
  have hgen : ∀ (ξ : ℝ) (x : ℝ × ℝ),
      @id (ℝ × ℝ) (generatingVectorField (G := ℝˣ) 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ξ x) = (ξ, 0) := by
    intro ξ x
    show @id (ℝ × ℝ) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ)
      (fun g : ℝˣ => action.toSMul.smul g x) 1 ξ) = _
    rw [show (fun g : ℝˣ => action.toSMul.smul g x) = fun g : ℝˣ => (x.1 + Real.log g, x.2) from
      funext fun g => hact g x, (hasMFDerivAt_translate x.1 x.2).mfderiv]
    rfl
  have had : ∀ (g : ℝˣ) (X : ℝ), @id ℝ (adjointRep 𝓘(ℝ, ℝ) g X) = X := fun g X =>
    (adjointRep_units_eq g X).trans (by rw [mul_comm (g : ℝ) X, Units.mul_inv_cancel_right])
  refine ⟨?_,
    (Manifold.isSmoothForm_self_iff _).2 contDiff_const, contMDiff_expUnit,
    fun g x => ?_, fun g => ?_, ?_, fun ξ x v => ?_, fun x v => ?_⟩
  · let _ : SMul ℝˣ (ℝ × ℝ) := action.toSMul
    apply @ContMDiffSMul.mk
    refine ContMDiff.congr (f := fun p : ℝˣ × (ℝ × ℝ) => (p.2.1 + Real.log p.1, p.2.2)) ?_
      fun p => hact p.1 p.2
    intro p
    refine ContMDiffAt.prodMk_space ?_ (contDiff_snd.comp_contMDiff contMDiff_snd).contMDiffAt
    exact (contDiff_fst.comp_contMDiff contMDiff_snd).contMDiffAt.add
      (ContDiffAt.comp_contMDiffAt (f := fun q : ℝˣ × (ℝ × ℝ) => (q.1 : ℝ))
        (Real.contDiffAt_log.2 (Units.ne_zero p.1))
        ((Units.contMDiff_val.comp contMDiff_fst).contMDiffAt))
  · refine (congrArg expUnit (hact g x)).trans ?_
    rw [mul_inv_cancel_comm]
    rfl
  · funext x
    ext z
    show planeArea (fun i => mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ)
      (fun y : ℝ × ℝ => action.toSMul.smul g y) x (z i)) = planeArea z
    rw [show (fun y : ℝ × ℝ => action.toSMul.smul g y) = fun y : ℝ × ℝ => y + (Real.log g, 0) from
      funext fun y => (hact g y).trans (Prod.ext rfl (add_zero y.2).symm),
      mfderiv_eq_fderiv, fderiv_add_const, fderiv_fun_id]
    rfl
  · funext x
    exact (threeForm_plane_eq_zero _).trans (threeForm_plane_eq_zero _).symm
  · have hd : @id ℝ (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) expUnit x v) =
        Real.exp x.2 * (@id (ℝ × ℝ) v).2 := by
      rw [(hasMFDerivAt_expUnit x).mfderiv]
      rfl
    refine (congrArg (fun u : ℝ × ℝ => planeArea ![u, v]) (hgen ξ x)).trans ?_
    refine (planeArea_apply _ _).trans ?_
    have key : ∀ L R : ℝ, L = (@id (ℝ × ℝ) v).2 → R = (@id (ℝ × ℝ) v).2 →
        (@id ℝ ξ) * (@id (ℝ × ℝ) v).2 - (@id (ℝ × ℝ) v).1 * 0 = 1 / 2 * m.form (L + R) ξ :=
      fun L R hL hR => by
        refine Eq.trans ?_ (congrArg ((1 / 2 : ℝ) * ·) (hm (L + R) ξ)).symm
        rw [hL, hR]
        show (@id ℝ ξ) * _ - _ = 1 / 2 * (((@id (ℝ × ℝ) v).2 + (@id (ℝ × ℝ) v).2) * @id ℝ ξ)
        ring
    have hpb : Manifold.pullback 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) expUnit
        (leftMaurerCartan 𝓘(ℝ, ℝ) + rightMaurerCartan 𝓘(ℝ, ℝ)) x ![v] =
        (leftMaurerCartan 𝓘(ℝ, ℝ) (expUnit x) + rightMaurerCartan 𝓘(ℝ, ℝ) (expUnit x))
          ![mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) expUnit x v] :=
      congrArg (⇑(leftMaurerCartan 𝓘(ℝ, ℝ) (expUnit x) + rightMaurerCartan 𝓘(ℝ, ℝ) (expUnit x)))
        (funext fun i => by fin_cases i; rfl)
    refine Eq.trans (key _ _ ?_ ?_) (congrArg (fun X => 1 / 2 * m.form X ξ) hpb).symm
    · refine (leftMaurerCartan_units (expUnit x) _).trans ?_
      rw [show mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) expUnit x v = _ from hd]
      exact inv_mul_cancel_left₀ (Real.exp_ne_zero _) _
    · refine (rightMaurerCartan_units (expUnit x) _).trans ?_
      rw [show mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) expUnit x v = _ from hd, mul_comm]
      exact inv_mul_cancel_left₀ (Real.exp_ne_zero _) _
  · constructor
    · intro h
      refine ⟨(0 : ℝ), (map_zero _).trans neg_zero.symm, ?_⟩
      exact (hgen 0 x).trans (planeArea_kernel v h).symm
    · rintro ⟨ξ, hξ, rfl⟩ w
      have h0 : @id ℝ ξ = 0 := by
        have h1 : @id ℝ ξ = -(@id ℝ ξ) := (had (expUnit x) ξ).symm.trans hξ
        linarith
      refine (congrArg (fun u : ℝ × ℝ => planeArea ![u, w]) (hgen ξ x)).trans ?_
      exact planeArea.map_coord_zero (0 : Fin 2) (Prod.ext h0 rfl)


section MinimalDegeneracy

variable {E H G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace G] [ChartedSpace H G]
  [Group G] [LieGroup I ∞ G] {F K : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace K] {J : ModelWithCorners ℝ F K} {M : Type} [TopologicalSpace M]
  [ChartedSpace K M] [MulAction G M] [IsManifold J ∞ M]

/-- For a positive definite form the kernel axiom can be replaced by: the kernel of the two-form
meets the kernel of the differential of the moment map only in zero. -/
theorem isQuasiHamiltonian_iff_inter_ker (m : OrthogonalStructure I G)
    (hm : ∀ X, X ≠ 0 → 0 < m.form X X) (σ : (x : M) → TangentSpace J x [⋀^Fin 2]→L[ℝ] ℝ)
    (Φ : M → G) :
    IsQuasiHamiltonian J m σ Φ ↔
      (ContMDiffSMul I J ∞ G M ∧ Manifold.IsSmoothForm J σ ∧ ContMDiff J I ∞ Φ ∧
        (∀ (g : G) (x : M), Φ (g • x) = g * Φ x * g⁻¹) ∧
        (∀ g : G, Manifold.pullback J J (fun x : M => g • x) σ = σ) ∧
        Manifold.extDeriv J σ = -Manifold.pullback J I Φ m.cartanThreeForm ∧
        (∀ (ξ : GroupLieAlgebra I G) (x : M) (v : TangentSpace J x),
          σ x ![generatingVectorField I J ξ x, v] =
            1 / 2 * m.form (show E from
              Manifold.pullback J I Φ (leftMaurerCartan I + rightMaurerCartan I) x ![v]) ξ) ∧
        ∀ (x : M) (v : TangentSpace J x), (∀ w, σ x ![v, w] = 0) →
          mfderiv J I Φ x v = 0 → v = 0) := by
  constructor
  · intro h
    refine ⟨h.contMDiffSMul, h.isSmoothForm, h.contMDiff_momentMap, h.momentMap_smul,
      h.pullback_smul, h.extDeriv_eq, h.apply_generatingVectorField, fun x v hv hd => ?_⟩
    refine h.disjoint x hv ?_
    show (mfderiv I I (fun k : G => (Φ x)⁻¹ * k) (Φ x) : E →L[ℝ] E) (mfderiv J I Φ x v) = 0
    rw [hd]
    exact map_zero _
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    refine isQuasiHamiltonian_of_disjoint hm h1 h2 h3 h4 h5 h6 (fun x ξ w => ?_) fun x u hu hd => ?_
    · have h' := h7 ξ x w
      rw [← one_div, m.bilin_comm, ← pullback_leftMaurerCartan_add_right]
      exact h'
    · refine h8 x u hu ?_
      have hc : mfderiv I I ((fun k : G => Φ x * k) ∘ fun k : G => (Φ x)⁻¹ * k) (Φ x)
          (mfderiv J I Φ x u) = mfderiv J I Φ x u := by
        rw [show ((fun k : G => Φ x * k) ∘ fun k : G => (Φ x)⁻¹ * k) = id from
          funext fun k => mul_inv_cancel_left _ _, mfderiv_id]
        rfl
      rw [mfderiv_comp _ (contMDiff_mul_left.mdifferentiableAt (n := ∞) (by simp))
        (contMDiff_mul_left.mdifferentiableAt (n := ∞) (by simp))] at hc
      rw [← hc]
      show (mfderiv I I (fun k : G => Φ x * k) ((Φ x)⁻¹ * Φ x) : E →L[ℝ] E)
        (mfderiv I I (fun k : G => (Φ x)⁻¹ * k) (Φ x) (mfderiv J I Φ x u)) = 0
      rw [show mfderiv I I (fun k : G => (Φ x)⁻¹ * k) (Φ x) (mfderiv J I Φ x u) = 0 from hd]
      exact map_zero _

end MinimalDegeneracy

section CompactExample

open Metric
open scoped RealInnerProductSpace

set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 1024

local instance : Fact (Module.finrank ℝ ℍ[ℝ] = 3 + 1) := ⟨Quaternion.finrank_eq_four⟩

/-- The group of unit quaternions, a copy of `SU(2)`. -/
abbrev UnitQuatGroup : Type := sphere (0 : ℍ[ℝ]) 1

/-- The unit quaternions are a smooth Lie group. -/
theorem lieGroup_sphere : LieGroup (𝓡 3) ∞ UnitQuatGroup :=
  Manifold.lieGroup_unitSphere_quaternion.of_le (by simp)

attribute [local instance] lieGroup_sphere

/-- The derivative at `1` of the inclusion of the unit quaternions. -/
def sphereIncl : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℍ[ℝ] :=
  mfderiv (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (fun x : UnitQuatGroup => (x : ℍ[ℝ])) 1

theorem injective_mfderiv_sphereIncl : Function.Injective sphereIncl :=
  injective_mvfderiv_subtypeVal_sphere (1 : UnitQuatGroup)

/-- The adjoint action of a unit quaternion is conjugation of imaginary quaternions. -/
theorem sphereIncl_adjointRep (g : UnitQuatGroup) (X : EuclideanSpace ℝ (Fin 3)) :
    sphereIncl (adjointRep (𝓡 3) g X) = (g : ℍ[ℝ]) * sphereIncl X * star (g : ℍ[ℝ]) := by
  have hi : MDifferentiable (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (fun x : UnitQuatGroup => (x : ℍ[ℝ])) :=
    (contMDiff_coe_sphere (m := ∞)).mdifferentiable (by simp)
  have hc := mfderiv_comp_apply_of_eq (g := fun x : UnitQuatGroup => (x : ℍ[ℝ]))
    (f := fun a : UnitQuatGroup => g * a * g⁻¹) (1 : UnitQuatGroup) (hi 1)
    (mdifferentiableAt_conj (𝓡 3) g 1)
    (by simp) X
  have he : (fun x : UnitQuatGroup => (x : ℍ[ℝ])) ∘ (fun a : UnitQuatGroup => g * a * g⁻¹) =
      ⇑(ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] (g : ℍ[ℝ]) (star (g : ℍ[ℝ]))) ∘
        fun x : UnitQuatGroup => (x : ℍ[ℝ]) := funext fun a => by
    rw [Function.comp_apply, Function.comp_apply, ContinuousLinearMap.mulLeftRight_apply,
      ← Manifold.coe_inv_unitSphere_quaternion]
    rfl
  rw [he, mfderiv_comp (1 : UnitQuatGroup)
    (ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] (g : ℍ[ℝ])
      (star (g : ℍ[ℝ]))).differentiableAt.mdifferentiableAt (hi 1),
    mfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at hc
  refine hc.symm.trans ?_
  show ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] (g : ℍ[ℝ]) (star (g : ℍ[ℝ])) (sphereIncl X) = _
  rw [ContinuousLinearMap.mulLeftRight_apply]

/-- The inner product of imaginary quaternions on the Lie algebra of `S³ = SU(2)`. -/
def sphereInner : OrthogonalStructure (𝓡 3) UnitQuatGroup where
  form := (innerₗ ℍ[ℝ]).compl₁₂ sphereIncl.toLinearMap sphereIncl.toLinearMap
  nondegenerate := by
    have h : ∀ X, ⟪sphereIncl X, sphereIncl X⟫ = 0 → X = 0 := fun X hX =>
      injective_mfderiv_sphereIncl ((inner_self_eq_zero.1 hX).trans (map_zero _).symm)
    exact ⟨fun X hX => h X (hX X), fun X hX => h X (hX X)⟩
  isSymm := ⟨fun X Y => real_inner_comm (sphereIncl Y) (sphereIncl X)⟩
  adjoint_invariant g X Y := by
    show ⟪sphereIncl (adjointRep (𝓡 3) g X), sphereIncl (adjointRep (𝓡 3) g Y)⟫ =
      ⟪sphereIncl X, sphereIncl Y⟫
    erw [sphereIncl_adjointRep, sphereIncl_adjointRep]
    rw [Quaternion.inner_def, Quaternion.inner_def]
    have hg : star (g : ℍ[ℝ]) * (g : ℍ[ℝ]) = 1 := by
      rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self,
        mem_sphere_zero_iff_norm.1 g.2]
      simp
    rw [star_mul, star_mul, star_star]
    simp only [mul_assoc]
    rw [← mul_assoc (star (g : ℍ[ℝ])), hg, one_mul, LieGroup.Sanity.quat_re_mul_comm]
    simp only [mul_assoc, hg, mul_one]

/-- The form of `SU(2)` is positive definite. -/
theorem sphereInner_pos (X : GroupLieAlgebra (𝓡 3) UnitQuatGroup) (hX : X ≠ 0) :
    0 < sphereInner.form X X :=
  real_inner_self_pos.2 fun h =>
    hX (injective_mfderiv_sphereIncl (h.trans (map_zero sphereIncl).symm))

/-- The source's setting: the double of the compact group `SU(2)`, for a positive definite form,
is quasi-Hamiltonian. -/
theorem isQuasiHamiltonian_double_sphere :
    letI : MulAction UnitQuatGroup (UnitQuatGroup × UnitQuatGroup) :=
      MulAction.compHom _ (ConjAct.toConjAct (G := UnitQuatGroup)).toMonoidHom
    IsQuasiHamiltonian ((𝓡 3).prod (𝓡 3)) sphereInner sphereInner.doubleTwoForm
      (fun p => p.1 * p.2 * p.1⁻¹ * p.2⁻¹) :=
  LieGroup.isQuasiHamiltonian_double sphereInner sphereInner_pos

local instance (priority := high) : SMul (ConjAct UnitQuatGroup) UnitQuatGroup :=
  MulAction.toSemigroupAction.toSMul

/-- The unit quaternion `i`. -/
def sphereI : UnitQuatGroup := ⟨Quaternion.ofFour 0 1 0 0, by
  rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, sq,
    ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
  norm_num⟩

/-- The unit quaternion `j`. -/
def sphereJ : UnitQuatGroup := ⟨Quaternion.ofFour 0 0 1 0, by
  rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, sq,
    ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
  norm_num⟩

/-- `j i j⁻¹` differs from `i`. -/
theorem conj_sphereJ_ne : sphereJ * sphereI * sphereJ⁻¹ ≠ sphereI := fun h => by
  have h' : ((sphereJ * sphereI : UnitQuatGroup) : ℍ[ℝ]) = (sphereI * sphereJ : UnitQuatGroup) :=
    congrArg Subtype.val (mul_inv_eq_iff_eq_mul.1 h)
  have h'' := congrArg (fun q : ℍ[ℝ] => q.imK) h'
  simp [sphereI, sphereJ] at h''
  norm_num at h''

/-- The source's first example: the conjugacy class of `i` in `SU(2)`, which has more than one
point, carries a quasi-Hamiltonian structure with the inclusion as moment map. -/
theorem exists_isQuasiHamiltonian_class_sphere :
    letI : MulAction UnitQuatGroup (MulAction.orbit (ConjAct UnitQuatGroup) sphereI) :=
      MulAction.compHom _ (ConjAct.toConjAct (G := UnitQuatGroup)).toMonoidHom
    Nontrivial (MulAction.orbit (ConjAct UnitQuatGroup) sphereI) ∧
      ∃ (n : ℕ) (_ : ChartedSpace (EuclideanSpace ℝ (Fin n))
          (MulAction.orbit (ConjAct UnitQuatGroup) sphereI))
        (_ : IsManifold (𝓡 n) ∞ (MulAction.orbit (ConjAct UnitQuatGroup) sphereI)),
        ∃ σ : (p : MulAction.orbit (ConjAct UnitQuatGroup) sphereI) →
            TangentSpace (𝓡 n) p [⋀^Fin 2]→L[ℝ] ℝ,
          IsQuasiHamiltonian (𝓡 n) sphereInner σ Subtype.val := by
  refine ⟨⟨⟨sphereI, MulAction.mem_orbit_self _⟩, ⟨_, ConjAct.toConjAct sphereJ, rfl⟩,
    fun h => conj_sphereJ_ne (congrArg Subtype.val h).symm⟩, ?_⟩
  obtain ⟨n, c, hc, -, -, σ, -, -, h⟩ :=
    exists_isQuasiHamiltonian_conjugacyClass sphereInner sphereInner_pos sphereI
  exact ⟨n, c, hc, σ, h⟩

/-- The fusion theorem on an example: the fusion product of two doubles of `SU(2)`, with moment
map the product of the two commutators, is quasi-Hamiltonian. -/
theorem isQuasiHamiltonian_fusionForm_sphere :
    letI : MulAction UnitQuatGroup (UnitQuatGroup × UnitQuatGroup) :=
      MulAction.compHom _ (ConjAct.toConjAct (G := UnitQuatGroup)).toMonoidHom
    IsQuasiHamiltonian (((𝓡 3).prod (𝓡 3)).prod ((𝓡 3).prod (𝓡 3))) sphereInner
      (sphereInner.fusionForm (((𝓡 3).prod (𝓡 3)).prod ((𝓡 3).prod (𝓡 3)))
        (fun p : (UnitQuatGroup × UnitQuatGroup) × (UnitQuatGroup × UnitQuatGroup) =>
          (sphereInner.doubleTwoForm p.1).compContinuousLinearMap
              (mfderiv (((𝓡 3).prod (𝓡 3)).prod ((𝓡 3).prod (𝓡 3))) ((𝓡 3).prod (𝓡 3))
                Prod.fst p) +
            (sphereInner.doubleTwoForm p.2).compContinuousLinearMap
              (mfderiv (((𝓡 3).prod (𝓡 3)).prod ((𝓡 3).prod (𝓡 3))) ((𝓡 3).prod (𝓡 3))
                Prod.snd p))
        (fun p => p.1.1 * p.1.2 * p.1.1⁻¹ * p.1.2⁻¹)
        (fun p => p.2.1 * p.2.2 * p.2.1⁻¹ * p.2.2⁻¹))
      (fun p : (UnitQuatGroup × UnitQuatGroup) × (UnitQuatGroup × UnitQuatGroup) =>
        p.1.1 * p.1.2 * p.1.1⁻¹ * p.1.2⁻¹ * (p.2.1 * p.2.2 * p.2.1⁻¹ * p.2.2⁻¹)) := by
  let _ : MulAction UnitQuatGroup (UnitQuatGroup × UnitQuatGroup) :=
    MulAction.compHom _ (ConjAct.toConjAct (G := UnitQuatGroup)).toMonoidHom
  exact isQuasiHamiltonian_fusionProduct sphereInner sphereInner_pos _ _
    sphereInner.doubleTwoForm
    (fun p : UnitQuatGroup × UnitQuatGroup => p.1 * p.2 * p.1⁻¹ * p.2⁻¹)
    sphereInner.doubleTwoForm
    (fun p : UnitQuatGroup × UnitQuatGroup => p.1 * p.2 * p.1⁻¹ * p.2⁻¹)
    isQuasiHamiltonian_double_sphere isQuasiHamiltonian_double_sphere

/-- Reduction of the double of `SU(2)` at `1` gives commuting pairs up to simultaneous
conjugation: `(i, 1)` and `(j i j⁻¹, 1)` are two points of the level set with one image, and
`(1, 1)` has another. -/
theorem reducedSpace_double_sphere :
    letI : MulAction UnitQuatGroup (UnitQuatGroup × UnitQuatGroup) :=
      MulAction.compHom _ (ConjAct.toConjAct (G := UnitQuatGroup)).toMonoidHom
    ∃ π : {p : UnitQuatGroup × UnitQuatGroup // p.1 * p.2 * p.1⁻¹ * p.2⁻¹ = 1} →
        reducedSpace (fun p : UnitQuatGroup × UnitQuatGroup => p.1 * p.2 * p.1⁻¹ * p.2⁻¹) 1,
      Function.Surjective π ∧ (∃ x y, x ≠ y ∧ π x = π y) ∧ Nontrivial
        (reducedSpace (fun p : UnitQuatGroup × UnitQuatGroup => p.1 * p.2 * p.1⁻¹ * p.2⁻¹) 1) := by
  let _ : MulAction UnitQuatGroup (UnitQuatGroup × UnitQuatGroup) :=
    MulAction.compHom _ (ConjAct.toConjAct (G := UnitQuatGroup)).toMonoidHom
  let x : {p : UnitQuatGroup × UnitQuatGroup // p.1 * p.2 * p.1⁻¹ * p.2⁻¹ = 1} :=
    ⟨(sphereI, 1), by simp⟩
  let y : {p : UnitQuatGroup × UnitQuatGroup // p.1 * p.2 * p.1⁻¹ * p.2⁻¹ = 1} :=
    ⟨(sphereJ * sphereI * sphereJ⁻¹, 1), by simp⟩
  let o : {p : UnitQuatGroup × UnitQuatGroup // p.1 * p.2 * p.1⁻¹ * p.2⁻¹ = 1} :=
    ⟨(1, 1), by simp⟩
  refine ⟨fun z => Quotient.mk _ z, Quotient.mk_surjective, ⟨x, y, fun h =>
    conj_sphereJ_ne (congrArg (fun z => z.1.1) h).symm, ?_⟩, ⟨Quotient.mk _ x, Quotient.mk _ o,
      fun h => ?_⟩⟩
  · refine (Quotient.sound' ?_).symm
    refine Exists.intro ⟨sphereJ, fun k hk => by simp [Set.mem_singleton_iff.1 hk]⟩ ?_
    refine Prod.ext rfl ?_
    show sphereJ * (1 : UnitQuatGroup) * sphereJ⁻¹ = 1
    simp
  · obtain ⟨g, hg⟩ := Quotient.exact h
    have h0 : g.1 * 1 * g.1⁻¹ = (1 : UnitQuatGroup) := by rw [mul_one, mul_inv_cancel]
    have h1 : (1 : UnitQuatGroup) = sphereI := h0.symm.trans (congrArg Prod.fst hg)
    have h' := congrArg (fun q : ℍ[ℝ] => q.re) (congrArg Subtype.val h1)
    simp [sphereI] at h'

end CompactExample

section FusionLaws

universe u v w

variable {E H G : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace G] [ChartedSpace H G]
  [Group G] [LieGroup I ∞ G] (m : OrthogonalStructure I G)
  {F K : Type w} {M : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
  (J : ModelWithCorners ℝ F K) [TopologicalSpace M] [ChartedSpace K M] [IsManifold J ∞ M]

/-- The point is a unit for fusion: a constant moment map on either side adds nothing. -/
theorem fusionForm_point (σ : (x : M) → TangentSpace J x [⋀^Fin 2]→L[ℝ] ℝ) (Φ : M → G) (c : G) :
    m.fusionForm J σ Φ (fun _ => c) = σ ∧ m.fusionForm J σ (fun _ => c) Φ = σ := by
  constructor <;> refine eq_of_toBilin_eq fun x u w => ?_ <;>
    rw [fusionForm_toBilin, momentDeriv_const, momentDeriv_const] <;>
    simp [adjointEquiv]

/-- Fusion is associative: fusing `Φ₁` with `Φ₂` and then with `Φ₃`, or `Φ₂` with `Φ₃` and then
`Φ₁` with their product, gives one form. -/
theorem fusionForm_assoc (σ : (x : M) → TangentSpace J x [⋀^Fin 2]→L[ℝ] ℝ) {Φ₁ Φ₂ Φ₃ : M → G}
    (h₁ : MDifferentiable J I Φ₁) (h₂ : MDifferentiable J I Φ₂) (h₃ : MDifferentiable J I Φ₃) :
    m.fusionForm J (m.fusionForm J σ Φ₁ Φ₂) (fun x => Φ₁ x * Φ₂ x) Φ₃ =
      m.fusionForm J (m.fusionForm J σ Φ₂ Φ₃) Φ₁ fun x => Φ₂ x * Φ₃ x := by
  refine eq_of_toBilin_eq fun x u w => ?_
  have hm : ∀ X, adjointEquiv I (Φ₂ x * Φ₃ x) X =
      adjointEquiv I (Φ₂ x) (adjointEquiv I (Φ₃ x) X) := fun X => adjointRep_mul _ _ X
  have hs : ∀ X Y, m.bilin ((adjointEquiv I (Φ₂ x)).symm X) Y =
      m.bilin X (adjointEquiv I (Φ₂ x) Y) := fun X Y => by
    rw [← m.bilin_adjointEquiv (Φ₂ x), LinearEquiv.apply_symm_apply]
  simp only [fusionForm_toBilin, momentDeriv_mul (h₁ x) (h₂ x), momentDeriv_mul (h₂ x) (h₃ x),
    map_add, LinearMap.add_apply, hm, hs, LinearEquiv.apply_symm_apply]
  ring

end FusionLaws

section Reduction

variable {G₁ G₂ M : Type} [Group G₁] [Group G₂] [TopologicalSpace G₂]
  [TopologicalSpace M] [MulAction (G₁ × G₂) M]

/-- Reduction by one factor leaves the other: reducing by `G₁` at `f` leaves a moment map to
`G₂` and an action of `G₂` that is equivariant for it, both induced from the space. -/
theorem reducedSpace_partial (Φ₁ : M → G₁) (Φ₂ : M → G₂) (f : G₁)
    (h₂ : ∀ (g : G₁ × G₂) (x : M), Φ₂ (g • x) = g.2 * Φ₂ x * g.2⁻¹)
    (h₁ : ∀ (g : G₁ × G₂) (x : M), Φ₁ (g • x) = g.1 * Φ₁ x * g.1⁻¹) (hc : Continuous Φ₂) :
    letI : MulAction G₁ M := MulAction.compHom M (MonoidHom.inl G₁ G₂)
    ∃ (Ψ : reducedSpace Φ₁ f → G₂) (act : MulAction G₂ (reducedSpace Φ₁ f)),
      Continuous Ψ ∧ (∀ z : {x : M // Φ₁ x = f}, Ψ (Quotient.mk _ z) = Φ₂ z.1) ∧
      (∀ (k : G₂) (z : {x : M // Φ₁ x = f}), ∃ z' : {x : M // Φ₁ x = f},
        z'.1 = ((1, k) : G₁ × G₂) • z.1 ∧ act.toSMul.smul k (Quotient.mk _ z) = Quotient.mk _ z') ∧
      ∀ (k : G₂) (q : reducedSpace Φ₁ f), Ψ (act.toSMul.smul k q) = k * Ψ q * k⁻¹ := by
  let _ : MulAction G₁ M := MulAction.compHom M (MonoidHom.inl G₁ G₂)
  have hk : ∀ (k : G₂) (z : {x : M // Φ₁ x = f}), Φ₁ (((1, k) : G₁ × G₂) • z.1) = f :=
    fun k z => (h₁ _ _).trans (by simp [z.2])
  have hΨ : ∀ z z' : {x : M // Φ₁ x = f},
      ((MulAction.orbitRel (Subgroup.centralizer ({f} : Set G₁)) M).comap Subtype.val) z z' →
        Φ₂ z.1 = Φ₂ z'.1 := fun z z' ⟨g, hg⟩ => by
    rw [← hg]
    exact (h₂ (g.1, 1) z'.1).trans (by simp)
  let sm : G₂ → reducedSpace Φ₁ f → reducedSpace Φ₁ f := fun k =>
    Quotient.map (fun z => ⟨((1, k) : G₁ × G₂) • z.1, hk k z⟩) fun z z' ⟨g, hg⟩ => ⟨g, by
      show ((g.1, 1) : G₁ × G₂) • ((1, k) : G₁ × G₂) • z'.1 = ((1, k) : G₁ × G₂) • z.1
      rw [← hg]
      show _ = ((1, k) : G₁ × G₂) • ((g.1, 1) : G₁ × G₂) • z'.1
      rw [← mul_smul, ← mul_smul]
      simp⟩
  let act : MulAction G₂ (reducedSpace Φ₁ f) :=
    { smul := sm
      one_smul := fun q => Quotient.inductionOn q fun z =>
        congrArg (Quotient.mk _) (Subtype.ext (one_smul (G₁ × G₂) z.1))
      mul_smul := fun k l q => Quotient.inductionOn q fun z =>
        congrArg (Quotient.mk _) (Subtype.ext (by
          show ((1, k * l) : G₁ × G₂) • z.1 = ((1, k) : G₁ × G₂) • ((1, l) : G₁ × G₂) • z.1
          rw [← mul_smul]
          simp)) }
  exact ⟨Quotient.lift (fun z => Φ₂ z.1) hΨ, act, (hc.comp continuous_subtype_val).quotient_lift _,
    fun _ => rfl, fun k z => ⟨⟨_, hk k z⟩, rfl, rfl⟩,
    fun k q => Quotient.inductionOn q fun z => h₂ (1, k) z.1⟩

/-- For two mutually inverse conjugacy classes, with the product as map, the level set at `1` is
the whole first class and its reduced space is one point. -/
theorem reducedSpace_classPair (c : G₁) :
    letI : MulAction G₁ (MulAction.orbit (ConjAct G₁) c × MulAction.orbit (ConjAct G₁) c⁻¹) :=
      MulAction.compHom _ (ConjAct.toConjAct (G := G₁)).toMonoidHom
    (∀ a : MulAction.orbit (ConjAct G₁) c, ∃ b : MulAction.orbit (ConjAct G₁) c⁻¹,
      a.1 * b.1 = 1) ∧
    Nonempty (Unique (reducedSpace (fun p : MulAction.orbit (ConjAct G₁) c ×
      MulAction.orbit (ConjAct G₁) c⁻¹ => p.1.1 * p.2.1) 1)) := by
  let _ : MulAction G₁ (MulAction.orbit (ConjAct G₁) c × MulAction.orbit (ConjAct G₁) c⁻¹) :=
    MulAction.compHom _ (ConjAct.toConjAct (G := G₁)).toMonoidHom
  let o : {p : MulAction.orbit (ConjAct G₁) c × MulAction.orbit (ConjAct G₁) c⁻¹ //
      p.1.1 * p.2.1 = 1} :=
    ⟨(⟨c, MulAction.mem_orbit_self c⟩, ⟨c⁻¹, MulAction.mem_orbit_self _⟩), mul_inv_cancel c⟩
  refine ⟨fun a => ?_, ⟨⟨⟨Quotient.mk _ o⟩, fun q => Quotient.inductionOn q fun z => ?_⟩⟩⟩
  · obtain ⟨g, hg⟩ := a.2
    exact ⟨⟨a.1⁻¹, g, (smul_inv' g c).trans (congrArg (·⁻¹) hg)⟩, mul_inv_cancel a.1⟩
  · obtain ⟨g, hg⟩ := z.1.1.2
    refine Quotient.sound (show z.1 ∈ MulAction.orbit
      (Subgroup.centralizer ({1} : Set G₁)) o.1 from
        ⟨⟨ConjAct.ofConjAct g, fun k hk => by simp [Set.mem_singleton_iff.1 hk]⟩, ?_⟩)
    refine Prod.ext (Subtype.ext hg) (Subtype.ext ?_)
    show g • c⁻¹ = z.1.2.1
    rw [smul_inv', show g • c = z.1.1.1 from hg]
    exact inv_eq_of_mul_eq_one_right z.2

end Reduction

end

end LieGroup.QuasiHamiltonianSanity
