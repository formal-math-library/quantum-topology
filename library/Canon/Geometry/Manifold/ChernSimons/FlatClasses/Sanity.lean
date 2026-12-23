import Canon.Geometry.Manifold.ChernSimons.FlatClasses
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open scoped Manifold ContDiff Matrix

namespace ChernSimons.FlatClassesTest

open ChernSimons Complex

local notation "E₃" => EuclideanSpace ℝ (Fin 3)

/-- `ℝ³` with the cross product as Lie bracket: a type synonym of `Fin 3 → ℝ`.
See more: Freed, Remarks on Chern–Simons theory, arXiv:0808.2507v2, §2, pdf p. 5.

Catalogue: qt-con-gauge-classes-of-flat-su-2-connections. -/
def Cross3 : Type := Fin 3 → ℝ

/-- The additive group of `Cross3`, that of `Fin 3 → ℝ`.

Catalogue: qt-con-gauge-classes-of-flat-su-2-connections. -/
instance : AddCommGroup Cross3 := inferInstanceAs (AddCommGroup (Fin 3 → ℝ))

/-- The real vector space structure of `Cross3`, that of `Fin 3 → ℝ`.

Catalogue: qt-con-gauge-classes-of-flat-su-2-connections. -/
instance : Module ℝ Cross3 := inferInstanceAs (Module ℝ (Fin 3 → ℝ))

/-- The cross product as the Lie bracket of `Cross3`.

Catalogue: qt-con-gauge-classes-of-flat-su-2-connections. -/
instance : LieRing Cross3 := Cross.lieRing

/-- `Cross3` is a real Lie algebra: the cross product is real-bilinear.

Catalogue: qt-con-gauge-classes-of-flat-su-2-connections. -/
instance : LieAlgebra ℝ Cross3 :=
  { (inferInstance : Module ℝ Cross3) with
    lie_smul := fun t x y ↦ (crossProduct (R := ℝ) x).map_smul t y }

/-- The standard basis of `Cross3`.
See more: Freed, Remarks on Chern–Simons theory, arXiv:0808.2507v2, §2, pdf p. 5.

Catalogue: qt-con-gauge-classes-of-flat-su-2-connections. -/
noncomputable def e₃ : Module.Basis (Fin 3) ℝ Cross3 := Pi.basisFun ℝ (Fin 3)

/-- The frame `x ↦ x₀T₁ + x₁T₂ + x₂T₃`, `T_k = −(i/2)σ_k`, of `(ℝ³, ×)` onto `𝔰𝔲(2)`.
See more: Freed, Remarks on Chern–Simons theory, arXiv:0808.2507v2, §2, pdf p. 5.

Catalogue: qt-con-gauge-classes-of-flat-su-2-connections. -/
noncomputable def pauliFrame : Cross3 →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun x := !![-((x 2 : ℝ) : ℂ) * I / 2, (-((x 1 : ℝ) : ℂ) - ((x 0 : ℝ) : ℂ) * I) / 2;
    (((x 1 : ℝ) : ℂ) - ((x 0 : ℝ) : ℂ) * I) / 2, ((x 2 : ℝ) : ℂ) * I / 2]
  map_add' x y := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [show ∀ k, (x + y : Cross3) k = x k + y k from fun _ ↦ rfl] <;> ring
  map_smul' t x := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [show ∀ k, (t • x : Cross3) k = t * x k from fun _ ↦ rfl] <;> ring

/-- The entries of `pauliFrame x`.
See more: Freed, Remarks on Chern–Simons theory, arXiv:0808.2507v2, §2, pdf p. 5.

Catalogue: qt-con-gauge-classes-of-flat-su-2-connections. -/
theorem pauliFrame_apply (x : Cross3) : pauliFrame x =
    !![-((x 2 : ℝ) : ℂ) * I / 2, (-((x 1 : ℝ) : ℂ) - ((x 0 : ℝ) : ℂ) * I) / 2;
      (((x 1 : ℝ) : ℂ) - ((x 0 : ℝ) : ℂ) * I) / 2, ((x 2 : ℝ) : ℂ) * I / 2] := rfl

/-- The `k`-th standard basis vector of `Cross3`.
See more: Freed, Remarks on Chern–Simons theory, arXiv:0808.2507v2, §2, pdf p. 5.

Catalogue: qt-con-gauge-classes-of-flat-su-2-connections. -/
def gen (k : Fin 3) : Cross3 := (Pi.single k 1 : Fin 3 → ℝ)

/-- The bracket of `Cross3` is the cross product.
See more: Freed, Remarks on Chern–Simons theory, arXiv:0808.2507v2, §2, pdf p. 5.

Catalogue: qt-con-gauge-classes-of-flat-su-2-connections. -/
theorem cross3_lie (x y : Cross3) :
    ⁅x, y⁆ = (![x 1 * y 2 - x 2 * y 1, x 2 * y 0 - x 0 * y 2, x 0 * y 1 - x 1 * y 0] :
      Fin 3 → ℝ) :=
  cross_apply (R := ℝ) (x : Fin 3 → ℝ) y

/-- The frame preserves brackets: `ρ(x × y) = ρx ρy − ρy ρx`, the relation `[T₁, T₂] = T₃` and
its cyclic images.
See more: Freed, Remarks on Chern–Simons theory, arXiv:0808.2507v2, §2, pdf p. 5.

Catalogue: qt-con-gauge-classes-of-flat-su-2-connections. -/
theorem pauliFrame_lie (x y : Cross3) :
    pauliFrame ⁅x, y⁆ = pauliFrame x * pauliFrame y - pauliFrame y * pauliFrame x := by
  rw [pauliFrame_apply ⁅x, y⁆, pauliFrame_apply x, pauliFrame_apply y, cross3_lie]
  ext i j
  fin_cases i <;> fin_cases j <;>
    · simp
      apply Complex.ext <;> simp <;> ring

/-- The frame is injective: `ρ x = 0` forces `x = 0`.
See more: Freed, Remarks on Chern–Simons theory, arXiv:0808.2507v2, §2, pdf p. 5.

Catalogue: qt-con-gauge-classes-of-flat-su-2-connections. -/
theorem pauliFrame_injective : Function.Injective pauliFrame := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  have h00 := congrFun (congrFun hx 0) 0
  have h01 := congrFun (congrFun hx 0) 1
  simp [pauliFrame_apply] at h00 h01
  have a0 := congrArg Complex.im h01
  have a1 := congrArg Complex.re h01
  simp at a0 a1
  funext k
  fin_cases k
  · exact a0
  · exact a1
  · exact h00

/-- The image of the frame is exactly `𝔰𝔲(2)`: the skew-Hermitian trace-free matrices.
See more: Freed, Remarks on Chern–Simons theory, arXiv:0808.2507v2, §2, pdf p. 5.

Catalogue: qt-con-gauge-classes-of-flat-su-2-connections. -/
theorem pauliFrame_range :
    Set.range pauliFrame = {X : Matrix (Fin 2) (Fin 2) ℂ | Xᴴ = -X ∧ X.trace = 0} := by
  ext X
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        · simp [pauliFrame_apply, Matrix.conjTranspose_apply]
          apply Complex.ext <;> simp <;> ring
    · simp [pauliFrame_apply, Matrix.trace_fin_two]
      ring
  · rintro ⟨hH, htr⟩
    have h00 := congrFun (congrFun hH 0) 0
    have h01 := congrFun (congrFun hH 1) 0
    simp [Matrix.conjTranspose_apply] at h00 h01
    rw [Matrix.trace_fin_two] at htr
    have r00 := congrArg Complex.re h00
    simp at r00
    refine ⟨(show Cross3 from ![-2 * (X 0 1).im, -2 * (X 0 1).re, -2 * (X 0 0).im]), ?_⟩
    have h11 : X 1 1 = -X 0 0 := by linear_combination htr
    have h01' : star (X 0 1) = -X 1 0 := by rw [← starRingEnd_apply]; exact h01
    have h10 : X 1 0 = -star (X 0 1) := by rw [h01']; ring
    rw [pauliFrame_apply]
    ext i j
    fin_cases i <;> fin_cases j
    · apply Complex.ext <;> simp
      linarith
    · apply Complex.ext <;> simp
    · apply Complex.ext <;> simp [h10]
      ring
    · apply Complex.ext <;> simp [h11] <;> linarith

/-- `pauliFrame` is an `𝔰𝔲(2)` frame: it preserves the bracket, is injective and has image
`𝔰𝔲(2)`. This is Freed's identification of the Lie algebra with `𝔰𝔲(n)` at `n = 2`, realised
by `(ℝ³, ×)` through `T_k = −(i/2)σ_k`.
A reading that asks only for the image, or only for injectivity, is caught by
`not_isSU2Frame_two_smul`.
See more: Freed, Remarks on Chern–Simons theory, arXiv:0808.2507v2, §2, pdf p. 5.
Catalogue: qt-con-gauge-classes-of-flat-su-2-connections. -/
theorem isSU2Frame_pauliFrame : IsSU2Frame pauliFrame :=
  ⟨pauliFrame_lie, pauliFrame_injective, pauliFrame_range⟩

/-- `2ρ` is injective with image `𝔰𝔲(2)`, as `ρ` is: the two clauses of `IsSU2Frame` other than
the bracket hold of it.
See more: Freed, Remarks on Chern–Simons theory, arXiv:0808.2507v2, §2, pdf p. 5.

Catalogue: qt-con-gauge-classes-of-flat-su-2-connections. -/
theorem two_smul_pauliFrame_injective_range :
    Function.Injective ((2 : ℝ) • pauliFrame) ∧
      Set.range ((2 : ℝ) • pauliFrame) =
        {X : Matrix (Fin 2) (Fin 2) ℂ | Xᴴ = -X ∧ X.trace = 0} := by
  refine ⟨fun x y h ↦ pauliFrame_injective ?_, ?_⟩
  · have h' : (2 : ℝ) • pauliFrame x = (2 : ℝ) • pauliFrame y := h
    exact smul_right_injective _ two_ne_zero h'
  · rw [← pauliFrame_range]
    ext X
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨(2 : ℝ) • x, by simp⟩
    · rintro ⟨x, rfl⟩
      refine ⟨(1 / 2 : ℝ) • x, ?_⟩
      simp [smul_smul]

/-- Non-example: `2ρ` is injective with image `𝔰𝔲(2)` too (`two_smul_pauliFrame_injective_range`),
but does not carry the bracket to the commutator (`2T₃ ≠ 4[T₁, T₂]`): a frame must be a map of
Lie algebras.
See more: Freed, Remarks on Chern–Simons theory, arXiv:0808.2507v2, §2, pdf p. 5.
Catalogue: qt-con-gauge-classes-of-flat-su-2-connections. -/
theorem not_isSU2Frame_two_smul : ¬ IsSU2Frame ((2 : ℝ) • pauliFrame) := by
  intro h
  have h11 : ((2 : ℝ) • pauliFrame ⁅gen 0, gen 1⁆) 1 1 =
      ((2 : ℝ) • pauliFrame (gen 0) * ((2 : ℝ) • pauliFrame (gen 1)) -
        (2 : ℝ) • pauliFrame (gen 1) * ((2 : ℝ) • pauliFrame (gen 0))) 1 1 :=
    congrFun (congrFun (h.1 (gen 0) (gen 1)) 1) 1
  rw [pauliFrame_apply ⁅gen 0, gen 1⁆, pauliFrame_apply (gen 0), pauliFrame_apply (gen 1),
    cross3_lie] at h11
  have := congrArg Complex.im h11
  simp [gen] at this
  norm_num at this

/-- The matrix of a field in the frame is `pauliFrame` of its coordinates.
See more: Freed, Remarks on Chern–Simons theory, arXiv:0808.2507v2, §2, pdf p. 5.

Catalogue: qt-con-gauge-classes-of-flat-su-2-connections. -/
theorem fieldMatrix_eq (A : ∀ x : E₃, TangentSpace (𝓡 3) x →L[ℝ] (Fin 3 → ℝ)) (x : E₃)
    (u : TangentSpace (𝓡 3) x) :
    fieldMatrix e₃ pauliFrame A x u = pauliFrame (show Cross3 from A x u) := by
  unfold fieldMatrix e₃
  congr 1

/-- The constant abelian field `dx ⊗ T₃` on `ℝ³`: coordinates `u ↦ u₀ e₂`.
See more: Freed, Remarks on Chern–Simons theory, arXiv:0808.2507v2, §6, pdf p. 24.

Catalogue: qt-con-gauge-classes-of-flat-su-2-connections. -/
noncomputable def diagField : ∀ x : E₃, TangentSpace (𝓡 3) x →L[ℝ] (Fin 3 → ℝ) := fun _ ↦
  (EuclideanSpace.proj (0 : Fin 3)).smulRight (Pi.single 2 1 : Fin 3 → ℝ)

/-- The field `−(dx ⊗ T₃)` on `ℝ³`.
See more: Freed, Remarks on Chern–Simons theory, arXiv:0808.2507v2, §6, pdf p. 24.

Catalogue: qt-con-gauge-classes-of-flat-su-2-connections. -/
noncomputable def negDiagField : ∀ x : E₃, TangentSpace (𝓡 3) x →L[ℝ] (Fin 3 → ℝ) := fun _ ↦
  -(EuclideanSpace.proj (0 : Fin 3)).smulRight (Pi.single 2 1 : Fin 3 → ℝ)

/-- The values of `diagField`.
See more: Freed, Remarks on Chern–Simons theory, arXiv:0808.2507v2, §6, pdf p. 24.

Catalogue: qt-con-gauge-classes-of-flat-su-2-connections. -/
theorem diagField_apply (x : E₃) (u : TangentSpace (𝓡 3) x) :
    diagField x u = WithLp.ofLp u 0 • (Pi.single 2 1 : Fin 3 → ℝ) := rfl

/-- The values of `negDiagField`.
See more: Freed, Remarks on Chern–Simons theory, arXiv:0808.2507v2, §6, pdf p. 24.

Catalogue: qt-con-gauge-classes-of-flat-su-2-connections. -/
theorem negDiagField_apply (x : E₃) (u : TangentSpace (𝓡 3) x) :
    negDiagField x u = -(WithLp.ofLp u 0 • (Pi.single 2 1 : Fin 3 → ℝ)) := rfl

/-- The matrix of `dx ⊗ T₃` on `u` is `u₀ T₃ = diag(−i u₀/2, i u₀/2)`: a computed value of
`fieldMatrix`, which a frame read on the wrong coordinate, or with another sign, would miss.
See more: Freed, Remarks on Chern–Simons theory, arXiv:0808.2507v2, §2, pdf p. 5.

Catalogue: qt-con-gauge-classes-of-flat-su-2-connections. -/
theorem fieldMatrix_diagField (x : E₃) (u : TangentSpace (𝓡 3) x) :
    fieldMatrix e₃ pauliFrame diagField x u =
      !![-((WithLp.ofLp u 0 : ℝ) : ℂ) * I / 2, 0; 0, ((WithLp.ofLp u 0 : ℝ) : ℂ) * I / 2] := by
  rw [fieldMatrix_eq, pauliFrame_apply]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diagField_apply]

/-- The matrix of `−(dx ⊗ T₃)` on `u`.
See more: Freed, Remarks on Chern–Simons theory, arXiv:0808.2507v2, §2, pdf p. 5.

Catalogue: qt-con-gauge-classes-of-flat-su-2-connections. -/
theorem fieldMatrix_negDiagField (x : E₃) (u : TangentSpace (𝓡 3) x) :
    fieldMatrix e₃ pauliFrame negDiagField x u =
      !![((WithLp.ofLp u 0 : ℝ) : ℂ) * I / 2, 0; 0, -((WithLp.ofLp u 0 : ℝ) : ℂ) * I / 2] := by
  rw [fieldMatrix_eq, pauliFrame_apply]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [negDiagField_apply]

/-- The zero field on `ℝ³`.
See more: Freed, Remarks on Chern–Simons theory, arXiv:0808.2507v2, §6, pdf p. 24.

Catalogue: qt-con-gauge-classes-of-flat-su-2-connections. -/
noncomputable def zeroField : ∀ x : E₃, TangentSpace (𝓡 3) x →L[ℝ] (Fin 3 → ℝ) := fun _ ↦ 0

/-- The matrix of the zero field is `0`.
See more: Freed, Remarks on Chern–Simons theory, arXiv:0808.2507v2, §2, pdf p. 5.

Catalogue: qt-con-gauge-classes-of-flat-su-2-connections. -/
theorem fieldMatrix_zero (x : E₃) (u : TangentSpace (𝓡 3) x) :
    fieldMatrix e₃ pauliFrame zeroField x u = 0 := by
  rw [fieldMatrix_eq, pauliFrame_apply]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [zeroField]

/-- `dA` on `ℝ³`, whose chart is the identity, is Mathlib's `extDeriv` of `y ↦ A_y`.
See more: Freed, Remarks on Chern–Simons theory, arXiv:0808.2507v2, §6, pdf p. 24.

Catalogue: qt-con-gauge-classes-of-flat-su-2-connections. -/
theorem dForm_euc {ι : Type*} [Fintype ι] (A : ∀ x : E₃, TangentSpace (𝓡 3) x →L[ℝ] (ι → ℝ))
    (x : E₃) (u v : TangentSpace (𝓡 3) x) :
    dForm A x u v = extDeriv (fun y ↦ ContinuousAlternatingMap.ofSubsingleton ℝ E₃ (ι → ℝ)
      (0 : Fin 1) (A y)) x ![u, v] := by
  have hc : ∀ y : E₃, ContinuousAlternatingMap.ofSubsingleton ℝ E₃ (ι → ℝ) (0 : Fin 1)
      (A ((extChartAt (𝓡 3) x).symm y) ∘L mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) x).symm y) =
      ContinuousAlternatingMap.ofSubsingleton ℝ E₃ (ι → ℝ) (0 : Fin 1) (A y) := by
    intro y
    rw [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe, mfderiv_id]
    rfl
  unfold dForm
  simp only [hc]
  rw [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq]

/-- `dA` of a constant field on `ℝ³` (whose chart is the identity) is `0`.
See more: Freed, Remarks on Chern–Simons theory, arXiv:0808.2507v2, §6, pdf p. 24.

Catalogue: qt-con-gauge-classes-of-flat-su-2-connections. -/
theorem dForm_const (A : ∀ x : E₃, TangentSpace (𝓡 3) x →L[ℝ] (Fin 3 → ℝ))
    (hA : ∀ y : E₃, A y = A 0) (x : E₃) (u v : TangentSpace (𝓡 3) x) :
    dForm A x u v = 0 := by
  have hf : (fun y ↦ ContinuousAlternatingMap.ofSubsingleton ℝ E₃ (Fin 3 → ℝ) (0 : Fin 1)
      (A y)) = fun _ ↦ ContinuousAlternatingMap.ofSubsingleton ℝ E₃ (Fin 3 → ℝ) (0 : Fin 1)
      (A 0) := funext fun y ↦ by rw [hA y]
  rw [dForm_euc, hf]
  simp only [extDeriv, fderiv_const_apply, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  simp

/-- A constant field on `ℝ³` is smooth on the tangent bundle.
See more: Freed, Remarks on Chern–Simons theory, arXiv:0808.2507v2, §6, pdf p. 24.

Catalogue: qt-con-gauge-classes-of-flat-su-2-connections. -/
theorem contMDiff_const_field (L : E₃ →L[ℝ] (Fin 3 → ℝ)) :
    ContMDiff (𝓡 3).tangent 𝓘(ℝ, Fin 3 → ℝ) ∞
      (fun v : TangentBundle (𝓡 3) E₃ ↦ (fun _ : E₃ ↦ L) v.1 v.2) := by
  have hg : ContDiff ℝ ∞ (fun p : E₃ × E₃ ↦ L p.2) := L.contDiff.comp contDiff_snd
  have h1 := ((𝓘(ℝ, E₃).prod 𝓘(ℝ, E₃)).contMDiff (n := ∞)).comp
    (contMDiff_tangentBundleModelSpaceHomeomorph (I := 𝓡 3) (n := ∞))
  exact (contMDiff_iff_contDiff.mpr hg).comp h1

/-- `dx ⊗ T₃` is flat: constant, so `dA = 0`, and abelian, so `⁅A u, A v⁆ = 0`.
See more: Freed, Remarks on Chern–Simons theory, arXiv:0808.2507v2, §6, pdf p. 24.

Catalogue: qt-con-gauge-classes-of-flat-su-2-connections. -/
theorem diagField_flat : IsFlatField e₃ diagField := by
  refine ⟨contMDiff_const_field _, fun x u v ↦ ?_⟩
  funext k
  simp only [fieldCurvature]
  rw [dForm_const _ (fun _ ↦ rfl)]
  simp [diagField_apply, Pi.single_apply]
  exact Or.inr (Finsupp.ext_iff.mp (map_zero e₃.repr) k)

/-- `−(dx ⊗ T₃)` is flat.
See more: Freed, Remarks on Chern–Simons theory, arXiv:0808.2507v2, §6, pdf p. 24.

Catalogue: qt-con-gauge-classes-of-flat-su-2-connections. -/
theorem negDiagField_flat : IsFlatField e₃ negDiagField := by
  refine ⟨contMDiff_const_field _, fun x u v ↦ ?_⟩
  funext k
  simp only [fieldCurvature]
  rw [dForm_const _ (fun _ ↦ rfl)]
  simp [negDiagField_apply, Pi.single_apply]
  exact Or.inr (Finsupp.ext_iff.mp (map_zero e₃.repr) k)

/-- The zero field is flat.
See more: Freed, Remarks on Chern–Simons theory, arXiv:0808.2507v2, §6, pdf p. 24.

Catalogue: qt-con-gauge-classes-of-flat-su-2-connections. -/
theorem zeroField_flat : IsFlatField e₃ zeroField := by
  refine ⟨contMDiff_const_field 0, fun x u v ↦ ?_⟩
  funext k
  simp only [fieldCurvature]
  rw [dForm_const _ (fun _ ↦ rfl)]
  simp [zeroField]

/-- The constant gauge map `J = [[0, 1], [−1, 0]]`.
See more: Freed, Remarks on Chern–Simons theory, arXiv:0808.2507v2, §2, pdf p. 6.

Catalogue: qt-con-gauge-classes-of-flat-su-2-connections. -/
def gJ : E₃ → Fin 2 → Fin 2 → ℂ := fun _ ↦ ![![0, 1], ![-1, 0]]

/-- The constant gauge map `D = diag(i, −i)`.
See more: Freed, Remarks on Chern–Simons theory, arXiv:0808.2507v2, §2, pdf p. 6.

Catalogue: qt-con-gauge-classes-of-flat-su-2-connections. -/
def gD : E₃ → Fin 2 → Fin 2 → ℂ := fun _ ↦ ![![I, 0], ![0, -I]]

/-- The constant map `2 · 1`, not in `SU(2)`.
See more: Freed, Remarks on Chern–Simons theory, arXiv:0808.2507v2, §2, pdf p. 6.

Catalogue: qt-con-gauge-classes-of-flat-su-2-connections. -/
def gTwo : E₃ → Fin 2 → Fin 2 → ℂ := fun _ ↦ ![![2, 0], ![0, 2]]

/-- A constant gauge map has `dg = 0`.
See more: Freed, Remarks on Chern–Simons theory, arXiv:0808.2507v2, §2, pdf p. 6.

Catalogue: qt-con-gauge-classes-of-flat-su-2-connections. -/
theorem of_mfderiv_const (g : E₃ → Fin 2 → Fin 2 → ℂ) (c : Fin 2 → Fin 2 → ℂ)
    (hg : g = fun _ ↦ c) (x : E₃) (u : TangentSpace (𝓡 3) x) :
    Matrix.of (mfderiv (𝓡 3) 𝓘(ℝ, Fin 2 → Fin 2 → ℂ) g x u : Fin 2 → Fin 2 → ℂ) = 0 := by
  subst hg
  rw [mfderiv_const]
  rfl

/-- The constant map `1` carries every field to itself (`1⁻¹A1 + 1⁻¹d1 = A`), on any `M`, for
any Lie algebra, basis and frame: the relation of `M_X` holds of each field with itself. A reading
that asks more of a gauge map than the print does (non-constant, or `≠ 1`) fails it.
See more: Freed, Remarks on Chern–Simons theory, arXiv:0808.2507v2, §2, pdf p. 6.
Catalogue: qt-con-gauge-classes-of-flat-su-2-connections. -/
theorem isGaugeTransform_one {𝔤 ι : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] [Fintype ι]
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (e : Module.Basis ι ℝ 𝔤) (ρ : 𝔤 →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ)
    (A : ∀ x : M, TangentSpace (𝓡 3) x →L[ℝ] (ι → ℝ)) :
    IsGaugeTransform e ρ (fun _ ↦ Matrix.of.symm (1 : Matrix (Fin 2) (Fin 2) ℂ)) A A := by
  refine ⟨contMDiff_const, fun _ ↦ by simp, fun x u ↦ ?_⟩
  rw [mfderiv_const]
  simp
  rfl

/-- `J ∈ SU(2)`.
See more: Freed, Remarks on Chern–Simons theory, arXiv:0808.2507v2, §2, pdf p. 5.

Catalogue: qt-con-gauge-classes-of-flat-su-2-connections. -/
theorem gJ_mem (x : E₃) : Matrix.of (gJ x) ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [gJ, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]
  · simp [gJ, Matrix.det_fin_two]

/-- `D ∈ SU(2)`.
See more: Freed, Remarks on Chern–Simons theory, arXiv:0808.2507v2, §2, pdf p. 5.

Catalogue: qt-con-gauge-classes-of-flat-su-2-connections. -/
theorem gD_mem (x : E₃) : Matrix.of (gD x) ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [gD, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]
  · simp [gD, Matrix.det_fin_two]

/-- `J⁻¹ = [[0, −1], [1, 0]]`.
See more: Freed, Remarks on Chern–Simons theory, arXiv:0808.2507v2, §2, pdf p. 6.

Catalogue: qt-con-gauge-classes-of-flat-su-2-connections. -/
theorem gJ_inv (x : E₃) : (Matrix.of (gJ x))⁻¹ = !![0, -1; 1, 0] :=
  Matrix.inv_eq_left_inv (by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [gJ, Matrix.mul_apply, Fin.sum_univ_two])

/-- `D⁻¹ = diag(−i, i)`.
See more: Freed, Remarks on Chern–Simons theory, arXiv:0808.2507v2, §2, pdf p. 6.

Catalogue: qt-con-gauge-classes-of-flat-su-2-connections. -/
theorem gD_inv (x : E₃) : (Matrix.of (gD x))⁻¹ = !![-I, 0; 0, I] :=
  Matrix.inv_eq_left_inv (by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [gD, Matrix.mul_apply, Fin.sum_univ_two])

/-- The constant `J` carries `dx ⊗ T₃` to `−(dx ⊗ T₃)`: `J⁻¹ T₃ J = −T₃` and `dJ = 0`. A reading
without the conjugation term (`g · A = A + g⁻¹dg`) fails it.
See more: Freed, Remarks on Chern–Simons theory, arXiv:0808.2507v2, §2, pdf p. 6.
Catalogue: qt-con-gauge-classes-of-flat-su-2-connections. -/
theorem isGaugeTransform_gJ_diag :
    IsGaugeTransform e₃ pauliFrame gJ diagField negDiagField := by
  refine ⟨contMDiff_const, gJ_mem, fun x u ↦ ?_⟩
  rw [of_mfderiv_const gJ _ rfl, fieldMatrix_diagField, fieldMatrix_negDiagField, gJ_inv]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gJ]

/-- The constant `J` also carries `−(dx ⊗ T₃)` back to `dx ⊗ T₃` (`J⁻¹(−T₃)J = T₃`): on this pair
the relation of `M_X` runs both ways.
See more: Freed, Remarks on Chern–Simons theory, arXiv:0808.2507v2, §2, pdf p. 6.
Catalogue: qt-con-gauge-classes-of-flat-su-2-connections. -/
theorem isGaugeTransform_gJ_neg :
    IsGaugeTransform e₃ pauliFrame gJ negDiagField diagField := by
  refine ⟨contMDiff_const, gJ_mem, fun x u ↦ ?_⟩
  rw [of_mfderiv_const gJ _ rfl, fieldMatrix_diagField, fieldMatrix_negDiagField, gJ_inv]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gJ]

/-- Non-example: `J` does not fix `dx ⊗ T₃` (it reverses it). A reading that drops the
conjugation `g⁻¹Ag` (so that a constant `g` fixes every field) fails it.
See more: Freed, Remarks on Chern–Simons theory, arXiv:0808.2507v2, §2, pdf p. 6.
Catalogue: qt-con-gauge-classes-of-flat-su-2-connections. -/
theorem not_isGaugeTransform_gJ_diag_self :
    ¬ IsGaugeTransform e₃ pauliFrame gJ diagField diagField := by
  rintro ⟨-, -, h⟩
  have h1 := h 0 (EuclideanSpace.single 0 1)
  erw [of_mfderiv_const gJ _ rfl, fieldMatrix_diagField, gJ_inv] at h1
  have h0 := congrFun (congrFun h1 0) 0
  simp [gJ] at h0
  have := congrArg Complex.im h0
  norm_num at this

/-- The constant scalar `2` satisfies the equation `A = g⁻¹Ag + g⁻¹dg` for `A = dx ⊗ T₃` at every
point and tangent vector.
See more: Freed, Remarks on Chern–Simons theory, arXiv:0808.2507v2, §2, pdf p. 6.

Catalogue: qt-con-gauge-classes-of-flat-su-2-connections. -/
theorem gTwo_gauge_equation (x : E₃) (u : TangentSpace (𝓡 3) x) :
    fieldMatrix e₃ pauliFrame diagField x u =
      (Matrix.of (gTwo x))⁻¹ * fieldMatrix e₃ pauliFrame diagField x u * Matrix.of (gTwo x) +
        (Matrix.of (gTwo x))⁻¹ *
          Matrix.of (mfderiv (𝓡 3) 𝓘(ℝ, Fin 2 → Fin 2 → ℂ) gTwo x u : Fin 2 → Fin 2 → ℂ) := by
  have hinv : (Matrix.of (gTwo x))⁻¹ = !![1 / 2, 0; 0, 1 / 2] :=
    Matrix.inv_eq_left_inv (by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [gTwo, Matrix.mul_apply, Fin.sum_univ_two])
  rw [of_mfderiv_const gTwo _ rfl, hinv, fieldMatrix_diagField]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gTwo] <;> ring

/-- Non-example: the constant scalar `2` satisfies `A = g⁻¹Ag + g⁻¹dg` for `A = dx ⊗ T₃`
(`gTwo_gauge_equation`), but is not a gauge transformation: `det 2 = 4 ≠ 1`. A reading with `g`
in `GL(2, ℂ)` fails it.
See more: Freed, Remarks on Chern–Simons theory, arXiv:0808.2507v2, §2, pdf p. 5.
Catalogue: qt-con-gauge-classes-of-flat-su-2-connections. -/
theorem not_isGaugeTransform_gTwo :
    ¬ IsGaugeTransform e₃ pauliFrame gTwo diagField diagField := by
  rintro ⟨-, h, -⟩
  have hd := (Matrix.mem_specialUnitaryGroup_iff.mp (h 0)).2
  simp [gTwo, Matrix.det_fin_two] at hd
  norm_num at hd

/-- `dx ⊗ T₃` and `−(dx ⊗ T₃)` are gauge equivalent, through `J`.
See more: Freed, Remarks on Chern–Simons theory, arXiv:0808.2507v2, §2, pdf p. 6.
Catalogue: qt-con-gauge-classes-of-flat-su-2-connections. -/
theorem gaugeEquivalent_diag_neg : GaugeEquivalent e₃ pauliFrame diagField negDiagField :=
  ⟨gJ, isGaugeTransform_gJ_diag⟩

/-- In `M_X` for `X = ℝ³`, the distinct flat fields `dx ⊗ T₃` and `−(dx ⊗ T₃)` have one class: a
reading with no identification (classes as fields) fails it.
See more: Freed, Remarks on Chern–Simons theory, arXiv:0808.2507v2, §6, pdf p. 24.
Catalogue: qt-con-gauge-classes-of-flat-su-2-connections. -/
theorem mk_diag_eq_mk_neg :
    (FlatGaugeClasses.mk (hρ := isSU2Frame_pauliFrame) diagField diagField_flat :
      FlatGaugeClasses E₃ e₃ pauliFrame isSU2Frame_pauliFrame) =
      FlatGaugeClasses.mk negDiagField negDiagField_flat :=
  Quot.sound gaugeEquivalent_diag_neg

/-- The two fields are distinct (so `mk_diag_eq_mk_neg` identifies two fields).
See more: Freed, Remarks on Chern–Simons theory, arXiv:0808.2507v2, §6, pdf p. 24.
Catalogue: qt-con-gauge-classes-of-flat-su-2-connections. -/
theorem diagField_ne_neg : diagField ≠ negDiagField := by
  intro h
  have h1 := fieldMatrix_diagField 0 (EuclideanSpace.single 0 1)
  rw [h] at h1
  erw [fieldMatrix_negDiagField] at h1
  have h0 := congrArg Complex.im (congrFun (congrFun h1 0) 0)
  simp at h0
  norm_num at h0

/-- `D` fixes `dx ⊗ T₃` (it commutes with `T₃`), and is not `±1`.
See more: Freed, Remarks on Chern–Simons theory, arXiv:0808.2507v2, §2, pdf p. 6.
Catalogue: qt-con-irreducible-gauge-classes-of-flat-su-2-connections. -/
theorem isGaugeTransform_gD_diag :
    IsGaugeTransform e₃ pauliFrame gD diagField diagField := by
  refine ⟨contMDiff_const, gD_mem, fun x u ↦ ?_⟩
  rw [of_mfderiv_const gD _ rfl, fieldMatrix_diagField, gD_inv]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gD] <;> apply Complex.ext <;> simp

/-- The abelian flat field `dx ⊗ T₃` is not irreducible: its stabiliser holds `D ≠ ±1`. A reading
of ⸤irreducible⸥ as ⸤non-zero⸥ fails it.
See more: Freed, Remarks on Chern–Simons theory, arXiv:0808.2507v2, §6, pdf p. 24.
Catalogue: qt-con-irreducible-gauge-classes-of-flat-su-2-connections. -/
theorem not_isIrreducibleField_diag : ¬ IsIrreducibleField e₃ pauliFrame diagField := by
  intro h
  rcases h gD isGaugeTransform_gD_diag 0 with h1 | h1
  · have := congrArg Complex.re (congrFun (congrFun h1 0) 0)
    simp [gD] at this
  · have := congrArg Complex.re (congrFun (congrFun h1 0) 0)
    simp [gD] at this

/-- The trivial field is not irreducible: `J` fixes it (`J⁻¹ 0 J + 0 = 0`) and is not `±1`.
See more: Freed, Remarks on Chern–Simons theory, arXiv:0808.2507v2, §6, pdf p. 24.
Catalogue: qt-con-irreducible-gauge-classes-of-flat-su-2-connections. -/
theorem not_isIrreducibleField_zero : ¬ IsIrreducibleField e₃ pauliFrame zeroField := by
  intro h
  have hJ : IsGaugeTransform e₃ pauliFrame gJ zeroField zeroField := by
    refine ⟨contMDiff_const, gJ_mem, fun x u ↦ ?_⟩
    rw [of_mfderiv_const gJ _ rfl, fieldMatrix_zero]
    simp
  rcases h gJ hJ 0 with h1 | h1
  · have := congrFun (congrFun h1 0) 0
    simp [gJ] at this
  · have := congrFun (congrFun h1 0) 0
    simp [gJ] at this

/-- The real-linear form `u ↦ u₀ · i/2` on `ℝ³`.
See more: Freed, Remarks on Chern–Simons theory, arXiv:0808.2507v2, §2, pdf p. 6.

Catalogue: qt-con-gauge-classes-of-flat-su-2-connections. -/
noncomputable def halfAngle : E₃ →L[ℝ] ℂ := (EuclideanSpace.proj (0 : Fin 3)).smulRight (I / 2)

/-- The values of `halfAngle`.
See more: Freed, Remarks on Chern–Simons theory, arXiv:0808.2507v2, §2, pdf p. 6.

Catalogue: qt-con-gauge-classes-of-flat-su-2-connections. -/
theorem halfAngle_apply (y : E₃) : halfAngle y = ((WithLp.ofLp y 0 : ℝ) : ℂ) * (I / 2) := by
  simp [halfAngle, Complex.real_smul]

/-- The signs `(−1, 1)` of the diagonal of `T₃ = diag(−i/2, i/2)`, up to the factor `i/2`.
See more: Freed, Remarks on Chern–Simons theory, arXiv:0808.2507v2, §2, pdf p. 6.

Catalogue: qt-con-gauge-classes-of-flat-su-2-connections. -/
def signs : Fin 2 → ℂ := ![-1, 1]

/-- The gauge map `x ↦ exp(x₀ T₃) = diag(e^{−i x₀/2}, e^{i x₀/2})` on `ℝ³`: not constant.
See more: Freed, Remarks on Chern–Simons theory, arXiv:0808.2507v2, §2, pdf p. 6.

Catalogue: qt-con-gauge-classes-of-flat-su-2-connections. -/
noncomputable def gExp : E₃ → Fin 2 → Fin 2 → ℂ := fun y i j ↦
  if i = j then cexp (signs i * halfAngle y) else 0

/-- The differential of `gExp` at `x`: `u ↦ diag(e^{s_i φ(x)} s_i φ(u))`, `φ = halfAngle`.
See more: Freed, Remarks on Chern–Simons theory, arXiv:0808.2507v2, §2, pdf p. 6.

Catalogue: qt-con-gauge-classes-of-flat-su-2-connections. -/
noncomputable def gExpDeriv (x : E₃) : E₃ →L[ℝ] (Fin 2 → Fin 2 → ℂ) :=
  ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.pi fun j ↦
    if i = j then cexp (signs i * halfAngle x) • (signs i • halfAngle) else 0

/-- `gExpDeriv x` is the derivative of `gExp` at `x`.
See more: Freed, Remarks on Chern–Simons theory, arXiv:0808.2507v2, §2, pdf p. 6.

Catalogue: qt-con-gauge-classes-of-flat-su-2-connections. -/
theorem hasFDerivAt_gExp (x : E₃) : HasFDerivAt gExp (gExpDeriv x) x := by
  unfold gExp gExpDeriv
  refine hasFDerivAt_pi.mpr fun i ↦ hasFDerivAt_pi.mpr fun j ↦ ?_
  split_ifs
  · have h : HasFDerivAt (fun y ↦ signs i * halfAngle y) (signs i • halfAngle) x :=
      halfAngle.hasFDerivAt.const_smul (signs i)
    exact HasFDerivAt.cexp h
  · exact hasFDerivAt_const _ _

/-- The entries of `gExpDeriv x u`.
See more: Freed, Remarks on Chern–Simons theory, arXiv:0808.2507v2, §2, pdf p. 6.

Catalogue: qt-con-gauge-classes-of-flat-su-2-connections. -/
theorem gExpDeriv_apply (x u : E₃) (i j : Fin 2) : gExpDeriv x u i j =
    if i = j then cexp (signs i * halfAngle x) * (signs i * halfAngle u) else 0 := by
  unfold gExpDeriv
  by_cases h : i = j <;> simp [h]

/-- `gExp` is smooth.
See more: Freed, Remarks on Chern–Simons theory, arXiv:0808.2507v2, §2, pdf p. 6.

Catalogue: qt-con-gauge-classes-of-flat-su-2-connections. -/
theorem contMDiff_gExp : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 2 → Fin 2 → ℂ) ∞ gExp := by
  refine contMDiff_iff_contDiff.mpr ?_
  refine contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun j ↦ ?_
  unfold gExp
  split_ifs
  · exact ContDiff.cexp (contDiff_const.mul halfAngle.contDiff)
  · exact contDiff_const

/-- `gExp x` is the diagonal matrix `diag(e^{s_i φ(x)})`.
See more: Freed, Remarks on Chern–Simons theory, arXiv:0808.2507v2, §2, pdf p. 6.

Catalogue: qt-con-gauge-classes-of-flat-su-2-connections. -/
theorem of_gExp (x : E₃) :
    Matrix.of (gExp x) = Matrix.diagonal fun i ↦ cexp (signs i * halfAngle x) := by
  ext i j
  simp [gExp, Matrix.diagonal_apply]

/-- The inverse of `gExp x`.
See more: Freed, Remarks on Chern–Simons theory, arXiv:0808.2507v2, §2, pdf p. 6.

Catalogue: qt-con-gauge-classes-of-flat-su-2-connections. -/
theorem gExp_inv (x : E₃) :
    (Matrix.of (gExp x))⁻¹ = Matrix.diagonal fun i ↦ cexp (-(signs i * halfAngle x)) := by
  rw [of_gExp]
  refine Matrix.inv_eq_left_inv ?_
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]

/-- `gExp x ∈ SU(2)`.
See more: Freed, Remarks on Chern–Simons theory, arXiv:0808.2507v2, §2, pdf p. 5.

Catalogue: qt-con-gauge-classes-of-flat-su-2-connections. -/
theorem gExp_mem (x : E₃) : Matrix.of (gExp x) ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff, of_gExp]
  refine ⟨?_, ?_⟩
  · rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
      ← Matrix.diagonal_one]
    congr 1
    funext i
    rw [Pi.star_apply, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    convert Complex.exp_zero
    rw [Complex.add_conj]
    fin_cases i <;> simp [signs, halfAngle_apply]
  · rw [Matrix.det_diagonal, Fin.prod_univ_two, ← Complex.exp_add]
    convert Complex.exp_zero
    simp [signs]

/-- The matrix of `dg` on `u`, for `g = gExp`.
See more: Freed, Remarks on Chern–Simons theory, arXiv:0808.2507v2, §2, pdf p. 6.

Catalogue: qt-con-gauge-classes-of-flat-su-2-connections. -/
theorem of_mfderiv_gExp (x : E₃) (u : TangentSpace (𝓡 3) x) :
    Matrix.of (mfderiv (𝓡 3) 𝓘(ℝ, Fin 2 → Fin 2 → ℂ) gExp x u : Fin 2 → Fin 2 → ℂ) =
      Matrix.diagonal fun i ↦ cexp (signs i * halfAngle x) * (signs i * halfAngle u) := by
  rw [mfderiv_eq_fderiv, (hasFDerivAt_gExp x).fderiv]
  ext i j
  exact (gExpDeriv_apply x u i j).trans (by simp [Matrix.diagonal_apply])

/-- The non-constant `g = exp(x₀ T₃)` carries the zero field to `dx ⊗ T₃`: `g⁻¹ 0 g = 0` and
`g⁻¹dg = T₃ dx`. The term `g⁻¹dg` is what does it: a reading without it (`g · A = g⁻¹Ag`) fails
this check.
See more: Freed, Remarks on Chern–Simons theory, arXiv:0808.2507v2, §2, pdf p. 6.
Catalogue: qt-con-gauge-classes-of-flat-su-2-connections. -/
theorem isGaugeTransform_gExp_zero :
    IsGaugeTransform e₃ pauliFrame gExp zeroField diagField := by
  refine ⟨contMDiff_gExp, gExp_mem, fun x u ↦ ?_⟩
  rw [of_mfderiv_gExp, fieldMatrix_diagField, fieldMatrix_zero, gExp_inv,
    Matrix.mul_zero, Matrix.zero_mul, zero_add, Matrix.diagonal_mul_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [signs, halfAngle_apply, ← mul_assoc, ← Complex.exp_add]
  all_goals (erw [halfAngle_apply]; ring)

/-- Non-example: `g = exp(x₀ T₃)` does not carry the zero field to `−(dx ⊗ T₃)`. The reading of
the other convention, `g · A = gAg⁻¹ + g d(g⁻¹)` (whose last term is `−dg g⁻¹`), would carry it
there, and fails this check with the previous one.
See more: Freed, Remarks on Chern–Simons theory, arXiv:0808.2507v2, §2, pdf p. 6.
Catalogue: qt-con-gauge-classes-of-flat-su-2-connections. -/
theorem not_isGaugeTransform_gExp_neg :
    ¬ IsGaugeTransform e₃ pauliFrame gExp zeroField negDiagField := by
  rintro ⟨-, -, h⟩
  have h1 := h 0 (EuclideanSpace.single 0 1)
  erw [of_mfderiv_gExp, fieldMatrix_negDiagField, fieldMatrix_zero, gExp_inv] at h1
  have h0 := congrArg Complex.im (congrFun (congrFun h1 0) 0)
  simp [signs, halfAngle_apply, ← mul_assoc] at h0
  norm_num at h0

/-- In `M_X` for `X = ℝ³`, the zero field and `dx ⊗ T₃` have one class, through the non-constant
`exp(x₀ T₃)`: on `ℝ³` the identification reaches a field that no constant gauge map reaches
from `0`.
See more: Freed, Remarks on Chern–Simons theory, arXiv:0808.2507v2, §6, pdf p. 24.
Catalogue: qt-con-gauge-classes-of-flat-su-2-connections. -/
theorem mk_zero_eq_mk_diag :
    (FlatGaugeClasses.mk (hρ := isSU2Frame_pauliFrame) zeroField zeroField_flat :
      FlatGaugeClasses E₃ e₃ pauliFrame isSU2Frame_pauliFrame) =
      FlatGaugeClasses.mk diagField diagField_flat :=
  Quot.sound ⟨gExp, isGaugeTransform_gExp_zero⟩

/-- The constant field `dx ⊗ ρc` on `ℝ³`: coordinates `u ↦ u₀ c`.
See more: Freed, Remarks on Chern–Simons theory, arXiv:0808.2507v2, §2, pdf p. 5.

Catalogue: qt-con-gauge-classes-of-flat-su-2-connections. -/
noncomputable def dxField (c : Fin 3 → ℝ) :
    ∀ x : E₃, TangentSpace (𝓡 3) x →L[ℝ] (Fin 3 → ℝ) :=
  fun _ ↦ (EuclideanSpace.proj (0 : Fin 3)).smulRight c

/-- The complex number `√2`.
See more: Freed, Remarks on Chern–Simons theory, arXiv:0808.2507v2, §2, pdf p. 6.

Catalogue: qt-con-gauge-classes-of-flat-su-2-connections. -/
noncomputable def sq2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)

/-- `√2 · √2 = 2`.
See more: Freed, Remarks on Chern–Simons theory, arXiv:0808.2507v2, §2, pdf p. 6.

Catalogue: qt-con-gauge-classes-of-flat-su-2-connections. -/
theorem sq2_sq : sq2 * sq2 = 2 := by
  rw [sq2, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

/-- `√2 ≠ 0`.
See more: Freed, Remarks on Chern–Simons theory, arXiv:0808.2507v2, §2, pdf p. 6.

Catalogue: qt-con-gauge-classes-of-flat-su-2-connections. -/
theorem sq2_ne : sq2 ≠ 0 := by
  intro h
  have := sq2_sq
  rw [h] at this
  norm_num at this

/-- The constant gauge map `exp((π/2)T₃) = diag((1 − i)/√2, (1 + i)/√2)`, of order eight: its
square `diag(−i, i)` is not central, so `g⁻¹Xg` and `gXg⁻¹` differ.
See more: Freed, Remarks on Chern–Simons theory, arXiv:0808.2507v2, §2, pdf p. 6.

Catalogue: qt-con-gauge-classes-of-flat-su-2-connections. -/
noncomputable def gRot : E₃ → Fin 2 → Fin 2 → ℂ :=
  fun _ ↦ ![![(1 - I) / sq2, 0], ![0, (1 + I) / sq2]]

/-- The inverse of `gRot x`.
See more: Freed, Remarks on Chern–Simons theory, arXiv:0808.2507v2, §2, pdf p. 6.

Catalogue: qt-con-gauge-classes-of-flat-su-2-connections. -/
theorem gRot_inv (x : E₃) :
    (Matrix.of (gRot x))⁻¹ = !![(1 + I) / sq2, 0; 0, (1 - I) / sq2] := by
  refine Matrix.inv_eq_left_inv ?_
  have h2 := sq2_sq
  have hne := sq2_ne
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gRot, Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp <;> linear_combination (-1 : ℂ) * I_sq - h2

/-- `gRot x ∈ SU(2)`.
See more: Freed, Remarks on Chern–Simons theory, arXiv:0808.2507v2, §2, pdf p. 5.

Catalogue: qt-con-gauge-classes-of-flat-su-2-connections. -/
theorem gRot_mem (x : E₃) : Matrix.of (gRot x) ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  have h2 := sq2_sq
  have hne := sq2_ne
  have hc : (starRingEnd ℂ) sq2 = sq2 := Complex.conj_ofReal _
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [gRot, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, hc] <;>
      field_simp <;> linear_combination (-1 : ℂ) * I_sq - h2
  · simp [gRot, Matrix.det_fin_two]
    field_simp
    linear_combination (-1 : ℂ) * I_sq - h2

/-- The matrix of `dxField c` on `u` is `ρ(u₀ c)`.
See more: Freed, Remarks on Chern–Simons theory, arXiv:0808.2507v2, §2, pdf p. 5.

Catalogue: qt-con-gauge-classes-of-flat-su-2-connections. -/
theorem fieldMatrix_dxField (c : Fin 3 → ℝ) (x : E₃) (u : TangentSpace (𝓡 3) x) :
    fieldMatrix e₃ pauliFrame (dxField c) x u =
      pauliFrame (show Cross3 from WithLp.ofLp u 0 • c) := by
  rw [fieldMatrix_eq]
  rfl

/-- The constant `g = exp((π/2)T₃)` carries `dx ⊗ T₁` to `−(dx ⊗ T₂)`: `g⁻¹T₁g = −T₂`. The reading
`g · A = gAg⁻¹ + g⁻¹dg` (conjugation on the other side) would give `+T₂` and fails this check.
See more: Freed, Remarks on Chern–Simons theory, arXiv:0808.2507v2, §2, pdf p. 6.
Catalogue: qt-con-gauge-classes-of-flat-su-2-connections. -/
theorem isGaugeTransform_gRot :
    IsGaugeTransform e₃ pauliFrame gRot (dxField (Pi.single 0 1))
      (dxField (-Pi.single 1 1)) := by
  have h2 := sq2_sq
  have hne := sq2_ne
  refine ⟨contMDiff_const, gRot_mem, fun x u ↦ ?_⟩
  rw [of_mfderiv_const gRot _ rfl, fieldMatrix_dxField, fieldMatrix_dxField, gRot_inv,
    pauliFrame_apply, pauliFrame_apply]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gRot] <;>
    field_simp <;>
    first
    | linear_combination (↑(WithLp.ofLp u 0) : ℂ) * h2 +
        (2 * (↑(WithLp.ofLp u 0) : ℂ) + (↑(WithLp.ofLp u 0) : ℂ) * I) * I_sq
    | linear_combination -(↑(WithLp.ofLp u 0) : ℂ) * h2 +
        (-2 * (↑(WithLp.ofLp u 0) : ℂ) + (↑(WithLp.ofLp u 0) : ℂ) * I) * I_sq

/-- Non-example: `g = exp((π/2)T₃)` does not carry `dx ⊗ T₁` to `+(dx ⊗ T₂)`, which the reading
`g · A = gAg⁻¹ + g⁻¹dg` would.
See more: Freed, Remarks on Chern–Simons theory, arXiv:0808.2507v2, §2, pdf p. 6.
Catalogue: qt-con-gauge-classes-of-flat-su-2-connections. -/
theorem not_isGaugeTransform_gRot_pos :
    ¬ IsGaugeTransform e₃ pauliFrame gRot (dxField (Pi.single 0 1))
      (dxField (Pi.single 1 1)) := by
  rintro ⟨-, -, h⟩
  obtain ⟨-, -, h'⟩ := isGaugeTransform_gRot
  have h1 := (h 0 (EuclideanSpace.single 0 1)).trans (h' 0 (EuclideanSpace.single 0 1)).symm
  erw [fieldMatrix_dxField, fieldMatrix_dxField] at h1
  have h3 := congrFun (pauliFrame_injective h1) 1
  simp at h3
  norm_num at h3

/-- Right multiplication by `J = [[0, 1], [−1, 0]]`, as a continuous real-linear map on arrays.
See more: Freed, Remarks on Chern–Simons theory, arXiv:0808.2507v2, §2, pdf p. 6.

Catalogue: qt-con-gauge-classes-of-flat-su-2-connections. -/
noncomputable def rmulJ : (Fin 2 → Fin 2 → ℂ) →L[ℝ] (Fin 2 → Fin 2 → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun G ↦ Matrix.of.symm (Matrix.of G * Matrix.of (gJ 0))
      map_add' := fun G H ↦ by
        ext i j
        simp [Matrix.mul_apply, Fin.sum_univ_two]
        ring
      map_smul' := fun c G ↦ by
        ext i j
        simp [Matrix.mul_apply, Fin.sum_univ_two]
        ring }

/-- The gauge map `x ↦ exp(x₀T₃) J`: not constant, and `g⁻¹dg = −T₃ dx` differs from
`dg g⁻¹ = T₃ dx`.
See more: Freed, Remarks on Chern–Simons theory, arXiv:0808.2507v2, §2, pdf p. 6.

Catalogue: qt-con-gauge-classes-of-flat-su-2-connections. -/
noncomputable def gExpJ : E₃ → Fin 2 → Fin 2 → ℂ := fun y ↦ rmulJ (gExp y)

/-- `gExpJ y = gExp y · J` as matrices.
See more: Freed, Remarks on Chern–Simons theory, arXiv:0808.2507v2, §2, pdf p. 6.

Catalogue: qt-con-gauge-classes-of-flat-su-2-connections. -/
theorem of_gExpJ (y : E₃) : Matrix.of (gExpJ y) = Matrix.of (gExp y) * Matrix.of (gJ 0) := rfl

/-- `gExpJ y ∈ SU(2)`.
See more: Freed, Remarks on Chern–Simons theory, arXiv:0808.2507v2, §2, pdf p. 5.

Catalogue: qt-con-gauge-classes-of-flat-su-2-connections. -/
theorem gExpJ_mem (y : E₃) : Matrix.of (gExpJ y) ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [of_gExpJ]
  exact Submonoid.mul_mem _ (gExp_mem y) (gJ_mem 0)

/-- `gExpJ` is smooth.
See more: Freed, Remarks on Chern–Simons theory, arXiv:0808.2507v2, §2, pdf p. 6.

Catalogue: qt-con-gauge-classes-of-flat-su-2-connections. -/
theorem contMDiff_gExpJ : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 2 → Fin 2 → ℂ) ∞ gExpJ :=
  contMDiff_iff_contDiff.mpr (rmulJ.contDiff.comp (contMDiff_iff_contDiff.mp contMDiff_gExp))

/-- The matrix of `gExpDeriv x u`.
See more: Freed, Remarks on Chern–Simons theory, arXiv:0808.2507v2, §2, pdf p. 6.

Catalogue: qt-con-gauge-classes-of-flat-su-2-connections. -/
theorem of_gExpDeriv (x u : E₃) : Matrix.of (gExpDeriv x u) =
    Matrix.diagonal fun i ↦ cexp (signs i * halfAngle x) * (signs i * halfAngle u) := by
  ext i j
  exact (gExpDeriv_apply x u i j).trans (by simp [Matrix.diagonal_apply])

/-- The matrix of `dg` on `u`, for `g = gExpJ`.
See more: Freed, Remarks on Chern–Simons theory, arXiv:0808.2507v2, §2, pdf p. 6.

Catalogue: qt-con-gauge-classes-of-flat-su-2-connections. -/
theorem of_mfderiv_gExpJ (x : E₃) (u : TangentSpace (𝓡 3) x) :
    Matrix.of (mfderiv (𝓡 3) 𝓘(ℝ, Fin 2 → Fin 2 → ℂ) gExpJ x u : Fin 2 → Fin 2 → ℂ) =
      (Matrix.diagonal fun i ↦ cexp (signs i * halfAngle x) * (signs i * halfAngle u)) *
        Matrix.of (gJ 0) := by
  have h : HasFDerivAt gExpJ (rmulJ.comp (gExpDeriv x)) x :=
    rmulJ.hasFDerivAt.comp x (hasFDerivAt_gExp x)
  rw [mfderiv_eq_fderiv, h.fderiv]
  exact congrArg (fun M ↦ M * Matrix.of (gJ 0)) (of_gExpDeriv x u)

/-- The non-constant `g = exp(x₀T₃) J` carries the zero field to `−(dx ⊗ T₃)`:
`g⁻¹dg = J⁻¹T₃J dx = −T₃ dx`. The reading `g · A = g⁻¹Ag + dg g⁻¹` would give `+T₃ dx`.
See more: Freed, Remarks on Chern–Simons theory, arXiv:0808.2507v2, §2, pdf p. 6.
Catalogue: qt-con-gauge-classes-of-flat-su-2-connections. -/
theorem isGaugeTransform_gExpJ_zero :
    IsGaugeTransform e₃ pauliFrame gExpJ zeroField negDiagField := by
  refine ⟨contMDiff_gExpJ, gExpJ_mem, fun x u ↦ ?_⟩
  rw [of_mfderiv_gExpJ, fieldMatrix_negDiagField, fieldMatrix_zero, of_gExpJ,
    Matrix.mul_inv_rev, gJ_inv, gExp_inv, Matrix.mul_zero, Matrix.zero_mul, zero_add,
    Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
  have hd : (fun i ↦ cexp (-(signs i * halfAngle x)) *
      (cexp (signs i * halfAngle x) * (signs i * halfAngle u))) =
      fun i ↦ signs i * halfAngle u := by
    funext i
    rw [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
  rw [hd]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gJ, signs, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply]
  all_goals (erw [halfAngle_apply]; ring)

/-- Non-example: `g = exp(x₀T₃) J` does not carry the zero field to `dx ⊗ T₃`, which the reading
`g · A = g⁻¹Ag + dg g⁻¹` would.
See more: Freed, Remarks on Chern–Simons theory, arXiv:0808.2507v2, §2, pdf p. 6.
Catalogue: qt-con-gauge-classes-of-flat-su-2-connections. -/
theorem not_isGaugeTransform_gExpJ_diag :
    ¬ IsGaugeTransform e₃ pauliFrame gExpJ zeroField diagField := by
  rintro ⟨-, -, h⟩
  obtain ⟨-, -, h'⟩ := isGaugeTransform_gExpJ_zero
  have h1 := (h 0 (EuclideanSpace.single 0 1)).trans (h' 0 (EuclideanSpace.single 0 1)).symm
  erw [fieldMatrix_diagField, fieldMatrix_negDiagField] at h1
  have h0 := congrArg Complex.im (congrFun (congrFun h1 0) 0)
  simp at h0
  norm_num at h0

/-- The field `Σ_k dx_k ⊗ T_k` on `ℝ³`: its coordinates on `u` are `u` itself.
See more: Freed, Remarks on Chern–Simons theory, arXiv:0808.2507v2, §6, pdf p. 24.

Catalogue: qt-con-irreducible-gauge-classes-of-flat-su-2-connections. -/
noncomputable def solderField : ∀ x : E₃, TangentSpace (𝓡 3) x →L[ℝ] (Fin 3 → ℝ) := fun _ ↦
  ContinuousLinearMap.pi fun k ↦ EuclideanSpace.proj k

/-- The matrix of `solderField` on `u` is `ρ u = u₀T₁ + u₁T₂ + u₂T₃`.
See more: Freed, Remarks on Chern–Simons theory, arXiv:0808.2507v2, §2, pdf p. 5.

Catalogue: qt-con-irreducible-gauge-classes-of-flat-su-2-connections. -/
theorem fieldMatrix_solderField (x : E₃) (u : TangentSpace (𝓡 3) x) :
    fieldMatrix e₃ pauliFrame solderField x u = pauliFrame (show Cross3 from WithLp.ofLp u) := by
  rw [fieldMatrix_eq]
  rfl

/-- The commutator `G ↦ G T − T G` with a fixed matrix `T`, as a real-linear map on arrays.
See more: Freed, Remarks on Chern–Simons theory, arXiv:0808.2507v2, §2, pdf p. 6.

Catalogue: qt-con-irreducible-gauge-classes-of-flat-su-2-connections. -/
noncomputable def commL (T : Matrix (Fin 2) (Fin 2) ℂ) :
    (Fin 2 → Fin 2 → ℂ) →ₗ[ℝ] (Fin 2 → Fin 2 → ℂ) where
  toFun G := Matrix.of.symm (Matrix.of G * T - T * Matrix.of G)
  map_add' G H := by
    ext i j
    simp [Matrix.mul_apply, Fin.sum_univ_two]
    ring
  map_smul' c G := by
    ext i j
    simp [Matrix.mul_apply, Fin.sum_univ_two]
    ring

/-- The continuous linear map `G ↦ (u ↦ G ρu − ρu G)`: the differential that a gauge map fixing
`solderField` must have (`dg = gA − Ag`).
See more: Freed, Remarks on Chern–Simons theory, arXiv:0808.2507v2, §2, pdf p. 6.

Catalogue: qt-con-irreducible-gauge-classes-of-flat-su-2-connections. -/
noncomputable def commΦ : (Fin 2 → Fin 2 → ℂ) →L[ℝ] (E₃ →L[ℝ] (Fin 2 → Fin 2 → ℂ)) :=
  ∑ k : Fin 3, (ContinuousLinearMap.smulRightL ℝ E₃ (Fin 2 → Fin 2 → ℂ)
    (EuclideanSpace.proj k)).comp (LinearMap.toContinuousLinearMap (commL (pauliFrame (gen k))))

/-- The values of `commΦ`.
See more: Freed, Remarks on Chern–Simons theory, arXiv:0808.2507v2, §2, pdf p. 6.

Catalogue: qt-con-irreducible-gauge-classes-of-flat-su-2-connections. -/
theorem commΦ_apply (G : Fin 2 → Fin 2 → ℂ) (u : E₃) :
    commΦ G u = Matrix.of.symm (Matrix.of G * pauliFrame (show Cross3 from WithLp.ofLp u) -
      pauliFrame (show Cross3 from WithLp.ofLp u) * Matrix.of G) := by
  ext i j
  simp only [commΦ, commL]
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_three, Matrix.mul_apply, Fin.sum_univ_two, pauliFrame_apply] <;>
    simp [gen, Matrix.vecHead, Matrix.vecTail] <;> ring

/-- The field `Σ_k dx_k ⊗ T_k` on `ℝ³` is irreducible: a smooth `g : ℝ³ → SU(2)` that fixes it
has `dg = gA − Ag`; the symmetry of the second derivative of `g` then gives `[g, T₃] = 0` and
`[g, T₁] = 0`, so `g` is scalar, and `det g = 1` leaves `±1`. This is the positive clause of
`IsIrreducibleField`, met at a term. It separates this notion from two other readings of
"irreducible": one that `1` always breaks, and one that `−1` breaks. The field is not flat (its
curvature is the bracket term `⁅A u, A v⁆`; not proved here), so it gives no class of `M⁰_X`.
See more: Freed, Remarks on Chern–Simons theory, arXiv:0808.2507v2, §6, pdf p. 24.
Catalogue: qt-con-irreducible-gauge-classes-of-flat-su-2-connections. -/
theorem isIrreducibleField_solder : IsIrreducibleField e₃ pauliFrame solderField := by
  rintro g ⟨hs, hmem, heq⟩ x
  have hcd : ContDiff ℝ ∞ g := contMDiff_iff_contDiff.mp hs
  have hder : ∀ y, fderiv ℝ g y = commΦ (g y) := by
    intro y
    ext1 u
    have h := heq y u
    rw [mfderiv_eq_fderiv] at h
    erw [fieldMatrix_solderField] at h
    have hdet : IsUnit (Matrix.of (g y)).det := by
      rw [(Matrix.mem_specialUnitaryGroup_iff.mp (hmem y)).2]
      exact isUnit_one
    have h2 := congrArg (fun X ↦ Matrix.of (g y) * X) h
    simp only [Matrix.mul_add, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet,
      Matrix.one_mul] at h2
    rw [commΦ_apply, h2]
    ext i j
    simp
    rfl
  have hfd : fderiv ℝ g = fun y ↦ commΦ (g y) := funext hder
  have h3 : HasFDerivAt (fun y ↦ commΦ (g y)) (commΦ.comp (fderiv ℝ g x)) x :=
    commΦ.hasFDerivAt.comp x (hcd.differentiable (by simp) x).hasFDerivAt
  have hsnd : fderiv ℝ (fderiv ℝ g) x = commΦ.comp (commΦ (g x)) := by
    rw [hfd, h3.fderiv, hder x]
  have hsym := hcd.contDiffAt.isSymmSndFDerivAt (x := x)
    (by
      simp
      exact (show ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) from
        WithTop.coe_le_coe.mpr le_top))
  have e01 := hsym (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)
  have e12 := hsym (EuclideanSpace.single 1 1) (EuclideanSpace.single 2 1)
  rw [hsnd] at e01 e12
  simp only [ContinuousLinearMap.comp_apply, commΦ_apply, Equiv.apply_symm_apply] at e01 e12
  replace e01 := Matrix.of.symm.injective e01
  replace e12 := Matrix.of.symm.injective e12
  have t0 : pauliFrame (WithLp.ofLp (EuclideanSpace.single 0 1 : E₃)) =
      !![0, -I / 2; -I / 2, 0] := by
    rw [pauliFrame_apply]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have t1 : pauliFrame (WithLp.ofLp (EuclideanSpace.single 1 1 : E₃)) =
      !![0, -1 / 2; 1 / 2, 0] := by
    rw [pauliFrame_apply]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have t2 : pauliFrame (WithLp.ofLp (EuclideanSpace.single 2 1 : E₃)) =
      !![-I / 2, 0; 0, I / 2] := by
    rw [pauliFrame_apply]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [t0, t1] at e01
  rw [t1, t2] at e12
  rw [Matrix.eta_fin_two (Matrix.of (g x))] at e01 e12
  simp only [Matrix.mul_fin_two, Matrix.of_sub_of] at e01 e12
  have a01 := congrFun (congrFun e01 0) 1
  have a10 := congrFun (congrFun e01 1) 0
  have b01 := congrFun (congrFun e12 0) 1
  simp at a01 a10 b01
  have hq : g x 0 1 = 0 := by
    have h : I * g x 0 1 = 0 := by linear_combination a01
    simpa using h
  have hr : g x 1 0 = 0 := by
    have h : I * g x 1 0 = 0 := by linear_combination -a10
    simpa using h
  have hps : g x 1 1 = g x 0 0 := by
    have h : I * (g x 1 1 - g x 0 0) = 0 := by linear_combination 2 * b01
    simpa [sub_eq_zero] using h
  have hdet := (Matrix.mem_specialUnitaryGroup_iff.mp (hmem x)).2
  rw [Matrix.det_fin_two] at hdet
  simp only [Matrix.of_apply, hq, hr, hps, mul_zero, sub_zero] at hdet
  rcases mul_self_eq_one_iff.mp hdet with hp | hp
  · left
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hq, hr, hps, hp]
  · right
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hq, hr, hps, hp]

/-- The map `G ↦ −T G` for a fixed matrix `T`, as a real-linear map on arrays.
See more: Freed, Remarks on Chern–Simons theory, arXiv:0808.2507v2, §2, pdf p. 6.

Catalogue: qt-con-gauge-classes-of-flat-su-2-connections. -/
noncomputable def negLeftL (T : Matrix (Fin 2) (Fin 2) ℂ) :
    (Fin 2 → Fin 2 → ℂ) →ₗ[ℝ] (Fin 2 → Fin 2 → ℂ) where
  toFun G := Matrix.of.symm (-(T * Matrix.of G))
  map_add' G H := by
    ext i j
    simp [Matrix.mul_apply, Fin.sum_univ_two]
    ring
  map_smul' c G := by
    ext i j
    simp [Matrix.mul_apply, Fin.sum_univ_two]
    ring

/-- The continuous linear map `G ↦ (u ↦ −ρu G)`: the differential that a gauge map carrying
`solderField` to the zero field must have (`dg = −Ag`).
See more: Freed, Remarks on Chern–Simons theory, arXiv:0808.2507v2, §2, pdf p. 6.

Catalogue: qt-con-gauge-classes-of-flat-su-2-connections. -/
noncomputable def negLeftΦ : (Fin 2 → Fin 2 → ℂ) →L[ℝ] (E₃ →L[ℝ] (Fin 2 → Fin 2 → ℂ)) :=
  ∑ k : Fin 3, (ContinuousLinearMap.smulRightL ℝ E₃ (Fin 2 → Fin 2 → ℂ)
    (EuclideanSpace.proj k)).comp (LinearMap.toContinuousLinearMap (negLeftL (pauliFrame (gen k))))

/-- The values of `negLeftΦ`.
See more: Freed, Remarks on Chern–Simons theory, arXiv:0808.2507v2, §2, pdf p. 6.

Catalogue: qt-con-gauge-classes-of-flat-su-2-connections. -/
theorem negLeftΦ_apply (G : Fin 2 → Fin 2 → ℂ) (u : E₃) :
    negLeftΦ G u =
      Matrix.of.symm (-(pauliFrame (show Cross3 from WithLp.ofLp u) * Matrix.of G)) := by
  ext i j
  simp only [negLeftΦ, negLeftL]
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_three, pauliFrame_apply] <;>
    simp [gen, Matrix.vecHead, Matrix.vecTail] <;> ring

/-- `Σ_k dx_k ⊗ T_k` is not gauge equivalent to the zero field on `ℝ³`: a smooth
`g : ℝ³ → SU(2)` carrying it to `0` has `dg = −Ag`; the symmetry of the second derivative of `g`
then gives `[T₁, T₂] g = T₃ g = 0`, so `g = 0`, against `det g = 1`. `GaugeEquivalent` is not total
on fields: a reading that identifies all fields fails it. (Among flat fields on `ℝ³` one class is
expected (not proved here; `mk_diag_eq_mk_neg` and `mk_zero_eq_mk_diag` join three); two separated
flat classes need a manifold that is not simply connected, which the checks do not have.)
See more: Freed, Remarks on Chern–Simons theory, arXiv:0808.2507v2, §2, pdf p. 6.
Catalogue: qt-con-gauge-classes-of-flat-su-2-connections. -/
theorem not_gaugeEquivalent_solder_zero :
    ¬ GaugeEquivalent e₃ pauliFrame solderField zeroField := by
  rintro ⟨g, hs, hmem, heq⟩
  have hcd : ContDiff ℝ ∞ g := contMDiff_iff_contDiff.mp hs
  have hder : ∀ y, fderiv ℝ g y = negLeftΦ (g y) := by
    intro y
    ext1 u
    have h := heq y u
    rw [mfderiv_eq_fderiv] at h
    simp only [fieldMatrix, zeroField] at h
    have hu : pauliFrame (e₃.equivFun.symm (solderField y u)) =
        pauliFrame (show Cross3 from WithLp.ofLp u) := fieldMatrix_solderField y u
    have hz : pauliFrame (e₃.equivFun.symm ((0 : E₃ →L[ℝ] (Fin 3 → ℝ)) u)) = 0 := by simp
    erw [hu, hz] at h
    have hdet : IsUnit (Matrix.of (g y)).det := by
      rw [(Matrix.mem_specialUnitaryGroup_iff.mp (hmem y)).2]
      exact isUnit_one
    have h2 := congrArg (fun X ↦ Matrix.of (g y) * X) h
    simp only [Matrix.mul_add, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet,
      Matrix.one_mul, Matrix.mul_zero] at h2
    rw [negLeftΦ_apply]
    have hD := eq_neg_of_add_eq_zero_right h2.symm
    ext i j
    exact congrFun (congrFun hD i) j
  have hfd : fderiv ℝ g = fun y ↦ negLeftΦ (g y) := funext hder
  obtain ⟨x⟩ : Nonempty E₃ := ⟨0⟩
  have h3 : HasFDerivAt (fun y ↦ negLeftΦ (g y)) (negLeftΦ.comp (fderiv ℝ g x)) x :=
    negLeftΦ.hasFDerivAt.comp x (hcd.differentiable (by simp) x).hasFDerivAt
  have hsnd : fderiv ℝ (fderiv ℝ g) x = negLeftΦ.comp (negLeftΦ (g x)) := by
    rw [hfd, h3.fderiv, hder x]
  have hsym := hcd.contDiffAt.isSymmSndFDerivAt (x := x)
    (by
      simp
      exact (show ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) from
        WithTop.coe_le_coe.mpr le_top))
  have e01 := hsym (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)
  rw [hsnd] at e01
  simp only [ContinuousLinearMap.comp_apply, negLeftΦ_apply, Equiv.apply_symm_apply] at e01
  replace e01 := Matrix.of.symm.injective e01
  have t0 : pauliFrame (WithLp.ofLp (EuclideanSpace.single 0 1 : E₃)) =
      !![0, -I / 2; -I / 2, 0] := by
    rw [pauliFrame_apply]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have t1 : pauliFrame (WithLp.ofLp (EuclideanSpace.single 1 1 : E₃)) =
      !![0, -1 / 2; 1 / 2, 0] := by
    rw [pauliFrame_apply]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [t0, t1] at e01
  rw [Matrix.eta_fin_two (Matrix.of (g x))] at e01
  simp only [Matrix.mul_fin_two] at e01
  have a00 := congrFun (congrFun e01 0) 0
  have a01 := congrFun (congrFun e01 0) 1
  simp at a00 a01
  have hp : g x 0 0 = 0 := by
    have h : I * g x 0 0 = 0 := by linear_combination 2 * a00
    simpa using h
  have hq : g x 0 1 = 0 := by
    have h : I * g x 0 1 = 0 := by linear_combination 2 * a01
    simpa using h
  have hdet := (Matrix.mem_specialUnitaryGroup_iff.mp (hmem x)).2
  rw [Matrix.det_fin_two] at hdet
  simp [hp, hq] at hdet

end ChernSimons.FlatClassesTest
