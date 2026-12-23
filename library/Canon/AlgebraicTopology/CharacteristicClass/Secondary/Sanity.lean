import Canon.AlgebraicTopology.CharacteristicClass.Secondary
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.Riemannian.Basic

section

open Bundle Module TopPair CategoryTheory Opposite SequentialPrespectrum
open scoped Manifold ContDiff

noncomputable section

/-- The area form `ω` of Mathlib is `1` on the oriented orthonormal frame.
Original citation: Milnor, Stasheff, Characteristic Classes.
See more: Nicolaescu, Lectures on the Geometry of Manifolds, Proposition 2.2.59.
Catalogue: ht-def-gaussian-curvature. -/
private theorem areaForm_frame {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [Fact (finrank ℝ V = 2)] (o : Orientation ℝ V (Fin 2)) :
    o.areaForm (o.finOrthonormalBasis two_pos Fact.out 0)
      (o.finOrthonormalBasis two_pos Fact.out 1) = 1 := by
  set e := o.finOrthonormalBasis two_pos Fact.out
  have hv : ![e 0, e 1] = ⇑e.toBasis := by
    funext i; fin_cases i <;> simp
  rw [Orientation.areaForm_to_volumeForm, o.volumeForm_robust e (by simp [e]), hv,
    Module.Basis.det_self]

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [∀ x : M, Fact (finrank ℝ (TangentSpace I x) = 2)]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  (o : ∀ x : M, Orientation ℝ (TangentSpace I x) (Fin 2))
  (hmet : IsMetricCompatible (I := I) (M := M) (F := E) (V := TangentSpace I) (by exact cov))
  (htor : cov.torsion = 0)

/-- Characterisation: the Gauss–Bonnet form is alternating, `Ω₁₂(v, w) = -Ω₁₂(w, v)`.
Original citation: Milnor, Stasheff, Characteristic Classes.
See more: Nicolaescu, Lectures on the Geometry of Manifolds, Proposition 2.2.59.
Catalogue: ht-def-gaussian-curvature. -/
theorem gaussBonnetForm_swap (x : M) (v w : TangentSpace I x) :
    cov.gaussBonnetForm o hmet htor x v w = -cov.gaussBonnetForm o hmet htor x w v := by
  have hl := congrFun (VectorField.mlieBracket_swap (I := I) (V := FiberBundle.extend E (x := x) v)
    (W := FiberBundle.extend E (x := x) w)) x
  simp only [gaussBonnetForm, extDerivOneForm, hl, Pi.neg_apply, map_neg, ← inner_neg_left]
  congr 1
  abel

/-- Agreement: `Ω₁₂(v, w)` is the second coordinate of `(∇(∇ e₁))(v, w)` in the oriented
orthonormal frame `e₁, e₂`, that is, the `(1, 2)` entry of the curvature matrix in that frame.
Original citation: Milnor, Stasheff, Characteristic Classes.
See more: Nicolaescu, Lectures on the Geometry of Manifolds, Proposition 2.2.59.
Catalogue: ht-def-gaussian-curvature. -/
theorem gaussBonnetForm_eq_repr (x : M) (v w : TangentSpace I x) :
    cov.gaussBonnetForm o hmet htor x v w =
      ((o x).finOrthonormalBasis two_pos Fact.out).toBasis.repr
        (cov.extDerivOneForm
          (cov (FiberBundle.extend E (x := x) ((o x).finOrthonormalBasis two_pos Fact.out 0)))
          (FiberBundle.extend E (x := x) v) (FiberBundle.extend E (x := x) w) x) 1 := by
  simp only [gaussBonnetForm, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.repr_apply_apply]
  exact real_inner_comm _ _

/-- Characterisation: `Ω₁₂ = K dA` on the oriented frame, with Milnor–Stasheff's
`dA = -θ₁ ∧ θ₂ = -ω`.
Original citation: Milnor, Stasheff, Characteristic Classes.
See more: Nicolaescu, Lectures on the Geometry of Manifolds, Proposition 2.2.59.
Catalogue: ht-def-gaussian-curvature. -/
theorem gaussBonnetForm_eq_gaussianCurvature_mul (x : M) :
    cov.gaussBonnetForm o hmet htor x ((o x).finOrthonormalBasis two_pos Fact.out 0)
        ((o x).finOrthonormalBasis two_pos Fact.out 1) =
      cov.gaussianCurvature o hmet htor x *
        -(o x).areaForm ((o x).finOrthonormalBasis two_pos Fact.out 0)
          ((o x).finOrthonormalBasis two_pos Fact.out 1) := by
  rw [gaussianCurvature, areaForm_frame]
  ring

/-- `K = -Ω₁₂(e₁, e₂)`, Milnor–Stasheff's sign, which makes `K = 1` on the
unit sphere (there `Ω₁₂(e₁, e₂) = ⟨R(e₁, e₂)e₁, e₂⟩ = -1`).
Original citation: Milnor, Stasheff, Characteristic Classes.
See more: Nicolaescu, Lectures on the Geometry of Manifolds, Proposition 2.2.59.
Catalogue: ht-def-gaussian-curvature. -/
theorem gaussianCurvature_eq_neg (x : M) :
    cov.gaussianCurvature o hmet htor x =
      -cov.gaussBonnetForm o hmet htor x ((o x).finOrthonormalBasis two_pos Fact.out 0)
        ((o x).finOrthonormalBasis two_pos Fact.out 1) := by
  rw [gaussianCurvature, areaForm_frame, div_neg, div_one]

end CovariantDerivative

namespace SecondarySanity

open VectorField

/-- The Euclidean plane `ℝ²`, the model of the flat surface.
Original citation: Milnor, Stasheff, Characteristic Classes.
See more: Nicolaescu, Lectures on the Geometry of Manifolds, Proposition 2.2.59.
Catalogue: ht-def-gaussian-curvature. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The standard metric of `ℝ²` is a smooth Riemannian metric on its tangent bundle.
Original citation: Milnor, Stasheff, Characteristic Classes.
See more: Nicolaescu, Lectures on the Geometry of Manifolds, Proposition 2.2.59.
Catalogue: ht-def-gaussian-curvature. -/
instance : IsContMDiffRiemannianBundle 𝓘(ℝ, Plane) ∞ Plane
    (fun x : Plane => TangentSpace 𝓘(ℝ, Plane) x) :=
  ⟨(riemannianMetricVectorSpace Plane).inner,
    (riemannianMetricVectorSpace Plane).contMDiff.of_le le_top, fun _ _ _ => rfl⟩

/-- The tangent planes of `ℝ²` have dimension `2`.
Original citation: Milnor, Stasheff, Characteristic Classes.
See more: Nicolaescu, Lectures on the Geometry of Manifolds, Proposition 2.2.59.
Catalogue: ht-def-gaussian-curvature. -/
instance (x : Plane) : Fact (finrank ℝ (TangentSpace 𝓘(ℝ, Plane) x) = 2) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- The standard metric of `ℝ²` is `C¹` in the form the metric-compatibility API asks.
Original citation: Milnor, Stasheff, Characteristic Classes.
See more: Nicolaescu, Lectures on the Geometry of Manifolds, Proposition 2.2.59.
Catalogue: ht-def-gaussian-curvature. -/
instance : IsContMDiffRiemannianBundle 𝓘(ℝ, Plane) 1 Plane
    (TangentSpace 𝓘(ℝ, Plane) : Plane → Type _) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by norm_cast)

set_option backward.isDefEq.respectTransparency false in
/-- On the model space, `FiberBundle.extend` of `v` is the constant field `v`.
Original citation: Milnor, Stasheff, Characteristic Classes.
See more: Nicolaescu, Lectures on the Geometry of Manifolds, Proposition 2.2.59.
Catalogue: ht-def-gaussian-curvature. -/
theorem extend_apply (x : Plane) (v : TangentSpace 𝓘(ℝ, Plane) x) (y : Plane) :
    (FiberBundle.extend Plane v y : Plane) = v := by
  have h : (trivializationAt Plane (TangentSpace 𝓘(ℝ, Plane)) x).symmL ℝ y v =
      (trivializationAt Plane (TangentSpace 𝓘(ℝ, Plane)) x).symm y v :=
    Trivialization.symmL_apply _ (by simp) _
  rw [TangentBundle.symmL_model_space] at h
  simp only [FiberBundle.extend, trivializationAt_model_space_apply]
  exact h.symm

set_option backward.isDefEq.respectTransparency false in
/-- On the model space, `mvfderiv` is the Fréchet derivative.
Original citation: Milnor, Stasheff, Characteristic Classes.
See more: Nicolaescu, Lectures on the Geometry of Manifolds, Proposition 2.2.59.
Catalogue: ht-def-gaussian-curvature. -/
theorem mvfderiv_plane {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (g : Plane → G)
    (x : Plane) : mvfderiv 𝓘(ℝ, Plane) g x = fderiv ℝ g x := by
  ext v
  show NormedSpace.fromTangentSpace (g x) (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, G) g x v) = _
  rw [mfderiv_eq_fderiv]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- On the model space, the Lie bracket is `[V, W] = DW(V) - DV(W)`.
Original citation: Milnor, Stasheff, Characteristic Classes.
See more: Nicolaescu, Lectures on the Geometry of Manifolds, Proposition 2.2.59.
Catalogue: ht-def-gaussian-curvature. -/
theorem mlieBracket_plane (V W : Π x : Plane, TangentSpace 𝓘(ℝ, Plane) x) (x : Plane) :
    mlieBracket 𝓘(ℝ, Plane) V W x =
      fderiv ℝ (W : Plane → Plane) x (V x) - fderiv ℝ (V : Plane → Plane) x (W x) := by
  rw [← mlieBracketWithin_univ, mlieBracketWithin_eq_lieBracketWithin, lieBracketWithin_univ]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- A vector field on `ℝ²` differentiable as a section is differentiable as a map.
Original citation: Milnor, Stasheff, Characteristic Classes.
See more: Nicolaescu, Lectures on the Geometry of Manifolds, Proposition 2.2.59.
Catalogue: ht-def-gaussian-curvature. -/
theorem differentiableAt_of_mdiff {σ : Π x : Plane, TangentSpace 𝓘(ℝ, Plane) x} {x : Plane}
    (h : MDifferentiableAt 𝓘(ℝ, Plane) (𝓘(ℝ, Plane).prod 𝓘(ℝ, Plane))
      (fun y => TotalSpace.mk' Plane y (σ y)) x) :
    DifferentiableAt ℝ (σ : Plane → Plane) x := by
  have h' := (mdifferentiableAt_section _ σ).1 h
  simp only [trivializationAt_model_space_apply] at h'
  exact mdifferentiableAt_iff_differentiableAt.1 h'

set_option backward.isDefEq.respectTransparency false in
/-- The trivial connection `d` on the tangent bundle of `ℝ²`, `(∇σ)(x) = Dσ(x)`.
Original citation: Milnor, Stasheff, Characteristic Classes.
See more: Nicolaescu, Lectures on the Geometry of Manifolds, Proposition 2.2.59.
Catalogue: ht-def-gaussian-curvature. -/
def flatCov :
    CovariantDerivative 𝓘(ℝ, Plane) Plane (TangentSpace 𝓘(ℝ, Plane) : Plane → Type _) where
  toFun σ x := (fderiv ℝ (σ : Plane → Plane) x : Plane →L[ℝ] Plane)
  isCovariantDerivativeOnUniv :=
    { add := fun hσ hσ' _ => by
        have h := fderiv_add (differentiableAt_of_mdiff hσ) (differentiableAt_of_mdiff hσ')
        exact h
      leibniz := fun hσ hg _ => by
        rw [mvfderiv_plane]
        have h := fderiv_smul (mdifferentiableAt_iff_differentiableAt.1 hg)
          (differentiableAt_of_mdiff hσ)
        exact h }

/-- `(d σ)(x) = Dσ(x)`.
Original citation: Milnor, Stasheff, Characteristic Classes.
See more: Nicolaescu, Lectures on the Geometry of Manifolds, Proposition 2.2.59.
Catalogue: ht-def-gaussian-curvature. -/
theorem flatCov_apply (σ : Π x : Plane, TangentSpace 𝓘(ℝ, Plane) x) (x : Plane) :
    flatCov σ x = fderiv ℝ (σ : Plane → Plane) x := rfl

/-- `d` kills a section that is constant as a map `ℝ² → ℝ²`.
Original citation: Milnor, Stasheff, Characteristic Classes.
See more: Nicolaescu, Lectures on the Geometry of Manifolds, Proposition 2.2.59.
Catalogue: ht-def-gaussian-curvature. -/
theorem flatCov_of_const {σ : Π x : Plane, TangentSpace 𝓘(ℝ, Plane) x} (v : Plane)
    (h : ∀ y, (σ y : Plane) = v) : flatCov σ = 0 := by
  have hσ : (σ : Plane → Plane) = fun _ => v := funext h
  funext x
  rw [flatCov_apply, hσ]
  exact fderiv_const_apply v

set_option backward.isDefEq.respectTransparency false in
/-- `d` is torsion-free.
Original citation: Milnor, Stasheff, Characteristic Classes.
See more: Nicolaescu, Lectures on the Geometry of Manifolds, Proposition 2.2.59.
Catalogue: ht-def-gaussian-curvature. -/
theorem flatCov_torsion : flatCov.torsion = 0 := by
  rw [CovariantDerivative.torsion_eq_zero_iff]
  intro X Y x hX hY
  rw [flatCov_apply, flatCov_apply, mlieBracket_plane]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- `d` is compatible with the standard metric of `ℝ²`.
Original citation: Milnor, Stasheff, Characteristic Classes.
See more: Nicolaescu, Lectures on the Geometry of Manifolds, Proposition 2.2.59.
Catalogue: ht-def-gaussian-curvature. -/
theorem flatCov_isMetricCompatible :
    CovariantDerivative.IsMetricCompatible (I := 𝓘(ℝ, Plane)) (M := Plane) (F := Plane)
      (V := TangentSpace 𝓘(ℝ, Plane)) flatCov := by
  rw [CovariantDerivative.isMetricCompatible_iff]
  intro x X σ τ hX hσ hτ
  rw [mvfderiv_plane]
  show fderiv ℝ (fun y => inner ℝ (σ y : Plane) (τ y : Plane)) x (X x) =
    inner ℝ (fderiv ℝ (σ : Plane → Plane) x (X x)) (τ x : Plane) +
      inner ℝ (σ x : Plane) (fderiv ℝ (τ : Plane → Plane) x (X x))
  exact (fderiv_inner_apply ℝ (differentiableAt_of_mdiff hσ) (differentiableAt_of_mdiff hτ)
    _).trans (add_comm _ _)

/-- `d 0 = 0`.
Original citation: Milnor, Stasheff, Characteristic Classes.
See more: Nicolaescu, Lectures on the Geometry of Manifolds, Proposition 2.2.59.
Catalogue: ht-def-gaussian-curvature. -/
theorem flatCov_zero : flatCov (0 : Π x : Plane, TangentSpace 𝓘(ℝ, Plane) x) = 0 :=
  flatCov_of_const 0 fun _ => rfl

/-- The curvature of `d` vanishes on a constant section.
Original citation: Milnor, Stasheff, Characteristic Classes.
See more: Nicolaescu, Lectures on the Geometry of Manifolds, Proposition 2.2.59.
Catalogue: ht-def-gaussian-curvature. -/
theorem flatCov_curvature_of_const (X Y σ : Π x : Plane, TangentSpace 𝓘(ℝ, Plane) x) (v : Plane)
    (h : ∀ y, (σ y : Plane) = v) : flatCov.extDerivOneForm (flatCov σ) X Y = 0 := by
  funext x
  have h0 : ∀ Z : Π x : Plane, TangentSpace 𝓘(ℝ, Plane) x,
      flatCov (fun y => flatCov σ y (Z y)) = 0 := fun Z =>
    flatCov_of_const 0 fun y => by rw [flatCov_of_const v h]; rfl
  rw [CovariantDerivative.extDerivOneForm, h0 Y, h0 X, flatCov_of_const v h]
  simp

/-- Degenerate case: on the flat Euclidean plane `ℝ²` with its trivial connection `d` (the
Levi-Civita connection of the standard metric), the Gauss–Bonnet form vanishes, `Ω₁₂ = 0`, for
every orientation.
Original citation: Milnor, Stasheff, Characteristic Classes.
See more: Nicolaescu, Lectures on the Geometry of Manifolds, Proposition 2.2.59.
Catalogue: ht-def-gaussian-curvature. -/
theorem _root_.CovariantDerivative.gaussBonnetForm_euclideanPlane
    (o : ∀ x : Plane, Orientation ℝ (TangentSpace 𝓘(ℝ, Plane) x) (Fin 2)) (x : Plane)
    (v w : TangentSpace 𝓘(ℝ, Plane) x) :
    flatCov.gaussBonnetForm o flatCov_isMetricCompatible flatCov_torsion x v w = 0 := by
  unfold CovariantDerivative.gaussBonnetForm
  rw [flatCov_curvature_of_const _ _ _ _ (extend_apply x _)]
  simp

/-- Degenerate case: the flat Euclidean plane `ℝ²` with its trivial connection `d` has
Gaussian curvature `K = 0`, for every orientation.
Original citation: Milnor, Stasheff, Characteristic Classes.
See more: Nicolaescu, Lectures on the Geometry of Manifolds, Proposition 2.2.59.
Catalogue: ht-def-gaussian-curvature. -/
theorem _root_.CovariantDerivative.gaussianCurvature_euclideanPlane
    (o : ∀ x : Plane, Orientation ℝ (TangentSpace 𝓘(ℝ, Plane) x) (Fin 2)) (x : Plane) :
    flatCov.gaussianCurvature o flatCov_isMetricCompatible flatCov_torsion x = 0 := by
  rw [CovariantDerivative.gaussianCurvature, CovariantDerivative.gaussBonnetForm_euclideanPlane,
    zero_div]

end SecondarySanity

namespace DeRham

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

namespace CodimOneFoliation

omit [FiniteDimensional ℝ E] in
/-- Frobenius integrability `θ ∧ dθ = 0` of the foliation.
Original citation: Milnor, Stasheff, Characteristic Classes.
See more: Hurder–Langevin, Dynamics and the Godbillon-Vey class of C^1 foliations, arXiv:1403.0494,
§3.1 (eq. (12)), Theorem 3.2; Freed, Differential geometry, Definition 5.18.
Catalogue: ht-def-secondary-characteristic-classes-from-differential-forms. -/
theorem form_wedge_extDeriv_form (F : CodimOneFoliation I M) (x : M) :
    ContinuousAlternatingMap.alternatizeUncurryFin
      (((ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1)).symm (F.form.1 x)).smulRight
        (extDerivOn I M 1 F.form x)) = 0 := by
  rw [F.extDeriv_form]
  set θ := (ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1)).symm (F.form.1 x)
  set η := F.connForm.1 x
  have hf : θ.smulRight (ContinuousAlternatingMap.alternatizeUncurryFin (θ.smulRight η)) =
      ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℝ ∘L θ.smulRight (θ.smulRight η) := by
    ext v w
    simp [ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply]
  rw [hf]
  exact ContinuousAlternatingMap.alternatizeUncurryFin_alternatizeUncurryFinCLM_comp_of_symmetric
    fun v w => by ext u; simp [smul_smul, mul_comm]

omit [FiniteDimensional ℝ E] in
/-- Characterisation: `η` is determined by `θ` up to multiples of `θ`: two data with the
same `θ` have `θ ∧ (η - η') = 0`.
Original citation: Milnor, Stasheff, Characteristic Classes.
See more: Hurder–Langevin, Dynamics and the Godbillon-Vey class of C^1 foliations, arXiv:1403.0494,
§3.1 (eq. (12)), Theorem 3.2; Freed, Differential geometry, Definition 5.18.
Catalogue: ht-def-secondary-characteristic-classes-from-differential-forms. -/
theorem wedge_connForm_sub (F F' : CodimOneFoliation I M) (h : F.form = F'.form) (x : M) :
    ContinuousAlternatingMap.alternatizeUncurryFin
      (((ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1)).symm (F.form.1 x)).smulRight
        (F.connForm.1 x - F'.connForm.1 x)) = 0 := by
  have e₁ := congrFun F.extDeriv_form x
  have e₂ := congrFun F'.extDeriv_form x
  rw [h] at e₁
  rw [h, ← sub_eq_zero.mpr (e₁.symm.trans e₂),
    ← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply,
    ← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply,
    ← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply, ← map_sub]
  congr 1
  ext v w
  simp [smul_sub]

omit [FiniteDimensional ℝ E] in
/-- Sanity (agreement): the Godbillon–Vey form in coordinates,
`(η ∧ dη)(v₀, v₁, v₂) = Σᵢ (-1)ⁱ η(vᵢ) dη(v₀, …, v̂ᵢ, …, v₂)`, with the `1`-form `η` (not `θ`).
Original citation: Milnor, Stasheff, Characteristic Classes.
See more: Hurder–Langevin, Dynamics and the Godbillon-Vey class of C^1 foliations, arXiv:1403.0494,
§3.1 (eq. (12)), Theorem 3.2; Freed, Differential geometry, Definition 5.18.
Catalogue: ht-def-secondary-characteristic-classes-from-differential-forms. -/
theorem godbillonVeyForm_apply (F : CodimOneFoliation I M) (x : M) (v : Fin 3 → E) :
    F.godbillonVeyForm x v = ∑ i : Fin 3, (-1) ^ (i : ℕ) * F.connForm.1 x ![v i] *
      extDerivOn I M 1 F.connForm x (Fin.removeNth i v) := by
  have hc (i : Fin 3) : (fun _ : Fin 1 => v i) = ![v i] := by funext j; fin_cases j; rfl
  simp only [godbillonVeyForm, ContinuousAlternatingMap.alternatizeUncurryFin_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousAlternatingMap.ofSubsingleton_symm_apply_apply,
    hc]
  exact Finset.sum_congr rfl fun i _ => by
    rw [zsmul_eq_mul]; push_cast
    simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul, mul_assoc]

omit [FiniteDimensional ℝ E] in
/-- Sanity (degenerate): with `η = 0` (a foliation by a closed form `θ`) the Godbillon–Vey form
vanishes.
Original citation: Milnor, Stasheff, Characteristic Classes.
See more: Hurder–Langevin, Dynamics and the Godbillon-Vey class of C^1 foliations, arXiv:1403.0494,
§3.1 (eq. (12)), Theorem 3.2; Freed, Differential geometry, Definition 5.18.
Catalogue: ht-def-secondary-characteristic-classes-from-differential-forms. -/
theorem godbillonVeyForm_eq_zero (F : CodimOneFoliation I M) (h : F.connForm = 0) :
    F.godbillonVeyForm = 0 := by
  funext x
  ext v
  simp [godbillonVeyForm, h, ContinuousAlternatingMap.alternatizeUncurryFin_apply]

omit [FiniteDimensional ℝ E] in
/-- Degenerate case: with `η = 0` the Godbillon–Vey class is `0`.
Original citation: Milnor, Stasheff, Characteristic Classes.
See more: Hurder–Langevin, Dynamics and the Godbillon-Vey class of C^1 foliations, arXiv:1403.0494,
§3.1 (eq. (12)), Theorem 3.2; Freed, Differential geometry, Definition 5.18.
Catalogue: ht-def-secondary-characteristic-classes-from-differential-forms. -/
theorem godbillonVeyClass_eq_zero (F : CodimOneFoliation I M) (h : F.connForm = 0) :
    F.godbillonVeyClass = 0 := by
  have h₀ := F.godbillonVeyForm_eq_zero h
  unfold godbillonVeyClass
  split_ifs
  · exact Subtype.ext (by simp [h₀])
  · rfl

omit [FiniteDimensional ℝ E] in
/-- Sanity (agreement): the Godbillon–Vey class is the de Rham class of `η ∧ dη` (when closed).
Original citation: Milnor, Stasheff, Characteristic Classes.
See more: Hurder–Langevin, Dynamics and the Godbillon-Vey class of C^1 foliations, arXiv:1403.0494,
§3.1 (eq. (12)), Theorem 3.2; Freed, Differential geometry, Definition 5.18.
Catalogue: ht-def-secondary-characteristic-classes-from-differential-forms. -/
theorem coe_godbillonVeyClass (F : CodimOneFoliation I M)
    (h : F.godbillonVeyForm ∈ closedForms I M 3) :
    (F.godbillonVeyClass : _ ⧸ exactForms I M 3) = (exactForms I M 3).mkQ F.godbillonVeyForm := by
  rw [godbillonVeyClass, dif_pos h]

end CodimOneFoliation

end DeRham

end
end
