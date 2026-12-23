import Canon.AlgebraicTopology.CharacteristicClass.ChernWeil.Universal.Sanity
import Canon.Geometry.Manifold.ChernSimons.Connection.Sanity
import Canon.Geometry.Manifold.ChernSimons.Form
import Canon.Geometry.Manifold.ChernSimons.Form.Widening.FurtherChecks
import Canon.Lemmas.Gauge.ChernWeilClosed
import Canon.Lemmas.Gauge.CurvatureEquivariant
import Canon.Lemmas.Gauge.RescaledPlane
import Mathlib.Analysis.InnerProductSpace.Orientation
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
import Mathlib.Analysis.Quaternion
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Tests of the Chern–Weil and Chern–Simons forms

The tests of `Canon.Geometry.Manifold.ChernSimons.Form`.

* The Chern–Weil form: its values for `p = 1` (`chernWeilForm_one`) and `p = 2`
  (`chernWeilForm_two`), the values `⟨1⟩` and `2 ⟨1, 1⟩` on the plane and on `ℝ⁴`
  (`chernWeilForm_units_test`, `chernWeilForm_fourForm_test`), and, for every connection on
  the trivial bundle of the units of a normed algebra, the descent to the base
  (`chernWeilForm_unitsForm`).
* The Chern–Weil form on manifolds: it is closed in every degree, for every smooth one-form
  (`chernWeilForm_closed`) and for every connection (`chernWeilForm_connection_closed`), by the
  Bianchi identity (`curvatureForm_bianchi`); for a connection on any smooth principal bundle it is
  invariant under the group and vanishes on vertical vectors (`chernWeilForm_connection_smul`,
  `chernWeilForm_connection_vertical`); on a plane whose preferred charts vary from point to point
  it has the values of the plane (`chernWeilForm_rescaledPlane_planeConstForm`,
  `chernWeilForm_rescaledPlane_planeForm`).
* The product of curvatures beneath it: the pairing of the slots
  (`chernWeilProduct_planeForm`) and the bracket `[i, j] = 2k` of the quaternions, with no
  factor one half (`chernWeilProduct_quaternionConstForm`, with the value `-4` in
  `chernWeilProduct_quaternionConstForm_test`).
* The Chern–Simons form of a pair: `α(Θ₀, Θ₁) = ⟨Θ₁ - Θ₀⟩` for `p = 1`, for constant forms
  (`chernSimonsForm_const`), for smooth forms (`chernSimonsForm_one_eq_sub`) and for two
  connections of a smooth principal bundle (`chernSimonsForm_connections_one_eq`), where the form
  is horizontal and invariant (`chernSimonsForm_connections_one_vertical`,
  `chernSimonsForm_connections_one_smul`); on the trivial bundle of the units of a normed algebra
  it is the pullback of a form on the base (`chernSimonsForm_unitsForm_one`).  For `p = 2`, with
  `a = Θ₁ - Θ₀`, it is `⟨a ∧ (Ω₀ + Ω₁)⟩ - ⅙ ⟨a ∧ [a ∧ a]⟩` (`chernSimonsForm_two_eq_sub`,
  `chernSimonsForm_connections_two_eq`); on the trivial bundle of units, from the product
  connection to the connection of a potential `A`, it is the pullback of the three-form
  `⟨A ∧ Ω_A⟩ - ⅙ ⟨A ∧ [A ∧ A]⟩` of the base (`chernSimonsForm_unitsForm_two`), with the value
  `-4` for the quaternions (`chernSimonsForm_unitsForm_two_test`).
* The Chern–Simons form of a connection on a smooth principal bundle: `α(Θ) = ⟨Θ⟩` for `p = 1`
  (`chernSimonsForm_one_eq`), `α(Θ) = ⟨Θ ∧ Ω⟩ - ⅙ ⟨Θ ∧ [Θ ∧ Θ]⟩` for `p = 2`
  (`chernSimonsForm_two_eq`), and the value `2` on the trivial bundle of the nonzero quaternions
  (`chernSimonsForm_quaternion_test`).
* Oriented volumes of Euclidean space and of the circle.
-/

open Bundle MulOpposite Set MeasureTheory
open scoped Manifold ContDiff

noncomputable section

namespace ChernSimonsFormSanity

section Universal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {HX : Type}
  [TopologicalSpace HX] {J : ModelWithCorners ℝ F HX} {X : Type} [TopologicalSpace X]
  [ChartedSpace HX X]
  {𝒜 : AffineSubspace ℝ (∀ x : X, TangentSpace J x →L[ℝ] GroupLieAlgebra I G)}

/-- Characterisation: the universal connection restricts to `Θ` on `{Θ} × X`. -/
theorem universalConnection_zero_fst (Θ : 𝒜) (x : X) (v : TangentSpace J x) :
    LieGroup.universalConnection I J 𝒜 Θ x (0, v) = Θ.1 x v :=
  rfl

/-- Characterisation: the universal connection vanishes on `𝒜 × {x}`. -/
theorem universalConnection_fst_zero (Θ : 𝒜) (x : X) (d : 𝒜.direction) :
    LieGroup.universalConnection I J 𝒜 Θ x (d, 0) = 0 :=
  map_zero (Θ.1 x)

/-- Characterisation: on `Δ¹ × X` the pulled-back universal connection is `(1-s)Θ₀ + sΘ₁` on
`X`-directions and kills `∂ₛ`; it is `Θ₀` at `s = 0`. -/
theorem universalConnectionSegment_apply (Θ₀ Θ₁ : 𝒜) (s τ : ℝ) (x : X) (v : TangentSpace J x) :
    LieGroup.universalConnectionSegment Θ₀ Θ₁ (s, x) ((τ, v) : ℝ × F) =
      (1 - s) • Θ₀.1 x v + s • Θ₁.1 x v := by
  show (AffineMap.lineMap Θ₀.1 Θ₁.1 s : ∀ x : X, TangentSpace J x →L[ℝ] GroupLieAlgebra I G)
    x v = _
  rw [AffineMap.lineMap_apply_module]
  rfl

end Universal

section Forms

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {HX : Type}
  [TopologicalSpace HX] {J : ModelWithCorners ℝ F HX} {X : Type} [TopologicalSpace X]
  [ChartedSpace HX X] [IsManifold J ∞ X]

/-- Pointwise formula: the product underlying the Chern–Weil form is `⟨Ω(v₀, v₁), …⟩`. -/
theorem chernWeilProduct_apply [LieGroup I ∞ G] [FiniteDimensional ℝ E] {p : ℕ}
    (pol : LieGroup.invariantForms I G p)
    (Θ : ∀ x : X, TangentSpace J x →L[ℝ] GroupLieAlgebra I G) (x : X)
    (v : Fin (2 * p) → TangentSpace J x) :
    LieGroup.chernWeilProduct I J pol Θ x v = pol.1 fun i ↦
      LieGroup.curvatureForm I J Θ x (v ⟨2 * i, by omega⟩) (v ⟨2 * i + 1, by omega⟩) := by
  show pol.1 _ = pol.1 _
  congr 1
  funext i
  have h0 : ((Equiv.sigmaEquivProd (Fin p) (Fin 2)).trans (finProdFinEquiv.trans
      (finCongr (Nat.mul_comm p 2)))) ⟨i, 0⟩ = ⟨2 * i, by omega⟩ := by
    ext
    simp only [finProdFinEquiv, Fin.isValue, Equiv.trans_apply, Equiv.sigmaEquivProd_apply,
      Equiv.coe_fn_mk, Fin.coe_ofNat_eq_mod, Nat.zero_mod, zero_add, finCongr_apply, Fin.cast_mk]
  have h1 : ((Equiv.sigmaEquivProd (Fin p) (Fin 2)).trans (finProdFinEquiv.trans
      (finCongr (Nat.mul_comm p 2)))) ⟨i, 1⟩ = ⟨2 * i + 1, by omega⟩ := by
    ext
    simp only [finProdFinEquiv, Fin.isValue, Equiv.trans_apply, Equiv.sigmaEquivProd_apply,
      Equiv.coe_fn_mk, Fin.coe_ofNat_eq_mod, Nat.mod_succ, finCongr_apply, Fin.cast_mk]
    ring
  have hw : (fun j : Fin 2 ↦ v (((Equiv.sigmaEquivProd (Fin p) (Fin 2)).trans
      (finProdFinEquiv.trans (finCongr (Nat.mul_comm p 2)))) ⟨i, j⟩)) =
      ![v ⟨2 * i, by omega⟩, v ⟨2 * i + 1, by omega⟩] := by
    funext j; fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, h0, Nat.succ_eq_add_one, Nat.reduceAdd,
        Matrix.cons_val_zero]
    · simp only [Fin.mk_one, Fin.isValue, h1, Nat.succ_eq_add_one, Nat.reduceAdd,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
  show @id (GroupLieAlgebra I G) (extDerivWithin (LieGroup.formInChart I J Θ x) (range J)
      (extChartAt J x x) (fun j : Fin 2 ↦ v (((Equiv.sigmaEquivProd (Fin p) (Fin 2)).trans
        (finProdFinEquiv.trans (finCongr (Nat.mul_comm p 2)))) ⟨i, j⟩))) +
      ⁅Θ x (v (((Equiv.sigmaEquivProd (Fin p) (Fin 2)).trans
        (finProdFinEquiv.trans (finCongr (Nat.mul_comm p 2)))) ⟨i, 0⟩)),
       Θ x (v (((Equiv.sigmaEquivProd (Fin p) (Fin 2)).trans
        (finProdFinEquiv.trans (finCongr (Nat.mul_comm p 2)))) ⟨i, 1⟩))⁆ = _
  rw [hw, h0, h1]
  rfl

/-- Pointwise formula:
`ω(v) = 2⁻ᵖ Σ_σ sgn σ ⟨Ω(v_σ₀, v_σ₁), …⟩`. -/
theorem chernWeilForm_apply [LieGroup I ∞ G] [FiniteDimensional ℝ E] {p : ℕ}
    (pol : LieGroup.invariantForms I G p)
    (Θ : ∀ x : X, TangentSpace J x →L[ℝ] GroupLieAlgebra I G) (x : X)
    (v : Fin (2 * p) → TangentSpace J x) :
    LieGroup.invariantForms.chernWeilForm I J pol Θ x v =
      (2 ^ p : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin (2 * p)),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * pol.1 fun i ↦
        LieGroup.curvatureForm I J Θ x (v (σ ⟨2 * i, by omega⟩)) (v (σ ⟨2 * i + 1, by omega⟩)) := by
  show ((2 ^ p : ℝ)⁻¹ • MultilinearMap.alternatization (LieGroup.chernWeilProduct I J pol Θ x).1) v
    = _
  rw [AlternatingMap.smul_apply, MultilinearMap.alternatization_apply, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Units.smul_def, zsmul_eq_mul]
  congr 1
  exact chernWeilProduct_apply I pol Θ x fun i ↦ v (σ i)

/-- The bracket of `GroupLieAlgebra` is antisymmetric. -/
theorem bracket_swap (v w : GroupLieAlgebra I G) : ⁅w, v⁆ = -⁅v, w⁆ := by
  simp only [GroupLieAlgebra.bracket_def]
  rw [VectorField.mlieBracket_swap]
  rfl

/-- `⁅0, w⁆ = 0` in `GroupLieAlgebra`. -/
theorem zero_bracket (w : GroupLieAlgebra I G) : ⁅@id (GroupLieAlgebra I G) (0 : E), w⁆ = 0 := by
  have h : mulInvariantVectorField (@id (GroupLieAlgebra I G) (0 : E)) = 0 := by
    funext g; exact map_zero _
  rw [GroupLieAlgebra.bracket_def, h, VectorField.mlieBracket_zero_left]
  rfl

/-- The curvature form is antisymmetric. -/
theorem curvatureForm_swap [LieGroup I ∞ G] (Θ : ∀ x : X, TangentSpace J x →L[ℝ] GroupLieAlgebra I G) (x : X)
    (v w : TangentSpace J x) :
    LieGroup.curvatureForm I J Θ x w v = -LieGroup.curvatureForm I J Θ x v w := by
  set f := extDerivWithin (LieGroup.formInChart I J Θ x) (range J) (extChartAt J x x)
  have hs : (![w, v] : Fin 2 → F) = ![v, w] ∘ Equiv.swap 0 1 := by
    funext i; fin_cases i <;> rfl
  have h1 : f ![w, v] = -f ![v, w] := by
    rw [hs]; exact f.toAlternatingMap.map_swap (v := (![v, w] : Fin 2 → F)) (by decide)
  show @id (GroupLieAlgebra I G) (f ![w, v]) + ⁅Θ x w, Θ x v⁆ =
    -(@id (GroupLieAlgebra I G) (f ![v, w]) + ⁅Θ x v, Θ x w⁆)
  rw [h1, neg_add, bracket_swap]
  rfl

/-- Characterisation (`p = 1`): the Chern–Weil form of degree 2 is `⟨Ω⟩`, with the `1/2!` of the
wedge product cancelling the two terms of the alternation. -/
theorem chernWeilForm_one [LieGroup I ∞ G] [FiniteDimensional ℝ E]
    (pol : LieGroup.invariantForms I G 1)
    (Θ : ∀ x : X, TangentSpace J x →L[ℝ] GroupLieAlgebra I G) (x : X)
    (v : Fin 2 → TangentSpace J x) :
    LieGroup.invariantForms.chernWeilForm I J pol Θ x v =
      pol.1 ![LieGroup.curvatureForm I J Θ x (v 0) (v 1)] := by
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  have hne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by decide
  have h1 : (fun i : Fin 1 ↦ LieGroup.curvatureForm I J Θ x
      (v ((1 : Equiv.Perm (Fin 2)) ⟨2 * i, by omega⟩))
      (v ((1 : Equiv.Perm (Fin 2)) ⟨2 * i + 1, by omega⟩))) =
      ![LieGroup.curvatureForm I J Θ x (v 0) (v 1)] := by
    funext i; fin_cases i; rfl
  have h2 : (fun i : Fin 1 ↦ LieGroup.curvatureForm I J Θ x
      (v (Equiv.swap 0 1 ⟨2 * i, by omega⟩)) (v (Equiv.swap 0 1 ⟨2 * i + 1, by omega⟩))) =
      fun i ↦ (-1 : ℝ) • ![LieGroup.curvatureForm I J Θ x (v 0) (v 1)] i := by
    funext i; fin_cases i
    show LieGroup.curvatureForm I J Θ x (v 1) (v 0) =
      (-1 : ℝ) • LieGroup.curvatureForm I J Θ x (v 0) (v 1)
    rw [curvatureForm_swap, neg_one_smul]
  rw [chernWeilForm_apply]
  rw [huniv, Finset.sum_pair hne, h1, h2, MultilinearMap.map_smul_univ, Equiv.Perm.sign_one,
    Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)]
  simp only [Fin.prod_univ_one, smul_eq_mul, Units.val_one, Units.val_neg, Int.cast_one,
    Int.cast_neg]
  ring

/-- On `ℝ × F` with the product of the self-charts, `id` has derivative `id`. -/
theorem mfderiv_id_prod (z : ℝ × F) :
    mfderiv 𝓘(ℝ, ℝ × F) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F)) (id : ℝ × F → ℝ × F) z =
      ContinuousLinearMap.id ℝ (ℝ × F) := by
  refine HasMFDerivAt.mfderiv ⟨continuousAt_id, ?_⟩
  have h : writtenInExtChartAt 𝓘(ℝ, ℝ × F) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F)) z (id : ℝ × F → ℝ × F) =
      id := by
    funext w
    simp only [writtenInExtChartAt, extChartAt_prod, extChartAt_model_space_eq_id,
      PartialEquiv.refl_prod_refl, PartialEquiv.refl_symm, PartialEquiv.refl_coe,
      Function.comp_apply, id_eq]
  rw [h]
  exact hasFDerivWithinAt_id _ _

/-- On `ℝ × F` the local expression of a 1-form is the form itself. -/
theorem formInChart_prod
    (B : ∀ z : ℝ × F, TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F)) z →L[ℝ] GroupLieAlgebra I G)
    (y : ℝ × F) :
    LieGroup.formInChart I (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F)) B y =
      fun z ↦ ContinuousAlternatingMap.ofSubsingleton ℝ (ℝ × F) E 0 (B z) := by
  funext z
  ext u
  simp only [LieGroup.formInChart, ContinuousAlternatingMap.ofSubsingleton_apply_apply]
  rw [extChartAt_prod, extChartAt_model_space_eq_id, extChartAt_model_space_eq_id,
    PartialEquiv.refl_prod_refl, PartialEquiv.refl_symm, PartialEquiv.refl_coe,
    ModelWithCorners.range_prod, modelWithCornersSelf_coe, modelWithCornersSelf_coe, range_id,
    range_id, univ_prod_univ, mfderivWithin_univ, mfderiv_id_prod]
  rfl

/-- The curvature of `z ↦ C₀ + z.1 • C₁` on `ℝ × F` is
`Ω(u, w) = u.1 C₁ w - w.1 C₁ u + ⁅B u, B w⁆`. -/
theorem curvatureForm_affine [LieGroup I ∞ G] (C₀ C₁ : ℝ × F →L[ℝ] E) (y u w : ℝ × F) :
    LieGroup.curvatureForm (G := G) I (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F)) (fun z : ℝ × F ↦ C₀ + z.1 • C₁) y
      u w = @id (GroupLieAlgebra I G) (u.1 • C₁ w - w.1 • C₁ u) +
        ⁅@id (GroupLieAlgebra I G) ((C₀ + y.1 • C₁) u),
          @id (GroupLieAlgebra I G) ((C₀ + y.1 • C₁) w)⁆ := by
  have hr : range (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F)) = univ := by
    rw [ModelWithCorners.range_prod, modelWithCornersSelf_coe, modelWithCornersSelf_coe,
      range_id, range_id, univ_prod_univ]
  have hc : extChartAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F)) y y = y := by
    rw [extChartAt_prod, extChartAt_model_space_eq_id, extChartAt_model_space_eq_id,
      PartialEquiv.refl_prod_refl]
    rfl
  have hd : DifferentiableAt ℝ (fun z : ℝ × F ↦
      ContinuousAlternatingMap.ofSubsingleton ℝ (ℝ × F) E (0 : Fin 1) (C₀ + z.1 • C₁)) y :=
    (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := ℝ × F) (F := E) (ι := Fin 1)
      (0 : Fin 1)).toContinuousLinearEquiv
      |>.differentiableAt.comp y ((differentiableAt_const C₀).add
        (differentiableAt_fst.smul_const C₁))
  have h0 : fderiv ℝ (fun z : ℝ × F ↦ ContinuousAlternatingMap.ofSubsingleton ℝ (ℝ × F) E
      (0 : Fin 1) (C₀ + z.1 • C₁) (Fin.removeNth 0 ![u, w])) y =
      (ContinuousLinearMap.fst ℝ ℝ F).smulRight (C₁ w) :=
    ((hasFDerivAt_fst.smul_const (C₁ w)).const_add (C₀ w)).fderiv
  have h1 : fderiv ℝ (fun z : ℝ × F ↦ ContinuousAlternatingMap.ofSubsingleton ℝ (ℝ × F) E
      (0 : Fin 1) (C₀ + z.1 • C₁) (Fin.removeNth 1 ![u, w])) y =
      (ContinuousLinearMap.fst ℝ ℝ F).smulRight (C₁ u) :=
    ((hasFDerivAt_fst.smul_const (C₁ u)).const_add (C₀ u)).fderiv
  have hω : LieGroup.formInChart (G := G) I (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F))
      (fun z : ℝ × F ↦ C₀ + z.1 • C₁) y = fun z ↦
        ContinuousAlternatingMap.ofSubsingleton ℝ (ℝ × F) E (0 : Fin 1) (C₀ + z.1 • C₁) :=
    formInChart_prod I _ y
  have hX : extDeriv (fun z : ℝ × F ↦
      ContinuousAlternatingMap.ofSubsingleton ℝ (ℝ × F) E (0 : Fin 1) (C₀ + z.1 • C₁)) y ![u, w] =
      u.1 • C₁ w - w.1 • C₁ u := by
    rw [extDeriv_apply hd, Fin.sum_univ_two]
    simp only [h0, h1]
    simp [sub_eq_add_neg]
  simp only [LieGroup.curvatureForm, hr, hc, extDerivWithin_univ]
  rw [hω, hX]
  rfl

/-- Pointwise formula, for an integrable integrand:
`α(Θ₀, Θ₁)_x(v) = ∫₀¹ ω(Θ_P)_{(s,x)}(∂ₛ, (0, v)) ds`. -/
theorem chernSimonsForm_apply [LieGroup I ∞ G] [FiniteDimensional ℝ E] {k : ℕ}
    {𝒜 : AffineSubspace ℝ (∀ x : X, TangentSpace J x →L[ℝ] GroupLieAlgebra I G)}
    (pol : LieGroup.invariantForms I G (k + 1)) (Θ₀ Θ₁ : 𝒜) (x : X)
    (v : Fin (2 * k + 1) → TangentSpace J x)
    (hi : IntervalIntegrable (fun s : ℝ ↦ (((LieGroup.invariantForms.chernWeilForm I
      (𝓘(ℝ, ℝ).prod J) pol (LieGroup.universalConnectionSegment Θ₀ Θ₁) (s, x)).curryLeft
        ((1, 0) : ℝ × F)).compContinuousLinearMap (ContinuousLinearMap.inr ℝ ℝ F) :
          F [⋀^Fin (2 * k + 1)]→L[ℝ] ℝ)) volume 0 1) :
    LieGroup.chernSimonsForm pol Θ₀ Θ₁ x v = ∫ s in (0 : ℝ)..1,
      LieGroup.invariantForms.chernWeilForm I (𝓘(ℝ, ℝ).prod J) pol
        (LieGroup.universalConnectionSegment Θ₀ Θ₁)
        (s, x) (Fin.cons ((1, 0) : ℝ × F) fun i ↦ ((0 : ℝ), v i)) :=
  ((ContinuousAlternatingMap.apply ℝ F ℝ v).intervalIntegral_comp_comm hi).symm

/-- If the Chern–Weil integrand is independent of `s ∈ [0, 1]` on `(∂ₛ, (0, w))`, then
`α(Θ₀, Θ₁)_x` is that common value. -/
theorem chernSimonsForm_eq_of_forall [LieGroup I ∞ G] [FiniteDimensional ℝ E] {k : ℕ}
    {𝒜 : AffineSubspace ℝ (∀ x : X, TangentSpace J x →L[ℝ] GroupLieAlgebra I G)}
    (pol : LieGroup.invariantForms I G (k + 1)) (Θ₀ Θ₁ : 𝒜) (x : X)
    (a : (Fin (2 * k + 1) → F) → ℝ)
    (h : ∀ s ∈ Set.uIcc (0 : ℝ) 1, ∀ w : Fin (2 * k + 1) → F,
      LieGroup.invariantForms.chernWeilForm I (𝓘(ℝ, ℝ).prod J) pol
        (LieGroup.universalConnectionSegment Θ₀ Θ₁)
        (s, x) (Fin.cons ((1, 0) : ℝ × F) fun i ↦ ((0 : ℝ), w i)) = a w)
    (v : Fin (2 * k + 1) → TangentSpace J x) :
    LieGroup.chernSimonsForm pol Θ₀ Θ₁ x v = a v := by
  set c : ℝ → F [⋀^Fin (2 * k + 1)]→L[ℝ] ℝ := fun s ↦
    ((LieGroup.invariantForms.chernWeilForm I (𝓘(ℝ, ℝ).prod J) pol
      (LieGroup.universalConnectionSegment Θ₀ Θ₁)
      (s, x)).curryLeft ((1, 0) : ℝ × F)).compContinuousLinearMap (ContinuousLinearMap.inr ℝ ℝ F)
  have h0 : (0 : ℝ) ∈ Set.uIcc (0 : ℝ) 1 := Set.left_mem_uIcc
  have hc : Set.EqOn c (fun _ ↦ c 0) (Set.uIcc 0 1) := fun s hs ↦
    ContinuousAlternatingMap.ext fun w ↦ (h s hs w).trans (h 0 h0 w).symm
  show (∫ s in (0 : ℝ)..1, c s) v = a v
  rw [intervalIntegral.integral_congr hc, intervalIntegral.integral_const, sub_zero, one_smul]
  exact h 0 h0 v

/-- Test (`p = 1`, constant forms on a vector space): `α(A₀, A₁) = ⟨A₁ - A₀⟩`, so
`dα = ω(A₁) - ω(A₀)` has the sign of (A.8) and `α(A₀, A₁)` starts at `A₀`. -/
theorem chernSimonsForm_const [LieGroup I ∞ G] [FiniteDimensional ℝ E]
    (pol : LieGroup.invariantForms I G 1) (A₀ A₁ : F →L[ℝ] E) (x v : F) :
    LieGroup.chernSimonsForm (J := 𝓘(ℝ, F)) (𝒜 := ⊤) (k := 0) pol
      ⟨fun _ ↦ A₀, trivial⟩ ⟨fun _ ↦ A₁, trivial⟩ x ![v] =
      pol.1 ![@id (GroupLieAlgebra I G) (A₁ v - A₀ v)] := by
  have hB : (LieGroup.universalConnectionSegment (𝒜 := ⊤) ⟨fun _ ↦ A₀, trivial⟩
      ⟨fun _ ↦ A₁, trivial⟩ : ∀ z : ℝ × F, TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F)) z →L[ℝ]
        GroupLieAlgebra I G) = fun z : ℝ × F ↦
      A₀.comp (ContinuousLinearMap.snd ℝ ℝ F) + z.1 • (A₁ - A₀).comp
        (ContinuousLinearMap.snd ℝ ℝ F) := by
    funext z
    obtain ⟨s, y⟩ := z
    refine ContinuousLinearMap.ext fun u ↦ ?_
    obtain ⟨τ, w⟩ := u
    refine (universalConnectionSegment_apply _ _ s τ y w).trans ?_
    show (1 - s) • A₀ w + s • A₁ w = A₀ w + s • (A₁ w - A₀ w)
    module
  refine chernSimonsForm_eq_of_forall I pol _ _ x
    (fun w ↦ pol.1 ![@id (GroupLieAlgebra I G) (A₁ (w 0) - A₀ (w 0))]) (fun s _ w ↦ ?_) ![v]
  · refine (chernWeilForm_one I pol _ _ _).trans ?_
    rw [hB]
    refine congrArg (fun a ↦ pol.1 ![a]) ((curvatureForm_affine I _ _ (s, x) _ _).trans ?_)
    show @id (GroupLieAlgebra I G) ((1 : ℝ) • (A₁ - A₀) (w 0) - (0 : ℝ) • (A₁ - A₀) 0) +
      ⁅@id (GroupLieAlgebra I G) (A₀ 0 + s • (A₁ - A₀) 0),
        @id (GroupLieAlgebra I G) (A₀ (w 0) + s • (A₁ - A₀) (w 0))⁆ = _
    have hz : (A₀ 0 + s • (A₁ - A₀) 0 : E) = 0 := by simp
    rw [hz, zero_bracket, add_zero]
    show ((1 : ℝ) • (A₁ - A₀) (w 0) - (0 : ℝ) • (A₁ - A₀) 0 : E) = A₁ (w 0) - A₀ (w 0)
    simp

/-- Degenerate: `α(A, A) = 0` (the constant path has no transgression). -/
theorem chernSimonsForm_self [LieGroup I ∞ G] [FiniteDimensional ℝ E]
    (pol : LieGroup.invariantForms I G 1) (A : F →L[ℝ] E) (x v : F) :
    LieGroup.chernSimonsForm (J := 𝓘(ℝ, F)) (𝒜 := ⊤) (k := 0) pol
      ⟨fun _ ↦ A, trivial⟩ ⟨fun _ ↦ A, trivial⟩ x ![v] = 0 := by
  rw [chernSimonsForm_const, sub_self]
  exact pol.1.map_coord_zero 0 rfl

/-- The chart of `ℝ × X` at `y` is `id × φ`, so its inverse is `id × φ⁻¹`. -/
theorem extChartAt_prod_symm (y : ℝ × X) :
    ⇑(extChartAt (𝓘(ℝ, ℝ).prod J) y).symm = Prod.map id (extChartAt J y.2).symm := by
  rw [extChartAt_prod, PartialEquiv.prod_symm, extChartAt_model_space_eq_id,
    PartialEquiv.refl_symm, PartialEquiv.prod_coe, PartialEquiv.refl_coe]
  rfl

/-- The target of the chart of `ℝ × X` at `y` is `ℝ × (target of φ)`. -/
theorem extChartAt_prod_target (y : ℝ × X) :
    (extChartAt (𝓘(ℝ, ℝ).prod J) y).target = univ ×ˢ (extChartAt J y.2).target := by
  rw [extChartAt_prod, PartialEquiv.prod_target, extChartAt_model_space_eq_id,
    PartialEquiv.refl_target]

/-- The chart point of `ℝ × X` at `y = (s, x)` is `(s, φ x)`. -/
theorem extChartAt_prod_self (y : ℝ × X) :
    extChartAt (𝓘(ℝ, ℝ).prod J) y y = (y.1, extChartAt J y.2 y.2) := by
  rw [extChartAt_prod, PartialEquiv.prod_coe, extChartAt_model_space_eq_id]
  rfl

/-- The range of the model of `ℝ × X` is `ℝ × range J`. -/
theorem range_prod_self : range (𝓘(ℝ, ℝ).prod J) = univ ×ˢ range J := by
  rw [ModelWithCorners.range_prod, modelWithCornersSelf_coe, range_id]

/-- The `X`-component of the derivative of the inverse chart of `ℝ × X` is the
derivative of the inverse chart of `X`. -/
theorem mfderivWithin_extChartAt_prod_symm_snd (y : ℝ × X) (z : ℝ × F)
    (hz : z.2 ∈ (extChartAt J y.2).target) (d : ℝ × F) :
    (mfderivWithin 𝓘(ℝ, ℝ × F) (𝓘(ℝ, ℝ).prod J) (extChartAt (𝓘(ℝ, ℝ).prod J) y).symm
      (range (𝓘(ℝ, ℝ).prod J)) z d).2 =
      mfderivWithin 𝓘(ℝ, F) J (extChartAt J y.2).symm (range J) z.2 d.2 := by
  have hz' : z ∈ (extChartAt (𝓘(ℝ, ℝ).prod J) y).target := by
    rw [extChartAt_prod_target]; exact ⟨mem_univ _, hz⟩
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × F) (range (𝓘(ℝ, ℝ).prod J)) z :=
    (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt).2
      ((𝓘(ℝ, ℝ).prod J).uniqueDiffOn _ (extChartAt_target_subset_range y hz'))
  have e : (Prod.snd ∘ (extChartAt (𝓘(ℝ, ℝ).prod J) y).symm) =
      (extChartAt J y.2).symm ∘ Prod.snd := by
    rw [extChartAt_prod_symm]; rfl
  have h1 := mfderiv_comp_mfderivWithin z (g := Prod.snd) mdifferentiableAt_snd
    (mdifferentiableWithinAt_extChartAt_symm hz') hu
  have hsnd : MDifferentiableWithinAt 𝓘(ℝ, ℝ × F) 𝓘(ℝ, F) Prod.snd
      (range (𝓘(ℝ, ℝ).prod J)) z :=
    differentiableWithinAt_snd.mdifferentiableWithinAt
  have h2 := mfderivWithin_comp z (g := (extChartAt J y.2).symm) (u := range J)
    (mdifferentiableWithinAt_extChartAt_symm hz) hsnd
    (fun w hw ↦ by rw [range_prod_self] at hw; exact hw.2) hu
  rw [e, h2, mfderiv_snd] at h1
  have h3 : mfderivWithin 𝓘(ℝ, ℝ × F) 𝓘(ℝ, F) Prod.snd (range (𝓘(ℝ, ℝ).prod J)) z =
      ContinuousLinearMap.snd ℝ ℝ F := by
    rw [mfderivWithin_eq_fderivWithin]
    exact fderivWithin_snd ((uniqueMDiffWithinAt_iff_uniqueDiffWithinAt).1 hu)
  rw [h3] at h1
  exact (DFunLike.congr_fun h1 d).symm

/-- The segment form at `q = (s, x)` on `u = (τ, v)` is `(1-s)Θ₀ v + sΘ₁ v`. -/
theorem universalConnectionSegment_apply'
    {𝒜 : AffineSubspace ℝ (∀ x : X, TangentSpace J x →L[ℝ] GroupLieAlgebra I G)}
    (Θ₀ Θ₁ : 𝒜) (q : ℝ × X) (u : ℝ × F) :
    LieGroup.universalConnectionSegment Θ₀ Θ₁ q u =
      (1 - q.1) • Θ₀.1 q.2 u.2 + q.1 • Θ₁.1 q.2 u.2 := by
  show (AffineMap.lineMap Θ₀.1 Θ₁.1 q.1 : ∀ x : X, TangentSpace J x →L[ℝ] GroupLieAlgebra I G)
    q.2 u.2 = _
  rw [AffineMap.lineMap_apply_module]
  rfl

/-- On a manifold `X`, the curvature of the segment form on `(∂ₛ, (0, w))` at `(s, x)` is
`Θ₁ w - Θ₀ w`, when its chart expression is differentiable there. -/
theorem curvatureForm_segment [LieGroup I ∞ G]
    {𝒜 : AffineSubspace ℝ (∀ x : X, TangentSpace J x →L[ℝ] GroupLieAlgebra I G)}
    (Θ₀ Θ₁ : 𝒜) (s : ℝ) (x : X)
    (hd : DifferentiableWithinAt ℝ (LieGroup.formInChart I (𝓘(ℝ, ℝ).prod J)
      (LieGroup.universalConnectionSegment Θ₀ Θ₁) (s, x)) (range (𝓘(ℝ, ℝ).prod J))
      (extChartAt (𝓘(ℝ, ℝ).prod J) (s, x) (s, x)))
    (w : F) :
    LieGroup.curvatureForm I (𝓘(ℝ, ℝ).prod J) (LieGroup.universalConnectionSegment Θ₀ Θ₁) (s, x)
      ((1, 0) : ℝ × F) ((0, w) : ℝ × F) = Θ₁.1 x w - Θ₀.1 x w := by
  set y : ℝ × X := (s, x)
  set σ := extChartAt (𝓘(ℝ, ℝ).prod J) y
  set χ := extChartAt J x
  have hAc (z : ℝ × F) (m : Fin 1 → ℝ × F) : LieGroup.formInChart I (𝓘(ℝ, ℝ).prod J)
      (LieGroup.universalConnectionSegment Θ₀ Θ₁) y z m =
      (1 - (σ.symm z).1) • Θ₀.1 (σ.symm z).2 (mfderivWithin 𝓘(ℝ, ℝ × F) (𝓘(ℝ, ℝ).prod J)
        σ.symm (range (𝓘(ℝ, ℝ).prod J)) z (m 0)).2 +
      (σ.symm z).1 • Θ₁.1 (σ.symm z).2 (mfderivWithin 𝓘(ℝ, ℝ × F) (𝓘(ℝ, ℝ).prod J)
        σ.symm (range (𝓘(ℝ, ℝ).prod J)) z (m 0)).2 :=
    universalConnectionSegment_apply' I Θ₀ Θ₁ _ _
  have hc : σ y = (s, χ x) := extChartAt_prod_self y
  have hcR : χ x ∈ range J := extChartAt_target_subset_range x (mem_extChartAt_target x)
  have hu : UniqueDiffWithinAt ℝ (range (𝓘(ℝ, ℝ).prod J)) (σ y) :=
    (𝓘(ℝ, ℝ).prod J).uniqueDiffOn _
      (extChartAt_target_subset_range y (mem_extChartAt_target y))
  have h0 (z : ℝ × F) (hz : z ∈ σ.target) : LieGroup.formInChart I (𝓘(ℝ, ℝ).prod J)
      (LieGroup.universalConnectionSegment Θ₀ Θ₁) y z ![((1, 0) : ℝ × F)] = 0 := by
    rw [extChartAt_prod_target] at hz
    rw [hAc, Matrix.cons_val_zero, mfderivWithin_extChartAt_prod_symm_snd y z hz.2]
    have e0 : mfderivWithin 𝓘(ℝ, F) J (extChartAt J y.2).symm (range J) z.2 (0 : F) = 0 :=
      ContinuousLinearMap.map_zero _
    show (1 - _) • Θ₀.1 _ (mfderivWithin 𝓘(ℝ, F) J (extChartAt J y.2).symm (range J) z.2
      (0 : F)) + _ • Θ₁.1 _ (mfderivWithin 𝓘(ℝ, F) J (extChartAt J y.2).symm (range J) z.2
        (0 : F)) = 0
    rw [e0, (Θ₀.1 _).map_zero, (Θ₁.1 _).map_zero, smul_zero, smul_zero, add_zero]
  have h1 : fderivWithin ℝ (fun z ↦ LieGroup.formInChart I (𝓘(ℝ, ℝ).prod J)
      (LieGroup.universalConnectionSegment Θ₀ Θ₁) y z ![((1, 0) : ℝ × F)])
      (range (𝓘(ℝ, ℝ).prod J)) (σ y) = 0 := by
    have hev : (fun z ↦ LieGroup.formInChart I (𝓘(ℝ, ℝ).prod J)
        (LieGroup.universalConnectionSegment Θ₀ Θ₁) y z ![((1, 0) : ℝ × F)]) =ᶠ[nhdsWithin (σ y)
          (range (𝓘(ℝ, ℝ).prod J))] fun _ ↦ 0 := by
      filter_upwards [extChartAt_target_mem_nhdsWithin (I := 𝓘(ℝ, ℝ).prod J) y] with z hz
      exact h0 z hz
    rw [hev.fderivWithin_eq (h0 _ (mem_extChartAt_target y))]
    exact fderivWithin_const_apply _
  have h2 : fderivWithin ℝ (fun z ↦ LieGroup.formInChart I (𝓘(ℝ, ℝ).prod J)
      (LieGroup.universalConnectionSegment Θ₀ Θ₁) y z ![((0, w) : ℝ × F)])
      (range (𝓘(ℝ, ℝ).prod J)) (σ y) ((1, 0) : ℝ × F) =
        @id E (Θ₁.1 x w - Θ₀.1 x w) := by
    have hf := (hd.continuousAlternatingMap_apply_const ![((0, w) : ℝ × F)]).hasFDerivWithinAt
    have hg : HasDerivAt (fun r : ℝ ↦ ((s + r, χ x) : ℝ × F)) ((1 : ℝ), (0 : F)) 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_add s).prodMk (hasDerivAt_const _ _)
    have hmaps : MapsTo (fun r : ℝ ↦ ((s + r, χ x) : ℝ × F)) univ (range (𝓘(ℝ, ℝ).prod J)) :=
      fun r _ ↦ by rw [range_prod_self]; exact ⟨mem_univ _, hcR⟩
    have hcomp := hf.comp_hasDerivWithinAt_of_eq (x := 0) hg.hasDerivWithinAt hmaps
      (by rw [hc, add_zero])
    have hline : ((fun z ↦ LieGroup.formInChart I (𝓘(ℝ, ℝ).prod J)
        (LieGroup.universalConnectionSegment Θ₀ Θ₁) y z ![((0, w) : ℝ × F)]) ∘
          fun r : ℝ ↦ ((s + r, χ x) : ℝ × F)) =
        fun r ↦ (1 - (s + r)) • @id E (Θ₀.1 x w) + (s + r) • @id E (Θ₁.1 x w) := by
      funext r
      have hpt : σ.symm ((s + r, χ x) : ℝ × F) = (s + r, x) := by
        rw [extChartAt_prod_symm]
        exact Prod.ext rfl (extChartAt_to_inv x)
      have hvec : (mfderivWithin 𝓘(ℝ, ℝ × F) (𝓘(ℝ, ℝ).prod J) σ.symm (range (𝓘(ℝ, ℝ).prod J))
          ((s + r, χ x) : ℝ × F) ((0, w) : ℝ × F)).2 = w := by
        rw [mfderivWithin_extChartAt_prod_symm_snd y _ (mem_extChartAt_target x)]
        exact DFunLike.congr_fun (mfderivWithin_range_extChartAt_symm (I := J) (x := x)) w
      rw [Function.comp_apply, hAc, Matrix.cons_val_zero, hvec, hpt]
      rfl
    rw [hline] at hcomp
    have hlin : HasDerivAt (fun r : ℝ ↦ (1 - (s + r)) • @id E (Θ₀.1 x w) +
        (s + r) • @id E (Θ₁.1 x w)) ((-1 : ℝ) • @id E (Θ₀.1 x w) + (1 : ℝ) • @id E (Θ₁.1 x w))
        0 :=
      ((((hasDerivAt_id (0 : ℝ)).const_add s).const_sub 1).smul_const _).add
        (((hasDerivAt_id (0 : ℝ)).const_add s).smul_const _)
    rw [(hasDerivWithinAt_univ.1 hcomp).unique hlin, neg_one_smul, one_smul, neg_add_eq_sub]
    rfl
  have hB : LieGroup.universalConnectionSegment Θ₀ Θ₁ y ((1, 0) : ℝ × F) =
      @id (GroupLieAlgebra I G) (0 : E) := by
    rw [universalConnectionSegment_apply']
    show (1 - s) • Θ₀.1 x (0 : TangentSpace J x) + s • Θ₁.1 x (0 : TangentSpace J x) = 0
    rw [(Θ₀.1 x).map_zero, (Θ₁.1 x).map_zero, smul_zero, smul_zero, add_zero]
  have hr0 : Fin.removeNth 0 ![((1, 0) : ℝ × F), ((0, w) : ℝ × F)] = ![((0, w) : ℝ × F)] := by
    funext i; fin_cases i; rfl
  have hr1 : Fin.removeNth 1 ![((1, 0) : ℝ × F), ((0, w) : ℝ × F)] = ![((1, 0) : ℝ × F)] := by
    funext i; fin_cases i; rfl
  show @id (GroupLieAlgebra I G) (extDerivWithin (LieGroup.formInChart I (𝓘(ℝ, ℝ).prod J)
      (LieGroup.universalConnectionSegment Θ₀ Θ₁) y) (range (𝓘(ℝ, ℝ).prod J)) (σ y)
        ![((1, 0) : ℝ × F), ((0, w) : ℝ × F)]) +
      ⁅LieGroup.universalConnectionSegment Θ₀ Θ₁ y ((1, 0) : ℝ × F),
        LieGroup.universalConnectionSegment Θ₀ Θ₁ y ((0, w) : ℝ × F)⁆ = _
  rw [hB, zero_bracket, add_zero, extDerivWithin_apply hd hu, Fin.sum_univ_two, hr0, hr1, h1]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, Matrix.cons_val_zero,
    zero_apply, smul_zero, add_zero]
  exact h2

end Forms

section Bundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type}
  [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H') {M : Type} [TopologicalSpace M]
  {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} [ChartedSpace HM M] [IsManifold IM ∞ M]
  (P : PrincipalBundle.{0} G M) [ChartedSpace H' P.E] [IsManifold I' ∞ P.E]

omit [IsManifold I' ∞ P.E] in
/-- Left translations are differentiable. -/
theorem mdiffAt_mul_left (a b : G) : MDifferentiableAt I I (a * ·) b :=
  (contMDiff_mul_left (n := ∞)).mdifferentiableAt (by simp)

omit [LieGroup I ∞ G] [IsManifold I' ∞ P.E] in
/-- Characterisation: `Δ^*Θ_Δ = 0`. -/
theorem diagonalConnection_diagonal (p : P.E) (v : TangentSpace I' p) :
    P.diagonalConnection I I' (p, 1) ((v, 0) : E' × E) = 0 :=
  map_zero (mfderiv I I (fun h : G ↦ (1 : G)⁻¹ * h) 1 : E →L[ℝ] E)

omit [IsManifold I' ∞ P.E] in
/-- Characterisation: `Θ_Δ` is vertical, `Θ_Δ(d(a ↦ q·a)_1 ξ) = ξ` (the left Maurer–Cartan form,
not the right one). -/
theorem diagonalConnection_vertical (q : P.E × G) (ξ : GroupLieAlgebra I G) :
    P.diagonalConnection I I' q ((0, mfderiv I I (q.2 * ·) 1 ξ) : E' × E) = ξ := by
  show mfderiv I I (q.2⁻¹ * ·) q.2 (mfderiv I I (q.2 * ·) 1 ξ) = ξ
  rw [← mfderiv_comp_apply_of_eq 1 (mdiffAt_mul_left I q.2⁻¹ q.2) (mdiffAt_mul_left I q.2 1)
    (by simp) ξ]
  have e : ((q.2⁻¹ * ·) ∘ (q.2 * ·) : G → G) = id := by funext b; simp
  rw [e, mfderiv_id]
  rfl

variable {I I' P}

omit [LieGroup I ∞ G] in
/-- Characterisation: `Δ^*π^*Θ = Θ`. -/
theorem pullbackConnection_diagonal
    (hP : P.IsSmooth IM I I')
    (Θ : ∀ p : P.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra I G) (p : P.E)
    (v : TangentSpace I' p) :
    PrincipalBundle.pullbackConnection Θ (p, 1) ((v, 0) : E' × E) = Θ p v := by
  have hv : ((v, 0) : E' × E) = mfderiv I' (I'.prod I) (fun x : P.E ↦ (x, (1 : G))) p v := by
    rw [mfderiv_prod_left]; rfl
  have e : ((fun q : P.E × G ↦ op q.2 • q.1) ∘ fun x : P.E ↦ (x, (1 : G))) = id := by
    funext x; simp
  have hf : MDifferentiableAt I' (I'.prod I) (fun x : P.E ↦ (x, (1 : G))) p :=
    mdifferentiableAt_id.prodMk mdifferentiableAt_const
  show Θ (op (1 : G) • p) (mfderiv (I'.prod I) I' (fun q : P.E × G ↦ op q.2 • q.1) (p, 1)
    ((v, 0) : E' × E)) = Θ p v
  rw [hv, ← mfderiv_comp_apply_of_eq p (hP.contMDiff_smul.mdifferentiableAt (x := (p, 1)) (by simp))
    hf rfl v, e, mfderiv_id]
  exact (fun p' (hp : p' = p) ↦ by subst hp; rfl : ∀ p' : P.E, p' = p → Θ p' v = Θ p v) _
    (one_smul _ p)

/-- Characterisation: `π^*Θ` of a connection is vertical on `π^*P ≅ P × G`, i.e. the pullback is
along `(p, g) ↦ p·g` and not along the first projection. -/
theorem pullbackConnection_vertical
    {hP : P.IsSmooth IM I I'}
    (Θ : P.connections I I' hP) (q : P.E × G) (ξ : GroupLieAlgebra I G) :
    PrincipalBundle.pullbackConnection Θ.1 q ((0, mfderiv I I (q.2 * ·) 1 ξ) : E' × E) = ξ := by
  obtain ⟨p, g⟩ := q
  have hf : MDifferentiableAt I (I'.prod I) (fun b : G ↦ (p, g * b)) 1 :=
    mdifferentiableAt_const.prodMk (mdiffAt_mul_left I g 1)
  have hv : ((0, mfderiv I I (g * ·) 1 ξ) : E' × E) =
      mfderiv I (I'.prod I) (fun b : G ↦ (p, g * b)) 1 ξ := by
    rw [mfderiv_prodMk mdifferentiableAt_const (mdiffAt_mul_left I g 1), mfderiv_const]; rfl
  have e : ((fun q : P.E × G ↦ op q.2 • q.1) ∘ fun b : G ↦ (p, g * b)) =
      fun b ↦ op b • (op g • p) := by
    funext b; simp [mul_smul]
  show Θ.1 (op g • p) (mfderiv (I'.prod I) I' (fun q : P.E × G ↦ op q.2 • q.1) (p, g)
    ((0, mfderiv I I (g * ·) 1 ξ) : E' × E)) = ξ
  rw [hv, ← mfderiv_comp_apply_of_eq 1
    (hP.contMDiff_smul.mdifferentiableAt (x := (p, g)) (by simp)) hf
    (by simp) ξ, e]
  exact (Θ.2 : P.IsConnection I I' hP Θ.1).vertical (op g • p) ξ

variable (I I' P)

/-- Pointwise formula: `α(Θ)_p(v) = α(Θ_Δ, π^*Θ)_{(p,1)}((v, 0))`, the basic form on
`π^*P ≅ P × G` read through `Δ(p) = (p, 1)`. -/
theorem chernSimonsForm_apply' [FiniteDimensional ℝ E]
    {hP : P.IsSmooth IM I I'} {k : ℕ}
    (pol : LieGroup.invariantForms I G (k + 1)) (Θ : P.connections I I' hP) (p : P.E)
    (v : Fin (2 * k + 1) → TangentSpace I' p) :
    P.chernSimonsForm I I' pol Θ p v = LieGroup.chernSimonsForm (𝒜 := ⊤) pol
      ⟨P.diagonalConnection I I', by simp⟩ ⟨PrincipalBundle.pullbackConnection Θ.1, by simp⟩
        (p, 1) fun i ↦ ((v i, 0) : E' × E) :=
  rfl

/-- Test (Example A.10, `p = 1`): `α(Θ) = ⟨Θ⟩` for every connection `Θ` on a smooth principal
bundle, that is `α(Θ)_p(v) = ⟨Θ_p v⟩`. -/
theorem chernSimonsForm_one_eq [FiniteDimensional ℝ E]
    {hP : P.IsSmooth IM I I'}
    (pol : LieGroup.invariantForms I G 1) (Θ : P.connections I I' hP) (p : P.E)
    (v : TangentSpace I' p) :
    P.chernSimonsForm I I' (k := 0) pol Θ p ![v] = pol.1 ![Θ.1 p v] := by
  have hd := ChernSimonsFormFurtherChecks.differentiableWithinAt_formInChart_segment I I' P Θ p
  rw [chernSimonsForm_apply']
  refine (chernSimonsForm_eq_of_forall I pol _ _ (p, 1)
    (fun w : Fin (2 * 0 + 1) → E' × E ↦
      pol.1 ![PrincipalBundle.pullbackConnection Θ.1 (p, 1) (w 0) -
        P.diagonalConnection I I' (p, 1) (w 0)]) (fun s hs w ↦ ?_) _).trans ?_
  · rw [chernWeilForm_one]
    exact congrArg (fun a ↦ pol.1 ![a]) (curvatureForm_segment I _ _ s (p, 1) (hd s hs) (w 0))
  · show pol.1 ![PrincipalBundle.pullbackConnection Θ.1 (p, 1) ((v, 0) : E' × E) -
      P.diagonalConnection I I' (p, 1) ((v, 0) : E' × E)] = _
    rw [pullbackConnection_diagonal hP, diagonalConnection_diagonal, sub_zero]

/-- Degenerate (`p = 1`): `α(Θ)_p(v) = 0` for a vector `v` that is horizontal for `Θ`. -/
theorem chernSimonsForm_one_of_horizontal [FiniteDimensional ℝ E]
    {hP : P.IsSmooth IM I I'}
    (pol : LieGroup.invariantForms I G 1) (Θ : P.connections I I' hP) (p : P.E)
    (v : TangentSpace I' p) (hv : Θ.1 p v = 0) :
    P.chernSimonsForm I I' (k := 0) pol Θ p ![v] = 0 := by
  rw [chernSimonsForm_one_eq I I' P pol Θ p v, hv]
  exact pol.1.map_coord_zero 0 rfl

/-- Characterisation (`p = 1`, the restriction to a fibre): on the vector of the fibre through
`p` generated by an element `ξ` of the Lie algebra, `α(Θ)` is `⟨ξ⟩`, the value of the
Maurer–Cartan form. -/
theorem chernSimonsForm_one_vertical [FiniteDimensional ℝ E]
    {hP : P.IsSmooth IM I I'}
    (pol : LieGroup.invariantForms I G 1) (Θ : P.connections I I' hP) (p : P.E)
    (ξ : GroupLieAlgebra I G) :
    P.chernSimonsForm I I' (k := 0) pol Θ p
      ![mfderiv I I' (fun a : G ↦ op a • p) 1 ξ] = pol.1 ![ξ] :=
  (chernSimonsForm_one_eq I I' P pol Θ p _).trans
    (congrArg (fun a ↦ pol.1 ![a]) ((Θ.2 : P.IsConnection I I' hP Θ.1).vertical p ξ))

end Bundle

section Alternation

variable {M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Permuting the arguments of a multilinear map before alternating it multiplies the
alternation by the sign of the permutation. -/
theorem alternatization_domDomCongr (m : MultilinearMap ℝ (fun _ : ι ↦ M) N)
    (σ : Equiv.Perm ι) (v : ι → M) :
    MultilinearMap.alternatization (m.domDomCongr σ) v =
      Equiv.Perm.sign σ • MultilinearMap.alternatization m v := by
  rw [MultilinearMap.alternatization_apply, MultilinearMap.alternatization_apply,
    Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight σ) _ _ fun ρ ↦ ?_
  have hs : Equiv.Perm.sign σ * Equiv.Perm.sign (ρ * σ) = Equiv.Perm.sign ρ := by
    rw [Equiv.Perm.sign_mul, mul_comm (Equiv.Perm.sign ρ), ← mul_assoc, Int.units_mul_self,
      one_mul]
  rw [Equiv.coe_mulRight, smul_smul, hs]
  rfl

/-- The expression `B(A(a, b), A(c, d)) - B(A(a, c), A(b, d)) + B(A(a, d), A(b, c))`,
for an antisymmetric `A` and a symmetric `B` that is odd in its first argument, vanishes when
two of the four arguments are equal. -/
theorem pairing_eq_zero {V L : Type*} [AddCommGroup L] [Module ℝ L] (A : V → V → L)
    (B : L → L → ℝ) (hA : ∀ a b, A a b = -A b a) (hB : ∀ x y, B x y = B y x)
    (hneg : ∀ x y, B (-x) y = -B x y) (a b c d : V)
    (h : a = b ∨ a = c ∨ a = d ∨ b = c ∨ b = d ∨ c = d) :
    B (A a b) (A c d) - B (A a c) (A b d) + B (A a d) (A b c) = 0 := by
  have hA0 (a : V) : A a a = 0 := by
    have h2 : (2 : ℝ) • A a a = 0 := by
      rw [two_smul]
      nth_rw 1 [hA a a]
      exact neg_add_cancel _
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
  have hB0 (y : L) : B 0 y = 0 := by
    have h0 := hneg 0 y
    rw [neg_zero] at h0
    linarith
  have hB0' (x : L) : B x 0 = 0 := by rw [hB, hB0]
  have hneg' (x y : L) : B x (-y) = -B x y := by rw [hB, hneg, hB]
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [hA0, hB0, hB (A a d) (A a c)]; ring
  · rw [hA0, hB0, hA b a, hneg', hB (A a d) (A a b)]; ring
  · rw [hA0, hB0, hA c a, hneg', hA b a, hneg', hB (A a c) (A a b)]; ring
  · rw [hA0, hB0']; ring
  · rw [hA0, hB0', hA b c, hneg']; ring
  · rw [hA0, hB0']; ring

/-- The alternation of a four-linear form of the shape `B(A(w₀, w₁), A(w₂, w₃))`, with `A`
antisymmetric and `B` symmetric and odd, is eight times
`B(A(v₀, v₁), A(v₂, v₃)) - B(A(v₀, v₂), A(v₁, v₃)) + B(A(v₀, v₃), A(v₁, v₂))`: the twenty-four
permutations fall into three classes of eight equal terms. -/
theorem alternatization_pairing {V L : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup L]
    [Module ℝ L] (m : MultilinearMap ℝ (fun _ : Fin 4 ↦ V) ℝ) (A : V → V → L) (B : L → L → ℝ)
    (hA : ∀ a b, A a b = -A b a) (hB : ∀ x y, B x y = B y x) (hneg : ∀ x y, B (-x) y = -B x y)
    (hm : ∀ w : Fin 4 → V, m w = B (A (w 0) (w 1)) (A (w 2) (w 3))) (v : Fin 4 → V) :
    MultilinearMap.alternatization m v =
      8 * (B (A (v 0) (v 1)) (A (v 2) (v 3)) - B (A (v 0) (v 2)) (A (v 1) (v 3)) +
        B (A (v 0) (v 3)) (A (v 1) (v 2))) := by
  set τ₁ : Equiv.Perm (Fin 4) := Equiv.swap 1 2 with hτ₁
  set τ₂ : Equiv.Perm (Fin 4) := Equiv.swap 1 2 * Equiv.swap 1 3 with hτ₂
  set W : MultilinearMap ℝ (fun _ : Fin 4 ↦ V) ℝ := m - m.domDomCongr τ₁ + m.domDomCongr τ₂
    with hWdef
  have e₁ : τ₁ 0 = 0 ∧ τ₁ 1 = 2 ∧ τ₁ 2 = 1 ∧ τ₁ 3 = 3 := by decide
  have e₂ : τ₂ 0 = 0 ∧ τ₂ 1 = 3 ∧ τ₂ 2 = 1 ∧ τ₂ 3 = 2 := by decide
  have hW (w : Fin 4 → V) : W w = B (A (w 0) (w 1)) (A (w 2) (w 3)) -
      B (A (w 0) (w 2)) (A (w 1) (w 3)) + B (A (w 0) (w 3)) (A (w 1) (w 2)) := by
    rw [hWdef, add_apply, sub_apply,
      MultilinearMap.domDomCongr_apply, MultilinearMap.domDomCongr_apply, hm, hm, hm, e₁.1,
      e₁.2.1, e₁.2.2.1, e₁.2.2.2, e₂.1, e₂.2.1, e₂.2.2.1, e₂.2.2.2]
  let Wa : V [⋀^Fin 4]→ₗ[ℝ] ℝ :=
    { W with
      map_eq_zero_of_eq' := fun w i j hw hij ↦ by
        show W w = 0
        rw [hW]
        refine pairing_eq_zero A B hA hB hneg _ _ _ _ ?_
        fin_cases i <;> fin_cases j <;>
          first
          | exact absurd rfl hij
          | exact Or.inl hw
          | exact Or.inl hw.symm
          | exact Or.inr (Or.inl hw)
          | exact Or.inr (Or.inl hw.symm)
          | exact Or.inr (Or.inr (Or.inl hw))
          | exact Or.inr (Or.inr (Or.inl hw.symm))
          | exact Or.inr (Or.inr (Or.inr (Or.inl hw)))
          | exact Or.inr (Or.inr (Or.inr (Or.inl hw.symm)))
          | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hw))))
          | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hw.symm))))
          | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hw))))
          | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hw.symm)))) }
  have h1 : MultilinearMap.alternatization W v = 3 * MultilinearMap.alternatization m v := by
    have hs₁ : Equiv.Perm.sign τ₁ = -1 := by decide
    have hs₂ : Equiv.Perm.sign τ₂ = 1 := by decide
    rw [hWdef, map_add, map_sub, AlternatingMap.add_apply, AlternatingMap.sub_apply,
      alternatization_domDomCongr, alternatization_domDomCongr, hs₁, hs₂]
    simp only [Units.neg_smul, one_smul]
    ring
  have h2 : MultilinearMap.alternatization W v = 24 * W v := by
    have h := congrArg (fun a : V [⋀^Fin 4]→ₗ[ℝ] ℝ ↦ a v) (AlternatingMap.coe_alternatization Wa)
    simp only [Fintype.card_fin, AlternatingMap.smul_apply] at h
    refine h.trans ?_
    show (Nat.factorial 4) • W v = 24 * W v
    norm_num [Nat.factorial]
  rw [hW] at h2
  linarith

end Alternation

section DegreeTwo

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {HX : Type}
  [TopologicalSpace HX] {J : ModelWithCorners ℝ F HX} {X : Type} [TopologicalSpace X]
  [ChartedSpace HX X] [IsManifold J ∞ X]

/-- A symmetric invariant bilinear form is symmetric. -/
theorem invariantForm_two_comm [LieGroup I ∞ G] (pol : LieGroup.invariantForms I G 2)
    (a b : GroupLieAlgebra I G) : pol.1 ![a, b] = pol.1 ![b, a] := by
  have h := pol.2.1 (Equiv.swap 0 1) ![b, a]
  have e : (![b, a] ∘ Equiv.swap (0 : Fin 2) 1) = ![a, b] := by
    funext i; fin_cases i <;> rfl
  rw [e] at h
  exact h

/-- A bilinear form is odd in its first argument. -/
theorem invariantForm_two_neg [LieGroup I ∞ G] (pol : LieGroup.invariantForms I G 2)
    (a b : GroupLieAlgebra I G) : pol.1 ![-a, b] = -pol.1 ![a, b] := by
  have h := pol.1.map_update_neg ![a, b] 0 a
  have e1 : Function.update ![a, b] 0 (-a) = ![-a, b] := by
    funext i; fin_cases i <;> rfl
  have e2 : Function.update ![a, b] 0 a = ![a, b] := by
    funext i; fin_cases i <;> rfl
  rw [e1, e2] at h
  exact h

/-- A bilinear form is linear in its second argument. -/
theorem invariantForm_two_add_smul [LieGroup I ∞ G] (pol : LieGroup.invariantForms I G 2)
    (a b c : GroupLieAlgebra I G) (r t : ℝ) :
    pol.1 ![a, r • b + t • c] = r * pol.1 ![a, b] + t * pol.1 ![a, c] := by
  have e (y : GroupLieAlgebra I G) : Function.update ![a, b] 1 y = ![a, y] := by
    funext i; fin_cases i <;> rfl
  have h1 := pol.1.map_update_add ![a, b] 1 (r • b) (t • c)
  have h2 := pol.1.map_update_smul ![a, b] 1 r b
  have h3 := pol.1.map_update_smul ![a, b] 1 t c
  rw [e, e, e] at h1
  rw [e, e] at h2 h3
  rw [h1, h2, h3, smul_eq_mul, smul_eq_mul]

/-- `∫₀¹ 2 (s x + (s² - s) y) ds = x - y / 3`. -/
theorem integral_two_mul_add (x y : ℝ) :
    ∫ s in (0 : ℝ)..1, 2 * (s * x + (s ^ 2 - s) * y) = x - 1 / 3 * y := by
  have h (s : ℝ) : HasDerivAt (fun s : ℝ ↦ x * s ^ 2 + y * (2 * s ^ 3 / 3 - s ^ 2))
      (2 * (s * x + (s ^ 2 - s) * y)) s := by
    have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * s) s := by
      simpa using hasDerivAt_pow 2 s
    have h3 : HasDerivAt (fun s : ℝ ↦ s ^ 3) (3 * s ^ 2) s := by
      simpa using hasDerivAt_pow 3 s
    have key : HasDerivAt (fun s : ℝ ↦ x * s ^ 2 + y * (2 * s ^ 3 / 3 - s ^ 2))
        (x * (2 * s) + y * (2 * (3 * s ^ 2) / 3 - 2 * s)) s :=
      (h2.const_mul x).add ((((h3.const_mul 2).div_const 3).sub h2).const_mul y)
    exact key.congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ h s)
    (Continuous.intervalIntegrable (by fun_prop) 0 1)]
  ring

/-- On four vectors the product of curvatures is `⟨Ω(v₀, v₁), Ω(v₂, v₃)⟩`. -/
theorem chernWeilProduct_two_apply [LieGroup I ∞ G] [FiniteDimensional ℝ E]
    (pol : LieGroup.invariantForms I G 2)
    (Θ : ∀ x : X, TangentSpace J x →L[ℝ] GroupLieAlgebra I G) (x : X)
    (v : Fin 4 → TangentSpace J x) :
    LieGroup.chernWeilProduct I J pol Θ x v =
      pol.1 ![LieGroup.curvatureForm I J Θ x (v 0) (v 1),
        LieGroup.curvatureForm I J Θ x (v 2) (v 3)] := by
  refine (chernWeilProduct_apply I pol Θ x v).trans (congrArg pol.1 ?_)
  funext i
  fin_cases i <;> rfl

/-- Characterisation (`p = 2`): the Chern–Weil form of degree 4 is
`⟨Ω ∧ Ω⟩(v₀, v₁, v₂, v₃) = 2 (⟨Ω(v₀, v₁), Ω(v₂, v₃)⟩ - ⟨Ω(v₀, v₂), Ω(v₁, v₃)⟩ +
⟨Ω(v₀, v₃), Ω(v₁, v₂)⟩)`, the wedge square of the curvature two-form. -/
theorem chernWeilForm_two [LieGroup I ∞ G] [FiniteDimensional ℝ E]
    (pol : LieGroup.invariantForms I G 2)
    (Θ : ∀ x : X, TangentSpace J x →L[ℝ] GroupLieAlgebra I G) (x : X)
    (v : Fin 4 → TangentSpace J x) :
    LieGroup.invariantForms.chernWeilForm I J pol Θ x v =
      2 * (pol.1 ![LieGroup.curvatureForm I J Θ x (v 0) (v 1),
          LieGroup.curvatureForm I J Θ x (v 2) (v 3)] -
        pol.1 ![LieGroup.curvatureForm I J Θ x (v 0) (v 2),
          LieGroup.curvatureForm I J Θ x (v 1) (v 3)] +
        pol.1 ![LieGroup.curvatureForm I J Θ x (v 0) (v 3),
          LieGroup.curvatureForm I J Θ x (v 1) (v 2)]) := by
  have h := alternatization_pairing (V := TangentSpace J x) (L := GroupLieAlgebra I G)
    (LieGroup.chernWeilProduct I J pol Θ x).1 (LieGroup.curvatureForm I J Θ x)
    (fun a b ↦ pol.1 ![a, b]) (fun a b ↦ curvatureForm_swap I Θ x b a)
    (invariantForm_two_comm I pol) (invariantForm_two_neg I pol)
    (chernWeilProduct_two_apply I pol Θ x) v
  show ((2 ^ 2 : ℝ)⁻¹ • MultilinearMap.alternatization (LieGroup.chernWeilProduct I J pol Θ x).1)
    v = _
  rw [AlternatingMap.smul_apply, h, smul_eq_mul]
  ring

/-- On a manifold `X`, the curvature of the segment form at `(s, x)` on two vectors
`(0, v)` and `(0, w)` tangent to `X` is the curvature of the form `(1 - s) Θ₀ + s Θ₁` of the
slice `{s} × X`, when the chart expression of the segment form is differentiable there. -/
theorem curvatureForm_segment_slice [LieGroup I ∞ G]
    {𝒜 : AffineSubspace ℝ (∀ x : X, TangentSpace J x →L[ℝ] GroupLieAlgebra I G)}
    (Θ₀ Θ₁ : 𝒜) (s : ℝ) (x : X)
    (hd : DifferentiableWithinAt ℝ (LieGroup.formInChart I (𝓘(ℝ, ℝ).prod J)
      (LieGroup.universalConnectionSegment Θ₀ Θ₁) (s, x)) (range (𝓘(ℝ, ℝ).prod J))
      (extChartAt (𝓘(ℝ, ℝ).prod J) (s, x) (s, x)))
    (v w : F) :
    LieGroup.curvatureForm I (𝓘(ℝ, ℝ).prod J) (LieGroup.universalConnectionSegment Θ₀ Θ₁) (s, x)
      ((0, v) : ℝ × F) ((0, w) : ℝ × F) =
      LieGroup.curvatureForm I J ((1 - s) • Θ₀.1 + s • Θ₁.1) x v w := by
  have : IsManifold J 1 X := IsManifold.of_le (n := ∞) (by simp)
  have hφ : ContMDiff J (𝓘(ℝ, ℝ).prod J) 2 (fun p : X ↦ ((s, p) : ℝ × X)) :=
    contMDiff_const.prodMk contMDiff_id
  have hm (p : X) (u : F) :
      mfderiv J (𝓘(ℝ, ℝ).prod J) (fun p : X ↦ ((s, p) : ℝ × X)) p u = ((0, u) : ℝ × F) := by
    rw [mfderiv_prod_right]
    rfl
  have hfun : (fun p : X ↦ LieGroup.universalConnectionSegment Θ₀ Θ₁ (s, p) ∘L
      mfderiv J (𝓘(ℝ, ℝ).prod J) (fun p : X ↦ ((s, p) : ℝ × X)) p) =
      (1 - s) • Θ₀.1 + s • Θ₁.1 := by
    funext p
    refine ContinuousLinearMap.ext fun u ↦ ?_
    show LieGroup.universalConnectionSegment Θ₀ Θ₁ (s, p)
      (mfderiv J (𝓘(ℝ, ℝ).prod J) (fun p : X ↦ ((s, p) : ℝ × X)) p u) = _
    exact (congrArg (LieGroup.universalConnectionSegment Θ₀ Θ₁ (s, p)) (hm p u)).trans
      (universalConnectionSegment_apply' I Θ₀ Θ₁ (s, p) (0, u))
  have h := LieGroup.CurvatureFormSanity.curvatureForm_pullback hφ
    (LieGroup.universalConnectionSegment Θ₀ Θ₁) x hd v w
  rw [hfun] at h
  exact (congrArg₂ (LieGroup.curvatureForm I (𝓘(ℝ, ℝ).prod J)
    (LieGroup.universalConnectionSegment Θ₀ Θ₁) (s, x)) (hm x v) (hm x w)).symm.trans h.symm

/-- Characterisation: the curvature of a multiple `t Θ` of a one-form is
`t Ω + (t² - t) [Θ, Θ]`; it is not `t Ω`, the bracket being quadratic. -/
theorem curvatureForm_smul [LieGroup I ∞ G] [FiniteDimensional ℝ E] (t : ℝ)
    (Θ : ∀ x : X, TangentSpace J x →L[ℝ] GroupLieAlgebra I G) (x : X)
    (v w : TangentSpace J x) :
    LieGroup.curvatureForm I J (t • Θ) x v w =
      t • LieGroup.curvatureForm I J Θ x v w + (t ^ 2 - t) • ⁅Θ x v, Θ x w⁆ := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have : LieGroup I (minSmoothness ℝ 3) G :=
    LieGroup.of_le (n := ∞) (by rw [minSmoothness_of_isRCLikeNormedField]; norm_cast)
  have hu : UniqueDiffWithinAt ℝ (range J) (extChartAt J x x) :=
    J.uniqueDiffOn _ (extChartAt_target_subset_range x (mem_extChartAt_target x))
  have h1 : extDerivWithin (LieGroup.formInChart I J (t • Θ) x) (range J) (extChartAt J x x) =
      t • extDerivWithin (LieGroup.formInChart I J Θ x) (range J) (extChartAt J x x) := by
    rw [LieGroup.formInChart_smul]
    exact extDerivWithin_smul t _ hu
  show @id (GroupLieAlgebra I G) (extDerivWithin (LieGroup.formInChart I J (t • Θ) x) (range J)
      (extChartAt J x x) ![v, w]) + ⁅t • Θ x v, t • Θ x w⁆ =
    t • (@id (GroupLieAlgebra I G) (extDerivWithin (LieGroup.formInChart I J Θ x) (range J)
      (extChartAt J x x) ![v, w]) + ⁅Θ x v, Θ x w⁆) + (t ^ 2 - t) • ⁅Θ x v, Θ x w⁆
  rw [h1, smul_lie, lie_smul]
  show t • @id (GroupLieAlgebra I G) (extDerivWithin (LieGroup.formInChart I J Θ x) (range J)
      (extChartAt J x x) ![v, w]) + t • t • ⁅Θ x v, Θ x w⁆ = _
  module

/-- Characterisation (`p = 2`, the integrand of the transgression): at a point `(s, x)` of
`[0, 1] × X`, with `a = Θ₁ - Θ₀` and `Ω_s` the curvature of `(1 - s) Θ₀ + s Θ₁`, the Chern–Weil
form of the segment form on the unit vector of the segment and three vectors of `X` is
`2 ⟨a ∧ Ω_s⟩`, that is
`2 (⟨a v₀, Ω_s(v₁, v₂)⟩ - ⟨a v₁, Ω_s(v₀, v₂)⟩ + ⟨a v₂, Ω_s(v₀, v₁)⟩)`, when the chart expression
of the segment form is differentiable there. -/
theorem chernWeilForm_two_segment [LieGroup I ∞ G] [FiniteDimensional ℝ E]
    {𝒜 : AffineSubspace ℝ (∀ x : X, TangentSpace J x →L[ℝ] GroupLieAlgebra I G)}
    (pol : LieGroup.invariantForms I G 2) (Θ₀ Θ₁ : 𝒜) (s : ℝ) (x : X)
    (hd : DifferentiableWithinAt ℝ (LieGroup.formInChart I (𝓘(ℝ, ℝ).prod J)
      (LieGroup.universalConnectionSegment Θ₀ Θ₁) (s, x)) (range (𝓘(ℝ, ℝ).prod J))
      (extChartAt (𝓘(ℝ, ℝ).prod J) (s, x) (s, x)))
    (v : Fin 3 → TangentSpace J x) :
    LieGroup.invariantForms.chernWeilForm I (𝓘(ℝ, ℝ).prod J) pol
        (LieGroup.universalConnectionSegment Θ₀ Θ₁)
        (s, x) (Fin.cons ((1, 0) : ℝ × F) fun i ↦ ((0 : ℝ), v i)) =
      2 * (pol.1 ![Θ₁.1 x (v 0) - Θ₀.1 x (v 0),
          LieGroup.curvatureForm I J ((1 - s) • Θ₀.1 + s • Θ₁.1) x (v 1) (v 2)] -
        pol.1 ![Θ₁.1 x (v 1) - Θ₀.1 x (v 1),
          LieGroup.curvatureForm I J ((1 - s) • Θ₀.1 + s • Θ₁.1) x (v 0) (v 2)] +
        pol.1 ![Θ₁.1 x (v 2) - Θ₀.1 x (v 2),
          LieGroup.curvatureForm I J ((1 - s) • Θ₀.1 + s • Θ₁.1) x (v 0) (v 1)]) := by
  refine (chernWeilForm_two I pol (LieGroup.universalConnectionSegment Θ₀ Θ₁) (s, x)
    (Fin.cons ((1, 0) : ℝ × F) fun i ↦ ((0 : ℝ), v i))).trans ?_
  show 2 * (pol.1 ![LieGroup.curvatureForm I (𝓘(ℝ, ℝ).prod J)
        (LieGroup.universalConnectionSegment Θ₀ Θ₁) (s, x) ((1, 0) : ℝ × F) ((0, v 0) : ℝ × F),
      LieGroup.curvatureForm I (𝓘(ℝ, ℝ).prod J)
        (LieGroup.universalConnectionSegment Θ₀ Θ₁) (s, x) ((0, v 1) : ℝ × F) ((0, v 2) : ℝ × F)] -
    pol.1 ![LieGroup.curvatureForm I (𝓘(ℝ, ℝ).prod J)
        (LieGroup.universalConnectionSegment Θ₀ Θ₁) (s, x) ((1, 0) : ℝ × F) ((0, v 1) : ℝ × F),
      LieGroup.curvatureForm I (𝓘(ℝ, ℝ).prod J)
        (LieGroup.universalConnectionSegment Θ₀ Θ₁) (s, x) ((0, v 0) : ℝ × F) ((0, v 2) : ℝ × F)] +
    pol.1 ![LieGroup.curvatureForm I (𝓘(ℝ, ℝ).prod J)
        (LieGroup.universalConnectionSegment Θ₀ Θ₁) (s, x) ((1, 0) : ℝ × F) ((0, v 2) : ℝ × F),
      LieGroup.curvatureForm I (𝓘(ℝ, ℝ).prod J)
        (LieGroup.universalConnectionSegment Θ₀ Θ₁) (s, x) ((0, v 0) : ℝ × F) ((0, v 1) : ℝ × F)])
    = _
  have h1 := fun w : F ↦ curvatureForm_segment I Θ₀ Θ₁ s x hd w
  have h2 := fun u w : F ↦ curvatureForm_segment_slice I Θ₀ Θ₁ s x hd u w
  rw [h1 (v 0), h1 (v 1), h1 (v 2), h2 (v 1) (v 2), h2 (v 0) (v 2), h2 (v 0) (v 1)]

end DegreeTwo

section BundleDegreeTwo

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type}
  [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H') {M : Type} [TopologicalSpace M]
  {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} [ChartedSpace HM M] [IsManifold IM ∞ M]
  (P : PrincipalBundle.{0} G M) [ChartedSpace H' P.E] [IsManifold I' ∞ P.E]

/-- For a connection `Θ`, the curvature of the form `(1 - s) Θ_Δ + s π^*Θ` on `P × G`
at a point `(p, 1)` of the diagonal section, on two vectors tangent to the section, is the
curvature of `s Θ` at `p`: the form pulls back to `s Θ` along the section. -/
theorem curvatureForm_slice_diagonal {hP : P.IsSmooth IM I I'} (Θ : P.connections I I' hP)
    (s : ℝ) (p : P.E) (v w : TangentSpace I' p) :
    LieGroup.curvatureForm I (I'.prod I)
      ((1 - s) • P.diagonalConnection I I' + s • PrincipalBundle.pullbackConnection Θ.1)
      (p, (1 : G)) ((v, 0) : E' × E) ((w, 0) : E' × E) =
      LieGroup.curvatureForm I I' (s • Θ.1) p v w := by
  have : IsManifold I' 1 P.E := IsManifold.of_le (n := ∞) (by simp)
  have hφ : ContMDiff I' (I'.prod I) 2 (fun q : P.E ↦ ((q, (1 : G)) : P.E × G)) :=
    contMDiff_id.prodMk contMDiff_const
  have hm (q : P.E) (u : TangentSpace I' q) :
      mfderiv I' (I'.prod I) (fun q : P.E ↦ ((q, (1 : G)) : P.E × G)) q u = ((u, 0) : E' × E) := by
    rw [mfderiv_prod_left]
    rfl
  have h0 : ContMDiff (I'.prod I).tangent 𝓘(ℝ, E) ∞
      fun u : TangentBundle (I'.prod I) (P.E × G) ↦ @id E (P.diagonalConnection I I' u.1 u.2) :=
    (ChernSimonsFormAgreement.isConnection_diagonalConnection (I := I) (I' := I')
      (P := P)).contMDiff
  have h1 : ContMDiff (I'.prod I).tangent 𝓘(ℝ, E) ∞
      fun u : TangentBundle (I'.prod I) (P.E × G) ↦
        @id E (PrincipalBundle.pullbackConnection Θ.1 u.1 u.2) :=
    (ChernSimonsFormAgreement.isConnection_pullbackConnection Θ).contMDiff
  have hsm : ContMDiff (I'.prod I).tangent 𝓘(ℝ, E) ∞
      fun u : TangentBundle (I'.prod I) (P.E × G) ↦
        @id E (((1 - s) • P.diagonalConnection I I' +
          s • PrincipalBundle.pullbackConnection Θ.1) u.1 u.2) :=
    ((contDiff_const_smul (1 - s)).contMDiff.comp h0).add
      ((contDiff_const_smul s).contMDiff.comp h1)
  have hfun : (fun q : P.E ↦ ((1 - s) • P.diagonalConnection I I' +
      s • PrincipalBundle.pullbackConnection Θ.1) (q, (1 : G)) ∘L
      mfderiv I' (I'.prod I) (fun q : P.E ↦ ((q, (1 : G)) : P.E × G)) q) = s • Θ.1 := by
    funext q
    refine ContinuousLinearMap.ext fun u ↦ ?_
    show (1 - s) • P.diagonalConnection I I' (q, 1)
        (mfderiv I' (I'.prod I) (fun q : P.E ↦ ((q, (1 : G)) : P.E × G)) q u) +
      s • PrincipalBundle.pullbackConnection Θ.1 (q, 1)
        (mfderiv I' (I'.prod I) (fun q : P.E ↦ ((q, (1 : G)) : P.E × G)) q u) = s • Θ.1 q u
    rw [hm, diagonalConnection_diagonal, pullbackConnection_diagonal hP, smul_zero, zero_add]
  have h := LieGroup.CurvatureFormSanity.curvatureForm_pullback_of_contMDiff hφ hsm p v w
  rw [hfun] at h
  exact (congrArg₂ (LieGroup.curvatureForm I (I'.prod I)
    ((1 - s) • P.diagonalConnection I I' + s • PrincipalBundle.pullbackConnection Θ.1)
    (p, (1 : G))) (hm p v) (hm p w)).symm.trans h.symm

/-- Pointwise formula, for every connection:
`α(Θ)_p(v) = ∫₀¹ ω(Θ_P)_{(s,(p,1))}(∂ₛ, (0, (v, 0))) ds`, the integral over the segment from `Θ_Δ`
to `π^*Θ` of the Chern–Weil form of the segment form, with no hypothesis of integrability. -/
theorem chernSimonsForm_eq_integral [FiniteDimensional ℝ E] {hP : P.IsSmooth IM I I'} {k : ℕ}
    (pol : LieGroup.invariantForms I G (k + 1)) (Θ : P.connections I I' hP) (p : P.E)
    (v : Fin (2 * k + 1) → TangentSpace I' p) :
    P.chernSimonsForm I I' pol Θ p v = ∫ s in (0 : ℝ)..1,
      LieGroup.invariantForms.chernWeilForm I (𝓘(ℝ, ℝ).prod (I'.prod I)) pol
        (LieGroup.universalConnectionSegment (𝒜 := ⊤) ⟨P.diagonalConnection I I', trivial⟩
          ⟨PrincipalBundle.pullbackConnection Θ.1, trivial⟩) (s, (p, (1 : G)))
        (Fin.cons ((1, 0) : ℝ × (E' × E)) fun i ↦ ((0 : ℝ), ((v i, 0) : E' × E))) := by
  rw [chernSimonsForm_apply']
  exact chernSimonsForm_apply I pol _ _ (p, 1) (fun i ↦ ((v i, 0) : E' × E))
    (ChernSimonsFormFurtherChecks.intervalIntegrable_chernWeil_segment I I' P pol Θ p)


/-- Test (`p = 2`, the classical Chern–Simons three-form): for every connection `Θ` with
curvature `Ω` on a smooth principal bundle and every symmetric invariant bilinear form,
`α(Θ) = ⟨Θ ∧ Ω⟩ - ⅙ ⟨Θ ∧ [Θ ∧ Θ]⟩`, that is
`α(Θ)(v₀, v₁, v₂) = ⟨Θ v₀, Ω(v₁, v₂)⟩ - ⟨Θ v₁, Ω(v₀, v₂)⟩ + ⟨Θ v₂, Ω(v₀, v₁)⟩ -
⅓ (⟨Θ v₀, [Θ v₁, Θ v₂]⟩ - ⟨Θ v₁, [Θ v₀, Θ v₂]⟩ + ⟨Θ v₂, [Θ v₀, Θ v₁]⟩)`. -/
theorem chernSimonsForm_two_eq [FiniteDimensional ℝ E] {hP : P.IsSmooth IM I I'}
    (pol : LieGroup.invariantForms I G 2) (Θ : P.connections I I' hP) (p : P.E)
    (v : Fin 3 → TangentSpace I' p) :
    P.chernSimonsForm I I' (k := 1) pol Θ p v =
      pol.1 ![Θ.1 p (v 0), LieGroup.curvatureForm I I' Θ.1 p (v 1) (v 2)] -
        pol.1 ![Θ.1 p (v 1), LieGroup.curvatureForm I I' Θ.1 p (v 0) (v 2)] +
        pol.1 ![Θ.1 p (v 2), LieGroup.curvatureForm I I' Θ.1 p (v 0) (v 1)] -
      1 / 3 * (pol.1 ![Θ.1 p (v 0), ⁅Θ.1 p (v 1), Θ.1 p (v 2)⁆] -
        pol.1 ![Θ.1 p (v 1), ⁅Θ.1 p (v 0), Θ.1 p (v 2)⁆] +
        pol.1 ![Θ.1 p (v 2), ⁅Θ.1 p (v 0), Θ.1 p (v 1)⁆]) := by
  have hd := ChernSimonsFormFurtherChecks.differentiableWithinAt_formInChart_segment I I' P Θ p
  have h0 := chernSimonsForm_eq_integral I I' P (k := 1) pol Θ p v
  refine h0.trans ?_
  have hdiff (u : TangentSpace I' p) :
      PrincipalBundle.pullbackConnection Θ.1 (p, 1) ((u, 0) : E' × E) -
        P.diagonalConnection I I' (p, 1) ((u, 0) : E' × E) = Θ.1 p u := by
    rw [pullbackConnection_diagonal hP, diagonalConnection_diagonal, sub_zero]
  have hslice (s : ℝ) (u w : TangentSpace I' p) :
      LieGroup.curvatureForm I (I'.prod I)
        ((1 - s) • P.diagonalConnection I I' + s • PrincipalBundle.pullbackConnection Θ.1)
        (p, (1 : G)) ((u, 0) : E' × E) ((w, 0) : E' × E) =
      s • LieGroup.curvatureForm I I' Θ.1 p u w + (s ^ 2 - s) • ⁅Θ.1 p u, Θ.1 p w⁆ :=
    (curvatureForm_slice_diagonal I I' P Θ s p u w).trans (curvatureForm_smul I s Θ.1 p u w)
  refine (intervalIntegral.integral_congr (g := fun s : ℝ ↦
    2 * (s * (pol.1 ![Θ.1 p (v 0), LieGroup.curvatureForm I I' Θ.1 p (v 1) (v 2)] -
        pol.1 ![Θ.1 p (v 1), LieGroup.curvatureForm I I' Θ.1 p (v 0) (v 2)] +
        pol.1 ![Θ.1 p (v 2), LieGroup.curvatureForm I I' Θ.1 p (v 0) (v 1)]) +
      (s ^ 2 - s) * (pol.1 ![Θ.1 p (v 0), ⁅Θ.1 p (v 1), Θ.1 p (v 2)⁆] -
        pol.1 ![Θ.1 p (v 1), ⁅Θ.1 p (v 0), Θ.1 p (v 2)⁆] +
        pol.1 ![Θ.1 p (v 2), ⁅Θ.1 p (v 0), Θ.1 p (v 1)⁆]))) fun s hs ↦ ?_).trans
    (integral_two_mul_add _ _)
  have h5 := chernWeilForm_two_segment I (J := I'.prod I) (X := P.E × G) (𝒜 := ⊤) pol
    ⟨P.diagonalConnection I I', trivial⟩ ⟨PrincipalBundle.pullbackConnection Θ.1, trivial⟩ s
    (p, (1 : G)) (hd s hs) (fun i ↦ ((v i, 0) : E' × E))
  beta_reduce
  rw [h5]
  dsimp only
  rw [hdiff, hdiff, hdiff, hslice, hslice, hslice, invariantForm_two_add_smul,
    invariantForm_two_add_smul, invariantForm_two_add_smul]
  ring

end BundleDegreeTwo

namespace EuclideanModel

open scoped EuclideanSpace

variable (n : ℕ)

/-- The standard orientation of the inner product space `ℝⁿ`: that of the standard basis. -/
def stdOrientation : Orientation ℝ (EuclideanSpace ℝ (Fin n)) (Fin n) :=
  (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.orientation

/-- The volume form `dx⁰ ∧ ⋯ ∧ dxⁿ⁻¹` of `ℝⁿ`, the determinant in the standard basis, as a
continuous alternating `n`-form (Hadamard's inequality gives the bound). -/
def volForm : EuclideanSpace ℝ (Fin n) [⋀^Fin n]→L[ℝ] ℝ :=
  (stdOrientation n).volumeForm.mkContinuous 1 fun m ↦ by
    simpa only [Real.norm_eq_abs, one_mul] using (stdOrientation n).abs_volumeForm_apply_le m

/-- The volume form is `1` on the standard basis `e₀, …, eₙ₋₁`. -/
theorem volForm_std : volForm n (fun i ↦ EuclideanSpace.single i (1 : ℝ)) = 1 := by
  have hb : (fun i ↦ EuclideanSpace.single i (1 : ℝ)) =
      ⇑(EuclideanSpace.basisFun (Fin n) ℝ).toBasis :=
    funext fun i ↦ by rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  unfold volForm
  rw [AlternatingMap.coe_mkContinuous,
    (stdOrientation n).volumeForm_robust (EuclideanSpace.basisFun (Fin n) ℝ) rfl, hb,
    Module.Basis.det_self]

/-- On the model space `ℝⁿ` the change of tangent coordinates between any two points is the
identity: the only chart is the identity. -/
theorem tangentCoordChange_euclidean (x y : EuclideanSpace ℝ (Fin n)) :
    tangentCoordChange (𝓡 n) x y y = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
  rw [tangentCoordChange_def]
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe,
    Function.id_comp, id_eq, (𝓡 n).range_eq_univ, fderivWithin_univ, fderiv_id]

/-- The chart law, left side: the single chart of `ℝⁿ` is the identity, so the pushed-forward
restricted Lebesgue measure is Lebesgue measure. -/
theorem volume_map_extChartAt (x : EuclideanSpace ℝ (Fin n)) :
    ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
        (chartAt (EuclideanSpace ℝ (Fin n)) x).source).map (extChartAt (𝓡 n) x) = volume := by
  simp only [chartAt_self_eq, OpenPartialHomeomorph.refl_partialEquiv, PartialEquiv.refl_source,
    Measure.restrict_univ, extChartAt_model_space_eq_id, PartialEquiv.refl_coe, Measure.map_id]

/-- The chart coefficient `ν(∂₀, …, ∂ₙ₋₁)` of the volume form is `1` at every point of `ℝⁿ`. -/
theorem coeff_eq_one (x y : EuclideanSpace ℝ (Fin n)) :
    volForm n (fun i ↦ tangentCoordChange (𝓡 n) x ((extChartAt (𝓡 n) x).symm y)
      ((extChartAt (𝓡 n) x).symm y) (EuclideanSpace.single i 1)) = 1 := by
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe, id_eq,
    tangentCoordChange_euclidean, ContinuousLinearMap.id_apply, volForm_std]

/-- The chart law, right side: Lebesgue measure with density `|ν| = 1` is Lebesgue measure. -/
theorem volume_withDensity (x : EuclideanSpace ℝ (Fin n)) :
    ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
      (extChartAt (𝓡 n) x).target).withDensity (fun y ↦ ENNReal.ofReal |volForm n fun i ↦
        tangentCoordChange (𝓡 n) x ((extChartAt (𝓡 n) x).symm y) ((extChartAt (𝓡 n) x).symm y)
          (EuclideanSpace.single i 1)|) = volume := by
  simp only [coeff_eq_one, abs_one, ENNReal.ofReal_one]
  rw [withDensity_const, one_smul, extChartAt_model_space_eq_id, PartialEquiv.refl_target,
    Measure.restrict_univ]

end EuclideanModel

section EuclideanModelInhabitant

open EuclideanModel
open scoped EuclideanSpace

variable (n : ℕ)

/-- The standard orientation of the smooth manifold `ℝⁿ`: every chart has sign `+1`. -/
def euclideanOrientation_prepWitness :
    HQFT.ManifoldOrientation (𝓡 n) (EuclideanSpace ℝ (Fin n)) where
  sign _ := 1
  eventually_coherent x := Filter.Eventually.of_forall fun y ↦ by
    rw [tangentCoordChange_euclidean]
    simp

/-- Euclidean `ℝⁿ` with its standard orientation, the volume form `dx⁰ ∧ ⋯ ∧ dxⁿ⁻¹` and Lebesgue
measure `μ = |ν|`, as an `OrientedVolumeN n`; the chart coefficient of `ν` is the constant `1`.
Catalogue: qt-def-chern-simons-invariant-2. -/
def euclideanVolume_prepWitness :
    ChernSimons.OrientedVolumeN n (𝓡 n) (EuclideanSpace ℝ (Fin n))
      (euclideanOrientation_prepWitness n) where
  μ := volume
  ν _ := volForm n
  pos x := by
    show 0 < (((1 : ℤˣ) : ℤ) : ℝ) * volForm n (fun i ↦ EuclideanSpace.single i 1)
    rw [volForm_std]
    simp
  map_chart x := (volume_map_extChartAt n x).trans (volume_withDensity n x).symm
  continuousOn_chart x := continuousOn_const.congr fun y _ ↦ coeff_eq_one n x y

/-- The inhabitant of `OrientedVolumeN` at `n = 3` (the dimension `2p − 1 = 3` of the source's
invariant at `p = 2`): Euclidean `ℝ³` with its standard orientation, the volume form
`dx⁰ ∧ dx¹ ∧ dx²` (value `1` on the standard frame, so nonzero) and Lebesgue measure.
Catalogue: qt-def-chern-simons-invariant-2. -/
def euclideanVolume₃_prepWitness :
    ChernSimons.OrientedVolumeN 3 (𝓡 3) (EuclideanSpace ℝ (Fin 3))
      (euclideanOrientation_prepWitness 3) :=
  euclideanVolume_prepWitness 3

/-- The volume form of the inhabitant is `1` on the standard frame at every point, so it is not
the zero form. Catalogue: qt-def-chern-simons-invariant-2. -/
theorem euclideanVolume₃_prepWitness_ν_std (x : EuclideanSpace ℝ (Fin 3)) :
    euclideanVolume₃_prepWitness.ν x (fun i ↦ EuclideanSpace.single i 1) = 1 :=
  volForm_std 3

/-- The measure of the inhabitant is Lebesgue measure (not the zero measure).
Catalogue: qt-def-chern-simons-invariant-2. -/
theorem euclideanVolume₃_prepWitness_μ : euclideanVolume₃_prepWitness.μ = volume := rfl

end EuclideanModelInhabitant

/-- Test (the segment starts at `Θ₀`): on `Δ¹ × ℝ`, the pulled-back universal connection from
`Θ₀ = 0` to `Θ₁ = dx` vanishes at `s = 0` on `(0, ∂ₓ)`. A segment run backwards
(`(1-s)Θ₁ + sΘ₀`) gives `1` there. Catalogue: qt-con-universal-connection. -/
theorem universalConnectionSegment_units_start :
    LieGroup.universalConnectionSegment (I := 𝓘(ℝ, ℝ)) (G := ℝˣ) (J := 𝓘(ℝ, ℝ)) (𝒜 := ⊤)
      ⟨fun _ ↦ 0, trivial⟩ ⟨fun _ ↦ ContinuousLinearMap.id ℝ ℝ, trivial⟩ ((0 : ℝ), (0 : ℝ))
      ((0 : ℝ), (1 : ℝ)) = 0 := by
  show (AffineMap.lineMap (fun _ ↦ 0) (fun _ ↦ ContinuousLinearMap.id ℝ ℝ) (0 : ℝ) :
    ∀ x : ℝ, TangentSpace 𝓘(ℝ, ℝ) x →L[ℝ] GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ) 0 (1 : ℝ) = 0
  rw [AffineMap.lineMap_apply_zero]
  rfl

/-- Test (`p = 1`, the `2⁻ᵖ` of the wedge product): for `Θ_z = z₁ dz₂` on `ℝ²`, whose curvature
at the origin is `dz₁ ∧ dz₂`, `ω(Θ)(∂₁, ∂₂) = ⟨1⟩`. The unnormalised alternation gives `2⟨1⟩`.
Catalogue: qt-def-chern-simons-form-2. -/
theorem chernWeilForm_units_test (pol : LieGroup.invariantForms 𝓘(ℝ, ℝ) ℝˣ 1) :
    LieGroup.invariantForms.chernWeilForm 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) pol
      (fun z : ℝ × ℝ ↦ (0 : ℝ × ℝ →L[ℝ] ℝ) + z.1 • ContinuousLinearMap.snd ℝ ℝ ℝ)
      ((0 : ℝ), (0 : ℝ)) ![((1 : ℝ), (0 : ℝ)), ((0 : ℝ), (1 : ℝ))] = pol.1 ![(1 : ℝ)] := by
  refine (chernWeilForm_one 𝓘(ℝ, ℝ) pol _ _ _).trans (congrArg (fun a ↦ pol.1 ![a]) ?_)
  refine (curvatureForm_affine 𝓘(ℝ, ℝ) _ _ _ _ _).trans ?_
  show @id (GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ) ((1 : ℝ) • (1 : ℝ) - (0 : ℝ) • (0 : ℝ)) +
    ⁅@id (GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ) ((0 : ℝ × ℝ →L[ℝ] ℝ) ((1 : ℝ), (0 : ℝ)) + (0 : ℝ) • (0 : ℝ)),
      @id (GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ) ((0 : ℝ × ℝ →L[ℝ] ℝ) ((0 : ℝ), (1 : ℝ)) + (0 : ℝ) • (1 : ℝ))⁆
      = (1 : ℝ)
  have hz : ((0 : ℝ × ℝ →L[ℝ] ℝ) ((1 : ℝ), (0 : ℝ)) + (0 : ℝ) • (0 : ℝ) : ℝ) = 0 := by simp
  rw [hz, zero_bracket, add_zero]
  show (1 : ℝ) • (1 : ℝ) - (0 : ℝ) • (0 : ℝ) = 1
  simp

/-- Characterisation (`π^*Θ` is pulled back along the action, so it is vertical): for a `G = ℝˣ`
principal bundle and a 1-form `Θ` with `Θ(d(a ↦ p·a)_1 ξ) = ξ`, `π^*Θ` sends the vertical vector
`(0, d(q₂·)_1 1)` to `1`. A pullback along `P × G → P` sends it to `0`.
Catalogue: qt-con-canonical-trivial-connection-on-the-pullback-bundle-p-p. -/
theorem pullbackConnection_units_vertical (P : PrincipalBundle.{0} ℝˣ Unit)
    [ChartedSpace ℝ P.E]
    (hsmul : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ fun x : P.E × ℝˣ ↦ op x.2 • x.1)
    (Θ : ∀ p : P.E, TangentSpace 𝓘(ℝ, ℝ) p →L[ℝ] GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ)
    (hv : ∀ (p : P.E) (ξ : GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ),
      Θ p (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun a : ℝˣ ↦ op a • p) 1 ξ) = ξ)
    (q : P.E × ℝˣ) :
    PrincipalBundle.pullbackConnection (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) Θ q
      ((0, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (q.2 * ·) 1 (1 : ℝ)) : ℝ × ℝ) =
      @id (GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ) (1 : ℝ) := by
  obtain ⟨p, g⟩ := q
  have hl : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (g * ·) 1 :=
    (contMDiff_mul_left (n := ∞)).mdifferentiableAt (by simp)
  have hf : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (fun b : ℝˣ ↦ (p, g * b)) 1 :=
    mdifferentiableAt_const.prodMk hl
  have hv' : ((0, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (g * ·) 1 (1 : ℝ)) : ℝ × ℝ) =
      mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (fun b : ℝˣ ↦ (p, g * b)) 1 (1 : ℝ) := by
    rw [mfderiv_prodMk mdifferentiableAt_const hl, mfderiv_const]; rfl
  have e : ((fun q : P.E × ℝˣ ↦ op q.2 • q.1) ∘ fun b : ℝˣ ↦ (p, g * b)) =
      fun b ↦ op b • (op g • p) := by
    funext b; simp [mul_smul]
  show Θ (op g • p) (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (fun q : P.E × ℝˣ ↦ op q.2 • q.1)
    (p, g) ((0, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (g * ·) 1 (1 : ℝ)) : ℝ × ℝ)) = (1 : ℝ)
  rw [hv', ← mfderiv_comp_apply_of_eq 1 (hsmul.mdifferentiableAt (x := (p, g)) (by simp)) hf
    (by simp) (1 : ℝ), e]
  exact hv (op g • p) (1 : ℝ)

/-- Characterisation (`ν` is positive on the orientation, and `μ = |ν|` in charts): every oriented
volume on `ℝ¹` gives the unit ball positive measure. With only `0 ≤ ±ν(e₀)` asked, the zero form
with the zero measure is an oriented volume, and it gives the ball measure `0`.
Catalogue: qt-def-chern-simons-invariant-2. -/
theorem orientedVolumeN_measure_ball_pos
    (o : HQFT.ManifoldOrientation (𝓡 1) (EuclideanSpace ℝ (Fin 1)))
    (V : ChernSimons.OrientedVolumeN 1 (𝓡 1) (EuclideanSpace ℝ (Fin 1)) o) :
    0 < V.μ (Metric.ball 0 1) := by
  have hT (y : EuclideanSpace ℝ (Fin 1)) : tangentCoordChange (𝓡 1) 0 y y =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
    rw [tangentCoordChange_def]
    simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe,
      Function.id_comp, id_eq, (𝓡 1).range_eq_univ, fderivWithin_univ, fderiv_id]
  have hμ := V.map_chart 0
  have hc := V.continuousOn_chart 0
  simp only [chartAt_self_eq, OpenPartialHomeomorph.refl_partialEquiv, PartialEquiv.refl_source,
    Measure.restrict_univ, extChartAt_model_space_eq_id,
    PartialEquiv.refl_coe, Measure.map_id, PartialEquiv.refl_target, PartialEquiv.refl_symm,
    id_eq, hT, ContinuousLinearMap.id_apply, continuousOn_univ] at hμ hc
  have hm : AEMeasurable (fun y ↦ ENNReal.ofReal |V.ν ((extChartAt (𝓡 1) 0).symm y)
      fun i ↦ EuclideanSpace.single i 1|) volume :=
    (continuous_abs.comp hc).measurable.ennreal_ofReal.aemeasurable
  have hne : {y : EuclideanSpace ℝ (Fin 1) | ENNReal.ofReal |V.ν ((extChartAt (𝓡 1) 0).symm y)
      fun i ↦ EuclideanSpace.single i 1| ≠ 0} = univ := by
    refine eq_univ_of_forall fun y ↦ ?_
    have hp := V.pos ((extChartAt (𝓡 1) 0).symm y)
    have h0 : V.ν ((extChartAt (𝓡 1) 0).symm y) (fun i ↦ EuclideanSpace.single i 1) ≠ 0 := by
      intro h; rw [h, mul_zero] at hp; exact lt_irrefl _ hp
    simpa using h0
  rw [hμ, pos_iff_ne_zero, Ne, withDensity_apply_eq_zero' hm, hne, univ_inter]
  exact (Metric.measure_ball_pos volume 0 one_pos).ne'

/-- Test (the transgression is integrated over `Δ¹` from `0` to `1`): on `ℝ` with `G = ℝˣ`,
`α(0, dx)_0(∂ₓ) = ⟨1⟩`. The integral taken from `1` to `0` gives `-⟨1⟩`.
Catalogue: qt-def-chern-simons-form-2. -/
theorem chernSimonsForm_units_segment (pol : LieGroup.invariantForms 𝓘(ℝ, ℝ) ℝˣ 1) :
    LieGroup.chernSimonsForm (I := 𝓘(ℝ, ℝ)) (G := ℝˣ) (J := 𝓘(ℝ, ℝ)) (𝒜 := ⊤) (k := 0) pol
      ⟨fun _ ↦ 0, trivial⟩ ⟨fun _ ↦ ContinuousLinearMap.id ℝ ℝ, trivial⟩ (0 : ℝ) ![(1 : ℝ)] =
      pol.1 ![(1 : ℝ)] := by
  refine (chernSimonsForm_const 𝓘(ℝ, ℝ) pol 0 (ContinuousLinearMap.id ℝ ℝ) 0 1).trans ?_
  show pol.1 ![@id (GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ) ((1 : ℝ) - (0 : ℝ))] = _
  rw [sub_zero]
  rfl

/-- Characterisation (`Θ_Δ` is the left Maurer–Cartan form `(dL_{g⁻¹})_g`): on a principal
`ℍˣ`-bundle, `Θ_Δ` sends the vertical vector `(0, (dL_g)_1 j)` at `(p, g)` to `j` for every `g`.
The right Maurer–Cartan form `(dR_{g⁻¹})_g` sends it to `Ad_g j`, which is `-j` at `g = i`.
Catalogue: qt-con-canonical-trivial-connection-on-the-pullback-bundle-p-p. -/
theorem diagonalConnection_quaternion_vertical (P : PrincipalBundle.{0} (Quaternion ℝ)ˣ Unit)
    [ChartedSpace (Quaternion ℝ) P.E] (p : P.E) (g : (Quaternion ℝ)ˣ) :
    P.diagonalConnection 𝓘(ℝ, Quaternion ℝ) 𝓘(ℝ, Quaternion ℝ) (p, g)
      ((0, mfderiv 𝓘(ℝ, Quaternion ℝ) 𝓘(ℝ, Quaternion ℝ) (g * ·) 1
        (⟨0, 0, 1, 0⟩ : Quaternion ℝ)) : Quaternion ℝ × Quaternion ℝ) =
      @id (GroupLieAlgebra 𝓘(ℝ, Quaternion ℝ) (Quaternion ℝ)ˣ) (⟨0, 0, 1, 0⟩ : Quaternion ℝ) :=
  diagonalConnection_vertical 𝓘(ℝ, Quaternion ℝ) 𝓘(ℝ, Quaternion ℝ) P (p, g) _

section CircleModel

open scoped Topology

/-- The closed curve `ℝ/ℤ`, a type of its own so that its atlas is no instance on
`UnitAddCircle`. -/
def StdCircle : Type := UnitAddCircle

instance StdCircle.instTopologicalSpace : TopologicalSpace StdCircle :=
  inferInstanceAs (TopologicalSpace UnitAddCircle)

instance StdCircle.instCompactSpace : CompactSpace StdCircle :=
  inferInstanceAs (CompactSpace UnitAddCircle)

instance StdCircle.instMeasurableSpace : MeasurableSpace StdCircle :=
  inferInstanceAs (MeasurableSpace UnitAddCircle)

/-- The point `t mod 1` of the curve. -/
def circlePt (t : ℝ) : StdCircle := (t : UnitAddCircle)

/-- The coordinate `ℝ ≅ ℝ¹`, `t ↦ (t)`. -/
def lineEquiv : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) := (OrthonormalBasis.singleton (Fin 1) ℝ).repr

/-- The left end `-1/2` or `0` of a chart window `(w, w + 1)`. -/
def circleWindow (b : Bool) : ℝ := if b then -1 / 2 else 0

/-- The chart of `ℝ/ℤ` on the window `(w, w + 1)`, the inverse of `t ↦ t mod 1` read in `ℝ¹`. -/
def circleChart (b : Bool) : OpenPartialHomeomorph StdCircle (EuclideanSpace ℝ (Fin 1)) :=
  (AddCircle.openPartialHomeomorphCoe (1 : ℝ) (circleWindow b)).symm.trans
    lineEquiv.toHomeomorph.toOpenPartialHomeomorph

open Classical in
/-- The window used at a point: `(-1/2, 1/2)` at `0`, else `(0, 1)`. -/
def circlePick (t : StdCircle) : Bool := if t = circlePt 0 then true else false

theorem circleChart_source (b : Bool) : (circleChart b).source = {circlePt (circleWindow b)}ᶜ := by
  simp [circleChart, circlePt]
  rfl

theorem circleChart_target (b : Bool) :
    (circleChart b).target = lineEquiv.symm ⁻¹' Ioo (circleWindow b) (circleWindow b + 1) := by
  simp [circleChart]

theorem circleChart_symm_apply (b : Bool) (v : EuclideanSpace ℝ (Fin 1)) :
    (circleChart b).symm v = circlePt (lineEquiv.symm v) := rfl

theorem circleChart_pt (b : Bool) {t : ℝ} (ht : t ∈ Ioo (circleWindow b) (circleWindow b + 1)) :
    circleChart b (circlePt t) = lineEquiv t := by
  exact congrArg lineEquiv
    ((AddCircle.openPartialHomeomorphCoe (1 : ℝ) (circleWindow b)).left_inv ht)

theorem mem_circleChart_source_pick (t : StdCircle) : t ∈ (circleChart (circlePick t)).source := by
  classical
  rw [circleChart_source, mem_compl_singleton_iff]
  by_cases h : t = circlePt 0
  · have hp : circlePick t = true := by simp [circlePick, h]
    rw [hp, h]
    intro h'
    change ((0 : ℝ) : UnitAddCircle) = ((-1 / 2 : ℝ) : UnitAddCircle) at h'
    have := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := -1 / 2)
      (x := 0) (y := -1 / 2) (by norm_num) (by norm_num)).1 h'
    norm_num at this
  · have hp : circlePick t = false := by simp [circlePick, h]
    rw [hp]
    simpa [circleWindow] using h

instance StdCircle.instChartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin 1)) StdCircle where
  atlas := range circleChart
  chartAt t := circleChart (circlePick t)
  mem_chart_source t := mem_circleChart_source_pick t
  chart_mem_atlas _ := ⟨_, rfl⟩

/-- Near a point off the window's end, a chart read through `ℝ → ℝ/ℤ` is a translation. -/
theorem circleChart_eventuallyEq (d : Bool) {z : ℝ} (hz : circlePt z ≠ circlePt (circleWindow d)) :
    (fun y : ℝ ↦ circleChart d (circlePt y)) =ᶠ[𝓝 z]
      fun y ↦ lineEquiv (y - (toIcoDiv one_pos (circleWindow d) z : ℝ)) := by
  have e := eventuallyEq_toIcoDiv_nhds one_pos (circleWindow d)
    (AddCommGroup.not_modEq_iff_ne_mod_zmultiples.mpr hz)
  filter_upwards [e] with y hy
  change lineEquiv (toIcoMod one_pos (circleWindow d) y) = _
  rw [← self_sub_toIcoDiv_zsmul, hy, zsmul_one]

/-- The changes of chart of `ℝ/ℤ` are locally translations of `ℝ¹`. -/
theorem circleChart_trans_eventuallyEq (c d : Bool) {u : EuclideanSpace ℝ (Fin 1)}
    (hu : circlePt (lineEquiv.symm u) ≠ circlePt (circleWindow d)) :
    (fun v ↦ circleChart d ((circleChart c).symm v)) =ᶠ[𝓝 u]
      fun v ↦ v - lineEquiv (toIcoDiv one_pos (circleWindow d) (lineEquiv.symm u) : ℝ) := by
  filter_upwards [(circleChart_eventuallyEq d hu).comp_tendsto
    (lineEquiv.symm.continuous.tendsto u)] with v hv
  simp only [Function.comp_apply] at hv
  rw [circleChart_symm_apply, hv, map_sub, LinearIsometryEquiv.apply_symm_apply]

theorem circleChart_hasFDerivAt (c d : Bool) {u : EuclideanSpace ℝ (Fin 1)}
    (hu : circlePt (lineEquiv.symm u) ≠ circlePt (circleWindow d)) :
    HasFDerivAt (fun v ↦ circleChart d ((circleChart c).symm v))
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) u :=
  ((hasFDerivAt_id u).sub_const _).congr_of_eventuallyEq (circleChart_trans_eventuallyEq c d hu)

instance StdCircle.instIsManifold : IsManifold (𝓡 1) ∞ StdCircle :=
  isManifold_of_contDiffOn _ _ _ fun e e' he he' ↦ by
    obtain ⟨c, rfl⟩ := he
    obtain ⟨d, rfl⟩ := he'
    intro x hx
    simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, range_id, preimage_id,
      inter_univ, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      mem_inter_iff, mem_preimage] at hx
    have hu : circlePt (lineEquiv.symm x) ≠ circlePt (circleWindow d) := by
      have := hx.2
      rwa [circleChart_source] at this
    have h : ContDiffAt ℝ ∞ (fun v ↦ circleChart d ((circleChart c).symm v)) x :=
      (contDiff_id.sub contDiff_const).contDiffAt.congr_of_eventuallyEq
        (circleChart_trans_eventuallyEq c d hu)
    exact h.contDiffWithinAt

theorem chartAt_circle (t : StdCircle) :
    chartAt (EuclideanSpace ℝ (Fin 1)) t = circleChart (circlePick t) := rfl

/-- Every change of tangent coordinates of `ℝ/ℤ` is the identity (the charts differ by
translations). -/
theorem tangentCoordChange_circle {x y : StdCircle}
    (hy : y ∈ (chartAt (EuclideanSpace ℝ (Fin 1)) x).source) :
    tangentCoordChange (𝓡 1) x y y = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
  rw [tangentCoordChange_def]
  have hu : circlePt (lineEquiv.symm (circleChart (circlePick x) y)) ≠
      circlePt (circleWindow (circlePick y)) := by
    rw [← circleChart_symm_apply (circlePick x), (circleChart (circlePick x)).left_inv hy]
    have := mem_circleChart_source_pick y
    rwa [circleChart_source] at this
  simp only [extChartAt_coe, extChartAt_coe_symm, chartAt_circle, modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm, range_id, fderivWithin_univ, Function.id_comp,
    Function.comp_id]
  exact (circleChart_hasFDerivAt _ _ hu).fderiv

/-- The orientation of `ℝ/ℤ` by `dθ`: every chart has sign `+1`. -/
def circleOrientation : HQFT.ManifoldOrientation (𝓡 1) StdCircle where
  sign _ := 1
  eventually_coherent x := by
    filter_upwards [(chartAt (EuclideanSpace ℝ (Fin 1)) x).open_source.mem_nhds
      (mem_chart_source _ x)] with y hy
    rw [tangentCoordChange_circle hy]
    simp

/-- Haar measure of `ℝ/ℤ` restricted to the complement of a window's end is the image of
Lebesgue measure on the window. -/
theorem volume_restrict_circle (b : Bool) :
    (volume : Measure UnitAddCircle).restrict {((circleWindow b : ℝ) : UnitAddCircle)}ᶜ =
      (volume.restrict (Ioo (circleWindow b) (circleWindow b + 1))).map
        ((↑) : ℝ → UnitAddCircle) := by
  have h0 : (volume : Measure UnitAddCircle) {((circleWindow b : ℝ) : UnitAddCircle)} = 0 := by
    rw [← Metric.closedBall_zero, AddCircle.volume_closedBall]
    simp
  rw [Measure.restrict_congr_set (ae_eq_univ.mpr (by rwa [compl_compl])), Measure.restrict_univ,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    (UnitAddCircle.measurePreserving_mk (circleWindow b)).map_eq]

/-- Haar measure of `ℝ/ℤ`, of total mass `1`. -/
def circleMeasure : Measure StdCircle := (volume : Measure UnitAddCircle)

theorem measurable_circlePt : Measurable circlePt := AddCircle.measurable_mk'

theorem circleMeasure_restrict (b : Bool) :
    circleMeasure.restrict {circlePt (circleWindow b)}ᶜ =
      (volume.restrict (Ioo (circleWindow b) (circleWindow b + 1))).map circlePt :=
  volume_restrict_circle b

/-- The chart law of `ℝ/ℤ`: each window chart carries Haar measure to Lebesgue measure on its
window. -/
theorem map_circleChart (b : Bool) :
    (circleMeasure.restrict (circleChart b).source).map (circleChart b) =
      (volume : Measure (EuclideanSpace ℝ (Fin 1))).restrict (circleChart b).target := by
  have hm : Measurable (circleChart b) :=
    lineEquiv.continuous.measurable.comp
      (measurable_subtype_coe.comp (AddCircle.measurableEquivIco 1 (circleWindow b)).measurable)
  have hp : MeasurePreserving lineEquiv volume volume :=
    (OrthonormalBasis.singleton (Fin 1) ℝ).measurePreserving_repr
  have hpre : lineEquiv ⁻¹' (lineEquiv.symm ⁻¹' Ioo (circleWindow b) (circleWindow b + 1)) =
      Ioo (circleWindow b) (circleWindow b + 1) := by
    ext t; simp
  rw [circleChart_source, circleChart_target, circleMeasure_restrict,
    Measure.map_map hm measurable_circlePt,
    Measure.map_congr (f := circleChart b ∘ circlePt) (g := lineEquiv)
      (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ circleChart_pt b ht),
    ← (hp.restrict_preimage_emb lineEquiv.toHomeomorph.measurableEmbedding _).map_eq, hpre]

/-- The volume form `dθ` of `ℝ/ℤ` in the window charts is `dx⁰`, chart coefficient `1`. -/
theorem circle_coeff_eq_one (x : StdCircle) {y : EuclideanSpace ℝ (Fin 1)}
    (hy : y ∈ (extChartAt (𝓡 1) x).target) :
    EuclideanModel.volForm 1 (fun i ↦ tangentCoordChange (𝓡 1) x ((extChartAt (𝓡 1) x).symm y)
      ((extChartAt (𝓡 1) x).symm y) (EuclideanSpace.single i 1)) = 1 := by
  have hs : (extChartAt (𝓡 1) x).symm y ∈ (chartAt (EuclideanSpace ℝ (Fin 1)) x).source := by
    rw [← extChartAt_source (𝓡 1)]
    exact (extChartAt (𝓡 1) x).map_target hy
  rw [tangentCoordChange_circle hs]
  exact EuclideanModel.volForm_std 1

end CircleModel

/-- The closed curve `ℝ/ℤ` (the curve `C` of Freed's Example A.10 at `p = 1`, a closed
oriented `(2p − 1)`-manifold) with the orientation `dθ`, the volume form `dθ` and Haar measure
`μ = |dθ|` of total mass `1`; charts on the two windows `(-1/2, 1/2)` and `(0, 1)`, whose
change of chart is the translation by `1` on `(0, 1/2)`, not the identity. Catalogue: qt-def-chern-simons-invariant-2. -/
def circleVolume : ChernSimons.OrientedVolumeN 1 (𝓡 1) StdCircle circleOrientation where
  μ := circleMeasure
  ν _ := EuclideanModel.volForm 1
  pos x := by
    show 0 < (((1 : ℤˣ) : ℤ) : ℝ) * EuclideanModel.volForm 1 (fun i ↦ EuclideanSpace.single i 1)
    rw [EuclideanModel.volForm_std]
    simp
  map_chart x := by
    have hd : ((volume : Measure (EuclideanSpace ℝ (Fin 1))).restrict
        (extChartAt (𝓡 1) x).target).withDensity (fun y ↦ ENNReal.ofReal
          |EuclideanModel.volForm 1 fun i ↦ tangentCoordChange (𝓡 1) x
            ((extChartAt (𝓡 1) x).symm y) ((extChartAt (𝓡 1) x).symm y)
              (EuclideanSpace.single i 1)|) =
        (volume : Measure (EuclideanSpace ℝ (Fin 1))).restrict (extChartAt (𝓡 1) x).target := by
      rw [withDensity_congr_ae (g := 1) (ae_restrict_of_forall_mem
        (isOpen_extChartAt_target x).measurableSet fun y hy ↦ by
          rw [circle_coeff_eq_one x hy]; simp), withDensity_one]
    refine Eq.trans ?_ hd.symm
    rw [extChartAt_target]
    simp only [modelWithCornersSelf_coe_symm, preimage_id, range_id, inter_univ, extChartAt_coe,
      modelWithCornersSelf_coe, Function.id_comp]
    exact map_circleChart (circlePick x)
  continuousOn_chart x := continuousOn_const.congr fun y hy ↦ circle_coeff_eq_one x hy

/-- Test (the chart law does work, `μ` is not the zero measure): the circle `ℝ/ℤ` has total
length `∫_{ℝ/ℤ} dθ = 1`. Catalogue: qt-def-chern-simons-invariant-2. -/
theorem circleVolume_μ_univ : circleVolume.μ univ = 1 :=
  show (volume : Measure UnitAddCircle) univ = 1 from
  UnitAddCircle.measure_univ

section TrivialUnits

open PrincipalBundle LieGroup.Sanity
open scoped Quaternion

variable {B R : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedRing R] [NormedAlgebra ℝ R]
  [CompleteSpace R]

omit [CompleteSpace R] in
/-- The exterior derivative of a one-form `A` on a normed space, differentiable at `b`
with derivative `A'`, is `dA(u, w) = A'(u) w - A'(w) u`. -/
theorem extDeriv_ofSubsingleton_apply {A : B → B →L[ℝ] R} {b : B} {A' : B →L[ℝ] B →L[ℝ] R}
    (hA : HasFDerivAt A A' b) (u w : B) :
    extDeriv (fun y : B ↦ ContinuousAlternatingMap.ofSubsingleton ℝ B R (0 : Fin 1) (A y)) b
      ![u, w] = A' u w - A' w u := by
  have hd : DifferentiableAt ℝ (fun y : B ↦
      ContinuousAlternatingMap.ofSubsingleton ℝ B R (0 : Fin 1) (A y)) b :=
    (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := B) (F := R) (ι := Fin 1)
      (0 : Fin 1)).toContinuousLinearEquiv.differentiableAt.comp b hA.differentiableAt
  have h0 : fderiv ℝ (fun y : B ↦ ContinuousAlternatingMap.ofSubsingleton ℝ B R (0 : Fin 1) (A y)
      (Fin.removeNth 0 ![u, w])) b = A'.flip w :=
    (((ContinuousLinearMap.apply ℝ R w).hasFDerivAt).comp b hA).fderiv
  have h1 : fderiv ℝ (fun y : B ↦ ContinuousAlternatingMap.ofSubsingleton ℝ B R (0 : Fin 1) (A y)
      (Fin.removeNth 1 ![u, w])) b = A'.flip u :=
    (((ContinuousLinearMap.apply ℝ R u).hasFDerivAt).comp b hA).fderiv
  rw [extDeriv_apply hd, Fin.sum_univ_two]
  simp only [h0, h1]
  simp [sub_eq_add_neg]

/-- On the trivial bundle `B × Rˣ → B` of the units of a normed algebra, the curvature at
`(b, a)` of the connection of a potential `A` on the base is the curvature of the potential at
`b`, on the components of the vectors along the base, carried by `Ad a⁻¹`. -/
theorem curvatureForm_unitsForm_eq_adjoint {A : B → B →L[ℝ] R} {b : B}
    {A' : B →L[ℝ] B →L[ℝ] R} (hA : HasFDerivAt A A' b) (a : Rˣ) (u w : B × R) :
    LieGroup.curvatureForm 𝓘(ℝ, R) (𝓘(ℝ, B).prod 𝓘(ℝ, R)) (unitsForm A)
      ((b, a) : (trivial B Rˣ).E) u w = LieGroup.adjoint 𝓘(ℝ, R) Rˣ a⁻¹
        (LieGroup.curvatureForm 𝓘(ℝ, R) 𝓘(ℝ, B) (fun x : B ↦ A x) b u.1 w.1) := by
  have h1 := LieGroup.CurvatureFormSanity.curvatureForm_unitsForm hA a u w
  have h2 := LieGroup.CurvatureFormSanity.curvatureForm_units_apply (R := R)
    (fun x : B ↦ A x) b u.1 w.1
  rw [extDeriv_ofSubsingleton_apply hA] at h2
  have h3 : @id R (LieGroup.adjoint 𝓘(ℝ, R) Rˣ a⁻¹
      (LieGroup.curvatureForm 𝓘(ℝ, R) 𝓘(ℝ, B) (fun x : B ↦ A x) b u.1 w.1)) =
      ((a⁻¹ : Rˣ) : R) * (A' u.1 w.1 - A' w.1 u.1 +
        (A b u.1 * A b w.1 - A b w.1 * A b u.1)) * (a : R) := by
    refine (LieGroup.adjoint_units_apply a⁻¹ _).trans ?_
    rw [inv_inv a]
    exact congrArg (fun q : R ↦ ((a⁻¹ : Rˣ) : R) * q * (a : R)) h2
  exact h1.trans h3.symm

/-- Characterisation (a principal bundle, and the form descends to the base): on the trivial
bundle `B × Rˣ → B` of the units of a normed algebra, every connection is the form
`(u, w) ↦ a⁻¹ w + a⁻¹ (A u) a` of a potential `A` on the base.  Its Chern–Weil form at `(b, a)`
is the pullback by the projection of the Chern–Weil form of the potential at `b`:
`ω(Θ)(v₁, …) = ω(A)(π v₁, …)`.  So it does not depend on `a`, it vanishes when one of the vectors
is tangent to the fibre, and it is the form on the total space to which the form `ω(A)` of the
base pulls back. -/
theorem chernWeilForm_unitsForm [FiniteDimensional ℝ R] {p : ℕ}
    (pol : LieGroup.invariantForms 𝓘(ℝ, R) Rˣ p) {A : B → B →L[ℝ] R} {b : B}
    {A' : B →L[ℝ] B →L[ℝ] R} (hA : HasFDerivAt A A' b) (a : Rˣ) (v : Fin (2 * p) → B × R) :
    LieGroup.invariantForms.chernWeilForm 𝓘(ℝ, R) (𝓘(ℝ, B).prod 𝓘(ℝ, R)) pol (unitsForm A)
      ((b, a) : (trivial B Rˣ).E) v =
      LieGroup.invariantForms.chernWeilForm 𝓘(ℝ, R) 𝓘(ℝ, B) pol (fun x : B ↦ A x) b
        fun i ↦ (v i).1 := by
  have key (u w : B × R) : LieGroup.curvatureForm 𝓘(ℝ, R) (𝓘(ℝ, B).prod 𝓘(ℝ, R)) (unitsForm A)
      ((b, a) : (trivial B Rˣ).E) u w = LieGroup.adjoint 𝓘(ℝ, R) Rˣ a⁻¹
        (LieGroup.curvatureForm 𝓘(ℝ, R) 𝓘(ℝ, B) (fun x : B ↦ A x) b u.1 w.1) :=
    curvatureForm_unitsForm_eq_adjoint hA a u w
  refine (chernWeilForm_apply 𝓘(ℝ, R) pol (unitsForm A) ((b, a) : (trivial B Rˣ).E) v).trans
    (Eq.trans ?_ (chernWeilForm_apply 𝓘(ℝ, R) pol (fun x : B ↦ A x) b fun i ↦ (v i).1).symm)
  congr 1
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  congr 1
  simp only [key]
  exact pol.2.2 a⁻¹ _

/-- The product connection of the trivial bundle of units takes a vector tangent to the
fibre at a point `(b, 1)` to itself. -/
theorem unitsForm_zero_vertical (b : B) (ξ : R) :
    unitsForm (0 : B → B →L[ℝ] R) ((b, 1) : (trivial B Rˣ).E) ((0, ξ) : B × R) = ξ := by
  show unitsFormAt (0 : B → B →L[ℝ] R) ((b, 1) : B × Rˣ) ((0, ξ) : B × R) = ξ
  rw [unitsFormAt_apply]
  simp

/-- Characterisation (`p = 2`, the restriction to a fibre): on the trivial bundle `B × Rˣ → B` of
the units of a normed algebra, the Chern–Simons form of the product connection `Θ = g⁻¹ dg`, which
is flat, is `-⅙ ⟨Θ ∧ [Θ ∧ Θ]⟩`: at a point `(b, 1)`, on three vectors `ξ₀`, `ξ₁`, `ξ₂` tangent to
the fibre, it is `-⅓ (⟨ξ₀, [ξ₁, ξ₂]⟩ - ⟨ξ₁, [ξ₀, ξ₂]⟩ + ⟨ξ₂, [ξ₀, ξ₁]⟩)`, the brackets being
commutators. -/
theorem chernSimonsForm_productConnection_vertical [FiniteDimensional ℝ R]
    (pol : LieGroup.invariantForms 𝓘(ℝ, R) Rˣ 2) (b : B) (ξ₀ ξ₁ ξ₂ : R) :
    (trivial B Rˣ).chernSimonsForm 𝓘(ℝ, R) (𝓘(ℝ, B).prod 𝓘(ℝ, R)) (k := 1)
      (hP := PrincipalBundle.ConnectionSanity.isSmooth_trivialUnits B R) pol
      ⟨unitsForm 0, PrincipalBundle.ConnectionSanity.unitsForm_zero_mem_connections⟩
      ((b, 1) : (trivial B Rˣ).E) ![((0 : B), ξ₀), ((0 : B), ξ₁), ((0 : B), ξ₂)] =
      -(1 / 3) * (pol.1 ![ξ₀, ξ₁ * ξ₂ - ξ₂ * ξ₁] - pol.1 ![ξ₁, ξ₀ * ξ₂ - ξ₂ * ξ₀] +
        pol.1 ![ξ₂, ξ₀ * ξ₁ - ξ₁ * ξ₀]) := by
  have hΩ (v w : B × R) : LieGroup.curvatureForm 𝓘(ℝ, R) (𝓘(ℝ, B).prod 𝓘(ℝ, R))
      (unitsForm (0 : B → B →L[ℝ] R)) ((b, 1) : (trivial B Rˣ).E) v w = 0 :=
    LieGroup.CurvatureFormSanity.curvatureForm_unitsForm_zero _ v w
  have hΘ (η : R) : unitsForm (0 : B → B →L[ℝ] R) ((b, 1) : (trivial B Rˣ).E)
      (((0 : B), η) : B × R) = @id (GroupLieAlgebra 𝓘(ℝ, R) Rˣ) η :=
    unitsForm_zero_vertical b η
  have hz (x : GroupLieAlgebra 𝓘(ℝ, R) Rˣ) : pol.1 ![x, 0] = 0 :=
    MultilinearMap.map_coord_zero _ 1 rfl
  have hbr (x y : GroupLieAlgebra 𝓘(ℝ, R) Rˣ) :
      ⁅x, y⁆ = @id (GroupLieAlgebra 𝓘(ℝ, R) Rˣ) (@id R x * @id R y - @id R y * @id R x) :=
    Units.lie_eq_mul_sub_mul x y
  refine (chernSimonsForm_two_eq 𝓘(ℝ, R) (𝓘(ℝ, B).prod 𝓘(ℝ, R)) (trivial B Rˣ) pol _ _ _).trans ?_
  simp only [Matrix.cons_val]
  rw [hΩ, hΩ, hΩ, hz, hz, hz, hΘ, hΘ, hΘ, hbr, hbr, hbr]
  show 0 - 0 + 0 - 1 / 3 * (pol.1 ![ξ₀, ξ₁ * ξ₂ - ξ₂ * ξ₁] - pol.1 ![ξ₁, ξ₀ * ξ₂ - ξ₂ * ξ₀] +
    pol.1 ![ξ₂, ξ₀ * ξ₁ - ξ₁ * ξ₀]) = _
  ring

/-- The real part of the product of a quaternion with a commutator is minus twice the
triple product of the imaginary parts. -/
theorem re_mul_commutator (a b c : ℍ) :
    (a * (b * c - c * b)).re = -2 * (a.imI * (b.imJ * c.imK - b.imK * c.imJ) +
      a.imJ * (b.imK * c.imI - b.imI * c.imK) + a.imK * (b.imI * c.imJ - b.imJ * c.imI)) := by
  simp only [Quaternion.re_mul, Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub,
    Quaternion.imK_sub, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
  ring

/-- Characterisation (`p = 2`, nonzero quaternions): on the trivial bundle `ℝ × ℍˣ → ℝ`, with the
invariant form `⟨a, b⟩ = Re (a b)`, the Chern–Simons form of the product connection is, on the
vectors tangent to the fibre at a point `(b, 1)`, twice the determinant of their imaginary parts:
twice the volume form of the unit sphere `S³` at `1`. -/
theorem chernSimonsForm_quaternion (b : ℝ) (x y z : ℍ) :
    (trivial ℝ ℍˣ).chernSimonsForm 𝓘(ℝ, ℍ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℍ)) (k := 1)
      (hP := PrincipalBundle.ConnectionSanity.isSmooth_trivialUnits ℝ ℍ)
      ⟨reForm, reForm_mem⟩
      ⟨unitsForm 0, PrincipalBundle.ConnectionSanity.unitsForm_zero_mem_connections⟩
      ((b, 1) : (trivial ℝ ℍˣ).E) ![((0 : ℝ), x), ((0 : ℝ), y), ((0 : ℝ), z)] =
      2 * (x.imI * (y.imJ * z.imK - y.imK * z.imJ) + x.imJ * (y.imK * z.imI - y.imI * z.imK) +
        x.imK * (y.imI * z.imJ - y.imJ * z.imI)) := by
  rw [chernSimonsForm_productConnection_vertical (B := ℝ) (R := ℍ) ⟨reForm, reForm_mem⟩ b x y z]
  show -(1 / 3) * (reForm ![x, y * z - z * y] - reForm ![y, x * z - z * x] +
    reForm ![z, x * y - y * x]) = _
  rw [reForm_apply, reForm_apply, reForm_apply]
  show -(1 / 3) * ((x * (y * z - z * y)).re - (y * (x * z - z * x)).re +
    (z * (x * y - y * x)).re) = _
  rw [re_mul_commutator, re_mul_commutator, re_mul_commutator]
  ring

/-- Test (`p = 2`, a value): on the trivial bundle `ℝ × ℍˣ → ℝ` of the nonzero quaternions, with
the invariant form `⟨a, b⟩ = Re (a b)`, the Chern–Simons form of the product connection at a point
`(b, 1)`, on the vectors `i`, `j`, `k` tangent to the fibre, is `-⅓ (3 ⟨i, [j, k]⟩) = 2`.  With
the two ends of the segment exchanged it is `-2`, and without the bracket term it is `0`. -/
theorem chernSimonsForm_quaternion_test (b : ℝ) :
    (trivial ℝ ℍˣ).chernSimonsForm 𝓘(ℝ, ℍ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℍ)) (k := 1)
      (hP := PrincipalBundle.ConnectionSanity.isSmooth_trivialUnits ℝ ℍ)
      ⟨reForm, reForm_mem⟩
      ⟨unitsForm 0, PrincipalBundle.ConnectionSanity.unitsForm_zero_mem_connections⟩
      ((b, 1) : (trivial ℝ ℍˣ).E)
      ![((0 : ℝ), (⟨0, 1, 0, 0⟩ : ℍ)), ((0 : ℝ), (⟨0, 0, 1, 0⟩ : ℍ)),
        ((0 : ℝ), (⟨0, 0, 0, 1⟩ : ℍ))] = 2 := by
  refine (chernSimonsForm_quaternion b ⟨0, 1, 0, 0⟩ ⟨0, 0, 1, 0⟩ ⟨0, 0, 0, 1⟩).trans ?_
  norm_num

end TrivialUnits

section FourSpace

/-- The bilinear map `(y, w) ↦ y₀ w₁ + y₂ w₃` on `ℝ⁴`: as a function of `y` it is the one-form
`y₀ dx₁ + y₂ dx₃`, whose exterior derivative is `dx₀ ∧ dx₁ + dx₂ ∧ dx₃`. -/
def fourForm : ℝ × ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ × ℝ →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)).smulRight
      ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ))) +
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)))).smulRight
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ))))

theorem fourForm_apply (y w : ℝ × ℝ × ℝ × ℝ) :
    fourForm y w = y.1 * w.2.1 + y.2.2.1 * w.2.2.2 :=
  rfl

/-- The curvature of the one-form `y₀ dx₁ + y₂ dx₃` on `ℝ⁴`, with values in the Lie
algebra of `ℝˣ`, is `dx₀ ∧ dx₁ + dx₂ ∧ dx₃`. -/
theorem curvatureForm_fourForm (y u w : ℝ × ℝ × ℝ × ℝ) :
    LieGroup.curvatureForm (G := ℝˣ) 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) (fun x ↦ fourForm x) y u w =
      @id (GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ)
        (u.1 * w.2.1 - w.1 * u.2.1 + (u.2.2.1 * w.2.2.2 - w.2.2.1 * u.2.2.2)) := by
  have h := LieGroup.CurvatureFormSanity.curvatureForm_units_apply (R := ℝ)
    (fun x : ℝ × ℝ × ℝ × ℝ ↦ fourForm x) y u w
  rw [extDeriv_ofSubsingleton_apply fourForm.hasFDerivAt, mul_comm, sub_self, add_zero,
    fourForm_apply, fourForm_apply] at h
  refine h.trans ?_
  show _ = u.1 * w.2.1 - w.1 * u.2.1 + (u.2.2.1 * w.2.2.2 - w.2.2.1 * u.2.2.2)
  ring

/-- Test (`p = 2`, the factor `2⁻ᵖ` and the twenty-four permutations): for the one-form
`Θ = x₀ dx₁ + x₂ dx₃` on `ℝ⁴` with values in the Lie algebra of `ℝˣ`, whose curvature is
`Ω = dx₀ ∧ dx₁ + dx₂ ∧ dx₃`, the Chern–Weil form of degree four is
`⟨Ω ∧ Ω⟩ = 2 ⟨1, 1⟩ dx₀ ∧ dx₁ ∧ dx₂ ∧ dx₃`.  The unnormalised alternation gives `8 ⟨1, 1⟩`, and the
factor `1 / (2p)!` gives `⅓ ⟨1, 1⟩`. -/
theorem chernWeilForm_fourForm_test (pol : LieGroup.invariantForms 𝓘(ℝ, ℝ) ℝˣ 2)
    (y : ℝ × ℝ × ℝ × ℝ) :
    LieGroup.invariantForms.chernWeilForm 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) pol (fun x ↦ fourForm x) y
      ![((1 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ)), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)] =
      2 * pol.1 ![(1 : ℝ), (1 : ℝ)] := by
  have hz (x : GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ) : pol.1 ![(0 : GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ), x] = 0 :=
    MultilinearMap.map_coord_zero _ 0 rfl
  have h01 : LieGroup.curvatureForm (G := ℝˣ) 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) (fun x ↦ fourForm x) y
      ((1 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ)) (0, 1, 0, 0) =
      @id (GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ) (1 : ℝ) :=
    (curvatureForm_fourForm y _ _).trans
      (show ((1 : ℝ) * 1 - 0 * 0 + (0 * 0 - 0 * 0) : ℝ) = 1 by norm_num)
  have h23 : LieGroup.curvatureForm (G := ℝˣ) 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) (fun x ↦ fourForm x) y
      ((0 : ℝ), (0 : ℝ), (1 : ℝ), (0 : ℝ)) (0, 0, 0, 1) =
      @id (GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ) (1 : ℝ) :=
    (curvatureForm_fourForm y _ _).trans
      (show ((0 : ℝ) * 0 - 0 * 0 + (1 * 1 - 0 * 0) : ℝ) = 1 by norm_num)
  have h02 : LieGroup.curvatureForm (G := ℝˣ) 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) (fun x ↦ fourForm x) y
      ((1 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ)) (0, 0, 1, 0) = 0 :=
    (curvatureForm_fourForm y _ _).trans
      (show ((1 : ℝ) * 0 - 0 * 0 + (0 * 0 - 1 * 0) : ℝ) = 0 by norm_num)
  have h03 : LieGroup.curvatureForm (G := ℝˣ) 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) (fun x ↦ fourForm x) y
      ((1 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ)) (0, 0, 0, 1) = 0 :=
    (curvatureForm_fourForm y _ _).trans
      (show ((1 : ℝ) * 0 - 0 * 0 + (0 * 1 - 0 * 0) : ℝ) = 0 by norm_num)
  refine (chernWeilForm_two 𝓘(ℝ, ℝ) pol _ y _).trans ?_
  simp only [Matrix.cons_val]
  rw [h01, h23, h02, h03, hz, hz]
  show 2 * (pol.1 ![(1 : ℝ), (1 : ℝ)] - 0 + 0) = _
  ring

end FourSpace

section Product

open LieGroup.Sanity
open scoped Quaternion

/-- Test (the product of curvatures, the slots): for the one-form `x dy` on the plane with
values in the Lie algebra of `ℝˣ`, whose curvature is `dx ∧ dy`, the product of two curvatures
on `(e₁, e₂, e₁, e₂)` is `⟨Ω(e₁, e₂), Ω(e₁, e₂)⟩ = ⟨1, 1⟩`: the slots are paired as `(v₀, v₁)`
and `(v₂, v₃)`.  Paired as `(v₀, v₂)` and `(v₁, v₃)` they would give `⟨Ω(e₁, e₁), Ω(e₂, e₂)⟩`,
which is `0`. -/
theorem chernWeilProduct_planeForm (pol : LieGroup.invariantForms 𝓘(ℝ, ℝ) ℝˣ 2) (p : ℝ × ℝ) :
    LieGroup.chernWeilProduct 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) pol LieGroup.planeForm p
      ![(1, 0), (0, 1), (1, 0), (0, 1)] = pol.1 ![(1 : ℝ), (1 : ℝ)] := by
  have h : LieGroup.curvatureForm 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) LieGroup.planeForm p (1, 0) (0, 1) =
      @id (GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ) (1 : ℝ) :=
    (LieGroup.CurvatureFormSanity.curvatureForm_planeForm p (1, 0) (0, 1)).trans
      (show ((1 : ℝ) * 1 - 0 * 0 : ℝ) = 1 by norm_num)
  refine (chernWeilProduct_two_apply 𝓘(ℝ, ℝ) pol _ p _).trans ?_
  simp only [Matrix.cons_val]
  rw [h]
  rfl

/-- Test (the product of curvatures, the bracket): the constant one-form `i dx + j dy` on the
plane with values in the quaternions, the Lie algebra of the group of non-zero quaternions, is
closed, and its curvature on the coordinate vectors is the bracket `[i, j] = 2k`, with no factor
one half.  So the product of two curvatures on `(e₁, e₂, e₁, e₂)` is `⟨2k, 2k⟩`. -/
theorem chernWeilProduct_quaternionConstForm
    (pol : LieGroup.invariantForms 𝓘(ℝ, ℍ[ℝ]) (ℍ[ℝ])ˣ 2) (p : ℝ × ℝ) :
    LieGroup.chernWeilProduct 𝓘(ℝ, ℍ[ℝ]) 𝓘(ℝ, ℝ × ℝ) pol LieGroup.quaternionConstForm p
      ![(1, 0), (0, 1), (1, 0), (0, 1)] =
      pol.1 ![Quaternion.ofFour 0 0 0 2, Quaternion.ofFour 0 0 0 2] := by
  have h : LieGroup.curvatureForm 𝓘(ℝ, ℍ[ℝ]) 𝓘(ℝ, ℝ × ℝ) LieGroup.quaternionConstForm p (1, 0)
      (0, 1) = @id (GroupLieAlgebra 𝓘(ℝ, ℍ[ℝ]) (ℍ[ℝ])ˣ) (Quaternion.ofFour 0 0 0 2) :=
    LieGroup.CurvatureFormSanity.curvatureForm_quaternionConstForm p
  refine (chernWeilProduct_two_apply 𝓘(ℝ, ℍ[ℝ]) pol _ p _).trans ?_
  simp only [Matrix.cons_val]
  rw [h]
  rfl

/-- Test (a value): with the invariant form `⟨a, b⟩ = Re (a b)` of the quaternions, the product
of two curvatures of `i dx + j dy` on `(e₁, e₂, e₁, e₂)` is `Re ((2k)²) = -4`.  With a factor one
half on the bracket it would be `Re (k²) = -1`. -/
theorem chernWeilProduct_quaternionConstForm_test (p : ℝ × ℝ) :
    LieGroup.chernWeilProduct 𝓘(ℝ, ℍ[ℝ]) 𝓘(ℝ, ℝ × ℝ) ⟨reForm, reForm_mem⟩
      LieGroup.quaternionConstForm p ![(1, 0), (0, 1), (1, 0), (0, 1)] = -4 := by
  rw [chernWeilProduct_quaternionConstForm]
  show reForm ![Quaternion.ofFour 0 0 0 2, Quaternion.ofFour 0 0 0 2] = -4
  rw [reForm_apply]
  simp [Quaternion.re_mul]
  norm_num

end Product

section Pair

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {HX : Type}
  [TopologicalSpace HX] {J : ModelWithCorners ℝ F HX} {X : Type} [TopologicalSpace X]
  [ChartedSpace HX X] [IsManifold J ∞ X]
  {𝒜 : AffineSubspace ℝ (∀ x : X, TangentSpace J x →L[ℝ] GroupLieAlgebra I G)}

omit [LieGroup I ∞ G] in
/-- The segment form between two one-forms that are smooth on the tangent bundle is
smooth on the tangent bundle of `ℝ × X`. -/
theorem contMDiff_universalConnectionSegment (Θ₀ Θ₁ : 𝒜)
    (h₀ : ContMDiff J.tangent 𝓘(ℝ, E) ∞ fun v : TangentBundle J X ↦ @id E (Θ₀.1 v.1 v.2))
    (h₁ : ContMDiff J.tangent 𝓘(ℝ, E) ∞ fun v : TangentBundle J X ↦ @id E (Θ₁.1 v.1 v.2)) :
    ContMDiff (𝓘(ℝ, ℝ).prod J).tangent 𝓘(ℝ, E) ∞
      fun v : TangentBundle (𝓘(ℝ, ℝ).prod J) (ℝ × X) ↦
        @id E (LieGroup.universalConnectionSegment Θ₀ Θ₁ v.1 v.2) := by
  have hsnd : ContMDiff (𝓘(ℝ, ℝ).prod J).tangent J.tangent ∞
      (tangentMap (𝓘(ℝ, ℝ).prod J) J (Prod.snd : ℝ × X → X)) :=
    (contMDiff_snd (n := ∞)).contMDiff_tangentMap (m := ∞) (by simp)
  have hs : ContMDiff (𝓘(ℝ, ℝ).prod J).tangent 𝓘(ℝ, ℝ) ∞
      fun v : TangentBundle (𝓘(ℝ, ℝ).prod J) (ℝ × X) ↦ v.1.1 :=
    contMDiff_fst.comp (contMDiff_proj (TangentSpace (𝓘(ℝ, ℝ).prod J)))
  have hm (q : ℝ × X) (w : TangentSpace (𝓘(ℝ, ℝ).prod J) q) :
      mfderiv (𝓘(ℝ, ℝ).prod J) J Prod.snd q w = (w : ℝ × F).2 := by
    rw [mfderiv_snd]; rfl
  have key : (fun v : TangentBundle (𝓘(ℝ, ℝ).prod J) (ℝ × X) ↦
      @id E (LieGroup.universalConnectionSegment Θ₀ Θ₁ v.1 v.2)) =
      fun v ↦ (1 - v.1.1) • (fun w : TangentBundle J X ↦ @id E (Θ₀.1 w.1 w.2))
          (tangentMap (𝓘(ℝ, ℝ).prod J) J Prod.snd v) +
        v.1.1 • (fun w : TangentBundle J X ↦ @id E (Θ₁.1 w.1 w.2))
          (tangentMap (𝓘(ℝ, ℝ).prod J) J Prod.snd v) := by
    funext v
    show @id E ((AffineMap.lineMap Θ₀.1 Θ₁.1 v.1.1 :
          ∀ x : X, TangentSpace J x →L[ℝ] GroupLieAlgebra I G) v.1.2 (v.2 : ℝ × F).2) =
      (1 - v.1.1) • @id E (Θ₀.1 v.1.2 (mfderiv (𝓘(ℝ, ℝ).prod J) J Prod.snd v.1 v.2)) +
        v.1.1 • @id E (Θ₁.1 v.1.2 (mfderiv (𝓘(ℝ, ℝ).prod J) J Prod.snd v.1 v.2))
    rw [hm, AffineMap.lineMap_apply_module]
    rfl
  rw [key]
  exact ((contMDiff_const.sub hs).smul (h₀.comp hsnd)).add (hs.smul (h₁.comp hsnd))

/-- Test (`p = 1`): `α(Θ₀, Θ₁) = ⟨Θ₁ - Θ₀⟩` for two smooth one-forms on a manifold, that is
`α(Θ₀, Θ₁)_x(v) = ⟨Θ₁(v) - Θ₀(v)⟩`. -/
theorem chernSimonsForm_one_eq_sub [FiniteDimensional ℝ E]
    (pol : LieGroup.invariantForms I G 1) (Θ₀ Θ₁ : 𝒜)
    (h₀ : ContMDiff J.tangent 𝓘(ℝ, E) ∞ fun v : TangentBundle J X ↦ @id E (Θ₀.1 v.1 v.2))
    (h₁ : ContMDiff J.tangent 𝓘(ℝ, E) ∞ fun v : TangentBundle J X ↦ @id E (Θ₁.1 v.1 v.2))
    (x : X) (v : TangentSpace J x) :
    LieGroup.chernSimonsForm (k := 0) pol Θ₀ Θ₁ x ![v] = pol.1 ![Θ₁.1 x v - Θ₀.1 x v] := by
  have hd (s : ℝ) : DifferentiableWithinAt ℝ (LieGroup.formInChart I (𝓘(ℝ, ℝ).prod J)
      (LieGroup.universalConnectionSegment Θ₀ Θ₁) (s, x)) (range (𝓘(ℝ, ℝ).prod J))
      (extChartAt (𝓘(ℝ, ℝ).prod J) (s, x) (s, x)) :=
    ((ChernSimonsFormFurtherChecks.contDiffWithinAt_formInChart I _
      (contMDiff_universalConnectionSegment I Θ₀ Θ₁ h₀ h₁) (s, x)
        (mem_extChartAt_target _)).differentiableWithinAt (by simp)).mono_of_mem_nhdsWithin
          (extChartAt_target_mem_nhdsWithin _)
  refine chernSimonsForm_eq_of_forall I pol Θ₀ Θ₁ x
    (fun w : Fin (2 * 0 + 1) → F ↦ pol.1 ![Θ₁.1 x (w 0) - Θ₀.1 x (w 0)]) (fun s _ w ↦ ?_) ![v]
  rw [chernWeilForm_one]
  exact congrArg (fun a ↦ pol.1 ![a]) (curvatureForm_segment I Θ₀ Θ₁ s x (hd s) (w 0))

/-- `∫₀¹ 2 ((1 - s) x₀ + s x₁ + (s² - s) y) ds = x₀ + x₁ - y / 3`. -/
theorem integral_two_mul_lineMap (x₀ x₁ y : ℝ) :
    ∫ s in (0 : ℝ)..1, 2 * ((1 - s) * x₀ + s * x₁ + (s ^ 2 - s) * y) =
      x₀ + x₁ - 1 / 3 * y := by
  have h (s : ℝ) : HasDerivAt
      (fun s : ℝ ↦ x₀ * (2 * s - s ^ 2) + x₁ * s ^ 2 + y * (2 * s ^ 3 / 3 - s ^ 2))
      (2 * ((1 - s) * x₀ + s * x₁ + (s ^ 2 - s) * y)) s := by
    have h1 : HasDerivAt (fun s : ℝ ↦ s) 1 s := hasDerivAt_id s
    have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * s) s := by
      simpa using hasDerivAt_pow 2 s
    have h3 : HasDerivAt (fun s : ℝ ↦ s ^ 3) (3 * s ^ 2) s := by
      simpa using hasDerivAt_pow 3 s
    have key : HasDerivAt
        (fun s : ℝ ↦ x₀ * (2 * s - s ^ 2) + x₁ * s ^ 2 + y * (2 * s ^ 3 / 3 - s ^ 2))
        (x₀ * (2 * 1 - 2 * s) + x₁ * (2 * s) + y * (2 * (3 * s ^ 2) / 3 - 2 * s)) s :=
      ((((h1.const_mul 2).sub h2).const_mul x₀).add (h2.const_mul x₁)).add
        ((((h3.const_mul 2).div_const 3).sub h2).const_mul y)
    exact key.congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ h s)
    (Continuous.intervalIntegrable (by fun_prop) 0 1)]
  ring

/-- The curvature along the segment between two one-forms whose chart expressions are
differentiable at `x`: with `a = Θ₁ - Θ₀`,
`Ω((1 - s) Θ₀ + s Θ₁) = (1 - s) Ω(Θ₀) + s Ω(Θ₁) + (s² - s) [a, a]`. -/
theorem curvatureForm_lineMap [FiniteDimensional ℝ E] (s : ℝ)
    (Θ₀ Θ₁ : ∀ x : X, TangentSpace J x →L[ℝ] GroupLieAlgebra I G) (x : X)
    (h₀ : DifferentiableWithinAt ℝ (LieGroup.formInChart I J Θ₀ x) (range J) (extChartAt J x x))
    (h₁ : DifferentiableWithinAt ℝ (LieGroup.formInChart I J Θ₁ x) (range J) (extChartAt J x x))
    (v w : TangentSpace J x) :
    LieGroup.curvatureForm I J ((1 - s) • Θ₀ + s • Θ₁) x v w =
      (1 - s) • LieGroup.curvatureForm I J Θ₀ x v w + s • LieGroup.curvatureForm I J Θ₁ x v w +
        (s ^ 2 - s) • ⁅Θ₁ x v - Θ₀ x v, Θ₁ x w - Θ₀ x w⁆ := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have : LieGroup I (minSmoothness ℝ 3) G :=
    LieGroup.of_le (n := ∞) (by rw [minSmoothness_of_isRCLikeNormedField]; norm_cast)
  have hu : UniqueDiffWithinAt ℝ (range J) (extChartAt J x x) :=
    J.uniqueDiffOn _ (extChartAt_target_subset_range x (mem_extChartAt_target x))
  have h1 : extDerivWithin (LieGroup.formInChart I J ((1 - s) • Θ₀ + s • Θ₁) x) (range J)
      (extChartAt J x x) =
      (1 - s) • extDerivWithin (LieGroup.formInChart I J Θ₀ x) (range J) (extChartAt J x x) +
        s • extDerivWithin (LieGroup.formInChart I J Θ₁ x) (range J) (extChartAt J x x) := by
    rw [LieGroup.formInChart_add, LieGroup.formInChart_smul, LieGroup.formInChart_smul,
      extDerivWithin_add hu (h₀.const_smul (1 - s)) (h₁.const_smul s),
      extDerivWithin_smul (1 - s) _ hu, extDerivWithin_smul s _ hu]
  show @id (GroupLieAlgebra I G) (extDerivWithin
      (LieGroup.formInChart I J ((1 - s) • Θ₀ + s • Θ₁) x) (range J)
      (extChartAt J x x) ![v, w]) + ⁅(1 - s) • Θ₀ x v + s • Θ₁ x v,
        (1 - s) • Θ₀ x w + s • Θ₁ x w⁆ =
    (1 - s) • (@id (GroupLieAlgebra I G) (extDerivWithin (LieGroup.formInChart I J Θ₀ x) (range J)
      (extChartAt J x x) ![v, w]) + ⁅Θ₀ x v, Θ₀ x w⁆) +
    s • (@id (GroupLieAlgebra I G) (extDerivWithin (LieGroup.formInChart I J Θ₁ x) (range J)
      (extChartAt J x x) ![v, w]) + ⁅Θ₁ x v, Θ₁ x w⁆) +
    (s ^ 2 - s) • ⁅Θ₁ x v - Θ₀ x v, Θ₁ x w - Θ₀ x w⁆
  rw [h1]
  show (1 - s) • @id (GroupLieAlgebra I G) (extDerivWithin (LieGroup.formInChart I J Θ₀ x)
      (range J) (extChartAt J x x) ![v, w]) +
    s • @id (GroupLieAlgebra I G) (extDerivWithin (LieGroup.formInChart I J Θ₁ x) (range J)
      (extChartAt J x x) ![v, w]) + ⁅(1 - s) • Θ₀ x v + s • Θ₁ x v,
        (1 - s) • Θ₀ x w + s • Θ₁ x w⁆ = _
  simp only [add_lie, lie_add, smul_lie, lie_smul, sub_lie, lie_sub, smul_add, smul_sub,
    smul_smul]
  module

omit [LieGroup I ∞ G] [IsManifold J ∞ X] in
/-- At a point `x`, the segment form at `(s, x)` is continuous in `s` for the operator
norm. -/
theorem continuous_universalConnectionSegment (Θ₀ Θ₁ : 𝒜) (x : X) :
    Continuous fun s : ℝ ↦ @id ((ℝ × F) →L[ℝ] E)
      (LieGroup.universalConnectionSegment Θ₀ Θ₁ (s, x)) := by
  have h (s : ℝ) : @id ((ℝ × F) →L[ℝ] E) (LieGroup.universalConnectionSegment Θ₀ Θ₁ (s, x)) =
      (1 - s) • ((Θ₀.1 x : F →L[ℝ] E) ∘L ContinuousLinearMap.snd ℝ ℝ F) +
        s • ((Θ₁.1 x : F →L[ℝ] E) ∘L ContinuousLinearMap.snd ℝ ℝ F) := by
    refine ContinuousLinearMap.ext fun u ↦ ?_
    show (AffineMap.lineMap Θ₀.1 Θ₁.1 s :
        ∀ x : X, TangentSpace J x →L[ℝ] GroupLieAlgebra I G) x u.2 =
      (1 - s) • Θ₀.1 x u.2 + s • Θ₁.1 x u.2
    rw [AffineMap.lineMap_apply_module]
    rfl
  rw [funext h]
  exact ((continuous_const.sub continuous_id).smul continuous_const).add
    (continuous_id.smul continuous_const)

/-- Test (`p = 2`, the transgression formula): for two smooth one-forms with curvatures `Ω₀`
and `Ω₁`, and `a = Θ₁ - Θ₀`, `α(Θ₀, Θ₁) = ⟨a ∧ (Ω₀ + Ω₁)⟩ - ⅙ ⟨a ∧ [a ∧ a]⟩`, that is
`α(Θ₀, Θ₁)(v₀, v₁, v₂) = ⟨a v₀, (Ω₀ + Ω₁)(v₁, v₂)⟩ - ⟨a v₁, (Ω₀ + Ω₁)(v₀, v₂)⟩ +
⟨a v₂, (Ω₀ + Ω₁)(v₀, v₁)⟩ - ⅓ (⟨a v₀, [a v₁, a v₂]⟩ - ⟨a v₁, [a v₀, a v₂]⟩ +
⟨a v₂, [a v₀, a v₁]⟩)`. -/
theorem chernSimonsForm_two_eq_sub [FiniteDimensional ℝ E]
    (pol : LieGroup.invariantForms I G 2) (Θ₀ Θ₁ : 𝒜)
    (h₀ : ContMDiff J.tangent 𝓘(ℝ, E) ∞ fun v : TangentBundle J X ↦ @id E (Θ₀.1 v.1 v.2))
    (h₁ : ContMDiff J.tangent 𝓘(ℝ, E) ∞ fun v : TangentBundle J X ↦ @id E (Θ₁.1 v.1 v.2))
    (x : X) (v : Fin 3 → TangentSpace J x) :
    LieGroup.chernSimonsForm (k := 1) pol Θ₀ Θ₁ x v =
      pol.1 ![Θ₁.1 x (v 0) - Θ₀.1 x (v 0), LieGroup.curvatureForm I J Θ₀.1 x (v 1) (v 2) +
          LieGroup.curvatureForm I J Θ₁.1 x (v 1) (v 2)] -
        pol.1 ![Θ₁.1 x (v 1) - Θ₀.1 x (v 1), LieGroup.curvatureForm I J Θ₀.1 x (v 0) (v 2) +
          LieGroup.curvatureForm I J Θ₁.1 x (v 0) (v 2)] +
        pol.1 ![Θ₁.1 x (v 2) - Θ₀.1 x (v 2), LieGroup.curvatureForm I J Θ₀.1 x (v 0) (v 1) +
          LieGroup.curvatureForm I J Θ₁.1 x (v 0) (v 1)] -
      1 / 3 * (pol.1 ![Θ₁.1 x (v 0) - Θ₀.1 x (v 0),
          ⁅Θ₁.1 x (v 1) - Θ₀.1 x (v 1), Θ₁.1 x (v 2) - Θ₀.1 x (v 2)⁆] -
        pol.1 ![Θ₁.1 x (v 1) - Θ₀.1 x (v 1),
          ⁅Θ₁.1 x (v 0) - Θ₀.1 x (v 0), Θ₁.1 x (v 2) - Θ₀.1 x (v 2)⁆] +
        pol.1 ![Θ₁.1 x (v 2) - Θ₀.1 x (v 2),
          ⁅Θ₁.1 x (v 0) - Θ₀.1 x (v 0), Θ₁.1 x (v 1) - Θ₀.1 x (v 1)⁆]) := by
  have hseg := contMDiff_universalConnectionSegment I Θ₀ Θ₁ h₀ h₁
  have hd (s : ℝ) : DifferentiableWithinAt ℝ (LieGroup.formInChart I (𝓘(ℝ, ℝ).prod J)
      (LieGroup.universalConnectionSegment Θ₀ Θ₁) (s, x)) (range (𝓘(ℝ, ℝ).prod J))
      (extChartAt (𝓘(ℝ, ℝ).prod J) (s, x) (s, x)) :=
    ((ChernSimonsFormFurtherChecks.contDiffWithinAt_formInChart I _ hseg (s, x)
      (mem_extChartAt_target _)).differentiableWithinAt (by simp)).mono_of_mem_nhdsWithin
        (extChartAt_target_mem_nhdsWithin _)
  have hi := (ChernSimonsFormFurtherChecks.continuous_chernWeilIntegrand I pol _ hseg x
    (continuous_universalConnectionSegment I Θ₀ Θ₁ x)).intervalIntegrable (μ := volume) 0 1
  have hx₀ := LieGroup.differentiableWithinAt_formInChart h₀ x
  have hx₁ := LieGroup.differentiableWithinAt_formInChart h₁ x
  have hadd (a b c : GroupLieAlgebra I G) : pol.1 ![a, b + c] = pol.1 ![a, b] + pol.1 ![a, c] := by
    have h := invariantForm_two_add_smul I pol a b c 1 1
    rwa [one_smul, one_smul, one_mul, one_mul] at h
  have hlin (a b c d : GroupLieAlgebra I G) (r t u : ℝ) :
      pol.1 ![a, r • b + t • c + u • d] =
        r * pol.1 ![a, b] + t * pol.1 ![a, c] + u * pol.1 ![a, d] := by
    have h := invariantForm_two_add_smul I pol a (r • b + t • c) d 1 u
    rwa [one_smul, one_mul, invariantForm_two_add_smul] at h
  refine (chernSimonsForm_apply I pol Θ₀ Θ₁ x v hi).trans ?_
  refine ((intervalIntegral.integral_congr (g := fun s : ℝ ↦
    2 * ((1 - s) * (pol.1 ![Θ₁.1 x (v 0) - Θ₀.1 x (v 0),
          LieGroup.curvatureForm I J Θ₀.1 x (v 1) (v 2)] -
        pol.1 ![Θ₁.1 x (v 1) - Θ₀.1 x (v 1), LieGroup.curvatureForm I J Θ₀.1 x (v 0) (v 2)] +
        pol.1 ![Θ₁.1 x (v 2) - Θ₀.1 x (v 2), LieGroup.curvatureForm I J Θ₀.1 x (v 0) (v 1)]) +
      s * (pol.1 ![Θ₁.1 x (v 0) - Θ₀.1 x (v 0),
          LieGroup.curvatureForm I J Θ₁.1 x (v 1) (v 2)] -
        pol.1 ![Θ₁.1 x (v 1) - Θ₀.1 x (v 1), LieGroup.curvatureForm I J Θ₁.1 x (v 0) (v 2)] +
        pol.1 ![Θ₁.1 x (v 2) - Θ₀.1 x (v 2), LieGroup.curvatureForm I J Θ₁.1 x (v 0) (v 1)]) +
      (s ^ 2 - s) * (pol.1 ![Θ₁.1 x (v 0) - Θ₀.1 x (v 0),
          ⁅Θ₁.1 x (v 1) - Θ₀.1 x (v 1), Θ₁.1 x (v 2) - Θ₀.1 x (v 2)⁆] -
        pol.1 ![Θ₁.1 x (v 1) - Θ₀.1 x (v 1),
          ⁅Θ₁.1 x (v 0) - Θ₀.1 x (v 0), Θ₁.1 x (v 2) - Θ₀.1 x (v 2)⁆] +
        pol.1 ![Θ₁.1 x (v 2) - Θ₀.1 x (v 2),
          ⁅Θ₁.1 x (v 0) - Θ₀.1 x (v 0), Θ₁.1 x (v 1) - Θ₀.1 x (v 1)⁆]))) fun s _ ↦ ?_).trans
    (integral_two_mul_lineMap _ _ _)).trans ?_
  · beta_reduce
    rw [chernWeilForm_two_segment I pol Θ₀ Θ₁ s x (hd s) v,
      curvatureForm_lineMap I s Θ₀.1 Θ₁.1 x hx₀ hx₁, curvatureForm_lineMap I s Θ₀.1 Θ₁.1 x hx₀ hx₁,
      curvatureForm_lineMap I s Θ₀.1 Θ₁.1 x hx₀ hx₁, hlin, hlin, hlin]
    ring
  · rw [hadd, hadd, hadd]
    ring

end Pair

section PairOfConnections

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type}
  [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H') {M : Type} [TopologicalSpace M]
  {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} [ChartedSpace HM M] [IsManifold IM ∞ M]
  (P : PrincipalBundle.{0} G M) [ChartedSpace H' P.E] [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth IM I I'}

/-- Test (`p = 1`, the source's setting): for two connections `Θ₀`, `Θ₁` of a smooth principal
bundle, in the affine space of its connections, `α(Θ₀, Θ₁) = ⟨Θ₁ - Θ₀⟩`. -/
theorem chernSimonsForm_connections_one_eq [FiniteDimensional ℝ E]
    (pol : LieGroup.invariantForms I G 1) (Θ₀ Θ₁ : P.connections I I' hP) (p : P.E)
    (v : TangentSpace I' p) :
    LieGroup.chernSimonsForm (k := 0) pol Θ₀ Θ₁ p ![v] = pol.1 ![Θ₁.1 p v - Θ₀.1 p v] :=
  chernSimonsForm_one_eq_sub I pol Θ₀ Θ₁
    (Θ₀.2 : P.IsConnection I I' hP Θ₀.1).contMDiff (Θ₁.2 : P.IsConnection I I' hP Θ₁.1).contMDiff
    p v

/-- Degenerate (`p = 1`): `α(Θ, Θ) = 0` for a connection `Θ`. -/
theorem chernSimonsForm_connections_one_self [FiniteDimensional ℝ E]
    (pol : LieGroup.invariantForms I G 1) (Θ : P.connections I I' hP) (p : P.E)
    (v : TangentSpace I' p) :
    LieGroup.chernSimonsForm (k := 0) pol Θ Θ p ![v] = 0 := by
  rw [chernSimonsForm_connections_one_eq, sub_self]
  exact pol.1.map_coord_zero 0 rfl

omit [IsManifold I' ∞ P.E] [IsManifold IM ∞ M] in
/-- An invariant form of degree one is additive. -/
theorem invariantForm_one_sub (pol : LieGroup.invariantForms I G 1) (a b : GroupLieAlgebra I G) :
    pol.1 ![a - b] = pol.1 ![a] - pol.1 ![b] := by
  have h (c : GroupLieAlgebra I G) : Function.update ![a] 0 c = ![c] := by
    funext i
    fin_cases i
    simp
  have := pol.1.map_update_sub ![a] 0 a b
  rwa [h, h, h] at this

/-- Characterisation (`p = 1`, the order of the pair): `α(Θ₁, Θ₀) = -α(Θ₀, Θ₁)`. -/
theorem chernSimonsForm_connections_one_swap [FiniteDimensional ℝ E]
    (pol : LieGroup.invariantForms I G 1) (Θ₀ Θ₁ : P.connections I I' hP) (p : P.E)
    (v : TangentSpace I' p) :
    LieGroup.chernSimonsForm (k := 0) pol Θ₁ Θ₀ p ![v] =
      -LieGroup.chernSimonsForm (k := 0) pol Θ₀ Θ₁ p ![v] := by
  rw [chernSimonsForm_connections_one_eq, chernSimonsForm_connections_one_eq,
    invariantForm_one_sub, invariantForm_one_sub, neg_sub]

/-- Property (`p = 1`, three connections): `α(Θ₀, Θ₂) = α(Θ₀, Θ₁) + α(Θ₁, Θ₂)`. -/
theorem chernSimonsForm_connections_one_add [FiniteDimensional ℝ E]
    (pol : LieGroup.invariantForms I G 1) (Θ₀ Θ₁ Θ₂ : P.connections I I' hP) (p : P.E)
    (v : TangentSpace I' p) :
    LieGroup.chernSimonsForm (k := 0) pol Θ₀ Θ₂ p ![v] =
      LieGroup.chernSimonsForm (k := 0) pol Θ₀ Θ₁ p ![v] +
        LieGroup.chernSimonsForm (k := 0) pol Θ₁ Θ₂ p ![v] := by
  rw [chernSimonsForm_connections_one_eq, chernSimonsForm_connections_one_eq,
    chernSimonsForm_connections_one_eq, invariantForm_one_sub, invariantForm_one_sub,
    invariantForm_one_sub]
  ring

/-- Property (`p = 1`, the form is horizontal): `α(Θ₀, Θ₁)` vanishes on the vector of the fibre
through `p` generated by an element `ξ` of the Lie algebra, on which both connections are `ξ`. -/
theorem chernSimonsForm_connections_one_vertical [FiniteDimensional ℝ E]
    (pol : LieGroup.invariantForms I G 1) (Θ₀ Θ₁ : P.connections I I' hP) (p : P.E)
    (ξ : GroupLieAlgebra I G) :
    LieGroup.chernSimonsForm (k := 0) pol Θ₀ Θ₁ p
      ![mfderiv I I' (fun a : G ↦ op a • p) 1 ξ] = 0 := by
  refine (chernSimonsForm_connections_one_eq I I' P pol Θ₀ Θ₁ p _).trans
    ((congrArg₂ (fun a b ↦ pol.1 ![a - b])
      ((Θ₁.2 : P.IsConnection I I' hP Θ₁.1).vertical p ξ)
      ((Θ₀.2 : P.IsConnection I I' hP Θ₀.1).vertical p ξ)).trans ?_)
  rw [sub_self]
  exact pol.1.map_coord_zero 0 rfl

/-- Property (`p = 1`, the form is invariant): `R_g^*α(Θ₀, Θ₁) = α(Θ₀, Θ₁)` for every `g` of the
group.  Being horizontal and invariant, the form on the total space is the pullback of a form on
the base, the form `α(Θ₀, Θ₁)` of the source. -/
theorem chernSimonsForm_connections_one_smul [FiniteDimensional ℝ E]
    (pol : LieGroup.invariantForms I G 1) (Θ₀ Θ₁ : P.connections I I' hP) (g : G) (p : P.E)
    (v : TangentSpace I' p) :
    LieGroup.chernSimonsForm (k := 0) pol Θ₀ Θ₁ (op g • p)
      ![mfderiv I' I' (fun q : P.E ↦ op g • q) p v] =
      LieGroup.chernSimonsForm (k := 0) pol Θ₀ Θ₁ p ![v] := by
  rw [chernSimonsForm_connections_one_eq, chernSimonsForm_connections_one_eq,
    (Θ₀.2 : P.IsConnection I I' hP Θ₀.1).equivariant,
    (Θ₁.2 : P.IsConnection I I' hP Θ₁.1).equivariant, ← map_sub]
  have h := pol.2.2 g⁻¹ ![Θ₁.1 p v - Θ₀.1 p v]
  have e : (fun i ↦ LieGroup.adjoint I G g⁻¹ (![Θ₁.1 p v - Θ₀.1 p v] i)) =
      ![LieGroup.adjoint I G g⁻¹ (Θ₁.1 p v - Θ₀.1 p v)] := by
    funext i
    fin_cases i
    rfl
  rwa [e] at h

/-- Test (`p = 2`, the source's setting): for two connections `Θ₀`, `Θ₁` of a smooth principal
bundle with curvatures `Ω₀`, `Ω₁`, and `a = Θ₁ - Θ₀`,
`α(Θ₀, Θ₁) = ⟨a ∧ (Ω₀ + Ω₁)⟩ - ⅙ ⟨a ∧ [a ∧ a]⟩`. -/
theorem chernSimonsForm_connections_two_eq [FiniteDimensional ℝ E]
    (pol : LieGroup.invariantForms I G 2) (Θ₀ Θ₁ : P.connections I I' hP) (p : P.E)
    (v : Fin 3 → TangentSpace I' p) :
    LieGroup.chernSimonsForm (k := 1) pol Θ₀ Θ₁ p v =
      pol.1 ![Θ₁.1 p (v 0) - Θ₀.1 p (v 0), LieGroup.curvatureForm I I' Θ₀.1 p (v 1) (v 2) +
          LieGroup.curvatureForm I I' Θ₁.1 p (v 1) (v 2)] -
        pol.1 ![Θ₁.1 p (v 1) - Θ₀.1 p (v 1), LieGroup.curvatureForm I I' Θ₀.1 p (v 0) (v 2) +
          LieGroup.curvatureForm I I' Θ₁.1 p (v 0) (v 2)] +
        pol.1 ![Θ₁.1 p (v 2) - Θ₀.1 p (v 2), LieGroup.curvatureForm I I' Θ₀.1 p (v 0) (v 1) +
          LieGroup.curvatureForm I I' Θ₁.1 p (v 0) (v 1)] -
      1 / 3 * (pol.1 ![Θ₁.1 p (v 0) - Θ₀.1 p (v 0),
          ⁅Θ₁.1 p (v 1) - Θ₀.1 p (v 1), Θ₁.1 p (v 2) - Θ₀.1 p (v 2)⁆] -
        pol.1 ![Θ₁.1 p (v 1) - Θ₀.1 p (v 1),
          ⁅Θ₁.1 p (v 0) - Θ₀.1 p (v 0), Θ₁.1 p (v 2) - Θ₀.1 p (v 2)⁆] +
        pol.1 ![Θ₁.1 p (v 2) - Θ₀.1 p (v 2),
          ⁅Θ₁.1 p (v 0) - Θ₀.1 p (v 0), Θ₁.1 p (v 1) - Θ₀.1 p (v 1)⁆]) :=
  chernSimonsForm_two_eq_sub I pol Θ₀ Θ₁
    (Θ₀.2 : P.IsConnection I I' hP Θ₀.1).contMDiff (Θ₁.2 : P.IsConnection I I' hP Θ₁.1).contMDiff
    p v

/-- Characterisation (`p = 2`, the order of the pair): `α(Θ₁, Θ₀) = -α(Θ₀, Θ₁)`. -/
theorem chernSimonsForm_connections_two_swap [FiniteDimensional ℝ E]
    (pol : LieGroup.invariantForms I G 2) (Θ₀ Θ₁ : P.connections I I' hP) (p : P.E)
    (v : Fin 3 → TangentSpace I' p) :
    LieGroup.chernSimonsForm (k := 1) pol Θ₁ Θ₀ p v =
      -LieGroup.chernSimonsForm (k := 1) pol Θ₀ Θ₁ p v := by
  have hn (a b c : GroupLieAlgebra I G) : pol.1 ![b - a, c] = -pol.1 ![a - b, c] := by
    rw [← neg_sub a b]
    exact invariantForm_two_neg I pol _ _
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have : LieGroup I (minSmoothness ℝ 3) G :=
    LieGroup.of_le (n := ∞) (by rw [minSmoothness_of_isRCLikeNormedField]; norm_cast)
  have hb (a b c d : GroupLieAlgebra I G) : ⁅b - a, d - c⁆ = ⁅a - b, c - d⁆ := by
    rw [← neg_sub a b, ← neg_sub c d, neg_lie, lie_neg, neg_neg]
  have hadd (a b c : GroupLieAlgebra I G) : pol.1 ![a, b + c] = pol.1 ![a, b] + pol.1 ![a, c] := by
    have h := invariantForm_two_add_smul I pol a b c 1 1
    rwa [one_smul, one_smul, one_mul, one_mul] at h
  rw [chernSimonsForm_connections_two_eq, chernSimonsForm_connections_two_eq]
  simp only [hn (Θ₁.1 p (v 0)) (Θ₀.1 p (v 0)), hn (Θ₁.1 p (v 1)) (Θ₀.1 p (v 1)),
    hn (Θ₁.1 p (v 2)) (Θ₀.1 p (v 2)),
    hb (Θ₁.1 p (v 1)) (Θ₀.1 p (v 1)) (Θ₁.1 p (v 2)) (Θ₀.1 p (v 2)),
    hb (Θ₁.1 p (v 0)) (Θ₀.1 p (v 0)) (Θ₁.1 p (v 2)) (Θ₀.1 p (v 2)),
    hb (Θ₁.1 p (v 0)) (Θ₀.1 p (v 0)) (Θ₁.1 p (v 1)) (Θ₀.1 p (v 1)), hadd]
  ring

end PairOfConnections

section PairTrivialUnits

open PrincipalBundle LieGroup.Sanity PrincipalBundle.ConnectionSanity
open scoped Quaternion

variable {B R : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedRing R] [NormedAlgebra ℝ R]
  [CompleteSpace R]

/-- Test (`p = 1`, descent to the base): on the trivial bundle `B × Rˣ → B` of the units of a
normed algebra, the connections `Θ₀` and `Θ₁` given by two smooth one-forms `A₀` and `A₁` on the
base have `α(Θ₀, Θ₁)_{(b, a)}(u, w) = ⟨A₁(u) - A₀(u)⟩`: the pullback of the form `⟨A₁ - A₀⟩` on
the base. -/
theorem chernSimonsForm_unitsForm_one [FiniteDimensional ℝ R]
    (pol : LieGroup.invariantForms 𝓘(ℝ, R) Rˣ 1) {A₀ A₁ : B → B →L[ℝ] R}
    (hA₀ : ContDiff ℝ ∞ A₀) (hA₁ : ContDiff ℝ ∞ A₁) (b : B) (a : Rˣ) (v : B × R) :
    LieGroup.chernSimonsForm (k := 0) pol
      (⟨unitsForm A₀, isConnection_unitsForm hA₀⟩ : (trivial B Rˣ).connections 𝓘(ℝ, R)
        (𝓘(ℝ, B).prod 𝓘(ℝ, R)) (isSmooth_trivialUnits B R))
      ⟨unitsForm A₁, isConnection_unitsForm hA₁⟩ ((b, a) : (trivial B Rˣ).E) ![v] =
      pol.1 ![A₁ b v.1 - A₀ b v.1] := by
  refine (chernSimonsForm_connections_one_eq 𝓘(ℝ, R) (𝓘(ℝ, B).prod 𝓘(ℝ, R)) (trivial B Rˣ) pol
    _ _ _ v).trans ?_
  have hval : (unitsForm A₁ ((b, a) : (trivial B Rˣ).E) v -
      unitsForm A₀ ((b, a) : (trivial B Rˣ).E) v : GroupLieAlgebra 𝓘(ℝ, R) Rˣ) =
      LieGroup.adjoint 𝓘(ℝ, R) Rˣ a⁻¹ (A₁ b v.1 - A₀ b v.1) := by
    show (unitsFormAt A₁ ((b, a) : B × Rˣ) v - unitsFormAt A₀ ((b, a) : B × Rˣ) v : R) =
      @id R (LieGroup.adjoint 𝓘(ℝ, R) Rˣ a⁻¹ (A₁ b v.1 - A₀ b v.1))
    rw [LieGroup.adjoint_units_apply, unitsFormAt_apply, unitsFormAt_apply, inv_inv]
    noncomm_ring
  have h := pol.2.2 a⁻¹ ![@id (GroupLieAlgebra 𝓘(ℝ, R) Rˣ) (A₁ b v.1 - A₀ b v.1)]
  have e : (fun i ↦ LieGroup.adjoint 𝓘(ℝ, R) Rˣ a⁻¹
      (![@id (GroupLieAlgebra 𝓘(ℝ, R) Rˣ) (A₁ b v.1 - A₀ b v.1)] i)) =
      ![LieGroup.adjoint 𝓘(ℝ, R) Rˣ a⁻¹ (A₁ b v.1 - A₀ b v.1)] := by
    funext i
    fin_cases i
    rfl
  rw [e] at h
  exact (congrArg (fun c ↦ pol.1 ![c]) hval).trans h

/-- Test (`p = 1`, a value and the order of the pair): on the trivial bundle `ℝ × ℝˣ → ℝ`, for
the product connection `Θ₀` and the connection `Θ₁` of the one-form `x dx` on the base,
`α(Θ₀, Θ₁)` at a point over `x = 2`, on a vector that projects to `∂ₓ`, is `⟨2⟩`. -/
theorem chernSimonsForm_unitsForm_one_test (pol : LieGroup.invariantForms 𝓘(ℝ, ℝ) ℝˣ 1)
    (a : ℝˣ) (w : ℝ) :
    LieGroup.chernSimonsForm (k := 0) pol
      (⟨unitsForm 0, unitsForm_zero_mem_connections⟩ : (trivial ℝ ℝˣ).connections 𝓘(ℝ, ℝ)
        (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (isSmooth_trivialUnits ℝ ℝ))
      ⟨unitsForm fun x : ℝ ↦ x • ContinuousLinearMap.id ℝ ℝ,
        isConnection_unitsForm (contDiff_id.smul contDiff_const)⟩
      ((2, a) : (trivial ℝ ℝˣ).E) ![((1 : ℝ), w)] = pol.1 ![(2 : ℝ)] := by
  refine (chernSimonsForm_unitsForm_one pol contDiff_const (contDiff_id.smul contDiff_const)
    2 a (1, w)).trans (congrArg (fun c ↦ pol.1 ![c]) ?_)
  show ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) (1 : ℝ) - (0 : ℝ →L[ℝ] ℝ) (1 : ℝ) = 2
  simp

/-- Test (`p = 1`, the ends exchanged): with the two connections of
`chernSimonsForm_unitsForm_one_test` in the other order the value is `-⟨2⟩`. -/
theorem chernSimonsForm_unitsForm_one_test_swap (pol : LieGroup.invariantForms 𝓘(ℝ, ℝ) ℝˣ 1)
    (a : ℝˣ) (w : ℝ) :
    LieGroup.chernSimonsForm (k := 0) pol
      (⟨unitsForm fun x : ℝ ↦ x • ContinuousLinearMap.id ℝ ℝ,
        isConnection_unitsForm (contDiff_id.smul contDiff_const)⟩ :
          (trivial ℝ ℝˣ).connections 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (isSmooth_trivialUnits ℝ ℝ))
      ⟨unitsForm 0, unitsForm_zero_mem_connections⟩
      ((2, a) : (trivial ℝ ℝˣ).E) ![((1 : ℝ), w)] = -pol.1 ![(2 : ℝ)] :=
  (chernSimonsForm_connections_one_swap 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (trivial ℝ ℝˣ) pol _ _ _
    _).trans (congrArg Neg.neg (chernSimonsForm_unitsForm_one_test pol a w))

/-- Test (`p = 2`, descent to the base): on the trivial bundle `B × Rˣ → B` of the units of a
normed algebra, for the product connection `Θ₀` and the connection `Θ₁` of a smooth potential `A`
on the base, with curvature `Ω_A = dA + A ∧ A`, the form `α(Θ₀, Θ₁)` at `(b, a)` is the pullback
of the Chern–Simons three-form `⟨A ∧ Ω_A⟩ - ⅙ ⟨A ∧ [A ∧ A]⟩ = ⟨A ∧ dA⟩ + ⅓ ⟨A ∧ [A ∧ A]⟩` of the
potential at `b`: it sees only the components `uᵢ` of the vectors along the base, and does not
depend on `a`. -/
theorem chernSimonsForm_unitsForm_two [FiniteDimensional ℝ R]
    (pol : LieGroup.invariantForms 𝓘(ℝ, R) Rˣ 2) {A : B → B →L[ℝ] R}
    (hA : ContDiff ℝ ∞ A) (b : B) (a : Rˣ) (v : Fin 3 → B × R) :
    LieGroup.chernSimonsForm (k := 1) pol
      (⟨unitsForm 0, unitsForm_zero_mem_connections⟩ : (trivial B Rˣ).connections 𝓘(ℝ, R)
        (𝓘(ℝ, B).prod 𝓘(ℝ, R)) (isSmooth_trivialUnits B R))
      ⟨unitsForm A, isConnection_unitsForm hA⟩ ((b, a) : (trivial B Rˣ).E) v =
      pol.1 ![A b (v 0).1,
          LieGroup.curvatureForm 𝓘(ℝ, R) 𝓘(ℝ, B) (fun x : B ↦ A x) b (v 1).1 (v 2).1] -
        pol.1 ![A b (v 1).1,
          LieGroup.curvatureForm 𝓘(ℝ, R) 𝓘(ℝ, B) (fun x : B ↦ A x) b (v 0).1 (v 2).1] +
        pol.1 ![A b (v 2).1,
          LieGroup.curvatureForm 𝓘(ℝ, R) 𝓘(ℝ, B) (fun x : B ↦ A x) b (v 0).1 (v 1).1] -
      1 / 3 * (pol.1 ![A b (v 0).1, A b (v 1).1 * A b (v 2).1 - A b (v 2).1 * A b (v 1).1] -
        pol.1 ![A b (v 1).1, A b (v 0).1 * A b (v 2).1 - A b (v 2).1 * A b (v 0).1] +
        pol.1 ![A b (v 2).1, A b (v 0).1 * A b (v 1).1 - A b (v 1).1 * A b (v 0).1]) := by
  have hA' : HasFDerivAt A (fderiv ℝ A b) b :=
    ((hA.differentiable (by simp)) b).hasFDerivAt
  -- the difference of the two connections
  have ha (u : B × R) : (unitsForm A ((b, a) : (trivial B Rˣ).E) u -
      unitsForm (0 : B → B →L[ℝ] R) ((b, a) : (trivial B Rˣ).E) u :
        GroupLieAlgebra 𝓘(ℝ, R) Rˣ) = LieGroup.adjoint 𝓘(ℝ, R) Rˣ a⁻¹ (A b u.1) := by
    show (unitsFormAt A ((b, a) : B × Rˣ) u -
      unitsFormAt (0 : B → B →L[ℝ] R) ((b, a) : B × Rˣ) u : R) =
      @id R (LieGroup.adjoint 𝓘(ℝ, R) Rˣ a⁻¹ (A b u.1))
    rw [LieGroup.adjoint_units_apply, unitsFormAt_apply, unitsFormAt_apply, inv_inv]
    simp only [Pi.zero_apply, zero_apply, zero_mul, mul_zero, add_zero]
    noncomm_ring
  -- the sum of the two curvatures
  have hΩ (u w : B × R) : (LieGroup.curvatureForm 𝓘(ℝ, R) (𝓘(ℝ, B).prod 𝓘(ℝ, R))
      (unitsForm (0 : B → B →L[ℝ] R)) ((b, a) : (trivial B Rˣ).E) u w +
      LieGroup.curvatureForm 𝓘(ℝ, R) (𝓘(ℝ, B).prod 𝓘(ℝ, R)) (unitsForm A)
        ((b, a) : (trivial B Rˣ).E) u w : GroupLieAlgebra 𝓘(ℝ, R) Rˣ) =
      LieGroup.adjoint 𝓘(ℝ, R) Rˣ a⁻¹
        (LieGroup.curvatureForm 𝓘(ℝ, R) 𝓘(ℝ, B) (fun x : B ↦ A x) b u.1 w.1) :=
    (congrArg₂ (· + ·) (LieGroup.CurvatureFormSanity.curvatureForm_unitsForm_zero _ u w)
      (curvatureForm_unitsForm_eq_adjoint hA' a u w)).trans (zero_add _)
  -- brackets of conjugates
  have hbr (x y : GroupLieAlgebra 𝓘(ℝ, R) Rˣ) (x' y' : R)
      (hx : x = LieGroup.adjoint 𝓘(ℝ, R) Rˣ a⁻¹ x') (hy : y = LieGroup.adjoint 𝓘(ℝ, R) Rˣ a⁻¹ y') :
      ⁅x, y⁆ = LieGroup.adjoint 𝓘(ℝ, R) Rˣ a⁻¹ (x' * y' - y' * x') := by
    subst hx hy
    show @id R (⁅LieGroup.adjoint 𝓘(ℝ, R) Rˣ a⁻¹ x', LieGroup.adjoint 𝓘(ℝ, R) Rˣ a⁻¹ y'⁆ :
        GroupLieAlgebra 𝓘(ℝ, R) Rˣ) =
      @id R (LieGroup.adjoint 𝓘(ℝ, R) Rˣ a⁻¹ (x' * y' - y' * x'))
    rw [Units.lie_eq_mul_sub_mul, LieGroup.adjoint_units_apply, LieGroup.adjoint_units_apply,
      LieGroup.adjoint_units_apply, inv_inv]
    have h1 : (a : R) * ((a⁻¹ : Rˣ) : R) = 1 := Units.mul_inv a
    calc ((a⁻¹ : Rˣ) : R) * x' * a * (((a⁻¹ : Rˣ) : R) * y' * a) -
          ((a⁻¹ : Rˣ) : R) * y' * a * (((a⁻¹ : Rˣ) : R) * x' * a)
        = ((a⁻¹ : Rˣ) : R) * x' * ((a : R) * ((a⁻¹ : Rˣ) : R)) * y' * a -
          ((a⁻¹ : Rˣ) : R) * y' * ((a : R) * ((a⁻¹ : Rˣ) : R)) * x' * a := by noncomm_ring
      _ = ((a⁻¹ : Rˣ) : R) * (x' * y' - y' * x') * a := by rw [h1]; noncomm_ring
  -- invariance of the form
  have hinv (x y x' y' : GroupLieAlgebra 𝓘(ℝ, R) Rˣ)
      (hx : x = LieGroup.adjoint 𝓘(ℝ, R) Rˣ a⁻¹ x') (hy : y = LieGroup.adjoint 𝓘(ℝ, R) Rˣ a⁻¹ y') :
      pol.1 ![x, y] = pol.1 ![x', y'] := by
    subst hx hy
    have h := pol.2.2 a⁻¹ ![x', y']
    have e : (fun i ↦ LieGroup.adjoint 𝓘(ℝ, R) Rˣ a⁻¹ (![x', y'] i)) =
        ![LieGroup.adjoint 𝓘(ℝ, R) Rˣ a⁻¹ x', LieGroup.adjoint 𝓘(ℝ, R) Rˣ a⁻¹ y'] := by
      funext i
      fin_cases i <;> rfl
    rwa [e] at h
  have k1 (i j k : Fin 3) := hinv _ _ _ _ (ha (v i)) (hΩ (v j) (v k))
  have k2 (i j k : Fin 3) := hinv _ _ _ _ (ha (v i)) (hbr _ _ _ _ (ha (v j)) (ha (v k)))
  refine (chernSimonsForm_connections_two_eq 𝓘(ℝ, R) (𝓘(ℝ, B).prod 𝓘(ℝ, R)) (trivial B Rˣ) pol
    _ _ _ v).trans ?_
  exact congrArg₂ (fun x y : ℝ ↦ x - 1 / 3 * y)
    (congrArg₂ (· + ·) (congrArg₂ (· - ·) (k1 0 1 2) (k1 1 0 2)) (k1 2 0 1))
    (congrArg₂ (· + ·) (congrArg₂ (· - ·) (k2 0 1 2) (k2 1 0 2)) (k2 2 0 1))

/-- Characterisation (`p = 2`, quaternions): on the trivial bundle `ℍ × ℍˣ → ℍ` of the nonzero
quaternions over the space of quaternions, with the invariant form `⟨x, y⟩ = Re (x y)`, for the
product connection `Θ₀` and the connection `Θ₁` of the constant potential `A(u) = u`, whose
curvature is `Ω_A(u, w) = [u, w]`, the form `α(Θ₀, Θ₁)` at every point is `⅓ ⟨A ∧ [A ∧ A]⟩`: on
vectors with components `u₀`, `u₁`, `u₂` along the base it is `-4` times the determinant of their
imaginary parts. -/
theorem chernSimonsForm_unitsForm_two_quaternion (b : ℍ) (a : ℍˣ) (u₀ u₁ u₂ w₀ w₁ w₂ : ℍ) :
    LieGroup.chernSimonsForm (k := 1)
      (⟨reForm, reForm_mem⟩ : LieGroup.invariantForms 𝓘(ℝ, ℍ) ℍˣ 2)
      (⟨unitsForm 0, unitsForm_zero_mem_connections⟩ : (trivial ℍ ℍˣ).connections 𝓘(ℝ, ℍ)
        (𝓘(ℝ, ℍ).prod 𝓘(ℝ, ℍ)) (isSmooth_trivialUnits ℍ ℍ))
      ⟨unitsForm fun _ : ℍ ↦ ContinuousLinearMap.id ℝ ℍ, isConnection_unitsForm contDiff_const⟩
      ((b, a) : (trivial ℍ ℍˣ).E) (![(u₀, w₀), (u₁, w₁), (u₂, w₂)] : Fin 3 → ℍ × ℍ) =
      -4 * (u₀.imI * (u₁.imJ * u₂.imK - u₁.imK * u₂.imJ) +
        u₀.imJ * (u₁.imK * u₂.imI - u₁.imI * u₂.imK) +
        u₀.imK * (u₁.imI * u₂.imJ - u₁.imJ * u₂.imI)) := by
  have hΩ (u w : ℍ) : LieGroup.curvatureForm 𝓘(ℝ, ℍ) 𝓘(ℝ, ℍ)
      (fun _ : ℍ ↦ ContinuousLinearMap.id ℝ ℍ) b u w =
      @id (GroupLieAlgebra 𝓘(ℝ, ℍ) ℍˣ) (u * w - w * u) := by
    have h2 := LieGroup.CurvatureFormSanity.curvatureForm_units_apply (R := ℍ)
      (fun _ : ℍ ↦ ContinuousLinearMap.id ℝ ℍ) b u w
    rw [extDeriv_ofSubsingleton_apply (hasFDerivAt_const _ _)] at h2
    refine h2.trans ?_
    show (0 : ℍ →L[ℝ] ℍ →L[ℝ] ℍ) u w - (0 : ℍ →L[ℝ] ℍ →L[ℝ] ℍ) w u + (u * w - w * u) =
      u * w - w * u
    simp
  have h := chernSimonsForm_unitsForm_two (B := ℍ) (R := ℍ) ⟨reForm, reForm_mem⟩
    (A := fun _ : ℍ ↦ ContinuousLinearMap.id ℝ ℍ) contDiff_const b a
    ![(u₀, w₀), (u₁, w₁), (u₂, w₂)]
  rw [h]
  show reForm ![u₀, LieGroup.curvatureForm 𝓘(ℝ, ℍ) 𝓘(ℝ, ℍ)
        (fun _ : ℍ ↦ ContinuousLinearMap.id ℝ ℍ) b u₁ u₂] -
      reForm ![u₁, LieGroup.curvatureForm 𝓘(ℝ, ℍ) 𝓘(ℝ, ℍ)
        (fun _ : ℍ ↦ ContinuousLinearMap.id ℝ ℍ) b u₀ u₂] +
      reForm ![u₂, LieGroup.curvatureForm 𝓘(ℝ, ℍ) 𝓘(ℝ, ℍ)
        (fun _ : ℍ ↦ ContinuousLinearMap.id ℝ ℍ) b u₀ u₁] -
    1 / 3 * (reForm ![u₀, u₁ * u₂ - u₂ * u₁] - reForm ![u₁, u₀ * u₂ - u₂ * u₀] +
      reForm ![u₂, u₀ * u₁ - u₁ * u₀]) = _
  rw [hΩ, hΩ, hΩ]
  show reForm ![u₀, u₁ * u₂ - u₂ * u₁] - reForm ![u₁, u₀ * u₂ - u₂ * u₀] +
      reForm ![u₂, u₀ * u₁ - u₁ * u₀] -
    1 / 3 * (reForm ![u₀, u₁ * u₂ - u₂ * u₁] - reForm ![u₁, u₀ * u₂ - u₂ * u₀] +
      reForm ![u₂, u₀ * u₁ - u₁ * u₀]) = _
  rw [reForm_apply, reForm_apply, reForm_apply]
  show (u₀ * (u₁ * u₂ - u₂ * u₁)).re - (u₁ * (u₀ * u₂ - u₂ * u₀)).re +
      (u₂ * (u₀ * u₁ - u₁ * u₀)).re -
    1 / 3 * ((u₀ * (u₁ * u₂ - u₂ * u₁)).re - (u₁ * (u₀ * u₂ - u₂ * u₀)).re +
      (u₂ * (u₀ * u₁ - u₁ * u₀)).re) = _
  rw [re_mul_commutator, re_mul_commutator, re_mul_commutator]
  ring

/-- Test (`p = 2`, a value): for the two connections of
`chernSimonsForm_unitsForm_two_quaternion`, on three vectors that project to `i`, `j`, `k`, the
form `α(Θ₀, Θ₁)` is `⅔ (3 ⟨i, [j, k]⟩) = -4` at every point. -/
theorem chernSimonsForm_unitsForm_two_test (b : ℍ) (a : ℍˣ) (w₀ w₁ w₂ : ℍ) :
    LieGroup.chernSimonsForm (k := 1)
      (⟨reForm, reForm_mem⟩ : LieGroup.invariantForms 𝓘(ℝ, ℍ) ℍˣ 2)
      (⟨unitsForm 0, unitsForm_zero_mem_connections⟩ : (trivial ℍ ℍˣ).connections 𝓘(ℝ, ℍ)
        (𝓘(ℝ, ℍ).prod 𝓘(ℝ, ℍ)) (isSmooth_trivialUnits ℍ ℍ))
      ⟨unitsForm fun _ : ℍ ↦ ContinuousLinearMap.id ℝ ℍ, isConnection_unitsForm contDiff_const⟩
      ((b, a) : (trivial ℍ ℍˣ).E)
      ![((⟨0, 1, 0, 0⟩ : ℍ), w₀), ((⟨0, 0, 1, 0⟩ : ℍ), w₁), ((⟨0, 0, 0, 1⟩ : ℍ), w₂)] = -4 := by
  refine (chernSimonsForm_unitsForm_two_quaternion b a ⟨0, 1, 0, 0⟩ ⟨0, 0, 1, 0⟩ ⟨0, 0, 0, 1⟩
    w₀ w₁ w₂).trans ?_
  norm_num

/-- Test (`p = 2`, the ends exchanged): with the two connections of
`chernSimonsForm_unitsForm_two_test` in the other order the value is `4`. -/
theorem chernSimonsForm_unitsForm_two_test_swap (b : ℍ) (a : ℍˣ) (w₀ w₁ w₂ : ℍ) :
    LieGroup.chernSimonsForm (k := 1)
      (⟨reForm, reForm_mem⟩ : LieGroup.invariantForms 𝓘(ℝ, ℍ) ℍˣ 2)
      (⟨unitsForm fun _ : ℍ ↦ ContinuousLinearMap.id ℝ ℍ,
        isConnection_unitsForm contDiff_const⟩ : (trivial ℍ ℍˣ).connections 𝓘(ℝ, ℍ)
          (𝓘(ℝ, ℍ).prod 𝓘(ℝ, ℍ)) (isSmooth_trivialUnits ℍ ℍ))
      ⟨unitsForm 0, unitsForm_zero_mem_connections⟩
      ((b, a) : (trivial ℍ ℍˣ).E)
      ![((⟨0, 1, 0, 0⟩ : ℍ), w₀), ((⟨0, 0, 1, 0⟩ : ℍ), w₁), ((⟨0, 0, 0, 1⟩ : ℍ), w₂)] = 4 := by
  refine (chernSimonsForm_connections_two_swap 𝓘(ℝ, ℍ) (𝓘(ℝ, ℍ).prod 𝓘(ℝ, ℍ)) (trivial ℍ ℍˣ)
    _ _ _ _ _).trans ((congrArg Neg.neg (chernSimonsForm_unitsForm_two_test b a w₀ w₁ w₂)).trans
      (neg_neg 4))

end PairTrivialUnits

section Manifold

open RescaledPlane in
/-- Test (a nontrivial atlas): on the plane whose preferred chart at `p` is the rescaling by
`e^{p₁}`, the pullback of the closed form `dy` has Chern–Weil form `0`.  A derivative of the form
that omits the derivatives of the charts would not vanish. -/
theorem chernWeilForm_rescaledPlane_planeConstForm
    (pol : LieGroup.invariantForms 𝓘(ℝ, ℝ) ℝˣ 1) (p : RescaledPlane) :
    LieGroup.invariantForms.chernWeilForm 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) pol
      (fun q : RescaledPlane ↦ LieGroup.planeConstForm (toPlane q) ∘L
        mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) toPlane q) p ![(1, 0), (0, 1)] = 0 := by
  refine (chernWeilForm_one 𝓘(ℝ, ℝ) pol _ _ _).trans ?_
  refine (congrArg (fun a ↦ pol.1 ![a])
    (LieGroup.CurvatureFormSanity.curvatureForm_rescaledPlane_planeConstForm p _ _)).trans ?_
  exact pol.1.map_coord_zero 0 rfl

open RescaledPlane in
/-- Test (a nontrivial atlas): the pullback of `x dy` has Chern–Weil form `⟨e^{-2 p₁}⟩` on the
coordinate vectors of the preferred chart at `p`, which are `e^{-p₁}` times those of the plane. -/
theorem chernWeilForm_rescaledPlane_planeForm
    (pol : LieGroup.invariantForms 𝓘(ℝ, ℝ) ℝˣ 1) (p : RescaledPlane) :
    LieGroup.invariantForms.chernWeilForm 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) pol
      (fun q : RescaledPlane ↦ LieGroup.planeForm (toPlane q) ∘L
        mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) toPlane q) p ![(1, 0), (0, 1)] =
      pol.1 ![1 / scale p ^ 2] := by
  refine (chernWeilForm_one 𝓘(ℝ, ℝ) pol _ _ _).trans (congrArg (fun a : ℝ ↦ pol.1 ![a]) ?_)
  refine (LieGroup.CurvatureFormSanity.curvatureForm_rescaledPlane_planeForm p _ _).trans ?_
  show ((1 : ℝ) * 1 - 0 * 0) / scale p ^ 2 = 1 / scale p ^ 2
  norm_num

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type}
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {G : Type} [TopologicalSpace G]
  [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {HX : Type} [TopologicalSpace HX]
  {J : ModelWithCorners ℝ F HX} {X : Type} [TopologicalSpace X] [ChartedSpace HX X]
  [IsManifold J ∞ X]

/-- Proposition A.5 in every degree: the Chern–Weil form of a one-form on a manifold that is
smooth on the tangent bundle is closed. -/
theorem chernWeilForm_closed {p : ℕ} (pol : LieGroup.invariantForms I G p)
    {Θ : ∀ x : X, TangentSpace J x →L[ℝ] GroupLieAlgebra I G}
    (hΘ : ContMDiff J.tangent 𝓘(ℝ, E) ∞ fun v : TangentBundle J X ↦ @id E (Θ v.1 v.2)) :
    Manifold.extDeriv J (LieGroup.invariantForms.chernWeilForm I J pol Θ) = 0 := by
  refine LieGroup.extDeriv_chernWeilForm pol fun x z hz ↦ ?_
  have hs : ∀ y ∈ (extChartAt J x).target,
      Manifold.formInChartB J x (LieGroup.oneForm Θ) y = LieGroup.formInChart I J Θ x y := by
    intro y hy
    have hp : (extChartAt J x).symm y ∈ (chartAt HX x).source := by
      rw [← extChartAt_source (I := J)]
      exact (extChartAt J x).map_target hy
    have h := Manifold.mfderivWithin_extChartAt_symm_eq_tangentCoordChange (I := J) hp
    rw [(extChartAt J x).right_inv hy] at h
    ext v
    exact (congrArg (fun L : F →L[ℝ] F => (Θ ((extChartAt J x).symm y) : F →L[ℝ] E) (L (v 0)))
      h).symm
  exact (ChernSimonsFormFurtherChecks.contDiffWithinAt_formInChart I Θ hΘ x hz).congr hs (hs z hz)

/-- The Bianchi identity `dΩ + [Θ ∧ Ω] = 0` on a normed space: for a one-form of class `C²` the
cyclic sum of the derivatives of the curvature is that of `[Ω (v, w), Θ u]`. -/
theorem curvatureForm_bianchi {Θ : ∀ y : F, TangentSpace 𝓘(ℝ, F) y →L[ℝ] GroupLieAlgebra I G}
    (hΘ : ContDiff ℝ 2 fun y : F ↦ @id (F →L[ℝ] E) (Θ y)) (y u v w : F) :
    fderiv ℝ (fun z ↦ @id E (LieGroup.curvatureForm I 𝓘(ℝ, F) Θ z v w)) y u +
        fderiv ℝ (fun z ↦ @id E (LieGroup.curvatureForm I 𝓘(ℝ, F) Θ z w u)) y v +
        fderiv ℝ (fun z ↦ @id E (LieGroup.curvatureForm I 𝓘(ℝ, F) Θ z u v)) y w =
      @id E (⁅LieGroup.curvatureForm I 𝓘(ℝ, F) Θ y v w, Θ y u⁆ +
        ⁅LieGroup.curvatureForm I 𝓘(ℝ, F) Θ y w u, Θ y v⁆ +
        ⁅LieGroup.curvatureForm I 𝓘(ℝ, F) Θ y u v, Θ y w⁆) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  let B₀ : E →ₗ[ℝ] E →ₗ[ℝ] E := show GroupLieAlgebra I G →ₗ[ℝ] GroupLieAlgebra I G →ₗ[ℝ]
      GroupLieAlgebra I G from LinearMap.mk₂ ℝ (fun a b => ⁅a, b⁆) add_lie smul_lie lie_add lie_smul
  let B : E →L[ℝ] E →L[ℝ] E := B₀.toContinuousBilinearMap
  let A : F → F [⋀^Fin 1]→L[ℝ] E := fun z ↦
    ContinuousAlternatingMap.ofSubsingleton ℝ F E (0 : Fin 1) (@id (F →L[ℝ] E) (Θ z))
  have hskew : ∀ a b : GroupLieAlgebra I G, ⁅b, a⁆ = -⁅a, b⁆ := fun a b => (lie_skew b a).symm
  have hjac : ∀ a b c : GroupLieAlgebra I G, ⁅⁅b, c⁆, a⁆ + ⁅⁅c, a⁆, b⁆ + ⁅⁅a, b⁆, c⁆ = 0 := by
    intro a b c
    rw [hskew a ⁅b, c⁆, hskew b ⁅c, a⁆, hskew c ⁅a, b⁆, ← neg_add, ← neg_add, lie_jacobi,
      neg_zero]
  have hΩ : ∀ z a b : F, @id E (LieGroup.curvatureForm I 𝓘(ℝ, F) Θ z a b) =
      LieGroup.localCurvature B A univ z a b := by
    intro z a b
    show @id E (@id (GroupLieAlgebra I G) (extDerivWithin (LieGroup.formInChart I 𝓘(ℝ, F) Θ z)
      (range 𝓘(ℝ, F)) (extChartAt 𝓘(ℝ, F) z z) ![a, b]) + ⁅Θ z a, Θ z b⁆) = _
    rw [LieGroup.CurvatureFormSanity.formInChart_normedSpace, modelWithCornersSelf_coe, range_id,
      extChartAt_model_space_eq_id]
    rfl
  have hA : ContDiff ℝ 2 A :=
    (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := F) (F := E)
      (0 : Fin 1)).toContinuousLinearEquiv.contDiff.comp hΘ
  simp only [hΩ, ← fderivWithin_univ]
  refine (LieGroup.bianchi B hskew hjac hA.contDiffAt.contDiffWithinAt uniqueDiffOn_univ
    (by simp) (mem_univ y) u v w).trans ?_
  simp only [← hΩ]
  rfl

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M : Type} [TopologicalSpace M]
  {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} [ChartedSpace HM M] [IsManifold IM ∞ M]
  {P : PrincipalBundle.{0} G M} [ChartedSpace H' P.E] [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth IM I I'}

/-- Proposition A.5 for connections: the Chern–Weil form of a connection on a smooth principal
bundle is closed. -/
theorem chernWeilForm_connection_closed {p : ℕ} (pol : LieGroup.invariantForms I G p)
    (Θ : P.connections I I' hP) :
    Manifold.extDeriv I' (LieGroup.invariantForms.chernWeilForm I I' pol Θ.1) = 0 :=
  chernWeilForm_closed I pol (PrincipalBundle.IsConnection.contMDiff Θ.2)

/-- The Chern–Weil form of a connection is invariant under the action of the group, as
`R_g^* Ω = Ad g⁻¹ Ω` and the form `⟨ ⟩` is invariant. -/
theorem chernWeilForm_connection_smul {n : ℕ} (pol : LieGroup.invariantForms I G n)
    (Θ : P.connections I I' hP) (g : G) (p : P.E) (v : Fin (2 * n) → TangentSpace I' p) :
    LieGroup.invariantForms.chernWeilForm I I' pol Θ.1 (op g • p)
        (fun i ↦ mfderiv I' I' (fun q : P.E ↦ op g • q) p (v i)) =
      LieGroup.invariantForms.chernWeilForm I I' pol Θ.1 p v := by
  rw [chernWeilForm_apply, chernWeilForm_apply]
  refine congrArg _ (Finset.sum_congr rfl fun σ _ ↦ congrArg _ ?_)
  simp only [PrincipalBundle.IsConnection.curvatureForm_smul Θ.2]
  exact pol.2.2 g⁻¹ _

/-- The Chern–Weil form of a connection vanishes when one of the vectors is vertical, so with
`chernWeilForm_connection_smul` it is the pullback of a form on the base. -/
theorem chernWeilForm_connection_vertical {n : ℕ} (pol : LieGroup.invariantForms I G n)
    (Θ : P.connections I I' hP) (p : P.E) (ξ : GroupLieAlgebra I G)
    (v : Fin (2 * n) → TangentSpace I' p) (j : Fin (2 * n))
    (hj : v j = mfderiv I I' (fun a : G ↦ op a • p) 1 ξ) :
    LieGroup.invariantForms.chernWeilForm I I' pol Θ.1 p v = 0 := by
  rw [chernWeilForm_apply]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun σ _ ↦ mul_eq_zero_of_right _ ?_)
  have hlt : ((σ.symm j : Fin (2 * n)) : ℕ) / 2 < n := by omega
  refine pol.1.map_coord_zero ⟨(σ.symm j : ℕ) / 2, hlt⟩ ?_
  have hv : ∀ m : Fin (2 * n), m = σ.symm j → v (σ m) = mfderiv I I' (fun a : G ↦ op a • p) 1 ξ :=
    fun m hm ↦ by rw [hm, Equiv.apply_symm_apply, hj]
  rcases Nat.even_or_odd' (σ.symm j : ℕ) with ⟨c, hc | hc⟩
  · rw [hv ⟨2 * ((σ.symm j : ℕ) / 2), by omega⟩ (Fin.ext (by simp; omega))]
    exact PrincipalBundle.IsConnection.curvatureForm_vertical Θ.2 p ξ _
  · rw [curvatureForm_swap, hv ⟨2 * ((σ.symm j : ℕ) / 2) + 1, by omega⟩ (Fin.ext (by simp; omega)),
      PrincipalBundle.IsConnection.curvatureForm_vertical Θ.2 p ξ, neg_zero]

end Manifold

end ChernSimonsFormSanity
