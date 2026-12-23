import Canon.AlgebraicTopology.CharacteristicClass.ChernWeil.Universal
import Canon.AlgebraicTopology.CharacteristicClass.ChernWeil.Universal.Widening.Agreement
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Matrix.Cartan
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.GroupTheory.Index
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Analysis.Quaternion
import Canon.Topology.Covering.Galois

namespace LieGroup.Sanity

open scoped Manifold ContDiff Quaternion
open Filter Topology

/-- The orthogonal group `O(1)`, as Mathlib's `Matrix.orthogonalGroup`. -/
abbrev O1 : Type := Matrix.orthogonalGroup (Fin 1) ℝ

/-- The matrix `-1 ∈ O(1)`. -/
def negOne : O1 := ⟨-1, by simp [Matrix.mem_orthogonalGroup_iff]⟩

/-- Every element of `O(1)` is `1` or `-1`. -/
lemma O1_eq (A : O1) : A = 1 ∨ A = negOne := by
  have hA : (A : Matrix (Fin 1) (Fin 1) ℝ) *
      Matrix.transpose (A : Matrix (Fin 1) (Fin 1) ℝ) = 1 := by
    rw [← Matrix.mem_orthogonalGroup_iff]; exact A.2
  have h := congrFun (congrFun hA 0) 0
  simp [Matrix.mul_apply] at h
  rcases mul_self_eq_one_iff.mp h with h | h
  · left; apply Subtype.ext; ext i j; fin_cases i; fin_cases j; simpa using h
  · right; apply Subtype.ext; ext i j; fin_cases i; fin_cases j; simpa [negOne] using h

/-- `-1 ≠ 1` in `O(1)`. -/
lemma negOne_ne_one : negOne ≠ 1 := by
  intro h
  have := congrFun (congrFun (congrArg Subtype.val h) 0) 0
  norm_num [negOne] at this

/-- `O(1)` is finite. -/
instance : Finite O1 :=
  Finite.of_surjective (fun b : Bool => if b then (1 : O1) else negOne) fun A => by
    rcases O1_eq A with rfl | rfl
    · exact ⟨true, rfl⟩
    · exact ⟨false, rfl⟩

/-- Test (`n = 1`): the identity component of `O(1)` is trivial, i.e. it is `SO(1)`. -/
theorem connectedComponentOfOne_O1 : Subgroup.connectedComponentOfOne O1 = ⊥ :=
  SetLike.coe_injective (by rw [Subgroup.coe_bot]; exact connectedComponent_eq_singleton 1)

/-- Test (`n = 1`): the group of components of `O(1)` has two elements, `Γ ≅ ℤ/2`. -/
theorem card_componentGroup_O1 : Nat.card (componentGroup O1) = 2 := by
  change (Subgroup.connectedComponentOfOne O1).index = 2
  rw [connectedComponentOfOne_O1, Subgroup.index_bot, Nat.card_eq_two_iff]
  exact ⟨1, negOne, negOne_ne_one.symm, Set.eq_univ_of_forall fun A => by
    rcases O1_eq A with rfl | rfl <;> simp⟩

/-- A connected group has trivial group of components: the circle `U(1)`. -/
theorem subsingleton_componentGroup_circle : Subsingleton (componentGroup Circle) := by
  refine ⟨fun a b => ?_⟩
  induction a using QuotientGroup.induction_on
  induction b using QuotientGroup.induction_on
  rw [QuotientGroup.eq]
  change _ ∈ connectedComponent (1 : Circle)
  rw [PreconnectedSpace.connectedComponent_eq_univ]
  trivial

/-- The adjoint action of the abelian Lie group `ℝˣ` is trivial (it would not be if `Ad g`
were the derivative of left translation, which is multiplication by `g`). -/
theorem adjoint_units_real (g : ℝˣ) :
    adjoint 𝓘(ℝ, ℝ) ℝˣ g = ContinuousLinearMap.id ℝ (GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ) := by
  have : (fun h : ℝˣ => g * h * g⁻¹) = id :=
    funext fun h => by rw [mul_comm g h, mul_inv_cancel_right]; rfl
  rw [adjoint, this, mfderiv_id]

/-- `Ad(-1)` fixes `1 ∈ Lie(ℝˣ) = ℝ`. This catches an adjoint action defined as the derivative
of left translation `h ↦ g h` instead of conjugation `h ↦ g h g⁻¹`: that would send `1` to `-1`.
Catalogue: qt-def-ring-of-adjoint-invariant-polynomials-on-a-lie-algebra. -/
theorem adjoint_units_real_neg_one : @Eq ℝ (adjoint 𝓘(ℝ, ℝ) ℝˣ (-1) (1 : ℝ)) 1 := by
  rw [adjoint_units_real]
  rfl

/-- The product form `(x, y) ↦ x y` on `Lie(ℝˣ) = ℝ`. -/
noncomputable def prodForm : MultilinearMap ℝ (fun _ : Fin 2 => GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ) ℝ :=
  MultilinearMap.mkPiAlgebra ℝ (Fin 2) ℝ

/-- The product form `x y` is an invariant quadratic form on `Lie(ℝˣ)`. -/
theorem prodForm_mem : prodForm ∈ invariantForms 𝓘(ℝ, ℝ) ℝˣ 2 :=
  show _ ∧ _ from
    ⟨fun σ x => show ∏ i, @id ℝ (x (σ i)) = ∏ i, @id ℝ (x i) from
        Equiv.prod_comp σ fun i => @id ℝ (x i),
     fun g x => by simp [adjoint_units_real]⟩

/-- `Tr(x y) = x y` for the product form on `Lie(ℝˣ) = ℝ`. -/
theorem tr_prodForm (x y : ℝ) :
    InvariantQuadraticForm.tr ⟨prodForm, prodForm_mem⟩ x y = x * y :=
  show ∏ i, (![x, y] : Fin 2 → ℝ) i = x * y by simp [Fin.prod_univ_two]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]

/-- `Tr` is symmetric: `Tr(x y) = Tr(y x)`. -/
theorem tr_comm [LieGroup I ∞ G] (P : InvariantQuadraticForm I G) (x y : GroupLieAlgebra I G) :
    P.tr x y = P.tr y x := by
  have h := P.2.1 (Equiv.swap 0 1) ![x, y]
  simp only [InvariantQuadraticForm.tr]
  rw [← h]
  congr 1
  funext i
  fin_cases i <;> simp

section Units

variable {R : Type*} [NormedRing R] [CompleteSpace R] [NormedAlgebra ℝ R]

/-- A self-map of the group of units that is the restriction of a continuous linear map `L` has
derivative `L` at every point. -/
theorem mfderiv_units_eq (f : Rˣ → Rˣ) (L : R →L[ℝ] R) (hf : ∀ u : Rˣ, ((f u : Rˣ) : R) = L u)
    (a : Rˣ) : mfderiv 𝓘(ℝ, R) 𝓘(ℝ, R) f a = L := by
  have hchart : ∀ b z : Rˣ, extChartAt 𝓘(ℝ, R) b z = (z : R) := fun b z => by simp
  have heq : writtenInExtChartAt 𝓘(ℝ, R) 𝓘(ℝ, R) a f =ᶠ[𝓝 (extChartAt 𝓘(ℝ, R) a a)] L := by
    filter_upwards [extChartAt_target_mem_nhds (I := 𝓘(ℝ, R)) a] with y hy
    have hy' := (extChartAt 𝓘(ℝ, R) a).right_inv hy
    rw [hchart] at hy'
    simp only [writtenInExtChartAt, Function.comp_apply, hchart, hf, hy']
  have hc : Continuous f := by
    rw [Units.isOpenEmbedding_val.isInducing.continuous_iff]
    exact (L.continuous.comp Units.continuous_val).congr fun u => (hf u).symm
  have h : HasMFDerivAt 𝓘(ℝ, R) 𝓘(ℝ, R) f a L := by
    refine ⟨hc.continuousAt, ?_⟩
    simp only [modelWithCornersSelf_coe, Set.range_id]
    exact (L.hasFDerivAt.congr_of_eventuallyEq heq).hasFDerivWithinAt
  exact h.mfderiv

/-- The adjoint action of the units of a real Banach algebra `R`, read as a map of `R`: the Lie
algebra of `Rˣ` is the tangent space at `1`, which is `R`. -/
noncomputable def unitsAdjoint (g : Rˣ) : R →L[ℝ] R := adjoint 𝓘(ℝ, R) Rˣ g

/-- On the units of a real Banach algebra `R`, with Lie algebra `R`, the adjoint action is
conjugation: `Ad g x = g x g⁻¹`. -/
theorem unitsAdjoint_apply (g : Rˣ) (x : R) : unitsAdjoint g x = g * x * (g⁻¹ : Rˣ) := by
  have h := mfderiv_units_eq (fun h : Rˣ => g * h * g⁻¹)
    ((ContinuousLinearMap.mul ℝ R (g : R)).comp ((ContinuousLinearMap.mul ℝ R).flip ((g⁻¹ : Rˣ) : R)))
    (fun u => by simp [mul_assoc]) 1
  rw [unitsAdjoint, adjoint, h, mul_assoc]
  rfl

end Units

/-- The real part of a quaternion, as a linear map. -/
def reLinear : ℍ →ₗ[ℝ] ℝ where
  toFun q := q.re
  map_add' _ _ := rfl
  map_smul' c q := by simp

/-- The real part of the product, `(x, y) ↦ Re (x y)`, on `Lie(ℍˣ) = ℍ`. -/
noncomputable def reForm : MultilinearMap ℝ (fun _ : Fin 2 => ℍ) ℝ :=
  reLinear.compMultilinearMap (MultilinearMap.mkPiAlgebraFin ℝ 2 ℍ)

theorem reForm_apply (x : Fin 2 → ℍ) : reForm x = (x 0 * x 1).re := by
  rw [reForm, LinearMap.compMultilinearMap_apply, MultilinearMap.mkPiAlgebraFin_apply]
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
  rfl

theorem re_mul_comm (p q : ℍ) : (p * q).re = (q * p).re := by
  simp only [Quaternion.re_mul]
  ring

theorem perm_fin_two (σ : Equiv.Perm (Fin 2)) : σ = 1 ∨ σ = Equiv.swap 0 1 := by
  revert σ
  decide

/-- `Re (x y)` is an invariant quadratic form on the Lie algebra `ℍ` of the group `ℍˣ` of nonzero
quaternions, which is not commutative. -/
theorem reForm_mem : reForm ∈ invariantForms 𝓘(ℝ, ℍ) ℍˣ 2 := by
  constructor
  · show ∀ (σ : Equiv.Perm (Fin 2)) (x : Fin 2 → ℍ), reForm (x ∘ σ) = reForm x
    intro σ x
    rcases perm_fin_two σ with rfl | rfl
    · rfl
    · rw [reForm_apply, reForm_apply]
      exact re_mul_comm _ _
  · show ∀ (g : ℍˣ) (x : Fin 2 → ℍ), reForm (fun i => unitsAdjoint g (x i)) = reForm x
    intro g x
    rw [reForm_apply, reForm_apply, unitsAdjoint_apply, unitsAdjoint_apply]
    rw [show (g : ℍ) * x 0 * ((g⁻¹ : ℍˣ) : ℍ) * ((g : ℍ) * x 1 * ((g⁻¹ : ℍˣ) : ℍ)) =
      (g : ℍ) * (x 0 * x 1 * ((g⁻¹ : ℍˣ) : ℍ)) by simp [mul_assoc], re_mul_comm, mul_assoc,
      Units.inv_mul, mul_one]

/-- On the group `ℍˣ` of nonzero quaternions, `Tr(x y) = Re (x y)` is an invariant quadratic
form. The adjoint action is conjugation, which is not trivial, so invariance says something. -/
theorem exists_tr_eq_re_mul :
    ∃ P : InvariantQuadraticForm 𝓘(ℝ, ℍ) ℍˣ, ∀ x y : ℍ, P.tr x y = (x * y).re :=
  ⟨⟨reForm, reForm_mem⟩, fun x y => by
    show reForm ![x, y] = _
    rw [reForm_apply]
    rfl⟩

/-- The quaternion `i`. -/
def quaternionI : ℍ := ⟨0, 1, 0, 0⟩

/-- The quaternion `k`. -/
def quaternionK : ℍ := ⟨0, 0, 0, 1⟩

/-- The quaternion `1 + j`. -/
def quaternionOneAddJ : ℍ := ⟨1, 0, 1, 0⟩

/-- The quaternion `1 + j`, as a unit. -/
noncomputable def onePlusJ : ℍˣ :=
  Units.mk0 quaternionOneAddJ fun h => one_ne_zero (α := ℝ) (congrArg QuaternionAlgebra.re h)

/-- Conjugation by `1 + j` sends `i` to `-k`. -/
theorem unitsAdjoint_onePlusJ : unitsAdjoint onePlusJ quaternionI = -quaternionK := by
  have hi : quaternionI.re = 0 ∧ quaternionI.imI = 1 ∧ quaternionI.imJ = 0 ∧ quaternionI.imK = 0 :=
    ⟨rfl, rfl, rfl, rfl⟩
  have hk : quaternionK.re = 0 ∧ quaternionK.imI = 0 ∧ quaternionK.imJ = 0 ∧ quaternionK.imK = 1 :=
    ⟨rfl, rfl, rfl, rfl⟩
  have hg : quaternionOneAddJ.re = 1 ∧ quaternionOneAddJ.imI = 0 ∧ quaternionOneAddJ.imJ = 1 ∧
      quaternionOneAddJ.imK = 0 := ⟨rfl, rfl, rfl, rfl⟩
  have h : (onePlusJ : ℍ) * quaternionI = -quaternionK * (onePlusJ : ℍ) := by
    show quaternionOneAddJ * quaternionI = -quaternionK * quaternionOneAddJ
    ext <;> simp [hi, hk, hg]
  rw [unitsAdjoint_apply, h, mul_assoc, Units.mul_inv, mul_one]

/-- `Tr` is invariant under the adjoint action: `Tr(Ad g x, Ad g y) = Tr(x y)`. -/
theorem tr_adjoint [LieGroup I ∞ G] (P : InvariantQuadraticForm I G) (g : G)
    (x y : GroupLieAlgebra I G) : P.tr (adjoint I G g x) (adjoint I G g y) = P.tr x y := by
  have h := P.2.2 g ![x, y]
  simp only [InvariantQuadraticForm.tr]
  rw [← h]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- Polarisation: `Tr(x y)` is recovered from the quadratic polynomial `x ↦ Tr(x x)`, as half of
`Tr((x + y)(x + y)) - Tr(x x) - Tr(y y)`. So the polynomial and its symmetric bilinear form
determine each other. -/
theorem tr_eq_polar [LieGroup I ∞ G] (P : InvariantQuadraticForm I G)
    (x y : GroupLieAlgebra I G) :
    P.tr x y = (P.tr (x + y) (x + y) - P.tr x x - P.tr y y) / 2 :=
  InvariantQuadraticFormAgreement.tr_eq_polar P x y

/-- The invariant quadratic forms give back the quadratic polynomials of the source: sending `P`
to the polynomial `x ↦ Tr(x x)` is a linear bijection from `InvariantQuadraticForm I G` onto the
quadratic forms on the Lie algebra of `G` that are unchanged under `Ad g` for every `g` in `G`. -/
theorem exists_linearMap_quadraticForm_tr [LieGroup I ∞ G] :
    ∃ e : InvariantQuadraticForm I G →ₗ[ℝ] QuadraticForm ℝ (GroupLieAlgebra I G),
      (∀ (P : InvariantQuadraticForm I G) (x : GroupLieAlgebra I G), e P x = P.tr x x) ∧
      Function.Injective e ∧
      Set.range e = {Q | ∀ (g : G) (x : GroupLieAlgebra I G), Q (adjoint I G g x) = Q x} :=
  InvariantQuadraticFormAgreement.exists_linearMap_invariantQuadraticForms

/-- The symmetric bilinear form `(x, y) ↦ x_i y_i`, the product of the coefficients of `i`, is
not an invariant quadratic form on `ℍˣ`: conjugation by `1 + j` sends `i` to `-k`. So the
invariance is a condition, and not every symmetric form satisfies it. -/
theorem not_exists_tr_eq_imI_mul :
    ¬ ∃ P : InvariantQuadraticForm 𝓘(ℝ, ℍ) ℍˣ, ∀ x y : ℍ, P.tr x y = x.imI * y.imI := by
  rintro ⟨P, h⟩
  have h1 := (congrArg₂ P.tr unitsAdjoint_onePlusJ unitsAdjoint_onePlusJ).symm.trans
    (tr_adjoint P onePlusJ quaternionI quaternionI)
  rw [h, h] at h1
  have h2 : (-quaternionK).imI = 0 := neg_zero
  have h3 : quaternionI.imI = 1 := rfl
  rw [h2, h3] at h1
  norm_num at h1

end LieGroup.Sanity

namespace CartanMatrix.Sanity

open MvPolynomial

/-- The weights of the coroots make `dᵢ Aᵢⱼ` symmetric, and are the least positive integers that
do, whenever there are any. -/
theorem isLeast_corootWeights {ι : Type*} {A : Matrix ι ι ℤ} {d : ι → ℕ} (hd : ∀ i, 0 < d i)
    (h : ∀ i j, (d i : ℤ) * A i j = d j * A j i) :
    IsLeast {d : ι → ℕ | (∀ i, 0 < d i) ∧ ∀ i j, (d i : ℤ) * A i j = d j * A j i}
      (corootWeights A) := by
  set S := {d : ι → ℕ | (∀ i, 0 < d i) ∧ ∀ i j, (d i : ℤ) * A i j = d j * A j i}
  have hle : corootWeights A ∈ lowerBounds S :=
    fun e he => csInf_le ⟨0, fun _ _ _ => Nat.zero_le _⟩ he
  have hmem (i) : ∃ e ∈ S, e i = corootWeights A i := by
    have := Nat.sInf_mem (s := Function.eval i '' S) ⟨d i, d, ⟨hd, h⟩, rfl⟩
    rwa [← sInf_apply_eq_sInf_image] at this
  have hpos (i) : 0 < corootWeights A i := by
    obtain ⟨e, he, hi⟩ := hmem i
    exact hi ▸ he.1 i
  refine ⟨⟨hpos, fun i j => ?_⟩, hle⟩
  obtain ⟨e, he, hi⟩ := hmem i
  obtain ⟨f, hf, hj⟩ := hmem j
  have h1 := he.2 i j
  have h2 := hf.2 i j
  have h3 : (corootWeights A j : ℤ) ≤ e j := Int.ofNat_le.2 (hle he j)
  have h4 : (corootWeights A i : ℤ) ≤ f i := Int.ofNat_le.2 (hle hf i)
  have h5 : (0 : ℤ) < corootWeights A i := Int.natCast_pos.2 (hpos i)
  have h6 : (0 : ℤ) < corootWeights A j := Int.natCast_pos.2 (hpos j)
  rw [hi] at h1
  rw [hj] at h2
  rcases lt_trichotomy (A j i) 0 with hb | hb | hb
  · have : A i j < 0 := by
      by_contra!
      nlinarith
    nlinarith
  · rw [h1, hb, mul_zero, mul_zero]
  · have : 0 < A i j := by
      by_contra!
      nlinarith
    nlinarith

/-- When all roots have one length, the Cartan matrix is symmetric and the weights are `1`. -/
theorem corootWeights_eq_one {ι : Type*} {A : Matrix ι ι ℤ} (hA : A.IsSymm) :
    corootWeights A = 1 := by
  have h := isLeast_corootWeights (A := A) (d := 1) (fun _ => Nat.one_pos)
    fun i j => by rw [hA.apply]; rfl
  exact le_antisymm (h.2 ⟨fun _ => Nat.one_pos, fun i j => by rw [hA.apply]; rfl⟩) h.1.1

/-- The short root of `B₂` has the longer coroot: the weights are `1` and `2`. -/
theorem corootWeights_B_two : corootWeights (CartanMatrix.B 2) = ![1, 2] := by
  have hd : (∀ i, 0 < (![1, 2] : Fin 2 → ℕ) i) ∧ ∀ i j, ((![1, 2] : Fin 2 → ℕ) i : ℤ) *
      CartanMatrix.B 2 i j = (![1, 2] : Fin 2 → ℕ) j * CartanMatrix.B 2 j i := by
    decide
  have h := isLeast_corootWeights hd.1 hd.2
  have h0 : corootWeights (CartanMatrix.B 2) 0 ≤ 1 := h.2 hd 0
  have h1 := h.1.1 0
  have h2 := h.1.2 0 1
  simp only [B_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1 h2 ⊢
  funext i
  fin_cases i <;> simp <;> omega

/-- The short root of `G₂` has the longer coroot: the weights are `1` and `3`. -/
theorem corootWeights_G₂ : corootWeights G₂ = ![1, 3] := by
  have hd : (∀ i, 0 < (![1, 3] : Fin 2 → ℕ) i) ∧ ∀ i j, ((![1, 3] : Fin 2 → ℕ) i : ℤ) *
      G₂ i j = (![1, 3] : Fin 2 → ℕ) j * G₂ j i := by
    decide
  have h := isLeast_corootWeights hd.1 hd.2
  have h0 : corootWeights G₂ 0 ≤ 1 := h.2 hd 0
  have h1 := h.1.1 0
  have h2 := h.1.2 0 1
  simp only [G₂, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1 h2 ⊢
  funext i
  fin_cases i <;> simp <;> omega

/-- For `SU(2)` (Cartan matrix `A₁ = (2)`) the generator restricts to `x²`. -/
theorem torusClassOfGenerator_A_one : torusClassOfGenerator (CartanMatrix.A 1) = X 0 ^ 2 := by
  rw [torusClassOfGenerator, corootWeights_eq_one (A_isSymm 1)]
  norm_num [CartanMatrix.A, sq]

/-- For `SU(3)` (Cartan matrix `A₂`) the generator restricts to `x₁² + x₂² − x₁ x₂`. -/
theorem eval_torusClassOfGenerator_A_two (a b : ℚ) :
    eval ![a, b] (torusClassOfGenerator (CartanMatrix.A 2)) = a ^ 2 + b ^ 2 - a * b := by
  rw [torusClassOfGenerator, corootWeights_eq_one (A_isSymm 2)]
  simp [CartanMatrix.A, Fin.sum_univ_two]
  ring

/-- The class is a quadratic polynomial in the `xᵢ`, i.e. it lies in cohomological degree 4. -/
theorem isHomogeneous_torusClassOfGenerator {ι : Type*} [Fintype ι] (A : Matrix ι ι ℤ) :
    (torusClassOfGenerator A).IsHomogeneous 2 :=
  IsHomogeneous.sum _ _ _ fun _ _ => IsHomogeneous.sum _ _ _ fun _ _ =>
    ((isHomogeneous_C _ _).mul (isHomogeneous_X _ _)).mul (isHomogeneous_X _ _)

/-- For `SU(3)` (Cartan matrix `A₂`) the class takes the value `1` at `(x₁, x₂) = (1, 0)`. The
cross terms `xᵢ xⱼ`, `i ≠ j`, must enter: a class built from `xᵢ²` alone with the row sums
`½ Σⱼ Aᵢⱼ` as coefficients would give `1/2` here (it agrees with the correct one for `A₁`).
Catalogue: qt-con-image-of-the-generator-of-h-4-bg-in-h-4-bt-via-the-maximal-t. -/
theorem eval_torusClassOfGenerator_A_two_one_zero :
    eval ![1, 0] (torusClassOfGenerator !![2, -1; -1, 2]) = 1 := by
  rw [torusClassOfGenerator, ← A_two, corootWeights_eq_one (A_isSymm 2), A_two]
  norm_num [Fin.sum_univ_two]

/-- For `Spin(5)` (Cartan matrix `B₂`) the generator restricts to `x₁² − 2 x₁ x₂ + 2 x₂²`. Without
the weights of the coroots the sum would be `x₁² − (3/2) x₁ x₂ + x₂²`, which is not integral. -/
theorem eval_torusClassOfGenerator_B_two (a b : ℚ) :
    eval ![a, b] (torusClassOfGenerator (CartanMatrix.B 2)) = a ^ 2 - 2 * a * b + 2 * b ^ 2 := by
  rw [torusClassOfGenerator, corootWeights_B_two, B_two]
  simp [Fin.sum_univ_two]
  ring

/-- For `G₂` the generator restricts to `x₁² − 3 x₁ x₂ + 3 x₂²`, which is positive definite. -/
theorem eval_torusClassOfGenerator_G₂ (a b : ℚ) :
    eval ![a, b] (torusClassOfGenerator G₂) = a ^ 2 - 3 * a * b + 3 * b ^ 2 := by
  rw [torusClassOfGenerator, corootWeights_G₂]
  simp [G₂, Fin.sum_univ_two]
  ring

/-- The class is invariant under the Weyl group: the reflection in the root `α_k` sends the coroot
`αᵢ^∨` to `αᵢ^∨ - A_kᵢ α_k^∨`, so it takes `Σᵢ A_kᵢ xᵢ` from the coordinate `x_k`. -/
theorem eval_reflection_torusClassOfGenerator {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℤ} {d : ι → ℕ} (hd : ∀ i, 0 < d i)
    (h : ∀ i j, (d i : ℤ) * A i j = d j * A j i) {k : ι} (hk : A k k = 2) (x : ι → ℚ) :
    eval (x - Pi.single k (∑ i, (A k i : ℚ) * x i)) (torusClassOfGenerator A) =
      eval x (torusClassOfGenerator A) := by
  have hs := (isLeast_corootWeights hd h).1.2
  set w := corootWeights A with hw
  set t := ∑ i, (A k i : ℚ) * x i with ht
  have hB (i) : (w i * A i k : ℚ) = w k * A k i := by exact_mod_cast hs i k
  have e (y : ι → ℚ) : 2 * eval y (torusClassOfGenerator A) =
      ∑ i, y i * ∑ j, (w i * A i j : ℚ) * y j := by
    simp only [torusClassOfGenerator, map_sum, map_mul, eval_C, eval_X, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have h1 (f : ι → ℚ) :
      ∑ i, (x - Pi.single k t : ι → ℚ) i * f i = ∑ i, x i * f i - t * f k := by
    simp [sub_mul, Finset.sum_sub_distrib, Pi.single_apply]
  have h2 (i) : ∑ j, (w i * A i j : ℚ) * (x - Pi.single k t : ι → ℚ) j =
      ∑ j, (w i * A i j : ℚ) * x j - t * (w k * A k i) := by
    rw [← hB]
    simpa only [mul_comm] using h1 fun j => (w i * A i j : ℚ)
  have h3 : ∑ j, (w k * A k j : ℚ) * x j = w k * t := by
    simp only [ht, Finset.mul_sum, mul_assoc]
  have h4 : ∑ i, x i * (t * (w k * A k i) : ℚ) = t * (w k * t) := by
    rw [← h3, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  refine mul_left_cancel₀ two_ne_zero ((e _).trans (Eq.trans ?_ (e x).symm))
  simp only [h2]
  rw [h1]
  simp only [mul_sub, Finset.sum_sub_distrib, h3, h4, hk]
  push_cast
  ring

end CartanMatrix.Sanity

namespace LieGroup.Sanity

open scoped Manifold ContDiff

/-- Agreement with the source's universal covering group `G̃ → G` of a connected Lie group
(Dijkgraaf–Witten, §1, Eq. (1.9)): over a connected manifold `G` modelled on a real normed space
`F` (in particular a connected Lie group), `p : G̃ → G` is an `IsUniversalCoveringMap` iff it is
a covering map whose total space `G̃` is simply connected. The path-connectedness and local
path-connectedness of the base, which `IsUniversalCoveringMap` carries as fields, hold
automatically for such `G`.
Catalogue: qt-def-universal-cover-of-a-connected-lie-group. -/
theorem isUniversalCoveringMap_iff_of_connectedSpace {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {G G' : Type*} [TopologicalSpace G] [ChartedSpace F G] [ConnectedSpace G]
    [TopologicalSpace G'] (p : G' → G) :
    IsUniversalCoveringMap p ↔ IsCoveringMap p ∧ SimplyConnectedSpace G' := by
  have : LocallyPathConnectedSpace G := ChartedSpace.locallyPathConnectedSpace (H := F) G
  have : PathConnectedSpace G := pathConnectedSpace_iff_connectedSpace.mpr ‹_›
  exact ⟨fun h => ⟨h.isCoveringMap, h.simplyConnectedSpace⟩,
    fun ⟨h₁, h₂⟩ => ⟨‹_›, ‹_›, h₁, h₂⟩⟩

end LieGroup.Sanity

attribute [local simp] CartanMatrix.torusClassOfGenerator
