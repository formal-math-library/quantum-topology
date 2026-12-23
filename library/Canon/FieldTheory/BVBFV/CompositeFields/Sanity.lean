/-
Tests for the space of composite boundary and residual fields.
-/
import Canon.FieldTheory.BVBFV.AbelianBF
import Canon.FieldTheory.BVBFV.CompositeFields
import Canon.FieldTheory.BVBFV.FeynmanData
import Canon.FieldTheory.BVBFV.Models.Disc.GaugeFixing
import Canon.Lemmas.Checks.ResidualFields.Dimension
import Canon.Lemmas.FieldTheory.BVBFV.ClosureDerivation
import Canon.Lemmas.FieldTheory.BVBFV.Equivalence.Degree
import Canon.Lemmas.Supplements.BVBFV.ResidualCoordinates
import Canon.Lemmas.Manifold.CechDeRham.IntegralForms
import Canon.Lemmas.Manifold.LocalCohomology.ExternalWedge
import Canon.Lemmas.Manifold.ProductForm.KernelComposition

/-!
# Tests for `BVBFV.compositeFields`, `BVBFV.residualCoordinates` and `BVBFV.compositeSpace`

* one-letter composite fields are the base boundary fields, the degree of a word is the sum of those
  of its letters less `d - 1` for each letter but one, and a word put together from two words loses
  `d - 1`;
* the vectors of a composite field vanish off their part of the boundary, and on the whole
  boundary every smooth form is one;
* on a point in the `A`-representation the composite `𝔸` functions do not all vanish and the
  composite `𝔹` functions do;
* the product of functionals that contains the diagonals has the terms that the source gives, with
  its signs, adds degrees, and has the second functional derivative that the source wants; on the
  circle this is computed;
* the two coordinates of a class have degrees adding to `-1`, and for dual bases of the relative
  cohomology of a manifold the residual coordinates are coordinates on the residual fields; every
  odd symplectic space is a space of residual coordinates;
* the term `∫ b 𝔸` of the effective action is a function of degree zero on the whole space,
  computed on the disc;
* on a closed manifold, which has no boundary, the residual coordinates are all that is left.
-/

namespace BVBFV

noncomputable section

open Module
open scoped Manifold

variable (n : ℕ) (N : Type) [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) (⊤ : ℕ∞) N] (ι ρ : Type) (s : Set N) (deg : ρ → ℕ)

/-! ### Composite fields -/

/-- A one-letter composite field of form degree `q` has degree `1 - q` for `𝔸` and `d - 2 - q`
for `𝔹`. -/
theorem compositeFields_letter_degree (i : ι) (q : ℕ) :
    (compositeFields n N ι s).degree (true, ⟨[i], List.cons_ne_nil _ _⟩, q) = 1 - (q : ℤ) ∧
      (compositeFields n N ι s).degree (false, ⟨[i], List.cons_ne_nil _ _⟩, q) =
        (n : ℤ) - 1 - q := by
  constructor <;> simp [compositeDegree]

/-- The degree of a composite field is the sum of the degrees of its letters, less `d - 1` for each
letter but one and less the form degree. -/
theorem compositeFields_degree_eq_sum (inA : Bool) (I : {I : List ι // I ≠ []}) (q : ℕ) :
    (compositeFields n N ι s).degree (inA, I, q) =
      (I.1.map fun i =>
        (compositeFields n N ι s).degree (inA, ⟨[i], List.cons_ne_nil _ _⟩, 0)).sum -
        ((I.1.length : ℤ) - 1) * n - q := by
  cases inA <;> simp [compositeDegree]

/-- Joining two composite fields lowers the degree by `d - 1`. -/
theorem compositeFields_append_degree (inA : Bool) (I J : {I : List ι // I ≠ []}) :
    (compositeFields n N ι s).degree
        (inA, ⟨I.1 ++ J.1, List.append_ne_nil_of_left_ne_nil I.2 _⟩, 0) =
      (compositeFields n N ι s).degree (inA, I, 0) +
        (compositeFields n N ι s).degree (inA, J, 0) - n := by
  cases inA <;> simp [compositeDegree] <;> ring

/-- In dimension three a two-letter word has degree `0 - q` for `𝔸` and for `𝔹`. -/
theorem compositeFields_two_letters (i j : ι) (q : ℕ) (inA : Bool)
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) N] [IsManifold (𝓡 2) (⊤ : ℕ∞) N] :
    (compositeFields 2 N ι s).degree (inA, ⟨[i, j], List.cons_ne_nil _ _⟩, q) = -(q : ℤ) := by
  cases inA <;> simp [compositeDegree]

variable {n N ι ρ s deg}

/-- A composite `𝔸` field vanishes off the `A`-part, a composite `𝔹` field on it. -/
theorem compositeFields_support (I : {I : List ι // I ≠ []}) (q : ℕ) (y : N)
    (α : (compositeFields n N ι s).space (true, I, q))
    (β : (compositeFields n N ι s).space (false, I, q)) :
    (y ∉ s → (show sideForms n N s q from α).1 y = 0) ∧
      (y ∈ s → (show sideForms n N sᶜ q from β).1 y = 0) :=
  ⟨fun h => (show sideForms n N s q from α).2.2 y h,
    fun h => (show sideForms n N sᶜ q from β).2.2 y fun h' => h' h⟩

/-- Where the whole boundary is in the `A`-representation, a composite `𝔸` field is a smooth form
and every smooth form is one. -/
theorem compositeFields_univ (I : {I : List ι // I ≠ []}) (q : ℕ)
    (α : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ) :
    (∃ β : (compositeFields n N ι Set.univ).space (true, I, q),
      (show sideForms n N Set.univ q from β).1 = α) ↔ Manifold.IsSmoothForm (𝓡 n) α :=
  ⟨fun ⟨β, hβ⟩ => hβ ▸ (show sideForms n N Set.univ q from β).2.1,
    fun h => ⟨⟨α, h, fun y hy => absurd (Set.mem_univ y) hy⟩, rfl⟩⟩

/-- On a point in the `A`-representation the composite `𝔸` functions do not all vanish. -/
theorem compositeFields_not_subsingleton :
    ¬ Subsingleton ((compositeFields 0 (EuclideanSpace ℝ (Fin 0)) Unit Set.univ).space
      (true, ⟨[()], List.cons_ne_nil _ _⟩, 0)) := by
  intro h
  let α (c : ℝ) : sideForms 0 (EuclideanSpace ℝ (Fin 0)) Set.univ 0 :=
    ⟨fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ _ (Fin 0) c,
      fun _ => contDiffOn_const.congr fun y _ => congrArg _ (Subsingleton.elim y 0),
      fun y hy => absurd (Set.mem_univ y) hy⟩
  exact one_ne_zero (α := ℝ) (congrArg
    (fun β : sideForms 0 (EuclideanSpace ℝ (Fin 0)) Set.univ 0 => β.1 0 Fin.elim0)
    (@Subsingleton.elim _ h (α 1) (α 0)))

/-- Where the whole boundary is in the `A`-representation the composite `𝔹` fields vanish. -/
theorem compositeFields_subsingleton_of_univ (I : {I : List ι // I ≠ []}) (q : ℕ) :
    Subsingleton ((compositeFields n N ι Set.univ).space (false, I, q)) := by
  have key : ∀ γ : sideForms n N Set.univᶜ q, γ = 0 := fun γ =>
    Subtype.ext <| funext fun y => γ.2.2 y fun h => h (Set.mem_univ y)
  exact ⟨fun a b => (key a).trans (key b).symm⟩

/-! ### Residual coordinates -/

variable (ι deg) in
/-- The two coordinates of a class are conjugate for a form of degree `-1`. -/
theorem residualCoordinates_conjugate (i : ι) (r : ρ) :
    (residualCoordinates ι ρ deg).degree (true, i, r) +
      (residualCoordinates ι ρ deg).degree (false, i, r) = -1 := by
  simp

/-- The coordinate of a class of degree zero is a ghost: it has degree `1`, and that of the dual
class has degree `-2`. -/
theorem residualCoordinates_zero (i : ι) :
    (residualCoordinates ι Unit fun _ => 0).degree (true, i, ()) = 1 ∧
      (residualCoordinates ι Unit fun _ => 0).degree (false, i, ()) = -2 := by
  simp

/-- The elements of degree `a` of a basis of the relative cohomology are as many as the dimension
of `H^a(M, ∂₁M)`. -/
theorem sum_rank_eq_finrank {P : PolarisedManifold n} {gf : GaugeFixing P} (c : ResidualBases gf)
    (a : ℤ) :
    ∑ p : Fin (n + 2), (if (p : ℤ) = a then c.rank p else 0) =
      if 0 ≤ a then finrank ℝ (P.cohomologyA a.toNat) else 0 := by
  by_cases h : ∃ p : Fin (n + 2), (p : ℤ) = a
  · obtain ⟨p, rfl⟩ := h
    rw [Finset.sum_eq_single p (fun q _ hq => if_neg fun h => hq (Fin.ext (by exact_mod_cast h)))
      (fun hp => absurd (Finset.mem_univ p) hp), if_pos rfl, if_pos (Int.natCast_nonneg _),
      Int.toNat_natCast, finrank_eq_card_basis (c.basisA p), Fintype.card_fin]
  · rw [Finset.sum_eq_zero fun p _ => if_neg fun hp => h ⟨p, hp⟩]
    split_ifs with ha
    · have : Subsingleton (P.cohomologyA a.toNat) := subsingleton_of_forall_eq 0 fun _ =>
        P.cohomologyA_eq_zero (by
          by_contra hn
          exact h ⟨⟨a.toNat, by omega⟩, Int.toNat_of_nonneg ha⟩) _
      exact finrank_zero_of_subsingleton.symm
    · rfl

/-- **The residual coordinates are those of the residual fields**: for dual bases of the relative
cohomology of a manifold there are as many of degree `g` as the dimension of the residual fields
of degree `g`. -/
theorem card_residualCoordinates {P : PolarisedManifold n} {gf : GaugeFixing P}
    (c : ResidualBases gf) (g : ℤ) :
    Nat.card {z // (residualCoordinates Unit c.gaugeData.Res c.gaugeData.deg).degree z = g} =
      finrank ℝ (ResidualFields P g) := by
  have h (p : Fin (n + 2)) : 1 - (p : ℤ) = g ↔ (p : ℤ) = 1 - g := by omega
  have h' (p : Fin (n + 2)) : (p : ℤ) - 2 = g ↔ (p : ℤ) = 2 + g := by omega
  rw [Checks.finrank_residualFields_eq_A, ← sum_rank_eq_finrank c, ← sum_rank_eq_finrank c]
  change Nat.card {z : Bool × Unit × (Σ p : Fin (n + 2), Fin (c.rank p)) //
    (if z.1 then 1 - (z.2.2.1 : ℤ) else (z.2.2.1 : ℤ) - 2) = g} = _
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type,
    Fintype.sum_bool]
  simp only [Fintype.sum_prod_type, Fintype.sum_sigma, Finset.univ_unique, Finset.sum_singleton,
    if_true, Bool.false_eq_true, if_false, h, h']
  congr 1 <;> exact Finset.sum_congr rfl fun p _ => by split_ifs <;> simp

/-! ### The whole space of variables -/

/-- The variables are the product of the residual and the composite boundary fields. -/
theorem compositeSpace_eq_prod :
    compositeSpace n N ι ρ s deg =
      (residualCoordinates ι ρ deg).prod (compositeFields n N ι s) := by
  unfold compositeSpace GradedSpace.prod
  congr 1
  · funext i; cases i <;> rfl
  · exact Function.hfunext rfl fun x y h => by cases h; cases x <;> rfl
  · exact Function.hfunext rfl fun x y h => by cases h; cases x <;> rfl
  · funext i; cases i <;> rfl

/-- On a point in the `A`-representation the variables contain non-zero `𝔸` functions. -/
theorem compositeSpace_not_subsingleton :
    ¬ Subsingleton ((compositeSpace 0 (EuclideanSpace ℝ (Fin 0)) Unit Unit Set.univ
      fun _ => 0).space (Sum.inr (true, ⟨[()], List.cons_ne_nil _ _⟩, 0))) :=
  compositeFields_not_subsingleton

/-- Without boundary only the residual coordinates are left: all other parts are zero. -/
theorem compositeSpace_subsingleton_of_isEmpty [IsEmpty N] (x : (compositeFields n N ι s).Index) :
    Subsingleton ((compositeSpace n N ι ρ s deg).space (Sum.inr x)) := by
  have key : ∀ γ : sideForms n N (bif x.1 then s else sᶜ) x.2.2, γ = 0 := fun γ =>
    Subtype.ext <| funext fun y => isEmptyElim y
  exact ⟨fun a b => (key a).trans (key b).symm⟩

/-- A residual coordinate is a coordinate on a line. -/
theorem compositeSpace_residual_space (z : Bool × ι × ρ) :
    (compositeSpace n N ι ρ s deg).space (Sum.inl z) = ℝ :=
  rfl

end

end BVBFV

namespace Supplements.CompositeFields

noncomputable section

open BVBFV Manifold Module
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

/-! ### Linear functions of the fields -/

/-- The function that is `φ i` on single vectors of the part `i` and zero on other lists. -/
def linearFunction {W : GradedSpace.{0}} (φ : ∀ i, W.space i →ₗ[ℝ] ℝ) : List W.Point → ℝ
  | [x] => φ x.1 x.2
  | _ => 0

theorem linearFunction_mem {W : GradedSpace.{0}} (φ : ∀ i, W.space i →ₗ[ℝ] ℝ) :
    linearFunction φ ∈ formalFunctions W ℝ := by
  refine ⟨fun pre post i v v' => ?_, fun pre post i c v => ?_, fun pre post x y => ?_⟩
  · rcases pre with _ | ⟨y, pre⟩ <;> rcases post with _ | ⟨z, post⟩ <;>
      simp [linearFunction]
  · rcases pre with _ | ⟨y, pre⟩ <;> rcases post with _ | ⟨z, post⟩ <;>
      simp [linearFunction]
  · rcases pre with _ | ⟨y, pre⟩ <;> simp [linearFunction]

theorem hasDegree_linearFunction {W : GradedSpace.{0}} {φ : ∀ i, W.space i →ₗ[ℝ] ℝ} {m : ℤ}
    (h : ∀ i, W.degree i ≠ m → φ i = 0) : HasDegree m (linearFunction φ) := by
  rintro (_ | ⟨x, _ | ⟨y, l⟩⟩) hl
  · rfl
  · simp [linearFunction, h x.1 (by simpa [GradedSpace.listDegree] using hl)]
  · rfl

/-! ### Fields of one letter -/

variable {n : ℕ} {ι : Type}

/-- The word of one letter. -/
abbrev letter (i : ι) : {I : List ι // I ≠ []} := ⟨[i], List.cons_ne_nil _ _⟩

/-- The word of two letters. -/
abbrev pair (i j : ι) : {I : List ι // I ≠ []} := ⟨[i, j], List.cons_ne_nil _ _⟩

/-- **The fields of one letter are the base boundary fields** `Ω(∂₁M)[1] ⊕ Ω(∂₂M)[d - 2]` of a
polarised manifold: the forms on its two boundary parts, with the same degrees. -/
theorem letter_eq_boundaryFields (P : PolarisedManifold n) (i : ι) (q : ℕ) :
    (compositeFields n P.N ι P.aPart).space (true, letter i, q) =
        (boundaryFields P).space (Sum.inl q) ∧
      (compositeFields n P.N ι P.aPart).space (false, letter i, q) =
        (boundaryFields P).space (Sum.inr q) ∧
      (compositeFields n P.N ι P.aPart).degree (true, letter i, q) =
        (boundaryFields P).degree (Sum.inl q) ∧
      (compositeFields n P.N ι P.aPart).degree (false, letter i, q) =
        (boundaryFields P).degree (Sum.inr q) := by
  refine ⟨rfl, rfl, ?_, ?_⟩ <;> simp [compositeDegree, boundaryFields]

/-! ### The product of functionals that contains the diagonals -/

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {s : Set N} {p q r : ℕ}
  {u : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin p]→L[ℝ] ℝ}
  {v : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ}
  {w : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin r]→L[ℝ] ℝ}

/-- The product with the smooth form `u` from the left. -/
def wedgeLeft (hu : IsSmoothForm (𝓡 n) u) (t : Set N) (q : ℕ) :
    sideForms n N t q →ₗ[ℝ] sideForms n N t (p + q) where
  toFun α := ⟨wedgeForms u α.1, WedgeAlgebra.isSmoothForm_wedgeForms hu α.2.1, fun y hy =>
    BoundaryKernel.wedgeForms_eq_zero_right (α.2.2 y hy)⟩
  map_add' _ _ := Subtype.ext <| funext fun _ => WedgeAlgebra.wedgeAt_add_right _ _ _
  map_smul' c α := Subtype.ext <| LocalCohomology.wedgeForms_smul_right c u α.1

open Classical in
/-- **Putting the letter `𝔸ʲ` in front of a word**, the vector field `∫ u [𝔸ʲ 𝔸^I] δ/δ[𝔸^I]`: a
function `F` of `[𝔸^I]` becomes a function of `[𝔸ʲ 𝔸^I]`, whose value on a form `α` is that of `F`
on the form `u α`. -/
def attach (hu : IsSmoothForm (𝓡 n) u) (inA : Bool) (j : ι) :
    GradedMap (compositeFields n N ι s) (compositeFields n N ι s)
      (n - p - compositeDegree n inA 1) where
  components
    | (b, ⟨k :: i :: I, _⟩, r) => if b = inA ∧ k = j then
        [⟨(b, ⟨i :: I, List.cons_ne_nil _ _⟩, p + r),
          koszulSign ℝ r (n + p) • wedgeLeft hu (bif b then s else sᶜ) r⟩] else []
    | _ => []
  degree_eq := by
    rintro ⟨b, ⟨_ | ⟨k, _ | ⟨i, I⟩⟩, hK⟩, r⟩ c hc
    · exact absurd rfl hK
    · simp at hc
    · dsimp only at hc
      split_ifs at hc with h
      · obtain rfl := List.mem_singleton.1 hc
        obtain ⟨rfl, rfl⟩ := h
        cases b <;> simp [compositeDegree] <;> ring
      · simp at hc

variable [T2Space N] [CompactSpace N] (o : Manifold.Orientation (𝓡 n) N)

theorem integral_of_ne (h : p ≠ finrank ℝ (EuclideanSpace ℝ (Fin n))) : integral (𝓡 n) o u = 0 :=
  dif_neg h

/-- The integral `∫ u ∧ α` as a linear function of the form `α`. -/
def integralAgainst (hu : IsSmoothForm (𝓡 n) u) (t : Set N) (q : ℕ) :
    sideForms n N t q →ₗ[ℝ] ℝ where
  toFun α := integral (𝓡 n) o (wedgeForms u α.1)
  map_add' α β := by
    have h : wedgeForms u (α + β).1 = wedgeForms u α.1 + wedgeForms u β.1 :=
      funext fun _ => WedgeAlgebra.wedgeAt_add_right _ _ _
    by_cases hn : p + q = finrank ℝ (EuclideanSpace ℝ (Fin n))
    · rw [h]
      exact integral_add_of_continuousInCharts (𝓡 n) o
        (WedgeAlgebra.isSmoothForm_wedgeForms hu α.2.1).continuousInCharts
        (WedgeAlgebra.isSmoothForm_wedgeForms hu β.2.1).continuousInCharts hn
    · rw [integral_of_ne o hn, integral_of_ne o hn, integral_of_ne o hn, add_zero]
  map_smul' c α := by
    by_cases hn : p + q = finrank ℝ (EuclideanSpace ℝ (Fin n))
    · rw [Submodule.coe_smul, LocalCohomology.wedgeForms_smul_right]
      exact LocalCohomology.integral_smul_form o c _ hn
    · rw [integral_of_ne o hn, integral_of_ne o hn, smul_zero]

open Classical in
/-- The integral `∫ u [𝔸^I]`, or `∫ u [𝔹_I]` where `inA` is false, on the fields of each part.  Here
`u` is a smooth form of degree `p`; the parameter of the field is moved to the left past the form
and the integral. -/
def integralPart (hu : IsSmoothForm (𝓡 n) u) (inA : Bool) (I : {I : List ι // I ≠ []})
    (c : (compositeFields n N ι s).Index) : (compositeFields n N ι s).space c →ₗ[ℝ] ℝ :=
  if c.1 = inA ∧ c.2.1 = I then
    koszulSign ℝ ((compositeFields n N ι s).degree c) (n + p) •
      integralAgainst o hu (bif c.1 then s else sᶜ) c.2.2 else 0

/-- The functional `∫ u [𝔸^I]`, or `∫ u [𝔹_I]` where `inA` is false. -/
def fieldIntegral (hu : IsSmoothForm (𝓡 n) u) (inA : Bool) (I : {I : List ι // I ≠ []}) :
    List (compositeFields n N ι s).Point → ℝ :=
  linearFunction (integralPart o hu inA I)

/-- **The product `•`** of the functional `∫ u 𝔸ʲ` with a functional `F` of the composite fields:
the ordinary product, and the contributions of the diagonals, where `𝔸ʲ` meets a field of `F` and
the two are put together in one composite field. -/
def bullet (hu : IsSmoothForm (𝓡 n) u) (inA : Bool) (j : ι)
    (F : List (compositeFields n N ι s).Point → ℝ) : List (compositeFields n N ι s).Point → ℝ :=
  mul (fieldIntegral o hu inA (letter j)) F + derivation (attach hu inA j) F

theorem bullet_mem (hu : IsSmoothForm (𝓡 n) u) (inA : Bool) (j : ι)
    {F : List (compositeFields n N ι s).Point → ℝ}
    (hF : F ∈ formalFunctions (compositeFields n N ι s) ℝ) :
    bullet o hu inA j F ∈ formalFunctions (compositeFields n N ι s) ℝ :=
  Submodule.add_mem _ (mul_mem (linearFunction_mem _) hF) (derivation_mem _ hF)

theorem integralPart_eq_zero (hu : IsSmoothForm (𝓡 n) u) (inA : Bool) (I : {I : List ι // I ≠ []})
    (c : (compositeFields n N ι s).Index)
    (h : (compositeFields n N ι s).degree c ≠ compositeDegree n inA I.1.length + p - n) :
    integralPart (s := s) o hu inA I c = 0 := by
  obtain ⟨b, K, r⟩ := c
  rw [integralPart]
  split_ifs with hc
  · obtain ⟨rfl, rfl⟩ := hc
    have hr : p + r ≠ finrank ℝ (EuclideanSpace ℝ (Fin n)) := fun hr => h (by
      rw [finrank_euclideanSpace_fin] at hr
      show compositeDegree n b K.1.length - (r : ℤ) = compositeDegree n b K.1.length + p - n
      omega)
    exact LinearMap.ext fun α => mul_eq_zero_of_right _ (integral_of_ne o hr)
  · rfl

/-- The integral of a field has the degree of the field and of the form, less `d - 1`. -/
theorem hasDegree_fieldIntegral (hu : IsSmoothForm (𝓡 n) u) (inA : Bool)
    (I : {I : List ι // I ≠ []}) :
    HasDegree (W := compositeFields n N ι s) (compositeDegree n inA I.1.length + p - n)
      (fieldIntegral o hu inA I) :=
  hasDegree_linearFunction fun c hc => integralPart_eq_zero o hu inA I c hc

/-- **The product `•` adds degrees**, as the degree of a composite field is that of its letters less
`d - 1` for each letter but one. -/
theorem hasDegree_bullet (hu : IsSmoothForm (𝓡 n) u) (inA : Bool) (j : ι)
    {F : List (compositeFields n N ι s).Point → ℝ} {m : ℤ} (hF : HasDegree m F) :
    HasDegree (compositeDegree n inA 1 + p - n + m) (bullet o hu inA j F) := by
  have h := hasDegree_derivation (attach hu inA j) hF
  rw [show m - (n - p - compositeDegree n inA 1) = compositeDegree n inA 1 + p - n + m by ring] at h
  exact ((hasDegree_fieldIntegral o hu inA (letter j)).mul hF).add h

/-- The integral `∫ u ∧ v ∧ α` with the first two forms exchanged. -/
theorem integral_exchange (u : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin p]→L[ℝ] ℝ)
    (v : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ)
    (α : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin r]→L[ℝ] ℝ) :
    integral (𝓡 n) o (wedgeForms u (wedgeForms v α)) =
      (-1) ^ (p * q) * integral (𝓡 n) o (wedgeForms (wedgeForms v u) α) := by
  rw [← integral_wedgeForms_assoc, LocalCohomology.wedgeForms_comm u v,
    LocalCohomology.wedgeForms_smul_left, LocalCohomology.wedgeForms_castForm_left]
  by_cases h : p + q + r = finrank ℝ (EuclideanSpace ℝ (Fin n))
  · rw [LocalCohomology.integral_smul_form o _ _ h, LocalCohomology.integral_castForm]
  · rw [integral_of_ne o h, integral_of_ne o (by omega), mul_zero]

theorem sign_exchange (a : ℤ) (p q r : ℕ) :
    koszulSign ℝ (a - (p + r : ℕ)) ((p + q + r : ℕ) + q) *
        (koszulSign ℝ r ((p + q + r : ℕ) + p) * (-1) ^ (q * p)) =
      koszulSign ℝ 1 (a * ((p + q + r : ℕ) + q) + p * (p + q + r : ℕ)) *
        koszulSign ℝ (2 * a - (p + q + r : ℕ) - r) ((p + q + r : ℕ) + (p + q : ℕ)) := by
  have h1 : ((-1 : ℝ)) ^ (q * p) = koszulSign ℝ q p := by
    rw [koszulSign, ← Nat.cast_mul, Int.negOnePow_def, zpow_natCast]
    simp
  rw [h1]
  simp only [koszulSign, ← Int.cast_mul, ← Units.val_mul, ← Int.negOnePow_add]
  congr 2
  rw [Int.negOnePow_eq_iff]
  refine ⟨q ^ 2 + p * q + p * r + q * r + (p + q + r) * r - a * (2 * (p + q + r) - r), ?_⟩
  push_cast
  ring

/-- The contribution of the diagonal to the product of `∫ u 𝔸ⁱ` and `∫ v 𝔸ʲ`: up to its sign, the
integral of the composite field `[𝔸ⁱ 𝔸ʲ]` with the form `u v`. -/
def diagonal (hu : IsSmoothForm (𝓡 n) u) (hv : IsSmoothForm (𝓡 n) v) (inA : Bool) (i j : ι) :
    List (compositeFields n N ι s).Point → ℝ :=
  koszulSign ℝ 1 (compositeDegree n inA 1 * (n + q) + p * n) •
    fieldIntegral o (WedgeAlgebra.isSmoothForm_wedgeForms hu hv) inA (pair i j)

theorem derivation_attach (hu : IsSmoothForm (𝓡 n) u) (hv : IsSmoothForm (𝓡 n) v) (inA : Bool)
    (i j : ι) :
    derivation (attach (s := s) hu inA i) (fieldIntegral o hv inA (letter j)) =
      diagonal o hu hv inA i j := by
  rw [diagonal]
  funext l
  rcases l with _ | ⟨x, _ | ⟨y, l⟩⟩
  · exact (mul_zero _).symm
  · rw [derivation_cons, show derivation (attach (s := s) hu inA i) (insertion x
      (fieldIntegral o hv inA (letter j))) [] = 0 from rfl, mul_zero, add_zero]
    obtain ⟨⟨b, ⟨_ | ⟨k, _ | ⟨k', I⟩⟩, hK⟩, r⟩, α⟩ := x
    · exact absurd rfl hK
    · simp [GradedMap.apply, attach, fieldIntegral, integralPart, linearFunction, pair]
    · by_cases h : b = inA ∧ k = i ∧ k' = j ∧ I = []
      · obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        have hint : integralAgainst o hv (bif b then s else sᶜ) (p + r)
              (wedgeLeft hu (bif b then s else sᶜ) r α) =
            (-1) ^ (q * p) * integralAgainst o (WedgeAlgebra.isSmoothForm_wedgeForms hu hv)
              (bif b then s else sᶜ) r α := integral_exchange o v u _
        have hdeg : compositeDegree n b 2 = 2 * compositeDegree n b 1 - n := by
          cases b <;> simp [compositeDegree]
        simp [GradedMap.apply, attach, fieldIntegral, integralPart, linearFunction, pair, hint,
          hdeg]
        by_cases hn : p + q + r = n
        · have h := sign_exchange (compositeDegree n b 1) p q r
          rw [hn] at h
          push_cast at h
          rw [← mul_assoc (koszulSign ℝ 1 _), ← h]
          ring
        · rw [show integralAgainst o (WedgeAlgebra.isSmoothForm_wedgeForms hu hv)
              (bif b then s else sᶜ) r α = 0 from integral_of_ne o (by
                rwa [finrank_euclideanSpace_fin])]
          ring
      · have h1 : ¬ (b = inA ∧ (⟨k :: k' :: I, hK⟩ : {I : List ι // I ≠ []}) = pair i j) :=
          fun h' => h ⟨h'.1, by simpa using congrArg Subtype.val h'.2⟩
        by_cases h2 : b = inA ∧ k = i
        · have h3 : ¬ (b = inA ∧ (⟨k' :: I, List.cons_ne_nil _ _⟩ : {I : List ι // I ≠ []}) =
              letter j) := fun h' => h ⟨h2.1, h2.2, by simpa using congrArg Subtype.val h'.2⟩
          simp only [GradedMap.apply, attach, fieldIntegral, integralPart, linearFunction,
            if_pos h2, List.map_cons, List.map_nil, List.sum_singleton, if_neg h3, Pi.smul_apply,
            if_neg h1]
          exact (smul_zero _).symm
        · simp only [GradedMap.apply, attach, fieldIntegral, integralPart, linearFunction,
            if_neg h2, List.map_nil, List.sum_nil, Pi.smul_apply, if_neg h1]
          exact (smul_zero _).symm
  · rw [derivation_eq_zero_of_length (k := 1) _ (fun l hl => ?_) _ (by simp)]
    · exact (mul_zero _).symm
    · rcases l with _ | ⟨x, _ | ⟨y, l⟩⟩
      · rfl
      · exact absurd rfl hl
      · rfl

/-- **The product of two integrals** of boundary fields is their ordinary product and the integral
of the composite field `[𝔸ⁱ 𝔸ʲ]` on the diagonal. -/
theorem bullet_fieldIntegral (hu : IsSmoothForm (𝓡 n) u) (hv : IsSmoothForm (𝓡 n) v) (inA : Bool)
    (i j : ι) :
    bullet (s := s) o hu inA i (fieldIntegral o hv inA (letter j)) =
      mul (fieldIntegral o hu inA (letter i)) (fieldIntegral o hv inA (letter j)) +
        diagonal o hu hv inA i j := by
  rw [bullet, derivation_attach]

/-- **The product with two integrals** has a diagonal term for each of them. -/
theorem bullet_mul (hu : IsSmoothForm (𝓡 n) u) (hv : IsSmoothForm (𝓡 n) v)
    (hw : IsSmoothForm (𝓡 n) w) (inA : Bool) (i j k : ι) :
    let V := fieldIntegral (s := s) o hv inA (letter j)
    let W := fieldIntegral (s := s) o hw inA (letter k)
    bullet o hu inA i (mul V W) = mul (fieldIntegral o hu inA (letter i)) (mul V W) +
      (mul (diagonal o hu hv inA i j) W +
        koszulSign ℝ (n - p - compositeDegree n inA 1) (compositeDegree n inA 1 + q - n) •
          mul V (diagonal o hu hw inA i k)) := by
  intro V W
  rw [bullet, derivation_mul, derivation_attach, derivation_attach,
    twist_of_hasDegree (hasDegree_fieldIntegral o hv inA (letter j)), BVBFV.smul_mul']
  rfl

/-! ### Higher functional derivatives -/

theorem fieldIntegral_cons_of_ne (hu : IsSmoothForm (𝓡 n) u) {inA b : Bool}
    {I K : {I : List ι // I ≠ []}} (h : K ≠ I) (r : ℕ)
    (α : sideForms n N (bif b then s else sᶜ) r) (l : List (compositeFields n N ι s).Point) :
    fieldIntegral o hu inA I (⟨(b, K, r), α⟩ :: l) = 0 := by
  rcases l with _ | ⟨y, l⟩
  · simp [fieldIntegral, integralPart, linearFunction, h]
  · rfl

/-- The derivative of an integral in the direction of a field `F` is the integral of `u F`. -/
theorem fieldIntegral_cons (hu : IsSmoothForm (𝓡 n) u) (inA : Bool)
    (I : {I : List ι // I ≠ []}) (r : ℕ) (F : sideForms n N (bif inA then s else sᶜ) r) :
    (fun l => fieldIntegral (s := s) o hu inA I (⟨(inA, I, r), F⟩ :: l)) =
      (koszulSign ℝ (compositeDegree n inA I.1.length - r) (n + p) *
        integral (𝓡 n) o (wedgeForms u F.1)) • one := by
  funext l
  rcases l with _ | ⟨y, l⟩
  · simp [fieldIntegral, integralPart, linearFunction, one]
    exact Or.inl rfl
  · simp [fieldIntegral, linearFunction, one]

/-- The ordinary product of two integrals of fields of one letter has the derivative zero in the
direction of a composite field. -/
theorem mul_fieldIntegral_cons_pair (hu : IsSmoothForm (𝓡 n) u) (hv : IsSmoothForm (𝓡 n) v)
    (inA : Bool) (i j : ι) (r : ℕ) (F : sideForms n N (bif inA then s else sᶜ) r) :
    (fun l => mul (fieldIntegral (s := s) o hu inA (letter i)) (fieldIntegral o hv inA (letter j))
      (⟨(inA, pair i j, r), F⟩ :: l)) = 0 := by
  have h : ∀ k, pair i j ≠ letter k := fun k h => by simpa using congrArg Subtype.val h
  funext l
  rw [mul_cons, show insertion _ (fieldIntegral o hu inA (letter i)) = 0 from
    funext fun l => fieldIntegral_cons_of_ne o hu (h i) r F l,
    show insertion _ (fieldIntegral o hv inA (letter j)) = 0 from
    funext fun l => fieldIntegral_cons_of_ne o hv (h j) r F l, zero_mul', mul_zero']
  exact add_zero 0

/-- **The second functional derivative** `∫ F δ²/δ𝔸ⁱδ𝔸ʲ`, read as the first derivative by the
composite field `[𝔸ⁱ 𝔸ʲ]`, takes the product of `∫ u 𝔸ⁱ` and `∫ v 𝔸ʲ` to the integral of `u v F`. -/
theorem bullet_cons_pair (hu : IsSmoothForm (𝓡 n) u) (hv : IsSmoothForm (𝓡 n) v) (inA : Bool)
    (i j : ι) (r : ℕ) (F : sideForms n N (bif inA then s else sᶜ) r) :
    (fun l => bullet (s := s) o hu inA i (fieldIntegral o hv inA (letter j))
        (⟨(inA, pair i j, r), F⟩ :: l)) =
      (koszulSign ℝ 1 (compositeDegree n inA 1 * (n + q) + p * n) *
        koszulSign ℝ (compositeDegree n inA 2 - r) (n + (p + q)) *
          integral (𝓡 n) o (wedgeForms (wedgeForms u v) F.1)) • one := by
  rw [bullet_fieldIntegral]
  have h := fieldIntegral_cons (s := s) o (WedgeAlgebra.isSmoothForm_wedgeForms hu hv) inA
    (pair i j) r F
  funext l
  have h0 := congrFun (mul_fieldIntegral_cons_pair o hu hv inA i j r F) l
  have h1 := congrFun h l
  simp only [diagonal, Pi.add_apply, Pi.smul_apply, Pi.zero_apply] at h0 h1 ⊢
  rw [h0, h1, zero_add]
  simp [mul_assoc]

/-! ### The residual fields of a manifold -/

section Residual

open ResidualCoordinates

variable {P : PolarisedManifold n} {gf : GaugeFixing P}

/-- The unit vector of a residual coordinate is the number one on its own line. -/
theorem unitVector_eq {ρ : Type} (δ : ρ → ℕ) (z : Bool × Unit × ρ) {g : ℤ}
    (h : (residualCoordinates Unit ρ δ).degree z = g) :
    unitVector δ z h =
      toDegreePart (W := residualCoordinates Unit ρ δ) z h (LinearMap.id : ℝ →ₗ[ℝ] ℝ) 1 :=
  rfl

/-- **The residual coordinates are canonical coordinates on the residual fields** `V_M`.  For dual
bases of `H(M, ∂₁M)` and `H(M, ∂₂M)` their space is in each degree that of the residual fields: the
unit vector of `z^i` is the class `[χ_i]`, that of `z⁺_i` the class `[χ^i]`, and these classes are
dual to each other for the BV form `b`, up to the sign `(-1)^(1 + (d - 1) deg z^i)`. -/
theorem exists_linearEquiv_residualFields
    {b : ∀ g h, ResidualFields P g →ₗ[ℝ] ResidualFields P h →ₗ[ℝ] ℝ} (hb : IsResidualPairing P b)
    (c : ResidualBases gf) :
    ∃ E : ∀ g, (residualCoordinates Unit c.gaugeData.Res c.gaugeData.deg).degreePart g ≃ₗ[ℝ]
        ResidualFields P g,
      (∀ (p : Fin (n + 2)) (i : Fin (c.rank p)),
        E (1 - p) (unitVector c.gaugeData.deg (true, (), ⟨p, i⟩) rfl) =
          residualA P p (c.basisA p i) ∧
        E _ (unitVector c.gaugeData.deg (false, (), ⟨p, i⟩) (dualDegree_eq p)) =
          residualB P (n + 1 - p) (c.basisB p i)) ∧
      ∀ r s : Σ p : Fin (n + 2), Fin (c.rank p),
        b _ _ (residualA P r.1 (c.basisA r.1 r.2)) (residualB P (n + 1 - s.1) (c.basisB s.1 s.2)) =
          if r = s then (-1) ^ (1 + n * (1 + r.1)) else 0 := by
  obtain ⟨E, hE⟩ := ResidualCoordinates.exists_linearEquiv_residualFields c
  exact ⟨E, hE, (FurtherNotions.OddSymplectic.isDarbouxBasis_residualBases hb c).pairing⟩

/-- **Every odd symplectic space is a space of residual coordinates**, for some index set and
degrees; the unit vectors of `z^r` and `z⁺_r` are dual to each other. -/
theorem exists_linearEquiv_of_isOddSymplectic {V : ℤ → Type} [∀ g, AddCommGroup (V g)]
    [∀ g, Module ℝ (V g)] {b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ} (hb : IsOddSymplectic b) :
    ∃ (ρ : Type) (_ : Fintype ρ) (_ : DecidableEq ρ) (δ : ρ → ℕ)
      (E : ∀ g, (residualCoordinates Unit ρ δ).degreePart g ≃ₗ[ℝ] V g),
      let z : ∀ r, V (1 - δ r) := fun r =>
        E _ (unitVector δ (true, (), r) rfl)
      let z' : ∀ r, V (δ r - 2) := fun r =>
        E _ (unitVector δ (false, (), r) rfl)
      ∀ r s, b _ _ (z r) (z' s) = (if r = s then 1 else 0) ∧ b _ _ (z r) (z s) = 0 ∧
        b _ _ (z' r) (z' s) = 0 :=
  ResidualCoordinates.exists_linearEquiv_of_isOddSymplectic hb

end Residual

/-! ### Functions of residual and boundary fields -/

section Space

variable {ρ : Type} {deg : ρ → ℕ}

omit [T2Space N] [CompactSpace N] in
/-- **The degrees of residual and boundary fields fit together**: the terms `∫ b 𝔸` and `∫ 𝔹 a` of
the action have degree zero.  In the first a form `𝔸` of degree `q` meets the dual class of a class
of degree `deg r`, in the second a form `𝔹` meets the class itself. -/
theorem degree_action (i : ι) (r : ρ) (q : ℕ) :
    (q + (n + 1) = n + deg r → (compositeSpace n N ι ρ s deg).degree (Sum.inl (false, i, r)) +
      (compositeSpace n N ι ρ s deg).degree
        (Sum.inr (true, ⟨[i], List.cons_ne_nil _ _⟩, q)) = 0) ∧
    (q + deg r = n → (compositeSpace n N ι ρ s deg).degree
        (Sum.inr (false, ⟨[i], List.cons_ne_nil _ _⟩, q)) +
      (compositeSpace n N ι ρ s deg).degree (Sum.inl (true, i, r)) = 0) := by
  constructor <;> intro h <;> simp [compositeSpace, compositeDegree] <;> omega

open Classical in
/-- The coordinate `z^{i,r}` or `z⁺_{i,r}` as a function on the whole space. -/
def coordinate (z : Bool × ι × ρ) : List (compositeSpace n N ι ρ s deg).Point → ℝ :=
  linearFunction fun
    | Sum.inl z' => (if z' = z then LinearMap.id else 0 : ℝ →ₗ[ℝ] ℝ)
    | Sum.inr _ => 0

/-- The integral `∫ u [𝔸^I]` or `∫ u [𝔹_I]` as a function on the whole space. -/
def spaceIntegral (hu : IsSmoothForm (𝓡 n) u) (inA : Bool) (I : {I : List ι // I ≠ []}) :
    List (compositeSpace n N ι ρ s deg).Point → ℝ :=
  linearFunction fun
    | Sum.inl _ => 0
    | Sum.inr c => integralPart o hu inA I c

omit [T2Space N] [CompactSpace N] in
theorem hasDegree_coordinate (z : Bool × ι × ρ) :
    HasDegree ((residualCoordinates ι ρ deg).degree z)
      (coordinate (n := n) (N := N) (s := s) (deg := deg) z) :=
  hasDegree_linearFunction fun
    | Sum.inl z' => fun h => if_neg fun (h' : z' = z) => h (h' ▸ rfl)
    | Sum.inr _ => fun _ => rfl

theorem hasDegree_spaceIntegral (hu : IsSmoothForm (𝓡 n) u) (inA : Bool)
    (I : {I : List ι // I ≠ []}) :
    HasDegree (compositeDegree n inA I.1.length + p - n)
      (spaceIntegral (s := s) (deg := deg) o hu inA I) :=
  hasDegree_linearFunction fun
    | Sum.inl _ => fun _ => rfl
    | Sum.inr c => fun h => integralPart_eq_zero o hu inA I c h

/-- The product of `z⁺_r` and the integral `∫ u 𝔸` with a form of degree `d - deg r` has degree
zero. -/
theorem hasDegree_mul_fieldA (hu : IsSmoothForm (𝓡 n) u) (i : ι) (r : ρ) (h : p + deg r = n + 1) :
    HasDegree 0 (mul (coordinate (n := n) (N := N) (s := s) (deg := deg) (false, i, r))
      (spaceIntegral o hu true (letter i))) := by
  have h' := (hasDegree_coordinate (n := n) (N := N) (s := s) (deg := deg) (false, i, r)).mul
    (hasDegree_spaceIntegral o hu true (letter i))
  convert h' using 1
  simp [compositeDegree]
  omega

/-- The product of the integral `∫ 𝔹 u` with a form of degree `deg r` and `z^r` has degree zero. -/
theorem hasDegree_mul_fieldB (hu : IsSmoothForm (𝓡 n) u) (i : ι) (r : ρ) (h : p = deg r) :
    HasDegree 0 (mul (spaceIntegral o hu false (letter i))
      (coordinate (n := n) (N := N) (s := s) (deg := deg) (true, i, r))) := by
  have h' := (hasDegree_spaceIntegral o hu false (letter i)).mul
    (hasDegree_coordinate (n := n) (N := N) (s := s) (deg := deg) (true, i, r))
  convert h' using 1
  simp [compositeDegree]
  omega

theorem mul_coordinate_apply (hu : IsSmoothForm (𝓡 n) u) (inA : Bool) (I : {I : List ι // I ≠ []})
    (z : Bool × ι × ρ) (t : ℝ) (c : (compositeFields n N ι s).Index)
    (α : (compositeFields n N ι s).space c) :
    mul (coordinate (deg := deg) z) (spaceIntegral o hu inA I) [⟨Sum.inl z, t⟩, ⟨Sum.inr c, α⟩] =
      t * integralPart o hu inA I c α := by
  simp only [mul, splits, coordinate, spaceIntegral, linearFunction, List.flatMap_cons,
    List.flatMap_nil, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.append_nil,
    List.cons_append, List.nil_append, if_true, mul_zero, add_zero, zero_add]
  refine (congrArg₂ (· + ·) (mul_eq_zero_of_right _ (mul_eq_zero_of_left rfl _))
    (congrArg (fun a => a * 1 * (t * integralPart o hu inA I c α)) (?_ : _ = (1 : ℝ)))).trans ?_
  · simp [koszulSign, GradedSpace.listDegree]
  · ring

end Space

section Action

variable {P : PolarisedManifold n} {gf : GaugeFixing P} (c : ResidualBases gf)

/-- **The term `∫ b 𝔸` of the effective action**, a function of the residual field `b = ∑ z⁺_r χ^r`
and of the boundary field `𝔸`. -/
def actionTerm :
    List (compositeSpace n P.N Unit c.gaugeData.Res P.aPart c.gaugeData.deg).Point → ℝ :=
  ∑ r : c.gaugeData.Res, mul (coordinate (false, (), r))
    (spaceIntegral P.boundaryOrientation
      ((gf.repB _ (c.basisB r.1 r.2)).1.2.1.pullback P.smooth_incl) true (letter ()))

theorem actionTerm_mem : actionTerm c ∈ formalFunctions _ ℝ :=
  Submodule.sum_mem _ fun _ _ => mul_mem (linearFunction_mem _) (linearFunction_mem _)

/-- **The action has degree zero.** -/
theorem hasDegree_actionTerm : HasDegree 0 (actionTerm c) := by
  intro l hl
  rw [actionTerm, Finset.sum_apply]
  refine Finset.sum_eq_zero fun r _ => hasDegree_mul_fieldA _ _ () r ?_ l hl
  have h := r.1.2
  show n + 1 - (r.1 : ℕ) + (r.1 : ℕ) = n + 1
  omega

end Action

/-! ### The disc and its boundary circle -/

section Disc

open ClosedDisc

/-- The constant function one on the circle. -/
def unit (y : disc.N) : TangentSpace (𝓡 1) y [⋀^Fin 0]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡 1) y) (Fin 0) (1 : ℝ)

theorem isSmoothForm_unit : IsSmoothForm (𝓡 1) unit :=
  isSmoothForm_constOfIsEmpty_const 1

/-- The angular form of integral one on the circle. -/
def angle : sideForms 1 disc.N disc.aPart 1 :=
  ⟨pullback (𝓡 1) (𝓡∂ (1 + 1)) (ClosedBall.sphereInclusion 1) turn,
    isSmoothForm_turn.pullback (ClosedBall.contMDiff_sphereInclusion 1),
    fun _ hy => absurd (Set.mem_univ _) hy⟩

theorem wedgeForms_unit {q : ℕ} (α : (y : disc.N) → TangentSpace (𝓡 1) y [⋀^Fin q]→L[ℝ] ℝ) :
    wedgeForms unit α = LocalCohomology.castForm (Nat.zero_add q).symm α := by
  funext y
  refine ContinuousAlternatingMap.ext fun v => ?_
  refine (LocalCohomology.wedgeAt_degree_zero (E := EuclideanSpace ℝ (Fin 1)) _ _ v).trans ?_
  rw [LocalCohomology.castForm_apply]
  exact one_mul _

theorem integral_angle : integral (𝓡 1) disc.boundaryOrientation (wedgeForms unit angle.1) = 1 := by
  rw [wedgeForms_unit, LocalCohomology.integral_castForm]
  exact integral_turn

/-- **On the circle that bounds the disc** the product of `∫ 𝔸` with itself depends on the composite
field `[𝔸 𝔸]`, on which the ordinary product does not depend. -/
theorem circle_bullet :
    (fun l => bullet disc.boundaryOrientation isSmoothForm_unit true ()
      (fieldIntegral disc.boundaryOrientation isSmoothForm_unit true (letter ()))
      (⟨(true, pair () (), 1), angle⟩ :: l)) =
        (-1 : ℝ) • one (W := compositeFields 1 disc.N Unit disc.aPart) := by
  refine (bullet_cons_pair disc.boundaryOrientation isSmoothForm_unit isSmoothForm_unit true () ()
    1 angle).trans ?_
  rw [wedgeForms_unit, LocalCohomology.wedgeForms_castForm_left, LocalCohomology.integral_castForm,
    integral_angle]
  simp [compositeDegree, koszulSign]

/-- Dual bases for the disc: the classes of the area form and of the constant one. -/
def discBases : ResidualBases ClosedDisc.gauge :=
  ⟨rank, basisA, basisB, duality_basis⟩

/-- The index of the class of the area form. -/
def areaIndex : discBases.gaugeData.Res :=
  ⟨(2 : Fin 3), (0 : Fin 1)⟩

theorem eq_areaIndex : ∀ r : discBases.gaugeData.Res, r = areaIndex
  | ⟨0, i⟩ => Fin.elim0 i
  | ⟨1, i⟩ => Fin.elim0 i
  | ⟨2, i⟩ => congrArg _ (Subsingleton.elim (α := Fin 1) i 0)

/-- **The disc has two residual coordinates**, `z` of degree `-1` and `z⁺` of degree `0`. -/
theorem disc_residualCoordinates (z : Bool × Unit × discBases.gaugeData.Res) :
    z.2.2 = areaIndex ∧
      (residualCoordinates Unit discBases.gaugeData.Res discBases.gaugeData.deg).degree z =
        if z.1 then -1 else 0 := by
  obtain ⟨b, ⟨⟩, r⟩ := z
  obtain rfl := eq_areaIndex r
  refine ⟨rfl, ?_⟩
  cases b <;> rfl

/-- **The action of the disc** is `z⁺ ∫ 𝔸`: its value is one on `z⁺ = 1` and the angular form. -/
theorem disc_actionTerm :
    actionTerm discBases [⟨Sum.inl (false, (), areaIndex), (1 : ℝ)⟩,
      ⟨Sum.inr (true, letter (), 1), angle⟩] = 1 := by
  have hu : pullback (𝓡 1) (𝓡∂ (1 + 1)) disc.incl
      (ClosedDisc.gauge.repB 0 (basisB 2 (0 : Fin 1))).1.1 = unit := by
    rw [show ClosedDisc.gauge.repB 0 (basisB 2 (0 : Fin 1)) = constantOne from
      repB_basisB (0 : Fin 1)]
    rfl
  rw [actionTerm, Finset.sum_apply, Finset.sum_eq_single areaIndex
    (fun r _ h => absurd (eq_areaIndex r) h) fun h => absurd (Finset.mem_univ _) h]
  refine (mul_coordinate_apply _ _ _ _ _ _ _ _).trans ((one_mul _).trans ?_)
  rw [integralPart, if_pos ⟨rfl, rfl⟩]
  refine (congrArg₂ (· * ·) (?_ : _ = (1 : ℝ)) ((congrArg (fun w => integral (𝓡 1)
    disc.boundaryOrientation (wedgeForms w angle.1)) hu).trans integral_angle)).trans (mul_one 1)
  simp [compositeDegree, koszulSign]

end Disc

end

end Supplements.CompositeFields
