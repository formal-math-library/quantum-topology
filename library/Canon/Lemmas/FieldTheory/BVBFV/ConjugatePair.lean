/-
States that depend on one pair of conjugate residual coordinates.
-/
import Canon.FieldTheory.BVBFV.RegularFunctional
import Canon.Lemmas.FieldTheory.BVBFV.BoundaryDerivative
import Canon.Lemmas.Manifold.WedgeAlgebra.Pointwise
import Canon.Lemmas.FieldTheory.BVBFV.OddSymplectic
import Canon.Lemmas.FieldTheory.BVBFV.VectorField
import Mathlib.LinearAlgebra.StdBasis

/-!
# States on one conjugate pair of coordinates

The residual space with one line in each of the degrees `d` and `-1 - d`, its pairing, its
half-density and the product of its two coordinates.  A functional of the residual fields alone is
regular and is annihilated by the boundary operator.

## Main results

* `BVBFV.ConjugatePair.isRegular_of_isResidual`
* `BVBFV.ConjugatePair.quantumOperator_dualPair`
-/

open Module
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV.ConjugatePair

variable {n : ℕ} {P : PolarisedManifold n}
  {V : ℤ → Type} [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)]

/-- The fields of a state on residual fields `V`. -/
abbrev fields (P : PolarisedManifold n) (V : ℤ → Type) [∀ g, AddCommGroup (V g)]
    [∀ g, Module ℝ (V g)] : GradedSpace.{0} :=
  (GradedSpace.ofDegrees V).prod (boundaryFields P)

/-! ### Functionals of the residual fields alone -/

/-- The functional does not depend on the boundary fields. -/
def IsResidual (f : List (fields P V).Point → ℂ) : Prop :=
  ∀ (pre post : List (fields P V).Point) (i : (boundaryFields P).Index)
    (β : (boundaryFields P).space i), f (pre ++ ⟨Sum.inr i, β⟩ :: post) = 0

/-- The constant one does not depend on the boundary fields. -/
theorem isResidual_one : IsResidual (one : List (fields P V).Point → ℂ) := by
  intro pre post i β; simp [one]

/-- The constant one is a formal functional. -/
theorem one_mem : (one : List (fields P V).Point → ℂ) ∈ formalFunctionals (fields P V) ℂ := by
  refine ⟨?_, ?_, ?_⟩ <;> intros <;> simp [one]

/-- A product with a zero factor vanishes. -/
theorem wedgeValue_zero_cons {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (q : ℕ)
    (l : List (HomForm E)) {N : ℕ} (w : Fin N → E) : wedgeValue (⟨q, 0⟩ :: l) w = 0 := by
  unfold wedgeValue
  split_ifs with h
  · show Manifold.wedgeAt (0 : E [⋀^Fin q]→L[ℝ] ℝ) (wedgeList l) _ = 0
    rw [← zero_smul ℝ (0 : E [⋀^Fin q]→L[ℝ] ℝ), Manifold.WedgeAlgebra.wedgeAt_smul_left, zero_smul]
    rfl
  · rfl

/-- A constant alone is its own product. -/
theorem wedgeValue_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (a : ℝ) {N : ℕ}
    (hN : N = 0) (w : Fin N → E) :
    wedgeValue [⟨0, ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) a⟩] w = a := by
  subst hN
  rw [wedgeValue, dif_pos (show degreeSum [⟨0, ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) a⟩] = 0 from rfl)]
  show Manifold.wedgeAt (ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) a)
    (ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (1 : ℝ)) _ = a
  refine (Manifold.WedgeAlgebra.wedgeAt_apply _ _ _).trans ?_
  have : IsEmpty (Fin (0 + 0)) := inferInstanceAs (IsEmpty (Fin 0))
  simp only [Manifold.WedgeAlgebra.altSum]
  rw [Fintype.sum_subsingleton _ (1 : Equiv.Perm (Fin (0 + 0)))]
  simp

/-- A functional of the residual fields alone is regular. -/
theorem isRegular_of_isResidual {f : List (fields P V).Point → ℂ}
    (hf : f ∈ formalFunctionals (fields P V) ℂ) (h : IsResidual f) : IsRegular f := by
  refine ⟨hf, fun r m i => ?_⟩
  rcases m with _ | m
  · refine ⟨0, fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ (PowerVector n 0) (Fin 0)
        (f (r.map fun x => ⟨Sum.inl x.1, x.2⟩)).re,
      fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ (PowerVector n 0) (Fin 0)
        (f (r.map fun x => ⟨Sum.inl x.1, x.2⟩)).im, fun c => ?_, fun c => ?_, fun β => ?_⟩
    · exact contDiffOn_const.congr fun u _ => by rw [Subsingleton.elim u 0]
    · exact contDiffOn_const.congr fun u _ => by rw [Subsingleton.elim u 0]
    simp [boundaryPowerIntegral, configurationIntegrand, configurationSign, wedgeValue_const,
      mul_comm Complex.I, Complex.re_add_im]
    rw [finsum_eq_single _ default fun x hx => absurd (Subsingleton.elim x _) hx]
    simp [MeasureTheory.measureReal_def, MeasureTheory.Measure.volume_eq_prod,
      ← Set.univ_prod_univ, MeasureTheory.volume_pi]
  · refine ⟨0, 0, 0, fun c => ?_, fun c => ?_, fun β => ?_⟩
    · exact (contDiffOn_const (c := 0)).congr fun u _ => by ext; simp
    · exact (contDiffOn_const (c := 0)).congr fun u _ => by ext; simp
    · rw [List.ofFn_succ, h]
      simp [boundaryPowerIntegral, configurationIntegrand, wedgeValue_zero_cons]

/-- A multiple of the constant one is regular. -/
theorem isRegular_smul_one (c : ℂ) : IsRegular (c • one : List (fields P V).Point → ℂ) :=
  isRegular_of_isResidual (Submodule.smul_mem _ _ one_mem)
    fun pre post i β => by simp [isResidual_one pre post i β]

/-- The vector field of `Ω` does not see the residual fields. -/
theorem derivation_of_isResidual {f : List (fields P V).Point → ℂ} (h : IsResidual f) :
    derivation (boundaryDerivative P) f = 0 := by
  have key : ∀ l pre, derivationAux (boundaryDerivative P) f pre l = 0 := by
    intro l
    induction l with
    | nil => intro pre; rfl
    | cons x l ih =>
      intro pre
      show _ * _ + derivationAux _ f _ l = 0
      rw [ih, add_zero]
      obtain ⟨i, v⟩ := x
      rcases i with i | q | q
      · simp [GradedMap.apply, boundaryDerivative]
      all_goals simpa [GradedMap.apply, boundaryDerivative] using Or.inr (h pre l _ _)
  funext l
  simp [derivation, key]

/-- The operator `Ω` does not see the residual fields. -/
theorem boundaryOperator_of_isResidual (ħ : ℝ) {f : List (fields P V).Point → ℂ}
    (h : IsResidual f) : abelianBoundaryOperator P ħ f = 0 := by
  classical
  have key : ∀ (l : List (fields P V).Point) f, IsResidual f →
      (boundaryVectorField P).derivation f l = 0 := by
    intro l
    induction l with
    | nil => exact fun _ _ => rfl
    | cons x l ih =>
      intro f h
      refine (congrArg₂ (· + ·) (Finset.sum_eq_zero fun i hi => ?_) (mul_eq_zero_of_right _
        (ih _ fun pre post i β => h (x :: pre) post i β))).trans (add_zero 0)
      obtain ⟨j | j, hj⟩ := i
      · refine (DFinsupp.mem_support_iff.1 hi ?_).elim
        obtain ⟨k | q | q, v⟩ := x
        · rfl
        all_goals exact DFinsupp.single_eq_of_ne fun h => Sum.inl_ne_inr (congrArg Subtype.val h)
      · exact h [] l j _
  exact funext fun l => mul_eq_zero_of_right _ (key l f h)

/-! ### The pair -/

/-- The dimensions. -/
@[reducible] def dim (d g : ℤ) : ℕ := if g = d ∨ g = -1 - d then 1 else 0

/-- A line in degree `d` and a line in degree `-1 - d`. -/
@[reducible] def pair (d g : ℤ) : Type := Fin (dim d g) → ℝ

/-- The sum of the entries. -/
def entrySum (d g : ℤ) : pair d g →ₗ[ℝ] ℝ := ∑ i, LinearMap.proj i

/-- The pairing of the two lines. -/
def form (d g h : ℤ) : pair d g →ₗ[ℝ] pair d h →ₗ[ℝ] ℝ :=
  if g + h = -1 then (entrySum d g).smulRight (entrySum d h) else 0

/-- The sum of the entries of a line is its entry. -/
theorem entrySum_apply {d g : ℤ} (h : dim d g = 1) (v : pair d g) (i : Fin (dim d g)) :
    entrySum d g v = v i := by
  have hs : Subsingleton (Fin (dim d g)) := by rw [h]; infer_instance
  simp only [entrySum, LinearMap.sum_apply, LinearMap.proj_apply]
  exact Fintype.sum_subsingleton _ i

/-- The pair is odd symplectic. -/
theorem isOddSymplectic_form (d : ℤ) : IsOddSymplectic (form d) := by
  refine ⟨fun g => inferInstance, ?_, fun g h hgh => by simp [form, hgh], fun g h v w => ?_,
    fun g v hv => funext fun i => ?_⟩
  · refine (Set.toFinite ({d, -1 - d} : Set ℤ)).subset fun g hg => ?_
    by_contra hne
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hne
    have : IsEmpty (Fin (dim d g)) := by rw [dim, if_neg hne]; infer_instance
    have : Nontrivial (pair d g) := hg
    exact not_subsingleton (pair d g) inferInstance
  · by_cases hgh : g + h = -1
    · simp [form, hgh, show h + g = -1 by omega, mul_comm]
    · simp [form, hgh, show ¬ (h + g = -1) by omega]
  · have hg : g = d ∨ g = -1 - d := by
      by_contra hg
      exact (Fin.cast (if_neg hg) i).elim0
    have h1 : dim d g = 1 := if_pos hg
    have h2 : dim d (-1 - g) = 1 := if_pos (by omega)
    have h := hv (-1 - g) (fun _ => 1)
    rw [form, if_pos (by omega), LinearMap.smulRight_apply, LinearMap.smul_apply, smul_eq_mul,
      entrySum_apply h1 v i, entrySum_apply h2 (fun _ => (1 : ℝ)) ⟨0, by omega⟩] at h
    simpa using h

/-- The standard graded basis. -/
def standard (d : ℤ) : GradedBasis (pair d) := fun g =>
  (Pi.basisFun ℝ (Fin (dim d g))).reindex (finCongr (finrank_fin_fun ℝ).symm)

/-- The Berezinian is the product of its two factors. -/
theorem berezinian_eq {d : ℤ} (e e' : GradedBasis (pair d)) :
    berezinian e e' = (e d).det (e' d) ^ ((d.negOnePow : ℤˣ) : ℤ) *
      (e (-1 - d)).det (e' (-1 - d)) ^ (((-1 - d).negOnePow : ℤˣ) : ℤ) := by
  have h : Function.mulSupport (fun g : ℤ =>
      (e g).det (e' g) ^ ((g.negOnePow : ℤˣ) : ℤ)) ⊆ (({d, -1 - d} : Finset ℤ) : Set ℤ) := by
    intro g hg
    by_contra hne
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hne
    have : IsEmpty (Fin (finrank ℝ (pair d g))) := by
      rw [finrank_fin_fun, dim, if_neg hne]; infer_instance
    exact hg (by simp)
  rw [berezinian, finprod_eq_prod_of_mulSupport_subset _ h, Finset.prod_pair (by omega)]

/-- The weight of a half-density of the pair. -/
def weight (d : ℤ) (e : GradedBasis (pair d)) : ℝ :=
  |berezinian (standard d) e| ^ (1 / 2 : ℝ)

/-- The weight changes as that of a half-density. -/
theorem weight_eq {d : ℤ} (e e' : GradedBasis (pair d)) :
    weight d e' = |berezinian e e'| ^ (1 / 2 : ℝ) * weight d e := by
  have h : ∀ g, (standard d g).det (e' g) = (standard d g).det (e g) * (e g).det (e' g) :=
    fun g => by
      rw [Basis.det_apply, Basis.det_apply, Basis.det_apply, ← Matrix.det_mul,
        Basis.toMatrix_mul_toMatrix]
  rw [weight, weight, ← Real.mul_rpow (abs_nonneg _) (abs_nonneg _), ← abs_mul,
    berezinian_eq (standard d) e', berezinian_eq (standard d) e, berezinian_eq e e', h d,
    h (-1 - d), mul_zpow, mul_zpow]
  congr 2
  ring

/-- The weight times a vector is a half-density. -/
theorem isHalfDensity_weight {d : ℤ} {X : Type} [AddCommGroup X] [Module ℝ X] (x : X) :
    IsHalfDensity fun e => weight d e • x := fun e e' => by
  show weight d e' • x = |berezinian e e'| ^ (1 / 2 : ℝ) • (weight d e • x)
  rw [smul_smul, weight_eq e e']

/-- The weight of the standard basis is one. -/
theorem weight_standard (d : ℤ) : weight d (standard d) = 1 := by
  rw [weight, berezinian_eq]
  simp [Basis.det_self]

/-- The coordinate of degree `g` at a point of the fields. -/
def coordAt (d g : ℤ) : (fields P (pair d)).Point → ℝ
  | ⟨Sum.inl h, v⟩ => if h.down = g then entrySum d h.down v else 0
  | ⟨Sum.inr _, _⟩ => 0

/-- A coordinate is additive. -/
theorem coordAt_add (d g : ℤ) (i : (fields P (pair d)).Index)
    (v v' : (fields P (pair d)).space i) :
    coordAt (P := P) d g ⟨i, v + v'⟩ = coordAt d g ⟨i, v⟩ + coordAt d g ⟨i, v'⟩ := by
  rcases i with i | j
  · by_cases h : i.down = g
    · simp only [coordAt, if_pos h]; exact map_add (entrySum d i.down) _ _
    · simp [coordAt, h]
  · simp [coordAt]

/-- A coordinate is homogeneous. -/
theorem coordAt_smul (d g : ℤ) (i : (fields P (pair d)).Index) (r : ℝ)
    (v : (fields P (pair d)).space i) :
    coordAt (P := P) d g ⟨i, r • v⟩ = r * coordAt d g ⟨i, v⟩ := by
  rcases i with i | j
  · by_cases h : i.down = g
    · simp only [coordAt, if_pos h]; exact map_smul (entrySum d i.down) r _
    · simp [coordAt, h]
  · simp [coordAt]

/-- A coordinate sees only its degree. -/
theorem coordAt_eq_zero {d g : ℤ} (x : (fields P (pair d)).Point)
    (h : (fields P (pair d)).degree x.1 ≠ g) : coordAt d g x = 0 := by
  obtain ⟨i | j, v⟩ := x
  · exact if_neg h
  · rfl

/-- The product of the two coordinates times `c`. -/
def dualPair (d : ℤ) (c : ℂ) : List (fields P (pair d)).Point → ℂ
  | [x, y] =>
      c * (coordAt d d x * coordAt d (-1 - d) y + coordAt d (-1 - d) x * coordAt d d y : ℝ)
  | _ => 0

/-- The product does not depend on the boundary fields. -/
theorem isResidual_dualPair (d : ℤ) (c : ℂ) : IsResidual (dualPair (P := P) d c) := by
  intro pre post i β
  rcases pre with _ | ⟨x, _ | ⟨y, pre⟩⟩ <;> rcases post with _ | ⟨z, _ | ⟨z', post⟩⟩ <;>
    simp [dualPair, coordAt]

/-- The product is a formal functional. -/
theorem dualPair_mem (d : ℤ) (c : ℂ) :
    dualPair (P := P) d c ∈ formalFunctionals (fields P (pair d)) ℂ := by
  refine ⟨?_, ?_, ?_⟩
  · intro pre post i v v'
    rcases pre with _ | ⟨x, _ | ⟨y, pre⟩⟩ <;> rcases post with _ | ⟨z, _ | ⟨z', post⟩⟩ <;>
      simp [dualPair, coordAt_add] <;> ring
  · intro pre post i r v
    rcases pre with _ | ⟨x, _ | ⟨y, pre⟩⟩ <;> rcases post with _ | ⟨z, _ | ⟨z', post⟩⟩ <;>
      simp [dualPair, coordAt_smul, Complex.real_smul] <;> ring
  · intro pre post x y
    rcases pre with _ | ⟨p, _ | ⟨q, _ | ⟨r, pre⟩⟩⟩ <;> rcases post with _ | ⟨z, post⟩ <;>
      simp only [dualPair, List.nil_append, List.cons_append, mul_zero]
    by_cases he : Even ((fields P (pair d)).degree x.1 * (fields P (pair d)).degree y.1)
    · rw [koszulSign, Int.negOnePow_even _ he]; push_cast; ring
    have h1 : coordAt d d x * coordAt d (-1 - d) y = 0 := by
      by_contra h
      obtain ⟨ha, hb⟩ := mul_ne_zero_iff.1 h
      refine he ?_
      rw [not_not.1 (mt (coordAt_eq_zero x) ha), not_not.1 (mt (coordAt_eq_zero y) hb)]
      exact even_mul_pair d
    have h2 : coordAt d (-1 - d) x * coordAt d d y = 0 := by
      by_contra h
      obtain ⟨ha, hb⟩ := mul_ne_zero_iff.1 h
      refine he ?_
      rw [not_not.1 (mt (coordAt_eq_zero x) ha), not_not.1 (mt (coordAt_eq_zero y) hb), mul_comm]
      exact even_mul_pair d
    simp [h1, h2, mul_comm (coordAt d d y), mul_comm (coordAt d (-1 - d) y)]
where
  even_mul_pair (d : ℤ) : Even (d * (-1 - d)) := by
    rcases Int.even_or_odd d with h | h
    · exact h.mul_right _
    · exact ((show Odd (-1 : ℤ) from ⟨-1, rfl⟩).sub_odd h).mul_left _

/-- The product has degree minus one. -/
theorem hasDegree_dualPair (d : ℤ) (c : ℂ) : HasDegree (-1) (dualPair (P := P) d c) := by
  intro l hl
  rcases l with _ | ⟨x, _ | ⟨y, _ | ⟨z, l⟩⟩⟩ <;> try rfl
  simp only [GradedSpace.listDegree, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hl
  have h1 : coordAt d d x * coordAt d (-1 - d) y = 0 := by
    by_contra h
    obtain ⟨ha, hb⟩ := mul_ne_zero_iff.1 h
    exact hl (by
      rw [not_not.1 (mt (coordAt_eq_zero x) ha), not_not.1 (mt (coordAt_eq_zero y) hb)]; ring)
  have h2 : coordAt d (-1 - d) x * coordAt d d y = 0 := by
    by_contra h
    obtain ⟨ha, hb⟩ := mul_ne_zero_iff.1 h
    exact hl (by
      rw [not_not.1 (mt (coordAt_eq_zero x) ha), not_not.1 (mt (coordAt_eq_zero y) hb)]; ring)
  simp [dualPair, h1, h2]

/-- A basis vector and its dual vector pair to one. -/
theorem entrySum_dualVector {d g : ℤ} (i : Basis.ofVectorSpaceIndex ℝ (pair d g)) :
    entrySum d g (Basis.ofVectorSpace ℝ (pair d g) i) *
      entrySum d (-1 - g)
        (dualVector (form d) g ((Basis.ofVectorSpace ℝ (pair d g)).coord i)) = 1 := by
  have hd := ((isOddSymplectic_form d).dualVector_spec g
    ((Basis.ofVectorSpace ℝ (pair d g)).coord i)).1 (Basis.ofVectorSpace ℝ (pair d g) i)
  rw [form, if_pos (by omega), LinearMap.smulRight_apply, LinearMap.smul_apply, smul_eq_mul,
    Basis.coord_apply, Basis.repr_self, Finsupp.single_eq_same] at hd
  exact hd

/-- The Laplacian takes the product to its coefficient. -/
theorem laplacian_dualPair (d : ℤ) (c : ℂ) :
    laplacian (form d) (dualPair (P := P) d c) = c • one := by
  funext l
  rcases l with _ | ⟨x, l⟩
  swap
  · rcases l with _ | ⟨y, l⟩ <;> simp [laplacian, one, dualPair]
  have key : ∀ g, (∑ᶠ i : Basis.ofVectorSpaceIndex ℝ (pair d g),
      dualPair (P := P) d c
        [leftPoint (boundaryFields P)
            (dualVector (form d) g ((Basis.ofVectorSpace ℝ (pair d g)).coord i)),
          leftPoint (boundaryFields P) (Basis.ofVectorSpace ℝ (pair d g) i)]) =
      if g = d ∨ g = -1 - d then c else 0 := by
    intro g
    rw [finsum_eq_sum_of_fintype]
    by_cases hg : g = d ∨ g = -1 - d
    · have hterm : ∀ i, dualPair (P := P) d c
          [leftPoint (boundaryFields P)
              (dualVector (form d) g ((Basis.ofVectorSpace ℝ (pair d g)).coord i)),
            leftPoint (boundaryFields P) (Basis.ofVectorSpace ℝ (pair d g) i)] = c := by
        intro i
        have hd := entrySum_dualVector i
        simp only [dualPair, leftPoint, coordAt]
        rcases hg with rfl | rfl
        · simp only [if_true, if_neg (show g ≠ -1 - g by omega),
            if_neg (show -1 - g ≠ g by omega), zero_mul, zero_add]
          rw [mul_comm (entrySum g (-1 - g) _), hd]
          simp
        · simp only [if_pos (show -1 - (-1 - d) = d by omega), if_true,
            if_neg (show -1 - (-1 - d) ≠ -1 - d by omega), zero_mul, add_zero]
          rw [mul_comm (entrySum d (-1 - (-1 - d)) _), hd]
          simp
      rw [if_pos hg]
      simp only [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← finrank_eq_card_basis (Basis.ofVectorSpace ℝ (pair d g)), finrank_fin_fun]
      simp [dim, hg]
    · rw [if_neg hg]
      refine Finset.sum_eq_zero fun i _ => ?_
      simp [dualPair, leftPoint, coordAt, show g ≠ d by omega, show g ≠ -1 - d by omega,
        show -1 - g ≠ d by omega, show -1 - g ≠ -1 - d by omega]
  simp only [laplacian, key]
  rw [finsum_eq_sum_of_support_subset (s := {d, -1 - d}) _ ?_]
  · rw [Finset.sum_pair (by omega)]
    simp [one, Complex.real_smul]
    ring
  · intro g hg
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff] at hg
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto

/-- The quantum operator takes the product to `ħ²` times its coefficient. -/
theorem quantumOperator_dualPair (d : ℤ) (ħ : ℝ) (c : ℂ) :
    quantumOperator (form d) ħ (dualPair (P := P) d c) = ((ħ ^ 2 : ℝ) * c) • one := by
  rw [quantumOperator, laplacian_dualPair,
    boundaryOperator_of_isResidual ħ (isResidual_dualPair d c), add_zero]
  funext l
  simp [Complex.real_smul, mul_assoc]

/-! ### No residual fields -/

/-- Without residual fields. -/
abbrev noFields : ℤ → Type := fun _ => Fin 0 → ℝ

/-- Without residual fields every Berezinian is one. -/
theorem berezinian_noFields (e e' : GradedBasis noFields) : berezinian e e' = 1 :=
  finprod_eq_one_of_forall_eq_one fun g => by
    have : IsEmpty (Fin (finrank ℝ (noFields g))) := by rw [finrank_fin_fun]; infer_instance
    simp

end BVBFV.ConjugatePair

end
