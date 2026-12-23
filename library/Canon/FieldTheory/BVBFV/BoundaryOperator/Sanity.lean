/-
Tests for the boundary operator and the Laplacian of the residual fields.
-/
import Canon.FieldTheory.BVBFV.BoundaryOperator
import Canon.FieldTheory.BVBFV.AbelianBF
import Canon.FieldTheory.BVBFV.Collapse.Sanity
import Canon.FieldTheory.BVBFV.FeynmanData.Sanity
import Canon.Lemmas.Manifold.DifferentialForm.Constant
import Canon.Lemmas.FurtherNotions.BVBFV.ResidualLaplacian
import Canon.Manifold.Integral.Sanity

/-!
# Tests for `BVBFV.boundaryDeRhamOperator`, `BVBFV.residualLaplacian` and
`BVBFV.perturbativeBoundaryOperator`

* `Ω₀` takes the composite field of `x` to `-i ħ` times that of `dx`, with the opposite sign
  behind an odd variable, has the sign of the number of letters in dimension three, kills a residual variable, and squares to zero on two fields;
* on fields of one letter `Ω₀` is the operator of abelian BF theory;
* `Δ` takes `z z⁺` to `-1` in odd dimension and to the sign of the form degree in even dimension,
  and `z z` to zero, squares to zero, and is the Laplacian of the pairing of the residual fields on
  every polarised manifold;
* `Ω_pert` starts at the first order, vanishes without monomials, and for `c A` in dimension one
  is `-i ħ c` times the composite `B`-field, or `-c` times the value on the `A`-field;
* two vertices joined by an edge collapse together, with the factor one half and a sign;
* on a circle a collapse without external fields gives the integral of its form;
* behind an odd residual coordinate a collapse has the opposite sign.
-/

namespace BVBFV.BoundaryOperatorSanity

noncomputable section

open scoped Manifold ContDiff
open CollapseSanity

/-- The half plane with residual coordinates of form degree zero (`false`) and one (`true`). -/
@[reducible] def opData : GaugeData 1 HalfPlane Line where
  incl := edgePoint
  aPart := Set.univ
  Res := Bool
  deg r := bif r then 1 else 0
  chi _ := fun _ => 0
  chiDual _ := fun _ => 0
  eta _ := 0

/-- The coordinate `y` on the line, as a boundary field. -/
def coordField : sideForms 1 Line (Set.univ : Set Line) 0 :=
  ⟨fun y => ContinuousAlternatingMap.constOfIsEmpty ℝ Line (Fin 0) (y 0),
    (Manifold.isSmoothForm_self_iff (E := Line) _).2
      ((ContinuousAlternatingMap.constOfIsEmptyLIE ℝ Line ℝ (Fin 0)).contDiff.comp
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff),
    fun y hy => absurd (Set.mem_univ y) hy⟩

/-- The form `dy` on the line, as a boundary field. -/
def diffField : sideForms 1 Line (Set.univ : Set Line) 1 :=
  ⟨fun _ => ContinuousAlternatingMap.ofSubsingleton ℝ Line ℝ (0 : Fin 1)
      (EuclideanSpace.proj (0 : Fin 1)),
    (Manifold.isSmoothForm_self_iff (E := Line) _).2 contDiff_const,
    fun y hy => absurd (Set.mem_univ y) hy⟩

/-- The composite field of one letter with the value `y`. -/
def coordVariable : (opData.variables Unit).Point :=
  ⟨Sum.inr (true, ⟨[()], List.cons_ne_nil _ _⟩, 0), coordField⟩

/-- The composite field of one letter with the value `dy`. -/
def diffVariable : (opData.variables Unit).Point :=
  ⟨Sum.inr (true, ⟨[()], List.cons_ne_nil _ _⟩, 1), diffField⟩

/-- The composite field of one letter with the value `-dy`. -/
def negDiffVariable : (opData.variables Unit).Point :=
  ⟨Sum.inr (true, ⟨[()], List.cons_ne_nil _ _⟩, 1), (-1 : ℝ) • diffField⟩

/-- The space, with the plane as boundary in the `A`-representation. -/
@[reducible] def spaceData : GaugeData 2 (EuclideanHalfSpace (2 + 1)) (EuclideanSpace ℝ (Fin 2)) where
  incl := fun _ => 0
  aPart := Set.univ
  Res := Empty
  deg r := r.elim
  chi r := r.elim
  chiDual r := r.elim
  eta _ := 0

/-- The coordinate `y` on the plane, as a boundary field. -/
def planeCoord : sideForms 2 (EuclideanSpace ℝ (Fin 2)) (Set.univ : Set _) 0 :=
  ⟨fun y => ContinuousAlternatingMap.constOfIsEmpty ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 0) (y 0),
    (Manifold.isSmoothForm_self_iff (E := EuclideanSpace ℝ (Fin 2)) _).2
      ((ContinuousAlternatingMap.constOfIsEmptyLIE ℝ (EuclideanSpace ℝ (Fin 2)) ℝ
        (Fin 0)).contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff),
    fun y hy => absurd (Set.mem_univ y) hy⟩

/-- The form `dy` on the plane, as a boundary field. -/
def planeDiff : sideForms 2 (EuclideanSpace ℝ (Fin 2)) (Set.univ : Set _) 1 :=
  ⟨fun _ => ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin 2)) ℝ (0 : Fin 1)
      (EuclideanSpace.proj (0 : Fin 2)),
    (Manifold.isSmoothForm_self_iff (E := EuclideanSpace ℝ (Fin 2)) _).2 contDiff_const,
    fun y hy => absurd (Set.mem_univ y) hy⟩

/-- The exterior derivative of `y` on the plane is `dy`. -/
theorem extDeriv_planeCoord : Manifold.extDeriv (𝓡 2) planeCoord.1 = planeDiff.1 := by
  funext y
  refine ContinuousAlternatingMap.ext fun v => ?_
  have hv : v = ![v 0] := by funext i; fin_cases i; rfl
  rw [hv]
  refine (Manifold.extDeriv_constOfIsEmpty_apply (fun y : EuclideanSpace ℝ (Fin 2) => y 0) y
    (mdifferentiableAt_iff_differentiableAt.2
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiableAt) (v 0)).trans ?_
  rw [mfderiv_eq_fderiv]
  exact DFunLike.congr_fun ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).fderiv (x := y)) (v 0)

/-- The composite field of one letter with the two-form zero. -/
def zeroVariable : (opData.variables Unit).Point :=
  ⟨Sum.inr (true, ⟨[()], List.cons_ne_nil _ _⟩, 1 + 1),
    (0 : sideForms 1 Line (Set.univ : Set Line) (1 + 1))⟩

/-- The residual coordinate `z` (`true`) or `z⁺` (`false`) of the basis element `r`. -/
def residual (inA r : Bool) : (opData.variables Unit).Point :=
  residualPoint opData inA () r

/-- The exterior derivative of `y` is `dy`. -/
theorem extDeriv_coordField : Manifold.extDeriv (𝓡 1) coordField.1 = diffField.1 := by
  funext y
  refine ContinuousAlternatingMap.ext fun v => ?_
  have hv : v = ![v 0] := by funext i; fin_cases i; rfl
  rw [hv]
  refine (Manifold.extDeriv_constOfIsEmpty_apply (fun y : Line => y 0) y
    (mdifferentiableAt_iff_differentiableAt.2
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).differentiableAt) (v 0)).trans ?_
  rw [mfderiv_eq_fderiv]
  exact DFunLike.congr_fun ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).fderiv (x := y)) (v 0)

/-- The sign `(-1)^r` of the derivative of the coordinate field, of degree one. -/
theorem signedDerivative_coordField :
    signedDerivative (Set.univ : Set Line) 1 0 coordField = (-1 : ℝ) • diffField := by
  have h : Manifold.extDeriv (𝓡 1) coordField.1 ∈ sideForms 1 Line (Set.univ : Set Line) 1 := by
    rw [extDeriv_coordField]; exact diffField.2
  rw [signedDerivative, dif_pos h]
  refine congrArg₂ (· • ·) (by norm_num) (Subtype.ext extDeriv_coordField)

/-- The image of the coordinate field is `-dy`. -/
theorem boundaryDifferential_coord :
    boundaryDifferential opData coordVariable =
      [negDiffVariable] := by
  show [(⟨Sum.inr (true, ⟨[()], List.cons_ne_nil _ _⟩, 1),
    signedDerivative (Set.univ : Set Line) (compositeDegree 1 true 1 - ((0 : ℕ) : ℤ)) 0 coordField⟩ :
      (opData.variables Unit).Point)] = _
  rw [show compositeDegree 1 true 1 - ((0 : ℕ) : ℤ) = 1 from rfl, signedDerivative_coordField]
  rfl

/-- A multilinear function takes a negative to the negative. -/
theorem formalFunctional_neg {F : List (opData.variables Unit).Point → StateRing}
    (hF : F ∈ formalFunctionals (opData.variables Unit) StateRing)
    (pre post : List (opData.variables Unit).Point) (i : (opData.variables Unit).Index)
    (v : (opData.variables Unit).space i) :
    F (pre ++ ⟨i, (-1 : ℝ) • v⟩ :: post) = -F (pre ++ ⟨i, v⟩ :: post) := by
  rw [hF.2.1]; exact neg_one_smul ℝ _

/-- A multilinear function takes `-dy` to minus its value at `dy`. -/
theorem formalFunctional_negDiff {F : List (opData.variables Unit).Point → StateRing}
    (hF : F ∈ formalFunctionals (opData.variables Unit) StateRing)
    (pre post : List (opData.variables Unit).Point) :
    F (pre ++ negDiffVariable :: post) = -F (pre ++ diffVariable :: post) :=
  formalFunctional_neg hF pre post diffVariable.1 diffVariable.2

/-- `Ω₀` takes the coordinate field to `-i ħ` times its differential. -/
theorem boundaryDeRhamOperator_coord {F : List (opData.variables Unit).Point → StateRing}
    (hF : F ∈ formalFunctionals (opData.variables Unit) StateRing) :
    boundaryDeRhamOperator opData F [coordVariable] =
      constantCoefficient (-Complex.I) 1 * F [diffVariable] := by
  rw [boundaryDeRhamOperator]
  show constantCoefficient ((-1) ^ (1 + 1) * Complex.I) 1 *
    (koszulSign StateRing (-1) 0 * ((boundaryDifferential opData coordVariable).map
      fun y => F ([] ++ y :: [])).sum + 0) = _
  rw [boundaryDifferential_coord]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [formalFunctional_negDiff hF]
  simp [koszulSign, constantCoefficient, hbarMonomial, diffVariable]

/-- On the composite field of a word of `p` letters the sign is `(-1)^(p + 1)`: its parameter has
degree `2 - p` in dimension three. -/
theorem boundaryDeRhamOperator_space_word (I : {I : List Unit // I ≠ []})
    {F : List (spaceData.variables Unit).Point → StateRing}
    (hF : F ∈ formalFunctionals (spaceData.variables Unit) StateRing) :
    boundaryDeRhamOperator spaceData F [⟨Sum.inr (true, I, 0), planeCoord⟩] =
      constantCoefficient ((-1) ^ (I.1.length + 1) * Complex.I) 1 *
        F [⟨Sum.inr (true, I, 1), planeDiff⟩] := by
  have h : Manifold.extDeriv (𝓡 2) planeCoord.1 ∈
      sideForms 2 (EuclideanSpace ℝ (Fin 2)) (Set.univ : Set _) 1 := by
    rw [extDeriv_planeCoord]; exact planeDiff.2
  have hs : (compositeDegree 2 true I.1.length - ((0 : ℕ) : ℤ)).negOnePow =
      (I.1.length : ℤ).negOnePow :=
    Int.negOnePow_eq_iff _ _ |>.2 ⟨1 - I.1.length, by simp [compositeDegree]; ring⟩
  have hd : signedDerivative (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))
      (compositeDegree 2 true I.1.length - ((0 : ℕ) : ℤ)) 0 planeCoord =
      ((-1) ^ I.1.length : ℝ) • planeDiff := by
    rw [signedDerivative, dif_pos h, hs]
    exact congrArg₂ (· • ·) (by simp [Int.negOnePow_def]) (Subtype.ext extDeriv_planeCoord)
  rw [boundaryDeRhamOperator]
  show constantCoefficient ((-1) ^ (2 + 1) * Complex.I) 1 * (koszulSign StateRing (-1) 0 *
    (([⟨Sum.inr (true, I, 1), signedDerivative
      (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))
        (compositeDegree 2 true I.1.length - ((0 : ℕ) : ℤ)) 0
        planeCoord⟩] : List (spaceData.variables Unit).Point).map fun y => F ([] ++ y :: [])).sum
          + 0) = _
  rw [hd]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, List.nil_append]
  have hn : F [⟨Sum.inr (true, I, 1), ((-1) ^ I.1.length : ℝ) • planeDiff⟩] =
      ((-1) ^ I.1.length : ℝ) • F [⟨Sum.inr (true, I, 1), planeDiff⟩] :=
    hF.2.1 [] [] (Sum.inr (true, I, 1)) _ planeDiff
  rw [hn]
  rcases Nat.even_or_odd I.1.length with h1 | h1 <;>
    simp [h1.neg_one_pow, koszulSign, constantCoefficient, hbarMonomial, pow_succ]

/-- In dimension three the sign `(-1)^d` is `-1`: `Ω₀` takes `y` to `i ħ` times its differential. -/
theorem boundaryDeRhamOperator_space {F : List (spaceData.variables Unit).Point → StateRing}
    (hF : F ∈ formalFunctionals (spaceData.variables Unit) StateRing) :
    boundaryDeRhamOperator spaceData F
        [⟨Sum.inr (true, ⟨[()], List.cons_ne_nil _ _⟩, 0), planeCoord⟩] =
      constantCoefficient Complex.I 1 *
        F [⟨Sum.inr (true, ⟨[()], List.cons_ne_nil _ _⟩, 1), planeDiff⟩] := by
  simpa using boundaryDeRhamOperator_space_word ⟨[()], List.cons_ne_nil _ _⟩ hF

/-- Behind an odd variable the sign is the opposite one. -/
theorem boundaryDeRhamOperator_behind_odd {F : List (opData.variables Unit).Point → StateRing}
    (hF : F ∈ formalFunctionals (opData.variables Unit) StateRing) :
    boundaryDeRhamOperator opData F [residual true false, coordVariable] =
      constantCoefficient Complex.I 1 * F [residual true false, diffVariable] := by
  rw [boundaryDeRhamOperator]
  show constantCoefficient ((-1) ^ (1 + 1) * Complex.I) 1 *
    (koszulSign StateRing (-1) 0 * 0 + (koszulSign StateRing (-1) (1 + 0) *
      ((boundaryDifferential opData coordVariable).map
        fun y => F ([residual true false] ++ y :: [])).sum + 0)) = _
  rw [boundaryDifferential_coord]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [formalFunctional_negDiff hF]
  simp [koszulSign, constantCoefficient, hbarMonomial, diffVariable]

/-- `Ω₀` does not differentiate residual variables. -/
theorem boundaryDeRhamOperator_residual (F : List (opData.variables Unit).Point → StateRing)
    (inA r : Bool) : boundaryDeRhamOperator opData F [residual inA r] = 0 := by
  show constantCoefficient _ 1 * (koszulSign StateRing (-1) 0 * 0 + 0) = 0
  simp

/-- A multilinear function vanishes at a zero entry. -/
theorem formalFunctional_zero {F : List (opData.variables Unit).Point → StateRing}
    (hF : F ∈ formalFunctionals (opData.variables Unit) StateRing)
    (pre post : List (opData.variables Unit).Point) (i : (opData.variables Unit).Index) :
    F (pre ++ ⟨i, 0⟩ :: post) = 0 := by
  have h := hF.2.1 pre post i 0 0
  rwa [zero_smul, zero_smul] at h

/-- A multilinear function vanishes behind a two-form zero. -/
theorem formalFunctional_zeroVariable {F : List (opData.variables Unit).Point → StateRing}
    (hF : F ∈ formalFunctionals (opData.variables Unit) StateRing)
    (pre post : List (opData.variables Unit).Point) : F (pre ++ zeroVariable :: post) = 0 :=
  formalFunctional_zero hF pre post _

/-- The differential of a form of degree one on the line is zero. -/
theorem signedDerivative_top (r : ℤ) (β : sideForms 1 Line (Set.univ : Set Line) 1) :
    signedDerivative (Set.univ : Set Line) r 1 β = 0 := by
  have h0 : Manifold.extDeriv (𝓡 1) β.1 = 0 :=
    Manifold.eq_zero_of_finrank_lt (by rw [finrank_euclideanSpace_fin]; norm_num) _
  rw [signedDerivative]
  split_ifs with h
  · rw [show (⟨Manifold.extDeriv (𝓡 1) β.1, h⟩ :
      sideForms 1 Line (Set.univ : Set Line) (1 + 1)) = 0 from Subtype.ext h0, smul_zero]
  · rfl

/-- `Ω₀` squares to zero on two coordinate fields: the derivation is odd. -/
theorem boundaryDeRhamOperator_sq {F : List (opData.variables Unit).Point → StateRing}
    (hF : F ∈ formalFunctionals (opData.variables Unit) StateRing) :
    boundaryDeRhamOperator opData (boundaryDeRhamOperator opData F)
      [coordVariable, coordVariable] = 0 := by
  set D : (opData.variables Unit).Point := negDiffVariable with hD
  have hdD : boundaryDifferential opData D =
      [zeroVariable] := by
    show [(⟨Sum.inr (true, ⟨[()], List.cons_ne_nil _ _⟩, 1 + 1),
      signedDerivative (Set.univ : Set Line) (compositeDegree 1 true 1 - ((1 : ℕ) : ℤ)) 1
        ((-1 : ℝ) • diffField)⟩ : (opData.variables Unit).Point)] = _
    rw [signedDerivative_top]
    rfl
  have h1 : boundaryDeRhamOperator opData F [D, coordVariable] =
      constantCoefficient ((-1) ^ (1 + 1) * Complex.I) 1 * (koszulSign StateRing (-1) 0 * F [D, D]) := by
    show constantCoefficient ((-1) ^ (1 + 1) * Complex.I) 1 *
      (koszulSign StateRing (-1) 0 *
          ((boundaryDifferential opData D).map fun y => F ([] ++ y :: [coordVariable])).sum +
        (koszulSign StateRing (-1) 0 * ((boundaryDifferential opData coordVariable).map
          fun y => F ([D] ++ y :: [])).sum + 0)) = _
    rw [hdD, boundaryDifferential_coord, ← hD]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      formalFunctional_zeroVariable hF, mul_zero, zero_add]
    rfl
  have h2 : boundaryDeRhamOperator opData F [coordVariable, D] =
      constantCoefficient ((-1) ^ (1 + 1) * Complex.I) 1 * (koszulSign StateRing (-1) 0 * F [D, D]) := by
    show constantCoefficient ((-1) ^ (1 + 1) * Complex.I) 1 *
      (koszulSign StateRing (-1) 0 * ((boundaryDifferential opData coordVariable).map
          fun y => F ([] ++ y :: [D])).sum +
        (koszulSign StateRing (-1) 1 *
          ((boundaryDifferential opData D).map fun y => F ([coordVariable] ++ y :: [])).sum + 0)) = _
    rw [hdD, boundaryDifferential_coord, ← hD]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      formalFunctional_zeroVariable hF, mul_zero]
    rfl
  show constantCoefficient ((-1) ^ (1 + 1) * Complex.I) 1 *
    (koszulSign StateRing (-1) 0 * ((boundaryDifferential opData coordVariable).map
        fun y => boundaryDeRhamOperator opData F ([] ++ y :: [coordVariable])).sum +
      (koszulSign StateRing (-1) 1 * ((boundaryDifferential opData coordVariable).map
        fun y => boundaryDeRhamOperator opData F ([coordVariable] ++ y :: [])).sum + 0)) = 0
  rw [boundaryDifferential_coord, ← hD]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, List.nil_append,
    List.singleton_append, h1, h2]
  rw [show koszulSign StateRing (-1) 1 = -koszulSign StateRing (-1) 0 by
    simp [koszulSign]]
  ring

/-- The coordinate function of a residual variable. -/
def residualCoord (inA r : Bool) : List (opData.variables Unit).Point → StateRing
  | [⟨Sum.inl (a, _, s), c⟩] =>
      if a = inA ∧ s = r then constantCoefficient ((show ℝ from c) : ℂ) 0 else 0
  | _ => 0

/-- `Δ (z z⁺)` is `1` for form degree zero and `-1` for form degree one, in dimension two. -/
theorem residualLaplacian_pair (r : Bool) :
    residualLaplacian opData (mul (residualCoord true r) (residualCoord false r)) [] =
      bif r then -1 else 1 := by
  rw [residualLaplacian, Fintype.sum_unique, Fintype.sum_bool]
  cases r <;>
    simp [mul, splits, residualCoord, residualPoint, koszulSign, constantCoefficient,
      hbarMonomial, GradedSpace.listDegree]
  · show (-1 : _) ^ (2 : ℕ) = 1
    simp
  · show (-1 : _) ^ (0 : ℕ) = 1
    simp

/-- `Δ (z z) = 0`. -/
theorem residualLaplacian_same (r : Bool) :
    residualLaplacian opData (mul (residualCoord true r) (residualCoord true r)) [] = 0 := by
  rw [residualLaplacian, Fintype.sum_unique, Fintype.sum_bool]
  cases r <;>
    simp [mul, splits, residualCoord, residualPoint, koszulSign, constantCoefficient,
      hbarMonomial, GradedSpace.listDegree]

section Square

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} [Fintype ι] (G : GaugeData n M N)

open Classical in
/-- The coordinate function `z^{i,r}` (`true`) or `z⁺_{i,r}` (`false`) of the residual fields. -/
def coordinate (inA : Bool) (i : ι) (r : G.Res) : List (G.variables ι).Point → StateRing
  | [⟨Sum.inl c, x⟩] => if c = (inA, i, r) then constantCoefficient ((show ℝ from x) : ℂ) 0 else 0
  | _ => 0

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The sign of `Δ (z z⁺)` for every residual coordinate `z`, in a basis element of form degree `q`:
it is `-1` in odd dimension and `(-1) ^ q` in even dimension. -/
theorem residualLaplacian_coordinate (i : ι) (r : G.Res) :
    residualLaplacian G (mul (coordinate G true i r) (coordinate G false i r)) [] =
      if Odd (n + 1) then -1 else (-1) ^ G.deg r := by
  classical
  have key (j : ι) (s : G.Res) : mul (coordinate G true i r) (coordinate G false i r)
      [residualPoint G false j s, residualPoint G true j s] = if (j, s) = (i, r) then 1 else 0 := by
    by_cases h : (j, s) = (i, r)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      have hk : koszulSign StateRing ((G.variables ι).degree (Sum.inl (false, j, s)))
          ((G.variables ι).degree (Sum.inl (true, j, s))) = 1 := by
        rw [koszulSign, Int.negOnePow_even]
        · simp
        · have e := (Int.even_mul_succ_self ((G.deg s : ℤ) - 2)).neg
          rwa [← mul_neg, show -((G.deg s : ℤ) - 2 + 1) = 1 - G.deg s by ring] at e
      simp [mul, splits, coordinate, residualPoint, GradedSpace.listDegree, hk, constantCoefficient,
        hbarMonomial]
    · simp [mul, splits, coordinate, residualPoint, GradedSpace.listDegree, h]
  rw [residualLaplacian]
  simp only [key]
  rw [Finset.sum_eq_single i (fun j _ hj => Finset.sum_eq_zero fun s _ => by simp [hj]) (by simp),
    Finset.sum_eq_single r (fun s _ hs => by simp [hs]) (by simp), if_pos rfl, mul_one, koszulSign,
    one_mul]
  rcases Nat.even_or_odd n with hn | hn
  · rw [if_pos hn.add_one, Int.negOnePow_odd]
    · simp
    · exact Even.one_add ((Int.even_coe_nat n).2 hn |>.mul_right _)
  · rw [if_neg (Nat.not_odd_iff_even.2 hn.add_one)]
    rcases Nat.even_or_odd (G.deg r) with hq | hq
    · rw [hq.neg_one_pow, Int.negOnePow_even]
      · simp
      · exact Odd.one_add (((Int.odd_coe_nat n).2 hn).mul
          (odd_one.sub_even ((Int.even_coe_nat _).2 hq)))
    · rw [hq.neg_one_pow, Int.negOnePow_odd]
      · simp
      · exact Even.one_add ((odd_one.sub_odd ((Int.odd_coe_nat _).2 hq)).mul_left _)

omit [Fintype ι] [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Two pairs of dual residual coordinates are two odd variables: they anticommute. -/
theorem pair_swap {F : List (G.variables ι).Point → StateRing}
    (hF : F ∈ formalFunctionals (G.variables ι) StateRing) (i j : ι) (r s : G.Res)
    (l : List (G.variables ι).Point) :
    F (residualPoint G false i r :: residualPoint G true i r ::
        residualPoint G false j s :: residualPoint G true j s :: l) =
      -F (residualPoint G false j s :: residualPoint G true j s ::
        residualPoint G false i r :: residualPoint G true i r :: l) := by
  set a := residualPoint G false i r
  set b := residualPoint G true i r
  set c := residualPoint G false j s
  set d := residualPoint G true j s
  have sw := hF.2.2
  have e1 : F (a :: b :: c :: d :: l) =
      koszulSign StateRing ((G.variables ι).degree b.1) ((G.variables ι).degree c.1) *
        F (a :: c :: b :: d :: l) := sw [a] (d :: l) b c
  have e2 : F (a :: c :: b :: d :: l) =
      koszulSign StateRing ((G.variables ι).degree a.1) ((G.variables ι).degree c.1) *
        F (c :: a :: b :: d :: l) := sw [] (b :: d :: l) a c
  have e3 : F (c :: a :: b :: d :: l) =
      koszulSign StateRing ((G.variables ι).degree b.1) ((G.variables ι).degree d.1) *
        F (c :: a :: d :: b :: l) := sw [c, a] l b d
  have e4 : F (c :: a :: d :: b :: l) =
      koszulSign StateRing ((G.variables ι).degree a.1) ((G.variables ι).degree d.1) *
        F (c :: d :: a :: b :: l) := sw [c] (b :: l) a d
  rw [e1, e2, e3, e4]
  simp only [koszulSign, ← mul_assoc, ← Int.cast_mul, ← Units.val_mul, ← Int.negOnePow_add]
  have hodd : Odd ((G.variables ι).degree b.1 * (G.variables ι).degree c.1 +
      (G.variables ι).degree a.1 * (G.variables ι).degree c.1 +
      (G.variables ι).degree b.1 * (G.variables ι).degree d.1 +
      (G.variables ι).degree a.1 * (G.variables ι).degree d.1) := by
    show Odd ((1 - (G.deg r : ℤ)) * ((G.deg s : ℤ) - 2) +
      ((G.deg r : ℤ) - 2) * ((G.deg s : ℤ) - 2) + (1 - (G.deg r : ℤ)) * (1 - (G.deg s : ℤ)) +
      ((G.deg r : ℤ) - 2) * (1 - (G.deg s : ℤ)))
    exact ⟨0, by ring⟩
  rw [Int.negOnePow_odd _ (by simpa only [add_assoc] using hodd)]
  simp

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The sign of a pair does not depend on the other variables, so `Δ` squares to zero. -/
theorem residualLaplacian_sq {F : List (G.variables ι).Point → StateRing}
    (hF : F ∈ formalFunctionals (G.variables ι) StateRing) (l : List (G.variables ι).Point) :
    residualLaplacian G (residualLaplacian G F) l = 0 := by
  set S : ι × G.Res → ι × G.Res → StateRing := fun p p' =>
    koszulSign StateRing 1 (1 + (n : ℤ) * (1 - (G.deg p.2 : ℤ))) *
      (koszulSign StateRing 1 (1 + (n : ℤ) * (1 - (G.deg p'.2 : ℤ))) *
        F (residualPoint G false p'.1 p'.2 :: residualPoint G true p'.1 p'.2 ::
          residualPoint G false p.1 p.2 :: residualPoint G true p.1 p.2 :: l)) with hS
  have hsum : residualLaplacian G (residualLaplacian G F) l = ∑ p, ∑ p', S p p' := by
    simp only [residualLaplacian, Fintype.sum_prod_type, hS, Finset.mul_sum]
  have hanti : ∀ p p', S p p' = -S p' p := fun p p' => by
    simp only [hS]
    rw [pair_swap G hF p'.1 p.1 p'.2 p.2 l]
    ring
  have h2 : (∑ p, ∑ p', S p p') = -∑ p, ∑ p', S p p' := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun p' _ => hanti p' p
  rw [hsum]
  have h3 : (2 : ℂ) • (∑ p, ∑ p', S p p') = 0 := by
    rw [two_smul]; nth_rewrite 1 [h2]; exact neg_add_cancel _
  simpa [smul_smul] using congrArg (fun x => (2⁻¹ : ℂ) • x) h3

end Square

open FeynmanDataSanity in
/-- On the interval, with the dual classes of the constant one and of the length form, `Δ` is
`-∂/∂z ∂/∂z⁺` in the one pair of residual coordinates. -/
theorem residualLaplacian_interval
    (F : List (intervalBases.gaugeData.variables Unit).Point → StateRing)
    (l : List (intervalBases.gaugeData.variables Unit).Point) (r : intervalBases.gaugeData.Res) :
    residualLaplacian intervalBases.gaugeData F l =
      -F (residualPoint _ false () r :: residualPoint _ true () r :: l) := by
  have h := Fintype.card_le_one_iff.1 interval_coordinates.1.le
  rw [residualLaplacian, Fintype.sum_unique, Fintype.sum_eq_single r fun s hs => absurd (h s r) hs]
  simp [koszulSign]

section Classes

variable {n : ℕ} {P : PolarisedManifold n} {gf : GaugeFixing P} (B : GradedSpace.{0})

/-- A residual coordinate as the multiple of its class, boundary fields going to zero. -/
def toClass (c : ResidualBases gf) : (c.gaugeData.variables Unit).Point →
    ((GradedSpace.ofDegrees (ResidualFields P)).prod B).Point
  | ⟨Sum.inl (true, _, r), x⟩ => leftPoint B ((show ℝ from x) • residualA P r.1 (c.basisA r.1 r.2))
  | ⟨Sum.inl (false, _, r), x⟩ =>
    leftPoint B ((show ℝ from x) • residualB P (n + 1 - r.1) (c.basisB r.1 r.2))
  | ⟨Sum.inr _, _⟩ => leftPoint B (0 : ResidualFields P 0)

/-- On every polarised manifold, in the coordinates of dual bases of classes, `Δ` is the Laplacian of the
pairing of the residual fields. -/
theorem residualLaplacian_eq_laplacian {b : ∀ g h, ResidualFields P g →ₗ[ℝ] ResidualFields P h →ₗ[ℝ] ℝ}
    (hb : IsResidualPairing P b) (c : ResidualBases gf)
    {f : List ((GradedSpace.ofDegrees (ResidualFields P)).prod B).Point → StateRing}
    (hf : f ∈ formalFunctionals ((GradedSpace.ofDegrees (ResidualFields P)).prod B) StateRing)
    (l : List (c.gaugeData.variables Unit).Point) :
    residualLaplacian c.gaugeData (fun l => f (l.map (toClass B c))) l =
      laplacian b f (l.map (toClass B c)) := by
  rw [FurtherNotions.OddSymplectic.laplacian_residualFields hb c hf, residualLaplacian,
    Fintype.sum_unique]
  refine (Fintype.sum_sigma _).trans
    (Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun i _ => ?_)
  have h₁ : toClass B c (residualPoint c.gaugeData false () ⟨p, i⟩) =
      leftPoint B (residualB P (n + 1 - p) (c.basisB p i)) :=
    congrArg (leftPoint B) (one_smul ℝ _)
  have h₂ : toClass B c (residualPoint c.gaugeData true () ⟨p, i⟩) =
      leftPoint B (residualA P p (c.basisA p i)) :=
    congrArg (leftPoint B) (one_smul ℝ _)
  have h₃ : koszulSign StateRing 1 (1 + (n : ℤ) * (1 - (p.1 : ℤ))) = (-1) ^ (1 + n * (1 + p.1)) := by
    have e : (1 + (n : ℤ) * (1 - (p.1 : ℤ))) = ((1 + n * (1 + p.1) : ℕ) : ℤ) - 2 * (n * p.1 : ℤ) := by
      push_cast
      ring
    rw [koszulSign, one_mul, e, Int.negOnePow_sub, Int.negOnePow_two_mul, mul_one,
      Int.negOnePow_def, zpow_natCast]
    simp
  rw [List.map_cons, List.map_cons, h₁, h₂]
  exact congrArg (· * _) h₃

end Classes

section Perturbation

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N] {ι : Type} [Fintype ι]
  (V : Interaction n M ι) (G : GaugeData n M N) (oN : Manifold.Orientation (𝓡 n) N)
  (F : List (G.variables ι).Point → StateRing) (l : List (G.variables ι).Point)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [Fintype ι] in
/-- `Ω_pert` has no part of order zero. -/
theorem coeff_zero_perturbative :
    PowerSeries.coeff 0 (perturbativeBoundaryOperator V G oN F l) = 0 := by
  simp [perturbativeBoundaryOperator]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [Fintype ι] in
/-- Without monomials `Ω_pert` vanishes. -/
theorem perturbative_of_isEmpty [IsEmpty V.Monomial] :
    perturbativeBoundaryOperator V G oN F l = 0 := by
  classical
  refine PowerSeries.ext fun K => ?_
  rw [perturbativeBoundaryOperator, PowerSeries.coeff_mk, map_zero]
  refine Finset.sum_eq_zero fun k' _ => ?_
  rw [show collapseTerm V G oN k' F l = 0 from Finset.sum_eq_zero fun _ _ =>
    Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun τ _ => isEmptyElim (τ 0), map_zero]

end Perturbation

/-- The constant `a` as a field on the `B`-part of a point without `A`-part. -/
def dotFieldB (a : ℝ) : sideForms 0 Dot ((∅ : Set Dot)ᶜ) 0 :=
  ⟨fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ (EuclideanSpace ℝ (Fin 0)) (Fin 0) a, by
    refine ⟨fun x₀ => ?_, fun y hy => absurd (Set.notMem_empty y) hy⟩
    have h : Manifold.formInChartB (𝓡 0) x₀ (fun _ : Dot =>
        (ContinuousAlternatingMap.constOfIsEmpty ℝ (EuclideanSpace ℝ (Fin 0)) (Fin 0) a :
          EuclideanSpace ℝ (Fin 0) [⋀^Fin 0]→L[ℝ] ℝ)) =
        fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ (EuclideanSpace ℝ (Fin 0)) (Fin 0) a := by
      funext z; ext v; rfl
    rw [h]; exact contDiffOn_const⟩

/-- The composite `B`-field of one letter with the value `a`. -/
def dotPointB (a : ℝ) : ((rayData ∅).variables Unit).Point :=
  ⟨Sum.inr (false, ⟨[()], List.cons_ne_nil _ _⟩, 0), dotFieldB a⟩

/-- The integral over a point is the value there, for the standard orientation. -/
theorem integral_dot (σ : (y : Dot) → TangentSpace (𝓡 0) y [⋀^Fin 0]→L[ℝ] ℝ) :
    Manifold.integral (𝓡 0) (Manifold.Orientation.euclidean 0) σ = σ 0 ![] := by
  have hk : 0 = Module.finrank ℝ Dot := (finrank_euclideanSpace_fin).symm
  rw [Manifold.integral, dif_pos hk, finsum_eq_single _ (0 : Dot)
    (fun b hb => absurd (Subsingleton.elim b 0) hb)]
  have hρ : ∀ x : Dot, (Manifold.chartPartition (𝓡 0) Dot).1 (0 : Dot) x = 1 := by
    intro x
    have := (Manifold.chartPartition (𝓡 0) Dot).1.sum_eq_one (Set.mem_univ x)
    rwa [finsum_eq_single _ (0 : Dot) (fun b hb => absurd (Subsingleton.elim b 0) hb)] at this
  have : IsEmpty (Fin (Module.finrank ℝ Dot)) := by rw [← hk]; infer_instance
  have hvol : (Module.finBasis ℝ Dot).addHaar.real Set.univ = 1 := by
    rw [MeasureTheory.Measure.real, ← show parallelepiped (Module.finBasis ℝ Dot) = Set.univ from
      Set.eq_univ_of_forall fun x => by
        rw [Subsingleton.elim x (∑ i, (0 : Fin (Module.finrank ℝ Dot) → ℝ) i • Module.finBasis ℝ Dot i)]
        exact ⟨0, Set.mem_Icc.2 ⟨le_rfl, fun _ => zero_le_one⟩, rfl⟩,
      Module.Basis.addHaar_self]
    rfl
  have hint : ∀ z : Dot, ((Manifold.chartPartition (𝓡 0) Dot).1 (0 : Dot)
      ((extChartAt (𝓡 0) (0 : Dot)).symm z) *
      Manifold.frameSign ((Manifold.Orientation.euclidean 0).toFun
        ((extChartAt (𝓡 0) (0 : Dot)).symm z))
        (Manifold.chartFrame (𝓡 0) (0 : Dot) ((extChartAt (𝓡 0) (0 : Dot)).symm z))) •
      σ ((extChartAt (𝓡 0) (0 : Dot)).symm z) (fun i =>
        Manifold.chartFrame (𝓡 0) (0 : Dot) ((extChartAt (𝓡 0) (0 : Dot)).symm z) (Fin.cast hk i)) =
      σ 0 ![] := by
    intro z
    rw [hρ, one_mul, Subsingleton.elim ((extChartAt (𝓡 0) (0 : Dot)).symm z) (0 : Dot)]
    rw [show Manifold.chartFrame (𝓡 0) (0 : Dot) (0 : Dot) =
      (fun a => (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin a) 1 : Dot)) from
      funext fun a => isEmptyElim a]
    erw [frameSign_euclidean, one_smul]
    exact congrArg _ (funext fun i => i.elim0)
  simp only [hint]
  rw [MeasureTheory.setIntegral_const]
  have huniv : (extChartAt (𝓡 0) (0 : Dot)).target = Set.univ := by simp [chartAt_self_eq]
  rw [huniv]
  erw [hvol, one_smul]

/-- A collapsed value on one composite field with constant face. -/
theorem collapsedValue_const (c : ℝ) (F : List ((rayData ∅).variables Unit).Point → StateRing)
    (rest : List ((rayData ∅).variables Unit).Point) {J : List Unit} (hJ : J = [()]) {q : ℕ}
    (hq : q = 0) (σ : (y : Dot) → TangentSpace (𝓡 0) y [⋀^Fin q]→L[ℝ] ℝ)
    (hσ : ∀ y v, σ y v = c) :
    collapsedValue (rayData ∅) (Manifold.Orientation.euclidean 0) false J q σ F rest =
      F (dotPointB c :: rest) := by
  subst hJ hq
  have he : σ = (dotFieldB c).1 := funext fun y => ContinuousAlternatingMap.ext fun v => hσ y v
  subst he
  rw [collapsedValue, dif_pos (List.cons_ne_nil _ _)]
  erw [dif_pos (dotFieldB c).2]
  rfl

/-- Coefficient zero of a constant times a series. -/
theorem coeff_zero_constantCoefficient_mul (z : ℂ) (e : ℤ) (x : StateRing) :
    PowerSeries.coeff 0 (constantCoefficient z e * x) = hbarMonomial z e * PowerSeries.coeff 0 x := by
  rw [constantCoefficient, PowerSeries.coeff_C_mul]

/-- An insertion of `c A` alone cannot be joined. -/
theorem isCollapsedGraph_source_iff (c : ℝ) (A : Set Dot) (inA : Bool)
    (P : HalfEdge (sourceInteraction c) (rayData A) (fun _ : Fin (0 + 1) => ()) [] →
      Option (HalfEdge (sourceInteraction c) (rayData A) (fun _ : Fin (0 + 1) => ()) [])) :
    IsCollapsedGraph (sourceInteraction c) (rayData A) (fun _ : Fin (0 + 1) => ()) [] inA P ↔
      inA = false ∧ P = fun _ => none := by
  have huniq : ∀ h : HalfEdge (sourceInteraction c) (rayData A) (fun _ : Fin (0 + 1) => ()) [],
      ∃ g, h = Sum.inl g ∧ g.1 = 0 := by
    rintro (g | ⟨b, _⟩)
    · exact ⟨g, rfl, Subsingleton.elim (α := Fin 1) _ _⟩
    · exact Fin.elim0 (show Fin 0 from b)
  constructor
  · rintro ⟨hj, he⟩
    have hnone : P = fun _ => none := funext fun h => by
      cases e : P h with
      | none => rfl
      | some h' =>
          obtain ⟨g, hg, hg0⟩ := huniq h
          obtain ⟨g', hg', hg0'⟩ := huniq h'
          exact absurd (hg0.trans hg0'.symm) ((hj h h' e).2.2 g g' hg hg')
    refine ⟨?_, hnone⟩
    cases inA with
    | false => rfl
    | true =>
        obtain ⟨i, hi⟩ := he (Sum.inl ⟨0, 0⟩) (congrFun hnone _)
        simp [HalfEdge.field] at hi
  · rintro ⟨rfl, rfl⟩
    refine ⟨fun h h' e => by simp at e, fun h _ => ⟨(), ?_⟩⟩
    obtain ⟨g, rfl, -⟩ := huniq h
    rfl

set_option maxHeartbeats 1000000 in
-- the sums over the subgraphs are evaluated
/-- For `c A` in dimension one the collapse of one vertex gives `-i ħ` times the value on the
composite `B`-field `c`. -/
theorem collapseTerm_source (c : ℝ) (F : List ((rayData ∅).variables Unit).Point → StateRing) :
    collapseTerm (sourceInteraction c) (rayData ∅) (Manifold.Orientation.euclidean 0) 0 F [] =
      constantCoefficient (-Complex.I) 1 * F [dotPointB c] := by
  classical
  rw [collapseTerm, Fintype.sum_bool]
  have hA : ∀ (inA : Bool) (g : Finset (Fin ([] : List ((rayData ∅).variables Unit).Point).length) →
      StateRing), (∑ A ∈ (Finset.univ : Finset (Fin
        ([] : List ((rayData ∅).variables Unit).Point).length)).powerset.filter (fun A =>
          ∀ a ∈ A, ∃ J, CompositeIndex.block?
            (([] : List ((rayData ∅).variables Unit).Point).get a).1 = some (inA, J)), g A) =
        g ∅ := by
    intro inA g
    refine (Finset.sum_eq_single ∅ (fun A _ hA => absurd
      (Finset.eq_empty_of_forall_notMem fun a _ => a.elim0) hA) fun h => absurd ?_ h)
    simp
  rw [hA true, hA false]
  dsimp only
  refine (congrArg₂ (· + ·)
    (Finset.sum_eq_zero fun τ _ => Finset.sum_eq_zero fun P hP => absurd
      (((isCollapsedGraph_source_iff c ∅ true P).1 (Finset.mem_filter.1 hP).2).1) Bool.noConfusion)
    ((Fintype.sum_unique _).trans (Finset.sum_eq_single_of_mem (fun _ => none) (Finset.mem_filter.2
      ⟨Finset.mem_univ _, (isCollapsedGraph_source_iff c ∅ false _).2 ⟨rfl, rfl⟩⟩) fun P hP hne =>
      absurd ((isCollapsedGraph_source_iff c ∅ false P).1 (Finset.mem_filter.1 hP).2).2 hne))).trans ?_
  rw [zero_add]
  refine congrArg₂ (· * ·) (congrArg₂ constantCoefficient ?_ ?_)
    (collapsedValue_const c F [] ?_ ?_ _ (fun y v => boundaryFaceForm_source c y v))
  rotate_left 2
  · with_unfolding_all rfl
  · with_unfolding_all rfl
  rotate_left
  · with_unfolding_all rfl
  refine Eq.trans (b := (((0 + 1).factorial : ℂ))⁻¹ * ((-1 : ℤ) : ℂ) * Complex.I *
    Complex.I ^ (0 + 1) * 1 * ((-1) ^ (0 + 1) * Complex.I) ^ (0 : ℕ) *
    (blockConstant 0 false 1)⁻¹) ?_ ?_
  · refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg (· * _ * _)
      (congrArg (fun z : ℤ => _ * (z : ℂ)) ?_)) ?_) (congrArg (_ ^ ·) ?_)) (congrArg
        (fun m => (blockConstant 0 false m)⁻¹) ?_)
    · with_unfolding_all rfl
    · exact Finset.prod_eq_one fun b _ => Fin.elim0 (show Fin 0 from b)
    · with_unfolding_all rfl
    · with_unfolding_all rfl
  · simp [blockConstant]

/-- The quantised boundary action: the first order of `Ω_pert` on constants. -/
theorem coeff_one_perturbative_source (c : ℝ)
    (F : List ((rayData ∅).variables Unit).Point → StateRing) :
    PowerSeries.coeff 1 (perturbativeBoundaryOperator (sourceInteraction c) (rayData ∅)
      (Manifold.Orientation.euclidean 0) F []) =
      hbarMonomial (-Complex.I) 1 * PowerSeries.coeff 0 (F [dotPointB c]) := by
  rw [perturbativeBoundaryOperator, PowerSeries.coeff_mk, Finset.sum_range_one, collapseTerm_source,
    coeff_zero_constantCoefficient_mul]

/-- The coefficient `K - k` of the function: on a function of order one or more, the second order
of `Ω_pert` is the one-vertex collapse of its first order. -/
theorem coeff_two_perturbative_source (c : ℝ)
    (F : List ((rayData ∅).variables Unit).Point → StateRing)
    (hF : ∀ l, PowerSeries.coeff 0 (F l) = 0) :
    PowerSeries.coeff 2 (perturbativeBoundaryOperator (sourceInteraction c) (rayData ∅)
      (Manifold.Orientation.euclidean 0) F []) =
      hbarMonomial (-Complex.I) 1 * PowerSeries.coeff 1 (F [dotPointB c]) := by
  classical
  rw [perturbativeBoundaryOperator, PowerSeries.coeff_mk, Finset.sum_range_succ,
    Finset.sum_range_one]
  have hone : PowerSeries.coeff 0 (collapseTerm (sourceInteraction c) (rayData ∅)
      (Manifold.Orientation.euclidean 0) 1 F []) = 0 := by
    simp only [collapseTerm, map_sum]
    refine Finset.sum_eq_zero fun inA _ => Finset.sum_eq_zero fun A _ => Finset.sum_eq_zero
      fun τ _ => Finset.sum_eq_zero fun P _ => ?_
    rw [coeff_zero_constantCoefficient_mul, collapsedValue]
    rw [finsum_eq_single _ (0 : Dot) fun y hy => absurd (Subsingleton.elim y 0) hy]
    split_ifs <;> simp only [hF, coeff_zero_constantCoefficient_mul, map_zero, mul_zero]
  rw [show 2 - (1 + 1) = 0 from rfl, hone, add_zero, collapseTerm_source, constantCoefficient,
    show 2 - (0 + 1) = 1 from rfl]
  exact PowerSeries.coeff_C_mul _ _ _

/-- The value at the point of the composite `B`-field of the letter `0`. -/
def letterValue : List (inverseData.variables (Fin 2)).Point → StateRing
  | [⟨Sum.inr c, α⟩] =>
      if c.1 = false ∧ c.2.1.1 = [0] then
        constantCoefficient (((show sideForms 0 Dot (bif c.1 then ∅ else ∅ᶜ) c.2.2 from α).1 0 0 :
          ℝ) : ℂ) 0
      else 0
  | _ => 0

/-- Every form on the point is a boundary field of the `B`-part. -/
theorem mem_sideForms_dot {q : ℕ} (σ : (y : Dot) → TangentSpace (𝓡 0) y [⋀^Fin q]→L[ℝ] ℝ) :
    σ ∈ sideForms 0 Dot ((∅ : Set Dot)ᶜ) q :=
  ⟨fun x₀ => (contDiffOn_const (c := Manifold.formInChartB (𝓡 0) x₀ σ 0)).congr fun z _ =>
    congrArg _ (Subsingleton.elim z 0), fun y hy => absurd (Set.notMem_empty y) hy⟩

/-- The value after a collapse that leaves the word `J`. -/
theorem collapsedValue_letterValue {J : List (Fin 2)} (hJ : J ≠ []) {q : ℕ}
    (σ : (y : Dot) → TangentSpace (𝓡 0) y [⋀^Fin q]→L[ℝ] ℝ) :
    collapsedValue inverseData (Manifold.Orientation.euclidean 0) false J q σ letterValue [] =
      if J = [0] then constantCoefficient ((σ 0 0 : ℝ) : ℂ) 0 else 0 := by
  rw [collapsedValue, dif_pos hJ]
  erw [dif_pos (mem_sideForms_dot σ)]
  simp [letterValue]

set_option maxHeartbeats 1000000 in
-- the sums over the subgraphs are evaluated
/-- The term of `Ω_pert` with two vertices for `A¹ + dx A⁰ B₁`. -/
theorem collapseTerm_edge :
    collapseTerm edgeInteraction inverseData (Manifold.Orientation.euclidean 0) 1 letterValue [] =
      constantCoefficient (-(Complex.I / 2)) 1 := by
  classical
  rw [collapseTerm, Fintype.sum_bool]
  have hA : ∀ (inA : Bool)
      (g : Finset (Fin ([] : List (inverseData.variables (Fin 2)).Point).length) → StateRing),
      (∑ A ∈ (Finset.univ : Finset (Fin
        ([] : List (inverseData.variables (Fin 2)).Point).length)).powerset.filter (fun A =>
          ∀ a ∈ A, ∃ J, CompositeIndex.block?
            (([] : List (inverseData.variables (Fin 2)).Point).get a).1 = some (inA, J)), g A) =
        g ∅ := by
    intro inA g
    refine (Finset.sum_eq_single ∅ (fun A _ hA => absurd
      (Finset.eq_empty_of_forall_notMem fun a _ => a.elim0) hA) fun h => absurd ?_ h)
    simp
  rw [hA true, hA false]
  dsimp only
  generalize hR : List.map ([] : List (inverseData.variables (Fin 2)).Point).get
    (List.filter (fun a => decide (a ∉ (∅ : Finset (Fin ([] : List (inverseData.variables
      (Fin 2)).Point).length)))) (List.finRange _)) = R
  generalize hS : List.map ([] : List (inverseData.variables (Fin 2)).Point).get
    (List.filter (fun a => decide (a ∈ (∅ : Finset (Fin ([] : List (inverseData.variables
      (Fin 2)).Point).length)))) (List.finRange _)) = S
  obtain rfl : S = [] := hS.symm.trans rfl
  obtain rfl : R = [] := hR.symm.trans rfl
  rw [Finset.sum_eq_zero fun τ _ => Finset.sum_eq_zero fun P hP => absurd
    (eq_edgePartner (Finset.mem_filter.1 hP).2).1 (Bool.noConfusion : true ≠ false), zero_add,
    Finset.sum_eq_single_of_mem (![false, true] : Fin (1 + 1) → Bool) (Finset.mem_univ _)
      fun τ _ hτ => Finset.sum_eq_zero fun P hP => ?_,
    Finset.sum_eq_single_of_mem (edgePartner ![false, true]) (Finset.mem_filter.2
      ⟨Finset.mem_univ _, isCollapsedGraph_edgePartner⟩) fun P hP hne =>
      absurd (eq_edgePartner (Finset.mem_filter.1 hP).2).2.2 hne]
  · have hb : IsEmpty (Fin (boundaryCount inverseData
        ([] : List (inverseData.variables (Fin 2)).Point))) :=
      ⟨fun b => Fin.elim0 (show Fin 0 from b)⟩
    have he : ((externalInsertions edgeInteraction inverseData (![false, true] : Fin (1 + 1) → Bool)
        [] (edgePartner ![false, true])).map fun h => fieldDegree 0 h.field).sum = 1 := by
      decide +kernel
    have hi : internalEdgeCount edgeInteraction inverseData (![false, true] : Fin (1 + 1) → Bool) []
        (edgePartner ![false, true]) = 1 := by
      decide +kernel
    rw [externalWord_edgePartner.1, collapsedValue_letterValue (List.cons_ne_nil _ _), if_pos rfl,
      boundaryFaceForm_edge, he, hi, Fintype.prod_empty, Fintype.sum_empty]
    generalize hs : Int.negOnePow _ * sortingSign (α := ℕ) _ = s
    obtain rfl : s = 1 := hs.symm.trans (by with_unfolding_all rfl)
    have hmul : ∀ a b : ℂ, ∀ e : ℤ,
        constantCoefficient a e * constantCoefficient b 0 = constantCoefficient (a * b) e := by
      intro a b e
      simp only [constantCoefficient, hbarMonomial, LaurentPolynomial.T_zero, mul_one, map_mul]
      ring
    rw [hmul]
    refine congrArg₂ constantCoefficient ?_ (by simp)
    simp [blockConstant, Nat.factorial]
    linear_combination (Complex.I / 2) * Complex.I_sq
  · obtain ⟨-, h1, rfl⟩ := eq_edgePartner (Finset.mem_filter.1 hP).2
    refine mul_eq_zero_of_right _ ?_
    obtain rfl | rfl : τ = ![false, false] ∨ τ = ![true, false] := by
      clear * - hτ h1
      revert τ; decide
    · rw [externalWord_edgePartner.2.1, collapsedValue_letterValue (List.cons_ne_nil _ _),
        if_neg (by decide)]
    · rw [externalWord_edgePartner.2.2, collapsedValue_letterValue (List.cons_ne_nil _ _),
        if_pos rfl, boundaryFaceForm_edge_swap]
      simp [constantCoefficient, hbarMonomial]

/-- The function is constant in the vertex variable. -/
theorem exists_letterValue_eq (l : List (inverseData.variables (Fin 2)).Point) :
    ∃ z, letterValue l = PowerSeries.C z := by
  unfold letterValue
  split
  · split_ifs
    · exact ⟨_, rfl⟩
    · exact ⟨0, (map_zero _).symm⟩
  · exact ⟨0, (map_zero _).symm⟩

/-- **Two vertices collapse along one edge**: the second order of `Ω_pert` for `A¹ + dx A⁰ B₁` on
the composite field of the letter `0`, with one half for the two orders of the vertices. -/
theorem coeff_two_perturbative_edge :
    PowerSeries.coeff 2 (perturbativeBoundaryOperator edgeInteraction inverseData
      (Manifold.Orientation.euclidean 0) letterValue []) = hbarMonomial (-(Complex.I / 2)) 1 := by
  have hone : PowerSeries.coeff 1 (collapseTerm edgeInteraction inverseData
      (Manifold.Orientation.euclidean 0) 0 letterValue []) = 0 := by
    simp only [collapseTerm, map_sum]
    refine Finset.sum_eq_zero fun inA _ => Finset.sum_eq_zero fun A _ => Finset.sum_eq_zero
      fun τ _ => Finset.sum_eq_zero fun P _ => ?_
    have hC : ∀ (J : List (Fin 2)) (q : ℕ) σ rest, ∃ z, collapsedValue inverseData
        (Manifold.Orientation.euclidean 0) inA J q σ letterValue rest = PowerSeries.C z := by
      intro J q σ rest
      rw [collapsedValue,
        finsum_eq_single _ (0 : Dot) fun y hy => absurd (Subsingleton.elim y 0) hy]
      split_ifs
      · exact exists_letterValue_eq _
      · exact ⟨0, (map_zero _).symm⟩
      · obtain ⟨z, hz⟩ := exists_letterValue_eq (rest.map (offPoint inverseData 0))
        exact ⟨_, (congrArg (_ * ·) hz).trans (map_mul _ _ _).symm⟩
      · exact absurd rfl ‹¬0 = 0›
    obtain ⟨z, hz⟩ := hC _ _ _ _
    erw [hz]
    rw [constantCoefficient, ← map_mul, PowerSeries.coeff_C, if_neg one_ne_zero]
  rw [perturbativeBoundaryOperator, PowerSeries.coeff_mk, Finset.sum_range_succ,
    Finset.sum_range_one, show 2 - (0 + 1) = 1 from rfl, hone, zero_add, collapseTerm_edge]
  exact PowerSeries.coeff_zero_C _

/-- A collapsed value on no composite field with constant face: the value over the point. -/
theorem collapsedValue_nil (c : ℝ) (A : Set Dot) (inA : Bool)
    (F : List ((rayData A).variables Unit).Point → StateRing) {J : List Unit} (hJ : J = []) {q : ℕ}
    (hq : q = 0) (σ : (y : Dot) → TangentSpace (𝓡 0) y [⋀^Fin q]→L[ℝ] ℝ)
    (hσ : ∀ y v, σ y v = c) :
    collapsedValue (rayData A) (Manifold.Orientation.euclidean 0) inA J q σ F [] =
      constantCoefficient (c : ℂ) 0 * F [] := by
  subst hJ hq
  rw [collapsedValue, dif_neg (fun h => h rfl), if_pos rfl,
    finsum_eq_single _ (0 : Dot) fun y hy => absurd (Subsingleton.elim y 0) hy, List.map_nil]
  erw [integral_dot]
  rw [if_pos rfl, hσ]

/-- A multilinear function vanishes on the zero field. -/
theorem formalFunctional_rest_zero {F : List ((rayData Set.univ).variables Unit).Point → StateRing}
    (hF : F ∈ formalFunctionals ((rayData Set.univ).variables Unit) StateRing) :
    F [⟨Sum.inr (true, ⟨[()], List.cons_ne_nil _ _⟩, 0),
      (0 : sideForms 0 Dot (Set.univ : Set Dot) 0)⟩] = 0 := by
  have h := hF.2.1 [] [] (Sum.inr (true, ⟨[()], List.cons_ne_nil _ _⟩, 0)) (0 : ℝ)
    (0 : sideForms 0 Dot (Set.univ : Set Dot) 0)
  exact (congrArg (fun v => F [⟨Sum.inr (true, ⟨[()], List.cons_ne_nil _ _⟩, 0), v⟩])
    (zero_smul ℝ (0 : sideForms 0 Dot (Set.univ : Set Dot) 0)).symm).trans
      (h.trans (zero_smul ℝ _))

/-- A collapsed value on a composite field with form zero vanishes on multilinear functions. -/
theorem collapsedValue_zero {F : List ((rayData Set.univ).variables Unit).Point → StateRing}
    (hF : F ∈ formalFunctionals ((rayData Set.univ).variables Unit) StateRing)
    (rest : List ((rayData Set.univ).variables Unit).Point) {J : List Unit} (hJ : J ≠ []) {q : ℕ}
    (inA : Bool) (σ : (y : Dot) → TangentSpace (𝓡 0) y [⋀^Fin q]→L[ℝ] ℝ) (hσ : σ = 0) :
    collapsedValue (rayData Set.univ) (Manifold.Orientation.euclidean 0) inA J q σ F rest = 0 := by
  subst hσ
  rw [collapsedValue, dif_pos hJ, dif_pos (zero_mem _)]
  have h := hF.2.1 [] rest (Sum.inr (inA, ⟨J, hJ⟩, q)) (0 : ℝ)
    (0 : sideForms 0 Dot (bif inA then Set.univ else Set.univᶜ) q)
  exact (congrArg (fun v => F (⟨Sum.inr (inA, ⟨J, hJ⟩, q), v⟩ :: rest))
    (zero_smul ℝ (0 : sideForms 0 Dot (bif inA then Set.univ else Set.univᶜ) q)).symm).trans
      (h.trans (zero_smul ℝ _))

/-- With no external word the point of collapse is distinct from the remaining fields: on a
boundary of one point a remaining field leaves nothing. -/
theorem collapsedValue_nil_behind {F : List ((rayData Set.univ).variables Unit).Point → StateRing}
    (hF : F ∈ formalFunctionals ((rayData Set.univ).variables Unit) StateRing) (inA : Bool)
    (σ : (y : Dot) → TangentSpace (𝓡 0) y [⋀^Fin 0]→L[ℝ] ℝ) (a : ℝ) :
    collapsedValue (rayData Set.univ) (Manifold.Orientation.euclidean 0) inA [] 0 σ F
      [dotPoint a] = 0 := by
  rw [collapsedValue, dif_neg (fun h => h rfl), if_pos rfl,
    finsum_eq_single _ (0 : Dot) fun y hy => absurd (Subsingleton.elim y 0) hy]
  refine mul_eq_zero_of_right _ ?_
  have h0 : offPoint (rayData Set.univ) (0 : Dot) (dotPoint a) =
      ⟨Sum.inr (true, ⟨[()], List.cons_ne_nil _ _⟩, 0),
        (0 : sideForms 0 Dot (Set.univ : Set Dot) 0)⟩ := by
    unfold offPoint dotPoint
    refine congrArg (Sigma.mk _) ?_
    dsimp only
    split_ifs with h
    · exact Subtype.ext (funext fun z => if_pos (Subsingleton.elim z 0))
    · rfl
  rw [List.map_cons, List.map_nil, h0]
  exact formalFunctional_rest_zero hF

/-- With no external word and one remaining field at the only point, the value is that on the
field zero times the integral of the face, whatever the function. -/
theorem collapsedValue_nil_zeroField (c a : ℝ) (inA : Bool)
    (F : List ((rayData Set.univ).variables Unit).Point → StateRing)
    (σ : (y : Dot) → TangentSpace (𝓡 0) y [⋀^Fin 0]→L[ℝ] ℝ) (hσ : ∀ y v, σ y v = c) :
    collapsedValue (rayData Set.univ) (Manifold.Orientation.euclidean 0) inA [] 0 σ F
        [dotPoint a] = constantCoefficient (c : ℂ) 0 * F [dotPoint 0] := by
  rw [collapsedValue, dif_neg (fun h => h rfl), if_pos rfl,
    finsum_eq_single _ (0 : Dot) fun y hy => absurd (Subsingleton.elim y 0) hy]
  have h0 : offPoint (rayData Set.univ) (0 : Dot) (dotPoint a) = dotPoint 0 := by
    unfold offPoint dotPoint
    refine congrArg (Sigma.mk _) ?_
    dsimp only
    split_ifs with h <;> refine Subtype.ext (funext fun z => ?_)
    · exact (if_pos (Subsingleton.elim z 0)).trans (ContinuousAlternatingMap.ext fun v => rfl)
    · exact ContinuousAlternatingMap.ext fun v => rfl
  rw [List.map_cons, List.map_nil, h0]
  erw [integral_dot]
  rw [if_pos rfl, hσ]

/-- Data on the half plane with a circle of boundary points in the `A`-representation. -/
@[reducible] def circleData : GaugeData 1 HalfPlane Circle where
  incl := fun _ => 0
  aPart := Set.univ
  Res := Empty
  deg r := r.elim
  chi r := r.elim
  chiDual r := r.elim
  eta _ := 0

/-- A collapse on the circle that leaves no external field gives the integral of its form, without a
power of `ħ`: for the angular form this is `2 π`. -/
theorem collapsedValue_circle (inA : Bool) (F : List (circleData.variables Unit).Point → StateRing)
    (rest : List (circleData.variables Unit).Point) :
    collapsedValue circleData Surface.circleOrientation inA [] 1 Manifold.circleAngleForm F rest =
      constantCoefficient (2 * Real.pi) 0 * F rest := by
  rw [collapsedValue, dif_neg (fun h => h rfl), if_neg one_ne_zero,
    Manifold.integral_circle_angleForm _ fun x => Manifold.circleAngleForm_circleTangent x _ rfl]
  norm_num

/-- The only collapse of `c A` onto a boundary vertex is the join. -/
theorem isCollapsedGraph_cross_iff (c a : ℝ)
    (P : HalfEdge (sourceInteraction c) (rayData Set.univ) (fun _ : Fin (0 + 1) => ()) [dotPoint a] →
      Option (HalfEdge (sourceInteraction c) (rayData Set.univ) (fun _ : Fin (0 + 1) => ())
        [dotPoint a])) :
    IsCollapsedGraph (sourceInteraction c) (rayData Set.univ) (fun _ : Fin (0 + 1) => ())
      [dotPoint a] true P ↔ P = crossJoin c a := by
  constructor
  · rintro ⟨hj, he⟩
    have hb : ∀ h : HalfEdge (sourceInteraction c) (rayData Set.univ) (fun _ : Fin (0 + 1) => ())
        [dotPoint a], h = Sum.inl ⟨0, 0⟩ ∨
          h = Sum.inr ⟨(⟨0, Nat.one_pos⟩ : Fin 1), (⟨0, Nat.one_pos⟩ : Fin 1)⟩ := by
      rintro (⟨v, p⟩ | ⟨b, p⟩)
      · exact Or.inl (by fin_cases v; fin_cases p; rfl)
      · obtain rfl : b = (⟨0, Nat.one_pos⟩ : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        obtain rfl : p = (⟨0, Nat.one_pos⟩ : Fin 1) := Subsingleton.elim (α := Fin 1) p _
        exact Or.inr rfl
    set g : HalfEdge (sourceInteraction c) (rayData Set.univ) (fun _ : Fin (0 + 1) => ())
      [dotPoint a] := Sum.inl ⟨0, 0⟩ with hg
    cases e : P g with
    | none =>
        obtain ⟨i, hi⟩ := he g e
        simp [hg, HalfEdge.field] at hi
    | some g' =>
        rcases hb g' with rfl | rfl
        · exact absurd rfl ((hj g _ e).2.2 ⟨0, 0⟩ ⟨0, 0⟩ rfl rfl)
        · funext h
          rcases hb h with rfl | rfl
          · exact e
          · exact (hj g _ e).1
  · rintro rfl
    refine ⟨?_, ?_⟩
    · rintro (⟨v, p⟩ | ⟨b, p⟩) h' e
      · obtain rfl := Option.some.inj e
        fin_cases v; fin_cases p
        exact ⟨rfl, Or.inl ⟨(), rfl, rfl⟩, fun g g' _ h => nomatch h⟩
      · obtain rfl := Option.some.inj e
        obtain rfl : b = (⟨0, Nat.one_pos⟩ : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        obtain rfl : p = (⟨0, Nat.one_pos⟩ : Fin 1) := Subsingleton.elim (α := Fin 1) p _
        refine ⟨rfl, Or.inr ⟨(), ?_, rfl⟩, fun g g' h => nomatch h⟩
        rfl
    · rintro (h | h) e <;> cases e

set_option maxHeartbeats 1000000 in
-- the sums over the subgraphs are evaluated
/-- A vertex `c A` collapsing onto the `A`-field `a` gives `-c a` times the value without it. -/
theorem coeff_one_perturbative_cross (c a : ℝ)
    {F : List ((rayData Set.univ).variables Unit).Point → StateRing}
    (hF : F ∈ formalFunctionals ((rayData Set.univ).variables Unit) StateRing) :
    PowerSeries.coeff 1 (perturbativeBoundaryOperator (sourceInteraction c) (rayData Set.univ)
      (Manifold.Orientation.euclidean 0) F [dotPoint a]) =
      hbarMonomial (-((c : ℂ) * a)) 0 * PowerSeries.coeff 0 (F []) := by
  classical
  rw [perturbativeBoundaryOperator, PowerSeries.coeff_mk, Finset.sum_range_one]
  show PowerSeries.coeff 0 (collapseTerm _ _ _ 0 F [dotPoint a]) = _
  rw [collapseTerm, Fintype.sum_bool]
  dsimp only
  set z : Fin ([dotPoint a] : List ((rayData Set.univ).variables Unit).Point).length :=
    ⟨0, Nat.one_pos⟩ with hz
  have hzero : ∀ x : Fin ([dotPoint a] : List ((rayData Set.univ).variables Unit).Point).length,
      x = z := fun x => Subsingleton.elim (α := Fin 1) _ _
  refine (congrArg (PowerSeries.coeff 0) (congrArg₂ (· + ·)
    (Finset.sum_eq_single_of_mem {z} ?memT ?otherT)
    (Finset.sum_eq_single_of_mem ∅ ?memF ?otherF))).trans ?_
  case memT =>
    refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.subset_univ _), fun x _ => ?_⟩
    rw [hzero x]
    exact ⟨_, rfl⟩
  case memF =>
    exact Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.subset_univ _),
      fun x hx => absurd hx (Finset.notMem_empty x)⟩
  case otherT =>
    intro A _ hA
    obtain rfl : A = ∅ := Finset.eq_empty_of_forall_notMem fun x hx => hA
      (Finset.eq_singleton_iff_unique_mem.2 ⟨hzero x ▸ hx, fun y _ => hzero y⟩)
    exact Finset.sum_eq_zero fun τ _ => Finset.sum_eq_zero fun P hP => absurd
      (((isCollapsedGraph_source_iff c Set.univ true P).1 (Finset.mem_filter.1 hP).2).1)
      Bool.noConfusion
  case otherF =>
    intro A hA hne
    obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.2 hne
    obtain ⟨J, hJ⟩ := (Finset.mem_filter.1 hA).2 x hx
    rw [hzero x] at hJ
    cases hJ
  rw [Fintype.sum_unique (ι := Fin (0 + 1) → (sourceInteraction c).Monomial),
    Fintype.sum_unique (ι := Fin (0 + 1) → (sourceInteraction c).Monomial)]
  have e1 : List.filter (fun x => decide (x ∈ ({z} : Finset (Fin ([dotPoint a] : List
      ((rayData Set.univ).variables Unit).Point).length)))) (List.finRange _) = [z] := rfl
  have e2 : List.filter (fun x => decide (x ∉ ({z} : Finset (Fin ([dotPoint a] : List
      ((rayData Set.univ).variables Unit).Point).length)))) (List.finRange _) = [] := rfl
  have e3 : List.filter (fun x => decide (x ∈ (∅ : Finset (Fin ([dotPoint a] : List
      ((rayData Set.univ).variables Unit).Point).length)))) (List.finRange _) = [] := rfl
  have e4 : List.filter (fun x => decide (x ∉ (∅ : Finset (Fin ([dotPoint a] : List
      ((rayData Set.univ).variables Unit).Point).length)))) (List.finRange _) = [z] := rfl
  rw [e1, e2, e3, e4]
  rw [show (default : Fin (0 + 1) → (sourceInteraction c).Monomial) = fun _ => () from rfl]
  rw [show List.map ([dotPoint a] : List ((rayData Set.univ).variables Unit).Point).get [z] =
      [dotPoint a] from rfl,
    show List.map ([dotPoint a] : List ((rayData Set.univ).variables Unit).Point).get [] = [] from rfl]
  refine (congrArg (PowerSeries.coeff 0) (congrArg₂ (· + ·)
    (Finset.sum_eq_single_of_mem (crossJoin c a) ?memP ?otherP)
    (Finset.sum_eq_zero fun P hP => ?zeroF))).trans ?_
  case memP =>
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (isCollapsedGraph_cross_iff c a _).2 rfl⟩
  case otherP =>
    exact fun P hP hne => absurd ((isCollapsedGraph_cross_iff c a P).1 (Finset.mem_filter.1 hP).2) hne
  case zeroF =>
    obtain rfl := ((isCollapsedGraph_source_iff c Set.univ false P).1 (Finset.mem_filter.1 hP).2).2
    refine mul_eq_zero_of_right _ (collapsedValue_zero hF _ ?_ _ _ (funext fun y => ?_))
    · exact List.ne_nil_of_length_pos (by with_unfolding_all exact Nat.one_pos)
    · exact if_neg fun h => h.1 (Set.mem_univ y)
  rw [add_zero, coeff_zero_constantCoefficient_mul]
  erw [collapsedValue_nil (-(c * a)) Set.univ true F (by with_unfolding_all rfl)
    (by with_unfolding_all rfl) _ (fun y v => boundaryFaceForm_cross c a y v)]
  rw [coeff_zero_constantCoefficient_mul, ← mul_assoc]
  refine congrArg (· * _) ((congrArg (· * _) (congrArg₂ hbarMonomial
    (x' := (1 : ℂ)) (y' := (0 : ℤ)) ?_ ?_)).trans ?_)
  rotate_left
  · with_unfolding_all rfl
  · simp [hbarMonomial]
  refine Eq.trans (b := (((0 + 1).factorial : ℂ))⁻¹ * ((-1 : ℤ) : ℂ) * Complex.I *
    Complex.I ^ (0 + 1) * blockConstant 0 true 1 * ((-1) ^ (0 + 1) * Complex.I) ^ (1 : ℕ) *
    (blockConstant 0 true 0)⁻¹) ?_ ?_
  · refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg (· * _ * _)
      (congrArg (fun z : ℤ => _ * (z : ℂ)) ?_)) ?_) (congrArg (_ ^ ·) ?_)) (congrArg
        (fun m => (blockConstant 0 true m)⁻¹) ?_)
    · with_unfolding_all rfl
    · exact Finset.prod_eq_single_of_mem (⟨0, Nat.one_pos⟩ : Fin (boundaryCount (rayData Set.univ)
        [dotPoint a])) (Finset.mem_univ _) fun b _ hb => absurd (Subsingleton.elim (α := Fin 1) b _) hb
    · with_unfolding_all rfl
    · with_unfolding_all rfl
  · simp [blockConstant]

/-- The half line with its end in the `A`-representation, the propagator one and one residual
coordinate, for the constant functions. -/
@[reducible] def residualRay : GaugeData 0 Ray Dot where
  incl := fun _ => 0
  aPart := Set.univ
  Res := Unit
  deg _ := 0
  chi _ := constantForm 1
  chiDual _ := 0
  eta _ := ContinuousAlternatingMap.constOfIsEmpty ℝ
    (EuclideanSpace ℝ (Fin (0 + 1)) × EuclideanSpace ℝ (Fin (0 + 1))) (Fin 0) 1

/-- The composite field with the value `a`. -/
def endField (a : ℝ) : (residualRay.variables Unit).Point :=
  ⟨Sum.inr (true, ⟨[()], List.cons_ne_nil _ _⟩, 0), dotField a⟩

/-- The join of a vertex `c A` to the composite field. -/
def endJoin (c a : ℝ) :
    HalfEdge (sourceInteraction c) residualRay (fun _ : Fin (0 + 1) => ()) [endField a] →
      Option (HalfEdge (sourceInteraction c) residualRay (fun _ : Fin (0 + 1) => ()) [endField a])
  | Sum.inl _ => some (Sum.inr ⟨(⟨0, Nat.one_pos⟩ : Fin 1), (⟨0, Nat.one_pos⟩ : Fin 1)⟩)
  | Sum.inr _ => some (Sum.inl ⟨0, 0⟩)

/-- A vertex `c A` collapses alone only on a `B`-part. -/
theorem eq_false_of_isCollapsedGraph_nil {c : ℝ} {inA : Bool}
    {P : HalfEdge (sourceInteraction c) residualRay (fun _ : Fin (0 + 1) => ()) [] →
      Option (HalfEdge (sourceInteraction c) residualRay (fun _ : Fin (0 + 1) => ()) [])}
    (h : IsCollapsedGraph (sourceInteraction c) residualRay (fun _ : Fin (0 + 1) => ()) [] inA P) :
    inA = false ∧ P = fun _ => none := by
  have huniq : ∀ h : HalfEdge (sourceInteraction c) residualRay (fun _ : Fin (0 + 1) => ()) [],
      ∃ g, h = Sum.inl g ∧ g.1 = 0 := by
    rintro (g | ⟨b, _⟩)
    · exact ⟨g, rfl, Subsingleton.elim (α := Fin 1) _ _⟩
    · exact Fin.elim0 (show Fin 0 from b)
  obtain ⟨hj, he⟩ := h
  have hnone : P = fun _ => none := funext fun h => by
    cases e : P h with
    | none => rfl
    | some h' =>
        obtain ⟨g, hg, hg0⟩ := huniq h
        obtain ⟨g', hg', hg0'⟩ := huniq h'
        exact absurd (hg0.trans hg0'.symm) ((hj h h' e).2.2 g g' hg hg')
  refine ⟨?_, hnone⟩
  cases inA with
  | false => rfl
  | true =>
      obtain ⟨i, hi⟩ := he (Sum.inl ⟨0, 0⟩) (congrFun hnone _)
      simp [HalfEdge.field] at hi

/-- The only collapse of `c A` onto the composite field is the join. -/
theorem isCollapsedGraph_end_iff (c a : ℝ)
    (P : HalfEdge (sourceInteraction c) residualRay (fun _ : Fin (0 + 1) => ()) [endField a] →
      Option (HalfEdge (sourceInteraction c) residualRay (fun _ : Fin (0 + 1) => ())
        [endField a])) :
    IsCollapsedGraph (sourceInteraction c) residualRay (fun _ : Fin (0 + 1) => ())
      [endField a] true P ↔ P = endJoin c a := by
  constructor
  · rintro ⟨hj, he⟩
    have hb : ∀ h : HalfEdge (sourceInteraction c) residualRay (fun _ : Fin (0 + 1) => ())
        [endField a], h = Sum.inl ⟨0, 0⟩ ∨
          h = Sum.inr ⟨(⟨0, Nat.one_pos⟩ : Fin 1), (⟨0, Nat.one_pos⟩ : Fin 1)⟩ := by
      rintro (⟨v, p⟩ | ⟨b, p⟩)
      · exact Or.inl (by fin_cases v; fin_cases p; rfl)
      · obtain rfl : b = (⟨0, Nat.one_pos⟩ : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        obtain rfl : p = (⟨0, Nat.one_pos⟩ : Fin 1) := Subsingleton.elim (α := Fin 1) p _
        exact Or.inr rfl
    set g : HalfEdge (sourceInteraction c) residualRay (fun _ : Fin (0 + 1) => ())
      [endField a] := Sum.inl ⟨0, 0⟩ with hg
    cases e : P g with
    | none =>
        obtain ⟨i, hi⟩ := he g e
        simp [hg, HalfEdge.field] at hi
    | some g' =>
        rcases hb g' with rfl | rfl
        · exact absurd rfl ((hj g _ e).2.2 ⟨0, 0⟩ ⟨0, 0⟩ rfl rfl)
        · funext h
          rcases hb h with rfl | rfl
          · exact e
          · exact (hj g _ e).1
  · rintro rfl
    refine ⟨?_, ?_⟩
    · rintro (⟨v, p⟩ | ⟨b, p⟩) h' e
      · obtain rfl := Option.some.inj e
        fin_cases v; fin_cases p
        exact ⟨rfl, Or.inl ⟨(), rfl, rfl⟩, fun g g' _ h => nomatch h⟩
      · obtain rfl := Option.some.inj e
        obtain rfl : b = (⟨0, Nat.one_pos⟩ : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        obtain rfl : p = (⟨0, Nat.one_pos⟩ : Fin 1) := Subsingleton.elim (α := Fin 1) p _
        refine ⟨rfl, Or.inr ⟨(), ?_, rfl⟩, fun g g' h => nomatch h⟩
        rfl
    · rintro (h | h) e <;> cases e

set_option maxHeartbeats 1000000 in
-- unfolding the signs of the concrete subgraph
/-- The form of this collapse. -/
theorem boundaryFaceForm_end (c a : ℝ) (y : Dot) (v) :
    boundaryFaceForm (sourceInteraction c) residualRay [endField a]
      (fun _ : Fin (0 + 1) => ()) (endJoin c a) (Manifold.Orientation.euclidean 0) true y v =
      -(c * a) := by
  unfold boundaryFaceForm
  erw [if_pos ⟨Set.mem_univ y, Nat.zero_le _⟩]
  erw [formOfValues_zero_apply]
  have hI : ∀ u t, boundaryFaceIntegrand (sourceInteraction c) residualRay
      [endField a] (fun _ : Fin (0 + 1) => ()) (endJoin c a) y (v : Fin 0 → Dot) t u =
        c * a := by
    intro u t
    unfold boundaryFaceIntegrand
    erw [wedgeValue_cons_zero, wedgeValue_cons_zero, wedgeValue_cons_zero, wedgeValue_nil]
    show c * (a * (1 * 1)) = c * a
    ring
  erw [show (∫ u in relativeDomain _, Filter.limUnder _ fun t => boundaryFaceIntegrand
    (sourceInteraction c) residualRay [endField a] (fun _ : Fin (0 + 1) => ())
      (endJoin c a) y (v : Fin 0 → Dot) t u) = c * a from by
    simp only [hI, tendsto_const_nhds.limUnder_eq, MeasureTheory.setIntegral_const]
    erw [volume_relativeDomain_zero 1 le_rfl]
    exact one_smul _ _]
  rw [show sortingSign (actionOrder (sourceInteraction c) residualRay
    (fun _ : Fin (0 + 1) => ()) [endField a] (collapsedRank (sourceInteraction c)
      residualRay (fun _ : Fin (0 + 1) => ()) [endField a] (endJoin c a)
        HalfEdge.position)) = -1 from rfl]
  rw [show internalParity (sourceInteraction c) residualRay [endField a]
    (fun _ : Fin (0 + 1) => ()) (endJoin c a) y = 1 from rfl]
  erw [show relativeSign (Manifold.Orientation.euclidean 0) y (0 + 1) = 1 by
    rw [relativeSign, frameSign_euclidean, one_pow]]
  simp

/-- On no external word, with one remaining residual coordinate. -/
theorem collapsedValue_end (c : ℝ) (F : List (residualRay.variables Unit).Point → StateRing)
    {J : List Unit} (hJ : J = []) {q : ℕ} (hq : q = 0)
    (σ : (y : Dot) → TangentSpace (𝓡 0) y [⋀^Fin q]→L[ℝ] ℝ) (hσ : ∀ y v, σ y v = c) :
    collapsedValue residualRay (Manifold.Orientation.euclidean 0) true J q σ F
        [residualPoint residualRay true () ()] =
      constantCoefficient (c : ℂ) 0 * F [residualPoint residualRay true () ()] := by
  subst hJ hq
  rw [collapsedValue, dif_neg (fun h => h rfl), if_pos rfl,
    finsum_eq_single _ (0 : Dot) fun y hy => absurd (Subsingleton.elim y 0) hy]
  erw [integral_dot]
  rw [if_pos rfl, hσ]
  rfl

/-- On the empty part the form of a collapse is zero, and so is the value of a linear function. -/
theorem collapsedValue_empty {F : List (residualRay.variables Unit).Point → StateRing}
    (hF : F ∈ formalFunctionals (residualRay.variables Unit) StateRing)
    (rest : List (residualRay.variables Unit).Point) {J : List Unit} (hJ : J ≠ []) {q : ℕ}
    (inA : Bool) (σ : (y : Dot) → TangentSpace (𝓡 0) y [⋀^Fin q]→L[ℝ] ℝ) (hσ : σ = 0) :
    collapsedValue residualRay (Manifold.Orientation.euclidean 0) inA J q σ F rest = 0 := by
  subst hσ
  rw [collapsedValue, dif_pos hJ, dif_pos (zero_mem _)]
  have h := hF.2.1 [] rest (Sum.inr (inA, ⟨J, hJ⟩, q)) (0 : ℝ)
    (0 : sideForms 0 Dot (bif inA then Set.univ else Set.univᶜ) q)
  exact (congrArg (fun v => F (⟨Sum.inr (inA, ⟨J, hJ⟩, q), v⟩ :: rest))
    (zero_smul ℝ (0 : sideForms 0 Dot (bif inA then Set.univ else Set.univᶜ) q)).symm).trans
      (h.trans (zero_smul ℝ _))

set_option maxHeartbeats 1000000 in
-- the sums over the subgraphs are evaluated
/-- **The Koszul rule**: behind an odd residual coordinate the collapse of `c A` onto the `A`-field
`a` gives `c a`, the opposite of its value in front. -/
theorem coeff_one_perturbative_behind_odd (c a : ℝ)
    {F : List (residualRay.variables Unit).Point → StateRing}
    (hF : F ∈ formalFunctionals (residualRay.variables Unit) StateRing) :
    PowerSeries.coeff 1 (perturbativeBoundaryOperator (sourceInteraction c) residualRay
      (Manifold.Orientation.euclidean 0) F [residualPoint residualRay true () (), endField a]) =
      hbarMonomial ((c : ℂ) * a) 0 *
        PowerSeries.coeff 0 (F [residualPoint residualRay true () ()]) := by
  classical
  rw [perturbativeBoundaryOperator, PowerSeries.coeff_mk, Finset.sum_range_one]
  show PowerSeries.coeff 0 (collapseTerm _ _ _ 0 F _) = _
  rw [collapseTerm, Fintype.sum_bool]
  dsimp only
  set z : Fin ([residualPoint residualRay true () (), endField a] :
    List (residualRay.variables Unit).Point).length := ⟨1, Nat.one_lt_two⟩ with hz
  have hno : ∀ (inA : Bool) (x : Fin ([residualPoint residualRay true () (), endField a] :
      List (residualRay.variables Unit).Point).length),
      (∃ J, CompositeIndex.block? (([residualPoint residualRay true () (), endField a] :
        List (residualRay.variables Unit).Point).get x).1 = some (inA, J)) → x = z ∧ inA = true := by
    intro inA x hx
    obtain ⟨J, hJ⟩ := hx
    change Fin 2 at x
    fin_cases x
    · cases hJ
    · cases hJ
      exact ⟨rfl, rfl⟩
  refine (congrArg (PowerSeries.coeff 0) (congrArg₂ (· + ·)
    (Finset.sum_eq_single_of_mem {z} ?memT ?otherT)
    (Finset.sum_eq_single_of_mem ∅ ?memF ?otherF))).trans ?_
  case memT =>
    refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.subset_univ _), fun x hx => ?_⟩
    rw [Finset.mem_singleton.1 hx]
    exact ⟨_, rfl⟩
  case memF =>
    exact Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.subset_univ _),
      fun x hx => absurd hx (Finset.notMem_empty x)⟩
  case otherT =>
    intro A hA hne
    obtain rfl : A = ∅ := Finset.eq_empty_of_forall_notMem fun x hx => hne
      (Finset.eq_singleton_iff_unique_mem.2
        ⟨(hno true x ((Finset.mem_filter.1 hA).2 x hx)).1 ▸ hx,
          fun y hy => (hno true y ((Finset.mem_filter.1 hA).2 y hy)).1⟩)
    exact Finset.sum_eq_zero fun τ _ => Finset.sum_eq_zero fun P hP => absurd
      (eq_false_of_isCollapsedGraph_nil (Finset.mem_filter.1 hP).2).1 Bool.noConfusion
  case otherF =>
    intro A hA hne
    obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.2 hne
    exact absurd (hno false x ((Finset.mem_filter.1 hA).2 x hx)).2 Bool.noConfusion
  rw [Fintype.sum_unique (ι := Fin (0 + 1) → (sourceInteraction c).Monomial),
    Fintype.sum_unique (ι := Fin (0 + 1) → (sourceInteraction c).Monomial)]
  have e1 : List.filter (fun x => decide (x ∈ ({z} : Finset (Fin ([residualPoint residualRay true () (),
      endField a] : List (residualRay.variables Unit).Point).length)))) (List.finRange _) = [z] := rfl
  have e2 : List.filter (fun x => decide (x ∉ ({z} : Finset (Fin ([residualPoint residualRay true () (),
      endField a] : List (residualRay.variables Unit).Point).length)))) (List.finRange _) =
        [⟨0, Nat.two_pos⟩] := rfl
  have e3 : List.filter (fun x => decide (x ∈ (∅ : Finset (Fin ([residualPoint residualRay true () (),
      endField a] : List (residualRay.variables Unit).Point).length)))) (List.finRange _) = [] := rfl
  rw [e1, e2, e3]
  rw [show (default : Fin (0 + 1) → (sourceInteraction c).Monomial) = fun _ => () from rfl]
  rw [show List.map ([residualPoint residualRay true () (), endField a] :
      List (residualRay.variables Unit).Point).get [z] = [endField a] from rfl,
    show List.map ([residualPoint residualRay true () (), endField a] :
      List (residualRay.variables Unit).Point).get [⟨0, Nat.two_pos⟩] =
        [residualPoint residualRay true () ()] from rfl,
    show List.map ([residualPoint residualRay true () (), endField a] :
      List (residualRay.variables Unit).Point).get [] = [] from rfl]
  refine (congrArg (PowerSeries.coeff 0) (congrArg₂ (· + ·)
    (Finset.sum_eq_single_of_mem (endJoin c a) ?memP ?otherP)
    (Finset.sum_eq_zero fun P hP => ?zeroF))).trans ?_
  case memP =>
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (isCollapsedGraph_end_iff c a _).2 rfl⟩
  case otherP =>
    exact fun P hP hne => absurd ((isCollapsedGraph_end_iff c a P).1 (Finset.mem_filter.1 hP).2) hne
  case zeroF =>
    obtain rfl := (eq_false_of_isCollapsedGraph_nil (Finset.mem_filter.1 hP).2).2
    refine mul_eq_zero_of_right _ (collapsedValue_empty hF _ ?_ _ _ (funext fun y => ?_))
    · exact List.ne_nil_of_length_pos (by with_unfolding_all exact Nat.one_pos)
    · exact if_neg fun h => h.1 (Set.mem_univ y)
  rw [add_zero, coeff_zero_constantCoefficient_mul]
  erw [collapsedValue_end (-(c * a)) F (by with_unfolding_all rfl)
    (by with_unfolding_all rfl) _ (fun y v => boundaryFaceForm_end c a y v)]
  rw [coeff_zero_constantCoefficient_mul, ← mul_assoc]
  refine congrArg (· * _) ((congrArg (· * _) (congrArg₂ hbarMonomial
    (x' := (-1 : ℂ)) (y' := (0 : ℤ)) ?_ ?_)).trans ?_)
  rotate_left
  · with_unfolding_all rfl
  · simp [hbarMonomial]
  refine Eq.trans (b := (((0 + 1).factorial : ℂ))⁻¹ * ((1 : ℤ) : ℂ) * Complex.I *
    Complex.I ^ (0 + 1) * blockConstant 0 true 1 * ((-1) ^ (0 + 1) * Complex.I) ^ (1 : ℕ) *
    (blockConstant 0 true 0)⁻¹) ?_ ?_
  · refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg (· * _ * _)
      (congrArg (fun z : ℤ => _ * (z : ℂ)) ?_)) ?_) (congrArg (_ ^ ·) ?_)) (congrArg
        (fun m => (blockConstant 0 true m)⁻¹) ?_)
    · with_unfolding_all rfl
    · exact Finset.prod_eq_single_of_mem (⟨0, Nat.one_pos⟩ : Fin (boundaryCount residualRay
        [endField a])) (Finset.mem_univ _) fun b _ hb => absurd (Subsingleton.elim (α := Fin 1) b _) hb
    · with_unfolding_all rfl
    · with_unfolding_all rfl
  · simp [blockConstant]

section Abelian

variable {n : ℕ} (P : PolarisedManifold n)

/-- The boundary of `P` without residual coordinates. -/
@[reducible] def boundaryRules : GaugeData n P.M P.N where
  incl := P.incl
  aPart := P.aPart
  Res := Empty
  deg r := r.elim
  chi r := r.elim
  chiDual r := r.elim
  eta := fun _ => 0

/-- A boundary field of abelian BF theory as the composite field of one letter. -/
def oneLetter : (boundaryFields P).Point → ((boundaryRules P).variables Unit).Point
  | ⟨Sum.inl q, α⟩ => ⟨Sum.inr (true, ⟨[()], by simp⟩, q),
      (show sideForms n P.N P.aPart q from ⟨α.1, α.2⟩)⟩
  | ⟨Sum.inr q, α⟩ => ⟨Sum.inr (false, ⟨[()], by simp⟩, q),
      (show sideForms n P.N P.aPartᶜ q from ⟨α.1, α.2⟩)⟩

/-- A boundary field among the fields of a state. -/
def stateField (x : (boundaryFields P).Point) : (stateFields P).Point :=
  ⟨Sum.inr x.1, x.2⟩

/-- The degrees agree. -/
theorem degree_oneLetter (x : (boundaryFields P).Point) :
    ((boundaryRules P).variables Unit).degree (oneLetter P x).1 =
      (stateFields P).degree (stateField P x).1 := by
  obtain ⟨q | q, α⟩ := x
  · show compositeDegree n true 1 - (q : ℤ) = 1 - q
    simp [compositeDegree]
  · show compositeDegree n false 1 - (q : ℤ) = (n : ℤ) - 1 - q
    simp [compositeDegree]

/-- The two differentials agree on a boundary field. -/
theorem exists_differential (x : (boundaryFields P).Point) :
    ∃ x', boundaryDifferential (boundaryRules P) (oneLetter P x) = [oneLetter P x'] ∧
      (boundaryDerivative (V := ResidualFields P) P).apply (stateField P x) = [stateField P x'] := by
  obtain ⟨q | q, α⟩ := x
  · let β : formsOn P P.aPart (q + 1) :=
      ((((1 : ℤ) - q).negOnePow : ℤˣ) : ℤ) • formsOnDeriv P P.aPart P.isClopen_aPart q α
    refine ⟨⟨Sum.inl (q + 1), β⟩, ?_, rfl⟩
    have hmem := (formsOnDeriv P P.aPart P.isClopen_aPart q α).2
    show [(⟨Sum.inr (true, _, q + 1), signedDerivative P.aPart (compositeDegree n true 1 - q) q ⟨α.1, α.2⟩⟩ :
      ((boundaryRules P).variables Unit).Point)] = _
    refine congrArg (fun e => [(⟨Sum.inr (true, _, q + 1), e⟩ :
      ((boundaryRules P).variables Unit).Point)]) (Subtype.ext ?_)
    unfold signedDerivative
    erw [dif_pos hmem]
    simp [β, compositeDegree, formsOnDeriv]
    rw [← Int.cast_smul_eq_zsmul ℝ]
    simp
  · let β : formsOn P P.bPart (q + 1) :=
      ((((n : ℤ) - 1 - q).negOnePow : ℤˣ) : ℤ) • formsOnDeriv P P.bPart P.isClopen_aPart.compl q α
    refine ⟨⟨Sum.inr (q + 1), β⟩, ?_, rfl⟩
    have hmem := (formsOnDeriv P P.bPart P.isClopen_aPart.compl q α).2
    show [(⟨Sum.inr (false, _, q + 1), signedDerivative P.aPartᶜ (compositeDegree n false 1 - q) q ⟨α.1, α.2⟩⟩ :
      ((boundaryRules P).variables Unit).Point)] = _
    refine congrArg (fun e => [(⟨Sum.inr (false, _, q + 1), e⟩ :
      ((boundaryRules P).variables Unit).Point)]) (Subtype.ext ?_)
    unfold signedDerivative
    erw [dif_pos hmem]
    simp [β, compositeDegree, formsOnDeriv]
    rw [← Int.cast_smul_eq_zsmul ℝ]
    simp

/-- On boundary fields with one letter `Ω₀` is the operator of abelian BF theory with `ħ` formal. -/
theorem boundaryDeRhamOperator_oneLetter {f : List (stateFields P).Point → ℂ}
    (hf : f ∈ formalFunctions (stateFields P) ℂ)
    (F : List ((boundaryRules P).variables Unit).Point → StateRing)
    (hF : ∀ l : List (boundaryFields P).Point, F (l.map (oneLetter P)) = constantCoefficient (f (l.map (stateField P))) 0)
    (l : List (boundaryFields P).Point) :
    boundaryDeRhamOperator (boundaryRules P) F (l.map (oneLetter P)) =
      constantCoefficient (abelianBoundaryOperator P 1 f (l.map (stateField P))) 1 := by
  have hmul : ∀ a b : ℂ, ∀ e : ℤ,
      constantCoefficient a e * constantCoefficient b 0 = constantCoefficient (a * b) e := by
    intro a b e
    simp only [constantCoefficient, ← map_mul, hbarMonomial]
    rw [show LaurentPolynomial.T (0 : ℤ) = (1 : LaurentPolynomial ℂ) from LaurentPolynomial.T_zero]
    congr 1
    rw [mul_one, map_mul]; ring
  have hadd : ∀ a b : ℂ, constantCoefficient a 0 + constantCoefficient b 0 =
      constantCoefficient (a + b) 0 := by
    intro a b
    simp [constantCoefficient, hbarMonomial, map_add]
  have hdeg : ∀ pre : List (boundaryFields P).Point,
      ((boundaryRules P).variables Unit).listDegree (pre.map (oneLetter P)) =
        (stateFields P).listDegree (pre.map (stateField P)) := by
    intro pre
    simp only [GradedSpace.listDegree, List.map_map, Function.comp_def, degree_oneLetter]
  have key : ∀ l pre : List (boundaryFields P).Point, boundaryDeRhamAux (boundaryRules P) F (pre.map (oneLetter P))
      (l.map (oneLetter P)) = constantCoefficient
        (derivationAux (boundaryDerivative (V := ResidualFields P) P) f (pre.map (stateField P))
          (l.map (stateField P))) 0 := by
    intro l
    induction l with
    | nil => intro pre; simp [boundaryDeRhamAux, derivationAux, constantCoefficient, hbarMonomial]
    | cons x l ih =>
      intro pre
      have ih' := ih (pre ++ [x])
      simp only [List.map_append, List.map_cons, List.map_nil] at ih'
      simp only [List.map_cons, boundaryDeRhamAux, derivationAux, ih', hdeg]
      obtain ⟨x', h1, h2⟩ := exists_differential P x
      rw [h1, h2, List.map_singleton, List.map_singleton, List.sum_singleton, List.sum_singleton]
      have hl : pre.map (oneLetter P) ++ oneLetter P x' :: l.map (oneLetter P) =
          (pre ++ x' :: l).map (oneLetter P) := by simp
      rw [hl, hF]
      have hk : ∀ z : ℤ, (z : StateRing) = constantCoefficient (z : ℂ) 0 := fun z => by
        simp [constantCoefficient, hbarMonomial]
      rw [koszulSign, koszulSign, hk, hmul, hadd, List.map_append, List.map_cons]
  show constantCoefficient ((-1) ^ (n + 1) * Complex.I) 1 *
    boundaryDeRhamAux (boundaryRules P) F (([] : List (boundaryFields P).Point).map (oneLetter P))
      (l.map (oneLetter P)) = _
  rw [key l [], hmul]
  congr 1
  rw [abelianBoundaryOperator_eq P 1 hf]
  simp [derivation, mul_comm]

end Abelian

end

end BVBFV.BoundaryOperatorSanity
