/-
States of residual coordinates and operators on boundaries of dimension zero.
-/
import Canon.FieldTheoryResults.BVBFV.StateSpace
import Canon.FieldTheoryResults.BVBFV.VertexSum
import Canon.Lemmas.FieldTheoryResults.BVBFV.PointFunctionals
import Canon.Lemmas.FieldTheory.BVBFV.Closure

/-!
# States of residual coordinates

On finitely many points the formal functionals that vanish as soon as a composite field is among
their arguments are states.
On a boundary of dimension zero there are no forms of positive degree, so without monomials the
boundary operator kills formal functionals and the master operator is the residual Laplacian.

## Main definitions

* `FieldTheoryResults.BVBFV.ResidualStates.coordinatePowers`: powers of a coordinate with powers of `ħ`.
* `FieldTheoryResults.BVBFV.ResidualStates.pairing`: the product of a coordinate and its partner.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV.ResidualStates

open _root_.BVBFV

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {ι ρ : Type} {aPart : Set N} {deg : ρ → ℕ}

/-- A formal functional vanishes where one argument is the zero vector. -/
theorem map_zero_vector {W : GradedSpace.{0}} {R : Type} [CommRing R] [Algebra ℝ R]
    {F : List W.Point → R} (hF : F ∈ formalFunctionals W R) (pre post : List W.Point) (i : W.Index) :
    F (pre ++ ⟨i, 0⟩ :: post) = 0 := by
  have h := hF.2.1 pre post i 0 0
  rwa [zero_smul, zero_smul] at h

variable [T2Space N] [CompactSpace N]

variable [DecidableEq ι] [DecidableEq ρ]

/-- The value of an argument as the coordinate of the given kind. -/
def coordinate (j : Bool × ι × ρ) : (compositeSpace n N ι ρ aPart deg).Point → ℂ
  | ⟨Sum.inl j', v⟩ => if j' = j then ((show ℝ from v) : ℂ) else 0
  | _ => 0

/-- The functional with `ħ ^ (s m)` times the product of the values as coordinate `j` on `m`
arguments. -/
def coordinatePowers (j : Bool × ι × ρ) (s : ℤ) :
    List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ :=
  fun l => HahnSeries.single (s * l.length) (l.map (coordinate j)).prod

/-- The product of the coordinates `j` and `j'`, times the series `a`. -/
def pairing (j j' : Bool × ι × ρ) (a : LaurentSeries ℂ) :
    List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ
  | [x, y] => (coordinate j x * coordinate j' y + coordinate j' x * coordinate j y) • a
  | _ => 0

omit [IsManifold (𝓡 n) ∞ N] in
/-- A real factor in the coefficient field comes out of a monomial. -/
theorem single_ofReal_mul (e : ℤ) (c : ℝ) (z : ℂ) :
    HahnSeries.single e ((c : ℂ) * z) =
      algebraMap ℝ (LaurentSeries ℂ) c * HahnSeries.single e z := by
  rw [PointFunctional.algebraMap_eq_single, HahnSeries.single_mul_single,
    zero_add]

omit [T2Space N] [CompactSpace N] in
/-- Coordinates are linear. -/
theorem coordinate_linear (j : Bool × ι × ρ) (i : (compositeSpace n N ι ρ aPart deg).Index)
    (v v' : (compositeSpace n N ι ρ aPart deg).space i) (c : ℝ) :
    coordinate j (⟨i, v + v'⟩ : (compositeSpace n N ι ρ aPart deg).Point) =
        coordinate j ⟨i, v⟩ + coordinate j ⟨i, v'⟩ ∧
      coordinate j (⟨i, c • v⟩ : (compositeSpace n N ι ρ aPart deg).Point) =
        c * coordinate j ⟨i, v⟩ := by
  obtain j' | k := i
  · constructor
    · show (ite _ _ _ : ℂ) = _ + _
      simp only [coordinate]
      split_ifs
      · exact Complex.ofReal_add _ _
      · exact (add_zero _).symm
    · show (ite _ _ _ : ℂ) = _ * _
      simp only [coordinate]
      split_ifs
      · exact Complex.ofReal_mul _ _
      · exact (mul_zero _).symm
  · exact ⟨(add_zero _).symm, (mul_zero _).symm⟩

omit [T2Space N] [CompactSpace N] in
/-- An argument with a non-zero coordinate has the degree of that coordinate. -/
theorem degree_of_coordinate_ne_zero {j : Bool × ι × ρ}
    {x : (compositeSpace n N ι ρ aPart deg).Point} (h : coordinate j x ≠ 0) :
    (compositeSpace n N ι ρ aPart deg).degree x.1 =
      (compositeSpace n N ι ρ aPart deg).degree (Sum.inl j) := by
  obtain ⟨j' | k, v⟩ := x
  · by_cases hj : j' = j
    · rw [hj]
    · simp [coordinate, hj] at h
  · exact absurd rfl h

omit [T2Space N] [CompactSpace N] in
/-- The powers of an even coordinate form a formal functional. -/
theorem coordinatePowers_mem (j : Bool × ι × ρ) (s : ℤ)
    (hj : (compositeSpace n N ι ρ aPart deg).degree (Sum.inl j) = 0) :
    (coordinatePowers j s : List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ) ∈
      formalFunctionals (compositeSpace n N ι ρ aPart deg) (LaurentSeries ℂ) := by
  refine ⟨fun pre post i v v' => ?_, fun pre post i c v => ?_, fun pre post x y => ?_⟩
  · simp only [coordinatePowers, List.map_append, List.map_cons, List.prod_append, List.prod_cons,
      (coordinate_linear j i v v' 0).1, List.length_append, List.length_cons, mul_add, add_mul,
      HahnSeries.single_add]
  · simp only [coordinatePowers, List.map_append, List.map_cons, List.prod_append, List.prod_cons,
      (coordinate_linear j i v v c).2, List.length_append, List.length_cons]
    rw [Algebra.smul_def, ← single_ofReal_mul]
    congr 1
    ring
  · by_cases h : coordinate j x = 0 ∨ coordinate j y = 0
    · rcases h with h | h <;> simp [coordinatePowers, h]
    · push Not at h
      rw [degree_of_coordinate_ne_zero h.1, hj]
      simp only [coordinatePowers, List.map_append, List.map_cons, List.prod_append,
        List.prod_cons, List.length_append, List.length_cons, koszulSign, zero_mul]
      simp [mul_left_comm]

omit [T2Space N] [CompactSpace N] in
/-- The product of two coordinates vanishes unless there are two arguments. -/
theorem pairing_of_length (j j' : Bool × ι × ρ) (a : LaurentSeries ℂ)
    (l : List (compositeSpace n N ι ρ aPart deg).Point) (h : l.length ≠ 2) :
    pairing j j' a l = 0 := by
  rcases l with _ | ⟨x, _ | ⟨y, _ | ⟨w, l⟩⟩⟩
  · rfl
  · rfl
  · exact absurd rfl h
  · rfl

omit [T2Space N] [CompactSpace N] in
/-- The product of two coordinates, one of them even, is a formal functional. -/
theorem pairing_mem (j j' : Bool × ι × ρ) (a : LaurentSeries ℂ)
    (hj : (compositeSpace n N ι ρ aPart deg).degree (Sum.inl j) = 0) :
    (pairing j j' a : List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ) ∈
      formalFunctionals (compositeSpace n N ι ρ aPart deg) (LaurentSeries ℂ) := by
  have hs : ∀ (c : ℝ) (z : ℂ), ((c : ℂ) * z) • a = algebraMap ℝ (LaurentSeries ℂ) c * (z • a) := by
    intro c z
    ext e
    rw [PointFunctional.coeff_algebraMap_mul, HahnSeries.coeff_smul, HahnSeries.coeff_smul,
      smul_eq_mul, smul_eq_mul, mul_assoc]
  have hlen : ∀ l : List (compositeSpace n N ι ρ aPart deg).Point, l.length ≠ 2 →
      pairing j j' a l = 0 := pairing_of_length j j' a
  refine ⟨fun pre post i v v' => ?_, fun pre post i c v => ?_, fun pre post x y => ?_⟩
  · rcases pre with _ | ⟨p, _ | ⟨p', pre⟩⟩ <;> rcases post with _ | ⟨p₁, _ | ⟨p₂, post⟩⟩
    case nil.cons.nil | cons.nil.nil =>
      simp only [pairing, List.nil_append, List.cons_append, (coordinate_linear j i v v' 0).1,
        (coordinate_linear j' i v v' 0).1, ← add_smul]
      congr 1
      ring
    all_goals
      rw [hlen _ (by simp), hlen _ (by simp), hlen _ (by simp),
        add_zero]
  · rcases pre with _ | ⟨p, _ | ⟨p', pre⟩⟩ <;> rcases post with _ | ⟨p₁, _ | ⟨p₂, post⟩⟩
    case nil.cons.nil | cons.nil.nil =>
      simp only [pairing, List.nil_append, List.cons_append, (coordinate_linear j i v v c).2,
        (coordinate_linear j' i v v c).2, Algebra.smul_def, ← hs]
      congr 1
      ring
    all_goals
      rw [hlen _ (by simp), hlen _ (by simp), Algebra.smul_def, mul_zero]
  · rcases pre with _ | ⟨p, pre⟩
    · rcases post with _ | ⟨p₁, post⟩
      · by_cases h : coordinate j x * coordinate j' y = 0 ∧ coordinate j' x * coordinate j y = 0
        · simp [pairing, h.1, h.2, mul_comm (coordinate j y), mul_comm (coordinate j' y)]
        · have hd : (compositeSpace n N ι ρ aPart deg).degree x.1 *
              (compositeSpace n N ι ρ aPart deg).degree y.1 = 0 := by
            by_contra hne
            refine h ⟨?_, ?_⟩
            · by_contra h'
              rw [degree_of_coordinate_ne_zero (left_ne_zero_of_mul h'), hj, zero_mul] at hne
              exact hne rfl
            · by_contra h'
              rw [degree_of_coordinate_ne_zero (right_ne_zero_of_mul h'), hj, mul_zero] at hne
              exact hne rfl
          simp [pairing, koszulSign, hd, mul_comm, add_comm]
      · simp [pairing]
    · rcases pre with _ | ⟨p', pre⟩ <;> simp [pairing]

omit [T2Space N] [CompactSpace N] in
/-- The powers of a coordinate vanish on composite fields. -/
theorem coordinatePowers_field (j : Bool × ι × ρ) (s : ℤ)
    (pre post : List (compositeSpace n N ι ρ aPart deg).Point) (c : FieldKind ι)
    (α : sideForms n N (bif c.1 then aPart else aPartᶜ) c.2.2) :
    coordinatePowers j s (pre ++ ⟨Sum.inr c, α⟩ :: post) = 0 := by
  simp [coordinatePowers, coordinate]

omit [T2Space N] [CompactSpace N] in
/-- The product of two coordinates vanishes on composite fields. -/
theorem pairing_field (j j' : Bool × ι × ρ) (a : LaurentSeries ℂ)
    (pre post : List (compositeSpace n N ι ρ aPart deg).Point) (c : FieldKind ι)
    (α : sideForms n N (bif c.1 then aPart else aPartᶜ) c.2.2) :
    pairing j j' a (pre ++ ⟨Sum.inr c, α⟩ :: post) = 0 := by
  rcases pre with _ | ⟨p, _ | ⟨p', pre⟩⟩ <;> rcases post with _ | ⟨p₁, _ | ⟨p₂, post⟩⟩ <;>
    simp [pairing, coordinate]

omit [T2Space N] [CompactSpace N] in
/-- The product of coordinates of degrees `0` and `m` has degree `m`. -/
theorem hasDegree_pairing (j j' : Bool × ι × ρ) (a : LaurentSeries ℂ) (m : ℤ)
    (hj : (compositeSpace n N ι ρ aPart deg).degree (Sum.inl j) = 0)
    (hj' : (compositeSpace n N ι ρ aPart deg).degree (Sum.inl j') = m) :
    HasDegree m (pairing j j' a :
      List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ) := by
  intro l hl
  rcases l with _ | ⟨x, _ | ⟨y, _ | ⟨w, l⟩⟩⟩ <;> try rfl
  show (_ + _ : ℂ) • a = 0
  by_cases h : coordinate j x * coordinate j' y = 0
  swap
  · refine absurd ?_ hl
    simp only [GradedSpace.listDegree, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      degree_of_coordinate_ne_zero (left_ne_zero_of_mul h),
      degree_of_coordinate_ne_zero (right_ne_zero_of_mul h), hj, hj', add_zero, zero_add]
  by_cases h' : coordinate j' x * coordinate j y = 0
  swap
  · refine absurd ?_ hl
    simp only [GradedSpace.listDegree, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      degree_of_coordinate_ne_zero (left_ne_zero_of_mul h'),
      degree_of_coordinate_ne_zero (right_ne_zero_of_mul h'), hj, hj', add_zero]
  rw [h, h', add_zero, zero_smul]

/-! ### States on finitely many points -/

section Points

attribute [local instance] emptyChartedSpace emptyIsManifold

variable {N₀ : Type} [TopologicalSpace N₀] [ChartedSpace (EuclideanSpace ℝ (Fin 0)) N₀]
  [IsManifold (𝓡 0) ∞ N₀] [T2Space N₀] [CompactSpace N₀]
  {ι ρ : Type} {aPart : Set N₀} {deg : ρ → ℕ}

/-- Without fields the constant one is a regular functional. -/
theorem isConfigurationSum_one (oN : Manifold.Orientation (𝓡 0) N₀) (c : Fin 0 → WordKind ι) :
    IsConfigurationSum (aPart := aPart) oN c fun _ _ => 1 := by
  classical
  have : DiscreteTopology (EuclideanSpace ℝ (Fin 0)) := Subsingleton.discreteTopology
  have : DiscreteTopology N₀ := ChartedSpace.discreteTopology (EuclideanSpace ℝ (Fin 0)) N₀
  have : Finite N₀ := finite_of_compact_of_discrete
  have : Fintype N₀ := Fintype.ofFinite N₀
  refine ⟨[⟨1, 0, id, 0, fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ _ (Fin 0) 1,
    fun D ε _ _ _ => ⟨fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ _ (Fin 0) 1,
      contDiff_const, fun y _ w => by simp [blowupPullback]⟩⟩], fun q β => ?_⟩
  simp only [List.map_singleton, List.sum_singleton, ConfigurationTerm.value]
  erw [configurationIntegral_eq_sum_injective, Fintype.sum_unique]
  simp only [ConfigurationTerm.integrand, ConfigurationTerm.parameterExponent]
  rw [if_pos (Function.injective_of_subsingleton _)]
  erw [wedgeValue_cons_no_vectors]
  simp [wedgeValue, degreeSum]
  show (1 : ℂ) = ((1 : ℝ) : ℂ)
  simp

/-- A formal functional that vanishes on composite fields is a state on a finite boundary of
dimension zero. -/
theorem mem_stateSpace_of_residual (oN : Manifold.Orientation (𝓡 0) N₀)
    {F : List (compositeSpace 0 N₀ ι ρ aPart deg).Point → LaurentSeries ℂ}
    (hF : F ∈ formalFunctionals (compositeSpace 0 N₀ ι ρ aPart deg) (LaurentSeries ℂ))
    (hres : ∀ pre post c α, F (pre ++ ⟨Sum.inr c, α⟩ :: post) = 0) :
    F ∈ stateSpace ι aPart ρ deg oN := by
  refine ⟨hF, fun pre post inA u v a b q α =>
    (hres pre post (inA, ⟨u ++ a :: b :: v, by simp⟩, q) α).trans
      (mul_eq_zero_of_right _ (hres pre post (inA, ⟨u ++ b :: a :: v, by simp⟩, q) α)).symm,
    fun r k c => ?_⟩
  have hval : ∀ e, orderCoefficient F r c e = fun _ _ =>
      if k = 0 then (F (r.map residualVariable)).coeff e else 0 := fun e => by
    funext q β
    rcases k with _ | k
    · simp [orderCoefficient, variableList]
    · simp only [orderCoefficient, variableList, List.ofFn_succ, Nat.add_one_ne_zero, if_false]
      exact congrArg (HahnSeries.coeff · e) (hres _ _ _ (β 0))
  refine ⟨⟨(F (r.map residualVariable)).order, fun e he q β => ?_⟩, fun e => ?_⟩
  · rw [hval, HahnSeries.coeff_eq_zero_of_lt_order he, ite_self]
  · rw [hval]
    rcases k with _ | k
    · simpa using (isConfigurationSum_one oN c).const_mul
        ((F (r.map residualVariable)).coeff e)
    · simpa using isConfigurationSum_zero oN c

/-- The constant one is a state on finitely many points. -/
theorem one_mem_stateSpace (oN : Manifold.Orientation (𝓡 0) N₀) :
    (one : List (compositeSpace 0 N₀ ι ρ aPart deg).Point → LaurentSeries ℂ) ∈
      stateSpace ι aPart ρ deg oN :=
  mem_stateSpace_of_residual oN _root_.BVBFV.one_mem fun pre post c α => by simp [one]

end Points

section DimensionZero

variable {N₀ : Type} [TopologicalSpace N₀] [ChartedSpace (EuclideanSpace ℝ (Fin 0)) N₀]
  [IsManifold (𝓡 0) ∞ N₀] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (0 + 1)) M] [IsManifold (𝓡∂ (0 + 1)) ∞ M]
  (V : Interaction 0 M ι) (G : GaugeData 0 M N₀)

/-- A boundary of dimension zero has no forms of positive degree. -/
theorem sideForms_eq_zero {s : Set N₀} {q : ℕ} (hq : q ≠ 0) (α : sideForms 0 N₀ s q) : α = 0 := by
  refine Subtype.ext (funext fun y => ContinuousAlternatingMap.ext fun v => ?_)
  exact (α.1 y).map_coord_zero ⟨0, Nat.pos_of_ne_zero hq⟩ (Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _)

omit [DecidableEq ι] in
/-- A part of one order of a formal functional is formal. -/
theorem orderPart_mem {W : GradedSpace.{0}} {F : List W.Point → LaurentSeries ℂ}
    (hF : F ∈ formalFunctionals W (LaurentSeries ℂ)) (e : ℤ) :
    orderPart F e ∈ formalFunctionals W StateRing := by
  have hc : ∀ z, constantCoefficient z e = PowerSeries.C (hbarMonomial z e) := fun _ => rfl
  refine ⟨fun pre post i v v' => ?_, fun pre post i c v => ?_, fun pre post x y => ?_⟩
  · simp only [orderPart, hF.1 pre post i v v', HahnSeries.coeff_add, hc, hbarMonomial, map_add,
      add_mul]
  · simp only [orderPart, hF.2.1 pre post i c v, hc, Algebra.smul_def,
      PointFunctional.coeff_algebraMap_mul, hbarMonomial, map_mul, mul_assoc]
    congr 1
    rw [IsScalarTower.algebraMap_apply ℝ ℂ StateRing, PowerSeries.algebraMap_apply]
    simp
  · have hk : ∀ (a : ℤ) (z : LaurentSeries ℂ), ((a : LaurentSeries ℂ) * z).coeff e = a * z.coeff e :=
      fun a z => by rw [← zsmul_eq_mul, HahnSeries.coeff_smul, zsmul_eq_mul]
    simp only [orderPart, hF.2.2 pre post x y, koszulSign, hk, hc, hbarMonomial, map_mul,
      mul_assoc, map_intCast]

variable [T2Space N₀] [CompactSpace N₀] [Fintype ι] (oN : Manifold.Orientation (𝓡 0) N₀)

omit [DecidableEq ι] [Fintype ι] [IsManifold (𝓡∂ (0 + 1)) ∞ M] in
/-- In dimension zero and without monomials the boundary operator kills formal functionals. -/
theorem boundaryOperator_eq_zero [IsEmpty V.Monomial] {F : List (G.variables ι).Point → StateRing}
    (hF : F ∈ formalFunctionals (G.variables ι) StateRing) : boundaryOperator V G oN F = 0 := by
  have h : ∀ l pre, boundaryDeRhamAux G F pre l = 0 := by
    intro l
    induction l with
    | nil => intro pre; rfl
    | cons x l ih =>
      intro pre
      obtain ⟨r | ⟨b, I, q⟩, α⟩ := x
      · simp [boundaryDeRhamAux, boundaryDifferential, ih]
      · simp only [boundaryDeRhamAux, boundaryDifferential, ih, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, add_zero]
        rw [sideForms_eq_zero (Nat.succ_ne_zero q) (signedDerivative _ _ q α)]
        exact mul_eq_zero_of_right _ (map_zero_vector hF pre l _)
  funext l
  have hp : perturbativeBoundaryOperator V G oN F l = 0 := by
    ext K
    simp [perturbativeBoundaryOperator, collapseTerm]
  rw [boundaryOperator, Pi.add_apply, boundaryDeRhamOperator, h, hp]
  simp

omit [DecidableEq ι] [Fintype ι] [IsManifold (𝓡∂ (0 + 1)) ∞ M] in
/-- In dimension zero and without monomials the image of a formal functional is zero. -/
theorem isFormalImage_boundaryOperator_iff [IsEmpty V.Monomial]
    {F F' : List (G.variables ι).Point → LaurentSeries ℂ}
    (hF : F ∈ formalFunctionals (G.variables ι) (LaurentSeries ℂ)) :
    IsFormalImage (boundaryOperator V G oN) F F' ↔ F' = 0 := by
  have h : ∀ e, boundaryOperator V G oN (orderPart F e) = 0 :=
    fun e => boundaryOperator_eq_zero V G oN (orderPart_mem hF e)
  refine ⟨fun hi => funext fun l => ?_, ?_⟩
  · ext e
    simp [(hi l e).2, h]
  · rintro rfl l e
    simp [h]

/-- The residual Laplacian of a functional with Laurent series as values. -/
def laplacianSeries (F : List (G.variables ι).Point → LaurentSeries ℂ)
    (l : List (G.variables ι).Point) : LaurentSeries ℂ :=
  ∑ i : ι, ∑ r : G.Res, koszulSign (LaurentSeries ℂ) 1 (1 + ((0 : ℕ) : ℤ) * (1 - (G.deg r : ℤ))) *
    F (residualPoint G false i r :: residualPoint G true i r :: l)

omit [DecidableEq ι] [IsManifold (𝓡∂ (0 + 1)) ∞ M] in
/-- In dimension zero and without monomials the master operator is `ħ²` times the Laplacian. -/
theorem isFormalImage_masterOperator_iff [IsEmpty V.Monomial]
    {F F' : List (G.variables ι).Point → LaurentSeries ℂ}
    (hF : F ∈ formalFunctionals (G.variables ι) (LaurentSeries ℂ)) :
    IsFormalImage (masterOperator V G oN) F F' ↔
      F' = fun l => HahnSeries.single 2 1 * laplacianSeries G F l := by
  have hk : ∀ (a : ℤ) (z : LaurentSeries ℂ) (e : ℤ),
      ((a : LaurentSeries ℂ) * z).coeff e = a * z.coeff e :=
    fun a z e => by rw [← zsmul_eq_mul, HahnSeries.coeff_smul, zsmul_eq_mul]
  have hval : ∀ (l : List (G.variables ι).Point) (e : ℤ) (p : ℤ × ℕ),
      (PowerSeries.coeff p.2 (masterOperator V G oN (orderPart F p.1) l)).coeff e =
        if p = (e - 2, 0) then (laplacianSeries G F l).coeff (e - 2) else 0 := by
    intro l e p
    obtain ⟨e', K⟩ := p
    have hc : ∀ z, constantCoefficient z e' = PowerSeries.C (hbarMonomial z e') := fun _ => rfl
    have h1 : masterOperator V G oN (orderPart F e') l =
        constantCoefficient 1 2 * constantCoefficient ((laplacianSeries G F l).coeff e') e' := by
      rw [masterOperator, Pi.add_apply, boundaryOperator_eq_zero V G oN (orderPart_mem hF e')]
      simp only [Pi.zero_apply, add_zero, residualLaplacian, laplacianSeries, orderPart, hc,
        HahnSeries.coeff_sum, hbarMonomial, map_sum, Finset.sum_mul, koszulSign, hk, map_mul,
        map_intCast, mul_assoc]
    have h2 : ∀ z, constantCoefficient 1 2 * constantCoefficient z e' =
        PowerSeries.C (hbarMonomial z (2 + e')) := fun z => by
      rw [hc, constantCoefficient, ← map_mul, hbarMonomial, hbarMonomial, hbarMonomial, map_one,
        one_mul, mul_left_comm, ← LaurentPolynomial.T_add]
    rw [h1, h2, PowerSeries.coeff_C]
    rcases K with _ | K
    · rw [if_pos rfl, hbarMonomial, ← LaurentPolynomial.single_eq_C_mul_T]
      refine (Finsupp.single_apply).trans ?_
      by_cases h : e' = e - 2
      · rw [if_pos (by omega), if_pos (by rw [h]), h]
      · rw [if_neg (by omega), if_neg (by simp [h])]
    · simp
  have hsum : ∀ l e, {p : ℤ × ℕ | (PowerSeries.coeff p.2
        (masterOperator V G oN (orderPart F p.1) l)).coeff e ≠ 0}.Finite ∧
      ∑ᶠ p : ℤ × ℕ, (PowerSeries.coeff p.2 (masterOperator V G oN (orderPart F p.1) l)).coeff e =
        (HahnSeries.single (2 : ℤ) (1 : ℂ) * laplacianSeries G F l).coeff e := fun l e => by
    refine ⟨(Set.finite_singleton (e - 2, 0)).subset fun p hp => ?_, ?_⟩
    · by_contra h
      exact hp ((hval l e p).trans (if_neg h))
    · rw [finsum_eq_single _ (e - 2, 0) fun p hp => (hval l e p).trans (if_neg hp), hval,
        if_pos rfl, HahnSeries.coeff_single_mul, one_mul]
  refine ⟨fun h => funext fun l => ?_, ?_⟩
  · ext e
    exact (h l e).2.trans (hsum l e).2
  · rintro rfl l e
    exact ⟨(hsum l e).1, (hsum l e).2.symm⟩

end DimensionZero

end FieldTheoryResults.BVBFV.ResidualStates

end
