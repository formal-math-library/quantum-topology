import Canon.Lemmas.ComplementaryLemmas.GeneralizedEllipticCurve.TwoCharts
import Canon.Lemmas.ComplementaryLemmas.GeneralizedEllipticCurve.UnitIdempotent

/-!
# Two lines that meet in two points
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
  MvPolynomial

open scoped MonObj

noncomputable section

namespace ComplementaryLemmas.TwoGon

variable (K : Type u) [CommRing K] (m : ℕ)

/-- The equations `aᵐ⁺¹ b = 0` and `a bᵐ⁺¹ = 0`. -/
def nodeEquations : Set (MvPolynomial (Fin 2) ℤ) :=
  {X 0 ^ (m + 1) * X 1, X 0 * X 1 ^ (m + 1)}

/-- Two lines that meet in a point; for `m = 0` the point is an ordinary double point, for `m > 0`
it is thickened. -/
abbrev node : Over (Spec (.of K)) := solutions K (nodeEquations m)

variable {K m} {T T' : Over (Spec (.of K))}

/-- The point of the node with given coordinates. -/
def nodePoint (a b : Γ(T.left, ⊤)) (h : a ^ (m + 1) * b = 0) (h' : a * b ^ (m + 1) = 0) :
    T ⟶ node K m :=
  solutions.mk ![a, b] (by
    rintro _ (rfl | rfl)
    · simpa using h
    · simpa using h')

theorem pow_mul_coord (f : T ⟶ node K m) :
    solutions.coord f 0 ^ (m + 1) * solutions.coord f 1 = 0 := by
  simpa using solutions.aeval_coord f (p := X 0 ^ (m + 1) * X 1) (Or.inl rfl)

theorem mul_pow_coord (f : T ⟶ node K m) :
    solutions.coord f 0 * solutions.coord f 1 ^ (m + 1) = 0 := by
  simpa using solutions.aeval_coord f (p := X 0 * X 1 ^ (m + 1)) (Or.inr rfl)

theorem node_ext {f g : T ⟶ node K m} (h : solutions.coord f 0 = solutions.coord g 0)
    (h' : solutions.coord f 1 = solutions.coord g 1) : f = g :=
  solutions.hom_ext fun i => by
    fin_cases i
    exacts [h, h']

variable (m) in
/-- The point of the node of a unit `t` and an idempotent `e`: on the first line it is `t`, on the
second `t⁻¹`. -/
def toNode (x : UnitIdempotent Γ(T.left, ⊤)) : T ⟶ node K m :=
  nodePoint (x.unit * (1 - x.idem)) (↑x.unit⁻¹ * x.idem)
    (by
      rw [pow_succ]
      linear_combination -(↑x.unit * (1 - x.idem)) ^ m * ↑x.unit * ↑x.unit⁻¹ * x.isIdem)
    (by
      rw [pow_succ]
      linear_combination -(↑x.unit⁻¹ * x.idem) ^ m * ↑x.unit * ↑x.unit⁻¹ * x.isIdem)

/-- With `a + b` a unit, the equations of a thickened node give `a b = 0`. -/
theorem mul_eq_zero_of_isUnit {A : Type u} [CommRing A] {a b : A} (hu : IsUnit (a + b))
    (h : a ^ (m + 1) * b = 0) (h' : a * b ^ (m + 1) = 0) : a * b = 0 := by
  obtain ⟨s, hs⟩ := sub_dvd_pow_sub_pow (a + b) b (m + 1)
  obtain ⟨v, hv⟩ := (hu.pow (m + 1)).exists_right_inv
  have h1 : a = a * (a * (s * v)) := by
    linear_combination (-a) * hv + a * v * hs + v * h'
  have h2 (k : ℕ) : a = a ^ (k + 1) * (s * v) ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      calc a = a * (a * (s * v)) := h1
        _ = (a ^ (k + 1) * (s * v) ^ k) * (a * (s * v)) := by rw [← ih]
        _ = a ^ (k + 1 + 1) * (s * v) ^ (k + 1) := by ring
  rw [h2 m]
  linear_combination (s * v) ^ m * h

theorem coord_toNode_zero (x : UnitIdempotent Γ(T.left, ⊤)) :
    solutions.coord (toNode (K := K) m x) 0 = x.unit * (1 - x.idem) :=
  solutions.coord_mk _ _ 0

theorem coord_toNode_one (x : UnitIdempotent Γ(T.left, ⊤)) :
    solutions.coord (toNode (K := K) m x) 1 = ↑x.unit⁻¹ * x.idem :=
  solutions.coord_mk _ _ 1

theorem comp_toNode (f : T' ⟶ T) (x : UnitIdempotent Γ(T.left, ⊤)) :
    f ≫ toNode (K := K) m x = toNode m (UnitIdempotent.map f.left.appTop.hom x) := by
  refine node_ext ?_ ?_
  · rw [solutions.coord_comp, coord_toNode_zero, coord_toNode_zero, map_mul, map_sub, map_one]
    rfl
  · rw [solutions.coord_comp, coord_toNode_one, coord_toNode_one, map_mul]
    rfl

/-- Different units and idempotents have different points. -/
theorem toNode_injective {x y : UnitIdempotent Γ(T.left, ⊤)}
    (h : toNode (K := K) m x = toNode m y) : x = y := by
  have h0 : (x.unit : Γ(T.left, ⊤)) * (1 - x.idem) = y.unit * (1 - y.idem) := by
    rw [← coord_toNode_zero (K := K) (m := m), h, coord_toNode_zero]
  have h1 : (↑x.unit⁻¹ : Γ(T.left, ⊤)) * x.idem = ↑y.unit⁻¹ * y.idem := by
    rw [← coord_toNode_one (K := K) (m := m), h, coord_toNode_one]
  have hx := x.unit.mul_inv
  have hy := y.unit.mul_inv
  have he : x.idem = y.idem := by
    have e1 : x.idem = x.idem * y.idem := by
      linear_combination -(x.idem * (1 - y.idem)) * hy - ↑y.unit⁻¹ * x.idem * h0 -
        ↑y.unit⁻¹ * x.unit * x.isIdem
    have e2 : y.idem = x.idem * y.idem := by
      linear_combination -(y.idem * (1 - x.idem)) * hx + ↑x.unit⁻¹ * y.idem * h0 -
        ↑x.unit⁻¹ * y.unit * y.isIdem
    exact e1.trans e2.symm
  refine UnitIdempotent.ext (Units.ext ?_) he
  rw [← he] at h0 h1
  linear_combination h0 - x.unit * y.unit * h1 + y.unit * x.idem * hx - x.unit * x.idem * hy

variable (K m) in
/-- The units and idempotents as the complement of the singular point of the node. -/
def inclusion : UnitIdempotent.scheme K ⟶ node K m :=
  toNode m (UnitIdempotent.pointsEquiv _ (𝟙 _))

theorem comp_inclusion (g : T ⟶ UnitIdempotent.scheme K) :
    g ≫ inclusion K m = toNode m (UnitIdempotent.pointsEquiv T g) := by
  rw [inclusion, comp_toNode, ← UnitIdempotent.pointsEquiv_comp, Category.comp_id]

/-- The unit and the idempotent of a point of the node where `a + b` is a unit. -/
theorem exists_toNode_eq (f : T ⟶ node K m)
    (hu : IsUnit (solutions.coord f 0 + solutions.coord f 1)) :
    ∃ x : UnitIdempotent Γ(T.left, ⊤), toNode m x = f := by
  have h := mul_eq_zero_of_isUnit hu (pow_mul_coord f) (mul_pow_coord f)
  obtain ⟨w, hw⟩ := hu
  have hv := w.mul_inv
  have he : solutions.coord f 1 * ↑w⁻¹ * (solutions.coord f 1 * ↑w⁻¹) =
      solutions.coord f 1 * ↑w⁻¹ := by
    linear_combination (-(↑w⁻¹ : Γ(T.left, ⊤)) ^ 2) * h + solutions.coord f 1 * ↑w⁻¹ * hv -
      (↑w⁻¹ : Γ(T.left, ⊤)) ^ 2 * solutions.coord f 1 * hw
  set e := solutions.coord f 1 * ↑w⁻¹ with e_def
  refine ⟨⟨.mkOfMulEqOne ((1 - e) * w + e * ↑w⁻¹) ((1 - e) * ↑w⁻¹ + e * w) ?_, e, he⟩,
    node_ext ?_ ?_⟩
  · linear_combination (1 - 2 * e + 2 * e ^ 2) * hv +
      (2 - (w : Γ(T.left, ⊤)) ^ 2 - (↑w⁻¹ : Γ(T.left, ⊤)) ^ 2) * he
  · rw [coord_toNode_zero]
    change ((1 - e) * w + e * ↑w⁻¹) * (1 - e) = _
    linear_combination (w - ↑w⁻¹) * he + hw - solutions.coord f 1 * hv -
      (w : Γ(T.left, ⊤)) * e_def
  · rw [coord_toNode_one]
    change ((1 - e) * ↑w⁻¹ + e * w) * e = _
    linear_combination (w - ↑w⁻¹) * he + solutions.coord f 1 * hv + (w : Γ(T.left, ⊤)) * e_def

variable (K m) in
/-- The sum of the coordinates, as a function on the node. -/
def coordSum : Γ((node K m).left, ⊤) :=
  solutions.coord (𝟙 (node K m)) 0 + solutions.coord (𝟙 (node K m)) 1

theorem appTop_coordSum (f : T ⟶ node K m) :
    f.left.appTop (coordSum K m) = solutions.coord f 0 + solutions.coord f 1 := by
  rw [coordSum, map_add]
  exact congrArg₂ (· + ·) ((solutions.coord_comp f (𝟙 _) 0).symm.trans (by rw [Category.comp_id]))
    ((solutions.coord_comp f (𝟙 _) 1).symm.trans (by rw [Category.comp_id]))

theorem isUnit_coord_toNode (x : UnitIdempotent Γ(T.left, ⊤)) :
    IsUnit (solutions.coord (toNode (K := K) m x) 0 + solutions.coord (toNode (K := K) m x) 1) := by
  rw [coord_toNode_zero, coord_toNode_one]
  refine .of_mul_eq_one (↑x.unit⁻¹ * (1 - x.idem) + x.unit * x.idem) ?_
  linear_combination (1 - 2 * x.idem + 2 * x.idem ^ 2) * x.unit.mul_inv +
    (2 - (x.unit : Γ(T.left, ⊤)) ^ 2 - (↑x.unit⁻¹ : Γ(T.left, ⊤)) ^ 2) * x.isIdem

variable (K m) in
/-- The complement of the singular point is open. -/
theorem isOpenImmersion_inclusion_and_range : IsOpenImmersion (inclusion K m).left ∧
    Set.range (inclusion K m).left = (node K m).left.basicOpen (coordSum K m) := by
  refine isOpenImmersion_of_isUnit (inclusion K m) (coordSum K m) ?_ fun T f hf => ?_
  · rw [appTop_coordSum]
    exact isUnit_coord_toNode _
  · rw [appTop_coordSum] at hf
    obtain ⟨x, hx⟩ := exists_toNode_eq f hf
    refine ⟨(UnitIdempotent.pointsEquiv T).symm x, ?_, fun g hg => ?_⟩
    · change _ ≫ _ = _
      rw [comp_inclusion, MulEquiv.apply_symm_apply, hx]
    · change _ ≫ _ = _ at hg
      rw [comp_inclusion, ← hx] at hg
      exact (MulEquiv.eq_symm_apply _).2 (toNode_injective hg)

instance : IsOpenImmersion (inclusion K m).left :=
  (isOpenImmersion_inclusion_and_range K m).1

/-- The element of order two that exchanges the components. -/
def swapElement (A : Type u) [CommRing A] : UnitIdempotent A := ⟨1, 1, mul_one 1⟩

theorem map_swapElement {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B) :
    UnitIdempotent.map f (swapElement A) = swapElement B :=
  UnitIdempotent.ext (map_one _) (map_one f)

theorem swapElement_mul_self (A : Type u) [CommRing A] : swapElement A * swapElement A = 1 :=
  UnitIdempotent.ext (mul_one 1) (by
    change (1 + 1 - 2 * 1 * 1 : A) = 0
    ring)

variable (K) in
/-- The exchange of the components. -/
def swap : UnitIdempotent.scheme K ⟶ UnitIdempotent.scheme K :=
  (UnitIdempotent.pointsEquiv _).symm (UnitIdempotent.pointsEquiv _ (𝟙 _) * swapElement _)

theorem pointsEquiv_comp_swap (g : T ⟶ UnitIdempotent.scheme K) :
    UnitIdempotent.pointsEquiv T (g ≫ swap K) = UnitIdempotent.pointsEquiv T g * swapElement _ := by
  rw [UnitIdempotent.pointsEquiv_comp, swap, MulEquiv.apply_symm_apply, map_mul, map_swapElement,
    ← UnitIdempotent.pointsEquiv_comp, Category.comp_id]

theorem swap_comp_swap : swap K ≫ swap K = 𝟙 _ := by
  refine (UnitIdempotent.pointsEquiv _).injective ?_
  rw [pointsEquiv_comp_swap, ← Category.id_comp (swap K), pointsEquiv_comp_swap, mul_assoc,
    swapElement_mul_self, mul_one]

instance : IsIso (swap K) := ⟨swap K, swap_comp_swap, swap_comp_swap⟩

instance : IsOpenImmersion (swap K ≫ inclusion K m).left :=
  have : IsIso (swap K).left := inferInstanceAs (IsIso ((Over.forget _).map (swap K)))
  inferInstanceAs (IsOpenImmersion ((swap K).left ≫ (inclusion K m).left))

theorem comp_swap_comp_inclusion (g : T ⟶ UnitIdempotent.scheme K) :
    g ≫ swap K ≫ inclusion K m = toNode m (UnitIdempotent.pointsEquiv T g * swapElement _) := by
  rw [← Category.assoc, comp_inclusion, pointsEquiv_comp_swap]

variable (K m) in
/-- **Two lines that meet in two points**: two copies of the node, glued along the complements of
their singular points. -/
def curve : Over (Spec (.of K)) :=
  TwoCharts.glue (inclusion K m) (swap K ≫ inclusion K m)

variable (K m) in
/-- The two charts of the curve. -/
def chart (b : Bool) : node K m ⟶ curve K m :=
  TwoCharts.chart (inclusion K m) (swap K ≫ inclusion K m) b

variable (K m) in
theorem isOverCover_chart : IsOverCover (chart K m) :=
  TwoCharts.isOverCover_chart _ _

instance (b : Bool) : IsOpenImmersion (chart K m b).left :=
  (isOverCover_chart K m).isOpenImmersion b

instance (b : Bool) : Mono (chart K m b) :=
  TwoCharts.mono_chart _ _ b

/-- The charts agree outside the singular points. -/
theorem toNode_comp_chart (x : UnitIdempotent Γ(T.left, ⊤)) (b : Bool) :
    toNode m x ≫ chart K m b = toNode m (x * swapElement _) ≫ chart K m !b := by
  have h (y : UnitIdempotent Γ(T.left, ⊤)) :
      toNode m y ≫ chart K m false = toNode m (y * swapElement _) ≫ chart K m true := by
    have h1 := comp_inclusion (m := m) ((UnitIdempotent.pointsEquiv T).symm y)
    have h2 := comp_swap_comp_inclusion (m := m) ((UnitIdempotent.pointsEquiv T).symm y)
    rw [MulEquiv.apply_symm_apply] at h1 h2
    rw [← h1, ← h2, Category.assoc, Category.assoc]
    exact congrArg (_ ≫ ·) (TwoCharts.condition (inclusion K m) (swap K ≫ inclusion K m))
  cases b
  · exact h x
  · have := h (x * swapElement _)
    rw [mul_assoc, swapElement_mul_self, mul_one] at this
    exact this.symm

/-- The charts meet outside the singular points. -/
theorem exists_of_comp_chart_eq {f g : T ⟶ node K m} {b : Bool}
    (h : f ≫ chart K m b = g ≫ chart K m !b) :
    ∃ x : UnitIdempotent Γ(T.left, ⊤), toNode m x = f ∧ toNode m (x * swapElement _) = g := by
  have h' {f g : T ⟶ node K m} (h : f ≫ chart K m false = g ≫ chart K m true) :
      ∃ x : UnitIdempotent Γ(T.left, ⊤), toNode m x = f ∧ toNode m (x * swapElement _) = g := by
    obtain ⟨w, rfl, rfl⟩ := TwoCharts.exists_of_chart_eq (inclusion K m) (swap K ≫ inclusion K m) h
    exact ⟨UnitIdempotent.pointsEquiv T w, (comp_inclusion w).symm,
      (comp_swap_comp_inclusion w).symm⟩
  cases b
  · exact h' h
  · obtain ⟨x, rfl, rfl⟩ := h' h.symm
    exact ⟨x * swapElement _, rfl, by rw [mul_assoc, swapElement_mul_self, mul_one]⟩

end ComplementaryLemmas.TwoGon
