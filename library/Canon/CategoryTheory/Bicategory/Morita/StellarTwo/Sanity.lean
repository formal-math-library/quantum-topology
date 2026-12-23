import Canon.CategoryTheory.Bicategory.Morita.StellarTwo
import Mathlib.Algebra.Ring.Rat
import Mathlib.Data.Matrix.Basic

open CategoryTheory Quiver GradedLinearQuiver AInfinityCategory

namespace StellarTwoSanity

section GNF

variable {F : Type} [Field F] {V : ℕ → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)]
  [∀ i, FiniteDimensional F (V i)]

/-- The notation `1 := ε(1_F)`: the unit map sends `1_F` to the unit element. -/
theorem unitMap_apply_one (A : GNFAlgebra F V) : A.unitMap 1 = A.one := by
  simp [GNFAlgebra.unitMap]

/-- `ε` is a left unit for `µ` (Definition 5.1 (2)): `µ(ε(c) ⊗ a) = c • a`. -/
theorem mul_unitMap (A : GNFAlgebra F V) (j : ℕ) (c : F) (a : V j) :
    A.mul 0 j j (Nat.zero_add j) (A.unitMap c ⊗ₜ a) = c • a := by
  simp only [GNFAlgebra.unitMap, LinearMap.toSpanSingleton_apply]
  rw [← TensorProduct.smul_tmul', map_smul, A.one_mul]

/-- `1 ∈ A₀ \ {0}` as soon as `A ≠ 0`: then `ε` is injective. -/
theorem unitMap_injective (A : GNFAlgebra F V) (j : ℕ) [Nontrivial (V j)] :
    Function.Injective A.unitMap := by
  have hone : A.one ≠ 0 := by
    intro h
    obtain ⟨a, ha⟩ := exists_ne (0 : V j)
    apply ha
    calc a = A.mul 0 j j (Nat.zero_add j) (A.one ⊗ₜ a) := (A.one_mul j a).symm
      _ = 0 := by rw [h, TensorProduct.zero_tmul, map_zero]
  intro c d hcd
  have h1 : c • A.one = d • A.one := by simpa [GNFAlgebra.unitMap] using hcd
  exact smul_left_injective F hone h1

variable (F) in
/-- The zero GNF*-algebra: every `Aᵢ = 0`. -/
def zeroGNF : GNFAlgebra F (fun _ => PUnit) where
  mul _ _ _ _ := 0
  comul _ _ _ _ := 0
  one := PUnit.unit
  counit := 0
  star _ := 0
  mul_assoc _ _ _ _ _ _ _ _ := Subsingleton.elim _ _
  one_mul _ _ := Subsingleton.elim _ _
  coassoc _ _ _ _ _ _ := Subsingleton.elim _ _
  counit_comul _ _ := Subsingleton.elim _ _
  frobenius _ _ _ _ _ _ _ := Subsingleton.elim _ _
  star_star _ _ := Subsingleton.elim _ _
  star_mul _ _ _ _ _ _ := Subsingleton.elim _ _
  comul_star _ _ _ _ _ := Subsingleton.elim _ _
  star_zero _ := Subsingleton.elim _ _
  star_one _ := Subsingleton.elim _ _

/-- Degenerate case: the zero GNF*-algebra satisfies Definition 5.1 and its unit is `0`, so the
source's `1 ≠ 0` needs `A ≠ 0`. -/
theorem zeroGNF_unitMap_one : (zeroGNF F).unitMap 1 = 0 := Subsingleton.elim _ _

end GNF

/-- The ground field `ℚ` placed in every degree as a GNF*-algebra: `µ(a ⊗ b) = ab`,
`δ(x) = 1 ⊗ x`, `τ = id`, `∗ = id`, unit `1`. Non-zero (`A₀ = ℚ`), unlike `zeroGNF`. -/
def ratGNF : GNFAlgebra ℚ (fun _ : ℕ => ℚ) where
  mul _ _ _ _ := (TensorProduct.lid ℚ ℚ).toLinearMap
  comul _ _ _ _ := (TensorProduct.lid ℚ ℚ).symm.toLinearMap
  one := 1
  counit := LinearMap.id
  star _ := LinearMap.id
  mul_assoc _ _ _ _ _ a b c := by simp [mul_assoc]
  one_mul _ a := by simp
  coassoc _ _ _ _ _ x := by simp
  counit_comul _ x := by simp
  frobenius _ _ _ _ _ a b := by
    apply (TensorProduct.lid ℚ ℚ).injective
    simp
  star_star _ _ := rfl
  star_mul _ _ _ _ a b := by simp [mul_comm]
  comul_star _ _ _ _ x := by
    apply (TensorProduct.lid ℚ ℚ).injective
    simp
  star_zero _ := rfl
  star_one _ := rfl

/-- The unit map of `ratGNF` at `3` (used by `exists_one_eq_one_unitMap_three`); it
sends `3` to `3 • 1 = 3`, not to the zero map's `0`.
Catalogue: qt-not-the-unit-element-1-of-a-gnf-algebra. -/
theorem unitMap_ratGNF : GNFAlgebra.unitMap ratGNF 3 = (3 : ℚ) := by
  show (3 : ℚ) • (1 : ℚ) = 3
  norm_num

/-- The grading of `ℚ` concentrated in degree `0`. -/
def ptDeg (n : ℤ) : Submodule ℚ ℚ := if n = 0 then ⊤ else ⊥

/-- One object, morphisms `ℚ` in degree `0`. -/
def pt : GradedLinearQuiver.{0, 0} ℚ where
  Obj := Unit
  Hom _ _ := ℚ
  addCommGroup _ _ := inferInstanceAs (AddCommGroup ℚ)
  module _ _ := inferInstanceAs (Module ℚ ℚ)
  homDeg _ _ := ptDeg
  isInternal _ _ := by
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    refine ⟨fun i => ?_, eq_top_iff.2 (le_iSup_of_le 0 (by simp [ptDeg]))⟩
    by_cases hi : i = 0
    · subst hi
      exact Disjoint.mono_right (iSup₂_le fun j hj => by simp [ptDeg, hj]) disjoint_bot_right
    · simp [ptDeg, hi]

/-- The object of `pt`. -/
def pstar : pt.Obj := ()
instance (X Y : pt.Obj) : AddCommGroup (pt.Hom X Y) := pt.addCommGroup X Y
instance (X Y : pt.Obj) : Module ℚ (pt.Hom X Y) := pt.module X Y
/-- A rational number as a morphism of `pt`. -/
def ptv {X Y : pt.Obj} (q : ℚ) : pt.Hom X Y := q
theorem ptv_one_mem {X Y : pt.Obj} : (ptv 1 : pt.Hom X Y) ∈ pt.homDeg X Y 0 := by
  show (1 : ℚ) ∈ ptDeg 0; simp [ptDeg]

/-- Value of an arrow of `pt`. -/
def val {X Y : pt.Obj} (e : X ⟶ Y) : ℚ := e.2.1

@[simp] theorem val_mk {X Y : pt.Obj} (n : ℤ) (a : ℚ) (h : a ∈ pt.homDeg X Y n) :
    val (⟨n, ⟨a, h⟩⟩ : X ⟶ Y) = a := rfl

/-- Values of a tuple of `pt`, first to last. -/
def vals {X : pt.Obj} : ∀ {Y : pt.Obj}, Path X Y → List ℚ
  | _, .nil => []
  | _, .cons p e => vals p ++ [val e]

/-- `[a, b] ↦ ab`, all other lists `↦ 0`. -/
def g2 : List ℚ → ℚ
  | [a, b] => a * b
  | _ => 0

theorem vals_comp {X Y : pt.Obj} (p : Path X Y) : ∀ {Z : pt.Obj} (q : Path Y Z),
    vals (p.comp q) = vals p ++ vals q
  | _, .nil => by simp [vals]
  | _, .cons q e => by simp [vals, vals_comp p q]

theorem length_vals {X : pt.Obj} : ∀ {Y : pt.Obj} (p : Path X Y), (vals p).length = p.length
  | _, .nil => rfl
  | _, .cons p e => by simp [vals, length_vals p]

theorem g2_of_length (l : List ℚ) (h : l.length ≠ 2) : g2 l = 0 := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> simp_all [g2]

theorem g2_add (l₁ l₂ : List ℚ) (x y : ℚ) :
    g2 (l₁ ++ (x + y) :: l₂) = g2 (l₁ ++ x :: l₂) + g2 (l₁ ++ y :: l₂) := by
  rcases l₁ with _ | ⟨a, _ | ⟨b, l₁⟩⟩ <;> rcases l₂ with _ | ⟨c, _ | ⟨d, l₂⟩⟩ <;>
    simp [g2, add_mul, mul_add]

theorem g2_smul (l₁ l₂ : List ℚ) (c x : ℚ) : g2 (l₁ ++ (c * x) :: l₂) = c * g2 (l₁ ++ x :: l₂) := by
  rcases l₁ with _ | ⟨a, _ | ⟨b, l₁⟩⟩ <;> rcases l₂ with _ | ⟨d, _ | ⟨e, l₂⟩⟩ <;>
    simp [g2] <;> ring

theorem val_eq_zero {X Y : pt.Obj} (e : X ⟶ Y) (h : e.1 ≠ 0) : val e = 0 := by
  have h2 : val e ∈ ptDeg e.1 := e.2.2
  rwa [ptDeg, if_neg h, Submodule.mem_bot] at h2

theorem mem_splits {Q : GradedLinearQuiver.{0, 0} ℚ} {X : Q.Obj} : ∀ {Y : Q.Obj} (t : Path X Y),
    ∀ a ∈ splits t, a.2.1.length + a.2.2.length = t.length
  | _, .nil => by simp [splits]
  | _, .cons t e => by
    intro a ha
    simp only [splits, List.mem_append, List.mem_map, List.mem_singleton] at ha
    rcases ha with ⟨b, hb, rfl⟩ | rfl
    · simp [← mem_splits t b hb, Nat.add_assoc]
    · simp

theorem mulμ_mem {X Y : pt.Obj} (p : Path X Y) :
    (g2 (vals p) : pt.Hom X Y) ∈ pt.homDeg X Y (pathDeg p + 2 - p.length) := by
  show g2 (vals p) ∈ ptDeg _
  by_cases h : pathDeg p + 2 - p.length = 0
  · rw [ptDeg, if_pos h]; exact Submodule.mem_top
  rw [ptDeg, if_neg h, Submodule.mem_bot]
  rcases p with _ | ⟨_ | ⟨_ | ⟨p, z⟩, a⟩, b⟩
  · rfl
  · rfl
  · simp only [pathDeg, Path.length_cons, Path.length_nil] at h
    show val a * val b = 0
    by_cases ha : a.1 = 0
    · rw [val_eq_zero b (by omega), mul_zero]
    · rw [val_eq_zero a ha, zero_mul]
  · exact g2_of_length _ (by simp [vals, length_vals])

theorem mulμ_relation {X Y : pt.Obj} (t : Path X Y) :
    insertionSum (M := ℚ) (fun q => ⟨_, g2 (vals q), mulμ_mem q⟩) (fun p => g2 (vals p)) t = 0 := by
  by_cases h3 : t.length = 3
  · rcases t with _ | ⟨_ | ⟨_ | ⟨_ | ⟨p, w⟩, ⟨n, x⟩⟩, y⟩, z⟩ <;> simp at h3
    by_cases hn : n = 0
    · subst hn
      simp [insertionSum, splits, pathDeg, vals, g2, mul_assoc]
    · have hx : val (⟨n, x⟩ : X ⟶ _) = 0 := val_eq_zero _ hn
      simp [insertionSum, splits, pathDeg, vals, g2, hx]
  · refine List.sum_eq_zero fun _ hx => ?_
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    refine List.sum_eq_zero fun _ hy => ?_
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy
    have la := mem_splits t a ha
    have lb := mem_splits a.2.2 b hb
    refine smul_eq_zero_of_right _ ?_
    simp only [vals_comp, vals, List.append_assoc, List.singleton_append]
    by_cases hq : b.2.1.length = 2
    · exact g2_of_length _ (by simp [length_vals]; omega)
    · have hx : g2 (vals b.2.1) = 0 := g2_of_length _ (by rwa [length_vals])
      simp only [val_mk, hx]
      simpa using g2_smul (vals a.2.1) (vals b.2.2) 0 0

/-- `ℚ` as an A∞-category: `μ² = multiplication`, `μ^d = 0` for `d ≠ 2`. -/
def mulA : AInfinityCategory pt where
  μ p := g2 (vals p)
  μ_mem := mulμ_mem
  μ_nil _ := rfl
  μ_add p f g s := by
    simp only [vals_comp, vals, List.append_assoc, List.singleton_append]
    exact g2_add _ _ _ _
  μ_smul p c f s := by
    simp only [vals_comp, vals, List.append_assoc, List.singleton_append]
    exact g2_smul _ _ _ _
  relation := mulμ_relation

section AInfinity

variable {k : Type} [CommRing k] {Q : GradedLinearQuiver.{0, 0} k}

/-- A strict unit is a cohomological unit (the library's c-unit of Nadler–Zaslow/Seidel). -/
theorem isStrictUnit_isCohomologicalUnit {A : AInfinityCategory Q} {X : Q.Obj}
    {e : Q.homDeg X X 0} (h : A.IsStrictUnit X e) : A.IsCohomologicalUnit X e := by
  obtain ⟨hl, hr, hv⟩ := h
  refine ⟨e.2, hv Path.nil Path.nil (by simp), fun W n => ⟨fun a _ => ?_, fun a _ => ?_⟩⟩
  · have h0 : (n.negOnePow : ℤ) • A.mu2 ⟨n, a⟩ ⟨0, e⟩ - (a : Q.Hom W X) = 0 := by
      rw [hl W n a, sub_self]
    convert Submodule.zero_mem (LinearMap.range (A.mu1 W X (n - 1))) using 1
  · have h0 : A.mu2 ⟨0, e⟩ ⟨n, a⟩ - (a : Q.Hom X W) = 0 := by
      rw [hr W n a, sub_self]
    convert Submodule.zero_mem (LinearMap.range (A.mu1 X W (n - 1))) using 1

/-- Strict units are unique: `e = μ²(e', e) = e'`. -/
theorem isStrictUnit_eq {A : AInfinityCategory Q} {X : Q.Obj} {e e' : Q.homDeg X X 0}
    (h : A.IsStrictUnit X e) (h' : A.IsStrictUnit X e') : e = e' := by
  have h1 := h.1 X 0 e'
  have h2 := h'.2.1 X 0 e
  rw [Int.negOnePow_zero, Units.val_one, one_smul] at h1
  exact Subtype.ext (h2.symm.trans h1)

/-- A unital A∞-category is c-unital. -/
theorem UnitalAInfinityCategory.isCUnital (A : UnitalAInfinityCategory Q) :
    A.toAInfinityCategory.IsCUnital :=
  fun X => ⟨_, isStrictUnit_isCohomologicalUnit (A.isStrictUnit X)⟩

/-- The unit of a unital A∞-category is its only strict unit. -/
theorem UnitalAInfinityCategory.unit_eq (A : UnitalAInfinityCategory Q) (X : Q.Obj)
    (e : Q.homDeg X X 0) (he : A.IsStrictUnit X e) : e = A.unit X :=
  isStrictUnit_eq he (A.isStrictUnit X)

end AInfinity

/-- `1 ∈ ℚ = hom⁰(∗, ∗)`. -/
def oneQ : pt.homDeg pstar pstar 0 := ⟨ptv 1, ptv_one_mem⟩

/-- `1` is a strict unit of `ℚ` with `μ² = multiplication`. -/
theorem one_isStrictUnit : mulA.IsStrictUnit pstar oneQ := by
  refine ⟨fun W n a => ?_, fun W n a => ?_, fun p s hps => ?_⟩
  · show (n.negOnePow : ℤ) • (val (⟨n, a⟩ : W ⟶ pstar) * 1) = a.1
    by_cases hn : n = 0
    · subst hn
      rw [Int.negOnePow_zero, Units.val_one, one_smul, mul_one]
      rfl
    · have ha : val (⟨n, a⟩ : W ⟶ pstar) = 0 := val_eq_zero _ hn
      rw [ha, zero_mul, smul_zero]
      exact ha.symm
  · show 1 * val (⟨n, a⟩ : pstar ⟶ W) = a.1
    exact one_mul _
  · show g2 (vals ((p.cons _).comp s)) = 0
    exact g2_of_length _ (by simp [vals_comp, vals, length_vals]; omega)

/-- Non-instance: `0` is not a strict unit of `ℚ`. -/
theorem zero_not_isStrictUnit : ¬ mulA.IsStrictUnit pstar 0 := by
  intro h
  have h1 := h.2.1 pstar 0 oneQ
  have h2 : (0 : ℚ) * 1 = 1 := h1
  simp at h2

/-- `ℚ` as a unital A∞-category, with unit `1`. -/
def ratUnital : UnitalAInfinityCategory pt where
  toAInfinityCategory := mulA
  unit _ := oneQ
  isStrictUnit _ := one_isStrictUnit

/-- `ℚ` carries a unital A∞-structure whose unit is `1`. -/
theorem ratUnital_unit : ∃ A : UnitalAInfinityCategory pt, (A.unit pstar).1 = ptv 1 :=
  ⟨ratUnital, rfl⟩

namespace MatModel

section Alg

variable (R : Type) [Ring R] [Algebra ℚ R]

/-- `[a, b] ↦ ab`, all other lists `↦ 0`. -/
def m2 : List R → R
  | [a, b] => a * b
  | _ => 0

variable {R}

omit [Algebra ℚ R] in
theorem m2_of_length (l : List R) (h : l.length ≠ 2) : m2 R l = 0 := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> simp_all [m2]

omit [Algebra ℚ R] in
theorem m2_add (l₁ l₂ : List R) (x y : R) :
    m2 R (l₁ ++ (x + y) :: l₂) = m2 R (l₁ ++ x :: l₂) + m2 R (l₁ ++ y :: l₂) := by
  rcases l₁ with _ | ⟨a, _ | ⟨b, l₁⟩⟩ <;> rcases l₂ with _ | ⟨c, _ | ⟨d, l₂⟩⟩ <;>
    simp [m2, add_mul, mul_add]

theorem m2_smul (l₁ l₂ : List R) (c : ℚ) (x : R) :
    m2 R (l₁ ++ (c • x) :: l₂) = c • m2 R (l₁ ++ x :: l₂) := by
  rcases l₁ with _ | ⟨a, _ | ⟨b, l₁⟩⟩ <;> rcases l₂ with _ | ⟨d, _ | ⟨e, l₂⟩⟩ <;>
    simp [m2]

variable (R)

/-- The grading of `R` concentrated in degree `0`. -/
def algDeg (n : ℤ) : Submodule ℚ R := if n = 0 then ⊤ else ⊥

/-- One object, morphisms `R` in degree `0`. -/
def algQuiver : GradedLinearQuiver.{0, 0} ℚ where
  Obj := Unit
  Hom _ _ := R
  addCommGroup _ _ := inferInstanceAs (AddCommGroup R)
  module _ _ := inferInstanceAs (Module ℚ R)
  homDeg _ _ := algDeg R
  isInternal _ _ := by
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    refine ⟨fun i => ?_, eq_top_iff.2 (le_iSup_of_le 0 (by simp [algDeg]))⟩
    by_cases hi : i = 0
    · subst hi
      exact Disjoint.mono_right (iSup₂_le fun j hj => by simp [algDeg, hj]) disjoint_bot_right
    · simp [algDeg, hi]

variable {R}

/-- Value of an arrow of `algQuiver R`. -/
def aval {X Y : (algQuiver R).Obj} (e : X ⟶ Y) : R := e.2.1

@[simp] theorem aval_mk {X Y : (algQuiver R).Obj} (n : ℤ) (a : R)
    (h : a ∈ (algQuiver R).homDeg X Y n) : aval (⟨n, ⟨a, h⟩⟩ : X ⟶ Y) = a := rfl

/-- Values of a tuple of `algQuiver R`, first to last. -/
def avals {X : (algQuiver R).Obj} : ∀ {Y : (algQuiver R).Obj}, Path X Y → List R
  | _, .nil => []
  | _, .cons p e => avals p ++ [aval e]

theorem avals_comp {X Y : (algQuiver R).Obj} (p : Path X Y) :
    ∀ {Z : (algQuiver R).Obj} (q : Path Y Z), avals (p.comp q) = avals p ++ avals q
  | _, .nil => by simp [avals]
  | _, .cons q e => by simp [avals, avals_comp p q]

theorem length_avals {X : (algQuiver R).Obj} :
    ∀ {Y : (algQuiver R).Obj} (p : Path X Y), (avals p).length = p.length
  | _, .nil => rfl
  | _, .cons p e => by simp [avals, length_avals p]

theorem aval_eq_zero {X Y : (algQuiver R).Obj} (e : X ⟶ Y) (h : e.1 ≠ 0) : aval e = 0 := by
  have h2 : aval e ∈ algDeg R e.1 := e.2.2
  rwa [algDeg, if_neg h, Submodule.mem_bot] at h2

theorem algμ_mem {X Y : (algQuiver R).Obj} (p : Path X Y) :
    (m2 R (avals p) : (algQuiver R).Hom X Y) ∈
      (algQuiver R).homDeg X Y (pathDeg p + 2 - p.length) := by
  show m2 R (avals p) ∈ algDeg R _
  by_cases h : pathDeg p + 2 - p.length = 0
  · rw [algDeg, if_pos h]; exact Submodule.mem_top
  rw [algDeg, if_neg h, Submodule.mem_bot]
  rcases p with _ | ⟨_ | ⟨_ | ⟨p, z⟩, a⟩, b⟩
  · rfl
  · rfl
  · simp only [pathDeg, Path.length_cons, Path.length_nil] at h
    show aval a * aval b = 0
    by_cases ha : a.1 = 0
    · rw [aval_eq_zero b (by omega), mul_zero]
    · rw [aval_eq_zero a ha, zero_mul]
  · exact m2_of_length _ (by simp [avals, length_avals])

theorem algμ_relation {X Y : (algQuiver R).Obj} (t : Path X Y) :
    insertionSum (M := R) (fun q => ⟨_, m2 R (avals q), algμ_mem q⟩)
      (fun p => m2 R (avals p)) t = 0 := by
  by_cases h3 : t.length = 3
  · rcases t with _ | ⟨_ | ⟨_ | ⟨_ | ⟨p, w⟩, ⟨n, x⟩⟩, y⟩, z⟩ <;> simp at h3
    by_cases hn : n = 0
    · subst hn
      simp [insertionSum, splits, pathDeg, avals, m2, mul_assoc]
    · have hx : aval (⟨n, x⟩ : X ⟶ _) = 0 := aval_eq_zero _ hn
      simp [insertionSum, splits, pathDeg, avals, m2, hx]
  · refine List.sum_eq_zero fun _ hx => ?_
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    refine List.sum_eq_zero fun _ hy => ?_
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy
    have la := mem_splits t a ha
    have lb := mem_splits a.2.2 b hb
    refine smul_eq_zero_of_right _ ?_
    simp only [avals_comp, avals, List.append_assoc, List.singleton_append]
    by_cases hq : b.2.1.length = 2
    · exact m2_of_length _ (by simp [length_avals]; omega)
    · have hx : m2 R (avals b.2.1) = 0 := m2_of_length _ (by rwa [length_avals])
      simp only [aval_mk, hx]
      simpa using m2_smul (avals a.2.1) (avals b.2.2) 0 0

variable (R) in
/-- `R` as an A∞-category: `μ² = multiplication`, `μ^d = 0` for `d ≠ 2`. -/
def algA : AInfinityCategory (algQuiver R) where
  μ p := m2 R (avals p)
  μ_mem := algμ_mem
  μ_nil _ := rfl
  μ_add p f g s := by
    simp only [avals_comp, avals, List.append_assoc, List.singleton_append]
    exact m2_add (R := R) _ _ _ _
  μ_smul p c f s := by
    simp only [avals_comp, avals, List.append_assoc, List.singleton_append]
    exact m2_smul (R := R) _ _ _ _
  relation := algμ_relation

variable (R) in
/-- `1 ∈ R = hom⁰(∗, ∗)`. -/
def algOne (X : (algQuiver R).Obj) : (algQuiver R).homDeg X X 0 :=
  ⟨(1 : R), show (1 : R) ∈ algDeg R 0 by simp [algDeg]⟩

theorem algOne_isStrictUnit (X : (algQuiver R).Obj) : (algA R).IsStrictUnit X (algOne R X) := by
  refine ⟨fun W n a => ?_, fun W n a => ?_, fun p s hps => ?_⟩
  · show (n.negOnePow : ℤ) • (aval (⟨n, a⟩ : W ⟶ X) * (1 : R)) = (a.1 : R)
    by_cases hn : n = 0
    · subst hn
      rw [Int.negOnePow_zero, Units.val_one, one_smul, mul_one]
      rfl
    · have ha : aval (⟨n, a⟩ : W ⟶ X) = 0 := aval_eq_zero _ hn
      rw [ha, zero_mul, smul_zero]
      exact ha.symm
  · show (1 : R) * aval (⟨n, a⟩ : X ⟶ W) = (a.1 : R)
    exact one_mul _
  · show m2 R (avals ((p.cons _).comp s)) = 0
    exact m2_of_length _ (by simp [avals_comp, avals, length_avals]; omega)

variable (R) in
/-- An associative `ℚ`-algebra `R` in degree `0` as a unital A∞-category, with unit `1`. -/
def algUnital : UnitalAInfinityCategory (algQuiver R) where
  toAInfinityCategory := algA R
  unit := algOne R
  isStrictUnit := algOne_isStrictUnit

end Alg

/-- The matrix algebra `M₂(ℚ)` (noncommutative: `E₁₂ E₂₁ ≠ E₂₁ E₁₂`), placed in degree `0`, as a
unital A∞-category: one object, `hom = M₂(ℚ)`, `μ²` the matrix product, `μ^d = 0` for `d ≠ 2`,
unit the identity matrix.
Catalogue: qt-def-unital-a-category. -/
def matUnital_prepWitness : UnitalAInfinityCategory (algQuiver (Matrix (Fin 2) (Fin 2) ℚ)) :=
  algUnital (Matrix (Fin 2) (Fin 2) ℚ)

/-- The unit of `matUnital_prepWitness` is the identity matrix.
Catalogue: qt-def-unital-a-category. -/
theorem matUnital_prepWitness_unit :
    @Eq (Matrix (Fin 2) (Fin 2) ℚ) (matUnital_prepWitness.unit ()).1 1 :=
  rfl

end MatModel

end StellarTwoSanity

namespace StellarTwoSanity

/-- Some GNF*-algebra on `ℚ` in every degree has unit `1` and `ε(3) = 3 • 1 = 3` (witness
`ratGNF`).
Catalogue: qt-not-the-unit-element-1-of-a-gnf-algebra. -/
theorem exists_one_eq_one_unitMap_three :
    ∃ A : GNFAlgebra ℚ (fun _ : ℕ => ℚ), A.one = (1 : ℚ) ∧ A.unitMap 3 = (3 : ℚ) :=
  ⟨ratGNF, rfl, unitMap_ratGNF⟩

/-- Degenerate case: if the unit `1_X` of a unital A∞-category over `ℚ` is `0`, then every
homogeneous endomorphism of `X` is `0` (`a = μ²(1_X, a) = μ²(0, a) = 0`).
Catalogue: qt-def-unital-a-category. -/
theorem unit_eq_zero_homDeg_eq_zero :
    ∀ (Q : GradedLinearQuiver.{0, 0} ℚ) (A : UnitalAInfinityCategory Q) (X : Q.Obj),
      (A.unit X : Q.Hom X X) = 0 → ∀ (n : ℤ) (a : Q.homDeg X X n), (a : Q.Hom X X) = 0 := by
  intro Q A X h n a
  have h2 := (A.isStrictUnit X).2.1 X n a
  rw [show A.unit X = 0 from Subtype.ext h] at h2
  have h3 := A.μ_smul Path.nil (0 : ℚ) (0 : Q.homDeg X X 0) (Path.nil.cons ⟨n, a⟩)
  rw [smul_zero, zero_smul] at h3
  exact h2.symm.trans h3

namespace DualModel

/-- The grading of `ℚ[ε] = ℚ × ℚ`: `x` in degree `0`, `y` in degree `1`. -/
def dDeg (n : ℤ) : Submodule ℚ (ℚ × ℚ) :=
  if n = 0 then LinearMap.range (LinearMap.inl ℚ ℚ ℚ)
  else if n = 1 then LinearMap.range (LinearMap.inr ℚ ℚ ℚ) else ⊥

theorem mem_dDeg (n : ℤ) (v : ℚ × ℚ) :
    v ∈ dDeg n ↔ (n = 0 ∧ v.2 = 0) ∨ (n = 1 ∧ v.1 = 0) ∨ v = 0 := by
  by_cases h0 : n = 0
  · subst h0; simp [dDeg, LinearMap.range_inl, Prod.ext_iff]
  · by_cases h1 : n = 1
    · subst h1; simp [dDeg, LinearMap.range_inr, Prod.ext_iff]; tauto
    · simp [dDeg, h0, h1]

/-- One object, morphisms `ℚ[ε]`. -/
def dual : GradedLinearQuiver.{0, 0} ℚ where
  Obj := Unit
  Hom _ _ := ℚ × ℚ
  addCommGroup _ _ := inferInstanceAs (AddCommGroup (ℚ × ℚ))
  module _ _ := inferInstanceAs (Module ℚ (ℚ × ℚ))
  homDeg _ _ := dDeg
  isInternal _ _ := by
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    refine ⟨fun i => ?_, eq_top_iff.2 ?_⟩
    · by_cases h0 : i = 0
      · subst h0
        refine Disjoint.mono_right (iSup₂_le fun j hj => ?_) LinearMap.disjoint_inl_inr
        by_cases h1 : j = 1
        · subst h1; simp [dDeg]
        · simp [dDeg, hj, h1]
      · by_cases h1 : i = 1
        · subst h1
          refine Disjoint.mono_right (iSup₂_le fun j hj => ?_) LinearMap.disjoint_inl_inr.symm
          by_cases h0 : j = 0
          · subst h0; simp [dDeg]
          · simp [dDeg, hj, h0]
        · simp [dDeg, h0, h1]
    · rw [← LinearMap.sup_range_inl_inr]
      exact sup_le (le_iSup_of_le 0 (by simp [dDeg])) (le_iSup_of_le 1 (by simp [dDeg]))

/-- The product of `ℚ[ε]`: `(x + yε)(x' + y'ε) = xx' + (xy' + yx')ε`. -/
def dmul (a b : ℚ × ℚ) : ℚ × ℚ := (a.1 * b.1, a.1 * b.2 + a.2 * b.1)

/-- Degrees and values of a tuple of `dual`, first to last. -/
def dvals {X : dual.Obj} : ∀ {Y : dual.Obj}, Path X Y → List (ℤ × (ℚ × ℚ))
  | _, .nil => []
  | _, .cons p e => dvals p ++ [(e.1, @id (ℚ × ℚ) e.2.1)]

/-- `[(n, a), (m, b)] ↦ (-1)^n a b`, all other lists `↦ 0`. -/
def dg : List (ℤ × (ℚ × ℚ)) → ℚ × ℚ
  | [a, b] => (a.1.negOnePow : ℤ) • dmul a.2 b.2
  | _ => 0

theorem dvals_comp {X Y : dual.Obj} (p : Path X Y) : ∀ {Z : dual.Obj} (q : Path Y Z),
    dvals (p.comp q) = dvals p ++ dvals q
  | _, .nil => by simp [dvals]
  | _, .cons q e => by simp [dvals, dvals_comp p q]

theorem length_dvals {X : dual.Obj} : ∀ {Y : dual.Obj} (p : Path X Y),
    (dvals p).length = p.length
  | _, .nil => rfl
  | _, .cons p e => by simp [dvals, length_dvals p]

theorem dg_of_length (l : List (ℤ × (ℚ × ℚ))) (h : l.length ≠ 2) : dg l = 0 := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> simp_all [dg]

theorem dg_add (l₁ l₂ : List (ℤ × (ℚ × ℚ))) (n : ℤ) (x y : ℚ × ℚ) :
    dg (l₁ ++ (n, x + y) :: l₂) = dg (l₁ ++ (n, x) :: l₂) + dg (l₁ ++ (n, y) :: l₂) := by
  rcases l₁ with _ | ⟨a, _ | ⟨b, l₁⟩⟩ <;> rcases l₂ with _ | ⟨c, _ | ⟨d, l₂⟩⟩ <;>
    simp only [dg, List.nil_append, List.cons_append, add_zero] <;>
    · ext <;> simp [dmul] <;> ring

theorem dg_smul (l₁ l₂ : List (ℤ × (ℚ × ℚ))) (n : ℤ) (c : ℚ) (x : ℚ × ℚ) :
    dg (l₁ ++ (n, c • x) :: l₂) = c • dg (l₁ ++ (n, x) :: l₂) := by
  rcases l₁ with _ | ⟨a, _ | ⟨b, l₁⟩⟩ <;> rcases l₂ with _ | ⟨d, _ | ⟨e, l₂⟩⟩ <;>
    simp only [dg, List.nil_append, List.cons_append, smul_zero] <;>
    · ext <;> simp [dmul] <;> ring

theorem dμ_mem {X Y : dual.Obj} (p : Path X Y) :
    (dg (dvals p) : dual.Hom X Y) ∈ dual.homDeg X Y (pathDeg p + 2 - p.length) := by
  show dg (dvals p) ∈ dDeg _
  rcases p with _ | ⟨_ | ⟨_ | ⟨p, z⟩, ⟨n, a, ha⟩⟩, ⟨m, b, hb⟩⟩
  · exact (dDeg _).zero_mem
  · exact (dDeg _).zero_mem
  · have ha' := (mem_dDeg n a).1 ha
    have hb' := (mem_dDeg m b).1 hb
    refine (mem_dDeg _ _).2 ?_
    simp only [dvals, dg, pathDeg, Path.length_cons, Path.length_nil, List.nil_append,
      List.cons_append, id]
    rcases ha' with ⟨rfl, ha'⟩ | ⟨rfl, ha'⟩ | ha' <;>
      rcases hb' with ⟨rfl, hb'⟩ | ⟨rfl, hb'⟩ | hb' <;>
      simp [dmul, ha', hb', Prod.ext_iff]
  · rw [dg_of_length _ (by simp [length_dvals])]
    exact (dDeg _).zero_mem

theorem dμ_relation {X Y : dual.Obj} (t : Path X Y) :
    insertionSum (M := ℚ × ℚ) (fun q => ⟨_, dg (dvals q), dμ_mem q⟩) (fun p => dg (dvals p))
      t = 0 := by
  by_cases h3 : t.length = 3
  · rcases t with _ | ⟨_ | ⟨_ | ⟨_ | ⟨p, w⟩, ⟨n, x⟩⟩, ⟨m, y⟩⟩, ⟨l, z⟩⟩ <;> simp at h3
    simp only [insertionSum, splits, pathDeg, dvals, dg, List.map, List.sum_cons, List.sum_nil,
      List.cons_append, List.nil_append, Path.length_cons, Path.length_nil, Path.comp_nil,
      Path.comp_cons, id, smul_zero, add_zero, zero_add]
    have hk : ∀ k : ℤ, k + 2 - ((1 + 1 : ℕ) : ℤ) = k := fun k => by push_cast; ring
    simp only [hk, Nat.cast_one, Nat.cast_zero, sub_zero, Int.negOnePow_add, Int.negOnePow_sub,
      Int.negOnePow_one, Int.negOnePow_zero]
    rcases Int.units_eq_one_or n.negOnePow with h | h <;>
      rcases Int.units_eq_one_or m.negOnePow with h' | h' <;>
      · rw [h, h']
        ext <;> simp [dmul] <;> ring
  · refine List.sum_eq_zero fun _ hx => ?_
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    refine List.sum_eq_zero fun _ hy => ?_
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy
    have la := mem_splits t a ha
    have lb := mem_splits a.2.2 b hb
    refine smul_eq_zero_of_right _ ?_
    simp only [dvals_comp, dvals, List.append_assoc, List.singleton_append]
    by_cases hq : b.2.1.length = 2
    · exact dg_of_length _ (by simp [length_dvals]; omega)
    · have hx : dg (dvals b.2.1) = 0 := dg_of_length _ (by rwa [length_dvals])
      simp only [id, hx]
      simpa using dg_smul (dvals a.2.1) (dvals b.2.2) _ 0 0

/-- `ℚ[ε]` as an A∞-category: `μ²(a, b) = (-1)^{|a|} a b`, `μ^d = 0` for `d ≠ 2`. -/
def dualA : AInfinityCategory dual where
  μ p := dg (dvals p)
  μ_mem := dμ_mem
  μ_nil _ := rfl
  μ_add p f g s := by
    simp only [dvals_comp, dvals, List.append_assoc, List.singleton_append, id,
      Submodule.coe_add]
    exact dg_add _ _ _ _ _
  μ_smul p c f s := by
    simp only [dvals_comp, dvals, List.append_assoc, List.singleton_append, id,
      Submodule.coe_smul]
    exact dg_smul _ _ _ _ _
  relation := dμ_relation

/-- `1 ∈ ℚ[ε] = hom⁰(∗, ∗)`. -/
def dOne (X : dual.Obj) : dual.homDeg X X 0 :=
  ⟨((1 : ℚ), (0 : ℚ)), (mem_dDeg 0 _).2 (Or.inl ⟨rfl, rfl⟩)⟩

theorem dOne_isStrictUnit (X : dual.Obj) : dualA.IsStrictUnit X (dOne X) := by
  refine ⟨fun W n a => ?_, fun W n a => ?_, fun p s hps => ?_⟩
  · show (n.negOnePow : ℤ) • ((n.negOnePow : ℤ) • dmul (a.1 : ℚ × ℚ) ((1 : ℚ), (0 : ℚ))) =
      (a.1 : ℚ × ℚ)
    rw [smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]
    simp [dmul]; rfl
  · show ((0 : ℤ).negOnePow : ℤ) • dmul ((1 : ℚ), (0 : ℚ)) (a.1 : ℚ × ℚ) = (a.1 : ℚ × ℚ)
    simp [dmul]; rfl
  · show dg (dvals ((p.cons _).comp s)) = 0
    exact dg_of_length _ (by simp [dvals_comp, dvals, length_dvals]; omega)

/-- `ℚ[ε]` as a unital A∞-category, with unit `1`. -/
def dualUnital : UnitalAInfinityCategory dual where
  toAInfinityCategory := dualA
  unit := dOne
  isStrictUnit := dOne_isStrictUnit

end DualModel

/-- Some unital A∞-category over `ℚ` has a non-zero closed endomorphism of degree `1`
(witness: `ε ∈ ℚ[ε]`, `DualModel.dualUnital`). Its unit satisfies Seidel's signed law
`(-1)^{|ε|} μ²(ε, 1) = ε`, i.e. `μ²(ε, 1) = -ε`. The closedness conjunct holds trivially for
this witness (`μ¹ = 0`).
Catalogue: qt-def-unital-a-category. -/
theorem exists_unital_closed_deg_one_ne_zero :
    ∃ (Q : GradedLinearQuiver.{0, 0} ℚ) (A : UnitalAInfinityCategory Q) (X : Q.Obj)
      (a : Q.homDeg X X 1), A.mu1 X X 1 a = 0 ∧ (a : Q.Hom X X) ≠ 0 :=
  ⟨DualModel.dual, DualModel.dualUnital, (),
    ⟨((0 : ℚ), (1 : ℚ)), (DualModel.mem_dDeg 1 _).2 (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩, rfl,
    fun h => one_ne_zero (congrArg Prod.snd h : (1 : ℚ) = 0)⟩

end StellarTwoSanity
