import Canon.AlgebraicTopology.CochainCup
import Canon.Lemmas.AlgebraicTopology.CochainCup
import Canon.Lemmas.ComplementaryLemmas.SingularCup
import Canon.Lemmas.SingularCohomology.Simplex
import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the cup product of cochains

The cup product `AlgebraicTopology.cochainCup` is computed on the standard simplices, where a
simplex is a weakly increasing sequence of vertices, on simplices of low dimension of an
arbitrary simplicial set, where the front and back faces are iterated faces `δ`, and on singular
simplices of the real line.  Then come its properties: the unit, associativity, naturality, the
Leibniz rule, and its consequences for singular cocycles and coboundaries; and two examples
showing that the product of cochains is neither commutative nor graded commutative.
-/

namespace AlgebraicTopology.CochainCupSanity

universe u v v' v'' w

open CategoryTheory Simplicial Opposite

variable {R : Type w} [CommRing R]
  {A : Type v} [AddCommGroup A] [Module R A]
  {B : Type v'} [AddCommGroup B] [Module R B]
  {C : Type v''} [AddCommGroup C] [Module R C]

section StandardSimplex

/-- On the standard simplex `Δ[n]`, where a `d`-simplex is a weakly increasing sequence of
`d + 1` vertices, the cup product of a `p`-cochain and a `q`-cochain evaluates the first on the
first `p + 1` vertices and the second on the last `q + 1` vertices of a `(p + q)`-simplex. -/
theorem apply_stdSimplex (m : A →ₗ[R] B →ₗ[R] C) (p q n : ℕ)
    (φ : (Δ[n] : SSet.{u}) _⦋p⦌ → A) (ψ : (Δ[n] : SSet.{u}) _⦋q⦌ → B)
    (s : (Δ[n] : SSet.{u}) _⦋p + q⦌) :
    cochainCup m p q φ ψ s =
      m (φ (SSet.stdSimplex.objMk
          ⟨fun i => s (Fin.castLE (Nat.succ_le_succ (Nat.le_add_right p q)) i), fun _ _ h =>
            SSet.stdSimplex.monotone_apply s ((Fin.strictMono_castLE _).monotone h)⟩))
        (ψ (SSet.stdSimplex.objMk
          ⟨fun i => s (Fin.natAdd p i), fun _ _ h =>
            SSet.stdSimplex.monotone_apply s ((Fin.strictMono_natAdd _).monotone h)⟩)) := by
  have h1 : (Δ[n] : SSet.{u}).map (frontFace p (p + q)).op s = SSet.stdSimplex.objMk
      ⟨fun i => s (Fin.castLE (Nat.succ_le_succ (Nat.le_add_right p q)) i), fun _ _ h =>
        SSet.stdSimplex.monotone_apply s ((Fin.strictMono_castLE _).monotone h)⟩ := by
    refine SSet.stdSimplex.ext _ _ fun i => ?_
    show s _ = s _
    congr 1
    ext
    show min i.val (p + q) = i.val
    have := i.isLt
    omega
  have h2 : (Δ[n] : SSet.{u}).map (backFace q (p + q)).op s = SSet.stdSimplex.objMk
      ⟨fun i => s (Fin.natAdd p i), fun _ _ h =>
        SSet.stdSimplex.monotone_apply s ((Fin.strictMono_natAdd _).monotone h)⟩ := by
    refine SSet.stdSimplex.ext _ _ fun i => ?_
    show s _ = s _
    congr 1
    ext
    show p + q - (q - i.val) = p + i.val
    have := i.isLt
    omega
  show m (φ _) (ψ _) = _
  rw [h1, h2]

/-- On a triangle with vertices `a ≤ b ≤ c` of `Δ[n]`, the cup product of two `1`-cochains is
the first on the edge from `a` to `b` times the second on the edge from `b` to `c`. -/
theorem apply_triangle (m : A →ₗ[R] B →ₗ[R] C) (n : ℕ)
    (φ : (Δ[n] : SSet.{u}) _⦋1⦌ → A) (ψ : (Δ[n] : SSet.{u}) _⦋1⦌ → B)
    (a b c : Fin (n + 1)) (hab : a ≤ b) (hbc : b ≤ c) :
    cochainCup m 1 1 φ ψ (SSet.stdSimplex.triangle a b c hab hbc) =
      m (φ (SSet.stdSimplex.edge n a b hab)) (ψ (SSet.stdSimplex.edge n b c hbc)) := by
  rw [apply_stdSimplex]
  congr 2
  · congr 1
    refine SSet.stdSimplex.ext _ _ fun i => ?_
    fin_cases i <;> rfl
  · refine SSet.stdSimplex.ext _ _ fun i => ?_
    fin_cases i <;> rfl

/-- A computed value.  On `Δ[2]` take the integral `1`-cochain sending an edge to the number of
its end vertex, and the constant `1`-cochain `1`.  On the triangle `[0, 1, 2]` their product is
`1`: the end vertex of the first edge `[0, 1]`. -/
theorem endVertex_cup_one :
    cochainCup (LinearMap.mul ℤ ℤ) 1 1 (fun e : (Δ[2] : SSet.{0}) _⦋1⦌ => (((e 1 : Fin 3) : ℕ) : ℤ))
      (fun _ => 1) (SSet.stdSimplex.triangle (n := 2) 0 1 2 (by decide) (by decide)) = 1 := by
  rw [apply_triangle]
  rfl

/-- A computed value.  In the other order the product of the two cochains on the triangle
`[0, 1, 2]` is `2`: the end vertex of the last edge `[1, 2]`. -/
theorem one_cup_endVertex :
    cochainCup (LinearMap.mul ℤ ℤ) 1 1 (fun _ => 1)
      (fun e : (Δ[2] : SSet.{0}) _⦋1⦌ => (((e 1 : Fin 3) : ℕ) : ℤ))
      (SSet.stdSimplex.triangle (n := 2) 0 1 2 (by decide) (by decide)) = 2 := by
  rw [apply_triangle]
  rfl

/-- The cup product of cochains is not commutative, even for a commutative ring of
coefficients. -/
theorem not_commutative :
    cochainCup (LinearMap.mul ℤ ℤ) 1 1 (fun e : (Δ[2] : SSet.{0}) _⦋1⦌ => (((e 1 : Fin 3) : ℕ) : ℤ))
        (fun _ => 1) ≠
      cochainCup (LinearMap.mul ℤ ℤ) 1 1 (fun _ => 1)
        (fun e : (Δ[2] : SSet.{0}) _⦋1⦌ => (((e 1 : Fin 3) : ℕ) : ℤ)) := by
  intro h
  have h' := congrFun h (SSet.stdSimplex.triangle (n := 2) 0 1 2 (by decide) (by decide))
  rw [endVertex_cup_one, one_cup_endVertex] at h'
  exact absurd h' (by decide)

end StandardSimplex

section LowDimensions

variable {S : SSet.{u}}

/-- The product of two `0`-cochains is their pointwise product. -/
theorem apply_zero_zero (m : A →ₗ[R] B →ₗ[R] C) (φ : S _⦋0⦌ → A) (ψ : S _⦋0⦌ → B)
    (x : S _⦋0 + 0⦌) : cochainCup m 0 0 φ ψ x = m (φ x) (ψ x) := by
  have h1 : frontFace 0 (0 + 0) = 𝟙 _ := by
    ext i
    fin_cases i
    rfl
  have h2 : backFace 0 (0 + 0) = 𝟙 _ := by
    ext i
    fin_cases i
    rfl
  show m (φ (S.map (frontFace 0 (0 + 0)).op x)) (ψ (S.map (backFace 0 (0 + 0)).op x)) = _
  rw [h1, h2, op_id, S.map_id]
  rfl

/-- On an edge `e` of any simplicial set, the product of a `0`-cochain and a `1`-cochain is the
first on the starting vertex `δ 1 e` times the second on `e`. -/
theorem apply_zero_one (m : A →ₗ[R] B →ₗ[R] C) (φ : S _⦋0⦌ → A) (ψ : S _⦋1⦌ → B)
    (e : S _⦋0 + 1⦌) : cochainCup m 0 1 φ ψ e = m (φ (S.δ 1 e)) (ψ e) := by
  have h1 : frontFace 0 (0 + 1) = SimplexCategory.δ 1 := by
    ext i
    fin_cases i
    rfl
  have h2 : backFace 1 (0 + 1) = 𝟙 _ := by
    ext i
    fin_cases i <;> rfl
  show m (φ (S.map (frontFace 0 (0 + 1)).op e)) (ψ (S.map (backFace 1 (0 + 1)).op e)) = _
  rw [h1, h2, op_id, S.map_id]
  rfl

/-- On an edge `e` of any simplicial set, the product of a `1`-cochain and a `0`-cochain is the
first on `e` times the second on the end vertex `δ 0 e`. -/
theorem apply_one_zero (m : A →ₗ[R] B →ₗ[R] C) (φ : S _⦋1⦌ → A) (ψ : S _⦋0⦌ → B)
    (e : S _⦋1 + 0⦌) : cochainCup m 1 0 φ ψ e = m (φ e) (ψ (S.δ 0 e)) := by
  have h1 : frontFace 1 (1 + 0) = 𝟙 _ := by
    ext i
    fin_cases i <;> rfl
  have h2 : backFace 0 (1 + 0) = SimplexCategory.δ 0 := by
    ext i
    fin_cases i
    rfl
  show m (φ (S.map (frontFace 1 (1 + 0)).op e)) (ψ (S.map (backFace 0 (1 + 0)).op e)) = _
  rw [h1, h2, op_id, S.map_id]
  rfl

/-- On a `2`-simplex `s` of any simplicial set, the product of two `1`-cochains is the first on
the face `δ 2 s` opposite to the last vertex times the second on the face `δ 0 s` opposite to
the first vertex. -/
theorem apply_one_one (m : A →ₗ[R] B →ₗ[R] C) (φ : S _⦋1⦌ → A) (ψ : S _⦋1⦌ → B)
    (s : S _⦋1 + 1⦌) : cochainCup m 1 1 φ ψ s = m (φ (S.δ 2 s)) (ψ (S.δ 0 s)) := by
  have h1 : frontFace 1 (1 + 1) = SimplexCategory.δ 2 := by
    ext i
    fin_cases i <;> rfl
  have h2 : backFace 1 (1 + 1) = SimplexCategory.δ 0 := by
    ext i
    fin_cases i <;> rfl
  show m (φ (S.map (frontFace 1 (1 + 1)).op s)) (ψ (S.map (backFace 1 (1 + 1)).op s)) = _
  rw [h1, h2]
  rfl

/-- On a `3`-simplex `s` of any simplicial set, the product of a `1`-cochain and a `2`-cochain
is the first on the edge `δ 2 (δ 3 s)` spanned by the first two vertices times the second on the
face `δ 0 s` opposite to the first vertex. -/
theorem apply_one_two (m : A →ₗ[R] B →ₗ[R] C) (φ : S _⦋1⦌ → A) (ψ : S _⦋2⦌ → B)
    (s : S _⦋1 + 2⦌) : cochainCup m 1 2 φ ψ s = m (φ (S.δ 2 (S.δ 3 s))) (ψ (S.δ 0 s)) := by
  have h1 : frontFace 1 (1 + 2) = SimplexCategory.δ 2 ≫ SimplexCategory.δ 3 := by
    ext i
    fin_cases i <;> rfl
  have h2 : backFace 2 (1 + 2) = SimplexCategory.δ 0 := by
    ext i
    fin_cases i <;> rfl
  show m (φ (S.map (frontFace 1 (1 + 2)).op s)) (ψ (S.map (backFace 2 (1 + 2)).op s)) = _
  rw [h1, h2, op_comp, S.map_comp]
  rfl

/-- On a `3`-simplex `s` of any simplicial set, the product of a `2`-cochain and a `1`-cochain
is the first on the face `δ 3 s` opposite to the last vertex times the second on the edge
`δ 0 (δ 0 s)` spanned by the last two vertices. -/
theorem apply_two_one (m : A →ₗ[R] B →ₗ[R] C) (φ : S _⦋2⦌ → A) (ψ : S _⦋1⦌ → B)
    (s : S _⦋2 + 1⦌) : cochainCup m 2 1 φ ψ s = m (φ (S.δ 3 s)) (ψ (S.δ 0 (S.δ 0 s))) := by
  have h1 : frontFace 2 (2 + 1) = SimplexCategory.δ 3 := by
    ext i
    fin_cases i <;> rfl
  have h2 : backFace 1 (2 + 1) = SimplexCategory.δ 0 ≫ SimplexCategory.δ 0 := by
    ext i
    fin_cases i <;> rfl
  show m (φ (S.map (frontFace 2 (2 + 1)).op s)) (ψ (S.map (backFace 1 (2 + 1)).op s)) = _
  rw [h1, h2, op_comp, S.map_comp]
  rfl

end LowDimensions

section Singular

/-- The case of the source: for singular cochains of a topological space `X` and a singular
`2`-simplex `σ`, the product of two `1`-cochains is the first on the edge of `σ` from its first
to its second vertex times the second on the edge from its second to its third vertex. -/
theorem apply_singular (X : Type u) [TopologicalSpace X] (m : A →ₗ[R] B →ₗ[R] C)
    (φ : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌ → A)
    (ψ : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌ → B)
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋1 + 1⦌) :
    cochainCup m 1 1 φ ψ σ =
      m (φ ((TopCat.toSSet.obj (TopCat.of X)).δ 2 σ))
        (ψ ((TopCat.toSSet.obj (TopCat.of X)).δ 0 σ)) :=
  apply_one_one m φ ψ σ

/-- The singular cup product in all degrees: on a singular simplex `σ` with `p + q + 1` vertices it
is the value of `φ` on the front face `(t₀, …, t_p) ↦ σ (t₀, …, t_p, 0, …, 0)` paired with the value
of `ψ` on the back face `(t₀, …, t_q) ↦ σ (0, …, 0, t₀, …, t_q)`. -/
theorem apply_ofMap {X : Type u} [TopologicalSpace X] (m : A →ₗ[R] B →ₗ[R] C) (p q : ℕ)
    (φ : (TopCat.toSSet.obj (TopCat.of X)) _⦋p⦌ → A)
    (ψ : (TopCat.toSSet.obj (TopCat.of X)) _⦋q⦌ → B)
    (σ : C(stdSimplex ℝ (Fin (p + q + 1)), X))
    (front : C(stdSimplex ℝ (Fin (p + 1)), X)) (back : C(stdSimplex ℝ (Fin (q + 1)), X))
    (hfront : ∀ t s, (∀ i : Fin (p + 1), s (Fin.castLE (by omega) i) = t i) →
      (∀ j, p < j.val → s j = 0) → front t = σ s)
    (hback : ∀ t s, (∀ i : Fin (q + 1), s (Fin.natAdd p i) = t i) →
      (∀ j, j.val < p → s j = 0) → back t = σ s) :
    cochainCup m p q φ ψ (SingularSimplex.ofMap σ) =
      m (φ (SingularSimplex.ofMap front)) (ψ (SingularSimplex.ofMap back)) :=
  ComplementaryLemmas.SingularCup.cochainCup_ofMap m p q φ ψ σ front back hfront hback

/-- The singular `1`-cochain of the real line which sends a singular `1`-simplex to its end
point, the image of the vertex `1`. -/
noncomputable def endPoint : (TopCat.toSSet.obj (TopCat.of ℝ)) _⦋1⦌ → ℝ :=
  fun e => SingularSimplex.toMap e (stdSimplex.vertex 1)

/-- The affine singular `2`-simplex of the real line with vertices `0`, `1`, `2`. -/
noncomputable def realTriangle : (TopCat.toSSet.obj (TopCat.of ℝ)) _⦋2⦌ :=
  SingularSimplex.tri (ContinuousMap.id ℝ) 0 1 2

/-- The end point of an affine segment of the real line. -/
theorem endPoint_seg (P Q : ℝ) :
    endPoint (SingularSimplex.seg (ContinuousMap.id ℝ) P Q) = Q := by
  rw [endPoint, SingularSimplex.seg, SingularSimplex.affineSimplex, SingularSimplex.toMap_ofMap]
  show SingularSimplex.affine ![P, Q] (stdSimplex.vertex 1) = Q
  rw [SingularSimplex.affine_pair]
  simp

/-- A computed value on singular cochains: the product of `endPoint` with the constant cochain
`1` takes the value `1` on the triangle with vertices `0`, `1`, `2`, the end point of its first
edge. -/
theorem endPoint_cup_one :
    cochainCup (LinearMap.mul ℝ ℝ) 1 1 endPoint (fun _ => 1) realTriangle = 1 := by
  rw [apply_one_one, realTriangle, SingularSimplex.δ_two_tri, endPoint_seg]
  simp

/-- A computed value on singular cochains: in the other order the value is `2`, the end point of
the last edge of the triangle. -/
theorem one_cup_endPoint :
    cochainCup (LinearMap.mul ℝ ℝ) 1 1 (fun _ => 1) endPoint realTriangle = 2 := by
  rw [apply_one_one, realTriangle, SingularSimplex.δ_zero_tri, endPoint_seg]
  simp

/-- Two singular `1`-cochains `α₁`, `α₂` of the real line with `α₁ ⌣ α₂ ≠ -(α₂ ⌣ α₁)`: the
cup product of cochains is not graded commutative. -/
theorem not_graded_commutative :
    cochainCup (LinearMap.mul ℝ ℝ) 1 1 endPoint (fun _ => 1) ≠
      -cochainCup (LinearMap.mul ℝ ℝ) 1 1 (fun _ => 1) endPoint := by
  intro h
  have h' := congrFun h realTriangle
  rw [Pi.neg_apply, endPoint_cup_one, one_cup_endPoint] at h'
  norm_num at h'

end Singular

section Properties

variable {S : SSet.{u}}

/-- A constant `0`-cochain is a right unit: the product of a `p`-cochain `φ` with the constant
`0`-cochain `b` is `s ↦ m (φ s) b`. -/
theorem const_right (m : A →ₗ[R] B →ₗ[R] C) (p : ℕ) (φ : S _⦋p⦌ → A) (b : B)
    (s : S _⦋p + 0⦌) : cochainCup m p 0 φ (fun _ => b) s = m (φ s) b :=
  cochainCup_const_right m p φ b s

/-- A constant `0`-cochain is a left unit: the product of the constant `0`-cochain `a` with a
`q`-cochain `ψ` is `s ↦ m a (ψ s)`, where the `(0 + q)`-simplex `s` is read as a `q`-simplex. -/
theorem const_left (m : A →ₗ[R] B →ₗ[R] C) (q : ℕ) (a : A) (ψ : S _⦋q⦌ → B)
    (s : S _⦋0 + q⦌) :
    cochainCup m 0 q (fun _ => a) ψ s =
      m a (ψ (cast (congrArg (fun k => S _⦋k⦌) (Nat.zero_add q)) s)) :=
  cochainCup_const_left m q a ψ s

/-- Associativity for a ring of coefficients: `(φ ⌣ ψ) ⌣ χ = φ ⌣ (ψ ⌣ χ)` on every simplex, a
`(p + q + r)`-simplex being read as a `(p + (q + r))`-simplex. -/
theorem assoc (p q r : ℕ) (φ : S _⦋p⦌ → R) (ψ : S _⦋q⦌ → R) (χ : S _⦋r⦌ → R)
    (s : S _⦋p + q + r⦌) :
    cochainCup (LinearMap.mul R R) (p + q) r (cochainCup (LinearMap.mul R R) p q φ ψ) χ s =
      cochainCup (LinearMap.mul R R) p (q + r) φ (cochainCup (LinearMap.mul R R) q r ψ χ)
        (cast (congrArg (fun k => S _⦋k⦌) (Nat.add_assoc p q r)) s) :=
  cochainCup_assoc _ _ _ _ (fun a b c => mul_assoc a b c) p q r φ ψ χ s

/-- Naturality: the cup product commutes with pulling cochains back along a map of simplicial
sets. -/
theorem naturality {T : SSet.{u}} (f : S ⟶ T) (m : A →ₗ[R] B →ₗ[R] C) (p q : ℕ)
    (φ : T _⦋p⦌ → A) (ψ : T _⦋q⦌ → B) (s : S _⦋p + q⦌) :
    cochainCup m p q (fun x => φ (f.app _ x)) (fun x => ψ (f.app _ x)) s =
      cochainCup m p q φ ψ (f.app _ s) :=
  cochainCup_naturality f m p q φ ψ s

/-- The Leibniz rule on any simplicial set, with the coboundary written as the alternating sum
over the faces: `d (φ ⌣ ψ) = d φ ⌣ ψ + (-1) ^ p • φ ⌣ d ψ` for a `p`-cochain `φ` and a
`q`-cochain `ψ`, on every `(p + q + 1)`-simplex `s`, read as a `((p + 1) + q)`-simplex in the
first summand. -/
theorem leibniz (m : A →ₗ[R] B →ₗ[R] C) (p q : ℕ) (φ : S _⦋p⦌ → A) (ψ : S _⦋q⦌ → B)
    (s : S _⦋p + q + 1⦌) :
    ∑ i : Fin (p + q + 2), (-1 : ℤ) ^ (i : ℕ) • cochainCup m p q φ ψ (S.δ i s) =
      cochainCup m (p + 1) q (fun t => ∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) • φ (S.δ i t)) ψ
          (cast (congrArg (fun k => S _⦋k⦌) (Nat.add_right_comm p q 1)) s) +
        (-1 : ℤ) ^ p • cochainCup m p (q + 1) φ
          (fun t => ∑ j : Fin (q + 2), (-1 : ℤ) ^ (j : ℕ) • ψ (S.δ j t)) s :=
  cochainCup_leibniz m p q φ ψ s

end Properties

section Cohomology

variable {X : Type u} [TopologicalSpace X]

/-- The cup product of two singular cocycles is a cocycle. -/
theorem mem_singularCocycles (m : A →ₗ[R] B →ₗ[R] C) {p q : ℕ}
    {φ : (TopCat.toSSet.obj (TopCat.of X)) _⦋p⦌ → A}
    {ψ : (TopCat.toSSet.obj (TopCat.of X)) _⦋q⦌ → B} (hφ : φ ∈ singularCocyclesB R X A p)
    (hψ : ψ ∈ singularCocyclesB R X B q) :
    cochainCup m p q φ ψ ∈ singularCocyclesB R X C (p + q) :=
  cochainCup_mem_singularCocycles m hφ hψ

/-- The cup product of a singular coboundary and a singular cocycle is a coboundary. -/
theorem mem_singularCoboundaries_left (m : A →ₗ[R] B →ₗ[R] C) {p q : ℕ}
    {φ : (TopCat.toSSet.obj (TopCat.of X)) _⦋p⦌ → A}
    {ψ : (TopCat.toSSet.obj (TopCat.of X)) _⦋q⦌ → B} (hφ : φ ∈ singularCoboundariesB R X A p)
    (hψ : ψ ∈ singularCocyclesB R X B q) :
    cochainCup m p q φ ψ ∈ singularCoboundariesB R X C (p + q) :=
  cochainCup_mem_singularCoboundaries_left m hφ hψ

/-- The cup product of a singular cocycle and a singular coboundary is a coboundary. -/
theorem mem_singularCoboundaries_right (m : A →ₗ[R] B →ₗ[R] C) {p q : ℕ}
    {φ : (TopCat.toSSet.obj (TopCat.of X)) _⦋p⦌ → A}
    {ψ : (TopCat.toSSet.obj (TopCat.of X)) _⦋q⦌ → B} (hφ : φ ∈ singularCocyclesB R X A p)
    (hψ : ψ ∈ singularCoboundariesB R X B q) :
    cochainCup m p q φ ψ ∈ singularCoboundariesB R X C (p + q) :=
  cochainCup_mem_singularCoboundaries_right m hφ hψ

end Cohomology

end AlgebraicTopology.CochainCupSanity
