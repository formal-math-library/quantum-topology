import Canon.AlgebraicTopology.ConfigurationSpaceIntegral.Propagator
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Matrix MorseComplex

namespace ConfigurationSpaceIntegral

/-- The boundary matrix of the test complex, `∂p₁ = p₀`. -/
def testBd : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 0, 0]

/-- The test combinatorial propagator, `g p₀ = p₁`. -/
def testG : Matrix (Fin 2) (Fin 2) ℤ := !![0, 0; 1, 0]

/-- The test chain `M(ξ) = 1000 ξ`. -/
def testM (ξ : ℤ) (_ : Unit) : ℤ := 1000 * ξ

/-- The test chains `H_pq(ξ) = (10p + q + 1) ξ`. -/
def testH (p q : Fin 2) (ξ : ℤ) (_ : Unit) : ℤ := (10 * p.val + q.val + 1) * ξ

/-- Critical data of a separated edge, `A_q = {x = 10 + q}`, `D_p = {y = 20 + p}`. -/
def testA (q : Fin 2) : Set (ℕ × Bool) := {z | z.1 = 10 + q.val}

/-- See `testA`. -/
def testD (p : Fin 2) : Set (ℕ × Bool) := {z | z.1 = 20 + p.val}

/-- The dual of a combinatorial propagator is one: `∂g + g∂ = 1` implies `∂*g* + g*∂* = 1`. -/
theorem _root_.MorseComplex.dualMatrix_contraction {P : Type*} [Fintype P] [DecidableEq P]
    (bd g : Matrix P P ℤ) (h : bd * g + g * bd = 1) :
    dualMatrix bd * dualMatrix g + dualMatrix g * dualMatrix bd = 1 := by
  rw [dualMatrix, dualMatrix, neg_mul_neg, neg_mul_neg, ← transpose_mul, ← transpose_mul,
    ← transpose_add, add_comm, h, transpose_one]

/-- If `∂` lowers the index by one, then `∂*` lowers the dual index `n - |p|` by one. -/
theorem _root_.MorseComplex.dualMatrix_degree {P : Type*} (deg : P → ℤ) (n : ℤ)
    (A : Matrix P P ℤ) (h : ∀ q p, A q p ≠ 0 → deg q + 1 = deg p) :
    ∀ q p, dualMatrix A q p ≠ 0 → (n - deg q) + 1 = n - deg p := by
  intro q p hqp
  have := h p q (by simpa [dualMatrix] using hqp)
  omega

/-- On the test complex, `g* = -gᵀ` sends `p₁` to `-p₀`. -/
theorem _root_.MorseComplex.dualMatrix_testG : dualMatrix testG = !![0, -1; 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- On the test data, `Θ^Z(1) = M(1) - g_{10} H_{01}(1) = 1000 - 2`. -/
theorem thetaZ_test : thetaZ testM testH testG 1 () = 998 := by
  simp [thetaZ, testM, testH, testG, Fin.sum_univ_two]

/-- With no critical points, `Θ^Z(ξ,η) = M(ξ,η)`. -/
theorem thetaZ_of_isEmpty {P X Y C : Type*} [Fintype P] [IsEmpty P] [AddCommGroup C]
    (M : X → Y → C) (H : P → P → X → Y → C) (g : Matrix P P ℤ) (ξ : X) (η : Y) :
    thetaZ M H g ξ η = M ξ η := by
  simp [thetaZ]

/-- On the test data, `Θ^{Z*}(1) = M(-1) - g*_{01} H_{10}(-1) = -1000 - 11`. -/
theorem thetaZStar_test : thetaZStar testM testH testG 1 () = -1011 := by
  simp [thetaZStar, thetaZ, dualMatrix, testM, testH, testG, Fin.sum_univ_two]

/-- Expanded, `Θ^{Z*}(ξ,η) = M(-ξ,η) + Σ_{p,q} g_{pq} H_pq(-ξ,η)`. -/
theorem thetaZStar_eq {P X Y C : Type*} [Fintype P] [AddCommGroup C] [Neg X]
    (M : X → Y → C) (H : P → P → X → Y → C) (g : Matrix P P ℤ) (ξ : X) (η : Y) :
    thetaZStar M H g ξ η = M (-ξ) η + ∑ p, ∑ q, g p q • H p q (-ξ) η := by
  simp [thetaZStar, thetaZ, dualMatrix, neg_smul, Finset.sum_neg_distrib, sub_eq_add_neg]

/-- On the test data, `Θ̂^Z(1) = 998 - 1011`. -/
theorem thetaHat_test : thetaHat testM testH testG 1 () = -13 := by
  simp [thetaHat, thetaZStar, thetaZ, dualMatrix, testM, testH, testG, Fin.sum_univ_two]

/-- `Θ̂^Z` is symmetric under `(ξ, g) ↦ (-ξ, g*)`. -/
theorem thetaHat_dual {P X Y C : Type*} [Fintype P] [AddCommGroup C] [InvolutiveNeg X]
    (M : X → Y → C) (H : P → P → X → Y → C) (g : Matrix P P ℤ) (ξ : X) (η : Y) :
    thetaHat M H (dualMatrix g) (-ξ) η = thetaHat M H g ξ η := by
  simp only [thetaHat, thetaZStar, dualMatrix, transpose_neg, transpose_transpose, neg_neg]
  exact add_comm _ _

/-- For a separated edge with `p₀` at its input and `p₁` at its output, `E_ℓ = A_{p₁} ×_O D_{p₀}`
contains `((11, 20), s)` and not `((10, 21), s)`. -/
theorem edgeSpace_test :
    ((11, 20), true) ∈ edgeSpace testA testD ∅ (some (0, 1)) ∧
      ((10, 21), true) ∉ edgeSpace testA testD ∅ (some (0, 1)) := by
  simp [edgeSpace, testA, testD]

/-- The product is fibred over `O`: if `A_q` lies over `s = true` and `D_p` over `s = false`, the
separated edge space is empty. -/
theorem edgeSpace_fibred (p q : Fin 2) (M₂ : Set ((ℕ × ℕ) × Bool)) :
    edgeSpace (fun _ ↦ {z | z.2 = true}) (fun _ ↦ {z | z.2 = false}) M₂ (some (p, q)) = ∅ := by
  ext ⟨⟨x, y⟩, s⟩
  cases s <;> simp [edgeSpace]

/-- If the first edge space lies over `s = true` and the second over `s = false`, the fiber product
over `O` is empty. -/
theorem evaluationDomain_fibred :
    evaluationDomain (Ξ := fun _ : Fin 2 ↦ Unit) (fun _ ↦ Set.univ)
      (fun ℓ _ ↦ {z : (ℕ × ℕ) × Bool | z.2 = decide (ℓ = 0)}) = ∅ := by
  ext ⟨ξ, z, s⟩
  simp only [evaluationDomain, Set.mem_ofPred_eq, Set.mem_univ, true_and, Set.mem_empty_iff_false,
    iff_false, not_forall]
  cases s
  · exact ⟨0, by decide⟩
  · exact ⟨1, by decide⟩

/-- A tuple of v-gradients outside `Π_ℓ Ũ^(ℓ)` gives no point of the domain. -/
theorem evaluationDomain_not_mem (z : Fin 2 → ℕ × ℕ) (s : Unit) :
    (fun _ ↦ false, z, s) ∉ evaluationDomain (Ξ := fun _ : Fin 2 ↦ Bool) (fun _ ↦ {true})
      (fun _ _ ↦ (Set.univ : Set ((ℕ × ℕ) × Unit))) := by
  intro h
  simpa using (h 0).1

/-- `Φ` sends a point to its endpoint configuration `((x_ℓ, y_ℓ))_ℓ`, in edge order. -/
theorem evaluationMap_test :
    evaluationMap (Ξ := fun _ : Fin 2 ↦ Unit) (O := Unit) (fun _ ↦ Set.univ)
        (fun _ _ ↦ Set.univ)
        ⟨(fun _ ↦ (), ![((1 : ℕ), (2 : ℕ)), (3, 4)], ()), fun _ ↦ ⟨trivial, trivial⟩⟩ =
      ![(1, 2), (3, 4)] := rfl

/-- For the theta graph with every edge space `{y = x}` (a constant flow), `Φ⁻¹(Δ)` is the set of
points whose six endpoints all agree. -/
theorem evaluationMap_preimage_graphDiagonal_theta {O : Type*} [TopologicalSpace O] (F : Type*)
    [TopologicalSpace F] :
    evaluationMap (E := Fin 3) (Ξ := fun _ ↦ Unit) (O := O) (fun _ ↦ Set.univ)
        (fun _ _ ↦ {z : (F × F) × O | z.1.1 = z.1.2}) ⁻¹'
        graphDiagonal F (fun _ : Fin 3 ↦ (0 : Fin 2)) (fun _ ↦ 1) =
      {z | ∃ x : F, ∀ ℓ, z.1.2.1 ℓ = (x, x)} := by
  ext ⟨⟨ξ, w, s⟩, hz⟩
  change w ∈ graphDiagonal F _ _ ↔ ∃ x : F, ∀ ℓ, w ℓ = (x, x)
  constructor
  · rintro ⟨v, rfl⟩
    have h : v 0 = v 1 := (hz 0).2
    exact ⟨v 0, fun ℓ ↦ by simp only [h]⟩
  · rintro ⟨x, hx⟩
    exact ⟨fun _ ↦ x, funext fun ℓ ↦ (hx ℓ).symm⟩

/-- `Δ(3)` consists of the triples with all three coordinates equal. -/
theorem mem_tripleDiagonal_iff {F : Type*} (t : F × F × F) :
    t ∈ tripleDiagonal F ↔ t.1 = t.2.1 ∧ t.2.1 = t.2.2 := by
  constructor
  · rintro ⟨x, rfl⟩; exact ⟨rfl, rfl⟩
  · obtain ⟨a, b, c⟩ := t
    rintro ⟨h1, h2⟩
    dsimp only at h1 h2
    subst h1 h2
    exact ⟨a, rfl⟩

/-- `(0, 0, 1) ∉ Δ(3)`. -/
theorem tripleDiagonal_not_mem : ((0 : ℕ), (0 : ℕ), (1 : ℕ)) ∉ tripleDiagonal ℕ := by
  rintro ⟨x, hx⟩
  simp only [Prod.mk.injEq] at hx
  omega

/-- For the theta graph, `Δ = Δ(3) × Δ(3)`: the three initial endpoints (at vertex `0`) agree and
the three terminal endpoints (at vertex `1`) agree. -/
theorem graphDiagonal_theta {F : Type*} (z : Fin 3 → F × F) :
    z ∈ graphDiagonal F (fun _ ↦ (0 : Fin 2)) (fun _ ↦ 1) ↔
      ((z 0).1, (z 1).1, (z 2).1) ∈ tripleDiagonal F ∧
        ((z 0).2, (z 1).2, (z 2).2) ∈ tripleDiagonal F := by
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨⟨w 0, rfl⟩, ⟨w 1, rfl⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    simp only [Prod.mk.injEq] at ha hb
    obtain ⟨ha0, ha1, ha2⟩ := ha
    obtain ⟨hb0, hb1, hb2⟩ := hb
    refine ⟨![a, b], funext fun ℓ ↦ ?_⟩
    fin_cases ℓ
    exacts [Prod.ext ha0 hb0, Prod.ext ha1 hb1, Prod.ext ha2 hb2]

/-- For the dumbbell (loops at `0` and `1`, an edge `0 → 1`), `((0,0), (1,1), (0,1)) ∈ Δ` but
`((0,0), (1,1), (1,0)) ∉ Δ`: the orientation of the connecting edge matters. -/
theorem graphDiagonal_dumbbell :
    (![(0, 0), (1, 1), (0, 1)] : Fin 3 → ℕ × ℕ) ∈
        graphDiagonal ℕ (![0, 1, 0] : Fin 3 → Fin 2) ![0, 1, 1] ∧
      (![(0, 0), (1, 1), (1, 0)] : Fin 3 → ℕ × ℕ) ∉
        graphDiagonal ℕ (![0, 1, 0] : Fin 3 → Fin 2) ![0, 1, 1] := by
  refine ⟨⟨![0, 1], funext fun ℓ ↦ ?_⟩, ?_⟩
  · fin_cases ℓ <;> rfl
  · rintro ⟨w, hw⟩
    have h0 := congrFun hw 0
    have h2 := congrFun hw 2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      Prod.mk.injEq] at h0 h2
    omega

end ConfigurationSpaceIntegral
