/-
The algebra of the linearised Kapustin-Witten equations at a Nahm pole.
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-!
# The algebra at a Nahm pole

At the pole `φ = y⁻¹ ∑ tₐ dxᵃ` the linearised Kapustin-Witten equations with their gauge condition
are `∂y u + y⁻¹ A u + S(∂) u`, where `u` has two blocks of four components with values in a space
`V` on which the `c a = ad tₐ` act: the first block holds the tangential part of the connection
and the normal part of the Higgs field, the second the tangential part of the Higgs field and the
normal part of the connection.  In each block the pole is `∓ K`, where `K` is multiplication by
the imaginary quaternions with coefficients `c a` on one side, and the symbol exchanges the blocks
by multiplication on the other side.  So `K² = K + C` with the Casimir `C = -∑ (c a)²`, the pole
anticommutes with the symbol, and `C ≥ 2` keeps the eigenvalues of `A` off `(-1, 1)`.

## Main results

* `NahmPole.modelPole_symm`: the pole is symmetric.
* `NahmPole.norm_le_modelPole`: it is bounded below by one where the Casimir is at least two.
* `NahmPole.modelPole_modelSymbol`: it anticommutes with the symbol.
* `NahmPole.modelSymbol_dirac`: with the identity in the normal direction the symbol is of Dirac
  type.
-/

open scoped RealInnerProductSpace

noncomputable section

namespace NahmPole

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The three relations of `su(2)`. -/
def IsTriple (c : Fin 3 → V →ₗ[ℝ] V) : Prop :=
  c 0 * c 1 - c 1 * c 0 = c 2 ∧ c 1 * c 2 - c 2 * c 1 = c 0 ∧ c 2 * c 0 - c 0 * c 2 = c 1

/-- The Casimir `-∑ (c a)²` at a vector. -/
def casimir (c : Fin 3 → V →ₗ[ℝ] V) (p : V) : V := -∑ a, c a (c a p)

/-- The pole in one block of four components, the last being normal. -/
def blockPole (c : Fin 3 → V →ₗ[ℝ] V) (u : Fin 4 → V) : Fin 4 → V :=
  ![c 1 (u 2) - c 2 (u 1) - c 0 (u 3), c 2 (u 0) - c 0 (u 2) - c 1 (u 3),
    c 0 (u 1) - c 1 (u 0) - c 2 (u 3), c 0 (u 0) + c 1 (u 1) + c 2 (u 2)]

/-- The tangential symbol from one block to the other. -/
def blockSymbol (ξ : Fin 3 → ℝ) (u : Fin 4 → V) : Fin 4 → V :=
  ![ξ 1 • u 2 - ξ 2 • u 1 + ξ 0 • u 3, ξ 2 • u 0 - ξ 0 • u 2 + ξ 1 • u 3,
    ξ 0 • u 1 - ξ 1 • u 0 + ξ 2 • u 3, -(ξ 0 • u 0 + ξ 1 • u 1 + ξ 2 • u 2)]

/-- The inner product of two blocks. -/
def blockInner (u w : Fin 4 → V) : ℝ := ∑ i, ⟪u i, w i⟫

/-- The coefficient of `y⁻¹` in the model system. -/
def modelPole (c : Fin 3 → V →ₗ[ℝ] V) (z : (Fin 4 → V) × (Fin 4 → V)) :
    (Fin 4 → V) × (Fin 4 → V) :=
  (-blockPole c z.1, blockPole c z.2)

/-- The tangential symbol of the model system. -/
def modelSymbol (ξ : Fin 3 → ℝ) (z : (Fin 4 → V) × (Fin 4 → V)) : (Fin 4 → V) × (Fin 4 → V) :=
  (-blockSymbol ξ z.2, -blockSymbol ξ z.1)

/-- The inner product of two pairs of blocks. -/
def modelInner (z z' : (Fin 4 → V) × (Fin 4 → V)) : ℝ :=
  blockInner z.1 z'.1 + blockInner z.2 z'.2

/-- The pole of a block is symmetric when the operators are skew. -/
theorem blockPole_symm {c : Fin 3 → V →ₗ[ℝ] V} (hc : ∀ a p q, ⟪c a p, q⟫ = -⟪p, c a q⟫)
    (u w : Fin 4 → V) : blockInner (blockPole c u) w = blockInner u (blockPole c w) := by
  simp [blockInner, blockPole, Fin.sum_univ_four, inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right, hc]
  ring

/-- The square of the pole of a block is itself plus the Casimir. -/
theorem blockPole_sq {c : Fin 3 → V →ₗ[ℝ] V} (hb : IsTriple c) (u : Fin 4 → V) :
    blockPole c (blockPole c u) = blockPole c u + fun i => casimir c (u i) := by
  obtain ⟨h2, h0, h1⟩ := hb
  have e2 : ∀ p, c 2 p = c 0 (c 1 p) - c 1 (c 0 p) := fun p => by rw [← h2]; rfl
  have e0 : ∀ p, c 0 p = c 1 (c 2 p) - c 2 (c 1 p) := fun p => by rw [← h0]; rfl
  have e1 : ∀ p, c 1 p = c 2 (c 0 p) - c 0 (c 2 p) := fun p => by rw [← h1]; rfl
  funext i
  fin_cases i <;>
    simp [blockPole, casimir, Fin.sum_univ_three]
  · rw [e1 (u 2), e2 (u 1), e0 (u 3)]
    abel
  · rw [e2 (u 0), e0 (u 2), e1 (u 3)]
    abel
  · rw [e0 (u 1), e1 (u 0), e2 (u 3)]
    abel
  · rw [e0 (u 0), e1 (u 1), e2 (u 2)]
    abel

/-- The pole of a block is at least one in absolute value where the Casimir is at least two. -/
theorem blockInner_le_blockPole {c : Fin 3 → V →ₗ[ℝ] V}
    (hc : ∀ a p q, ⟪c a p, q⟫ = -⟪p, c a q⟫) (hb : IsTriple c)
    (hC : ∀ p, 2 * ⟪p, p⟫ ≤ ⟪p, casimir c p⟫) (u : Fin 4 → V) :
    blockInner u u ≤ blockInner (blockPole c u) (blockPole c u) := by
  set w := blockPole c u
  have h : blockInner w w = blockInner u w + ∑ i, ⟪u i, casimir c (u i)⟫ := by
    rw [blockPole_symm hc, blockPole_sq hb]
    simp [blockInner, w, inner_add_right, Finset.sum_add_distrib]
  have h2 : 2 * blockInner u u ≤ ∑ i, ⟪u i, casimir c (u i)⟫ := by
    rw [blockInner, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hC (u i)
  have h3 : 0 ≤ blockInner u u + 2 * blockInner u w + blockInner w w := by
    simp only [blockInner, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_nonneg fun i _ => by
      nlinarith [sq_nonneg ‖u i + w i‖, norm_add_sq_real (u i) (w i),
        real_inner_self_eq_norm_sq (u i), real_inner_self_eq_norm_sq (w i)]
  linarith

/-- The pole of a block commutes with the tangential symbol. -/
theorem blockPole_blockSymbol (c : Fin 3 → V →ₗ[ℝ] V) (ξ : Fin 3 → ℝ) (u : Fin 4 → V) :
    blockPole c (blockSymbol ξ u) = blockSymbol ξ (blockPole c u) := by
  funext i
  fin_cases i <;>
    simp [blockPole, blockSymbol, map_add, map_sub, map_smul, smul_add, smul_sub] <;> abel

/-- The symbol of a block is skew. -/
theorem blockSymbol_skew (ξ : Fin 3 → ℝ) (u w : Fin 4 → V) :
    blockInner (blockSymbol ξ u) w = -blockInner u (blockSymbol ξ w) := by
  simp [blockInner, blockSymbol, Fin.sum_univ_four, inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
  ring

/-- The symbols of two covectors satisfy the Clifford relation. -/
theorem blockSymbol_add_swap (ξ η : Fin 3 → ℝ) (u : Fin 4 → V) :
    blockSymbol ξ (blockSymbol η u) + blockSymbol η (blockSymbol ξ u) =
      (-2 * ∑ a, ξ a * η a) • u := by
  funext i
  fin_cases i <;>
    simp [blockSymbol, Fin.sum_univ_three] <;> module

/-- The model pole is symmetric. -/
theorem modelPole_symm {c : Fin 3 → V →ₗ[ℝ] V} (hc : ∀ a p q, ⟪c a p, q⟫ = -⟪p, c a q⟫)
    (z z' : (Fin 4 → V) × (Fin 4 → V)) :
    modelInner (modelPole c z) z' = modelInner z (modelPole c z') := by
  have hn : ∀ u w : Fin 4 → V, blockInner (-u) w = -blockInner u w ∧
      blockInner u (-w) = -blockInner u w := fun u w => by simp [blockInner]
  simp [modelInner, modelPole, (hn _ _).1, (hn _ _).2, blockPole_symm hc]

/-- The model pole is bounded below by one where the Casimir is at least two. -/
theorem norm_le_modelPole {c : Fin 3 → V →ₗ[ℝ] V} (hc : ∀ a p q, ⟪c a p, q⟫ = -⟪p, c a q⟫)
    (hb : IsTriple c) (hC : ∀ p, 2 * ⟪p, p⟫ ≤ ⟪p, casimir c p⟫)
    (z : (Fin 4 → V) × (Fin 4 → V)) :
    modelInner z z ≤ modelInner (modelPole c z) (modelPole c z) := by
  have hn : ∀ u : Fin 4 → V, blockInner (-u) (-u) = blockInner u u := fun u => by simp [blockInner]
  simp only [modelInner, modelPole, hn]
  exact add_le_add (blockInner_le_blockPole hc hb hC _) (blockInner_le_blockPole hc hb hC _)

/-- The model pole anticommutes with the tangential symbol. -/
theorem modelPole_modelSymbol (c : Fin 3 → V →ₗ[ℝ] V) (ξ : Fin 3 → ℝ)
    (z : (Fin 4 → V) × (Fin 4 → V)) :
    modelPole c (modelSymbol ξ z) = -modelSymbol ξ (modelPole c z) := by
  have hp : ∀ u : Fin 4 → V, blockPole c (-u) = -blockPole c u := fun u => by
    funext i; fin_cases i <;> simp [blockPole] <;> abel
  have hs : ∀ u : Fin 4 → V, blockSymbol ξ (-u) = -blockSymbol ξ u := fun u => by
    funext i; fin_cases i <;> simp [blockSymbol] <;> abel
  simp [modelPole, modelSymbol, hp, hs, blockPole_blockSymbol]

/-- The model symbol is skew. -/
theorem modelSymbol_skew (ξ : Fin 3 → ℝ) (z z' : (Fin 4 → V) × (Fin 4 → V)) :
    modelInner (modelSymbol ξ z) z' = -modelInner z (modelSymbol ξ z') := by
  have hn : ∀ u w : Fin 4 → V, blockInner (-u) w = -blockInner u w ∧
      blockInner u (-w) = -blockInner u w := fun u w => by simp [blockInner]
  simp [modelInner, modelSymbol, (hn _ _).1, (hn _ _).2, blockSymbol_skew]

/-- With the identity in the normal direction the model symbol is of Dirac type. -/
theorem modelSymbol_dirac (s r : ℝ) (ξ η : Fin 3 → ℝ) (z z' : (Fin 4 → V) × (Fin 4 → V)) :
    modelInner (s • z + modelSymbol ξ z) (r • z' + modelSymbol η z') +
        modelInner (r • z + modelSymbol η z) (s • z' + modelSymbol ξ z') =
      2 * (s * r + ∑ a, ξ a * η a) * modelInner z z' := by
  have hadd : ∀ p q w : (Fin 4 → V) × (Fin 4 → V),
      modelInner (p + q) w = modelInner p w + modelInner q w ∧
        modelInner w (p + q) = modelInner w p + modelInner w q := fun p q w => by
    simp [modelInner, blockInner, inner_add_left, inner_add_right, Finset.sum_add_distrib]
    constructor <;> ring
  have hsm : ∀ (k : ℝ) (p w : (Fin 4 → V) × (Fin 4 → V)),
      modelInner (k • p) w = k * modelInner p w ∧ modelInner w (k • p) = k * modelInner w p :=
    fun k p w => by
      simp [modelInner, blockInner, real_inner_smul_left, real_inner_smul_right, Finset.mul_sum,
        mul_add]
  have hcl : modelSymbol ξ (modelSymbol η z') + modelSymbol η (modelSymbol ξ z') =
      (-2 * ∑ a, ξ a * η a) • z' := by
    have hs : ∀ (θ : Fin 3 → ℝ) (u : Fin 4 → V), blockSymbol θ (-u) = -blockSymbol θ u :=
      fun θ u => by funext i; fin_cases i <;> simp [blockSymbol] <;> abel
    refine Prod.ext ?_ ?_ <;>
      simp only [modelSymbol, hs, neg_neg, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
        Prod.smul_snd] <;> exact blockSymbol_add_swap ξ η _
  have hz := congrArg (modelInner z) hcl
  rw [(hadd _ _ _).2, (hsm _ _ _).2] at hz
  simp only [(hadd _ _ _).1, (hadd _ _ _).2, (hsm _ _ _).1, (hsm _ _ _).2, modelSymbol_skew ξ z,
    modelSymbol_skew η z]
  linarith

end NahmPole
