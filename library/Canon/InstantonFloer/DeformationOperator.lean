/-
The linearised anti-self-duality operator with gauge fixing of a singular connection on a closed
pair.
-/
import Canon.InstantonFloer.ConeSobolev

/-!
# The deformation operator of a singular connection

For a connection `A = A₁ + a` on a closed pair with cone angle `π`, the operator
`D = d_A⁺ ⊕ (-d_A^*)` takes 1-forms to pairs of a self-dual 2-form and a 0-form.  It is formed in
the orbifold charts on smooth forms and passes to the Sobolev completions by continuity.

## Main definitions

* `InstantonFloer.hodgeStarTwo`, `InstantonFloer.selfDualPartTwo`: the Hodge star and the
  self-dual part of 2-forms in a chart.
* `InstantonFloer.asdPlus`, `InstantonFloer.negCodifferential`: `d_A⁺` and `-d_A^*` in a chart.
* `InstantonFloer.ConeBundle.selfDualForms B`: the smooth self-dual orbifold 2-forms.
* `InstantonFloer.ConeBundle.IsAsdDeformationOperator`: the operator `D` of a point of `C_k`.
-/

open Matrix Filter
open scoped Topology

noncomputable section

namespace InstantonFloer

/-- The sign of the tuple `(i, j, k, l)` of indices: the sign of the permutation it forms, and
`0` if two of them are equal. -/
def tupleSign (idx : Fin 4 → Fin 4) : ℝ :=
  (Matrix.of fun s t : Fin 4 => if idx s = t then (1 : ℝ) else 0).det

/-- The Hodge star on 2-tensors of the metric with Gram matrix `G` and the standard orientation:
`(⋆ω)_{αβ} = (1/2) √(det G) ∑ ε_{γδαβ} G^{γκ} G^{δλ} ω_{κλ}`. -/
def hodgeStarTwo (G : Matrix (Fin 4) (Fin 4) ℝ) (ω : (Fin 2 → Fin 4) → Fin 3 → ℝ)
    (idx : Fin 2 → Fin 4) : Fin 3 → ℝ :=
  (Real.sqrt G.det / 2) • ∑ γ, ∑ δ, ∑ κ, ∑ l,
    (tupleSign ![γ, δ, idx 0, idx 1] * G⁻¹ γ κ * G⁻¹ δ l) • ω ![κ, l]

/-- The self-dual part `(ω + ⋆ω) / 2` of a 2-tensor. -/
def selfDualPartTwo (G : Matrix (Fin 4) (Fin 4) ℝ) (ω : (Fin 2 → Fin 4) → Fin 3 → ℝ)
    (idx : Fin 2 → Fin 4) : Fin 3 → ℝ :=
  (1 / 2 : ℝ) • (ω idx + hodgeStarTwo G ω idx)

/-- `d_A⁺ u` for a 1-form `u` in a chart: the self-dual part of
`(d_A u)_{μν} = (∇u)_{μν} - (∇u)_{νμ}`, in which the Levi-Civita terms cancel. -/
def asdPlus (G : Coord → Matrix (Fin 4) (Fin 4) ℝ) (A : Coord → Fin 4 → Fin 3 → ℝ)
    (u : TensorField 1) : TensorField 2 := fun x =>
  selfDualPartTwo (G x) fun idx =>
    covDeriv G A u x ![idx 0, idx 1] - covDeriv G A u x ![idx 1, idx 0]

/-- `-d_A^* u` for a 1-form `u` in a chart: the trace `∑ G^{μν} (∇u)_{μν}`, `d_A^*` being the
formal adjoint of `d_A` on 0-forms for the metric. -/
def negCodifferential (G : Coord → Matrix (Fin 4) (Fin 4) ℝ) (A : Coord → Fin 4 → Fin 3 → ℝ)
    (u : TensorField 1) : TensorField 0 := fun x _ =>
  ∑ μ, ∑ ν, (G x)⁻¹ μ ν • covDeriv G A u x ![μ, ν]

namespace ConeBundle

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] {S : Set X}
  (B : ConeBundle X S)

/-- The space `Ω⁺(X̌; g_P̌)` of smooth orbifold 2-forms that are self-dual in every orbifold
chart. -/
def selfDualForms : Submodule ℝ (B.Index → TensorField 2) where
  carrier := {a | a ∈ B.forms 2 ∧
    ∀ i, ∀ x ∈ B.coverDomain i, selfDualPartTwo (B.metric i x) (a i x) = a i x}
  zero_mem' := ⟨zero_mem _, fun i x _ => by
    funext idx
    simp [selfDualPartTwo, hodgeStarTwo]⟩
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨add_mem ha hb, fun i x hx => funext fun idx => ?_⟩
    have h1 := congrFun (ha' i x hx) idx
    have h2 := congrFun (hb' i x hx) idx
    simp only [selfDualPartTwo, hodgeStarTwo, Pi.add_apply, smul_add,
      Finset.sum_add_distrib] at h1 h2 ⊢
    conv_rhs => rw [← h1, ← h2]
    abel
  smul_mem' := by
    rintro c a ⟨ha, ha'⟩
    refine ⟨Submodule.smul_mem _ c ha, fun i x hx => funext fun idx => ?_⟩
    have h1 := congrFun (ha' i x hx) idx
    simp only [selfDualPartTwo, hodgeStarTwo, Pi.smul_apply, smul_add] at h1 ⊢
    conv_rhs => rw [← h1]
    simp only [smul_add, Finset.smul_sum, smul_comm c]

/-- The connection `A₁ + a` in the orbifold frames, for a 1-form `a`. -/
def addForm (a : B.Index → TensorField 1) (i : B.Index) (x : Coord) (μ : Fin 4) : Fin 3 → ℝ :=
  B.connection i x μ + a i x ![μ]

/-- Given the Sobolev spaces `H₁ = Ľ²_{k+1}(X̌; Λ¹ ⊗ g_P̌)`, `Hp = Ľ²_k(X̌; Λ⁺ ⊗ g_P̌)` and
`H₀ = Ľ²_k(X̌; Λ⁰ ⊗ g_P̌)`, completions of the smooth orbifold forms, the continuous linear map
`T : H₁ → Hp × H₀` is the linearised anti-self-duality operator `D = d_A⁺ ⊕ (-d_A^*)` of the
singular connection `A = A₁ + a` for a point `a` of `H₁`: on a smooth form `u` the value of `T`
is the limit of `(d_{Aₙ}⁺ u, -d_{Aₙ}^* u)` for all sequences of smooth connections
`Aₙ = A₁ + aₙ` with `aₙ` tending to `a`.  So `T` is unique.

The source works at one index `k + 1 ≥ 3`, where `T` exists.  Nothing is asked of `k` here: at every
index `T` exists if `A` is smooth, but at a lower one there may be no `T` otherwise.

See more: kronheimer-mrowka-unknot-detector p.21; kronheimer-mrowka-unknot-detector p.21
Convention: the source fixes an index at least three, here `k + 1`, but the definition is stated at every index; an element of `C_k(X, Σ, P)` is given by its difference with `A₁`; the operator is the continuous extension from smooth forms and connections, at most one; that it exists and is Fredholm is the source's theorem. -/
def IsAsdDeformationOperator (k : ℕ) {H₁ Hp H₀ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup Hp] [InnerProductSpace ℝ Hp] [CompleteSpace Hp]
    [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
    {e₁ : B.forms 1 →ₗ[ℝ] H₁} {ep : B.selfDualForms →ₗ[ℝ] Hp} {e₀ : B.forms 0 →ₗ[ℝ] H₀}
    (_h₁ : B.IsSobolevCompletion 1 (k + 1) H₁ e₁)
    (_hp : B.IsNormCompletion k B.selfDualForms Hp ep)
    (_h₀ : B.IsSobolevCompletion 0 k H₀ e₀)
    (a : H₁) (T : H₁ →L[ℝ] Hp × H₀) : Prop :=
  ∀ an : ℕ → B.forms 1, Tendsto (fun n => e₁ (an n)) atTop (𝓝 a) → ∀ u : B.forms 1,
      ∃ (v : ℕ → B.selfDualForms) (f : ℕ → B.forms 0),
        (∀ n i, ∀ x ∈ B.coverDomain i, (v n : B.Index → TensorField 2) i x =
          asdPlus (B.metric i) (B.addForm (an n : B.Index → TensorField 1) i)
            ((u : B.Index → TensorField 1) i) x) ∧
        (∀ n i, ∀ x ∈ B.coverDomain i, (f n : B.Index → TensorField 0) i x =
          negCodifferential (B.metric i) (B.addForm (an n : B.Index → TensorField 1) i)
            ((u : B.Index → TensorField 1) i) x) ∧
        Tendsto (fun n => (ep (v n), e₀ (f n))) atTop (𝓝 (T (e₁ u)))

end ConeBundle

end InstantonFloer
