import Canon.AlgebraicTopology.SimplicialObject.ExtraDegeneracy
import Canon.AlgebraicTopology.SimplicialObject.ExtraDegeneracy.Sanity

universe u

open CategoryTheory Limits Opposite Simplicial

namespace HT.Witnesses.AlgebraicTopology.SimplicialObject.ExtraDegeneracy

/-- Appending the value `N` to a sequence `a₀ ⋯ aₙ` in `{0, …, N}`. -/
def appendLastFun {N n : ℕ} (x : Fin (n + 1) → Fin (N + 1)) : Fin (n + 2) → Fin (N + 1) :=
  Fin.lastCases (Fin.last N) x

@[simp]
lemma appendLastFun_last {N n : ℕ} (x : Fin (n + 1) → Fin (N + 1)) :
    appendLastFun x (Fin.last _) = Fin.last N := by
  simp [appendLastFun]

@[simp]
lemma appendLastFun_castSucc {N n : ℕ} (x : Fin (n + 1) → Fin (N + 1)) (k : Fin (n + 1)) :
    appendLastFun x k.castSucc = x k := by
  simp [appendLastFun]

lemma appendLastFun_monotone {N n : ℕ} {x : Fin (n + 1) → Fin (N + 1)} (hx : Monotone x) :
    Monotone (appendLastFun x) := by
  intro i j hij
  induction j using Fin.lastCases with
  | last => simpa using Fin.le_last _
  | cast l =>
    induction i using Fin.lastCases with
    | last =>
      exact absurd hij (not_le.mpr (Fin.castSucc_lt_last l))
    | cast k => simpa using hx (Fin.castSucc_le_castSucc_iff.mp hij)

/-- The `(n+1)`-simplex `a₀ ⋯ aₙ N` of `Δ^N` obtained from the `n`-simplex `a₀ ⋯ aₙ`. -/
noncomputable def appendLast {N n : ℕ} (x : Δ[N] _⦋n⦌) : Δ[N] _⦋n + 1⦌ :=
  SSet.stdSimplex.objMk (n := ⦋N⦌) (m := op ⦋n + 1⦌)
    ⟨appendLastFun (fun j => x j),
      appendLastFun_monotone (SSet.stdSimplex.monotone_apply x)⟩

@[simp]
lemma appendLast_apply {N n : ℕ} (x : Δ[N] _⦋n⦌) (i : Fin (n + 2)) :
    appendLast x i = appendLastFun (fun j => x j) i :=
  rfl

lemma appendLast_δ_last {N n : ℕ} (x : Δ[N] _⦋n⦌) :
    Δ[N].δ (Fin.last (n + 1)) (appendLast x) = x := by
  ext j
  simp [SSet.stdSimplex.δ_apply, Fin.succAbove_last_apply]

lemma appendLast_δ_castSucc {N n : ℕ} (x : Δ[N] _⦋n + 1⦌) (i : Fin (n + 2)) :
    Δ[N].δ i.castSucc (appendLast x) = appendLast (Δ[N].δ i x) := by
  ext j
  induction j using Fin.lastCases with
  | last => simp [SSet.stdSimplex.δ_apply]
  | cast k => simp [SSet.stdSimplex.δ_apply]

lemma appendLast_σ_castSucc {N n : ℕ} (x : Δ[N] _⦋n⦌) (i : Fin (n + 1)) :
    Δ[N].σ i.castSucc (appendLast x) = appendLast (Δ[N].σ i x) := by
  ext j
  induction j using Fin.lastCases with
  | last => simp [SSet.stdSimplex.σ_apply]
  | cast k => simp [SSet.stdSimplex.σ_apply]

/-- Dugger's sinklike contracting homotopy of the standard simplex `Δ^N` augmented over a
point: `S` sends `a₀ ⋯ aₙ` to `a₀ ⋯ aₙ N`, and the point to the vertex `N`.
See more: Dugger, A primer on homotopy colimits, Example 3.13. -/
noncomputable def stdSimplexSinklike (N : ℕ) :
    SimplicialObject.Augmented.SinklikeContractingHomotopy
      (SSet.Augmented.stdSimplex.{u}.obj ⦋N⦌) where
  s' := ↾fun _ => SSet.stdSimplex.objMk (n := ⦋N⦌) (m := op ⦋0⦌)
    (OrderHom.const _ (Fin.last N))
  s _ := ↾fun x => appendLast (N := N) x
  s'_comp_ε := terminal.hom_ext _ _
  s₀_comp_δ₀ := by
    ext x
    apply SSet.stdSimplex.ext
    intro j
    fin_cases j
    rfl
  s_comp_δ_last n := by
    ext x
    exact appendLast_δ_last x
  s_comp_δ n i := by
    ext x
    exact appendLast_δ_castSucc x i
  s_comp_σ n i := by
    ext x
    exact appendLast_σ_castSucc x i

/-- The sinklike contracting homotopy of the standard `2`-simplex `Δ^2` augmented over a point:
append the vertex `2` to every monotone sequence.
See more: Dugger, A primer on homotopy colimits, Example 3.13. -/
noncomputable def stdSimplexTwoSinklike :
    SimplicialObject.Augmented.SinklikeContractingHomotopy
      (SSet.Augmented.stdSimplex.{0}.obj ⦋2⦌) :=
  stdSimplexSinklike 2

end HT.Witnesses.AlgebraicTopology.SimplicialObject.ExtraDegeneracy
