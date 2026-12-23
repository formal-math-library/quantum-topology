import Canon.CategoryTheory.InfinityTwo.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex

universe u

open CategoryTheory Simplicial Opposite

namespace SSet

/-- Horn filling in a Kan complex, in terms of simplices: given `n + 2` simplices `s j` of
dimension `n + 1`, indexed by `j ≠ i`, that agree on common faces
(`d_{k-1} (s j) = d_j (s k)` for `j < k`), there is an `(n + 2)`-simplex `t` with
`d_j t = s j` for every `j ≠ i`. -/
theorem exists_simplex_of_kanComplex {X : SSet.{u}} [X.KanComplex] {n : ℕ} (i : Fin (n + 3))
    (s : Fin (n + 3) → X _⦋n + 1⦌)
    (hs : ∀ (j k : Fin (n + 3)) (_ : j ≠ i) (_ : k ≠ i) (hjk : j < k),
      X.δ (k.pred (Fin.ne_zero_of_lt hjk)) (s j) =
        X.δ (j.castPred (Fin.ne_last_of_lt hjk)) (s k)) :
    ∃ t : X _⦋n + 2⦌, ∀ j, j ≠ i → X.δ j t = s j := by
  have hf : horn.IsCompatible (i := i) (fun j _ => yonedaEquiv.symm (s j)) := by
    rw [horn.isCompatible_iff]
    intro j k hj hk hjk
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm,
      hs j k hj hk hjk]
  obtain ⟨φ, hφ⟩ := hf.exists_lift_of_kanComplex
  refine ⟨yonedaEquiv φ, fun j hj => yonedaEquiv.symm.injective ?_⟩
  rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, hφ j hj]

/-- Every edge `e` of a Kan complex `X` is invertible (`SSet.IsInvertibleEdge`): there are an
edge `g` and 2-simplices witnessing `g ∘ e = id` and `e ∘ g = id`. -/
theorem isInvertibleEdge_of_kanComplex (X : SSet.{u}) [X.KanComplex] (e : X _⦋1⦌) :
    X.IsInvertibleEdge e := by
  obtain ⟨τ, hτ⟩ := exists_simplex_of_kanComplex (n := 0) 0 ![e, X.σ 0 (X.δ 1 e), e] (by
    intro j k hj hk hjk
    fin_cases j <;> fin_cases k
    all_goals first
      | exact (hj rfl).elim
      | exact (hk rfl).elim
      | exact absurd hjk (by decide)
      | skip
    change X.δ 1 (X.σ 0 (X.δ 1 e)) = X.δ 1 e
    exact X.δ_comp_σ_succ_apply 0 _)
  have hτ₁ : X.δ 1 τ = X.σ 0 (X.δ 1 e) := hτ 1 (by decide)
  have hτ₂ : X.δ 2 τ = e := hτ 2 (by decide)
  obtain ⟨ω, hω⟩ := exists_simplex_of_kanComplex (n := 1) 0 ![τ, X.σ 0 e, X.σ 1 e, τ] (by
    intro j k hj hk hjk
    fin_cases j <;> fin_cases k
    all_goals first
      | exact (hj rfl).elim
      | exact (hk rfl).elim
      | exact absurd hjk (by decide)
      | skip
    · change X.δ 1 (X.σ 0 e) = X.δ 1 (X.σ 1 e)
      have a : X.δ 1 (X.σ 0 e) = e := X.δ_comp_σ_succ_apply (0 : Fin 2) e
      have b : X.δ 1 (X.σ 1 e) = e := X.δ_comp_σ_self_apply (1 : Fin 2) e
      rw [a, b]
    · change X.δ 2 (X.σ 0 e) = X.δ 1 τ
      have a : X.δ 2 (X.σ 0 e) = X.σ 0 (X.δ 1 e) :=
        X.δ_comp_σ_of_gt_apply (n := 0) (i := 1) (j := 0) (by decide) e
      rw [a, hτ₁]
    · change X.δ 2 (X.σ 1 e) = X.δ 2 τ
      have a : X.δ 2 (X.σ 1 e) = e := X.δ_comp_σ_succ_apply (1 : Fin 2) e
      rw [a, hτ₂])
  have hω₁ : X.δ 1 ω = X.σ 0 e := hω 1 (by decide)
  have hω₂ : X.δ 2 ω = X.σ 1 e := hω 2 (by decide)
  have hω₃ : X.δ 3 ω = τ := hω 3 (by decide)
  have hg₁ : X.δ 1 (X.δ 0 τ) = X.δ 0 e := by
    have a : X.δ 0 (X.δ 2 τ) = X.δ 1 (X.δ 0 τ) :=
      X.δ_comp_δ_apply (n := 0) (i := 0) (j := 1) (by decide) τ
    rw [← a, hτ₂]
  have hg₀ : X.δ 0 (X.δ 0 τ) = X.δ 1 e := by
    have a : X.δ 0 (X.δ 1 τ) = X.δ 0 (X.δ 0 τ) :=
      X.δ_comp_δ_apply (n := 0) (i := 0) (j := 0) (by decide) τ
    have b : X.δ 0 (X.σ 0 (X.δ 1 e)) = X.δ 1 e := X.δ_comp_σ_self_apply (0 : Fin 1) _
    rw [← a, hτ₁, b]
  have hρ₂ : X.δ 2 (X.δ 0 ω) = X.δ 0 τ := by
    have a : X.δ 0 (X.δ 3 ω) = X.δ 2 (X.δ 0 ω) :=
      X.δ_comp_δ_apply (n := 1) (i := 0) (j := 2) (by decide) ω
    rw [← a, hω₃]
  have hρ₀ : X.δ 0 (X.δ 0 ω) = e := by
    have a : X.δ 0 (X.δ 1 ω) = X.δ 0 (X.δ 0 ω) :=
      X.δ_comp_δ_apply (n := 1) (i := 0) (j := 0) (by decide) ω
    have b : X.δ 0 (X.σ 0 e) = e := X.δ_comp_σ_self_apply (0 : Fin 2) e
    rw [← a, hω₁, b]
  have hρ₁ : X.δ 1 (X.δ 0 ω) = X.σ 0 (X.δ 0 e) := by
    have a : X.δ 0 (X.δ 2 ω) = X.δ 1 (X.δ 0 ω) :=
      X.δ_comp_δ_apply (n := 1) (i := 0) (j := 1) (by decide) ω
    have b : X.δ 0 (X.σ 1 e) = X.σ 0 (X.δ 0 e) :=
      X.δ_comp_σ_of_le_apply (n := 0) (i := 0) (j := 0) (by decide) e
    rw [← a, hω₂, b]
  exact ⟨{
    inv := Edge.mk (X.δ 0 τ) hg₁ hg₀
    homInvId := Edge.CompStruct.mk τ hτ₂ rfl hτ₁
    invHomId := Edge.CompStruct.mk (X.δ 0 ω) hρ₂ hρ₀ hρ₁ }⟩

end SSet

namespace CategoryTheory.SimplicialObject

/-- For a bisimplicial set `E` whose level `E _⦋1⦌` is a Kan complex, an `n`-simplex `σ` of
`E _⦋1⦌` lies in `E.invertibleOneMorphisms` if and only if each of its vertices, the image of
`σ` under a map `⦋0⦌ ⟶ ⦋n⦌`, is an invertible point (`E.IsInvertiblePoint`). So
`invertibleOneMorphisms` is the full subcomplex of `E _⦋1⦌` on the invertible points.
Catalogue: ht-def-invertible-point-of-a-segal-space. -/
theorem mem_invertibleOneMorphisms_iff_of_kanComplex (E : SimplicialObject SSet.{u})
    (hE : (E _⦋1⦌).KanComplex) (n : ℕ) (σ : (E _⦋1⦌) _⦋n⦌) :
    σ ∈ E.invertibleOneMorphisms.obj (op ⦋n⦌) ↔
      ∀ v : ⦋0⦌ ⟶ ⦋n⦌, E.IsInvertiblePoint ((E _⦋1⦌).map v.op σ) := by
  constructor
  · intro h v
    have := (h (SimplexCategory.σ 0 ≫ v)).1
    have e₁ : SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.σ (0 : Fin 1) = 𝟙 ⦋0⦌ :=
      SimplexCategory.δ_comp_σ_succ' (n := 0) (j := 1) (i := 0) rfl
    have key : (E _⦋1⦌).δ 1 ((E _⦋1⦌).map (SimplexCategory.σ 0 ≫ v).op σ) =
        (E _⦋1⦌).map v.op σ := by
      rw [SimplicialObject.δ, ← Functor.map_comp_apply, ← op_comp, ← Category.assoc, e₁,
        Category.id_comp]
    rwa [key] at this
  · intro h f
    refine ⟨?_, @SSet.isInvertibleEdge_of_kanComplex _ hE _⟩
    have := h (SimplexCategory.δ 1 ≫ f)
    rw [op_comp, Functor.map_comp_apply] at this
    exact this

end CategoryTheory.SimplicialObject
