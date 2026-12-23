import Canon.ChainFactorization.HigherCentre
import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.FullSubcomplex

/-!
# Functors symmetric monoidal in each of two variables

A functor of two variables over the smash product is in
`ChainFactorization.FunBitensor` when it sends pairs of coCartesian edges to coCartesian edges.
It is enough to look at one variable at a time, the other one being held at a vertex.

## Main results

* `Checks.FunctorsOfTwoVariables.mem_funBitensor_iff`: one variable at a time, where identities and
  composites are coCartesian.
* `Checks.FunctorsOfTwoVariables.mem_funBitensor_iff_of_innerFibration`: in particular for inner
  fibrations.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial SSet InfinityCat ChainFactorization

namespace Checks.FunctorsOfTwoVariables

variable {C D V : SSet.{u}} {r : C ⟶ NFin.{u}} {p : D ⟶ NFin.{u}} {q : V ⟶ NFin.{u}}

/-- Let the identities of both variables and the composites of coCartesian edges of the target be
coCartesian.  A functor of two variables over the smash product sends pairs of coCartesian edges to
coCartesian edges exactly when it does so in each variable, the other one being held at a vertex. -/
theorem mem_funBitensor_iff (hC : ∀ x, IsCoCartesianEdge r (C.σ 0 x))
    (hD : ∀ y, IsCoCartesianEdge p (D.σ 0 y))
    (hV : ∀ t : V _⦋2⦌, IsCoCartesianEdge q (V.δ 2 t) → IsCoCartesianEdge q (V.δ 0 t) →
      IsCoCartesianEdge q (V.δ 1 t))
    (G : C ⊗ D ⟶ V) (hG : G ≫ q = smashProj r p) :
    homVertexEquiv _ V G ∈ (FunBitensor r p q).obj _ ↔
      (∀ (e : C _⦋1⦌) (y : D _⦋0⦌), IsCoCartesianEdge r e →
        IsCoCartesianEdge q (G.app _ (e, D.σ 0 y))) ∧
      ∀ (x : C _⦋0⦌) (e : D _⦋1⦌), IsCoCartesianEdge p e →
        IsCoCartesianEdge q (G.app _ (C.σ 0 x, e)) := by
  have key : homVertexEquiv _ V G ∈ (FunBitensor r p q).obj _ ↔ ∀ (e : C _⦋1⦌) (e' : D _⦋1⦌),
      IsCoCartesianEdge r e → IsCoCartesianEdge p e' → IsCoCartesianEdge q (G.app _ (e, e')) := by
    refine ⟨fun h => ?_, fun h => ⟨(vertex_mem_fibre_iff _ _ _).2
      (congrArg (homVertexEquiv (C ⊗ D) NFin.{u}) hG), (vertex_mem_fullSubcomplex_iff _).2 ?_⟩⟩
    · have h' := (vertex_mem_fullSubcomplex_iff _).1 h.2
      rwa [Set.mem_ofPred_eq, Equiv.symm_apply_apply] at h'
    · rwa [Set.mem_ofPred_eq, Equiv.symm_apply_apply]
  rw [key]
  refine ⟨fun h => ⟨fun e y he => h e _ he (hD y), fun x e he => h _ e (hC x) he⟩,
    fun ⟨h₁, h₂⟩ e e' he he' => ?_⟩
  let t : (C ⊗ D) _⦋2⦌ := (C.σ 1 e, D.σ 0 e')
  have t₂ : (C ⊗ D).δ 2 t = (e, D.σ 0 (D.δ 1 e')) :=
    Prod.ext (δ_comp_σ_succ_apply (S := C) 1 e)
      (δ_comp_σ_of_gt_apply (S := D) (i := (1 : Fin 2)) (j := 0) (by decide) e')
  have t₁ : (C ⊗ D).δ 1 t = (e, e') :=
    Prod.ext (δ_comp_σ_self_apply (S := C) 1 e) (δ_comp_σ_succ_apply (S := D) 0 e')
  have t₀ : (C ⊗ D).δ 0 t = (C.σ 0 (C.δ 0 e), e') :=
    Prod.ext (δ_comp_σ_of_le_apply (S := C) (i := (0 : Fin 2)) (j := 0) (by decide) e)
      (δ_comp_σ_self_apply (S := D) 0 e')
  have h := hV (G.app _ t)
  rw [← δ_naturality_apply, ← δ_naturality_apply, ← δ_naturality_apply, t₂, t₁, t₀] at h
  exact h (h₁ e _ he) (h₂ _ e' he')

/-- For inner fibrations, in particular for symmetric monoidal ∞-categories, a functor of two
variables over the smash product is symmetric monoidal in each exactly when it sends the coCartesian
edges of each variable, the other one being held at a vertex, to coCartesian edges. -/
theorem mem_funBitensor_iff_of_innerFibration (hr : InnerFibration r) (hp : InnerFibration p)
    (hq : InnerFibration q) (G : C ⊗ D ⟶ V) (hG : G ≫ q = smashProj r p) :
    homVertexEquiv _ V G ∈ (FunBitensor r p q).obj _ ↔
      (∀ (e : C _⦋1⦌) (y : D _⦋0⦌), IsCoCartesianEdge r e →
        IsCoCartesianEdge q (G.app _ (e, D.σ 0 y))) ∧
      ∀ (x : C _⦋0⦌) (e : D _⦋1⦌), IsCoCartesianEdge p e →
        IsCoCartesianEdge q (G.app _ (C.σ 0 x, e)) := by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  exact mem_funBitensor_iff (isCoCartesianEdge_σ hr) (isCoCartesianEdge_σ hp)
    (IsCoCartesianEdge.long_of_triangle hq) G hG

end Checks.FunctorsOfTwoVariables
