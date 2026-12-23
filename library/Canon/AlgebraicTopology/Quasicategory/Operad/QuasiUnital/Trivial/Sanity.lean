import Canon.AlgebraicTopology.Quasicategory.Operad.QuasiUnital.Trivial

universe u

noncomputable section

namespace SSet

open CategoryTheory Limits CartesianMonoidalCategory Simplicial Opposite

variable {O : SSet.{u}}

/-- `⟨1⟩ ≠ ⟨0⟩` as vertices of `N(Fin∗)`. -/
theorem QuasiUnitalTrivialSanity.finStarVertex_one_ne_zero :
    finStarVertex.{u} 1 ≠ finStarVertex 0 := fun h =>
  absurd (show (1 : ℕ) = 0 from congrArg (fun x => x.down.obj 0) h) one_ne_zero

/-- For the identity fibration every active diagram is a weak operadic colimit (as
`…Operad.OperadicColimit.Sanity`'s `isWeakOperadicColimit_id_joinLifting`). -/
theorem QuasiUnitalTrivialSanity.isWeakOperadicColimit_id {K : SSet.{u}}
    (pO : O ⟶ finPointedNerve.{u})
    (p : rightCone K ⟶ (activeSubcategory (𝟙 O ≫ pO) : SSet.{u})) :
    IsWeakOperadicColimit pO (𝟙 O) p := by
  intro n a g _ _ hg
  have hle : Subcomplex.range (g ≫ (activeSubcategory pO).ι) ≤
      activeSubcategory (𝟙 O ≫ pO) := by
    rw [Category.id_comp]
    rintro _ _ ⟨x, rfl⟩
    exact (g.app _ x).2
  refine ⟨Subcomplex.lift _ hle, ?_, ?_⟩
  · rw [← cancel_mono (Subcomplex.ι _), Category.assoc, Subcomplex.lift_ι, hg, Category.comp_id]
  · rw [Category.comp_id, Subcomplex.lift_ι]

/-- The printed notion and the `q`-coCartesian form differ: over `Δ¹ → N(Fin∗)` constant at `⟨0⟩`
(no colour) the diagonal section of `fst : Δ¹ × Δ¹ → Δ¹` is trivial, although it carries the edge
`0 → 1`, out of a vertex over `⟨0⟩`, to `(0, 0) → (1, 1)`, which is not `fst`-coCartesian: no inert
edge reaches an object over `⟨1⟩`, so no unit-object test is posed; fails for the `q`-coCartesian
reading.
Catalogue: ht-def-trivial-algebra-object. -/
theorem isTrivialAlgebraObject_fst_diagonal :
    IsTrivialAlgebraObject (fst (Δ[1] : SSet.{u}) Δ[1]) (const (finStarVertex 0))
      (lift (𝟙 Δ[1]) (𝟙 Δ[1])) :=
  fun _ _ => ⟨rfl, fun _ _ _ h =>
    absurd h.symm QuasiUnitalTrivialSanity.finStarVertex_one_ne_zero⟩

/-- Catalogue: ht-def-trivial-algebra-object. -/
theorem not_isTrivialAlgebraObject_const :
    ¬ IsTrivialAlgebraObject (𝟙 finPointedNerve.{u}) (𝟙 _) (const (finStarVertex 1)) := by
  intro h
  have h₁ := (h (finPointedNerve.{u}.σ 0 (finStarVertex 0))
    (finPointedNerve.δ_comp_σ_succ_apply 0 _)).1
  change finPointedNerve.δ 1 ((const (finStarVertex.{u} 1)).app _ _) = finStarVertex 0 at h₁
  rw [← δ_naturality_apply] at h₁
  change finPointedNerve.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op (finStarVertex 1) = _ at h₁
  rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _), op_id,
    Functor.map_id_apply] at h₁
  exact QuasiUnitalTrivialSanity.finStarVertex_one_ne_zero h₁

/-- Degenerate case `C^⊗ = O^⊗`: for the identity fibration every section is trivial (its source
lies over `⟨0⟩` with the edge, and every diagram is an operadic `id`-colimit); fails if the
unit-object test asked for more than the identity fibration gives.
Catalogue: ht-def-trivial-algebra-object. -/
theorem isTrivialAlgebraObject_id (pO : O ⟶ finPointedNerve.{u}) :
    IsTrivialAlgebraObject (𝟙 O) pO (𝟙 O) := fun _ he =>
  ⟨he, fun _ _ _ _ _ p _ _ T _ => QuasiUnitalTrivialSanity.isWeakOperadicColimit_id pO (p ≫ T)⟩

end SSet
