import Canon.InfinityCat.AlgebraObjects
import Canon.Lemmas.ChainFactorization.JoinFamiliesMaps
import Canon.Lemmas.InfinityCat.UnitalLifts.AlgebrasWithUnit
import Canon.Lemmas.InfinityCat.CommutativeModules.FamiliesOver

/-!
# Homotopies between algebras

A commutative algebra is a functor from pointed finite sets, and a homotopy of such functors is a
map of algebras.

## Main results

* `AdditionalLemmas.exists_algebraEdge`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat

namespace AdditionalLemmas

variable {X : SSet.{u}} {q : X ⟶ NFin.{u}}

/-- **A homotopy between algebras over pointed finite sets is a map of algebras.** -/
theorem exists_algebraEdge {A T : (commutativeAlgebras q) _⦋0⦌} (H : NFin.{u} ⊗ Δ[1] ⟶ X)
    (hq : H ≫ q = fst _ _) (h₀ : ι₀ ≫ H = algebraSection q A) (h₁ : ι₁ ≫ H = algebraSection q T) :
    ∃ ε : Edge A T, (lift (𝟙 _) (SSet.const (NFin.pt 1)) ≫ algebraEval q).app _ ε.edge =
      SSet.yonedaEquiv (lift (SSet.const (NFin.pt 1)) (𝟙 Δ[1]) ≫ H) := by
  have hv (i : Fin 2) : (MonoidalClosed.curry H).app _ (stdSimplex.obj₀Equiv.symm i) =
      ![A.1, T.1] i := by
    refine (homVertexEquiv _ _).symm.injective ((homVertexEquiv_symm_app_curry _ _).trans ?_)
    fin_cases i
    exacts [h₀, h₁]
  let φ : Δ[1] ⟶ (commutativeAlgebras q : SSet.{u}) :=
    Subcomplex.lift (MonoidalClosed.curry H) (le_inf
      (range_le_fibre _ _ _ ((MonoidalClosed.curry_natural_right _ _).symm.trans
        ((congrArg MonoidalClosed.curry (hq.trans ((Category.comp_id _).symm.trans
          (ChainFactorization.JoinFam.uncurry_const (T := Δ[1]) (𝟙 NFin.{u})).symm))).trans
            (MonoidalClosed.curry_uncurry _))))
      (range_le_fullSubcomplex _ fun v => by
        obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
        rw [hv]
        fin_cases i
        · exact (vertex_mem_fullSubcomplex_iff _).1 A.2.2
        · exact (vertex_mem_fullSubcomplex_iff _).1 T.2.2))
  have hδ {i j : Fin 2} (h : (Δ[1] : SSet.{u}).δ i (SSet.yonedaEquiv (𝟙 Δ[1])) =
      stdSimplex.obj₀Equiv.symm j) : (commutativeAlgebras q : SSet.{u}).δ i (SSet.yonedaEquiv φ) =
        φ.app _ (stdSimplex.obj₀Equiv.symm j) := by
    rw [← h, SSet.δ_naturality_apply, ← SSet.yonedaEquiv_comp, Category.id_comp]
  refine ⟨Edge.mk (SSet.yonedaEquiv φ) ((hδ stdSimplex_δ_one_id).trans (Subtype.ext (hv 0)))
    ((hδ stdSimplex_δ_zero_id).trans (Subtype.ext (hv 1))), ?_⟩
  have hφ : φ ≫ (operadAlgebras (𝟙 NFin.{u}) q).ι = MonoidalClosed.curry H := Subcomplex.lift_ι _ _
  have e : φ ▷ NFin.{u} ≫ algebraEval q = lift (snd _ _) (fst _ _) ≫ H := by
    rw [algebraEval, ← Category.assoc, comp_lift, whiskerRight_snd, whiskerRight_fst_assoc,
      hφ, ← lift_whiskerLeft, Category.assoc, ← MonoidalClosed.uncurry_eq,
      MonoidalClosed.uncurry_curry]
  change _ = SSet.yonedaEquiv (lift (𝟙 _) (SSet.const (NFin.pt 1)) ≫ lift (snd _ _) (fst _ _) ≫ H)
  rw [← e]
  exact (SSet.yonedaEquiv_comp _ _).symm

end AdditionalLemmas
