import Canon.Lemmas.AlgebraicTopology.FirstVertexPath
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.CategoryTheory.Abelian.FunctorCategory

/-!
# Elements of the normalised chains of a simplicial functor to modules

At every object the normalised chains of a simplicial functor to modules are the values killed by
all faces but the zeroth.

## Main results

* `CategoryTheory.SimplicialObject.exists_mooreSimplex_eq`
* `CategoryTheory.SimplicialObject.mooreSimplex_app_injective`
-/

universe w v v' u'

open CategoryTheory Limits Simplicial AlgebraicTopology

noncomputable section

namespace CategoryTheory.SimplicialObject

variable {k : Type v} [Ring k] {J : Type u'} [Category.{v'} J]
  (Y : SimplicialObject (J ⥤ ModuleCat.{w} k))

/-- The values killed by all faces but the zeroth, as a functor. -/
def hornValues (n : ℕ) : J ⥤ ModuleCat.{w} k where
  obj j := ModuleCat.of k
    (⨅ i : Fin (n + 1), LinearMap.ker ((Y.δ i.succ).app j).hom :
      Submodule k ((Y _⦋n + 1⦌).obj j))
  map f := ModuleCat.ofHom (((Y _⦋n + 1⦌).map f).hom.restrict fun x hx => by
    simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hx ⊢
    intro i
    have h := congr($((Y.δ i.succ).naturality f) x)
    exact h.trans ((congrArg ((Y _⦋n⦌).map f) (hx i)).trans (map_zero ((Y _⦋n⦌).map f).hom)))
  map_id _ := ModuleCat.hom_ext (LinearMap.ext fun x =>
    Subtype.ext (congr($((Y _⦋n + 1⦌).map_id _) x.1)))
  map_comp f g := ModuleCat.hom_ext (LinearMap.ext fun x =>
    Subtype.ext (congr($((Y _⦋n + 1⦌).map_comp f g) x.1)))

/-- The inclusion of these values. -/
def hornValuesIncl (n : ℕ) : hornValues Y n ⟶ Y _⦋n + 1⦌ where
  app _ := ModuleCat.ofHom (Submodule.subtype _)
  naturality _ _ _ := rfl

/-- A value killed by all faces but the zeroth is a normalised chain. -/
theorem exists_mooreSimplex_eq {n : ℕ} (j : J) (y : (Y _⦋n + 1⦌).obj j)
    (hy : ∀ i : Fin (n + 1), (Y.δ i.succ).app j y = 0) :
    ∃ x, (mooreSimplex Y (n + 1)).app j x = y := by
  have hf : ∀ i : Fin (n + 1), hornValuesIncl Y n ≫ Y.δ i.succ = 0 := fun i =>
    NatTrans.ext (funext fun j' => ModuleCat.hom_ext (LinearMap.ext fun x =>
      LinearMap.mem_ker.1 ((Submodule.mem_iInf _).1 x.2 i)))
  refine ⟨(toMoore Y (hornValuesIncl Y n) (factors_objX Y _ hf)).app j
    ⟨y, (Submodule.mem_iInf _).2 hy⟩, ?_⟩
  exact congr(($(toMoore_simplex Y (hornValuesIncl Y n) (factors_objX Y _ hf))).app j
    (⟨y, (Submodule.mem_iInf _).2 hy⟩ : (hornValues Y n).obj j))

/-- A normalised chain is determined by its simplex. -/
theorem mooreSimplex_app_injective (n : ℕ) (j : J) :
    Function.Injective ((mooreSimplex Y n).app j) :=
  (ModuleCat.mono_iff_injective _).1 inferInstance

end CategoryTheory.SimplicialObject

end
