import Canon.Lemmas.ComplementaryLemmas.GridSpectra.Limits
import Canon.Lemmas.InfinityCat.FunctorColimit
import Canon.Lemmas.InfinityCat.Stable.SquareEquivalence

/-!
# Restriction of spectrum objects along maps of the grid

Restriction along a monotone map of `ℤ × ℤ` that keeps the complement of the diagonal and carries
the squares on the diagonal to transposed squares takes spectrum objects to spectrum objects.

## Main definitions and results

* `ComplementaryLemmas.restrictDiagrams`: restriction of diagrams along a family of maps.
* `ComplementaryLemmas.gridMap_comp_mem_stabilization`: restriction of spectrum objects.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open MonoidalClosed (curry pre)
open FoundationalLemmas.Spectrification

noncomputable section

namespace ComplementaryLemmas

variable {K W X : SSet.{u}}

/-- Diagrams restricted along a family of maps of the shape. -/
def restrictDiagrams (H : K ⊗ W ⟶ K) (X : SSet.{u}) : W ⊗ (ihom K).obj X ⟶ (ihom K).obj X :=
  curry (lift ((_ ◁ fst _ _) ≫ H) (snd _ _ ≫ snd _ _) ≫ (ihom.ev _).app X)

/-- A member of the family is restriction along a map. -/
theorem lift_const_restrictDiagrams (H : K ⊗ W ⟶ K) (v : W _⦋0⦌) :
    lift (const v) (𝟙 _) ≫ restrictDiagrams H X = (pre (lift (𝟙 _) (const v) ≫ H)).app X := by
  refine MonoidalClosed.uncurry_injective ?_
  have h := uncurry_comp_pre (lift (𝟙 _) (const v) ≫ H) (𝟙 ((ihom K).obj X))
  rw [Category.id_comp] at h
  rw [h, MonoidalClosed.uncurry_natural_left, restrictDiagrams, MonoidalClosed.uncurry_curry,
    MonoidalClosed.uncurry_eq]
  rfl

/-- The values of the restrictions of a diagram. -/
theorem restrictDiagrams_app_vertex (H : K ⊗ W ⟶ K) (v : W _⦋0⦌) (F : ((ihom K).obj X) _⦋0⦌) :
    (restrictDiagrams H X).app (op ⦋0⦌) (v, F) =
      diagramVertex ((lift (𝟙 _) (const v) ≫ H) ≫ homOfVertex F) := by
  rw [← SSet.pre_app_diagramVertex, diagramVertex_homOfVertex_eq]
  refine (congrArg ((restrictDiagrams H X).app (op ⦋0⦌)) (Prod.ext (SSet.const_app_vertex v F).symm
    rfl : (v, F) = (lift (const v) (𝟙 ((ihom K).obj X))).app _ F)).trans ?_
  exact congrArg (fun φ : (ihom K).obj X ⟶ _ ↦ φ.app _ F) (lift_const_restrictDiagrams H v)

/-- Maps to the grid are determined by their vertices. -/
theorem grid_hom_ext {Y : SSet.{u}} {f g : Y ⟶ nerve (ULift.{u} (ℤ × ℤ))}
    (h : ∀ {d} (s : Y.obj d) l, ((f.app d s).obj l).down = ((g.app d s).obj l).down) : f = g :=
  NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun s => gridChain_ext (h s))

/-- A monotone map that carries the squares on the diagonal to transposed squares. -/
theorem squareMap_comp_gridMap {f : ℤ × ℤ → ℤ × ℤ} (hf : Monotone f) {c : ℤ}
    (hc : ∀ (k : ℤ) (a b : Fin 2), f (k + (a : ℤ), k + (b : ℤ)) = (k + c + b, k + c + a))
    (k : ℤ) : squareMap.{u} k ≫ gridMap hf = squareTransposition ≫ squareMap (k + c) :=
  grid_hom_ext fun s l => (congrArg f (stageSquare_obj k s l)).trans ((hc k _ _).trans
    (stageSquare_obj (k + c) (squareTransposition.app _ s) l).symm)

variable [Quasicategory X]

/-- **Restriction of spectrum objects** along a monotone map of the grid that keeps the complement
of the diagonal and transposes the squares on the diagonal. -/
theorem gridMap_comp_mem_stabilization {f : ℤ × ℤ → ℤ × ℤ} (hf : Monotone f)
    (hne : ∀ p : ℤ × ℤ, p.1 ≠ p.2 → (f p).1 ≠ (f p).2) {c : ℤ}
    (hc : ∀ (k : ℤ) (a b : Fin 2), f (k + (a : ℤ), k + (b : ℤ)) = (k + c + b, k + c + a))
    {F : nerve (ULift.{u} (ℤ × ℤ)) ⟶ X}
    (hF : diagramVertex F ∈ (stabilization X).obj (op ⦋0⦌)) :
    diagramVertex (gridMap hf ≫ F) ∈ (stabilization X).obj (op ⦋0⦌) := by
  rw [mem_stabilization_iff, homOfVertex_diagramVertex_eq] at hF ⊢
  refine ⟨fun i j hij => ?_, fun k => ?_⟩
  · have h : (gridMap.{u} hf).app _ (gridVertex (i, j)) = gridVertex (f (i, j)) :=
      gridChain_ext fun _ => rfl
    rw [NatTrans.comp_app_apply, h]
    exact hF.1 _ _ (hne (i, j) hij)
  · rw [← Category.assoc, squareMap_comp_gridMap hf hc, Category.assoc,
      isPullbackSquare_transposition_iff]
    exact hF.2 (k + c)

end ComplementaryLemmas
