/-
The endomorphism of a sheet that a sheet with filled wells gives.
-/
import Canon.Lemmas.CircleCore.Fillers.GridFillers
import Canon.Lemmas.CircleCore.Labels.Sheets
import Canon.Lemmas.CircleCore.StrictGrids

/-!
# Long edges of sheets with filled wells

A sheet whose wells are filled by states is an endomorphism of the sheet without wells: it is read
from its lowest to its highest level.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open scoped Prod

noncomputable section

namespace AdditionalLemmas.CircleCore

section Point

variable {n : ℕ} {R : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)} (x : (R.obj (1 : ℕ)).Obj)

/-- The index of a cell in a grid. -/
abbrev cellIndex (a b : SimplexCategoryᵒᵖ) (k : (Fin n → SimplexCategory)ᵒᵖ) :
    (Fin (n + 2) → SimplexCategory)ᵒᵖ :=
  op ((consFunctor (n + 1)).obj (a.unop, (consFunctor n).obj (b.unop, k.unop)))

/-- The maps of indices that structure maps of grids give. -/
theorem exists_grids_map_app {i j : SegalGamma × SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ} (φ : i ⟶ j)
    (k : (Fin n → SimplexCategory)ᵒᵖ) : ∃ g : cellIndex i.2.1 i.2.2 k ⟶ cellIndex j.2.1 j.2.2 k,
      ((grids R).map φ).app k = (R.map φ.1).app _ ≫ (R.obj j.1).map g :=
  ⟨_, (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((R.obj j.1).map_comp _ _).symm)⟩

/-- Constant cells are degeneracies. -/
theorem constAt_app (a b : SimplexCategoryᵒᵖ) (W : NUpleSimplicialSpace.{u} n)
    (k : (Fin n → SimplexCategory)ᵒᵖ) : (constAt x (𝟙 _) a b W).app k =
      SSet.const (((R.obj (1 : ℕ)).map (toZero (cellIndex a b k).unop).op).app (op ⦋0⦌) x) := by
  refine (congrArg ((toPoint W).app k ≫ ·) (SSet.const_comp _ _)).trans
    ((SSet.comp_const _ _).trans (congrArg SSet.const ?_))
  obtain ⟨g, hg⟩ := exists_grids_map_app (R := R) (i := ((1 : ℕ), op ⦋0⦌, op ⦋0⦌))
    (j := ((1 : ℕ), a, b)) (𝟙 _ ×ₘ (SimplexCategory.const a.unop ⦋0⦌ 0).op ×ₘ
      (SimplexCategory.const b.unop ⦋0⦌ 0).op) k
  have h : (toZero (cellIndex (op ⦋0⦌) (op ⦋0⦌) k).unop).op ≫ g =
      (toZero (cellIndex a b k).unop).op :=
    Quiver.Hom.unop_inj (hom_zeroIndex_ext _ _)
  rw [← h, (R.obj (1 : ℕ)).map_comp]
  let y := ((R.obj (1 : ℕ)).map (toZero (cellIndex (op ⦋0⦌) (op ⦋0⦌) k).unop).op).app (op ⦋0⦌) x
  exact (congrArg (fun t => t.app (op ⦋0⦌) y) hg).trans (congrArg (fun t =>
    ((R.obj (1 : ℕ)).map g).app (op ⦋0⦌) ((t.app _).app (op ⦋0⦌) y)) (R.map_id (1 : ℕ)))

end Point

variable {n : ℕ} {R : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 3)} {x : (R.obj (1 : ℕ)).Obj}
  {a b : SimplexCategory} {W : NUpleSimplicialSpace.{u} (n + 1)}

/-- A map to cells with lines `x` in both directions, as a map to strict grids. -/
def toStrictGrids (f : W ⟶ (grids R).obj ((1 : ℕ), op a, op b))
    (h₀ : ∀ v : ⦋0⦌ ⟶ a, f ≫ (grids R).map (𝟙 _ ×ₘ v.op ×ₘ 𝟙 _) = constAt x (𝟙 _) _ _ _)
    (h₁ : ∀ w : ⦋0⦌ ⟶ b, f ≫ (grids R).map (𝟙 _ ×ₘ 𝟙 _ ×ₘ w.op) = constAt x (𝟙 _) _ _ _) :
    W ⟶ strictGrids x a b :=
  strictGrids.lift f
    (fun v M => (congrArg (fun t => f.app M ≫ t.app M) (grids_map_first _ _ _).symm).trans
      ((congrArg (fun t => t.app M) (h₀ (SimplexCategory.const ⦋0⦌ a v))).trans
        (constAt_app x (op ⦋0⦌) (op b) W M)))
    fun v M => (congrArg (fun t => f.app M ≫ t.app M) (grids_map_second _ _ _).symm).trans
      ((congrArg (fun t => t.app M) (h₁ (SimplexCategory.const ⦋0⦌ b v))).trans
        (constAt_app x (op a) (op ⦋0⦌) W M))

variable (x a b) in
/-- The underlying cells of strict grids, as cells over `⟨1⟩`. -/
def gridCells : strictGrids x a b ⟶ (grids R).obj ((1 : ℕ), op a, op b) :=
  strictGrids.ι a b

instance : Mono (gridCells x a b) :=
  inferInstanceAs (Mono (strictGrids.ι a b))

@[reassoc]
theorem toStrictGrids_comp (f : W ⟶ (grids R).obj ((1 : ℕ), op a, op b)) (h₀ h₁) :
    toStrictGrids (x := x) f h₀ h₁ ≫ gridCells x a b = f :=
  rfl

/-- The underlying cells of faces of strict grids. -/
@[reassoc]
theorem map_comp_gridCells {a' b' : SimplexCategory} (φ : a' ⟶ a) (ψ : b' ⟶ b) :
    strictGrids.map φ ψ ≫ gridCells x a' b' =
      gridCells x a b ≫ (grids R).map (𝟙 _ ×ₘ φ.op ×ₘ ψ.op) := by
  have h (m : SegalGamma) : 𝟙 m ×ₘ φ.op ×ₘ ψ.op =
      (𝟙 m ×ₘ φ.op ×ₘ 𝟙 (op b)) ≫ (𝟙 m ×ₘ 𝟙 (op a') ×ₘ ψ.op) :=
    Prod.ext (Category.comp_id _).symm
      (Prod.ext (Category.comp_id _).symm (Category.id_comp _).symm)
  rw [h, Functor.map_comp, grids_map_first, grids_map_second]
  exact strictGrids.map_ι φ ψ

namespace filledWells

variable {b : ℕ}

/-- The lowest level of the whole sheet is the plain line. -/
theorem whole_low : whole x a b ≫ (grids R).map (𝟙 _ ×ₘ 𝟙 _ ×ₘ vertices (b + 2) 0) =
    constAt x (𝟙 _) _ _ _ := by
  refine Eq.trans ?_ (map_comp_map_eq_constAt (label_comp_step SegalGamma.fold _) (beside_low x a b)
    (insertion_comp_fold 0))
  rw [beside_fold, Category.assoc, ← Functor.map_comp]
  exact congrArg (fun g => whole x a b ≫ (grids R).map g)
    (Prod.ext rfl (Prod.ext rfl rfl))

/-- **The endomorphism of the plain sheet** that a sheet with filled wells gives. -/
def long : (filledWells b).space x a ⟶ strictGrids x a ⦋1⦌ :=
  toStrictGrids (whole x a b ≫ (grids R).map (𝟙 _ ×ₘ 𝟙 _ ×ₘ (SimplexCategory.diag (b + 2)).op))
    (fun v => map_comp_map_eq_constAt (face_comp_line _ _ _) (whole_wall x a b v)
      (Category.comp_id _))
    fun w => by
      have h (i : Fin 2) (j : Fin (b + 3)) (hj : (SimplexCategory.diag (b + 2)).toOrderHom i = j) :
          (whole x a b ≫ (grids R).map (𝟙 _ ×ₘ 𝟙 _ ×ₘ (SimplexCategory.diag (b + 2)).op)) ≫
            (grids R).map (𝟙 _ ×ₘ 𝟙 _ ×ₘ (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op) =
              whole x a b ≫ (grids R).map (𝟙 _ ×ₘ 𝟙 _ ×ₘ vertices (b + 2) j) := by
        subst hj
        rw [Category.assoc, ← Functor.map_comp]
        exact congrArg (fun g => whole x a b ≫ (grids R).map g)
          (Prod.ext (Category.comp_id _) (Prod.ext (Category.comp_id _) rfl))
      rw [SimplexCategory.eq_const_of_zero w]
      generalize w.toOrderHom 0 = i
      fin_cases i
      · exact (h 0 0 rfl).trans (whole_low)
      · exact (h 1 (Fin.last _) rfl).trans (whole_top x a b)

@[reassoc]
theorem long_comp : long ≫ gridCells x a ⦋1⦌ =
    whole x a b ≫ (grids R).map (𝟙 _ ×ₘ 𝟙 _ ×ₘ (SimplexCategory.diag (b + 2)).op) :=
  rfl

end filledWells

end AdditionalLemmas.CircleCore

end
