import Canon.AlgebraicTopology.Quasicategory.Opposite
import Canon.Lemmas.ComplementaryLemmas.TwoCategory.ConstantSquares

/-!
# Squares whose vertical 1-morphisms are identities

Let `X` be a simplicial set whose simplices are determined by their vertices, as for the nerve of a
partially ordered set. The squares in `X` whose vertical 1-morphisms are identities form the
bisimplicial space `(m, n) ↦ X_n`, so that `X` is universal for maps from them to squares.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
open SimplicialObject

namespace ComplementaryLemmas.TwoCategory

section

variable {J : Type} [SmallCategory J]

theorem Homotopic.comp_left {F F' G : J ⥤ SSet.{u}} (r : F' ⟶ F) {f g : F ⟶ G}
    (h : Homotopic f g) : Homotopic (r ≫ f) (r ≫ g) := by
  induction h with
  | rel f g h =>
    obtain ⟨H, hH⟩ := h
    exact .rel _ _ ⟨r ≫ H,
      fun j => ⟨congrArg (r.app j ≫ ·) (hH j).1, congrArg (r.app j ≫ ·) (hH j).2⟩⟩
  | refl f => exact .refl _
  | symm f g _ h => exact .symm _ _ h
  | trans f g k _ _ h h' => exact .trans _ _ _ h h'

end

variable {X : SSet.{u}} {E : SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ ⥤ SSet.{u}}
  (r : CategoryTheory.Prod.snd SimplexCategoryᵒᵖ SimplexCategoryᵒᵖ ⋙ discrete X ≅ E)

/-- If `E` is the bisimplicial space `(m, n) ↦ X_n`, every map from `E` to the squares of `T` comes
from a map `X ⟶ T`. -/
theorem exists_map_of_iso {T : SimplicialObject SSet.{u}} (v : E ⟶ squares.obj T) :
    ∃ φ : discrete X ⟶ T, (r.inv ≫ constantSquares X) ≫ squares.map φ = v :=
  ⟨extend (𝟭 _) (r.hom ≫ v), by
    rw [Category.assoc, constantSquares_comp_extend, Iso.inv_hom_id_assoc]⟩

theorem homotopic_of_iso {T : SimplicialObject SSet.{u}} (φ ψ : discrete X ⟶ T)
    (h : Homotopic ((r.inv ≫ constantSquares X) ≫ squares.map φ)
      ((r.inv ≫ constantSquares X) ≫ squares.map ψ)) :
    Homotopic (J := SimplexCategoryᵒᵖ) φ ψ := by
  have h' := (h.comp_left r.hom).extend
  simp only [Category.assoc, Iso.hom_inv_id_assoc, extend_constantSquares_comp] at h'
  exact h'

namespace GraySimplex

variable {m n q : SimplexCategory}

/-- The objects of `[m] ⊛ [n]` are given by their row and their column. -/
theorem ext_point {s t : GraySimplex m n ⦋0⦌ q} (hr : s.row = t.row) (hc : s.col = t.col) : s = t :=
  GraySimplex.ext hr hc (funext fun l => funext fun c =>
    ((s.le_col_last l c).antisymm (s.col_zero_le l c)).trans
      ((congrArg (fun f => f.toOrderHom 0) hc).trans
        ((t.col_zero_le l c).antisymm (t.le_col_last l c))))

variable (m n) in
/-- The vertical 1-morphism from the first row to the row `i` in the column `j`. -/
def vertical (i : Fin (m.len + 1)) (j : Fin (n.len + 1)) : GraySimplex m n ⦋1⦌ ⦋0⦌ where
  row := SimplexCategory.Hom.mk ⟨fun a => if a = 0 then 0 else i, fun a b h => by
    dsimp only
    split_ifs with h₁ h₂
    · exact le_rfl
    · exact Fin.zero_le _
    · exact absurd ((Fin.zero_le a).antisymm (h.trans_eq ‹_›)).symm h₁
    · exact le_rfl⟩
  col := SimplexCategory.const _ n j
  height _ _ := j
  height_mono _ _ _ _ := le_rfl
  height_anti _ _ _ _ := le_rfl
  col_zero_le _ _ := le_rfl
  le_col_last _ _ := le_rfl
  height_le _ _ _ _ := le_rfl
  le_height _ _ _ _ := le_rfl

end GraySimplex

section

variable {adm : ((discrete X) _⦋1⦌) _⦋0⦌ → Prop} (hσ : ∀ x : X _⦋0⦌, adm (X.σ 0 x))

/-- The squares of `X` that ignore the rows have identities as vertical 1-morphisms. -/
noncomputable def pairRow (m n : SimplexCategory) :
    (discrete X).obj (op n) ⟶ (pairSubcomplex (discrete X) adm m n : SSet.{u}) :=
  SSet.Subcomplex.lift (rowSquare X m n) (by
    rintro k _ ⟨x, rfl⟩ i s hs
    have h : ((squares.obj (discrete X)).obj (op m, op n)).map i.op ((rowSquare X m n).app k x) =
        (rowSquare X m n).app (op ⦋0⦌) x :=
      (NatTrans.naturality_apply (rowSquare X m n) i.op x).symm
    have h' :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (rowSquare_squareValue X s) (op ⦋0⦌)) x
    have hc : s.col = SimplexCategory.σ (0 : Fin 1) ≫
        SimplexCategory.const ⦋0⦌ n (s.col.toOrderHom 0) := by
      refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun a => ?_))
      rcases Fin.exists_fin_two.1 ⟨a, rfl⟩ with rfl | rfl
      · rfl
      · exact hs.symm
    rw [h]
    refine (congrArg adm (h'.trans ?_)).mpr (hσ (X.map (SimplexCategory.const ⦋0⦌ n
      (s.col.toOrderHom 0)).op x))
    change X.map s.col.op x = X.map (SimplexCategory.σ (0 : Fin 1)).op (X.map _ x)
    rw [← ConcreteCategory.comp_apply, ← X.map_comp, ← op_comp, ← hc])

variable (hadm : ∀ α : X _⦋1⦌, adm α → X.δ 1 α = X.δ 0 α)

include hadm in
/-- A square of `X` with identities as vertical 1-morphisms has the same objects in all rows. -/
theorem squareValue_restrict_vertical {m n : SimplexCategory} (i : Fin (m.len + 1))
    (j : Fin (n.len + 1)) :
    (pairSubcomplex (discrete X) adm m n).ι ≫ squareValue (discrete X)
        ((GraySimplex.vertical m n i j).restrict (SimplexCategory.δ 1)) =
      (pairSubcomplex (discrete X) adm m n).ι ≫ squareValue (discrete X)
        ((GraySimplex.vertical m n i j).restrict (SimplexCategory.δ 0)) := by
  rw [← squareValue_map, ← squareValue_map]
  ext k ⟨σ, hσ⟩
  have h := hadm _ (hσ (SimplexCategory.const ⦋0⦌ k.unop 0) (GraySimplex.vertical m n i j) rfl)
  rw [NatTrans.naturality_apply (squareValue (discrete X) (GraySimplex.vertical m n i j))] at h
  exact h

variable (hX : ∀ (n : SimplexCategory) (x y : X.obj (op n)),
  (∀ i, X.map (SimplexCategory.const ⦋0⦌ n i).op x = X.map (SimplexCategory.const ⦋0⦌ n i).op y) →
    x = y)

include hadm hX in
/-- A square of `X` with identities as vertical 1-morphisms has the same values in all rows. -/
theorem squareValue_eq_of_col {m n p : SimplexCategory} {s t : GraySimplex m n p ⦋0⦌}
    (h : s.col = t.col) :
    (pairSubcomplex (discrete X) adm m n).ι ≫ squareValue (discrete X) s =
      (pairSubcomplex (discrete X) adm m n).ι ≫ squareValue (discrete X) t := by
  have key (s : GraySimplex m n p ⦋0⦌) (i : Fin (p.len + 1)) :
      (pairSubcomplex (discrete X) adm m n).ι ≫ squareValue (discrete X) s ≫
          (discrete X).map (SimplexCategory.const ⦋0⦌ p i).op =
        (pairSubcomplex (discrete X) adm m n).ι ≫ squareValue (discrete X)
          ((GraySimplex.vertical m n 0 (s.col.toOrderHom i)).restrict (SimplexCategory.δ 1)) := by
    rw [squareValue_map]
    have h₁ : s.restrict (SimplexCategory.const ⦋0⦌ p i) = (GraySimplex.vertical m n
        (s.row.toOrderHom i) (s.col.toOrderHom i)).restrict (SimplexCategory.δ 0) :=
      GraySimplex.ext_point (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => rfl)))
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => rfl)))
    have h₂ : (GraySimplex.vertical m n 0 (s.col.toOrderHom i)).restrict (SimplexCategory.δ 1) =
        (GraySimplex.vertical m n (s.row.toOrderHom i)
          (s.col.toOrderHom i)).restrict (SimplexCategory.δ 1) := by
      refine GraySimplex.ext_point
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun a => ?_)))
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => rfl)))
      obtain rfl : a = 0 := Subsingleton.elim (α := Fin 1) _ _
      rfl
    rw [h₁, h₂, squareValue_restrict_vertical hadm]
  ext k σ
  refine hX p _ _ fun i => ?_
  have h₃ := (key s i).trans ((congrArg (fun f : p ⟶ n => (pairSubcomplex (discrete X) adm m n).ι ≫
    squareValue (discrete X) ((GraySimplex.vertical m n 0 (f.toOrderHom i)).restrict
      (SimplexCategory.δ 1))) h).trans (key t i).symm)
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h₃ k) σ

/-- The squares in `X` whose vertical 1-morphisms are identities are the strings of horizontal
1-morphisms. -/
noncomputable def pairRowIso (m n : SimplexCategory) :
    (discrete X).obj (op n) ≅ (pairSubcomplex (discrete X) adm m n : SSet.{u}) where
  hom := pairRow hσ m n
  inv := (pairSubcomplex (discrete X) adm m n).ι ≫
    squareValue (discrete X) (GraySimplex.chain m n)
  hom_inv_id := (rowSquare_squareValue X (GraySimplex.chain m n)).trans ((discrete X).map_id _)
  inv_hom_id := by
    refine (cancel_mono (pairSubcomplex (discrete X) adm m n).ι).1 ?_
    refine squares_hom_ext_discrete X fun p s => ?_
    have h : (pairSubcomplex (discrete X) adm m n).ι ≫
        squareValue (discrete X) (GraySimplex.chain m n) ≫ (discrete X).map s.col.op =
          (pairSubcomplex (discrete X) adm m n).ι ≫ squareValue (discrete X) s := by
      rw [squareValue_map]
      exact squareValue_eq_of_col hadm hX (Category.comp_id _)
    rw [← rowSquare_squareValue] at h
    exact h

/-- The same, for the bisimplicial space that defines the universal adjointable (∞,2)-category. -/
noncomputable def pairSquaresIso :
    CategoryTheory.Prod.snd SimplexCategoryᵒᵖ SimplexCategoryᵒᵖ ⋙ discrete X ≅
      (vertOpFunctor SSet.{u}).obj (pairSquares (twoOpFunctor.obj (discrete X)) adm) :=
  NatIso.ofComponents (fun d => pairRowIso hσ hadm hX d.1.unop d.2.unop) fun {d d'} f => by
    refine (cancel_mono (pairSubcomplex (discrete X) adm d'.1.unop d'.2.unop).ι).1 ?_
    exact (constantSquares X).naturality (X := (SimplexCategory.rev.op.obj d.1, d.2))
      (Y := (SimplexCategory.rev.op.obj d'.1, d'.2)) (SimplexCategory.rev.op.map f.1, f.2)

end

end ComplementaryLemmas.TwoCategory
