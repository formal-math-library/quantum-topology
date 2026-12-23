/-
Colimits in the rows of the category of operators of finitely cocomplete linear categories.
-/
import Canon.HigherCat.PointedMorita
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Bicolimit.Bicategory
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Colimits.Criterion
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Compatible.Chains
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Compatible.Underlying
import Canon.Lemmas.InfinityCat.ColimitIso
import Canon.Lemmas.InfinityCat.SectionColimitFull

/-!
# Colimits in the rows

The infinity-category of finitely cocomplete linear categories and right exact functors has small
colimits, the bicolimits of the bicategory, and they are colimits in the infinity-categories with
chains of transformations as morphisms.

* `ComparisonTheorems.TCPresentation.exists_isColimitCocone_chainNerve`: a bicolimit cocone in a
  bicategory is a colimit cocone in every row.
* `ComparisonTheorems.TCPresentation.hasColimitsOfShape_underlying_rowProj`: the first row has colimits.
* `ComparisonTheorems.TCPresentation.exists_preservesColimitsOfShape_row`: they are colimits in every row.
-/

open CategoryTheory Simplicial SSet Bicategory Published2.DuskinNerve Opposite InfinityCat HigherCat
open MonoidalCategory CartesianMonoidalCategory

universe v w

noncomputable section

namespace ComparisonTheorems.TCPresentation

open Diagrams

section

variable {B : Type (v + 1)} [Bicategory.{v, v} B] {K : SSet.{v + 1}}

/-- The transformation of diagrams of chains of another length that a transformation gives. -/
def reindexTrans {l m : SimplexCategory} (f : m ⟶ l) {X Y : Diagrams K (Chains B l)} (F : X ⟶ Y) :
    (⟨Chains.reindex f X.as⟩ : Diagrams K (Chains B m)) ⟶ ⟨Chains.reindex f Y.as⟩ where
  app x := (Chains.restrict f _ _).obj (F.app x)
  naturality e := (Chains.restrict f _ _).mapIso (F.naturality e)
  naturality_comp t := congrArg (Chains.restrict f _ _).map (F.naturality_comp t)

/-- The diagram of a map to a row composed with the restriction of chains. -/
theorem homEquiv_symm_reindex {l m : SimplexCategory} (f : m ⟶ l)
    (c : K ⟶ duskinNerve (Chains B l)) :
    Diagram.homEquiv.symm (c ≫ (chainNerve B).map f.op) =
      Chains.reindex f (Diagram.homEquiv.symm c) := by
  obtain ⟨S, rfl⟩ := Diagram.homEquiv.surjective c
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_eq]
  rfl

/-- The transformation of a map to a row composed with the restriction of chains. -/
theorem IsReadAs.reindex {l m : SimplexCategory} (f : m ⟶ l)
    {c : K ⊗ Δ[1] ⟶ duskinNerve (Chains B l)} {X Y : Diagrams K (Chains B l)} {F : X ⟶ Y}
    (h : IsReadAs c F) : IsReadAs (c ≫ (chainNerve B).map f.op) (reindexTrans f F) := by
  have h : curry (Diagram.homEquiv.symm c) = cellEdge F := h
  refine (congrArg curry (homEquiv_symm_reindex f c)).trans
    ((cellEdge_map.{v + 1, v + 1, v + 1} _).symm.trans ?_)
  change cellEdge (reindexTrans f ((curry (Diagram.homEquiv.symm c)).map edge₁)) = _
  rw [h]
  rfl

/-- **A bicolimit cocone in a bicategory is a colimit cocone in every row.** -/
theorem exists_isColimitCocone_chainNerve {X : Diagrams K B} {Y : B} {c : X ⟶ const K Y}
    (hc : IsBicolimit c) :
    ∃ (h : K ⊗ Δ[1] ⟶ duskinNerve (Chains B ⦋0⦌)) (y : (duskinNerve (Chains B ⦋0⦌)) _⦋0⦌),
      ι₀ ≫ h = Diagram.homEquiv (Chains.constDiagram ⦋0⦌ X.as) ∧ IsColimitCocone h y ∧
        ∀ {l : SimplexCategory} (f : l ⟶ ⦋0⦌),
          IsColimitCocone (h ≫ (chainNerve B).map f.op) (((chainNerve B).map f.op).app _ y) := by
  obtain ⟨h, h₀, hr, h₁⟩ := (hc.constCocone ⦋0⦌).isUniversal.exists_isColimitCocone
  refine ⟨h, _, h₀, h₁, fun {l} f => ?_⟩
  have hr' : IsReadAs (h ≫ (chainNerve B).map f.op) (constCocone l c) := hr.reindex f
  obtain ⟨h₁, -⟩ := h₁
  exact (hc.constCocone l).isUniversal.isColimitCocone hr' (ι₁_comp_comp_eq_const _ h₁)

variable (hB : ∀ X : Diagrams K B, ∃ (Y : B) (c : X ⟶ const K Y), IsBicolimit c)
include hB

/-- If a bicategory has bicolimits, then every diagram in the first row has a colimit cocone that is
a colimit cocone in every row. -/
theorem exists_isColimitCocone_chainNerve_map (p : K ⟶ duskinNerve (Chains B ⦋0⦌)) :
    ∃ (h : K ⊗ Δ[1] ⟶ duskinNerve (Chains B ⦋0⦌)) (y : (duskinNerve (Chains B ⦋0⦌)) _⦋0⦌),
      ι₀ ≫ h = p ∧ IsColimitCocone h y ∧ ∀ {l : SimplexCategory} (f : l ⟶ ⦋0⦌),
        IsColimitCocone (h ≫ (chainNerve B).map f.op) (((chainNerve B).map f.op).app _ y) := by
  obtain ⟨X, rfl⟩ := Diagram.homEquiv.surjective p
  obtain ⟨X, rfl⟩ : ∃ Y, Chains.constDiagram ⦋0⦌ Y = X :=
    ⟨Chains.eval 0 X, Chains.eval_bijective.1 rfl⟩
  obtain ⟨Y, c, hc⟩ := hB ⟨X⟩
  exact exists_isColimitCocone_chainNerve hc

/-- If a bicategory has bicolimits, then its first row has colimits. -/
theorem hasColimitsOfShape_chainNerve : HasColimitsOfShape K (duskinNerve (Chains B ⦋0⦌)) := by
  intro p
  obtain ⟨h, y, h₀, h₁, -⟩ := exists_isColimitCocone_chainNerve_map hB p
  exact ⟨h, y, h₀, h₁⟩

/-- If a bicategory has bicolimits, then they are colimits in every row. -/
theorem preservesColimitsOfShape_chainNerve_map {l : SimplexCategory} (f : l ⟶ ⦋0⦌) :
    PreservesColimitsOfShape K ((chainNerve B).map f.op) := by
  have : Quasicategory ((chainNerve B).obj (op l)) :=
    inferInstanceAs (Quasicategory (duskinNerve (Chains B l)))
  refine preservesColimitsOfShape_of_exists _ fun d => ?_
  obtain ⟨h, y, h₀, h₁, h₂⟩ := exists_isColimitCocone_chainNerve_map hB d
  exact ⟨h, y, h₀, h₁, h₂ f⟩

end

variable (k : Type w)

/-- The functor from the infinity-category underlying the first row to the one underlying another
row. -/
def rowFunctor [CommRing k] {l : SimplexCategory} (f : l ⟶ ⦋0⦌) :
    (underlying (rowProj k ⦋0⦌) : SSet.{w + 2}) ⟶ (underlying (rowProj k l) : SSet.{w + 2}) :=
  inv (toUnderlying k ⦋0⦌) ≫ (chainNerve (RexCat.{w, w, w + 1} k)).map f.op ≫ toUnderlying k l

/-- The functors between the underlying infinity-categories are induced by the maps between the
rows. -/
theorem rowFunctor_comp_ι [CommRing k] {l : SimplexCategory} (f : l ⟶ ⦋0⦌) :
    rowFunctor k f ≫ (underlying (rowProj k l)).ι =
      (underlying (rowProj k ⦋0⦌)).ι ≫ (chainNerve (RexOp.{w} k)).map f.op := by
  refine (Category.assoc _ _ _).trans ((IsIso.inv_comp_eq (toUnderlying k ⦋0⦌)).2 ?_)
  exact (Category.assoc _ _ _).trans (toUnderlying_comp_map f).symm

variable [CommRing k] {K : SSet.{w + 2}} (hK : ∀ n, Small.{w} (K.obj n))
include hK

/-- Small diagrams in the bicategory of finitely cocomplete linear categories have bicolimits. -/
theorem exists_isBicolimit_of_small (X : Diagrams K (RexCat.{w, w, w + 1} k)) :
    ∃ (L : RexCat.{w, w, w + 1} k) (c : X ⟶ const K L), IsBicolimit c := by
  have := hK (op ⦋0⦌)
  have := hK (op ⦋1⦌)
  have (x y : K _⦋0⦌) : Small.{w} (Edge x y) :=
    small_of_injective (f := fun e : Edge x y => e.edge) fun _ _ => Edge.ext
  exact exists_isBicolimit X

/-- The infinity-category underlying the first row has small colimits. -/
theorem hasColimitsOfShape_underlying_rowProj :
    HasColimitsOfShape K (underlying (rowProj k ⦋0⦌) : SSet.{w + 2}) :=
  (hasColimitsOfShape_chainNerve (exists_isBicolimit_of_small k hK)).of_iso
    (asIso (toUnderlying k ⦋0⦌))

/-- The functors from the first row to the others preserve small colimits. -/
theorem preservesColimitsOfShape_rowFunctor {l : SimplexCategory} (f : l ⟶ ⦋0⦌) :
    PreservesColimitsOfShape K (rowFunctor k f) := by
  intro h y hh
  have h₁ := hh.comp_iso (asIso (toUnderlying k ⦋0⦌)).symm
  have h₂ := preservesColimitsOfShape_chainNerve_map (exists_isBicolimit_of_small k hK) f _ _ h₁
  exact h₂.comp_iso (asIso (toUnderlying k l))

/-- **Small colimits in the first row are colimits in every row.** -/
theorem exists_preservesColimitsOfShape_row (l : Fin 1 → SimplexCategory) :
    ∃ G : (underlying ((rowsProj (RexOp.proj k)).app (op (zeroIndex 1))) : SSet.{w + 2}) ⟶
        (underlying ((rowsProj (RexOp.proj k)).app (op l)) : SSet.{w + 2}),
      G ≫ (underlying ((rowsProj (RexOp.proj k)).app (op l))).ι =
        (underlying ((rowsProj (RexOp.proj k)).app (op (zeroIndex 1)))).ι ≫
          (rows (RexOp.{w} k)).map (toZero l).op ∧ PreservesColimitsOfShape K G := by
  obtain ⟨l, rfl⟩ : ∃ m, l = fun _ => m :=
    ⟨l 0, funext fun i => congrArg l (Subsingleton.elim i 0)⟩
  exact ⟨rowFunctor k (toZero (fun _ : Fin 1 => l) 0), rowFunctor_comp_ι k _,
    preservesColimitsOfShape_rowFunctor k hK _⟩

end ComparisonTheorems.TCPresentation

end
