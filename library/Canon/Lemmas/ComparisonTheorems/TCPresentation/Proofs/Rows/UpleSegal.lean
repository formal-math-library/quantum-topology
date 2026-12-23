/-
Composite algebras in the rows of a bicategory.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Rows.AlgRows

/-!
# Composite algebras in the rows of a bicategory

* `ComparisonTheorems.TCPresentation.isNUpleSegal_of_isAlgRows_rows`: composite algebras in the rows of a
  symmetric monoidal bicategory form uple Segal spaces.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat HigherCat.Bridge
open Published2.DuskinNerve
open InfinityCat hiding sliceFunctor

universe w v u

namespace ComparisonTheorems.TCPresentation

variable (B : Type u) [Bicategory.{w, v} B]

/-- Every object of a row is the image of one of the row at `(0, …, 0)`. -/
theorem isIso_imageRowIncl_app (l : (Fin 1 → SimplexCategory)ᵒᵖ) :
    IsIso ((imageRowIncl (rows B)).app l) := by
  have h : SSet.Subcomplex.range (𝟙 ((rows B).obj l)) ≤
      InfinityCat.fullSubcomplex _ (imageObjects (rows B) l) := by
    refine range_le_fullSubcomplex _ fun y => ?_
    obtain ⟨x, rfl⟩ := exists_cellVertex_eq (B := Chains B (l.unop 0)) y
    exact ⟨_, chainNerve_map_cellVertex (B := B) ((toZero l.unop) 0) x⟩
  exact ⟨SSet.Subcomplex.lift (𝟙 _) h, rfl, rfl⟩

/-- The rows of a bicategory satisfy the Segal condition. -/
theorem isHomotopyPullback_coreMap_rows (i : Fin 1) (l : Fin 1 → SimplexCategory) (p q : ℕ)
    (K : SSet.{max u v w}) : IsHomotopyPullback
      (InfinityCat.coreMap ((ihom K).map ((rows B).map ((sliceFunctor i l).map
        (@SimplexCategory.subinterval (p + q) 0 p (by omega))).op)))
      (InfinityCat.coreMap ((ihom K).map ((rows B).map ((sliceFunctor i l).map
        (@SimplexCategory.subinterval (p + q) p q le_rfl)).op)))
      (InfinityCat.coreMap ((ihom K).map ((rows B).map ((sliceFunctor i l).map
        (SimplexCategory.const ⦋0⦌ ⦋p⦌ (Fin.last p))).op)))
      (InfinityCat.coreMap ((ihom K).map ((rows B).map ((sliceFunctor i l).map
        (SimplexCategory.const ⦋0⦌ ⦋q⦌ 0)).op))) := by
  obtain rfl : i = 0 := Subsingleton.elim _ _
  exact isHomotopyPullback_coreMap_chainNerve B p q K

/-- Composite algebras in the rows of a bicategory form uple Segal spaces if the rows are symmetric
monoidal and compatible with geometric realizations. -/
theorem isNUpleSegal_of_isAlgRows_rows {B : Type u} [Bicategory.{w, v} B]
    {π : rows B ⟶ (Functor.const _).obj NFin.{max u v w}} {n : ℕ} (hn : 1 ≤ n)
    (hπ : ∀ l, InfinityCat.IsSymmetricMonoidal (π.app l))
    (hdeg : ∀ (l : Fin 1 → SimplexCategory) (e : ((rows B).obj (op (zeroIndex 1))) _⦋1⦌),
      IsCoCartesianEdge (π.app (op (zeroIndex 1))) e →
        IsCoCartesianEdge (π.app (op l)) (((rows B).map (toZero l).op).app _ e))
    (hc : IsCompatibleRows (nerve (DeltaCat.{max u v w} 1)ᵒᵖ) π)
    {Y : SegalGamma ⥤ NUpleSimplicialSpace.{max u v w} (n + 1 + 1)} (hY : IsAlgRows π n Y)
    (k : SegalGamma) : IsNUpleSegal (Y.obj k) :=
  isNUpleSegal_of_isAlgRows hn hπ hdeg (isIso_imageRowIncl_app B) hc
    (fun l K => isHomotopyPullback_diag_coreMap_const B (l 0).len K)
    (isHomotopyPullback_coreMap_rows B) hY k

end ComparisonTheorems.TCPresentation
