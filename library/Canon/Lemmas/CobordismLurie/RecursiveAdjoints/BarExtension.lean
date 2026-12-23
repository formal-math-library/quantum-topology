import Canon.CobordismLurie.HomotopyBicategory
import Canon.HigherCat.Duals
import Canon.HigherCat.Extension
import Canon.Lemmas.CobordismLurie.HomotopyBicategory.DoubleNerve
import Canon.Lemmas.HigherCat.AdjunctionUnit
import Canon.Lemmas.HigherCat.BarComplete
import Canon.Lemmas.HigherCat.BarGammaInvertible
import Canon.Lemmas.HigherCat.ConstantSegal
import Canon.Lemmas.HigherCat.ExtensionFoldSegal
import Canon.Lemmas.HigherCat.HoArrow
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# A symmetric monoidal 3-category with one 1-morphism

The double bar construction of a commutative monoid `A`, regarded with only identity
3-morphisms, has one object, one 1-morphism and the elements of `A` as 2-morphisms. Every
1-morphism of its homotopy bicategory has both adjoints. When `0` is the only element with an
inverse it is complete, as is every bar construction regarded one dimension higher.

## Main results

* `CobordismLurie.isCompleteNFoldSegal_barGamma_extension`
* `CobordismLurie.isSymmetricMonoidalComplete_barGamma_two_extension`
* `CobordismLurie.admitsAdjoints_one_deloopingSpace_barGamma_two_extension`
* `CobordismLurie.exists_adjunctions_barGamma_two_extension`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace

namespace CobordismLurie

/-- A complete n-fold Segal space stays complete with a constant last direction. -/
theorem isCompleteNFoldSegal_extension {n : ℕ} {X : NUpleSimplicialSpace.{u} n}
    (h : IsCompleteNFoldSegal X) : IsCompleteNFoldSegal X.extension := by
  refine ⟨isNFoldSegal_extension h.2.1 h.1, fun _ => h.2.1 _, fun i k => ?_⟩
  refine Fin.lastCases ?_ (fun i => ?_) i
  · have e : sliceFunctor (Fin.last n) (zeroAfter (Fin.last n) k) ⋙ initFunctor n =
        (Functor.const SimplexCategory).obj (Fin.init (zeroAfter (Fin.last n) k)) :=
      Functor.pi_ext _ _ fun j => (if_neg (Fin.castSucc_lt_last j).ne :
        (if j.castSucc = Fin.last n then 𝟭 SimplexCategory
          else (Functor.const SimplexCategory).obj (zeroAfter (Fin.last n) k j.castSucc)) = _)
    change IsCompleteSegalSpace
      ((sliceFunctor (Fin.last n) (zeroAfter (Fin.last n) k) ⋙ initFunctor n).op ⋙ X)
    generalize Fin.init (zeroAfter (Fin.last n) k) = l at e
    rw [e, show ((Functor.const SimplexCategory).obj l).op ⋙ X =
      (Functor.const SimplexCategoryᵒᵖ).obj (X.obj (op l)) from
        CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => by simp]
    exact (isCompleteSegalSpace_const_iff _).2 (h.2.1 _)
  · have e : sliceFunctor i.castSucc (zeroAfter i.castSucc k) ⋙ initFunctor n =
        sliceFunctor i (zeroAfter i (Fin.init k)) :=
      congrArg Functor.pi' (funext fun j => by
        show (if j.castSucc = i.castSucc then 𝟭 SimplexCategory
            else (Functor.const SimplexCategory).obj (zeroAfter i.castSucc k j.castSucc)) = _
        simp [zeroAfter, Fin.castSucc_inj, Fin.init])
    change IsCompleteSegalSpace
      ((sliceFunctor i.castSucc (zeroAfter i.castSucc k) ⋙ initFunctor n).op ⋙ X)
    rw [e]
    exact h.2.2 i _

variable (A : Type u) [AddCommMonoid A]

/-- When only `0` has an inverse, the values of a bar construction regarded one dimension higher
are complete. -/
theorem isCompleteNFoldSegal_barGamma_extension (hA : ∀ x y : A, x + y = 0 → x = 0) (k : ℕ)
    (m : SegalGamma) :
    IsCompleteNFoldSegal
      (((barGamma k).obj (AddCommMonCat.of A) ⋙ extensionFunctor k).obj m) :=
  isCompleteNFoldSegal_extension
    ((bar_isCompleteNFoldSegal (k := k) (A := Fin m → A) fun _ _ h => funext fun i =>
      hA _ _ (congrFun h i)).of_iso (barGammaObjIso A m).symm)

/-- When only `0` has an inverse, the double bar construction with identity 3-morphisms is a
symmetric monoidal complete 3-fold Segal space. -/
theorem isSymmetricMonoidalComplete_barGamma_two_extension
    (hA : ∀ x y : A, x + y = 0 → x = 0) :
    IsSymmetricMonoidalComplete ((barGamma 2).obj (AddCommMonCat.of A) ⋙ extensionFunctor 2) := by
  have h := fun m : SegalGamma => isCompleteNFoldSegal_barGamma_extension A hA 2 m
  exact ⟨⟨fun m => (h m).1,
    fun m l => (isSymmetricMonoidal_barGamma (k := 2) A).2 m ((initFunctor 2).op.obj l)⟩, h⟩

/-- Read in a first direction that keeps the entry of the objects, the bar construction of this
symmetric monoidal 3-category admits adjoints for 1-morphisms: it has one object. -/
theorem admitsAdjoints_one_deloopingSpace_barGamma_two_extension
    (F : (Fin 1 → SimplexCategory) ⥤ (Fin 3 → SimplexCategory))
    (hF : ∀ k, ((F.obj k) 0).len = (k 0).len) :
    AdmitsAdjoints 1 (deloopingSpace (((barGamma 2).obj (AddCommMonCat.of A) ⋙
      extensionFunctor 2) ⋙ (Functor.whiskeringLeft _ _ SSet.{u}).obj F.op)) := fun f => by
  let Y := (deloopingSpace (((barGamma 2).obj (AddCommMonCat.of A) ⋙
    extensionFunctor 2) ⋙ (Functor.whiskeringLeft _ _ SSet.{u}).obj F.op)).cells 1
  have hY : Subsingleton (((Y _⦋1⦌) _⦋0⦌) _⦋0⦌) :=
    barGamma.subsingleton_obj (A := A) (k := 2) _ (i := 0) ((hF _).trans rfl)
  let x : ((Y _⦋0⦌) _⦋0⦌) _⦋0⦌ := fun _ => 0
  obtain rfl : f = degenerateSimplex Y 1 x := hY.elim _ _
  exact ⟨⟨_, exists_simplex_edges_degenerateSimplex Y x
    (unitCounitCell_degenerateSimplex x) 1 2 2 3⟩,
    ⟨_, exists_simplex_edges_degenerateSimplex Y x
    (unitCounitCell_degenerateSimplex x) 1 2 2 3⟩⟩

/-- The only 1-morphism of the homotopy bicategory is an identity, so it is adjoint to itself on
both sides. -/
theorem exists_adjunctions_barGamma_two_extension
    {hX : IsNFoldSegal
      (((barGamma 2).obj (AddCommMonCat.of A) ⋙ extensionFunctor 2).obj (1 : ℕ))}
    (a b : HomotopyBicategory _ hX) (f : a ⟶ b) :
    (∃ l : b ⟶ a, Nonempty (Bicategory.Adjunction l f)) ∧
      ∃ r : b ⟶ a, Nonempty (Bicategory.Adjunction f r) := by
  obtain rfl : a = b := congrArg HomotopyBicategory.mk
    ((barGamma.subsingleton_obj (A := A) (k := 2) 1 (i := 0) rfl).elim a.obj b.obj)
  have hs : Subsingleton (a ⟶ a) := ⟨fun p q => by
    obtain ⟨p⟩ := p; obtain ⟨q⟩ := q
    exact congrArg HomotopyBicategory.homMk
      ((subsingleton_homSpace_obj _ a.obj a.obj (op (zeroIndex 2))
        (hasConstantPaths_of_subsingleton fun _ =>
          barGamma.subsingleton_obj (A := A) (k := 2) 1 (i := 0) rfl)
        ((NatTrans.mono_iff_mono_app _).2 fun j => (CategoryTheory.mono_iff_injective _).2
          fun s t _ => (barGamma.subsingleton_obj (A := A) (k := 2) 1 (i := 1) rfl).elim s t)
        (op ⦋0⦌)).elim p q)⟩
  obtain rfl := hs.elim f (𝟙 a)
  exact ⟨⟨_, ⟨Bicategory.Adjunction.id a⟩⟩, ⟨_, ⟨Bicategory.Adjunction.id a⟩⟩⟩

end CobordismLurie
