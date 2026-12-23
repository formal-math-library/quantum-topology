import Canon.Bridge.Proofs.HigherCat.Loops.Gamma
import Canon.Lemmas.HigherCat.LoopingSlice

/-!
# The cells of strict loops and of iterated loopings

The comparison of the strict loops of a space with the iterated looping carries a loop to one with
the same cell, up to the names of the directions.

## Main results

* `HigherCat.Bridge.exists_loopsToLooping_toCell`
-/

universe u

open CategoryTheory Simplicial Opposite
open Canon.MultiSimplicialSpace (Hom identity homι loops loopsSubcomplex loopsOfHom)

namespace HigherCat.Bridge

open NUpleSimplicialSpace

/-- Renaming the directions respects the arrow under a strict morphism. -/
theorem exists_castHomIso_homι {m n : ℕ} (h : m = n) (h' : m + 1 = n + 1)
    (L : Fin n → SimplexCategory) :
    ∃ r : (fun i : Fin (m + 1) => (consFunctor n).obj (⦋1⦌, L) (Fin.cast h' i)) ⟶
        (Canon.MultiSimplex.cons m).obj (⦋1⦌, fun i => L (Fin.cast h i)),
      IsIso r ∧ ∀ (X : NUpleSimplicialSpace.{u} (m + 1)) (c : X.Obj),
        (castHomIso h h' X c).inv.app (op L) ≫
            (homι (X := (castIndex h').obj X) c c ≫
              (sliceIso ((castIndex h').obj X)).hom.app (op ⦋1⦌)).app (op L) =
          (homι (X := X) c c).app (op fun i => L (Fin.cast h i)) ≫ X.map r.op := by
  subst h
  exact ⟨(consIso m).inv.app (⦋1⦌, L), inferInstance, fun X c => rfl⟩

/-- The arrow under the image of a strict morphism is the image of the arrow. -/
theorem castHomTo_app_fst {k : ℕ} {X : NUpleSimplicialSpace.{u} (k + 1 + 1)}
    {Y : NUpleSimplicialSpace.{u} (1 + k + 1)}
    (φ : (castIndex (Nat.add_comm (k + 1) 1)).obj X ⟶ Y) {c : X.Obj} {y : Y.Obj}
    (h : objMap φ c = y) (L : Fin (1 + k) → SimplexCategory) :
    (castHomTo φ h).app (op L) ≫ hoPullback.fst _ _ =
      ((castHomIso (Nat.add_comm k 1) (Nat.add_comm (k + 1) 1) X c).inv.app (op L) ≫
        (homι (X := (castIndex (Nat.add_comm (k + 1) 1)).obj X) c c ≫
          (sliceIso ((castIndex (Nat.add_comm (k + 1) 1)).obj X)).hom.app (op ⦋1⦌)).app (op L)) ≫
        φ.app (op ((consFunctor _).obj (⦋1⦌, L))) := by
  have h₁ : (homSpaceMapOfEq φ h h).app (op L) ≫ hoPullback.fst _ _ =
      hoPullback.fst _ _ ≫ φ.app (op ((consFunctor _).obj (⦋1⦌, L))) := by
    dsimp only [homSpaceMapOfEq, hoPullbackFunctor.map]
    exact hoPullback.map_fst _ _ _ _ _
  have h₂ : (homTo (n := 1 + k) ((castIndex (Nat.add_comm (k + 1) 1)).obj X) c c).app (op L) ≫
      hoPullback.fst _ _ = (homι (X := (castIndex (Nat.add_comm (k + 1) 1)).obj X) c c ≫
        (sliceIso ((castIndex (Nat.add_comm (k + 1) 1)).obj X)).hom.app (op ⦋1⦌)).app (op L) :=
    hoPullback.lift_fst (homι_sliceIso_ends_app (n := 1 + k)
      (X := (castIndex (Nat.add_comm (k + 1) 1)).obj X) c c (op L))
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) h₁).trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) h₂))))).trans (Category.assoc _ _ _).symm)

/-- The cell of the looping given by a strict loop is the cell of the strict loop. -/
theorem exists_loopsToLooping_toCell (j : Fin 1 → SimplexCategory) : ∀ k : ℕ,
    ∃ α : (fun i : Fin (k + 1) => loopIndex k j (Fin.cast (Nat.add_comm k 1) i)) ⟶
        (Canon.MultiSimplex.innerIncl (n := 1) fun _ : Fin k => ⦋1⦌).obj j,
      IsIso α ∧ ∀ (X : NUpleSimplicialSpace.{u} (k + 1)) (c : X.Obj)
        (Y : NUpleSimplicialSpace.{u} (1 + k)) (φ : (castIndex (Nat.add_comm k 1)).obj X ⟶ Y)
        (y : Y.Obj) (h : objMap φ c = y),
        (loopsToLooping k X c Y φ h).app (op j) ≫ iteratedLooping.toCell k Y y j =
          (loopsSubcomplex (k := k) (n := 1) X c j).ι ≫ X.map α.op ≫
            φ.app (op (loopIndex k j)) := by
  intro k
  induction k with
  | zero =>
    exact ⟨(CategoryTheory.Pi.isoMk (fun i => eqToIso (by
      obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
      rfl)) : (fun i : Fin (0 + 1) => loopIndex 0 j (Fin.cast (Nat.add_comm 0 1) i)) ≅
        (Canon.MultiSimplex.innerIncl (n := 1) fun _ : Fin 0 => ⦋1⦌).obj j).hom, inferInstance,
      fun X c Y φ y h => Category.comp_id _⟩
  | succ k ih =>
      obtain ⟨α, hα, ih⟩ := ih
      obtain ⟨r, hr, hcast⟩ := exists_castHomIso_homι.{u} (Nat.add_comm k 1)
        (Nat.add_comm (k + 1) 1) (loopIndex k j)
      let s := (Canon.MultiSimplicialSpace.innerInclSuccIso k).app j
      let a := ((Functor.curry.obj (Canon.MultiSimplex.cons (k + 1))).obj ⦋1⦌).map α
      refine ⟨r ≫ a ≫ s.inv, (asIso r ≪≫ ((Functor.curry.obj
        (Canon.MultiSimplex.cons (k + 1))).obj ⦋1⦌).mapIso (asIso α) ≪≫ s.symm).isIso_hom,
        fun X c Y φ y h => ?_⟩
      have := Canon.MultiSimplicialSpace.isIso_loopsOfHom (k := k) X c
      refine (cancel_epi ((loopsOfHom (k := k) X c).app (op j))).1 ?_
      have e₁ : (loopsOfHom (k := k) X c).app (op j) ≫
          (loopsToLooping (k + 1) X c Y φ h).app (op j) =
          (loopsToLooping k (Hom (X := X) c c) (identity (X := X) c)
            (Y.homSpace y y) (castHomTo φ h) (objMap_castHomTo_identity φ h)).app (op j) := by
        rw [← NatTrans.comp_app]
        exact congrArg (fun t => NatTrans.app t (op j)) (IsIso.hom_inv_id_assoc _ _)
      have e₂ := congrArg (· ≫ hoPullback.fst _ _) (ih (Hom (X := X) c c) (identity (X := X) c)
        (Y.homSpace y y) (castHomTo φ h) _ (objMap_castHomTo_identity φ h))
      have e₃ := castHomTo_app_fst φ h (loopIndex k j)
      rw [hcast X c] at e₃
      have e₄ : X.map s.hom.op ≫ X.map (r ≫ a ≫ s.inv).op = X.map a.op ≫ X.map r.op :=
        (X.map_comp _ _).symm.trans ((congrArg X.map (Quiver.Hom.unop_inj
          ((Category.assoc _ _ _).trans (congrArg (r ≫ ·) ((Category.assoc _ _ _).trans
            ((congrArg (a ≫ ·) s.inv_hom_id).trans (Category.comp_id _))))))).trans
              (X.map_comp _ _))
      have e₅ : (Hom (X := X) c c).map α.op ≫ (homι (X := X) c c).app (op fun i =>
          loopIndex k j (Fin.cast (Nat.add_comm k 1) i)) =
          (homι (X := X) c c).app (op ((Canon.MultiSimplex.innerIncl (n := 1)
            fun _ : Fin k => ⦋1⦌).obj j)) ≫ X.map a.op := (homι (X := X) c c).naturality α.op
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e₁).trans ?_)
      refine (Category.assoc _ _ _).symm.trans (e₂.trans ?_)
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) e₃))).trans ?_)
      refine SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun σ => ?_
      have h₅ := ConcreteCategory.congr_hom (NatTrans.congr_app e₅ l) σ.1
      have h₄ := ConcreteCategory.congr_hom (NatTrans.congr_app e₄ l)
        (((homι (X := X) c c).app _).app l σ.1)
      exact congrArg ((φ.app _).app l) ((congrArg ((X.map r.op).app l) h₅).trans h₄.symm)

end HigherCat.Bridge
