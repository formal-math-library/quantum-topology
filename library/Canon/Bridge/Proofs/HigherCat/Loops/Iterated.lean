import Canon.Bridge.Proofs.HigherCat.Cells.Iterated
import Canon.Bridge.Proofs.HigherCat.Loops.Cast
import Canon.Lemmas.HigherCat.LoopingPath
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Loops.Peel
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Loops.Segal

/-!
# Strict loops and iterated loopings

The strict loops in `k` directions of a multi-simplicial space are the strict morphisms taken `k`
times at the successive identities, so they map to the iterated loopings of every space that
receives the space, by constant paths. The map is natural and, for an injectively fibrant
source and a levelwise weak homotopy equivalence to a space with Kan levels, a weak homotopy
equivalence at every level.

## Main definitions and results

* `HigherCat.Bridge.loopsToLooping`: the comparison.
* `HigherCat.Bridge.loopsToLooping_naturality`, `isWeakEquivalence_loopsToLooping`.
-/

universe u

open CategoryTheory Simplicial Opposite
open Canon.MultiSimplicialSpace (Hom identity mapHom loops loopsMapTo loopsOfHom)

namespace HigherCat.Bridge

open NUpleSimplicialSpace

variable {k : ℕ}

/-- With no direction to loop, renaming is reading the last direction. -/
def castInnerIso (X : NUpleSimplicialSpace.{u} (0 + 1)) :
    Canon.MultiSimplicialSpace.innerPart (k := 0) (n := 1) X (fun _ : Fin 0 => ⦋1⦌) ≅
      (castIndex (Nat.add_comm 0 1)).obj X :=
  Functor.isoWhiskerRight (NatIso.op (NatIso.ofComponents
    (F := Functor.pi' fun i : Fin (0 + 1) => Pi.eval (fun _ : Fin (1 + 0) => SimplexCategory)
      (Fin.cast (Nat.add_comm 0 1) i))
    (G := Canon.MultiSimplex.innerIncl fun _ : Fin 0 => ⦋1⦌)
    (fun K => CategoryTheory.Pi.isoMk fun i => eqToIso (by
      obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
      rfl))
    fun {K K'} g => funext fun i => by
      obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
      exact (Category.comp_id (g 0)).trans (Category.id_comp (g 0)).symm)) X

/-- A map to a space `Y` induces one from the renamed endomorphisms to the space of arrows. -/
noncomputable def castHomTo {X : NUpleSimplicialSpace.{u} (k + 1 + 1)}
    {Y : NUpleSimplicialSpace.{u} (1 + k + 1)}
    (φ : (castIndex (Nat.add_comm (k + 1) 1)).obj X ⟶ Y) {c : X.Obj} {y : Y.Obj}
    (h : objMap φ c = y) :
    (castIndex (Nat.add_comm k 1)).obj (Hom (X := X) c c) ⟶ Y.homSpace y y :=
  (castHomIso _ (Nat.add_comm (k + 1) 1) X c).inv ≫
    homTo (n := 1 + k) ((castIndex (Nat.add_comm (k + 1) 1)).obj X) c c ≫
      homSpaceMapOfEq φ h h

/-- The identity goes to the identity arrow. -/
theorem objMap_castHomTo_identity {X : NUpleSimplicialSpace.{u} (k + 1 + 1)}
    {Y : NUpleSimplicialSpace.{u} (1 + k + 1)}
    (φ : (castIndex (Nat.add_comm (k + 1) 1)).obj X ⟶ Y) {c : X.Obj} {y : Y.Obj}
    (h : objMap φ c = y) :
    objMap (castHomTo φ h) (identity (X := X) c) = Y.idHom y := by
  subst h
  exact (congrArg _ (congrArg _ (castHomIso_inv_identity _ _ X c))).trans
    ((congrArg (objMap (homSpaceMap φ c c))
      (objMap_homTo_identity (n := 1 + k)
        (X := (castIndex (Nat.add_comm (k + 1) 1)).obj X) c)).trans
      (objMap_homSpaceMap_idHom φ c))

/-- The strict loops at `c` mapped to the iterated looping at the image of `c` along a map. -/
noncomputable def loopsToLooping (k : ℕ) (X : NUpleSimplicialSpace.{u} (k + 1)) (c : X.Obj)
    (Y : NUpleSimplicialSpace.{u} (1 + k)) (φ : (castIndex (Nat.add_comm k 1)).obj X ⟶ Y)
    {y : Y.Obj} (h : objMap φ c = y) :
    loops (k := k) (n := 1) X c ⟶ iteratedLooping k Y y :=
  match k, X, c, Y, φ, y, h with
  | 0, X, c, _, φ, _, _ =>
    (Canon.MultiSimplicialSpace.loopsZeroIso X c).hom ≫ (castInnerIso X).hom ≫ φ
  | k + 1, X, c, Y, φ, y, h =>
    have := Canon.MultiSimplicialSpace.isIso_loopsOfHom (k := k) X c
    inv (loopsOfHom (k := k) X c) ≫ loopsToLooping k (Hom (X := X) c c) (identity (X := X) c)
      (Y.homSpace y y) (castHomTo φ h) (objMap_castHomTo_identity φ h)

/-- Squares of maps induce squares on the endomorphisms. -/
theorem castHomTo_naturality {X X' : NUpleSimplicialSpace.{u} (k + 1 + 1)}
    {Y Y' : NUpleSimplicialSpace.{u} (1 + k + 1)}
    (φ : (castIndex (Nat.add_comm (k + 1) 1)).obj X ⟶ Y)
    (φ' : (castIndex (Nat.add_comm (k + 1) 1)).obj X' ⟶ Y') (F : X ⟶ X') (Ψ : Y ⟶ Y')
    (w : (castIndex (Nat.add_comm (k + 1) 1)).map F ≫ φ' = φ ≫ Ψ) {c : X.Obj} {y : Y.Obj}
    {y' : Y'.Obj} (h : objMap φ c = y) (hΨ : objMap Ψ y = y')
    (h' : objMap φ' (objMap F c : X'.Obj) = y') :
    (castIndex (Nat.add_comm k 1)).map (mapHom F c c) ≫ castHomTo φ' h' =
      castHomTo φ h ≫ homSpaceMapOfEq Ψ hΨ hΨ := by
  subst h
  subst h'
  let C := (castIndex.{u} (Nat.add_comm (k + 1) 1)).map F
  unfold castHomTo
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (fun t => t ≫ homTo (n := 1 + k)
    ((castIndex (Nat.add_comm (k + 1) 1)).obj X') _ _ ≫ homSpaceMapOfEq φ' rfl rfl)
      (castHomIso_inv_naturality _ _ F c)).trans ?_
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  refine congrArg (fun t => (castHomIso (Nat.add_comm k 1) (Nat.add_comm (k + 1) 1) X c).inv ≫ t) ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _) (mapHom_comp_homTo C c c)).trans ?_
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  refine congrArg (fun t =>
    homTo (n := 1 + k) ((castIndex (Nat.add_comm (k + 1) 1)).obj X) c c ≫ t) ?_
  refine (homSpaceMap_comp C φ' c c).symm.trans ?_
  let c' : X'.Obj := Canon.MultiSimplicialSpace.Object.map F c
  have hw : objMap (φ ≫ Ψ) c = objMap φ' c' :=
    (congrArg (fun t : (castIndex _).obj X ⟶ Y' => objMap t c) w).symm
  refine Eq.trans ?_ (homSpaceMapOfEq_comp φ Ψ rfl rfl hΨ hΨ hw hw)
  have key : ∀ (G : (castIndex (Nat.add_comm (k + 1) 1)).obj X ⟶ Y') (_ : C ≫ φ' = G)
      (hG : objMap G c = objMap φ' c'),
      homSpaceMap (C ≫ φ') c c = homSpaceMapOfEq G hG hG := by
    rintro G rfl hG
    rfl
  exact key _ w hw

/-- The comparison is natural in squares of maps. -/
theorem loopsToLooping_naturality : ∀ (k : ℕ) {X X' : NUpleSimplicialSpace.{u} (k + 1)}
    {Y Y' : NUpleSimplicialSpace.{u} (1 + k)} (φ : (castIndex (Nat.add_comm k 1)).obj X ⟶ Y)
    (φ' : (castIndex (Nat.add_comm k 1)).obj X' ⟶ Y') (F : X ⟶ X') (Ψ : Y ⟶ Y'),
    (castIndex (Nat.add_comm k 1)).map F ≫ φ' = φ ≫ Ψ →
    ∀ {c : X.Obj} {c' : X'.Obj} {y : Y.Obj} {y' : Y'.Obj} (hF : objMap F c = c')
      (h : objMap φ c = y) (h' : objMap φ' c' = y') (hΨ : objMap Ψ y = y'),
      loopsMapTo (k := k) (n := 1) F hF ≫ loopsToLooping k X' c' Y' φ' h' =
        loopsToLooping k X c Y φ h ≫ iteratedLoopingMap k Ψ hΨ := by
  intro k
  induction k with
  | zero =>
    intro X X' Y Y' φ φ' F Ψ w c c' y y' hF h h' hΨ
    have e : loopsMapTo (k := 0) (n := 1) F hF ≫
          (Canon.MultiSimplicialSpace.loopsZeroIso X' c').hom ≫ (castInnerIso X').hom =
        ((Canon.MultiSimplicialSpace.loopsZeroIso X c).hom ≫ (castInnerIso X).hom) ≫
          (castIndex (Nat.add_comm 0 1)).map F :=
      NatTrans.ext (funext fun j => congrArg
        ((Canon.MultiSimplicialSpace.loopsSubcomplex (k := 0) X c j.unop).ι ≫ ·)
        (F.naturality _).symm)
    have e₁ := congrArg (· ≫ φ') e
    simp only [Category.assoc] at e₁
    refine e₁.trans ((congrArg (fun t => _ ≫ _ ≫ t) w).trans ?_)
    exact (congrArg _ (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm
  | succ k ih =>
    intro X X' Y Y' φ φ' F Ψ w c c' y y' hF h h' hΨ
    subst hF
    have := Canon.MultiSimplicialSpace.isIso_loopsOfHom (k := k) X c
    have := Canon.MultiSimplicialSpace.isIso_loopsOfHom (k := k) X'
      (Canon.MultiSimplicialSpace.Object.map F c)
    have : IsIso (loopsOfHom (k := k) X' (objMap F c)) := this
    change _ ≫ inv _ ≫ _ = (inv _ ≫ _) ≫ iteratedLoopingMap k _ _
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    rw [IsIso.eq_inv_comp]
    refine Eq.trans ?_ (ih (castHomTo φ h) (castHomTo φ' h') (mapHom F c c)
      (homSpaceMapOfEq Ψ hΨ hΨ) (castHomTo_naturality φ φ' F Ψ w h hΨ h')
      (Subtype.ext (Canon.MultiSimplicialSpace.map_degenerate F c _) :
        Canon.MultiSimplicialSpace.Object.map (mapHom F c c) (identity (X := X) c) =
          identity (X := X') (Canon.MultiSimplicialSpace.Object.map F c))
      (objMap_castHomTo_identity φ h) (objMap_castHomTo_identity φ' h') _)
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ _)
      (Canon.MultiSimplicialSpace.loopsOfHom_naturality (c := c) F)).trans ?_
    exact (Category.assoc _ _ _).trans (congrArg _ (IsIso.hom_inv_id_assoc _ _))

/-- Along a levelwise weak homotopy equivalence from an injectively fibrant space to one with Kan
levels the comparison is a weak homotopy equivalence at every level. -/
theorem isWeakEquivalence_loopsToLooping : ∀ (k : ℕ) {X : NUpleSimplicialSpace.{u} (k + 1)}
    (c : X.Obj) {Y : NUpleSimplicialSpace.{u} (1 + k)}
    (φ : (castIndex (Nat.add_comm k 1)).obj X ⟶ Y) {y : Y.Obj} (h : objMap φ c = y),
    Canon.IsInjectivelyFibrant X → (∀ K, SSet.KanComplex (Y.obj K)) →
    (∀ K, IsWeakEquivalence (φ.app K)) →
      ∀ j, IsWeakEquivalence ((loopsToLooping k X c Y φ h).app j) := by
  intro k
  induction k with
  | zero =>
    intro X c Y φ y h _ _ hφ j
    exact (isWeakEquivalence_of_isIso
      ((Canon.MultiSimplicialSpace.loopsZeroIso X c).hom.app j)).comp
        ((isWeakEquivalence_of_isIso ((castInnerIso X).hom.app j)).comp (hφ j))
  | succ k ih =>
    intro X c Y φ y h hX hY hφ j
    have := Canon.MultiSimplicialSpace.isIso_loopsOfHom (k := k) X c
    refine (isWeakEquivalence_of_isIso ((inv (loopsOfHom (k := k) X c)).app j)).comp
      (ih _ (castHomTo φ h) _ (Canon.MultiSimplicialSpace.isInjectivelyFibrant_hom c c hX)
        (kanComplex_homSpace_obj hY y y) (fun K => ?_) j)
    exact (isWeakEquivalence_of_isIso ((castHomIso _ _ X c).inv.app K)).comp
      ((isWeakEquivalence_homTo (n := 1 + k)
        (X := (castIndex (Nat.add_comm (k + 1) 1)).obj X)
        (isInjectivelyFibrant_castIndex _ hX) c c K).comp
        (isWeakEquivalence_homSpaceMapOfEq_app φ h h
          (kanComplex_castIndex_obj (Nat.add_comm (k + 1) 1)
            (Canon.IsInjectivelyFibrant.kanComplex_obj hX)) hY hφ K))

end HigherCat.Bridge
