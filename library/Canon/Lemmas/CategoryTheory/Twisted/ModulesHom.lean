/-
The morphisms to an object, as a contravariant functor on twisted complexes.
-/
import Canon.Lemmas.CategoryTheory.Twisted.Modules
import Canon.Lemmas.ChainFactorization.DerivedExtension.Pushforward

/-!
# Morphisms to an object

For a monoidal dg functor `F`, the extension of `a ↦ Hom (F a, b)` to twisted complexes is the
functor `X ↦ Hom (F X, b)`.

## Main definitions

* `ChainFactorization.ContravariantFunctor.homValue`: the comparison, an isomorphism.

## Main results

* `ChainFactorization.ContravariantFunctor.homValue_d`,
  `ChainFactorization.ContravariantFunctor.homValue_act`: it is natural and commutes with the
  differentials.
-/

universe t u

noncomputable section

namespace CategoryTheory

open ChainDGCategory

theorem Twisted.diff_apply_of_twist_eq_zero {R C : Type*} [CommRing R] [Category* C]
    [Preadditive C] [Linear R C] [ChainDGCategory R C] {X Y : Twisted R C} (hY : Y.twist = 0)
    {n : ℤ} {f : X.obj ⟶ Y.obj} (hf : f ∈ homDeg X.obj Y.obj n) :
    diff X Y f = d X.obj Y.obj f - n.negOnePow • (X.twist ≫ f) := by
  rw [diff_apply hf, hY, Limits.comp_zero, add_zero]

end CategoryTheory

namespace ChainFactorization.ContravariantFunctor

open CategoryTheory ChainDGCategory DerivedExtension Sums

variable {K : Type u} [CommRing K] {A : Type u} [Category.{u} A] [Preadditive A] [Linear K A]
  [ChainDGCategory K A] [DGSymmetricMonoidalCategory K A] {B : Type u} [Category.{u} B]
  [Preadditive B] [Linear K B] [ChainDGCategory K B] [DGSymmetricMonoidalCategory K B]
  {F : DGSymmetricMonoidalFunctor K A B} {b : B}

section Sums

variable {Z : Shifted A} {X Y : Sums.{t} K (Shifted A)}

variable (F b X) in
/-- A family of morphisms to `b`, as a matrix. -/
def column : (∀ i, (homFunctor F b).shifted.obj (X.obj i)) ≃ₗ[K]
    Mat (mapObj (Shifted.map F.toFunctor) X) (of (⟨b, 0⟩ : Shifted B)) :=
  { LinearMap.piMap fun i => single (R := K) (Z := (Shifted.map F.toFunctor).obj (X.obj i))
      (of (⟨b, 0⟩ : Shifted B)) PUnit.unit with
    invFun f i := f i PUnit.unit
    left_inv x := funext fun i => single_apply_self (R := K) (Y := of (⟨b, 0⟩ : Shifted B))
      (Z := (Shifted.map F.toFunctor).obj (X.obj i)) PUnit.unit (x i)
    right_inv f := funext fun i => row_ext fun j => single_apply_self (R := K)
      (Z := (Shifted.map F.toFunctor).obj (X.obj i)) (Y := of (⟨b, 0⟩ : Shifted B)) j (f i j) }

theorem column_apply (x : ∀ i, (homFunctor F b).shifted.obj (X.obj i)) (i : X.ι) (j : PUnit) :
    column F b X x i j = x i :=
  single_apply_self (R := K) (Z := (Shifted.map F.toFunctor).obj (X.obj i))
    (Y := of (⟨b, 0⟩ : Shifted B)) j (x i)

theorem map_column_familyDeg (n : ℤ) : ((homFunctor F b).shifted.familyDeg X n).map
    (column F b X).toLinearMap = matDeg _ _ n := by
  rw [Submodule.map_equiv_eq_comap_symm]
  refine Submodule.ext fun f => mem_familyDeg.trans (forall_congr' fun i => ?_)
  change f i PUnit.unit ∈ homDeg (F.obj (X.obj i).obj) b (n + (X.obj i).shift) ↔
    ∀ j, f i j ∈ homDeg (F.obj (X.obj i).obj) b (n + ((X.obj i).shift - 0))
  rw [sub_zero]
  exact ⟨fun h _ => h, fun h => h _⟩

theorem map_column_boundedFamilies : ((homFunctor F b).shifted.boundedFamilies X).map
    (column F b X).toLinearMap = bounded _ _ :=
  (Submodule.map_iSup _ _).trans (iSup_congr map_column_familyDeg)

theorem column_rowAct (r : Row Z X) (x : ∀ i, (homFunctor F b).shifted.obj (X.obj i)) (j : PUnit) :
    mul (R := K) (column F b X x) (rowMap (Shifted.map F.toFunctor) X r) j =
      (homFunctor F b).shifted.rowAct X r x := by
  refine row_induction (R := K) (S := fun _ => ⊤) (P := fun r => mul (R := K) (column F b X x)
    (rowMap (Shifted.map F.toFunctor) X r) j = (homFunctor F b).shifted.rowAct X r x)
    (fun _ => Submodule.mem_top) ?_ (fun r r' h h' => ?_) fun i a _ => ?_
  · simp only [map_zero, LinearMap.zero_apply, DirectSum.zero_apply]
    rfl
  · simp only [map_add, LinearMap.add_apply, DirectSum.add_apply, h, h']
    rfl
  · rw [rowMap_single, rowAct_single]
    refine (congrArg (fun y : Row _ (of (⟨b, 0⟩ : Shifted B)) => y j)
      (mul_single (R := K) (column F b X x) i ((Shifted.map F.toFunctor).map a))).trans ?_
    exact congrArg (F.map a ≫ ·) (column_apply x i j)

theorem column_matAct (f : Mat X Y) (y : ∀ i, (homFunctor F b).shifted.obj (Y.obj i)) :
    column F b X ((homFunctor F b).shifted.matAct X Y f y) =
      fun i => mul (R := K) (column F b Y y) (rowMap (Shifted.map F.toFunctor) Y (f i)) := by
  refine funext fun i => row_ext fun j => ?_
  have h := column_apply ((homFunctor F b).shifted.matAct X Y f y) i j
  exact h.trans (column_rowAct (f i) y j).symm

theorem column_d (x : ∀ i, (homFunctor F b).shifted.obj (X.obj i)) :
    column F b X (LinearMap.piMap (fun i => (homFunctor F b).shifted.d (X.obj i)) x) =
      fun i => rowD (R := K) _ _ (column F b X x i) := by
  refine funext fun i => row_ext fun j => ?_
  rw [column_apply, rowD_apply, column_apply]
  exact (Shifted.d_zero (R := K) (x i)).symm

end Sums

variable {X Y : TwistedComplexes.{t} K A}

variable (F b X) in
/-- The extension of `a ↦ Hom (F a, b)` to twisted complexes consists of morphisms to `b`. -/
def homValue : (homFunctor F b).twistedComplexes.obj X ≃ₗ[K]
    ((TwistedComplexes.map F).obj X ⟶ (TwistedComplexes.inclusion K B).obj b) :=
  (column F b X.obj).ofSubmodules _ _ map_column_boundedFamilies

theorem homValue_mem {n : ℤ} {x : (homFunctor F b).twistedComplexes.obj X}
    (hx : x ∈ (homFunctor F b).twistedComplexes.deg X n) : homValue F b X x ∈ homDeg _ _ n :=
  (map_column_familyDeg n).le ⟨x.1, hx, rfl⟩

theorem homValue_act (φ : X ⟶ Y) (x : (homFunctor F b).twistedComplexes.obj Y) :
    homValue F b X ((homFunctor F b).twistedComplexes.act φ x) =
      (TwistedComplexes.map F).map φ ≫ homValue F b Y x :=
  Subtype.ext (column_matAct φ.1 x.1)

theorem homValue_d (x : (homFunctor F b).twistedComplexes.obj X) :
    homValue F b X ((homFunctor F b).twistedComplexes.d X x) = d _ _ (homValue F b X x) := by
  induction x using obj_induction with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | homogeneous n x hx =>
    have h₁ := twistedD_apply (M := (homFunctor F b).shifted.sums) hx
    have h₂ := Twisted.diff_apply_of_twist_eq_zero (X := (TwistedComplexes.map F).obj X)
      (Y := (TwistedComplexes.inclusion K B).obj b) (f := homValue F b X x) rfl (homValue_mem hx)
    refine Subtype.ext ((congrArg (column F b X.obj) (congrArg Subtype.val h₁)).trans
      (Eq.trans ?_ (congrArg Subtype.val h₂).symm))
    exact (map_sub (column F b X.obj) _ _).trans (congrArg₂ (· - ·) (column_d x.1)
      ((map_negOnePow_smul (column F b X.obj).toLinearMap n _).trans
        (congrArg (n.negOnePow • ·) (column_matAct X.twist.1 x.1))))

end ChainFactorization.ContravariantFunctor
