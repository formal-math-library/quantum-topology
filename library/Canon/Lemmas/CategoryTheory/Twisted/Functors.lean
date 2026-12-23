/-
Twisted complexes and dg functors.
-/
import Canon.Lemmas.CategoryTheory.Twisted.Complexes
import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# Functors of twisted complexes

A dg functor acts on formal shifts, on formal direct sums and on twisted objects.

## Main definitions

* `CategoryTheory.IsDGFunctor`: a linear functor keeps degrees and commutes with the differentials.
* `CategoryTheory.Shifted.map`, `CategoryTheory.Sums.map`, `CategoryTheory.Twisted.map`: the
  functors between formal shifts, formal direct sums and twisted objects.
-/

universe t w v₁ v₂ u₁ u₂

noncomputable section

namespace CategoryTheory

open ChainDGCategory
open scoped DirectSum

variable {R : Type w} [CommRing R]
  {A : Type u₁} [Category.{v₁} A] [Preadditive A] [Linear R A] [ChainDGCategory R A]
  {B : Type u₂} [Category.{v₂} B] [Preadditive B] [Linear R B] [ChainDGCategory R B]

/-- A linear functor between dg categories that keeps degrees and commutes with differentials. -/
class IsDGFunctor (F : A ⥤ B) : Prop extends F.Additive, F.Linear R where
  map_mem : ∀ {X Y : A} {n : ℤ} {f : X ⟶ Y}, f ∈ homDeg X Y n →
    F.map f ∈ homDeg (F.obj X) (F.obj Y) n
  map_d : ∀ {X Y : A} (f : X ⟶ Y), F.map (d X Y f) = d (F.obj X) (F.obj Y) (F.map f)

variable (F : A ⥤ B) [IsDGFunctor F]

/-- The functor between formal shifts. -/
@[simps]
def Shifted.map : Shifted A ⥤ Shifted B where
  obj X := ⟨F.obj X.obj, X.shift⟩
  map f := F.map f
  map_id X := F.map_id X.obj
  map_comp f g := F.map_comp f g

instance : IsDGFunctor (Shifted.map F) where
  map_add := F.map_add
  map_smul f r := F.map_smul (R := R) r f
  map_mem hf := IsDGFunctor.map_mem (F := F) hf
  map_d {X Y} f := (F.map_smul (R := R) _ (d X.obj Y.obj f)).trans
    (congrArg _ (IsDGFunctor.map_d (F := F) f))

namespace Sums

variable {Z Z' : A} {X Y : Sums.{t} R A}

variable (Y) in
/-- The values of a functor at the summands. -/
abbrev mapObj : Sums.{t} R B := ⟨Y.ι, fun j => F.obj (Y.obj j)⟩

variable (Y) in
/-- The map of rows. -/
def rowMap : Row Z Y →ₗ[R] Row (F.obj Z) (mapObj F Y) := DirectSum.lmap fun _ => F.mapLinearMap R

theorem rowMap_single (j : Y.ι) (a : Z ⟶ Y.obj j) :
    rowMap F Y (single Y j a) = single (mapObj F Y) j (F.map a) := by
  classical
  exact DirectSum.lmap_lof _ _ _

theorem rowMap_precomp (a : Z' ⟶ Z) (r : Row Z Y) :
    rowMap F Y (precomp Y a r) = precomp (mapObj F Y) (F.map a) (rowMap F Y r) :=
  row_ext fun _ => F.map_comp _ _

theorem rowMap_mul (g : Mat X Y) (r : Row Z X) : rowMap F Y (mul g r) =
    mul (X := mapObj F X) (Y := mapObj F Y) (fun i => rowMap F Y (g i)) (rowMap F X r) :=
  lift_ext (F := rowMap F Y ∘ₗ mul g)
    (G := mul (X := mapObj F X) (Y := mapObj F Y) (fun i => rowMap F Y (g i)) ∘ₗ rowMap F X)
    (fun j a => by
      simp only [LinearMap.comp_apply, mul_single, rowMap_precomp, rowMap_single]
      exact (mul_single (X := mapObj F X) (fun i => rowMap F Y (g i)) j _).symm) r

theorem rowMap_mem {f : Mat X Y} {n : ℤ} (hf : f ∈ matDeg X Y n) :
    (fun i => rowMap F Y (f i)) ∈ matDeg (mapObj F X) (mapObj F Y) n :=
  fun i j => IsDGFunctor.map_mem (hf i j)

theorem rowMap_mem_bounded {f : Mat X Y} (hf : f ∈ bounded X Y) :
    (fun i => rowMap F Y (f i)) ∈ bounded (mapObj F X) (mapObj F Y) :=
  bounded_induction (P := fun f => (fun i => rowMap F Y (f i)) ∈ bounded (mapObj F X) (mapObj F Y))
    hf (by simp only [Pi.zero_apply, map_zero]; exact zero_mem _)
    (fun f g h h' => by simp only [Pi.add_apply, map_add]; exact add_mem h h')
    fun n _ hf => matDeg_le_bounded _ (rowMap_mem F hf)

/-- The functor between formal direct sums. -/
@[simps obj]
def map : Sums.{t} R A ⥤ Sums.{t} R B where
  obj := mapObj F
  map {_ Y} f := ⟨fun i => rowMap F Y (f.1 i), rowMap_mem_bounded F f.2⟩
  map_id X := Subtype.ext (funext fun i =>
    (rowMap_single F i _).trans (congrArg _ (F.map_id (X.obj i))))
  map_comp f g := Subtype.ext (funext fun i => rowMap_mul F g.1 (f.1 i))

theorem map_apply (f : X ⟶ Y) (i : X.ι) (j : Y.ι) : ((map F).map f).1 i j = F.map (f.1 i j) := rfl

instance : IsDGFunctor (map F : Sums.{t} R A ⥤ Sums.{t} R B) where
  map_add {_ Y f g} := Subtype.ext (funext fun i => map_add (rowMap F Y) (f.1 i) (g.1 i))
  map_smul {_ Y} f r := Subtype.ext (funext fun i => map_smul (rowMap F Y) r (f.1 i))
  map_mem hf := rowMap_mem F hf
  map_d f := Subtype.ext (funext fun i => row_ext fun j => IsDGFunctor.map_d (f.1 i j))

end Sums

namespace Twisted

/-- The value of a functor at a twisted object. -/
abbrev mapObj (X : Twisted R A) : Twisted R B where
  obj := F.obj X.obj
  twist := F.map X.twist
  twist_mem := IsDGFunctor.map_mem X.twist_mem
  maurerCartan := by
    rw [← IsDGFunctor.map_d, ← F.map_comp, ← F.map_add, X.maurerCartan, F.map_zero]

theorem map_diff {X Y : Twisted R A} (f : X.obj ⟶ Y.obj) :
    F.map (diff X Y f) = diff (mapObj F X) (mapObj F Y) (F.map f) := by
  induction f using hom_induction with
  | zero => simp
  | add f g hf hg => rw [map_add, F.map_add, hf, hg, F.map_add, map_add]
  | homogeneous n f hf =>
    rw [diff_apply hf, diff_apply (X := mapObj F X) (Y := mapObj F Y) (IsDGFunctor.map_mem hf),
      F.map_sub, F.map_add, IsDGFunctor.map_d, F.map_comp]
    simp [Units.smul_def, F.map_zsmul]

/-- The functor between twisted objects. -/
@[simps]
def map : Twisted R A ⥤ Twisted R B where
  obj := mapObj F
  map f := F.map f
  map_id X := F.map_id X.obj
  map_comp f g := F.map_comp f g

theorem map_ofObj (X : A) : (map F).obj (ofObj R A X) = ofObj R B (F.obj X) := by
  simp [map, ofObj]

instance : IsDGFunctor (map F) where
  map_add := F.map_add
  map_smul f r := F.map_smul (R := R) r f
  map_mem hf := IsDGFunctor.map_mem (F := F) hf
  map_d := map_diff F

end Twisted

end CategoryTheory
