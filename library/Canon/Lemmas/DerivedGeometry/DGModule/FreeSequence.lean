import Canon.Lemmas.DerivedGeometry.DGModule.SemifreeCategory
import Mathlib.CategoryTheory.Functor.OfSequence

/-!
# Free modules on more and more generators

The free modules on one generator in each of the degrees from `0` to `n` form a sequence, and
projecting to the part on the generator of degree `m` is a cocone under it, with a section.

## Main definitions

* `DerivedGeometry.SemifreeModule.freeLift`: maps out of free modules.
* `DerivedGeometry.SemifreeModule.freeSequence`, `DerivedGeometry.SemifreeModule.freeCocone`: the
  sequence and its cocones.
-/

universe u

open CategoryTheory

noncomputable section

namespace DerivedGeometry.SemifreeModule

variable {k : Type u} [CommRing k] {A : DGAlgCat.{u} k}

/-- The map out of a free module with given cycles for values on the generators. -/
def freeLift {ι : Type u} {deg : ι → ℤ} {N : DGModule A} (v : ι → N.carrier)
    (hv : ∀ i, v i ∈ N.cycles (deg i)) : (free A deg).toDGModule ⟶ N :=
  (free A deg).lift v (fun i => (hv i).1) fun i => (hv i).2.trans (map_zero _).symm

theorem freeLift_gen {ι : Type u} {deg : ι → ℤ} {N : DGModule A} (v : ι → N.carrier)
    (hv : ∀ i, v i ∈ N.cycles (deg i)) (i : ι) :
    (freeLift v hv).toLinearMap ((free A deg).gen i).val = v i :=
  (free A deg).lift_gen _ _ _ i

theorem gen_mem_cycles_free {ι : Type u} (deg : ι → ℤ) (i : ι) :
    ((free A deg).gen i).val ∈ (free A deg).toDGModule.cycles (deg i) :=
  ⟨(free A deg).gen_mem i, (free A deg).d_gen i⟩

/-- A map of generators that keeps the degrees gives a map of free modules. -/
def freeMap {ι κ : Type u} {deg : ι → ℤ} {deg' : κ → ℤ} (f : ι → κ) (hf : ∀ i, deg' (f i) = deg i) :
    (free A deg).toDGModule ⟶ (free A deg').toDGModule :=
  freeLift (fun i => ((free A deg').gen (f i)).val) fun i => hf i ▸ gen_mem_cycles_free deg' (f i)

theorem freeMap_gen {ι κ : Type u} {deg : ι → ℤ} {deg' : κ → ℤ} (f : ι → κ)
    (hf : ∀ i, deg' (f i) = deg i) (i : ι) :
    (freeMap (A := A) f hf).toLinearMap ((free A deg).gen i).val = ((free A deg').gen (f i)).val :=
  freeLift_gen _ _ i

variable (A) in
/-- The free module on one generator in each of the degrees from `0` to `n`. -/
abbrev freeUpTo (n : ℕ) : SemifreeModule A :=
  free A fun i : ULift.{u} (Fin (n + 1)) => (i.down : ℤ)

/-- The inclusion of one of these free modules in the next. -/
def freeStep (n : ℕ) : (freeUpTo A n).toDGModule ⟶ (freeUpTo A (n + 1)).toDGModule :=
  freeMap (fun i => ⟨i.down.castSucc⟩) fun _ => rfl

variable (A) in
/-- The free module on one generator, of degree `m`. -/
abbrev freeAt (m : ℤ) : SemifreeModule A :=
  free A fun _ : PUnit.{u + 1} => m

/-- The projection to the part on the generator of degree `m`. -/
def freeProjection (m n : ℕ) : (freeUpTo A n).toDGModule ⟶ (freeAt A m).toDGModule :=
  freeLift (fun i => if (i.down : ℕ) = m then ((freeAt A m).gen PUnit.unit).val else 0)
    fun i => by
      split_ifs with h
      · rw [h]
        exact gen_mem_cycles_free _ _
      · exact zero_mem _

theorem freeProjection_gen (m n : ℕ) (i : ULift.{u} (Fin (n + 1))) :
    (freeProjection m n).toLinearMap ((freeUpTo A n).gen i).val =
      if (i.down : ℕ) = m then ((freeAt A m).gen PUnit.unit).val else 0 :=
  freeLift_gen _ _ i

theorem freeStep_comp_freeProjection (m n : ℕ) :
    freeStep n ≫ freeProjection (A := A) m (n + 1) = freeProjection m n :=
  (freeUpTo A n).hom_ext fun i =>
    (congrArg (freeProjection m (n + 1)).toLinearMap (freeMap_gen _ _ i)).trans
      ((freeProjection_gen m (n + 1) _).trans (freeProjection_gen m n i).symm)

/-- The inclusion of the part on the generator of degree `m`. -/
def freeSection (m : ℕ) : (freeAt A m).toDGModule ⟶ (freeUpTo A m).toDGModule :=
  freeMap (fun _ => ⟨Fin.last m⟩) fun _ => rfl

theorem freeSection_comp_freeProjection (m : ℕ) :
    freeSection m ≫ freeProjection (A := A) m m = 𝟙 _ :=
  (freeAt A m).hom_ext fun i =>
    (congrArg (freeProjection m m).toLinearMap (freeMap_gen _ _ i)).trans
      ((freeProjection_gen m m _).trans (if_pos rfl))

variable (A) in
/-- The free modules on one generator in each degree up to `n`, as `n` grows. -/
def freeSequence : ℕ ⥤ SemifreeModuleCat A :=
  Functor.ofSequence (X := freeUpTo A) fun n => ⟨freeStep n⟩

variable (A) in
/-- The projections are a cocone. -/
def freeCocone (m : ℕ) : freeSequence A ⟶ (Functor.const ℕ).obj (freeAt A m : SemifreeModuleCat A) :=
  NatTrans.ofSequence (fun n => ⟨freeProjection m n⟩) fun n =>
    (congrArg (· ≫ _) (Functor.ofSequence_map_homOfLE_succ _ n)).trans
      ((InducedCategory.Hom.ext (freeStep_comp_freeProjection m n)).trans
        (Category.comp_id (obj := SemifreeModuleCat A) (X := freeUpTo A n) _).symm)

end DerivedGeometry.SemifreeModule
