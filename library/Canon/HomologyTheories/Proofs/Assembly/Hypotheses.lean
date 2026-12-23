/-
Disks over finitary manifolds and symmetric monoidal extensions from disks.
-/
import Canon.HomologyTheories.Proofs.Monoidal.Monoidal
import Canon.HomologyTheories.Proofs.Sifted.DiskSifted
import Canon.HomologyTheories.Proofs.Small.SmallSifted

/-!
# Extensions from disks with values compatible with small sifted colimits

The disks over every family of finitary manifolds have a small sifted right anodyne part.  So,
when the values are compatible with small sifted colimits, a map with colimit cocones over the
disks at every family is a symmetric monoidal functor as soon as it is one on disks.

## Main results

* `HomologyTheories.exists_small_sifted_rightAnodyne_diskSlice`
* `HomologyTheories.isSymMonFunctor_of_forall_hasSectionColimit`
-/

universe u

open CategoryTheory Simplicial InfinityCat InfinityCat.Rectification FactorizationHomology
open FactorizationHomology.Bridge (HasSectionColimit)

noncomputable section

namespace HomologyTheories

variable {n : ℕ}

/-- The disks over every family of finitary manifolds have a small sifted part whose inclusion
is right anodyne. -/
theorem exists_small_sifted_rightAnodyne_diskSlice (x : (MfldOp.{u} n) _⦋0⦌) :
    ∃ (K : SSet.{u + 1})
      (i : K ⟶ (Canon.RelativeExtension.slice (IsDiskVertex n) x : SSet.{u + 1})),
      (∀ m, Small.{u} (K.obj m)) ∧ InfinityCat.IsSifted K ∧ SSet.IsSifted_o K ∧
        SSet.rightAnodyne i :=
  exists_small_sifted_diskSlice isSifted_memberSlice x

/-- A map whose section has colimit cocones over the disks at every family of finitary manifolds
is a symmetric monoidal functor as soon as it is one on disks, when the values are compatible
with small sifted colimits. -/
theorem isSymMonFunctor_of_forall_hasSectionColimit {V : SSet.{u + 1}}
    {q : V ⟶ NFin.{u + 1}} (hq : IsSymmetricMonoidal q)
    (hV : ∀ K : SSet.{u + 1}, (∀ m, Small.{u} (K.obj m)) → InfinityCat.IsSifted K →
      IsCompatibleWithColimitsOfShape K (𝟙 _) q)
    (b : MfldOp.{u} n ⟶ elements q)
    (hb : (b ≫ elementsToRelativeNerve q) ≫ relativeNerveBase (straighten q) = MfldOp.proj n)
    (hcol : ∀ x, HasSectionColimit (IsDiskVertex n) b hb x)
    (hdisks : IsSymMonFunctor ((DiskOp.{u} n).ι ≫ MfldOp.proj n) q
      ((DiskOp.{u} n).ι ≫ b ≫ elementsToTotal q)) :
    IsSymMonFunctor (MfldOp.proj.{u} n) q (b ≫ elementsToTotal q) :=
  isSymMonFunctor_of_hasSectionColimit hq hV
    (fun x _ =>
      have ⟨K, i, hK, _, hK', hi⟩ := exists_small_sifted_rightAnodyne_diskSlice x
      ⟨K, i, hK, hK', hi⟩)
    b hb (fun x _ => hcol x) hdisks

end HomologyTheories

end
