import Canon.CategoryTheory.Monoidal.Cartesian.GrpKernel
import Mathlib.CategoryTheory.Monoidal.Internal.Types.Grp
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.GroupTheory.SpecificGroups.Alternating

universe v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Opposite
open scoped MonObj

namespace CategoryTheory.GrpKernelSanity

/-- The symmetric group `S₃` as a group object of `Type`. -/
noncomputable abbrev permThree : Grp Type :=
  GrpTypeEquivalenceGrp.inverse.obj (GrpCat.of (Equiv.Perm (Fin 3)))

/-- The group `{±1} = ℤˣ` as a group object of `Type`. -/
noncomputable abbrev unitsInt : Grp Type :=
  GrpTypeEquivalenceGrp.inverse.obj (GrpCat.of ℤˣ)

/-- The sign homomorphism `S₃ → {±1}` as a homomorphism of group objects of `Type`. -/
noncomputable abbrev signHom : permThree.X ⟶ unitsInt.X :=
  (GrpTypeEquivalenceGrp.inverse.map (GrpCat.ofHom Equiv.Perm.sign)).hom.hom

/-- The alternating group `A₃` has three elements. -/
theorem nat_card_alternatingGroup_fin_three : Nat.card (alternatingGroup (Fin 3)) = 3 := by
  have h := two_mul_nat_card_alternatingGroup (α := Fin 3)
  rw [Nat.card_perm, Nat.card_eq_fintype_card (α := Fin 3), Fintype.card_fin] at h
  have h6 : Nat.factorial 3 = 6 := rfl
  omega

/-- In `Type`, the kernel of `sign : S₃ → {±1}` has `3` points. Would fail for a kernel
that is `G` itself (`6` points, e.g. the pullback of `f` along `𝟙 H` or the trivial map), for the
kernel pair `G ×_H G` (`18` points), or for the trivial group object (`1` point).
Catalogue: rt-def-kernel-of-a-group-object-homomorphism. -/
theorem nat_card_ker_sign : Nat.card (GrpObj.ker signHom) = 3 := by
  refine (Nat.card_congr ((Types.pullbackIsoPullback signHom η[unitsInt.X]).toEquiv.trans ?_)).trans
    nat_card_alternatingGroup_fin_three
  exact
    { toFun p := ⟨p.1.1, Equiv.Perm.mem_alternatingGroup.2 p.2⟩
      invFun σ := ⟨(σ.1, PUnit.unit), Equiv.Perm.mem_alternatingGroup.1 σ.2⟩
      left_inv _ := rfl
      right_inv _ := rfl }

section General

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [HasPullbacks C]

/-- Degenerate case: the kernel of the identity `𝟙 G` is terminal (the trivial group object).
Would fail for a kernel that is `G` itself, or the kernel pair of `𝟙 G` (which is `G`).
Catalogue: rt-def-kernel-of-a-group-object-homomorphism. -/
theorem nonempty_isTerminal_ker_id (G : C) [GrpObj G] :
    Nonempty (IsTerminal (GrpObj.ker (𝟙 G))) := by
  refine ⟨IsTerminal.ofUniqueHom (fun T => pullback.lift (toUnit T ≫ η[G]) (toUnit T) (by simp))
    fun T a => pullback.hom_ext ?_ (toUnit_unique _ _)⟩
  have h := a ≫= pullback.condition (f := 𝟙 G) (g := η[G])
  rw [pullback.lift_fst, ← toUnit_unique (a ≫ pullback.snd _ _) (toUnit T)]
  rw [Category.comp_id] at h
  exact h.trans (Category.assoc _ _ _).symm

end General

end CategoryTheory.GrpKernelSanity

