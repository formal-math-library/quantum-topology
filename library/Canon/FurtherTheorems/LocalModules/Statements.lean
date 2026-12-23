import Canon.TensorCat.Condensable
import Canon.TensorCat.Condensation
import Canon.TensorCat.GaussSum
import Canon.TensorCat.LocalModule.Braided
import Canon.TensorCat.ModularRep
import Canon.TensorCat.ModularTensorCategory
import Canon.TensorCat.RightModule
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# The modular tensor category of local modules

Let `C` be a modular tensor category over an algebraically closed field of characteristic zero,
with twist `θ`, and `A` a connected étale algebra in `C` with `θ_A = id`.

* `FurtherTheorems.LocalModules.isModularTensorCategory_localMod`: the twist of `C` restricts to the
  category of local `A`-modules and makes it a modular tensor category.
* `FurtherTheorems.LocalModules.centralCharge_localMod`: this category has the same central charge as
  `C`.
-/

universe w v₁ u₁ v u

namespace FurtherTheorems.LocalModules

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj TensorCat

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]

/-- **Local modules over a connected étale algebra with trivial twist form a modular tensor
category.**  Let `C` be a modular tensor category over an algebraically closed field of
characteristic zero, `θ` its twist, and `A` a connected étale algebra in `C` with `θ_A = id`.

The twist of `C` restricts to the category of local `A`-modules: the twist of the object under a
local module is a morphism of modules, and these morphisms are an automorphism `θA` of the
identity functor.  Local modules have duals, and whichever duals are chosen, the category of
local modules with the braiding induced by that of `C` and with `θA` is a modular tensor category:
a fusion category, on which `θA` is a ribbon structure, with invertible S-matrix.

Two maps between the Grothendieck rings of `C` and of this category respect the action of the
modular group.  Let `D` and `ζ` be numbers such that `s = S / D` and `t = T / ζ`, for the S-matrix
of `C`, with a dual in its first index, and the T-matrix, satisfy `(s t)³ = s²` and `s⁴ = 1`.  So do
the matrices of the category of local modules with the numbers `D / d(A)` and `ζ`, and `s` and `t`
commute with the map that forgets the action of `A`, and with the map that sends `V` to the local
part of the free module `V ⊗ A`.  In the bases of the simple objects the first has the matrix `G`,
with the multiplicities of `V` in `M` for entries, and the second the matrix `F`, with those of `M`
in `V ⊗ A`.

Kirillov and Ostrik deduce that local modules are modular from a criterion, the last part of the
statement: a ribbon fusion category is modular if and only if the square of its S-matrix sends the
class of the unit object to a non-zero multiple of itself.

Catalogue: qt-thm-w-part-kirillov-ostrik-condensation-1 -/
theorem isModularTensorCategory_localMod [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C)
    (hC : IsModularTensorCategory k θ) (A : C) [MonObj A] [IsCommMonObj A]
    (hA : IsCondensable k A) (hθA : θ.hom.app A = 𝟙 A) :
    haveI : IsFusion k C := hC.1.1
    haveI := IsMultitensor.hasCoequalizers k C
    haveI : ∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X) :=
      IsMultitensor.preservesColimits_tensorLeft k
    haveI : ∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X) :=
      IsMultitensor.preservesColimits_tensorRight k
    (∃ θA : 𝟭 (LocalMod A) ≅ 𝟭 (LocalMod A),
      (∀ M : LocalMod A, (θA.hom.app M).1 = θ.hom.app M.X) ∧
      Nonempty (RightRigidCategory (LocalMod A)) ∧
      ∀ [RightRigidCategory (LocalMod A)], IsModularTensorCategory k θA ∧
        ∀ [Fintype (SimpleClass C)] [DecidableEq (SimpleClass C)]
          [Fintype (SimpleClass (LocalMod A))] [DecidableEq (SimpleClass (LocalMod A))] (D ζ : k),
          let s := D⁻¹ • dualSMatrix k θ
          let t := ζ⁻¹ • twistMatrix k θ
          let sA := (D / ribbonScalarDim k θ A)⁻¹ • dualSMatrix k θA
          let tA := ζ⁻¹ • twistMatrix k θA
          let G : Matrix (SimpleClass C) (SimpleClass (LocalMod A)) k :=
            .of fun V M => (Module.finrank k (V.out ⟶ M.out.X) : k)
          let F : Matrix (SimpleClass (LocalMod A)) (SimpleClass C) k :=
            .of fun M V => (Module.finrank k
              ((⟨M.out.X, M.out.act, M.out.act_one, M.out.act_mul⟩ : RightMod A) ⟶
                ⟨V.out ⊗ A, (α_ V.out A A).hom ≫ V.out ◁ μ[A], LocalMod.free_act_one A V.out,
                  LocalMod.free_act_mul A V.out⟩) : k)
          (s * t) ^ 3 = s ^ 2 → s ^ 4 = 1 →
            ((sA * tA) ^ 3 = sA ^ 2 ∧ sA ^ 4 = 1) ∧
              s * G = G * sA ∧ t * G = G * tA ∧ F * s = sA * F ∧ F * t = tA * F) ∧
    ∀ {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
      [BraidedCategory E] [RightRigidCategory E] [Fintype (SimpleClass E)]
      [DecidableEq (SimpleClass E)] (ϑ : 𝟭 E ≅ 𝟭 E) (hE : IsPremodular k ϑ),
      haveI : IsFusion k E := hE.1
      (IsModularTensorCategory k ϑ ↔ ∃ c : k, c ≠ 0 ∧
        (dualSMatrix k ϑ ^ 2).mulVec (Pi.single (SimpleClass.unit k E) 1) =
          c • Pi.single (SimpleClass.unit k E) 1) := sorry

/-- **The central charge of the category of local modules.**  Let `C` be a modular tensor category
over an algebraically closed field `k` of characteristic zero, `θ` its twist, and `A` a connected
étale algebra in `C` with `θ_A = id`.  The category of local `A`-modules, with the twist `θA` to
which `θ` restricts, has the multiplicative central charge of `C`, the Gauss sum divided by the
square root of the dimension, for every embedding of `k` into the complex numbers.

Catalogue: qt-thm-w-part-kirillov-ostrik-condensation-2 -/
theorem centralCharge_localMod [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C)
    (hC : IsModularTensorCategory k θ) (A : C) [MonObj A] [IsCommMonObj A]
    (hA : IsCondensable k A) (hθA : θ.hom.app A = 𝟙 A) :
    haveI : IsFusion k C := hC.1.1
    haveI := IsMultitensor.hasCoequalizers k C
    haveI : ∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X) :=
      IsMultitensor.preservesColimits_tensorLeft k
    haveI : ∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X) :=
      IsMultitensor.preservesColimits_tensorRight k
    ∃ θA : 𝟭 (LocalMod A) ≅ 𝟭 (LocalMod A),
      (∀ M : LocalMod A, (θA.hom.app M).1 = θ.hom.app M.X) ∧
      Nonempty (RightRigidCategory (LocalMod A)) ∧
      ∀ [RightRigidCategory (LocalMod A)] (φ : k →+* ℂ),
        centralCharge φ θA = centralCharge φ θ := sorry

end FurtherTheorems.LocalModules
