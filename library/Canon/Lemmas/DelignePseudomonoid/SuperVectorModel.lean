/-
Super vector spaces as an object of the bicategory of finite semisimple linear categories.
-/
import Canon.CategoryTheory.Bicategory.Linear.DeligneStructure
import Canon.CategoryTheory.Monoidal.Fusion.SVec.Bundled
import Canon.TensorCat.Ribbon
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Preadditive.Schur

/-!
# Super vector spaces in `LinCat^ss_ℂ`

* `PointedFusion.GMat.isFiniteSemisimpleCategory`: the graded matrices over a finite group with
  a sign form form a finite semisimple category.
* `FinSemisimpleLinCat.sVecObj`: super vector spaces as an object of `LinCat^ss_ℂ`.
* `PointedFusion.SVecFD.parityTwist`: the twist which is `-1` on the odd line.
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits
open scoped PointedFusion.HMat PointedFusion.GMat

namespace PointedFusion.GMat

variable {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A] {σ : SignForm A}

/-- The category of graded matrices is finite semisimple. -/
theorem isFiniteSemisimpleCategory : IsFiniteSemisimpleCategory (GMat σ) ℂ where
  isSemisimpleObject X := ⟨_, _, bicone X, fun _ => simple_simpleObj _, isBilimit_bicone X,
    ⟨Iso.refl _⟩⟩
  comp_ne_zero := fun {X Y Z} _ _ _ {f g} hf hg hfg => by
    have := isIso_of_hom_simple hf
    exact hg (by rw [← IsIso.inv_hom_id_assoc f g, hfg, comp_zero])
  toHasFiniteBiproducts := Abelian.hasFiniteBiproducts
  toIsIdempotentComplete := inferInstance
  finiteDimensional_hom X Y := IsMultifusionCategory.finiteDimensional_hom X Y
  finite_simpleClasses :=
    Finite.of_surjective
      (fun g : A =>
        (⟨⟦simpleObj σ g⟧, by
          have := simple_simpleObj (σ := σ) g
          exact Simple.of_iso
            (Quotient.mk_out (s := isIsomorphicSetoid (GMat σ)) (simpleObj σ g)).some⟩ :
          {x : Quotient (isIsomorphicSetoid (GMat σ)) // Simple x.out}))
      fun ⟨x, hx⟩ => by
        obtain ⟨g, ⟨e⟩⟩ := exists_iso_simpleObj x.out
        exact ⟨g, Subtype.ext ((Quotient.sound
          (show (isIsomorphicSetoid (GMat σ)).r _ _ from ⟨e.symm⟩)).trans (Quotient.out_eq x))⟩

end PointedFusion.GMat

namespace CategoryTheory.FinSemisimpleLinCat

open PointedFusion

/-- Super vector spaces, as a finite semisimple `ℂ`-linear category. -/
abbrev sVecObj : FinSemisimpleLinCat.{0, 0, 1} ℂ :=
  { carrier := SVecFD
    homFinite := ⟨fun X Y => IsMultifusionCategory.finiteDimensional_hom X Y⟩
    finiteSemisimple := GMat.isFiniteSemisimpleCategory }

end CategoryTheory.FinSemisimpleLinCat

namespace PointedFusion.SVecFD

/-- The twist of super vector spaces which is `-1` on the odd line. -/
def parityTwist : 𝟭 SVecFD ≅ 𝟭 SVecFD :=
  NatIso.ofComponents BalancedCategory.twist fun f => BalancedCategory.twist_naturality f

/-- The parity is a twist. -/
theorem isTwist_parityTwist : TensorCat.IsTwist parityTwist := fun X Y =>
  BalancedCategory.twist_tensor X Y

/-- A sign other than `1` on the identity of a nonzero object is not the identity. -/
theorem neg_id_ne_id {X : SVecFD} [Simple X] : -𝟙 X ≠ 𝟙 X := fun h => by
  have h2 : (2 : ℂ) • 𝟙 X = 0 := by
    rw [two_smul]; nth_rewrite 1 [← h]; exact neg_add_cancel _
  exact id_nonzero X ((smul_eq_zero.1 h2).resolve_left two_ne_zero)

/-- The parity is not the identity on the odd line. -/
theorem parityTwist_odd_ne : parityTwist.hom.app odd ≠ 𝟙 odd := fun h =>
  neg_id_ne_id (X := odd) ((twist_odd.symm).trans h)

/-- The self-braiding of the odd line is not the identity. -/
theorem braiding_odd_ne_id : (β_ odd odd).hom ≠ 𝟙 (odd ⊗ odd) := fun h => by
  have : Simple (odd ⊗ odd) := Simple.of_iso oddSq
  exact neg_id_ne_id (X := odd ⊗ odd) (braiding_odd.symm.trans h)

end PointedFusion.SVecFD
