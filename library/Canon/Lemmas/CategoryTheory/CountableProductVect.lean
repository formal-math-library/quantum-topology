import Canon.CategoryTheory.Monoidal.Module.Presentable
import Canon.CategoryTheory.Presentable.LocallyFinitelyPresentable
import Canon.Lemmas.CategoryTheory.ModuleCatNotFinitelyPresentable
import Canon.Lemmas.PrOperad.ModuleCat
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.CategoryTheory.Groupoid.Discrete
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.CategoryTheory.Monoidal.Closed.FunctorCategory.Groupoid
import Mathlib.CategoryTheory.Preadditive.FunctorCategory
import Mathlib.CategoryTheory.Presentable.Adjunction
import Mathlib.CategoryTheory.Presentable.Presheaf
import Mathlib.CategoryTheory.Presentable.Retracts

/-!
# Sequences of vector spaces: a tensor category in `Pr` whose unit is not compact

The category of sequences `(V₀, V₁, V₂, …)` of rational vector spaces, the product of countably
many copies of `Vect_ℚ`, with the termwise tensor product `(V ⊗ W)ₙ = Vₙ ⊗ Wₙ`, whose unit is
the constant sequence `(ℚ, ℚ, ℚ, …)`.

* `CountableProductVect.lfpCat`: it is a locally finitely presentable `ℚ`-linear category.
* `CountableProductVect.isBilinearCocontinuous_curriedTensor`: the termwise tensor product is
  linear and cocontinuous in each variable, so that the category is a tensor category in `Pr ℚ`.
* `CountableProductVect.isFinitelyPresentable_tensorObj`: the tensor product of two compact
  sequences is compact.
* `CountableProductVect.not_isFinitelyPresentable_tensorUnit`: the unit is not compact.

So the category has every property of a tensor category in `Pr^c` except for the compactness of
the unit. The proofs go through the direct sum `⊕ₙ Vₙ` of a sequence, the colimit of the
sequence as a diagram of shape `ℕ`: it is left adjoint to the constant sequence functor, which
is cocontinuous, so that the direct sum of a compact sequence is a compact vector space. The
terms of a sequence are retracts of its direct sum, so the terms of a compact sequence `V` are
compact, the termwise `Hom(V, -)` preserves filtered colimits, and its left adjoint `V ⊗ -`
preserves compact objects. The direct sum of the unit has the space of finitely supported
sequences of rational numbers as a retract, which is not compact.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Opposite Cardinal

namespace CategoryTheory.CountableProductVect

attribute [local instance] fact_isRegular_aleph0

/-- The category of sequences of rational vector spaces, with morphisms the sequences of linear
maps: the functors from the discrete category `ℕ` to `ModuleCat ℚ`. -/
abbrev Carrier : Type 1 := Discrete ℕ ⥤ ModuleCat.{0} ℚ

/-- The category of sequences of vector spaces is locally finitely presentable. -/
theorem isLocallyFinitelyPresentable : IsLocallyFinitelyPresentable.{0} Carrier := by
  have : IsLocallyFinitelyPresentable.{0} (ModuleCat.{0} ℚ) :=
    PrTensor.isLocallyFinitelyPresentable_moduleCat ℚ
  exact ((Discrete.opposite ℕ).congrLeft (E := ModuleCat.{0} ℚ)).isCardinalLocallyPresentable ℵ₀

/-- The category of sequences of rational vector spaces as a locally finitely presentable
`ℚ`-linear category. -/
noncomputable def lfpCat : LFPCat.{0, 0, 1} ℚ :=
  @LFPCat.mk _ _ ⟨Carrier⟩ isLocallyFinitelyPresentable

/-- The termwise tensor product of sequences of vector spaces. -/
noncomputable instance : MonoidalCategory lfpCat :=
  inferInstanceAs (MonoidalCategory Carrier)

/-- The category of sequences of rational vector spaces as a presentable `ℚ`-linear category. -/
noncomputable def pr : Pr.{0, 0, 1} ℚ :=
  @Pr.mk _ _ Carrier _ _ _ ⟨⟨ℵ₀, inferInstance, isLocallyFinitelyPresentable⟩⟩

/-- The termwise tensor product of sequences of vector spaces. -/
noncomputable instance : MonoidalCategory pr :=
  inferInstanceAs (MonoidalCategory Carrier)

section Bilinear

/-- Tensoring with a sequence on the left is additive. -/
instance additive_tensorLeft (X : Carrier) : (tensorLeft X).Additive :=
  ⟨fun {_ _} {f g} => NatTrans.ext (funext fun n =>
    MonoidalPreadditive.whiskerLeft_add (f.app n) (g.app n))⟩

/-- Tensoring with a sequence on the left is `ℚ`-linear. -/
instance linear_tensorLeft (X : Carrier) : (tensorLeft X).Linear ℚ :=
  ⟨fun f r => NatTrans.ext (funext fun n =>
    MonoidalLinear.whiskerLeft_smul (X.obj n) r (f.app n))⟩

/-- Tensoring with a sequence on the right is additive. -/
instance additive_tensorRight (Y : Carrier) : (tensorRight Y).Additive :=
  ⟨fun {_ _} {f g} => NatTrans.ext (funext fun n =>
    MonoidalPreadditive.add_whiskerRight (f.app n) (g.app n))⟩

/-- Tensoring with a sequence on the right is `ℚ`-linear. -/
instance linear_tensorRight (Y : Carrier) : (tensorRight Y).Linear ℚ :=
  ⟨fun f r => NatTrans.ext (funext fun n =>
    MonoidalLinear.smul_whiskerRight r (f.app n) (Y.obj n))⟩

/-- Tensoring with a sequence on the left preserves small colimits: it is left adjoint to the
termwise `Hom` out of the sequence. -/
instance preservesColimits_tensorLeft (X : Carrier) :
    PreservesColimitsOfSize.{0, 0} (tensorLeft X) :=
  (ihom.adjunction X).leftAdjoint_preservesColimits

/-- Tensoring with a sequence on the right preserves small colimits. -/
instance preservesColimits_tensorRight (Y : Carrier) :
    PreservesColimitsOfSize.{0, 0} (tensorRight Y) :=
  preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight Y)

/-- The termwise tensor product of sequences of vector spaces is linear and cocontinuous in each
variable. -/
theorem isBilinearCocontinuous_curriedTensor :
    Pr.IsBilinearCocontinuous ℚ (C := pr) (D := pr) (E := pr) (curriedTensor Carrier) :=
  ⟨fun X => ⟨additive_tensorLeft X, linear_tensorLeft X, preservesColimits_tensorLeft X⟩,
    fun Y => ⟨additive_tensorRight Y, linear_tensorRight Y, preservesColimits_tensorRight Y⟩⟩

/-- The sequences of rational vector spaces, with the termwise tensor product, form a tensor
category in `Pr ℚ`. -/
instance isTensorCategory : Pr.IsTensorCategory ℚ pr :=
  ⟨isBilinearCocontinuous_curriedTensor⟩

end Bilinear

section Compact

/-- The constant sequence functor preserves filtered colimits: it is left adjoint to the
product of a sequence. -/
instance isFinitelyAccessible_const :
    (Functor.const (Discrete ℕ) : ModuleCat.{0} ℚ ⥤ Carrier).IsFinitelyAccessible.{0} := by
  rw [Functor.IsFinitelyAccessible_iff_preservesFilteredColimitsOfSize]
  have : PreservesColimitsOfSize.{0, 0} (Functor.const (Discrete ℕ) : ModuleCat.{0} ℚ ⥤ Carrier) :=
    constLimAdj.leftAdjoint_preservesColimits
  exact ⟨fun J _ _ => inferInstance⟩

/-- The direct sum of a compact sequence of vector spaces is a compact vector space. -/
theorem isFinitelyPresentable_colimit {X : Carrier} (hX : IsFinitelyPresentable.{0} X) :
    IsFinitelyPresentable.{0} (colimit X) :=
  have := hX
  colimConstAdj.isCardinalPresentable_leftAdjoint_obj ℵ₀ X

/-- The `n`-th term of a sequence of vector spaces is a retract of the direct sum of the
sequence. -/
noncomputable def retractObjColimit (X : Carrier) (n : ℕ) : Retract (X.obj ⟨n⟩) (colimit X) where
  i := colimit.ι X ⟨n⟩
  r := colimit.desc X ⟨X.obj ⟨n⟩,
    Discrete.natTrans fun m => if h : m = ⟨n⟩ then eqToHom (congrArg X.obj h) else 0⟩
  retract := by simp

/-- The terms of a compact sequence of vector spaces are compact vector spaces. -/
theorem isFinitelyPresentable_obj {X : Carrier} (hX : IsFinitelyPresentable.{0} X) (n : ℕ) :
    IsFinitelyPresentable.{0} (X.obj ⟨n⟩) :=
  have := isFinitelyPresentable_colimit hX
  (retractObjColimit X n).isCardinalPresentable ℵ₀

/-- For a compact vector space `V`, the functor `Hom(V, -)` with values in vector spaces
preserves filtered colimits. -/
theorem isFinitelyAccessible_ihom_moduleCat {V : ModuleCat.{0} ℚ}
    (hV : IsFinitelyPresentable.{0} V) : (ihom V).IsFinitelyAccessible.{0} := by
  have := hV
  rw [Functor.IsFinitelyAccessible_iff_preservesFilteredColimitsOfSize]
  refine ⟨fun J _ _ => ?_⟩
  have e : ihom V ⋙ forget (ModuleCat.{0} ℚ) ≅ coyoneda.obj (op V) :=
    NatIso.ofComponents (fun _ => Iso.refl _) fun _ => rfl
  have : PreservesColimitsOfShape J (ihom V ⋙ forget (ModuleCat.{0} ℚ)) :=
    preservesColimitsOfShape_of_natIso e.symm
  have : ReflectsColimitsOfShape J (forget (ModuleCat.{0} ℚ)) :=
    reflectsColimitsOfShape_of_reflectsIsomorphisms
  exact preservesColimitsOfShape_of_reflects_of_preserves (ihom V) (forget (ModuleCat.{0} ℚ))

/-- For a sequence `X` of compact vector spaces, the termwise `Hom(X, -)` preserves filtered
colimits. -/
theorem isFinitelyAccessible_ihom {X : Carrier}
    (hX : ∀ n, IsFinitelyPresentable.{0} (X.obj ⟨n⟩)) : (ihom X).IsFinitelyAccessible.{0} := by
  rw [Functor.IsFinitelyAccessible_iff_preservesFilteredColimitsOfSize]
  refine ⟨fun J _ _ => preservesColimitsOfShape_of_evaluation _ _ fun m => ?_⟩
  have := isFinitelyAccessible_ihom_moduleCat (hX m.as)
  rw [Functor.IsFinitelyAccessible_iff_preservesFilteredColimitsOfSize] at this
  have e : (evaluation (Discrete ℕ) (ModuleCat.{0} ℚ)).obj m ⋙ ihom (X.obj m) ≅
      ihom X ⋙ (evaluation (Discrete ℕ) (ModuleCat.{0} ℚ)).obj m :=
    NatIso.ofComponents (fun _ => Iso.refl _) fun _ => rfl
  exact preservesColimitsOfShape_of_natIso e

/-- The termwise tensor product of two compact sequences of vector spaces is compact. -/
theorem isFinitelyPresentable_tensorObj {X Y : Carrier} (hX : IsFinitelyPresentable.{0} X)
    (hY : IsFinitelyPresentable.{0} Y) : IsFinitelyPresentable.{0} (X ⊗ Y) := by
  have := hY
  have := isFinitelyAccessible_ihom fun n => isFinitelyPresentable_obj hX n
  exact (ihom.adjunction X).isCardinalPresentable_leftAdjoint_obj ℵ₀ Y

/-- The space of finitely supported sequences of rational numbers is a retract of the direct sum
of the constant sequence `(ℚ, ℚ, ℚ, …)`, the unit of the termwise tensor product. -/
noncomputable def retractFinsuppColimitTensorUnit :
    Retract (ModuleCat.of ℚ (ℕ →₀ ℚ)) (colimit (𝟙_ Carrier)) where
  i := ModuleCat.ofHom (Finsupp.lsum ℚ fun n => (colimit.ι (𝟙_ Carrier) ⟨n⟩).hom)
  r := colimit.desc (𝟙_ Carrier) ⟨ModuleCat.of ℚ (ℕ →₀ ℚ),
    Discrete.natTrans fun m => ModuleCat.ofHom (Finsupp.lsingle m.as)⟩
  retract := by
    ext : 1
    refine Finsupp.lhom_ext' fun n => LinearMap.ext_ring ?_
    simp

/-- The constant sequence `(ℚ, ℚ, ℚ, …)`, the unit of the termwise tensor product, is not a
compact sequence of vector spaces. -/
theorem not_isFinitelyPresentable_tensorUnit : ¬ IsFinitelyPresentable.{0} (𝟙_ Carrier) := by
  intro h
  have := isFinitelyPresentable_colimit h
  exact ModuleCat.not_isFinitelyPresentable_finsupp_nat ℚ
    (retractFinsuppColimitTensorUnit.isCardinalPresentable ℵ₀)

end Compact

end CategoryTheory.CountableProductVect
