/-
A small model of graded vector spaces of a finite group, with the automorphism that a group
automorphism gives.
-/
import Canon.Lemmas.DrinfeldCenter.Transport
import Canon.Lemmas.TensorCat.Equivalence.Tensor
import Canon.Lemmas.TensorCat.Functor
import Canon.Lemmas.TensorCat.RigidBilinear
import Canon.Lemmas.TensorCat.SurfaceDefectModels
import Canon.Lemmas.TensorCat.UnitaryEquivalenceInverse
import Canon.Lemmas.TensorCat.VecG.SmallSkeleton
import Mathlib.CategoryTheory.Monoidal.Transport

/-!
# A small model of `Vec_{ℤ/3}`

* `DefectTQFT.SmallPointed.three`: the vector spaces graded by `ℤ/3` with basis `Fin n`, a small
  fusion category equivalent to the ambient one.
* `DefectTQFT.SmallPointed.conjCentre`: the braided autoequivalence of its centre induced by
  charge conjugation, and `DefectTQFT.SmallPointed.charge`, a central object that it moves.
-/

noncomputable section

namespace DefectTQFT.SmallPointed

open CategoryTheory MonoidalCategory TensorCat
open TensorCat.SurfaceDefectModels (conj gen)

/-- The category of the model: the cocycle of the three-element group. -/
abbrev Big : Type 1 :=
  SurfaceDefectModels.three.carrier

/-- The small set of objects: a dimension and the degrees of the basis vectors. -/
abbrev obj (x : Σ n : ℕ, Fin n → Multiplicative (ZMod 3)) : Big :=
  VecG.Obj.of ℂ _ (Fin x.1) x.2

/-- The small category. -/
abbrev Small : Type :=
  InducedCategory Big obj

instance : Functor.EssSurj (inducedFunctor obj) :=
  ⟨fun X =>
    have ⟨n, d, ⟨e⟩⟩ := VecG.exists_iso_fin _ X
    ⟨⟨n, d⟩, ⟨e.symm⟩⟩⟩

instance : (inducedFunctor obj).IsEquivalence := { }

/-- The equivalence of the small category with the model. -/
def equiv : Big ≌ Small :=
  (inducedFunctor obj).asEquivalence.symm

instance : MonoidalCategory Small :=
  Monoidal.transport equiv

instance : equiv.functor.Monoidal :=
  inferInstanceAs (Monoidal.equivalenceTransported equiv).functor.Monoidal

instance : equiv.inverse.Monoidal :=
  inferInstanceAs (Monoidal.equivalenceTransported equiv).inverse.Monoidal

instance : equiv.inverse.Additive :=
  inferInstanceAs (inducedFunctor obj).Additive

instance : equiv.inverse.Linear ℂ :=
  inferInstanceAs ((inducedFunctor obj).Linear ℂ)

instance : equiv.functor.Additive :=
  haveI : equiv.symm.functor.Additive := inferInstanceAs equiv.inverse.Additive
  equiv.symm.inverse_additive

instance : equiv.functor.Linear ℂ :=
  haveI : equiv.symm.functor.Additive := inferInstanceAs equiv.inverse.Additive
  haveI : equiv.symm.functor.Linear ℂ := inferInstanceAs (equiv.inverse.Linear ℂ)
  equiv.symm.inverseLinear ℂ

instance : IsFusion ℂ Small :=
  IsFusion.of_equivalence ℂ equiv

/-- The small fusion category of vector spaces graded by `ℤ/3`. -/
def three : FinTensorCat.{0, 0, 0} ℂ where
  carrier := Small
  isFiniteAbelian := IsMultifusion.toIsFiniteAbelian
  tensor_bilinear :=
    have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := Small)
    have := IsMultitensor.monoidalLinear (k := ℂ) (C := Small)
    isRightExactBilinear_curriedTensor_of_rigid ℂ Small
      (IsMultitensor.rigid (k := ℂ) (C := Small))
  rigid := IsMultitensor.rigid (k := ℂ) (C := Small)

instance : IsFusion ℂ three.carrier :=
  inferInstanceAs (IsFusion ℂ Small)

/-- Charge conjugation of the small category. -/
def conjSmall : three.carrier ⥤ three.carrier :=
  equiv.inverse ⋙ conj ⋙ equiv.functor

instance : conjSmall.Monoidal :=
  inferInstanceAs (equiv.inverse ⋙ conj ⋙ equiv.functor).Monoidal

instance : conjSmall.Additive :=
  inferInstanceAs (equiv.inverse ⋙ conj ⋙ equiv.functor).Additive

instance : conjSmall.Linear ℂ :=
  inferInstanceAs ((equiv.inverse ⋙ conj ⋙ equiv.functor).Linear ℂ)

instance : conjSmall.IsEquivalence :=
  inferInstanceAs (equiv.inverse ⋙ conj ⋙ equiv.functor).IsEquivalence

instance : conjSmall.asEquivalence.functor.Monoidal :=
  inferInstanceAs conjSmall.Monoidal

instance : conjSmall.asEquivalence.inverse.Monoidal :=
  conjSmall.asEquivalence.inverseMonoidal

instance : conjSmall.asEquivalence.IsMonoidal :=
  isMonoidal_inverseMonoidal _

/-- The braided autoequivalence of the centre induced by charge conjugation. -/
def conjCentre : DrinfeldCenter three.carrier ⥤ DrinfeldCenter three.carrier :=
  CenterTransport.centerFunctor conjSmall.asEquivalence

instance : conjCentre.Braided :=
  CenterTransport.centerFunctorBraided conjSmall.asEquivalence

instance : conjCentre.IsEquivalence :=
  CenterTransport.centerFunctor_isEquivalence conjSmall.asEquivalence

/-- On morphisms the autoequivalence of the centre is charge conjugation. -/
theorem forget_map_conjCentre {X Y : DrinfeldCenter three.carrier} (f : X ⟶ Y) :
    (DrinfeldCenter.forget three.carrier).map (conjCentre.map f) =
      conjSmall.map ((DrinfeldCenter.forget three.carrier).map f) :=
  rfl

instance : conjCentre.Additive where
  map_add {X Y f g} := (DrinfeldCenter.forget three.carrier).map_injective (by
    rw [forget_map_conjCentre, (DrinfeldCenter.isInherited ℂ three.carrier).1, conjSmall.map_add,
      (DrinfeldCenter.isInherited ℂ three.carrier).1, forget_map_conjCentre,
      forget_map_conjCentre]
    rfl)

instance : conjCentre.Linear ℂ where
  map_smul f r := (DrinfeldCenter.forget three.carrier).map_injective (by
    rw [forget_map_conjCentre, (DrinfeldCenter.isInherited ℂ three.carrier).2, conjSmall.map_smul,
      (DrinfeldCenter.isInherited ℂ three.carrier).2, forget_map_conjCentre]
    rfl)

/-- The generator with the half-braiding of the braiding, in the centre of the small
category. -/
def charge : DrinfeldCenter three.carrier :=
  (CenterTransport.centerFunctor equiv).obj ((Center.ofBraided Big).obj gen)

/-- Charge conjugation moves the underlying object of the charge. -/
theorem isEmpty_forget_conjCentre_charge_iso :
    IsEmpty ((DrinfeldCenter.forget three.carrier).obj (conjCentre.obj charge) ≅
      (DrinfeldCenter.forget three.carrier).obj charge) := by
  refine ⟨fun e => SurfaceDefectModels.isEmpty_conj_gen_iso.false ?_⟩
  let u : equiv.inverse.obj (equiv.functor.obj gen) ≅ gen := (equiv.unitIso.app gen).symm
  have e' : equiv.functor.obj (conj.obj (equiv.inverse.obj (equiv.functor.obj gen))) ≅
      equiv.functor.obj gen := e
  exact equiv.fullyFaithfulFunctor.preimageIso
    (equiv.functor.mapIso (conj.mapIso u.symm) ≪≫ e')

end DefectTQFT.SmallPointed
