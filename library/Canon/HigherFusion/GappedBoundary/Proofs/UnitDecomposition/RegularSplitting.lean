/-
Semisimple bimodule categories over vector spaces split into copies of vector spaces.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.ScalarAction.PresentationMultiples
import Canon.HigherFusion.GappedBoundary.Proofs.UnitDecomposition.SimpleComponents
import Canon.Lemmas.FSymbol.OfSimples
import Canon.Lemmas.FusionFieldTheory.Labels.VectObjects
import Canon.Lemmas.TensorCat.SemisimpleExact
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Semisimple bimodule categories over vector spaces

A semisimple bimodule category `M` over complex vector spaces on both sides is a finite sum of
copies of the regular one, among bimodule functors: the functors `s j` send the one-dimensional
space to the simple objects, the functors `p j` take the morphisms out of them.

* `HigherFusion.RegularSplitting M`, `HigherFusion.nonempty_regularSplitting`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CategoryTheory.Semisimple TensorCat
open FusionFieldTheory

noncomputable section

namespace HigherFusion

/-- A finite biproduct presentation of the identity of a bimodule category over vector spaces by
composites through the regular one, the values of the second factors being the simple objects. -/
structure RegularSplitting (M : FinBimodCat ℂ (FinTensorCat.vect ℂ) (FinTensorCat.vect ℂ)) where
  /-- The number of summands. -/
  n : ℕ
  /-- The functors out of vector spaces. -/
  s : Fin n → (FinBimodCat.regular (FinTensorCat.vect ℂ) ⟶ M)
  /-- The functors to vector spaces. -/
  p : Fin n → (M ⟶ FinBimodCat.regular (FinTensorCat.vect ℂ))
  /-- The inclusions. -/
  ι : ∀ j, p j ≫ s j ⟶ 𝟙 M
  /-- The projections. -/
  π : ∀ j, 𝟙 M ⟶ p j ≫ s j
  ι_π : ∀ j, ι j ≫ π j = 𝟙 _
  ι_π_ne : ∀ i j, i ≠ j → ι i ≫ π j = 0
  total : ∑ j, π j ≫ ι j = 𝟙 _
  diag : ∀ j, Nonempty (s j ≫ p j ≅ 𝟙 _)
  offDiag : ∀ i j, i ≠ j → IsZero (s i ≫ p j)
  simple : ∀ j, Simple ((s j).toFunctor.obj (𝟙_ (FinTensorCat.vect ℂ).carrier))
  orth : HomOrthogonal fun j => (s j).toFunctor.obj (𝟙_ (FinTensorCat.vect ℂ).carrier)
  decomp : ∀ m, Nonempty
    (Decomposition (fun j => (s j).toFunctor.obj (𝟙_ (FinTensorCat.vect ℂ).carrier)) m)

/-- The morphisms out of an object of a semisimple bimodule category over vector spaces underlie a
bimodule functor to vector spaces. -/
theorem exists_homFunctor (M : FinBimodCat ℂ (FinTensorCat.vect ℂ) (FinTensorCat.vect ℂ))
    [TensorCat.IsSemisimple M.carrier] (x : M.carrier) :
    ∃ p : M ⟶ FinBimodCat.regular (FinTensorCat.vect ℂ), ∀ y : M.carrier,
      haveI := IsLocallyFinite.finite_hom (k := ℂ) x y
      Nonempty (p.toFunctor.obj y ≅ FGModuleCat.of ℂ (x ⟶ y)) := by
  let R := FinBimodCat.regular (FinTensorCat.vect ℂ)
  have : ∀ A B : M.carrier, Module.Finite ℂ (A ⟶ B) := fun A B => IsLocallyFinite.finite_hom A B
  let H : M.carrier ⥤ FGModuleCat.{0} ℂ :=
    { obj := fun m => FGModuleCat.of ℂ (x ⟶ m)
      map := fun f => FGModuleCat.ofHom (Linear.rightComp ℂ _ f)
      map_id := fun m => by
        ext (φ : x ⟶ m)
        exact Category.comp_id φ
      map_comp := fun f g => by
        ext (φ : x ⟶ _)
        exact (Category.assoc φ f g).symm }
  have : H.Additive := ⟨fun {_ _ f g} => by
    ext (φ : x ⟶ _)
    exact Preadditive.comp_add _ _ _ φ f g⟩
  have : H.Linear ℂ := ⟨fun {_ _} f r => by
    ext (φ : x ⟶ _)
    exact Linear.comp_smul _ _ _ φ r f⟩
  have : IsLocallyFinite ℂ (FGModuleCat.{0} ℂ) :=
    (FinTensorCat.vect ℂ).isFiniteAbelian.toIsLocallyFinite
  let : MonoidalLeftAction (FGModuleCat.{0} ℂ) M.carrier := M.leftAction
  let : MonoidalRightAction (FGModuleCat.{0} ℂ) M.carrier := M.rightAction
  let : BimoduleCategory (FGModuleCat.{0} ℂ) (FGModuleCat.{0} ℂ) M.carrier := M.bimodule
  let : MonoidalLeftAction (FGModuleCat.{0} ℂ) R.carrier := R.leftAction
  let : MonoidalRightAction (FGModuleCat.{0} ℂ) R.carrier := R.rightAction
  let : BimoduleCategory (FGModuleCat.{0} ℂ) (FGModuleCat.{0} ℂ) R.carrier := R.bimodule
  obtain ⟨p, hp⟩ := FiniteModules.exists_bimoduleFunctor_of_isRightExactLinear
    (M := M.carrier) (N := R.carrier) M.leftAction_bilinear R.leftAction_bilinear
    M.rightAction_bilinear R.rightAction_bilinear
    (⟨inferInstance, inferInstance,
      preservesFiniteColimits_of_isSemisimple_of_isLocallyFinite ℂ H⟩ : IsRightExactLinear ℂ H)
  exact ⟨p, fun y => ⟨eqToIso (congrArg (fun G : M.carrier ⥤ FGModuleCat.{0} ℂ => G.obj y) hp)⟩⟩

/-- A semisimple bimodule category over vector spaces splits into copies of vector spaces. -/
theorem nonempty_regularSplitting
    (M : FinBimodCat ℂ (FinTensorCat.vect ℂ) (FinTensorCat.vect ℂ))
    (hM : TensorCat.IsSemisimple M.carrier) : Nonempty (RegularSplitting M) := by
  classical
  let V := FinTensorCat.vect ℂ
  let R := FinBimodCat.regular V
  have : Finite (SimpleClass M.carrier) := SimpleClass.finite_of_isFiniteAbelian ℂ M.carrier
  let _ : Fintype (SimpleClass M.carrier) := Fintype.ofFinite _
  let e : Fin (Fintype.card (SimpleClass M.carrier)) ≃ SimpleClass M.carrier :=
    (Fintype.equivFin _).symm
  -- the simple objects as values at the one-dimensional space
  choose s hs' using fun j => exists_bimoduleFunctor_unit_iso M (e j).out
  let X := fun j => (s j).toFunctor.obj (𝟙_ V.carrier)
  let hs := fun j => (hs' j).some
  have hsimple : ∀ j, Simple (X j) := fun j => Simple.of_iso (hs j)
  have hinj : ∀ i j, Nonempty (X i ≅ X j) → i = j := fun i j ⟨f⟩ => e.injective
    ((Quotient.out_eq (e i)).symm.trans
      ((Quotient.sound (s := simpleSetoid M.carrier) (a := Quotient.out (e i))
        (b := Quotient.out (e j))
        ⟨(hs i).symm ≪≫ f ≪≫ hs j⟩).trans (Quotient.out_eq (e j))))
  have o : HomOrthogonal X := FSymbol.homOrthogonal_of_simple (k := ℂ) X hsimple hinj
  have hsc : ∀ i (f : X i ⟶ X i), ∃ c : ℂ, f = c • 𝟙 (X i) := fun i f =>
    haveI := hsimple i
    FSymbol.exists_eq_smul_id_of_simple (X i) f
  have hdec : ∀ m : M.carrier, Nonempty (Decomposition X m) :=
    FSymbol.nonempty_decomposition_of_simple (k := ℂ) X fun Z hZ => by
      let c := SimpleClass.mk Z
      obtain ⟨f⟩ : Nonempty (Z ≅ c.out) :=
        (simpleSetoid M.carrier).iseqv.symm (Quotient.mk_out (s := simpleSetoid M.carrier) ⟨Z, hZ⟩)
      exact ⟨e.symm c, ⟨f ≪≫ eqToIso (by simp) ≪≫ (hs (e.symm c)).symm⟩⟩
  choose p hp using fun j => exists_homFunctor M (X j)
  have : ∀ A B : M.carrier, Module.Finite ℂ (A ⟶ B) := fun A B => IsLocallyFinite.finite_hom A B
  -- the values of the morphisms out of the simple objects at the simple objects
  have hdiag : ∀ j, Nonempty ((p j).toFunctor.obj (X j) ≅ 𝟙_ (FinTensorCat.vect ℂ).carrier) :=
    fun j => by
      have := hsimple j
      have : Module.Finite ℂ (End (X j)) := IsLocallyFinite.finite_hom _ _
      obtain ⟨i⟩ := hp j (X j)
      exact ⟨i ≪≫ (LinearEquiv.ofBijective (Algebra.linearMap ℂ (End (X j)))
        (IsLocallyFinite.bijective_algebraMap_end ℂ (X j))).symm.toFGModuleCatIso⟩
  have hoff : ∀ i j, i ≠ j → IsZero ((p j).toFunctor.obj (X i)) := fun i j h => by
    obtain ⟨f⟩ := hp j (X i)
    refine IsZero.of_iso ((IsZero.iff_id_eq_zero _).2 ?_) f
    refine InducedCategory.hom_ext (ModuleCat.hom_ext (LinearMap.ext fun (φ : X j ⟶ X i) => ?_))
    exact (o.eq_zero (Ne.symm h) φ).trans rfl
  have hlin : ∀ j, IsRightExactLinear ℂ (p j ≫ s j).toFunctor :=
    fun j => (p j ≫ s j).isRightExactLinear
  have : ∀ j, (p j ≫ s j).toFunctor.Additive := fun j => (hlin j).1
  have : ∀ j, (p j ≫ s j).toFunctor.Linear ℂ := fun j => (hlin j).2.1
  have : ∀ j, (s j).toFunctor.Additive := fun j => (s j).isRightExactLinear.1
  obtain ⟨a, b, hab, hab', htot⟩ := exists_biproduct_id o hsc hdec
    (fun j => (p j ≫ s j).toFunctor) (fun j => ⟨(s j).toFunctor.mapIso (hdiag j).some⟩)
    fun i j h => (s j).toFunctor.map_isZero (hoff i j h)
  -- back among bimodule functors
  let A : ∀ j, p j ≫ s j ⟶ 𝟙 M := fun j =>
    ⟨a j, isBimoduleTransformation_vect (f := p j ≫ s j) (g := 𝟙 M) (a j)⟩
  let B : ∀ j, 𝟙 M ⟶ p j ≫ s j := fun j =>
    ⟨b j, isBimoduleTransformation_vect (f := 𝟙 M) (g := p j ≫ s j) (b j)⟩
  have := isEquivalence_evalAt_unit R
  let ev := ArrowModule.evalAt (M := R) R (𝟙_ (FinTensorCat.vect ℂ).carrier)
  refine ⟨{
    n := _, s := s, p := p, ι := A, π := B
    ι_π := fun j => BimoduleFunctor.hom_ext (hab j)
    ι_π_ne := fun i j h => BimoduleFunctor.hom_ext (hab' i j h)
    total := ?_
    diag := fun j => ⟨ev.preimageIso (hdiag j).some⟩
    offDiag := fun i j h => (IsZero.iff_id_eq_zero _).2 (ev.map_injective
      ((hoff i j h).eq_of_src _ _))
    simple := hsimple, orth := o, decomp := hdec }⟩
  let val : (𝟙 M ⟶ 𝟙 M) →+ ((𝟙 M : M ⟶ M).toFunctor ⟶ (𝟙 M : M ⟶ M).toFunctor) :=
    AddMonoidHom.mk' (fun η => η.1) fun _ _ => rfl
  exact BimoduleFunctor.hom_ext ((map_sum val (fun j => B j ≫ A j) Finset.univ).trans htot)

end HigherFusion
