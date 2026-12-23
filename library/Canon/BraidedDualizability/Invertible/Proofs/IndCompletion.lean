import Canon.BraidedDualizability.BrFus.Proofs.Closure.FiniteSemisimple
import Canon.BraidedDualizability.BrFus.Proofs.Closure.MultifusionOfInd
import Canon.Lemmas.CategoryTheory.MonoidalDual
import Canon.Lemmas.PrTensor.IndSimple
import Canon.Lemmas.TensorCat.SimpleUnit
import Canon.Other.Proofs.HigherCategory.BraidedMorita.Nondegenerate
import Canon.Other.Proofs.Lemmas.Category.CocontinuousModuleFunctor.UnitEquivalence
import Canon.Other.Proofs.Lemmas.Category.IndFiniteSemisimple.DualsOfRetracts
import Canon.Other.Proofs.Lemmas.Category.MuegerCentre.Basic
import Canon.Other.Proofs.Lemmas.Category.MuegerCentre.Image
import Canon.TensorCat.Centralizer

/-!
# Ind-completions of braided fusion categories

Every ind-completion of a braided fusion category is a braided fusion category in the presentable
setting (`isBraidedFusion`), non-degenerate exactly when the braided fusion category has trivial
Müger centre (`mugerCenter_iff`).
-/

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace BraidedDualizability.Invertible

attribute [local instance] Cardinal.fact_isRegular_aleph0

/-- In an ind-completion every compact object is a retract of a value. -/
theorem exists_retract_obj {M₀ : Type (u + 1)} [Category.{u} M₀] {M : Type (u + 1)}
    [Category.{u} M] {I : M₀ ⥤ M} (hI : IsIndCompletion I) (Y : M)
    [IsFinitelyPresentable.{u} Y] : ∃ x, Nonempty (Retract Y (I.obj x)) := by
  obtain ⟨J, _, _, F, c, ⟨hc⟩, ⟨e⟩⟩ := hI.exists_isColimit Y
  obtain ⟨j, p, hp⟩ := IsFinitelyPresentable.exists_hom_of_isColimit hc e.inv
  exact ⟨F.obj j, ⟨⟨p, c.ι.app j ≫ e.hom, by rw [reassoc_of% hp, e.inv_hom_id]⟩⟩⟩

variable {k : Type u} [Field k] {A₀ : Type (u + 1)} [Category.{u} A₀] [Preadditive A₀]
  [Linear k A₀] [MonoidalCategory A₀] [BraidedCategory A₀] [TensorCat.IsFusion k A₀]
  (X : BrTensCat k) (I : A₀ ⥤ X.carrier) [I.Braided] [I.Additive] [I.Linear k]
  (hI : IsIndCompletion I)

include hI

/-- The ind-completion of a braided fusion category is a braided fusion category. -/
theorem isBraidedFusion : (Canon.Bridge.PrTensorCells.br X).IsBraidedFusion := by
  have : IsFiniteSemisimple k X.carrier :=
    ⟨A₀, inferInstance, inferInstance, inferInstance, I, inferInstance, inferInstance,
      inferInstance, inferInstance, hI⟩
  obtain ⟨hA, hind⟩ := Closure.exists_isIndFiniteSemisimple this
  have hpr := X.isPrTensor
  let : Abelian X.carrier := hA.abelian
  have : MonoidalPreadditive X.carrier := hpr.monoidalPreadditiveB
  have : MonoidalLinear k X.carrier := hpr.monoidalLinear
  have := TensorCat.IsLocallyFinite.hasKernels k A₀
  have := TensorCat.IsFusion.simple_unit k A₀
  have := hI.full
  have := hI.faithful
  have hss : ∀ B : A₀, ∃ (n : ℕ) (T : Fin n → A₀) (b : Bicone T),
      (∀ i, Simple (T i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (B ≅ b.pt) :=
    TensorCat.IsSemisimple.isSemisimpleObject
  have hcol : ∀ Y : X.carrier, ∃ (J : Type u) (_ : SmallCategory J) (F : J ⥤ A₀)
      (c : Cocone (F ⋙ I)), Nonempty (IsColimit c) ∧ Nonempty (c.pt ≅ Y) := fun Y => by
    obtain ⟨J, i, -, F, c, h⟩ := hI.exists_isColimit Y
    exact ⟨J, i, F, c, h⟩
  have := PrTensorLemmas.simple_obj_of_simple I hss hcol (𝟙_ A₀)
  suffices h : Canon.IsIndFusionCategory k X.carrier from ⟨hA, h⟩
  exact
    { toIsIndFiniteSemisimple := hind
      preservesColimits_tensorLeft := hpr.preservesColimits_tensorLeft
      preservesColimits_tensorRight := hpr.preservesColimits_tensorRight
      hasDuals_of_compact := Canon.IsIndFiniteSemisimple.hasDuals_of_retracts k fun S hS => by
        obtain ⟨T, -, ⟨e⟩⟩ := PrTensorLemmas.exists_simple_iso_obj I hss hcol S
        obtain ⟨hR⟩ := TensorCat.IsMultitensor.rigid (k := k) (C := A₀)
        exact ⟨I.obj T, ⟨⟨e.hom, e.inv, e.hom_inv_id⟩⟩,
          ⟨{ leftDual := I.obj (ᘁT), exact := Functor.Monoidal.mapExactPairing I (ᘁT) T }⟩,
          ⟨{ rightDual := I.obj (Tᘁ), exact := Functor.Monoidal.mapExactPairing I T (Tᘁ) }⟩⟩
      simple_unit := Simple.of_iso (Functor.Monoidal.εIso I)
      end_unit := fun f => by
        obtain ⟨g, hg⟩ := I.map_surjective (η I ≫ f ≫ ε I)
        obtain ⟨c, hc⟩ := (TensorCat.IsFusion.unit_end (k := k) (C := A₀)).2 g
        refine ⟨c, ?_⟩
        rw [← cancel_epi (η I), ← cancel_mono (ε I), Category.assoc, Category.assoc, ← hg, ← hc,
          Algebra.algebraMap_eq_smul_one, End.one_def, I.map_smul, I.map_id, Linear.smul_comp,
          Linear.comp_smul]
        simp }

/-- The ind-completion of a braided fusion category is non-degenerate exactly when the braided
fusion category has trivial Müger centre. -/
theorem mugerCenter_iff :
    (Canon.Bridge.PrTensorCells.br X).IsNondegenerate ↔
      TensorCat.HasTrivialMugerCenter A₀ := by
  obtain ⟨a, ha⟩ := TensorCat.IsLocallyFinite.abelian (k := k) (C := A₀)
  subst ha
  have := Abelian.hasFiniteBiproducts (C := A₀)
  have := hI.full
  have := hI.faithful
  -- a finite sum of units goes to a finite sum of units
  have key : ∀ {n : ℕ} (b : Bicone fun _ : Fin n => 𝟙_ X.carrier), b.IsBilimit →
      Nonempty (I.obj (⨁ fun _ : Fin n => 𝟙_ A₀) ≅ b.pt) := fun {n} b hb =>
    have hIb := isBilimitOfPreserves I (biproduct.isBilimit fun _ : Fin n => 𝟙_ A₀)
    ⟨hIb.isColimit.coconePointsIsoOfNatIso hb.isColimit
      (Discrete.natIso fun _ => (Functor.Monoidal.εIso I).symm)⟩
  constructor
  · intro h x hx
    have hc : Canon.centralizer (C := X.carrier) (fun Y => IsFinitelyPresentable.{u} Y)
        (I.obj x) := fun Y hY => by
      have : IsFinitelyPresentable.{u} Y := hY
      obtain ⟨y, ⟨r⟩⟩ := exists_retract_obj hI Y
      exact Canon.Centralizes.of_retract_right r (Canon.Centralizes.map I (hx y trivial))
    obtain ⟨n, b, ⟨hb⟩, ⟨e⟩⟩ := h (I.obj x) (hI.isFinitelyPresentable_obj x) hc
    obtain ⟨f⟩ := key b hb
    exact ⟨n, biproduct.bicone _, ⟨biproduct.isBilimit _⟩, ⟨I.preimageIso (e ≪≫ f.symm)⟩⟩
  · intro h (Y : X.carrier) (hY : IsFinitelyPresentable.{u} Y)
      (hc : Canon.centralizer (C := X.carrier) (fun Y => IsFinitelyPresentable.{u} Y) Y)
    obtain ⟨z, ⟨r⟩⟩ := exists_retract_obj hI Y
    obtain ⟨x, ⟨e⟩⟩ := Canon.CocontinuousModuleFunctor.exists_iso_of_retract I r
    have hx : TensorCat.mugerCenter A₀ x := fun y _ => Canon.Centralizes.of_map I <| by
      have h₁ : (β_ Y (I.obj y)).hom ≫ (β_ (I.obj y) Y).hom = 𝟙 (Y ⊗ I.obj y) :=
        hc (I.obj y) (hI.isFinitelyPresentable_obj y)
      change (β_ (I.obj x) (I.obj y)).hom ≫ (β_ (I.obj y) (I.obj x)).hom = 𝟙 _
      rw [← cancel_mono (e.hom ▷ I.obj y), Category.assoc, Category.id_comp,
        ← BraidedCategory.braiding_naturality_right,
        ← BraidedCategory.braiding_naturality_left_assoc]
      exact (congrArg (fun t => e.hom ▷ I.obj y ≫ t) h₁).trans (Category.comp_id _)
    obtain ⟨n, b, ⟨hb⟩, ⟨f⟩⟩ := h x hx
    obtain ⟨hA, -⟩ := isBraidedFusion X I hI
    have : HasFiniteProducts X.carrier := hA.hasFiniteProducts
    have : HasFiniteBiproducts X.carrier := HasFiniteBiproducts.of_hasFiniteProducts
    let c := biproduct.bicone fun _ : Fin n => 𝟙_ X.carrier
    obtain ⟨g⟩ := key c (biproduct.isBilimit _)
    let hc' : c.IsBilimit := biproduct.isBilimit _
    exact ⟨n, c, ⟨hc'⟩,
      ⟨e.symm ≪≫ I.mapIso (f ≪≫ biproduct.uniqueUpToIso _ hb) ≪≫ g⟩⟩

end BraidedDualizability.Invertible
