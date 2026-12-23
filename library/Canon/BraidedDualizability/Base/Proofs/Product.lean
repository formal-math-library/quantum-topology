/-
Products of tensor and braided tensor categories: translation to
`Canon.TensorCatProduct` and `Canon.BraidedTensorCatProduct`, and existence.
-/
import Canon.BraidedDualizability.Base.Proofs.Universal
import Canon.BraidedDualizability.Base.Proofs.UnitProduct
import Canon.Lemmas.PrTensor.DeligneKellyPrecomp
import Canon.Lemmas.PrTensor.ProductUnique
import Canon.Bridge.Proofs.PrTensor.Cells
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.ProductStructure.Existence

/-!
# Products of tensor categories and of braided tensor categories

* `BraidedDualizability.tensProduct`, `tensProductBack`, `brProduct`, `brProductBack`:
  `TensCat.Product` and `Canon.TensorCatProduct`, and likewise `BrTensCat.Product` and
  `Canon.BraidedTensorCatProduct`, are the same data.
* `BraidedDualizability.exists_tensProduct`, `exists_brProduct`: products exist.
-/

namespace BraidedDualizability

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor
open Functor.LaxMonoidal
open Canon.Bridge.PrTensorCells

universe u

variable {k : Type u} [Field k]

/-- A `TensCat.Product` as a `Canon.TensorCatProduct`, with the same functor. -/
@[reducible]
def tensProduct {C D E : TensCat k} (T : TensCat.Product C D E) :
    Canon.TensorCatProduct (tens C) (tens D) (tens E) where
  box := T.functor
  monoidal := T.monoidal
  isDeligneKellyProduct := isDeligneKellyProduct_iff.1 T.isDeligneKellyProduct

/-- A `Canon.TensorCatProduct` as a `TensCat.Product`, with the same functor. -/
@[reducible]
def tensProductBack {C D E : TensCat k} (T : Canon.TensorCatProduct (tens C) (tens D) (tens E)) :
    TensCat.Product C D E where
  functor := T.box
  monoidal := T.monoidal
  isDeligneKellyProduct := isDeligneKellyProduct_iff.2 T.isDeligneKellyProduct

/-- A `BrTensCat.Product` as a `Canon.BraidedTensorCatProduct`, with the same functor. -/
@[reducible]
def brProduct {A B P : BrTensCat k} (T : BrTensCat.Product A B P) :
    Canon.BraidedTensorCatProduct (br A) (br B) (br P) where
  box := T.functor
  monoidal := T.monoidal
  isDeligneKellyProduct := isDeligneKellyProduct_iff.1 T.isDeligneKellyProduct
  map_braiding x y := T.isProdBraided x.1 y.1 x.2 y.2

/-- A `Canon.BraidedTensorCatProduct` as a `BrTensCat.Product`, with the same functor. -/
@[reducible]
def brProductBack {A B P : BrTensCat k}
    (T : Canon.BraidedTensorCatProduct (br A) (br B) (br P)) : BrTensCat.Product A B P where
  functor := T.box
  monoidal := T.monoidal
  isProdBraided X X' Y Y' := T.map_braiding (X, Y) (X', Y')
  isDeligneKellyProduct := isDeligneKellyProduct_iff.2 T.isDeligneKellyProduct

/-- Two tensor categories have a product. -/
theorem exists_tensProduct (C D : TensCat k) : ∃ E, Nonempty (TensCat.Product C D E) := by
  obtain ⟨P, ⟨T⟩⟩ := Canon.TensorCat.exists_product (tens C) (tens D)
  exact ⟨tensBack P, ⟨tensProductBack T⟩⟩

/-- Two braided tensor categories have a product. -/
theorem exists_brProduct (A B : BrTensCat k) : ∃ P, Nonempty (BrTensCat.Product A B P) := by
  obtain ⟨P, ⟨T⟩⟩ := Canon.BraidedTensorCat.exists_product (br A) (br B)
  exact ⟨brBack P, ⟨brProductBack T⟩⟩

/-- Composing a product with an equivalence of its target gives a product. -/
theorem isDeligneKellyProduct_comp {C D P W : TensCat k} (T : TensCat.Product C D P)
    (Φ : P.carrier ⥤ W.carrier) [Φ.IsEquivalence]
    (hΦ : PrTensor.IsCocontinuousLinear k Φ) :
    PrTensor.IsDeligneKellyProduct k (Functor.curry.obj (T.functor ⋙ Φ)) := by
  have := W.isPrTensor.locallyPresentable
  have := hΦ.1
  have := hΦ.2.1
  have : Φ.asEquivalence.functor.Additive := hΦ.1
  have : Φ.asEquivalence.functor.Linear k := hΦ.2.1
  exact (PrTensorLemmas.isDeligneKellyProduct_comp_equivalence k T.isDeligneKellyProduct
    Φ.asEquivalence).of_iso
      (NatIso.ofComponents (fun _ => NatIso.ofComponents (fun _ => Iso.refl _)))

end BraidedDualizability
