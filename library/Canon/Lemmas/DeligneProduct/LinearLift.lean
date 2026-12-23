/-
The braided monoidal functor from the linear product induced by a Deligne product functor, and
the uniqueness of the braided Deligne product.
-/
import Canon.Lemmas.DeligneProduct.BilinearLift
import Canon.Lemmas.TensorCat.BraidedEnvelope
import Canon.TensorCat.Deligne
import Canon.TensorCat.DeligneProduct
import Canon.TensorCat.ProdBraided

/-!
# The braided Deligne product is unique

Let `T : C × D ⥤ E` exhibit `E` as the Deligne product of the `k`-linear categories `C` and `D`
(`TensorCat.IsDeligneProduct`).

* `TensorCat.IsDeligneProduct.linearLift`: the functor from the `k`-linear product `C ⊗ₖ D`
  (`TensorCat.LinearProduct`) to `E` that is `T` on objects and sends a tensor `f ⊗ g` to
  `T (f, g)`. It is linear, full and faithful, and every object of `E` is a finite direct sum
  of its values.
* `TensorCat.IsDeligneProduct.linearLiftBraided`: when `T` is monoidal and braided for the
  product braiding (`TensorCat.IsProdBraided`), the functor is braided for the factorwise
  braiding of `C ⊗ₖ D`.
* `TensorCat.IsDeligneProduct.isBraidedEquivalent`: two braided Deligne products of the same
  braided categories are braided equivalent.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorProduct
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w v u₁ u₂ u₃ u₄

namespace TensorCat

namespace IsDeligneProduct

section Lift

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D]
  {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E]
  {T : C × D ⥤ E}

/-- A functor exhibiting a Deligne product is bilinear on morphisms. -/
theorem exists_linearMap_tmul (h : IsDeligneProduct k T) (X X' : C) (Y Y' : D) :
    ∃ e : ((X ⟶ X') ⊗[k] (Y ⟶ Y')) →ₗ[k] (T.obj (X, Y) ⟶ T.obj (X', Y')),
      ∀ f g, e (f ⊗ₜ[k] g) = T.map (Prod.mkHom f g) := by
  obtain ⟨e, he⟩ := h.exists_homEquiv X X' Y Y'
  exact ⟨e.toLinearMap, he⟩

/-- The functor from the `k`-linear product `C ⊗ₖ D` induced by a Deligne product functor `T`:
it is `T` on objects and sends a tensor `f ⊗ g` of morphisms to `T (f, g)`. -/
noncomputable abbrev linearLift (h : IsDeligneProduct k T) : LinearProduct k C D ⥤ E :=
  bilinearLift h.exists_linearMap_tmul

/-- The induced functor is bijective on morphisms. -/
theorem bijective_linearLift_map (h : IsDeligneProduct k T) (p q : LinearProduct k C D) :
    Function.Bijective (h.linearLift.map : (p ⟶ q) → _) := by
  obtain ⟨e, he⟩ := h.exists_homEquiv p.1 q.1 p.2 q.2
  have : (h.exists_linearMap_tmul p.1 q.1 p.2 q.2).choose = e.toLinearMap :=
    TensorProduct.ext' fun f g =>
      ((h.exists_linearMap_tmul p.1 q.1 p.2 q.2).choose_spec f g).trans (he f g).symm
  change Function.Bijective (h.exists_linearMap_tmul p.1 q.1 p.2 q.2).choose
  rw [this]
  exact e.bijective

instance linearLift_full (h : IsDeligneProduct k T) : h.linearLift.Full where
  map_surjective {p q} := (h.bijective_linearLift_map p q).2

instance linearLift_faithful (h : IsDeligneProduct k T) : h.linearLift.Faithful where
  map_injective {p q} := fun {_ _} hst => (h.bijective_linearLift_map p q).1 hst

/-- Every object of a Deligne product is a finite direct sum of values of the induced functor
from the linear product. -/
theorem exists_bicone_linearLift (h : IsDeligneProduct k T) (Z : E) :
    ∃ (n : ℕ) (a : Fin n → LinearProduct k C D) (b : Bicone fun i => h.linearLift.obj (a i)),
      Nonempty b.IsBilimit ∧ Nonempty (b.pt ≅ Z) := by
  obtain ⟨n, X, Y, b, hb, hZ⟩ := h.exists_biproduct Z
  exact ⟨n, fun i => (X i, Y i), b, hb, hZ⟩

end Lift

section Braided

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [MonoidalPreadditive D] [MonoidalLinear k D] [BraidedCategory D]
  {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [MonoidalPreadditive E] [BraidedCategory E]
  {T : C × D ⥤ E} [T.Monoidal]

attribute [local instance] bilinearLiftMonoidal

/-- The functor from the linear product induced by a monoidal Deligne product functor that is
braided for the product braiding is braided, for the factorwise braiding of the linear
product. -/
@[instance_reducible]
noncomputable def linearLiftBraided (h : IsDeligneProduct k T) (hb : IsProdBraided T) :
    h.linearLift.Braided :=
  bilinearLiftBraided h.exists_linearMap_tmul hb

/-- **The braided Deligne product is unique.** Two monoidal functors on `C × D` that exhibit
braided linear monoidal categories `E` and `E'` as Deligne products of the braided categories
`C` and `D`, each braided for the product braiding, have braided equivalent targets. -/
theorem isBraidedEquivalent {E' : Type u₄} [Category.{v} E'] [Preadditive E'] [Linear k E']
    [MonoidalCategory E'] [MonoidalPreadditive E'] [BraidedCategory E'] {T' : C × D ⥤ E'}
    [T'.Monoidal] (h : IsDeligneProduct k T) (hb : IsProdBraided T)
    (h' : IsDeligneProduct k T') (hb' : IsProdBraided T') : IsBraidedEquivalent k E E' := by
  have := h.hasFiniteBiproducts
  have := h'.hasFiniteBiproducts
  let _ := h.linearLiftBraided hb
  let _ := h'.linearLiftBraided hb'
  exact isBraidedEquivalent_of_fullyFaithful_of_biproduct k h.linearLift h'.linearLift
    h.exists_bicone_linearLift h'.exists_bicone_linearLift

end Braided

end IsDeligneProduct

end TensorCat
