import Canon.CobordismLow.DimensionTwo.Proofs.Universal.CapSerre
import Canon.Lemmas.CategoryTheory.Bicategory.ConjugateLoop
import Canon.Lemmas.CobordismGeneral.Values.AdjunctionReflect

/-!
# Adjoints along pseudofunctors that are locally equivalences

If a pseudofunctor is an equivalence on the categories of 1-morphisms, every adjoint of an image
of a 1-morphism is the image of an adjoint, up to isomorphism.

## Main results

* `CobordismGeneral.Algebras.exists_rightAdjoint_of_map`, `exists_leftAdjoint_of_map`
-/

open CategoryTheory Bicategory

namespace CobordismGeneral.Algebras

universe w₁ w₂ v₁ v₂ u₁ u₂

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {D : Type u₂} [Bicategory.{w₂, v₂} D]
  (F : Pseudofunctor B D) [∀ a b : B, (F.mapFunctor a b).Full]
  [∀ a b : B, (F.mapFunctor a b).Faithful] [∀ a b : B, (F.mapFunctor a b).EssSurj] {a b : B}

/-- A right adjoint of an image comes from a right adjoint. -/
theorem exists_rightAdjoint_of_map {f : a ⟶ b} {g' : F.obj b ⟶ F.obj a} (adj : F.map f ⊣ g') :
    ∃ g : b ⟶ a, Nonempty (f ⊣ g) ∧ Nonempty (F.map g ≅ g') := by
  obtain ⟨adj', -⟩ := Values.exists_adjunction_of_map F
    (adj.ofIsoRight ((F.mapFunctor b a).objObjPreimageIso g').symm)
  exact ⟨_, ⟨adj'⟩, ⟨(F.mapFunctor b a).objObjPreimageIso g'⟩⟩

/-- A left adjoint of an image comes from a left adjoint. -/
theorem exists_leftAdjoint_of_map {g : b ⟶ a} {f' : F.obj a ⟶ F.obj b} (adj : f' ⊣ F.map g) :
    ∃ f : a ⟶ b, Nonempty (f ⊣ g) ∧ Nonempty (F.map f ≅ f') := by
  obtain ⟨adj', -⟩ := Values.exists_adjunction_of_map F
    (adj.ofIsoLeft ((F.mapFunctor a b).objObjPreimageIso f').symm)
  exact ⟨_, ⟨adj'⟩, ⟨(F.mapFunctor a b).objObjPreimageIso f'⟩⟩

end CobordismGeneral.Algebras
