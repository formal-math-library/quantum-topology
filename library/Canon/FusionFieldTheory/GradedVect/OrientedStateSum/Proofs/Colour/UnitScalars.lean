/-
The endomorphisms of the identity cell over the regular bimodule category of vector spaces.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Scalar.Unique
import Canon.FusionFieldTheory.Proofs.Boundary.DescentLabels

/-!
# Monodromies which fix a morphism at the identity over vector spaces

The transformations of the identity of the regular bimodule category of vector spaces are the
scalars. So at a 1-morphism over it an endomorphism of the identity 2-morphism which fixes two
different endomorphisms is the identity.

## Main results

* `FusionFieldTheory.eq_id_of_fixed_regular`: at the regular bimodule category.
* `FusionFieldTheory.eq_id_of_fixed_idHom`: **at an arrow over it.**
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace TensorCat
open FusionFieldTheory.Dualizable (arr pt arrFunctor arrIdIso HomTransfer)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory

variable {k : Type} [Field k]

/-- A scalar which fixes two different scalars is one. -/
theorem eq_id_of_fixed_regular
    {θ θ' ν : 𝟙 (FinBimodCat.regular (FinTensorCat.vect k)) ⟶
      𝟙 (FinBimodCat.regular (FinTensorCat.vect k))}
    (hne : θ ≠ θ') (h : θ ≫ ν = θ) (h' : θ' ≫ ν = θ') : ν = 𝟙 _ := by
  obtain ⟨z, rfl⟩ := scalar_vect_surjective θ
  obtain ⟨z', rfl⟩ := scalar_vect_surjective θ'
  obtain ⟨c, rfl⟩ := scalar_vect_surjective ν
  have hmul : ∀ y : k,
      TCPresentation.IsScalarValue.scalar (FinBimodCat.regular (FinTensorCat.vect k)) y ≫
        TCPresentation.IsScalarValue.scalar (FinBimodCat.regular (FinTensorCat.vect k)) c =
      TCPresentation.IsScalarValue.scalar (FinBimodCat.regular (FinTensorCat.vect k)) (y * c) :=
    fun y ↦ BimoduleFunctor.hom_ext (by
      change (y • 𝟙 (𝟭 _)) ≫ (c • 𝟙 (𝟭 _)) = (y * c) • 𝟙 (𝟭 _)
      exact (Linear.smul_comp _ _ _ y (𝟙 _) _).trans
        ((congrArg (y • ·) (Category.id_comp _)).trans (smul_smul y c _)))
  rw [hmul] at h h'
  have hz := scalar_vect_injective h
  have hz' := scalar_vect_injective h'
  obtain rfl : c = 1 := by
    by_contra hc
    have key : ∀ y, y * c = y → y = 0 := fun y e ↦ by
      have : y * (c - 1) = 0 := by rw [mul_sub, e, mul_one, sub_self]
      exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hc)
    exact hne (by rw [key z hz, key z' hz'])
  refine BimoduleFunctor.hom_ext ?_
  change (1 : k) • 𝟙 (𝟭 _) = 𝟙 (𝟭 _)
  exact one_smul _ _

variable [PerfectField k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (P : TCPresentation k A)
  {X : NUpleSimplicialSpace.{0} 2} (hX : IsCompleteNFoldSegal X)
  (ψ : X ⟶ oneHom (A.obj (1 : ℕ)) (P.obj (FinTensorCat.vect k)) (P.obj (FinTensorCat.vect k)))
  {v : X.Obj} [(hoCat.map (homSpaceMapOfEq ψ (x := v) (y := v) rfl rfl)).IsEquivalence]
  (e : hoCat.mk (objMap ψ v) ≅ hoCat.mk (P.one (FinBimodCat.regular (FinTensorCat.vect k))))

include hX ψ e in
/-- **At an arrow over it** the identity fixes two different endomorphisms only trivially. -/
theorem eq_id_of_fixed_idHom {θ θ' ν : hoCat.mk (X.idHom v) ⟶ hoCat.mk (X.idHom v)}
    (hne : θ ≠ θ') (h : θ ≫ ν = θ) (h' : θ' ≫ ν = θ') : ν = 𝟙 _ := by
  obtain ⟨Φ, -⟩ := Boundary.exists_transfer_labels P hX ψ
    (q := fun _ : Fin 1 ↦ FinBimodCat.regular (FinTensorCat.vect k)) (x := fun _ : Fin 1 ↦ v)
    (fun _ ↦ e)
  let F := arrFunctor hX v v
  let T := (Φ.equiv 0 0).functor
  let i : F.obj (hoCat.mk (X.idHom v)) ≅ T.obj (𝟙 _) := arrIdIso hX v ≪≫ Φ.idIso 0
  let E : (hoCat.mk (X.idHom v) ⟶ hoCat.mk (X.idHom v)) →
      (𝟙 (FinBimodCat.regular (FinTensorCat.vect k)) ⟶ 𝟙 _) :=
    fun η ↦ T.preimage (i.inv ≫ F.map η ≫ i.hom)
  have hE : Function.Injective E := fun a b e ↦ F.map_injective (by
    have := congrArg T.map e
    simpa [E] using this)
  have hcomp : ∀ a b, E a ≫ E b = E (a ≫ b) := fun a b ↦ T.map_injective (by simp [E])
  refine hE ((eq_id_of_fixed_regular (fun e ↦ hne (hE e)) ((hcomp θ ν).trans (congrArg E h))
    ((hcomp θ' ν).trans (congrArg E h'))).trans (T.map_injective (by simp [E])).symm)

end FusionFieldTheory
