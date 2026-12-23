/-
Cells commuting with translations of their ends go both ways at semisimple labels.
-/
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.LevelTwo
import Canon.FusionFieldTheory.Proofs.Boundary.TransferImage
import Canon.Lemmas.Bicategory.WhiskerEquivalence
import Canon.Lemmas.CobordismLow.DimensionTwo.InvertibleMorphism
import Canon.Lemmas.FusionFieldTheory.Boundary.LinearHoms
import Canon.Lemmas.FusionFieldTheory.Powers.FixedReverse

/-!
# Cells commuting with translations

A family over the circle of arrows between two families of objects has at the values a
translation of each end, an invertible 1-morphism, and carries the one to the other; its cells are
those which commute with these isomorphisms. Along a transfer from bimodule functors composition
with a 1-morphism is isomorphic to composition with a bimodule functor, so it is linear. So in
characteristic zero two different commuting cells between semisimple labels give two back.

## Main definitions and results

* `FusionFieldTheory.Boundary.TwistedSymm`: two different commuting morphisms go both ways.
* `FusionFieldTheory.Boundary.twistedSymm_of_transfer`: **along a transfer.**
-/

open CategoryTheory Bicategory HigherCat HigherCat.NUpleSimplicialSpace TensorCat
open CobordismLow.DimensionTwo.DualPart
open FusionFieldTheory.Dualizable

noncomputable section

namespace FusionFieldTheory.Boundary

universe w₁ v₁ u₁

/-- Two different morphisms commuting with isomorphisms between the images of their ends under
two functors give two back. -/
def TwistedSymm {H K : Type*} [Category H] [Category K] (A B : H ⥤ K) : Prop :=
  ∀ {P Q : H} (μ : A.obj P ≅ B.obj P) (ν : A.obj Q ≅ B.obj Q),
    (∃ θ θ' : P ⟶ Q, θ ≠ θ' ∧ A.map θ ≫ ν.hom = μ.hom ≫ B.map θ ∧
      A.map θ' ≫ ν.hom = μ.hom ≫ B.map θ') →
      ∃ θ θ' : Q ⟶ P, θ ≠ θ' ∧ A.map θ ≫ μ.hom = ν.hom ≫ B.map θ ∧
        A.map θ' ≫ μ.hom = ν.hom ≫ B.map θ'

variable {k : Type} [Field k] [CharZero k] {C E : FinTensorCat.{0, 0, 1} k}
  {T : Type u₁} [Bicategory.{w₁, v₁} T] {ι : Type} {q : ι → FinBimodCat k C E} {p : ι → T}

/-- **Along a transfer.** Composition on both sides with invertible loops at the images of
semisimple labels has the symmetry. -/
theorem twistedSymm_of_transfer (Φ : HomTransfer q p) (hC : IsSeparable k C.carrier)
    (hE : IsSeparable k E.carrier) {i j : ι} [IsSemisimple (q i).carrier]
    [IsSemisimple (q j).carrier] {t : p i ⟶ p i}
    (ht : CobordismLow.DimensionTwo.DualPart.IsInvertible t) {t' : p j ⟶ p j}
    (ht' : CobordismLow.DimensionTwo.DualPart.IsInvertible t') :
    TwistedSymm (postcomp (p i) t' ⋙ precomp (p j) t) (𝟭 (p i ⟶ p j)) := by
  intro P Q μ ν h
  obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ := ht
  obtain ⟨g', ⟨η'⟩, ⟨ε'⟩⟩ := ht'
  have : (precomp (p j) t).IsEquivalence :=
    (precompEquivalenceOfIso η ε (p j)).isEquivalence_functor
  have : (postcomp (p i) t').IsEquivalence :=
    (postcompEquivalenceOfIso η' ε' (p i)).isEquivalence_functor
  let u := (Φ.equiv i i).inverse.obj t
  let u' := (Φ.equiv j j).inverse.obj t'
  let F := (Φ.equiv i j).functor
  have eA : precomp (q j) u ⋙ F ≅ F ⋙ precomp (p j) t :=
    (Functor.leftUnitor _).symm ≪≫ Functor.isoWhiskerRight (Φ.equiv i j).unitIso _ ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft F (Φ.precompIso j t)
  have eB : postcomp (q i) u' ⋙ F ≅ F ⋙ postcomp (p i) t' :=
    (Functor.leftUnitor _).symm ≪≫ Functor.isoWhiskerRight (Φ.equiv i j).unitIso _ ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft F (Φ.postcompIso i u' ≪≫
        (postcomposing (p i) (p j) (p j)).mapIso ((Φ.equiv j j).counitIso.app t'))
  let A₀ := postcomp (q i) u' ⋙ precomp (q j) u
  have e : A₀ ⋙ F ≅ F ⋙ postcomp (p i) t' ⋙ precomp (p j) t :=
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ eA ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight eB _ ≪≫ Functor.associator _ _ _
  have : (A₀ ⋙ F).IsEquivalence := Functor.isEquivalence_of_iso e.symm
  have : A₀.IsEquivalence := Functor.isEquivalence_of_comp_right _ F
  have : ∀ f g : q i ⟶ q j, Module.Finite k (f ⟶ g) := finite_hom
  exact exists_two_twisted_symm (k := k) A₀ (𝟭 _) F F
    (postcomp (p i) t' ⋙ precomp (p j) t) (𝟭 _) e (F.leftUnitor ≪≫ F.rightUnitor.symm)
    (exists_bimodule_regular hC hE) μ ν h

end FusionFieldTheory.Boundary
