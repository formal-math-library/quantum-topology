/-
The fold of pairs of labels at a circle as a functor giving labels of slabs.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.FoldArrows
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.SlabPairs
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.SlicedComposition

/-!
# The fold of two circles, read on bimodule functors

Let labels of two circles and of no circle be given whose projections are the category of a circle
and the unit. Read on bimodule functors through transfers, the fold of pairs of 1-morphisms from
two circles to none commutes with composition and takes a pair to the functor it induces on the
composite.

* `FusionFieldTheory.Handles.exists_eq_smul_id_regular`: the unit has scalar endomorphisms.
* `FusionFieldTheory.Handles.exists_foldSlab`: **the fold as pairs of labels.**
-/

universe w

open CategoryTheory Bicategory Simplicial Opposite

noncomputable section

namespace FusionFieldTheory.Handles

open HigherCat NUpleSimplicialSpace Dualizable CobordismLow.DimensionTwo.DualPart
open TensorCat TensorCat.FinBimodCat
open TensorCat.FinTensorCat (vect)

variable {k : Type w} [Field k]

/-- The endomorphisms of the identity of vector spaces are scalars. -/
theorem exists_eq_smul_id_regular (φ : 𝟙 (regular (vect k)) ⟶ 𝟙 (regular (vect k))) :
    ∃ a : k, φ = a • 𝟙 _ := by
  have := isEquivalence_evalUnit_vect (k := k) (regular (vect k))
  let one : FGModuleCat.{w} k := MonoidalCategoryStruct.tensorUnit (FGModuleCat.{w} k)
  let e : (one ⟶ one) ≃ₗ[k] one :=
    InducedCategory.homLinearEquiv ≪≫ₗ ModuleCat.homLinearEquiv ≪≫ₗ
      LinearMap.ringLmapEquivSelf k k _
  obtain ⟨a, ha⟩ : ∃ a : k, ((evalUnit (regular (vect k))).map φ : one ⟶ one) = a • 𝟙 one := by
    refine ⟨e ((evalUnit (regular (vect k))).map φ : one ⟶ one), e.injective ?_⟩
    rw [map_smul]
    exact (mul_one _).symm
  exact ⟨a, (evalUnit (regular (vect k))).map_injective ha⟩

variable [PerfectField k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3}

/-- **The fold as pairs of labels.** With transfers, the fold of pairs of 1-morphisms between the
labels of two circles and of none gives functors `W`, `W₀` of pairs which commute with composition,
take pairs to induced functors and have scalar endomorphisms at the unit. -/
theorem exists_foldSlab (P : TCPresentation k A) {e : (A.obj (0 : ℕ)).Obj}
    (hobj : P.obj (vect k) = gammaBase A e (1 : ℕ))
    (L : FinBimodCat k (vect k) (vect k) →
      ((A.obj (1 : ℕ)).homSpace (gammaBase A e (1 : ℕ)) (gammaBase A e (1 : ℕ))).Obj)
    (hL : ∀ M, L M ≍ P.one M) {Q Q₂ : FinBimodCat k (vect k) (vect k)} (c : Composite Q Q Q₂)
    (z : Bool → ((A.obj (2 : ℕ)).homSpace (gammaBase A e (2 : ℕ)) (gammaBase A e (2 : ℕ))).Obj)
    (hz : ∀ (b : Bool) (β : Fin 2),
      Nonempty (hoCat.mk (objMap (labelHubMap e (SegalGamma.segalMorphism 2 β)) (z b)) ≅
        hoCat.mk (L (cond b Q (regular (vect k)))))) :
    ∃ (Ψ₁ : HomTransfer (fun b => cond b Q (regular (vect k))) fun b =>
        pt (isCompleteNFoldSegal_homSpace P.complete _ _)
          (objMap (labelHubMap e (SegalGamma.segalMorphism 2 0)) (z b)))
      (Ψ₂ : HomTransfer (fun b => cond b Q (regular (vect k))) fun b =>
        pt (isCompleteNFoldSegal_homSpace P.complete _ _)
          (objMap (labelHubMap e (SegalGamma.segalMorphism 2 1)) (z b)))
      (Ψ₃ : HomTransfer (fun b => cond b Q₂ (regular (vect k))) fun b =>
        pt (isCompleteNFoldSegal_homSpace P.complete _ _)
          (objMap (labelHubMap e SegalGamma.fold) (z b))),
      let N := pairSlice Ψ₁ Ψ₂ Ψ₃ fun i j => arrBifunctor _ _ _
        (labelHubMap e (SegalGamma.segalMorphism 2 0))
        (labelHubMap e (SegalGamma.segalMorphism 2 1))
        (labelHubMap e SegalGamma.fold)
        (pairFunctor _ _ _ (isEquivalence_homPair_proj P.monoidal.1 e)) (z i) (z j)
      ∃ ι : ∀ (a : (Q ⟶ regular (vect k)) × (Q ⟶ regular (vect k)))
          (u : (regular (vect k) ⟶ regular (vect k)) × (regular (vect k) ⟶ regular (vect k))),
          (N true false).obj a ≫ (N false false).obj u ≅
            (N true false).obj (a.1 ≫ u.1, a.2 ≫ u.2),
        (∀ {a a' : (Q ⟶ regular (vect k)) × (Q ⟶ regular (vect k))} (φ : a ⟶ a')
            {u u' : (regular (vect k) ⟶ regular (vect k)) × (regular (vect k) ⟶ regular (vect k))}
            (ψ : u ⟶ u'),
          ((N true false).map φ ▷ (N false false).obj u ≫
              (N true false).obj a' ◁ (N false false).map ψ) ≫ (ι a' u').hom =
            (ι a u).hom ≫ (N true false).map
              (Prod.mkHom (φ.1 ▷ u.1 ≫ a'.1 ◁ ψ.1) (φ.2 ▷ u.2 ≫ a'.2 ◁ ψ.2))) ∧
        (∀ x y R, c.IsInduced (Composite.leftUnit (regular (vect k))) x y R →
          Nonempty ((N true false).obj (x, y) ≅ R)) ∧
        (∀ φ : ((N false false).obj (𝟙 (regular (vect k)), 𝟙 (regular (vect k))) :
              regular (vect k) ⟶ regular (vect k)) ⟶
            (N false false).obj (𝟙 (regular (vect k)), 𝟙 (regular (vect k))),
          ∃ a : k, φ = a • 𝟙 ((N false false).obj (𝟙 (regular (vect k)), 𝟙 (regular (vect k))) :
              regular (vect k) ⟶ regular (vect k))) ∧
        (∀ i j (F : cond i Q (regular (vect k)) ⟶ cond j Q (regular (vect k)))
          (f : (((A.obj (1 : ℕ)).homSpace (gammaBase A e (1 : ℕ)) (gammaBase A e (1 : ℕ))).homSpace
            (L (cond i Q (regular (vect k)))) (L (cond j Q (regular (vect k))))).Obj),
          f ≍ P.two F → IsConjugate ((Ψ₁.equiv i j).functor.obj F)
            (Colour.arr (isCompleteNFoldSegal_homSpace P.complete _ _) f)) ∧
        ∀ i j (F : cond i Q (regular (vect k)) ⟶ cond j Q (regular (vect k)))
          (f : (((A.obj (1 : ℕ)).homSpace (gammaBase A e (1 : ℕ)) (gammaBase A e (1 : ℕ))).homSpace
            (L (cond i Q (regular (vect k)))) (L (cond j Q (regular (vect k))))).Obj),
          f ≍ P.two F → IsConjugate ((Ψ₂.equiv i j).functor.obj F)
            (Colour.arr (isCompleteNFoldSegal_homSpace P.complete _ _) f) := by
  let cs : ∀ b : Bool, Composite (cond b Q (regular (vect k))) (cond b Q (regular (vect k)))
      (cond b Q₂ (regular (vect k))) := fun b => match b with
    | true => c
    | false => Composite.leftUnit (regular (vect k))
  obtain ⟨Ψ₁, Ψ₂, Ψ₃, c₁, c₂, hval⟩ := exists_inducedFold P hobj cs L hL z (fun b => hz b 0)
    fun b => hz b 1
  refine ⟨Ψ₁, Ψ₂, Ψ₃, ?_⟩
  intro N
  obtain ⟨ι, hι⟩ := exists_pairSlice_comp Ψ₁ Ψ₂ Ψ₃ _ (fun i j l => by
    obtain ⟨τ⟩ := nonempty_pairFunctor_comp (labelHubMap e (SegalGamma.segalMorphism 2 0))
      (labelHubMap e (SegalGamma.segalMorphism 2 1)) (labelHubMap e SegalGamma.fold)
      (isEquivalence_homPair_proj P.monoidal.1 e)
      (isCompleteNFoldSegal_homSpace (P.monoidal.2 (2 : ℕ)) _ _)
      (isCompleteNFoldSegal_homSpace P.complete _ _)
      (isCompleteNFoldSegal_homSpace P.complete _ _)
      (isCompleteNFoldSegal_homSpace P.complete _ _) (z i) (z j) (z l)
    exact exists_arrBifunctor_comp _ _ _ (labelHubMap e (SegalGamma.segalMorphism 2 0))
      (labelHubMap e (SegalGamma.segalMorphism 2 1)) (labelHubMap e SegalGamma.fold) _
      (z i) (z j) (z l) τ)
    true false false
  refine ⟨ι, hι, fun x y R h => nonempty_pairSlice_obj_iso Ψ₁ Ψ₂ Ψ₃ _
    (hval true false x y R h).some, fun φ => ?_, c₁, c₂⟩
  obtain ⟨t⟩ := nonempty_pairSlice_obj_iso Ψ₁ Ψ₂ Ψ₃ (fun i j => arrBifunctor _ _ _
      (labelHubMap e (SegalGamma.segalMorphism 2 0)) (labelHubMap e (SegalGamma.segalMorphism 2 1))
      (labelHubMap e SegalGamma.fold)
      (pairFunctor _ _ _ (isEquivalence_homPair_proj P.monoidal.1 e)) (z i) (z j))
    (i := false) (j := false) (hval false false _ _ _ ⟨_, (cs false).isInducedIso_refl⟩).some
  obtain ⟨a, ha⟩ := exists_eq_smul_id_regular (t.inv ≫ φ ≫ t.hom)
  refine ⟨a, ?_⟩
  calc φ = t.hom ≫ (t.inv ≫ φ ≫ t.hom) ≫ t.inv := by simp
    _ = a • 𝟙 _ := by rw [ha]; simp

end FusionFieldTheory.Handles
