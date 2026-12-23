import Canon.Lemmas.FoundationalLemmas.TensorPresentable.RationalVectorSpaces.UnitAndValues
import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.KanExtension.ColimitCriterion
import Canon.Lemmas.InfinityCat.NerveElements
import Canon.Lemmas.InfinityCat.NerveEquivalent

/-!
# No tensor product of vector spaces is strictly commutative

A tensor product on the infinity-category of vector spaces over `ℚ` is a functor of two variables
that is naturally isomorphic to the tensor product over `ℚ`.  If it did not change at all when the
variables are exchanged, then any two endomorphisms of a vector space would commute after tensoring
with that space, which is false for the plane.

## Main results

* `ComplementaryLemmas.lift_snd_fst_comp_ne`: no tensor product is equal to itself with its variables
  exchanged.
-/

open CategoryTheory Simplicial SSet InfinityCat Opposite
open MonoidalCategory CartesianMonoidalCategory
open FoundationalLemmas.TensorPresentable.RatVect
open scoped TensorProduct

noncomputable section

namespace ComplementaryLemmas

namespace StrictSymmetry

/-- If a functor of two variables does not change when they are exchanged, then any two
endomorphisms of an object commute after the first variable is fixed at this object. -/
theorem map_comp_comm_of_swap {C D : Type*} [Category C] [Category D] {F : C × C ⥤ D}
    (h : CategoryTheory.Prod.swap C C ⋙ F = F) {X : C} (f g : X ⟶ X) :
    (Prod.sectR X C ⋙ F).map (f ≫ g) = (Prod.sectR X C ⋙ F).map (g ≫ f) := by
  have hs (f : X ⟶ X) : (Prod.sectR X C ⋙ F).map f =
      F.map (X := (X, X)) (Y := (X, X)) (f, 𝟙 X) := by
    have := Functor.congr_hom h (X := (X, X)) (Y := (X, X)) ((f, 𝟙 X) : (X, X) ⟶ (X, X))
    exact this.trans ((Category.id_comp _).trans (Category.comp_id _))
  have h1 : (Prod.sectR X C ⋙ F).map (f ≫ g) =
      F.map (X := (X, X)) (Y := (X, X)) ((g, f) : (X, X) ⟶ (X, X)) := by
    rw [Functor.map_comp, hs g]
    refine (F.map_comp _ _).symm.trans (congrArg _ (Prod.ext ?_ ?_))
    · exact Category.id_comp g
    · exact Category.comp_id f
  have h2 : (Prod.sectR X C ⋙ F).map (g ≫ f) =
      F.map (X := (X, X)) (Y := (X, X)) ((g, f) : (X, X) ⟶ (X, X)) := by
    rw [Functor.map_comp, hs g]
    refine (F.map_comp _ _).symm.trans (congrArg _ (Prod.ext ?_ ?_))
    · exact Category.comp_id g
    · exact Category.id_comp f
  rw [h1, h2]

/-- A tensor product that does not change when its variables are exchanged is a functor of two
variables with the same property; with the first variable fixed at `W` it is naturally isomorphic
to the tensor product over `ℚ` with `W`. -/
theorem exists_functor {T : (underlying proj : SSet.{1}) ⊗ (underlying proj : SSet.{1}) ⟶
    (underlying proj : SSet.{1})} (hT : vectTensor.IsTensorProduct T)
    (hs : lift (snd _ _) (fst _ _) ≫ T = T) :
    ∃ F : Vect × Vect ⥤ Vect, CategoryTheory.Prod.swap Vect Vect ⋙ F = F ∧
      ∀ W, Nonempty (Prod.sectR W Vect ⋙ F ≅ tensorWith W) := by
  obtain ⟨T₀, hT₀, hval⟩ := exists_isTensorProduct
  let P : nerve (Vect × Vect) ⟶ (underlying proj : SSet.{1}) ⊗ (underlying proj : SSet.{1}) :=
    lift (nerveMap (CategoryTheory.Prod.fst Vect Vect) ≫ underlyingIso.hom)
      (nerveMap (CategoryTheory.Prod.snd Vect Vect) ≫ underlyingIso.hom)
  let F := functorOfNerveMap (P ≫ T ≫ underlyingIso.inv)
  have hF : nerveMap F = P ≫ T ≫ underlyingIso.inv := nerveMap_functorOfNerveMap _
  refine ⟨F, ?_, fun W => ?_⟩
  · suffices h : nerveMap (CategoryTheory.Prod.swap Vect Vect ⋙ F) = nerveMap F from
      NerveCone.nerveMap_injective h
    have hP : nerveMap (CategoryTheory.Prod.swap Vect Vect) ≫ P = P ≫ lift (snd _ _) (fst _ _) := by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · simp only [P, Category.assoc, lift_fst, lift_snd]
        rfl
      · simp only [P, Category.assoc, lift_fst, lift_snd]
        rfl
    calc nerveMap (CategoryTheory.Prod.swap Vect Vect ⋙ F)
        = nerveMap (CategoryTheory.Prod.swap Vect Vect) ≫ P ≫ T ≫ underlyingIso.inv := by
          rw [← hF]; rfl
      _ = nerveMap F := by rw [reassoc_of% hP, reassoc_of% hs, hF]
  · refine nonempty_iso_of_areNaturallyEquivalent_nerveMap ?_
    have hP : nerveMap (Prod.sectR W Vect) ≫ P =
        underlyingIso.hom ≫ lift (const (obj W)) (𝟙 _) := by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · have hc : nerveMap (Prod.sectR W Vect) ≫ nerveMap (CategoryTheory.Prod.fst Vect Vect) =
            const (nerveEquiv.symm W) := rfl
        simp only [P, Category.assoc, lift_fst]
        rw [reassoc_of% hc]
        exact (const_comp (Y := nerve Vect) _ _).trans (comp_const _ _).symm
      · simp only [P, Category.assoc, lift_snd, Category.comp_id]
        rfl
    have h := (((FoundationalLemmas.areNaturallyEquivalent_of_isTensorProduct hT hT₀).comp_right
      underlyingIso.inv).comp_left (lift (const (obj W)) (𝟙 _))).comp_left underlyingIso.hom
    have h1 : nerveMap (Prod.sectR W Vect ⋙ F) =
        underlyingIso.hom ≫ lift (const (obj W)) (𝟙 _) ≫ T ≫ underlyingIso.inv := by
      rw [← reassoc_of% hP, ← hF]
      rfl
    rw [h1]
    convert h using 1
    rw [reassoc_of% hval W]
    simp

/-- There are two endomorphisms of the plane that do not commute after tensoring with the plane. -/
theorem exists_tensorWith_map_ne : ∃ (W : Vect) (f g : W ⟶ W),
    (tensorWith W).map (f ≫ g) ≠ (tensorWith W).map (g ≫ f) := by
  let W : Vect := ModuleCat.of ℚ (Fin 2 → ℚ)
  let f : W ⟶ W := ModuleCat.ofHom (LinearMap.funLeft ℚ ℚ ![1, 0])
  let g : W ⟶ W := ModuleCat.ofHom (LinearMap.funLeft ℚ ℚ ![0, 0])
  refine ⟨W, f, g, fun h => ?_⟩
  have : Fintype (Over (FinPtd.fold.{1} 2) 0) := Fintype.ofEquiv _ overFoldTwo
  let c : ∀ i : Fin 2, (pairWith W).obj W i →ₗ[ℚ] ℚ :=
    Fin.cons (LinearMap.proj 0) (Fin.cons (LinearMap.proj 0) finZeroElim)
  let v : ∀ i : Fin 2, (pairWith W).obj W i :=
    Fin.cons ![1, 0] (Fin.cons ![1, 0] finZeroElim)
  let L : (tensorFunctor 2).obj ((pairWith W).obj W) →ₗ[ℚ] ℚ := PiTensorProduct.lift
    ((MultilinearMap.mkPiAlgebra ℚ (Over (FinPtd.fold.{1} 2) 0) ℚ).compLinearMap fun i => c i.1)
  have hL (φ : W ⟶ W) : L ((tensorWith W).map φ (PiTensorProduct.tprod ℚ fun i => v i.1)) =
      φ.hom ![1, 0] 0 := by
    refine (congrArg L (PiTensorProduct.map_tprod _ _)).trans
      ((PiTensorProduct.lift.tprod _).trans ?_)
    refine (Fintype.prod_equiv overFoldTwo.symm _ (fun j => c (overFoldTwo j).1
      (((pairWith W).map φ (overFoldTwo j).1).hom (v (overFoldTwo j).1))) fun i => ?_).trans ?_
    · rw [Equiv.apply_symm_apply]
    · rw [Fintype.prod_sum_type, Fin.prod_univ_one, Fin.prod_univ_one]
      exact one_mul _
  have h1 := hL (f ≫ g)
  rw [h, hL] at h1
  exact one_ne_zero (α := ℚ) h1

end StrictSymmetry

open StrictSymmetry

/-- **No tensor product of vector spaces is strictly commutative**: it is not equal to itself with
the two variables exchanged. -/
theorem lift_snd_fst_comp_ne {T : (underlying proj : SSet.{1}) ⊗ (underlying proj : SSet.{1}) ⟶
    (underlying proj : SSet.{1})} (hT : vectTensor.IsTensorProduct T) :
    lift (snd _ _) (fst _ _) ≫ T ≠ T := by
  intro hs
  obtain ⟨F, hF, hW⟩ := exists_functor hT hs
  obtain ⟨W, f, g, h⟩ := exists_tensorWith_map_ne
  obtain ⟨α⟩ := hW W
  refine h ?_
  rw [← cancel_epi (α.hom.app W), ← α.hom.naturality, ← α.hom.naturality,
    map_comp_comm_of_swap hF]

end ComplementaryLemmas
