import Canon.Lemmas.Algebra.Homology.DerivedCategory.PerfectUniversalArrow
import Canon.Lemmas.ComplementaryLemmas.AffineBaseChange.Bicategory
import Canon.Lemmas.ComplementaryLemmas.LeftAdjointPseudofunctor
import Canon.Lemmas.CategoryTheory.LeftAdjointGenerators
import Canon.Lemmas.DerivedGeometry.SingularSupport.HilbertSyzygy

/-!
# Inverse images along closed embeddings of regular affine schemes

On a regular scheme `X` with dualising line bundle `ω` the ind-coherent sheaves are the derived
category, and `F ↦ F ⊗ ω` takes the inverse image `f^*` to the exceptional inverse image. Along a
closed embedding into a regular affine scheme the inverse image has a left adjoint, the direct image
of ind-coherent sheaves in this description. It satisfies base change for a cartesian square if and
only if the maps to the base are Tor-independent.

## Main definitions

* `ComplementaryLemmas.AffineBaseChange.pullPseudofunctor`: the pseudofunctor of inverse images.

## Main results

* `ComplementaryLemmas.AffineBaseChange.isRightAdjoint_pull`: the left adjoint.
* `ComplementaryLemmas.AffineBaseChange.isIso_mateEquiv_symm_pull_iff`: base change.
-/

universe u

open CategoryTheory Limits Bicategory DerivedCategory Triangulated MulOpposite

noncomputable section

namespace ComplementaryLemmas.AffineBaseChange

variable [∀ R : CommRingCat.{u}, HasDerivedCategory.{u} (ModuleCat.{u} R)] {R S : CommRingCat.{u}}
  (φ : R ⟶ S)

/-- Maps from an inverse image to a module are natural in the module. -/
theorem adjunct_comp (m : ℤ) {A : ModuleCat.{u} R} {B B' : ModuleCat.{u} S}
    (v : A ⟶ (ModuleCat.restrictScalars.{u} φ.hom).obj B) (b : B ⟶ B') :
    adjunct φ m v ≫ (singleFunctor _ m).map b =
      adjunct φ m (v ≫ (ModuleCat.restrictScalars.{u} φ.hom).map b) := by
  unfold adjunct
  rw [← Adjunction.homEquiv_naturality_right_symm]
  congr 1
  rw [Functor.map_comp, Category.assoc, Category.assoc]
  exact congrArg _ ((pushSingle φ m).inv.naturality b).symm

/-- Maps from the inverse image of a module are natural in the module. -/
theorem map_comp_adjunct (m : ℤ) {A A' : ModuleCat.{u} R} {B : ModuleCat.{u} S} (a : A' ⟶ A)
    (v : A ⟶ (ModuleCat.restrictScalars.{u} φ.hom).obj B) :
    (pull φ).map ((singleFunctor _ m).map a) ≫ adjunct φ m v = adjunct φ m (a ≫ v) := by
  unfold adjunct
  rw [← Adjunction.homEquiv_naturality_left_symm]
  congr 1
  rw [Functor.map_comp, Category.assoc]

/-- The inverse image of the structure sheaf is the structure sheaf. -/
def pullFree : (pull φ).obj (freeObject R) ≅ freeObject S :=
  have : Projective (ModuleCat.of R R) := (IsProjective.iff_projective _).1 inferInstance
  have := isIso_adjunct φ 0 _ (bijective_structureMap φ)
    (isZero_homology_pull_single_of_projective φ 0)
  asIso (adjunct φ 0 (structureMap φ))

/-- The inverse image of multiplication by a function is multiplication by its restriction. -/
theorem map_rightScalar_comp_pullFree (r : R) :
    (pull φ).map ((singleFunctor _ 0).map (FilteredAlgebra.rightScalar (op r))) ≫
      (pullFree φ).hom = (pullFree φ).hom ≫
        (singleFunctor _ 0).map (FilteredAlgebra.rightScalar (op (φ.hom r))) := by
  change _ ≫ adjunct φ 0 (structureMap φ) = adjunct φ 0 (structureMap φ) ≫ _
  rw [adjunct_comp, map_comp_adjunct]
  congr 1
  exact ModuleCat.hom_ext (LinearMap.ext fun x => map_mul φ.hom x r)


/-- The inverse image along a closed embedding into a regular affine scheme, that is, a noetherian
one of finite global dimension, has a left adjoint: it is defined at the structure sheaf. -/
theorem isRightAdjoint_pull [IsNoetherianRing R] (hφ : Function.Surjective φ.hom) {N : ℕ}
    (hR : ∀ M : ModuleCat.{u} R, HasProjectiveDimensionLE M N) : (pull φ).IsRightAdjoint := by
  let := (pullPushAdj φ).leftAdjointCommShift ℤ
  have := (pullPushAdj φ).commShift_of_rightAdjoint ℤ
  have := (pullPushAdj φ).isTriangulated_leftAdjoint
  have (J : Type u) : PreservesColimitsOfShape (Discrete J) (pull φ) :=
    ((pullPushAdj φ).leftAdjoint_preservesColimits).1
  have : IsNoetherianRing Rᵐᵒᵖ := isNoetherianRing_of_ringEquiv R (RingEquiv.toOpposite R)
  have hz (n : ℤ) (hn : n ≠ 0) (x : freeObject S ⟶ (pull φ).obj ((freeObject R)⟦n⟧)) : x = 0 := by
    let e := ((pull φ).commShiftIso n).app (freeObject R) ≪≫ (shiftFunctor _ n).mapIso (pullFree φ)
    let z := (shiftFunctorZero (DerivedCategory (ModuleCat.{u} S)) ℤ).app (freeObject S)
    rw [← cancel_mono e.hom, zero_comp, ← cancel_epi z.hom, comp_zero]
    exact free_shift_hom_eq_zero hn.symm _
  have hfin (n : ℤ) : ∃ (p : ℕ) (y : Fin p → (freeObject S ⟶ (pull φ).obj ((freeObject R)⟦n⟧))),
      ∀ x, ∃ r : Fin p → R, x = ∑ i, y i ≫ (pull φ).map ((shiftFunctor _ n).map
        ((singleFunctor _ 0).map (FilteredAlgebra.rightScalar (op (r i))))) := by
    by_cases hn : n = 0
    · subst hn
      let z := (shiftFunctorZero (DerivedCategory (ModuleCat.{u} R)) ℤ).app (freeObject R)
      refine ⟨1, fun _ => (pullFree φ).inv ≫ (pull φ).map z.inv, fun x => ?_⟩
      obtain ⟨s, hs⟩ := (scalarEquiv S).surjective (x ≫ (pull φ).map z.hom ≫ (pullFree φ).hom)
      obtain ⟨r, hr⟩ := hφ s.unop
      refine ⟨fun _ => r, ?_⟩
      have h₁ := map_rightScalar_comp_pullFree φ r
      have h₂ : (shiftFunctor _ (0 : ℤ)).map ((singleFunctor _ 0).map
          (FilteredAlgebra.rightScalar (op r))) ≫ z.hom = z.hom ≫ (singleFunctor _ 0).map
          (FilteredAlgebra.rightScalar (op r)) :=
        (shiftFunctorZero (DerivedCategory (ModuleCat.{u} R)) ℤ).hom.naturality _
      rw [Fin.sum_univ_one, ← cancel_mono ((pull φ).map z.hom ≫ (pullFree φ).hom), ← hs]
      simp only [Category.assoc, ← Functor.map_comp_assoc (pull φ)]
      rw [h₂, Iso.inv_hom_id_assoc, h₁, Iso.inv_hom_id_assoc, hr]
      rfl
    · exact ⟨0, Fin.elim0, fun x => ⟨Fin.elim0, by rw [hz n hn x, Fin.sum_univ_zero]⟩⟩
  obtain ⟨A, η, hη, -, -⟩ := exists_perfect_universal (pull φ) (N := N + 1)
    (fun M _ _ _ => ModuleCat.forall_hasProjectiveDimensionLE_of_ringEquiv.{u, u}
      (RingEquiv.toOpposite R) hR (ModuleCat.of Rᵐᵒᵖ M))
    factorsFiniteSums_free hfin 0 0 (fun n hn => hz n hn.ne) fun n hn => hz n hn.ne'
  have h : (pull φ).leftAdjointObjIsDefined (freeObject S) :=
    ((pull φ).leftAdjointObjIsDefined_iff_exists_universal _).2 ⟨A, η, hη⟩
  have := fun J : Type u =>
    (pull φ).isClosedUnderColimitsOfShape_leftAdjointObjIsDefined (Discrete J)
  exact Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top (funext fun X => eq_top_iff.2
    fun _ => CompactLocalizing.prop_of_compact_generators.{u} _
      (fun _ : PUnit.{u + 1} => freeObject S) (fun _ n => finitelySupported_free_shift n)
      (fun _ => h) (fun Z h => isZero_of_free_shift (h PUnit.unit)) X)

/-- The pseudofunctor that takes an affine scheme to the derived category of modules over its ring
and a map to the inverse image. -/
def pullPseudofunctor : LocallyDiscrete CommRingCat.{u}ᵒᵖᵒᵖ ⥤ᵖ Cat.{u, u + 1} :=
  leftAdjoints pushPseudofunctor.{u, u} pullPushAdjCat.{u, u}

/-- **Base change for the left adjoints of inverse images**: it holds for a cartesian square of
affine schemes if and only if the two maps to the base are Tor-independent. -/
theorem isIso_mateEquiv_symm_pull_iff {X₁ X₂ Y₁ Y₂ : CommRingCat.{u}ᵒᵖ} {t : X₁ ⟶ Y₁}
    {l : X₁ ⟶ X₂} {s : Y₁ ⟶ Y₂} {b : X₂ ⟶ Y₂} (sq : IsPullback t l s b)
    {p : pullPseudofunctor.{u}.obj ⟨.op Y₁⟩ ⟶ pullPseudofunctor.{u}.obj ⟨.op Y₂⟩}
    (hp : Bicategory.Adjunction p (pullPseudofunctor.map s.op.toLoc))
    {p' : pullPseudofunctor.{u}.obj ⟨.op X₁⟩ ⟶ pullPseudofunctor.{u}.obj ⟨.op X₂⟩}
    (hp' : Bicategory.Adjunction p' (pullPseudofunctor.map l.op.toLoc)) :
    IsIso ((Bicategory.mateEquiv hp hp').symm
      (pullPseudofunctor.{u}.isoMapOfCommSq sq.toCommSq.flip.op.toLoc).hom) ↔
      TorIndependent.{u, u} s.unop b.unop :=
  (isIso_mateEquiv_symm_leftAdjoints_iff pushPseudofunctor.{u, u} pullPushAdjCat.{u, u}
    sq.toCommSq hp hp').trans (isIso_mateEquiv_symm_iff sq.flip)

end ComplementaryLemmas.AffineBaseChange

end
