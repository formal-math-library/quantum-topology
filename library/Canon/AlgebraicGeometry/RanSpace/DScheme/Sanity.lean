import Canon.AlgebraicGeometry.RanSpace.DScheme
import Canon.Lemmas.ComplementaryLemmas.DModuleTheory.Basic
import Canon.Lemmas.FoundationalLemmas.TensorPresentable.RationalVectorSpaces.Monoidal

/-!
# Tests of theories of D-modules

* The D-modules over a ring that contains `ℚ` are a theory of D-modules, and so are vector spaces,
  with the same value at every prestack.
* The exterior product is determined by the pullbacks and the tensor products. It is symmetric and
  has a unit, and with the diagonal it gives the tensor product.
-/

namespace AlgebraicGeometry.DModuleTheory

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
open InfinityCat InfinityCat.SymmetricMonoidalInfinityCategory ComplementaryLemmas

/-- The D-modules over a ring `k` that contains `ℚ`, the quasi-coherent sheaves on `Y_dR`, are a
theory of D-modules. -/
theorem exists_theory_dmodules (k : Type u) [CommRing k] [Algebra ℚ k] :
    ∃ T : DModuleTheory.{u}, ∀ Y : AffineScheme.{u}ᵒᵖ ⥤ Type u,
      T.D Y = DerivedGeometry.Prestack.QCoh
        (DerivedGeometry.deRhamOfFunctor.obj ((pointsOverRing k).obj Y)) :=
  ⟨dmoduleTheory k, fun _ => rfl⟩

/-- Vector spaces over `ℚ`, with the same value at every prestack, are a theory of D-modules:
`f ⊗ g` and `g ⊗ f` may differ. -/
theorem exists_theory_vectorSpaces :
    ∃ T : DModuleTheory.{0}, ∀ Y : AffineScheme.{0}ᵒᵖ ⥤ Type,
      T.cat Y = FoundationalLemmas.TensorPresentable.RatVect.vectTensor :=
  ⟨DModuleTheory.ofPullback (pullback := fun _ _ _ => 𝟙 _)
    (fun _ _ _ => ⟨Category.id_comp _, fun _ h => h⟩) (fun _ => rfl)
      fun _ _ _ _ _ => (Category.comp_id _).symm, fun _ => rfl⟩

variable (T : DModuleTheory.{u}) (Y Y' : AffineScheme.{u}ᵒᵖ ⥤ Type u)

/-- The exterior product, restricted to the diagonal, is a tensor product. -/
theorem isTensorProduct_tensor : (T.cat Y).IsTensorProduct (T.tensor Y) :=
  T.isTensorProduct Y

/-- `ω_Y` is a unit object. -/
theorem isUnitObject_omega : (T.cat Y).IsUnitObject (T.omega Y) :=
  ComplementaryLemmas.DModuleTheory.isUnitObject_omega T Y

/-- `M ⊠ N ≃ pr₁^! M ⊗^! pr₂^! N`: the exterior product is determined by the other data. -/
theorem areNaturallyEquivalent_boxtimes :
    AreNaturallyEquivalent (T.boxtimes Y Y')
      ((T.upperShriek (fst Y Y') ⊗ₘ T.upperShriek (snd Y Y')) ≫ T.tensor (Y ⊗ Y')) :=
  ComplementaryLemmas.DModuleTheory.areNaturallyEquivalent_boxtimes T (T.isTensorProduct _)

/-- `N ⊠ M ≃ σ^!(M ⊠ N)` for the swap `σ : Y' × Y → Y × Y'`. -/
theorem areNaturallyEquivalent_boxtimes_swap :
    AreNaturallyEquivalent (lift (snd _ _) (fst _ _) ≫ T.boxtimes Y' Y)
      (T.boxtimes Y Y' ≫ T.upperShriek (lift (snd Y' Y) (fst Y' Y))) :=
  ComplementaryLemmas.DModuleTheory.areNaturallyEquivalent_boxtimes_swap T

/-- `M ⊠ k ≃ pr₁^! M`. -/
theorem areNaturallyEquivalent_boxtimes_unit :
    AreNaturallyEquivalent (lift (𝟙 (T.D Y)) (const T.unitPt) ≫ T.boxtimes Y _)
      (T.upperShriek (fst Y _)) :=
  ComplementaryLemmas.DModuleTheory.areNaturallyEquivalent_boxtimes_unit T

end AlgebraicGeometry.DModuleTheory
