import Canon.Lemmas.ComplementaryLemmas.SingularSupport.DiscreteSupport
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

/-!
# External products of complexes of families of vector spaces

The external product of two complexes of families of rational vector spaces, indexed by `X₁` and
`X₂`, is a complex of families indexed by a set `X` with projections to `X₁` and `X₂`. Its
cohomology is given by the Künneth formula.

## Main definitions

* `ComplementaryLemmas.VectorFamily.externalProduct`: the external product.

## Main results

* `ComplementaryLemmas.VectorFamily.support_externalProduct`: its support is the product of the supports.
-/

universe w u

open CategoryTheory Limits DerivedCategory DirectSum TensorProduct

noncomputable section

namespace ComplementaryLemmas.VectorFamily

variable {X X₁ X₂ : Type u} (p₁ : X → X₁) (p₂ : X → X₂)

/-- The external product of graded families of vector spaces: in degree `n` the sum of the tensor
products of the spaces in degrees `i` and `n - i`. -/
def gradedExternalProduct :
    GradedObject ℤ (VectorFamily X₁) × GradedObject ℤ (VectorFamily X₂) ⥤
      GradedObject ℤ (VectorFamily X) where
  obj M n := Discrete.functor fun x => ModuleCat.of ℚ
    (⨁ i : ℤ, (M.1 i).obj ⟨p₁ x⟩ ⊗[ℚ] (M.2 (n - i)).obj ⟨p₂ x⟩)
  map f n := Discrete.natTrans fun x => ModuleCat.ofHom (DirectSum.lmap fun i =>
    TensorProduct.map ((f.1 i).app ⟨p₁ x.as⟩).hom ((f.2 (n - i)).app ⟨p₂ x.as⟩).hom)
  map_id M := by
    refine funext fun n => NatTrans.ext (funext fun x => ModuleCat.hom_ext ?_)
    refine Eq.trans (congrArg DirectSum.lmap (funext fun i => ?_)) DirectSum.lmap_id
    exact TensorProduct.map_id
  map_comp f g := by
    refine funext fun n => NatTrans.ext (funext fun x => ModuleCat.hom_ext ?_)
    refine Eq.trans (congrArg DirectSum.lmap (funext fun i => ?_)) (DirectSum.lmap_comp _ _)
    exact TensorProduct.map_comp _ _ _ _

variable [HasDerivedCategory.{w} (VectorFamily X)] [HasDerivedCategory.{w} (VectorFamily X₁)]
  [HasDerivedCategory.{w} (VectorFamily X₂)]

/-- The external product of complexes of families of vector spaces. As every complex is the sum of
its cohomology objects, it is determined by the external product of these. -/
def externalProduct :
    DerivedCategory (VectorFamily X₁) × DerivedCategory (VectorFamily X₂) ⥤
      DerivedCategory (VectorFamily X) :=
  (gradedHomologyFunctor _).prod (gradedHomologyFunctor _) ⋙ gradedExternalProduct p₁ p₂ ⋙
    HomologicalComplex.ofGradedObject _ _ ⋙ Q

/-- The Künneth formula. -/
def homologyAtExternalProductIso (F₁ : DerivedCategory (VectorFamily X₁))
    (F₂ : DerivedCategory (VectorFamily X₂)) (x : X) (n : ℤ) :
    (homologyAt x n).obj ((externalProduct p₁ p₂).obj (F₁, F₂)) ≅ ModuleCat.of ℚ
      (⨁ i : ℤ, (homologyAt (p₁ x) i).obj F₁ ⊗[ℚ] (homologyAt (p₂ x) (n - i)).obj F₂) :=
  (GradedObject.eval n ⋙ (evaluation _ _).obj (⟨x⟩ : Discrete X)).mapIso
    ((ofGradedObjectCompGradedHomologyIso (VectorFamily X)).app _)

/-- The support of an external product is the product of the supports. -/
theorem support_externalProduct (F₁ : DerivedCategory (VectorFamily X₁))
    (F₂ : DerivedCategory (VectorFamily X₂)) :
    support ((externalProduct p₁ p₂).obj (F₁, F₂)) = p₁ ⁻¹' support F₁ ∩ p₂ ⁻¹' support F₂ := by
  have h (x : X) (n : ℤ) : IsZero ((homologyAt x n).obj ((externalProduct p₁ p₂).obj (F₁, F₂))) ↔
      Subsingleton
        (⨁ i : ℤ, (homologyAt (p₁ x) i).obj F₁ ⊗[ℚ] (homologyAt (p₂ x) (n - i)).obj F₂) :=
    (homologyAtExternalProductIso p₁ p₂ F₁ F₂ x n).isZero_iff.trans
      ModuleCat.isZero_of_iff_subsingleton
  ext x
  constructor
  · rintro ⟨n, hn⟩
    rw [h] at hn
    refine ⟨by_contra fun h₁ => hn ?_, by_contra fun h₂ => hn ?_⟩
    · have (i : ℤ) : Subsingleton ((homologyAt (p₁ x) i).obj F₁) :=
        ModuleCat.isZero_iff_subsingleton.1 (notMem_support.1 h₁ i)
      infer_instance
    · have (i : ℤ) : Subsingleton ((homologyAt (p₂ x) i).obj F₂) :=
        ModuleCat.isZero_iff_subsingleton.1 (notMem_support.1 h₂ i)
      infer_instance
  · rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    obtain ⟨n, rfl⟩ : ∃ n, j = n - i := ⟨i + j, (add_sub_cancel_left i j).symm⟩
    refine ⟨n, (h x n).not.2 fun hn => ?_⟩
    rw [ModuleCat.isZero_iff_subsingleton, not_subsingleton_iff_nontrivial] at hi hj
    have := (DirectSum.of_injective (β := fun i => (homologyAt (p₁ x) i).obj F₁ ⊗[ℚ]
      (homologyAt (p₂ x) (n - i)).obj F₂) i).subsingleton
    exact not_subsingleton _ this

end ComplementaryLemmas.VectorFamily
