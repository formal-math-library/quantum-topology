import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.AlgebraicGeometry.Sites.BigZariski
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.CategoryTheory.Sites.DenseSubsite.Basic
import Mathlib.CategoryTheory.Sites.Over
import Mathlib.CategoryTheory.Sites.SubcanonicalOver

/-!
# Schemes over an affine base are determined by their points on algebras

For a commutative ring `R`, the functor sending a scheme `X` over `Spec R` to
`A ↦ Hom_R(Spec A, X)` on commutative `R`-algebras is fully faithful. The affine schemes are
cover dense in the big Zariski site over `Spec R`, and that site is subcanonical.
-/

universe u

open CategoryTheory Opposite Limits

namespace AlgebraicGeometry

variable {R : CommRingCat.{u}}

/-- Affine schemes are cover dense in the big Zariski site over `Spec R`. -/
instance isCoverDense_algSpec :
    (algSpec R).IsCoverDense (Scheme.zariskiTopology.over (Spec R)) where
  is_cover U := by
    rw [GrothendieckTopology.mem_over_iff]
    let 𝒰 := U.left.affineOpenCover
    refine GrothendieckTopology.superset_covering _ (Sieve.generate_le_iff _ _ |>.mpr ?_)
      (Precoverage.generate_mem_toGrothendieck 𝒰.openCover.mem₀)
    rintro Y g ⟨i⟩
    let φ : R ⟶ 𝒰.X i := Spec.preimage (𝒰.f i ≫ U.hom)
    let A : CommAlgCat R := (commAlgCatEquivUnder R).inverse.obj (Under.mk φ)
    rw [Sieve.overEquiv_iff]
    have hw : 𝒰.f i ≫ U.hom = ((algSpec R).obj (op A)).hom := (Spec.map_preimage _).symm
    refine ⟨⟨op A, ?_, ?_, ?_⟩⟩
    · exact Over.homMk (𝟙 _) (Category.id_comp _ |>.trans hw.symm)
    · exact Over.homMk (𝒰.f i) hw
    · exact Over.OverMorphism.ext (Category.id_comp (𝒰.f i))

/-- A transformation between the points of two schemes over `Spec R` on `R`-algebras comes from a
unique morphism of schemes over `Spec R`. -/
theorem bijective_whiskerLeft_algSpec (X Y : Over (Spec R)) :
    Function.Bijective fun f : X ⟶ Y => Functor.whiskerLeft (algSpec R).op (yoneda.map f) := by
  have hY : Presheaf.IsSheaf (Scheme.zariskiTopology.over (Spec R)) (yoneda.obj Y) :=
    (isSheaf_iff_isSheaf_of_type _ _).mpr
      (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _)
  exact (Functor.whiskerLeft_obj_map_bijective_of_isCoverDense
    (Scheme.zariskiTopology.over (Spec R)) (algSpec R) (yoneda.obj X) (yoneda.obj Y) hY).comp
      (Yoneda.fullyFaithful.map_bijective X Y)

/-- The functor of points on `R`-algebras of schemes over `Spec R` is fully faithful. -/
noncomputable def fullyFaithfulYonedaAlgSpec :
    (yoneda ⋙ (Functor.whiskeringLeft (CommAlgCat.{u} R)ᵒᵖᵒᵖ (Over (Spec R))ᵒᵖ (Type u)).obj
      (algSpec R).op).FullyFaithful where
  preimage {X Y} f := (Equiv.ofBijective _ (bijective_whiskerLeft_algSpec X Y)).symm f
  map_preimage {X Y} f :=
    (Equiv.ofBijective _ (bijective_whiskerLeft_algSpec X Y)).apply_symm_apply f
  preimage_map {X Y} f :=
    (Equiv.ofBijective _ (bijective_whiskerLeft_algSpec X Y)).symm_apply_apply f

end AlgebraicGeometry
