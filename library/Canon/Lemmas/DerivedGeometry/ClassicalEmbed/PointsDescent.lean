import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected

/-!
# Points of a scheme satisfy descent on algebras

For a scheme `X` over `Spec R`, the functor `A ↦ Hom_R(Spec A, X)` on commutative `R`-algebras
satisfies descent along faithfully flat maps, takes finite products of algebras to products, and
takes the zero algebra to a point.
-/

universe u

open CategoryTheory Opposite Limits

namespace AlgebraicGeometry

variable {R : CommRingCat.{u}}

/-- A point over the target of a faithfully flat map of algebras whose two restrictions to a
pushout agree comes from a unique point over the source. -/
theorem existsUnique_algSpec_map_comp_eq (X : Over (Spec R)) {A B T : CommAlgCat.{u} R} (f : A ⟶ B)
    (hf : f.hom.toRingHom.FaithfullyFlat) {l r : B ⟶ T} (h : IsPushout f f l r)
    (x : (algSpec R).obj (op B) ⟶ X)
    (hx : (algSpec R).map l.op ≫ x = (algSpec R).map r.op ≫ x) :
    ∃! y : (algSpec R).obj (op A) ⟶ X, (algSpec R).map f.op ≫ y = x := by
  let π : Spec (.of B) ⟶ Spec (.of A) := Spec.map (CommRingCat.ofHom f.hom.toRingHom)
  have hπ : Flat π ∧ Surjective π :=
    (flat_and_surjective_SpecMap_iff (CommRingCat.ofHom f.hom.toRingHom)).mpr hf
  have := hπ.1
  have := hπ.2
  have := isRegularEpi_of_flat_of_surjective_of_isAffine π
  have hp : IsPullback ((algSpec R).map l.op).left ((algSpec R).map r.op).left π π :=
    (h.op.flip.map (algSpec R)).map (Over.forget _)
  obtain ⟨y, hy⟩ := IsRegularEpi.exists_of_isKernelPair π hp x.left
    (congrArg CommaMorphism.left hx)
  have hy' : y ≫ X.hom = ((algSpec R).obj (op A)).hom := by
    refine (cancel_epi π).1 ?_
    rw [← Category.assoc, hy]
    exact (Over.w x).trans (Over.w ((algSpec R).map f.op)).symm
  refine ⟨Over.homMk y hy', Over.OverMorphism.ext hy, fun z hz => Over.OverMorphism.ext ?_⟩
  exact (cancel_epi π).1 ((congrArg CommaMorphism.left hz).trans hy.symm)

/-- Morphisms out of the spectrum of a product of two rings are pairs of morphisms. -/
theorem bijective_Spec_prod (A B : Type u) [CommRing A] [CommRing B] (Z : Scheme.{u}) :
    Function.Bijective fun u : Spec (.of (A × B)) ⟶ Z =>
      (Spec.map (CommRingCat.ofHom (RingHom.fst A B)) ≫ u,
        Spec.map (CommRingCat.ofHom (RingHom.snd A B)) ≫ u) := by
  constructor
  · intro u v huv
    refine (cancel_epi (coprodSpec A B)).1 (coprod.hom_ext ?_ ?_)
    · rw [coprodSpec_inl_assoc, coprodSpec_inl_assoc]
      exact congrArg Prod.fst huv
    · rw [coprodSpec_inr_assoc, coprodSpec_inr_assoc]
      exact congrArg Prod.snd huv
  · rintro ⟨a, b⟩
    exact ⟨inv (coprodSpec A B) ≫ coprod.desc a b,
      Prod.ext (by simp [← coprodSpec_inl, coprod.inl_desc])
        (by simp [← coprodSpec_inr, coprod.inr_desc])⟩

/-- A point over a product of two algebras is a pair of points over the factors. -/
theorem bijective_points_prod (X : Over (Spec R)) (A B : CommAlgCat.{u} R) :
    Function.Bijective fun x : (algSpec R).obj (op (CommAlgCat.of R (A × B))) ⟶ X =>
      ((algSpec R).map (CommAlgCat.ofHom (AlgHom.fst R A B)).op ≫ x,
        (algSpec R).map (CommAlgCat.ofHom (AlgHom.snd R A B)).op ≫ x) := by
  constructor
  · intro x y hxy
    exact Over.OverMorphism.ext ((bijective_Spec_prod A B X.left).1 (Prod.ext
      (congrArg (fun p => p.1.left) hxy :) (congrArg (fun p => p.2.left) hxy :)))
  · rintro ⟨a, b⟩
    obtain ⟨z, hz⟩ := (bijective_Spec_prod A B X.left).2 (a.left, b.left)
    have hz₁ := congrArg Prod.fst hz
    have hz₂ := congrArg Prod.snd hz
    refine ⟨Over.homMk z ((bijective_Spec_prod A B (Spec R)).1 (Prod.ext ?_ ?_)),
      Prod.ext (Over.OverMorphism.ext hz₁) (Over.OverMorphism.ext hz₂)⟩
    · exact (Category.assoc _ _ _).symm.trans ((congrArg (fun m => m ≫ X.hom) hz₁).trans
        ((Over.w a).trans (Over.w ((algSpec R).map
          (CommAlgCat.ofHom (AlgHom.fst R A B)).op)).symm))
    · exact (Category.assoc _ _ _).symm.trans ((congrArg (fun m => m ≫ X.hom) hz₂).trans
        ((Over.w b).trans (Over.w ((algSpec R).map
          (CommAlgCat.ofHom (AlgHom.snd R A B)).op)).symm))

/-- An algebra that is the zero ring has a unique point. -/
theorem nonempty_unique_point_of_subsingleton (X : Over (Spec R)) (A : CommAlgCat.{u} R)
    [Subsingleton A] : Nonempty (Unique ((algSpec R).obj (op A) ⟶ X)) := by
  have : IsEmpty (Spec (.of A)) := inferInstanceAs (IsEmpty (PrimeSpectrum A))
  let hI : IsInitial (Spec (.of A)) := isInitialOfIsEmpty
  exact ⟨{ default := Over.homMk (hI.to X.left) (hI.hom_ext _ _)
           uniq := fun y => Over.OverMorphism.ext (hI.hom_ext _ _) }⟩

end AlgebraicGeometry
