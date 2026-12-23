import Canon.Lemmas.ComplementaryLemmas.Spectral.ForgetfulNotFull
import Canon.Lemmas.ComplementaryLemmas.Spectral.FunctorOfPoints
import Canon.Lemmas.ComplementaryLemmas.Spectral.FunctorStacks

/-!
# The strict abelian variety of the integers

In the geometry of sets there is one algebra, the spectrum of which is a point. The group of the
integers is a strict abelian variety `X` there, and a functor from algebras to `ℤ`-modules is one
`ℤ`-module `Z`.

See more: Lurie, *Elliptic cohomology I*, proof of Proposition 2.1.3.

## Main definitions

* `ComplementaryLemmas.Spectral.setsOfIntegers`: the strict abelian variety of the integers.
-/

universe v u

open CategoryTheory Limits MonoidalClosed MonoidalCategory CartesianMonoidalCategory Simplicial
  Opposite SSet InfinityCat
open ComplementaryLemmas.MorphismClasses ComplementaryLemmas.KoszulSign
open DerivedGeometry (discreteKanComplex)

noncomputable section

namespace ComplementaryLemmas.Spectral

/-- Functors on a simplicial set with one simplex in each dimension are their values. -/
theorem isIso_evalAt {K : SSet.{u}} (hK : ∀ n, Subsingleton (K.obj n)) (k : K _⦋0⦌)
    (S : SSet.{u}) : IsIso (SSet.evalAt S k) := by
  refine ⟨curry (snd K S), uncurry_injective ?_, ?_⟩
  · have h : snd K ((ihom K).obj S) ≫ lift (SSet.const k) (𝟙 _) = 𝟙 _ := by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · ext n x
        exact Subsingleton.elim _ _
      · rw [Category.assoc, lift_snd, Category.comp_id, Category.id_comp]
    rw [uncurry_natural_left, uncurry_curry, whiskerLeft_snd,
      ← Category.id_comp (SSet.evalAt S k), comp_evalAt, ← Category.assoc, h, Category.id_comp]
  · rw [comp_evalAt, uncurry_curry, lift_snd]

/-- The nerve of a category with one object and one morphism is a point. -/
theorem subsingleton_nerve_obj {J : Type u} [Category.{v} J] [Subsingleton J] [Quiver.IsThin J]
    (n : SimplexCategoryᵒᵖ) : Subsingleton ((nerve J).obj n) :=
  ⟨fun _ _ => CategoryTheory.Functor.hext (fun _ => Subsingleton.elim _ _) fun _ _ _ =>
    Subsingleton.helim (congrArg₂ _ (Subsingleton.elim _ _) (Subsingleton.elim _ _)) _ _⟩

section Isomorphisms

variable {W S : SSet.{u + 1}} [Quasicategory W] [Quasicategory S] (e : W ⟶ S) [IsIso e]

omit [Quasicategory W] [Quasicategory S] [IsIso e] in
/-- The image of a functor on lattices. -/
theorem ihom_map_app_eq_diagramVertex (x : ((ihom (nerve AbLattice.{u}ᵒᵖ)).obj W) _⦋0⦌) :
    ((ihom _).map e).app _ x = diagramVertex (homOfVertex x ≫ e) := by
  rw [← ihom_map_app_diagramVertex, diagramVertex_homOfVertex_eq]

/-- An isomorphism preserves finite products. -/
theorem preservesFiniteProducts_of_isIso : SSet.PreservesFiniteProducts e := by
  have := JoyalHorn.quasicategory_op (S := W)
  have := JoyalHorn.quasicategory_op (S := S)
  exact fun K _ _ p c hc => ((InfinityCat.isEquivalence_of_isIso _).mapsToColimit_iff c).2 hc

/-- Fullness of the forgetful functor is carried by isomorphisms. -/
theorem isFullAt_forgetful_map {x z : ((ihom (nerve AbLattice.{u}ᵒᵖ)).obj W) _⦋0⦌}
    (h : IsFullAt (AbelianGroupObject.forgetful W) x z) :
    IsFullAt (AbelianGroupObject.forgetful S) (((ihom _).map e).app _ x)
      (((ihom _).map e).app _ z) := by
  have h' := h.comp (isFullAt_of_isIso ((ihom _).map e) _ _)
  have he : AbelianGroupObject.forgetful W ≫ (ihom _).map e =
      (ihom _).map e ≫ AbelianGroupObject.forgetful S := ((pre _).naturality e).symm
  rw [he] at h'
  exact h'.of_comp

end Isomorphisms

/-- The group of the integers, as a functor from lattices to sets. -/
def setsOfIntegers : AbLattice.{u}ᵒᵖ ⥤ Discrete PUnit.{u + 1} ⥤ Type u :=
  integers ⋙ Functor.const _

instance : PreservesFiniteProducts setsOfIntegers.{u} := by
  have : PreservesFiniteProducts integers.{u} := by
    unfold integers
    infer_instance
  unfold setsOfIntegers
  infer_instance

end ComplementaryLemmas.Spectral
