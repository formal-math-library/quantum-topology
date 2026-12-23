import Canon.CategoryTheory.Linear.QuasiIsomorphism
import Canon.Lemmas.CategoryTheory.Enriched.OfChainDGCategory

/-!
# Homologically split functors and the homology of all degrees

The morphisms of the homology category `H_* C` of a `ChainDGCategory` are the classes of all closed
morphisms, of every degree, up to boundaries. A closed morphism of degree zero is invertible there
exactly when it is a quasi-isomorphism, that is, invertible in `H₀ C`
(`CategoryTheory.ChainDGCategory.quasiIso_iff_isIso_homology`): the part of degree zero of an
inverse is an inverse. A monoidal functor `F` between dg symmetric monoidal categories induces a
functor `H_* F` between the homology categories, and `F` is homologically split exactly when its
comparison maps become isomorphisms in the homology category
(`CategoryTheory.DGSymmetricMonoidalFunctor.isHSplit_iff_isIso_homology`).
-/

universe v₁ v₂ u₁ u₂ u

namespace CategoryTheory

open ChainDGCategory DGSymmetricMonoidalCategory

variable {R : Type u} [CommRing R]

namespace ChainDGCategory

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear R C] [ChainDGCategory R C]

/-- Composition after a morphism of degree `0` commutes with taking the component of degree
`n`. -/
theorem decompose_comp_of_mem_zero' {X Y Z : C} {a : X ⟶ Y} (ha : a ∈ homDeg X Y 0) (f : Y ⟶ Z)
    (n : ℤ) :
    ((DirectSum.decompose (homDeg X Z) (a ≫ f) n : homDeg X Z n) : X ⟶ Z) =
      a ≫ (DirectSum.decompose (homDeg Y Z) f n : Y ⟶ Z) := by
  refine DirectSum.Decomposition.inductionOn (homDeg Y Z) (by simp) (fun {m} g ↦ ?_)
    (fun g g' hg hg' ↦ ?_) f
  · have h : a ≫ (g : Y ⟶ Z) ∈ homDeg X Z m := by simpa using comp_mem ha g.2
    by_cases hmn : m = n
    · subst hmn
      rw [DirectSum.decompose_of_mem_same _ h, DirectSum.decompose_of_mem_same _ g.2]
    · rw [DirectSum.decompose_of_mem_ne _ h hmn, DirectSum.decompose_of_mem_ne _ g.2 hmn,
        Limits.comp_zero]
  · simp only [Preadditive.comp_add, DirectSum.decompose_add, DirectSum.add_apply,
      Submodule.coe_add, hg, hg']

variable (C) in
/-- The functor from the closed morphisms of degree zero to the closed morphisms of every
degree. -/
def closedOfZero : ZeroCycleCategory C ⥤ WideSubcategory (closed C) where
  obj X := ⟨X.obj⟩
  map f := ⟨f.hom, f.property.2⟩

/-- A closed morphism of degree zero is a quasi-isomorphism exactly when it is invertible in the
homology category, whose morphisms are the classes of the closed morphisms of every degree. -/
theorem quasiIso_iff_isIso_homology {X Y : ZeroCycleCategory C} (f : X ⟶ Y) :
    quasiIso C f ↔
      IsIso ((Quotient.functor (boundaryRel C)).map ((closedOfZero C).map f)) := by
  change IsIso ((Quotient.functor (zeroBoundaryRel C)).map f) ↔ _
  rw [Quotient.isIso_functor_map_iff, Quotient.isIso_functor_map_iff]
  constructor
  · rintro ⟨g, ⟨h, -, e⟩, ⟨h', -, e'⟩⟩
    exact ⟨(closedOfZero C).map g, ⟨h, e⟩, ⟨h', e'⟩⟩
  · rintro ⟨⟨g, hgd⟩, ⟨h, e⟩, ⟨h', e'⟩⟩
    change Y.obj ⟶ X.obj at g
    change X.obj ⟶ X.obj at h
    change Y.obj ⟶ Y.obj at h'
    change d Y.obj X.obj g = 0 at hgd
    change d X.obj X.obj h = f.hom ≫ g - 𝟙 X.obj at e
    change d Y.obj Y.obj h' = g ≫ f.hom - 𝟙 Y.obj at e'
    let g₀ : Y.obj ⟶ X.obj := DirectSum.decompose (homDeg Y.obj X.obj) g 0
    have hg₀ : closedDegZero C g₀ := by
      refine ⟨SetLike.coe_mem _, ?_⟩
      have := decompose_d g (-1)
      rw [hgd] at this
      simpa [g₀] using this.symm
    refine ⟨⟨g₀, hg₀⟩, ⟨_, (DirectSum.decompose (homDeg X.obj X.obj) h (0 + 1)).2, ?_⟩,
      ⟨_, (DirectSum.decompose (homDeg Y.obj Y.obj) h' (0 + 1)).2, ?_⟩⟩
    · rw [← decompose_d, e, DirectSum.decompose_sub, DirectSum.sub_apply, Submodule.coe_sub,
        decompose_comp_of_mem_zero' f.property.1, DirectSum.decompose_of_mem_same _ (id_mem _)]
      rfl
    · rw [← decompose_d, e', DirectSum.decompose_sub, DirectSum.sub_apply, Submodule.coe_sub,
        decompose_comp_of_mem_zero f.property.1, DirectSum.decompose_of_mem_same _ (id_mem _)]
      rfl

end ChainDGCategory

namespace DGSymmetricMonoidalFunctor

variable {A : Type u₁} [Category.{v₁} A] [Preadditive A] [Linear R A] [ChainDGCategory R A]
  [DGSymmetricMonoidalCategory R A]
  {B : Type u₂} [Category.{v₂} B] [Preadditive B] [Linear R B] [ChainDGCategory R B]
  [DGSymmetricMonoidalCategory R B]

/-- The functor `H_* F` between the homology categories that a monoidal functor `F` between dg
symmetric monoidal categories induces: it sends the class of a closed morphism `f` to the class of
`F f`. -/
def mapHomology (F : DGSymmetricMonoidalFunctor R A B) :
    Quotient (boundaryRel A) ⥤ Quotient (boundaryRel B) :=
  Quotient.lift _ (F.mapClosed ⋙ Quotient.functor (boundaryRel B)) fun _ _ f g ⟨h, e⟩ ↦
    Quotient.sound _ ⟨F.map h, by
      change d _ _ (F.map h) = F.map f.hom - F.map g.hom
      rw [← F.map_d, e, sub_eq_add_neg, F.map_add, ← neg_one_smul R g.hom, F.map_smul,
        neg_one_smul, ← sub_eq_add_neg]⟩

/-- The comparison map `μ` of `F` as a morphism of the homology category. -/
def homologyμ (F : DGSymmetricMonoidalFunctor R A B) (X Y : A) :
    (Quotient.functor (boundaryRel B)).obj ⟨tensorObj (F.obj X) (F.obj Y)⟩ ⟶
      F.mapHomology.obj ((Quotient.functor (boundaryRel A)).obj ⟨tensorObj X Y⟩) :=
  (Quotient.functor (boundaryRel B)).map ⟨F.μ X Y, (F.μ_mem X Y).2⟩

/-- `F` is homologically split exactly when the comparison maps of the functor `H_* F` between the
homology categories are isomorphisms. -/
theorem isHSplit_iff_isIso_homology (F : DGSymmetricMonoidalFunctor R A B) :
    F.IsHSplit ↔ ∀ X Y : A, IsIso (F.homologyμ X Y) :=
  forall₂_congr fun _ _ ↦ quasiIso_iff_isIso_homology _

end DGSymmetricMonoidalFunctor

end CategoryTheory
