import Canon.DerivedGeometry.PointPrestack
import Canon.DerivedGeometry.Ran

/-!
# The Ran space of the point

The Ran space of `Spec k` over `k` is the point.

## Main results

* `ComplementaryLemmas.PointRan.isIso_toPoint_ranSpace`
-/

universe u

open CategoryTheory Limits Simplicial SSet

namespace ComplementaryLemmas.PointRan

open DerivedGeometry DerivedGeometry.Prestack

variable {k : Type u} [CommRing k]

/-- A prestack with one point over every algebra is the point. -/
theorem isIso_toPoint (Y : Prestack k) (h : IsIso Y.proj) : IsIso (toPoint Y) := by
  let i : animatedAlgebras k ⟶ Y.points := inv Y.proj
  have hi : Y.proj ≫ i = 𝟙 _ := IsIso.hom_inv_id Y.proj
  have hi' : i ≫ Y.proj = 𝟙 _ := IsIso.inv_hom_id Y.proj
  exact ⟨ObjectProperty.homMk (Over.homMk i hi'),
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext hi),
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext hi')⟩

/-- The scheme `Spec k` over `k`. -/
noncomputable abbrev pointScheme (k : Type u) [CommRing k] :
    Over (AlgebraicGeometry.Spec (CommRingCat.of k)) :=
  Over.mk (𝟙 _)

/-- The scheme `Spec k` has one point over every algebra. -/
theorem nonempty_unique_points (A : CommAlgCat.{u} k) :
    Nonempty (Unique ((algebraPoints (pointScheme k)).obj A)) :=
  ⟨⟨⟨Over.mkIdTerminal.from _⟩, fun _ => Over.mkIdTerminal.hom_ext _ _⟩⟩

/-- The points of `Spec k` over an algebra have one finite subset that is not empty. -/
theorem nonempty_unique_finiteSubsets (A : CommAlgCat.{u} k) :
    Nonempty (Unique ((finiteSubsets (algebraPoints (pointScheme k))).obj A)) := by
  obtain ⟨h⟩ := nonempty_unique_points A
  refine ⟨⟨⟨⟨{default}, Set.finite_singleton _, Set.singleton_nonempty _⟩⟩, fun T => ?_⟩⟩
  refine Subtype.ext ?_
  obtain ⟨x, hx⟩ := T.2.2
  refine Set.eq_singleton_iff_unique_mem.2 ⟨?_, fun y _ => Subsingleton.elim _ _⟩
  rwa [← Subsingleton.elim x default]

/-- A functor to sets with one element has the category of algebras as category of elements. -/
theorem isIso_nerveMap_π (F : CommAlgCat.{u} k ⥤ Type u) (h : ∀ A, Nonempty (Unique (F.obj A))) :
    IsIso (nerveMap (CategoryOfElements.π F)) := by
  have u (A) : Unique (F.obj A) := (h A).some
  let G : CommAlgCat.{u} k ⥤ F.Elements :=
    { obj A := ⟨A, (u A).default⟩
      map {A B} f := CategoryOfElements.homMk _ _ f ((u B).uniq _)
      map_id A := rfl
      map_comp f g := rfl }
  have hval {a b : F.Elements} (p : a = b) : (eqToHom p).val = eqToHom (congrArg Sigma.fst p) := by
    subst p
    rfl
  have h₀ (a : F.Elements) : G.obj a.1 = a := congrArg (Sigma.mk a.1) ((u a.1).uniq a.2).symm
  have h₁ : CategoryOfElements.π F ⋙ G = 𝟭 _ := by
    refine CategoryTheory.Functor.ext h₀ fun a b f => CategoryOfElements.ext F _ _ ?_
    have h : (eqToHom (h₀ a) ≫ f ≫ eqToHom (h₀ b).symm).val =
        (eqToHom (h₀ a)).val ≫ f.val ≫ (eqToHom (h₀ b).symm).val := rfl
    exact (h.trans (by
      rw [hval, hval]
      exact (Category.id_comp _).trans (Category.comp_id _))).symm
  exact ⟨nerveMap G, (congrArg nerveMap h₁), rfl⟩

/-- The Ran space of the point is the point. -/
theorem isIso_toPoint_ranSpace : IsIso (toPoint (ranSpace (pointScheme k))) := by
  refine isIso_toPoint _ ?_
  have h := isPullback_fibreProduct
    (nerveMap (CategoryOfElements.π (finiteSubsets (algebraPoints (pointScheme k)))))
    (animatedAlgebras.reducedPiZero k)
  have := isIso_nerveMap_π _ (nonempty_unique_finiteSubsets (k := k))
  exact h.isIso_snd_of_isIso

end ComplementaryLemmas.PointRan
