import Canon.Lemmas.DerivedGeometry.AnimatedDG.DiscreteCoproduct
import Canon.Lemmas.DerivedGeometry.MappingPrestack.TranslationModels
import Canon.Lemmas.DerivedGeometry.Postnikov.Comparison
import Canon.Lemmas.InfinityCat.CompactObjects.CommaComponents
import Canon.Lemmas.InfinityCat.TwoCells

/-!
# Discrete models in the homotopy category of animated algebras

A map of dg algebras gives a class of edges between the animated algebras of their resolutions,
functorially, invertible along a quasi-isomorphic surjection. A map to a dg algebra from an
ordinary one gives a class out of the discrete animated algebra, naturally, invertible if the map
is a surjective quasi-isomorphism.

## Main results

* `DerivedGeometry.resolvedClass`: the class of a map, with `resolvedClass_comp` and
  `exists_inv_resolvedClass`.
* `DerivedGeometry.exists_discreteModels`: the classes out of discrete algebras.
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat CommDGAlgCat
open SSet (hoObj edgeClass)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k] {A B C : CommDGAlgCat.{u} k}

/-- The class of edges given by a map of dg algebras. -/
def resolvedClass (g : A ⟶ B) : hoObj (resolvedPoint A) ⟶ hoObj (resolvedPoint B) :=
  modelledMap (X := resolvedAlgebra A) (Y := resolvedAlgebra B) (resolutionMap g)

/-- The class of a composite. -/
theorem resolvedClass_comp (g : A ⟶ B) (h : B ⟶ C) :
    resolvedClass (g ≫ h) = resolvedClass g ≫ resolvedClass h :=
  (congrArg (modelledMap (X := resolvedAlgebra A) (Y := resolvedAlgebra C))
    (resolutionMap_comp g h)).trans
    (modelledMap_comp (X := resolvedAlgebra A) (Y := resolvedAlgebra B) (Z := resolvedAlgebra C)
      _ _)

/-- It is the class of the edge of the resolved map. -/
theorem edgeClass_resolved (g : A ⟶ B) :
    edgeClass ((edgeOfHom (resolvedAlgebra A) (resolvedAlgebra B)
      (homOfMap (X := resolvedAlgebra A) (Y := resolvedAlgebra B) (resolutionMap g))).map
        (toAnimated k)) = resolvedClass g :=
  rfl

/-- **A surjection of connective algebras with acyclic kernel has an invertible class.** -/
theorem exists_inv_resolvedClass (hA : ∀ i : ℤ, i < 0 → A.obj.deg i = ⊥)
    (hB : ∀ i : ℤ, i < 0 → B.obj.deg i = ⊥) (g : A ⟶ B)
    (hsurj : Function.Surjective g.hom.toAlgHom)
    (hker : ∀ a, g.hom.toAlgHom a = 0 → A.obj.d a = 0 →
      ∃ c, g.hom.toAlgHom c = 0 ∧ A.obj.d c = a) :
    ∃ h, resolvedClass g ≫ h = 𝟙 _ ∧ h ≫ resolvedClass g = 𝟙 _ := by
  have := animatedAlgebras.quasicategory k
  have hres : ∀ {C : CommDGAlgCat.{u} k}, (∀ i : ℤ, i < 0 → C.obj.deg i = ⊥) →
      IsHomologyBijective (resolutionProj C) := fun {C} hC =>
    isHomologyBijective_of_surjective _
      (surjective_resolutionProj C fun i hi a ha => (Submodule.mem_bot k).1 (hC i hi ▸ ha))
      (resolutionProj_exists_primitive C)
  have hg : IsHomologyBijective (resolutionMap g) := by
    refine (hres hB).of_trans ?_
    rw [resolutionMap_proj]
    exact (hres hA).trans (isHomologyBijective_of_surjective g hsurj hker)
  have h := (isInvertibleEdge_iff_isIso_class _).1 (InfinityCat.IsInvertibleEdge.map
    (IsHomologyBijective.isInvertibleEdge (X := resolvedAlgebra A) (Y := resolvedAlgebra B) hg)
    (toAnimated k))
  exact h.out

/-- The vertex of a discrete animated algebra. -/
abbrev discretePoint (R : CommAlgCat.{u} k) : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌ :=
  (animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm R)

/-- The class of edges given by a map of ordinary algebras. -/
abbrev discreteClass {R R' : CommAlgCat.{u} k} (φ : R ⟶ R') :
    hoObj (discretePoint R) ⟶ hoObj (discretePoint R') :=
  edgeClass ((nerve.edgeMk φ).map (animatedAlgebras.ofAlgebraFunctor k))

variable (k) in
/-- **Maps out of ordinary algebras give classes out of their discrete animated algebras**,
naturally, invertible for surjective quasi-isomorphisms. -/
theorem exists_discreteModels :
    ∃ ψ : ∀ (R : CommAlgCat.{u} k) {B : CommDGAlgCat.{u} k}
        (_ : (degreeZeroAlgebras k).obj R ⟶ B), hoObj (discretePoint R) ⟶ hoObj (resolvedPoint B),
      (∀ {R R' : CommAlgCat.{u} k} {B B' : CommDGAlgCat.{u} k} (φ : R ⟶ R')
        (g : (degreeZeroAlgebras k).obj R ⟶ B) (g' : (degreeZeroAlgebras k).obj R' ⟶ B')
        (h : B ⟶ B'), (degreeZeroAlgebras k).map φ ≫ g' = g ≫ h →
          ψ R g ≫ resolvedClass h = discreteClass φ ≫ ψ R' g') ∧
      ∀ (R : CommAlgCat.{u} k) {B : CommDGAlgCat.{u} k}
        (g : (degreeZeroAlgebras k).obj R ⟶ B), (∀ i : ℤ, i < 0 → B.obj.deg i = ⊥) →
          Function.Bijective g.hom.toAlgHom → ∃ e : SSet.Edge (discretePoint R) (resolvedPoint B),
            IsInvertibleEdge e ∧ edgeClass e = ψ R g := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨η⟩ := (areNaturallyEquivalent_resolvedPoints_toAnimated k).nonempty_iso_hoFunctor
  let α : ∀ R : CommAlgCat.{u} k,
      hoObj (discretePoint R) ≅ hoObj (resolvedPoint ((degreeZeroAlgebras k).obj R)) := fun R =>
    (η.app (HomotopyCategory.mk (nerveEquiv.symm R))).symm ≪≫
      eqToIso (mk_resolvedPoints_toAnimated R)
  have hα : ∀ {R R' : CommAlgCat.{u} k} (φ : R ⟶ R'), discreteClass φ =
      (α R).hom ≫ resolvedClass ((degreeZeroAlgebras k).map φ) ≫ (α R').inv := fun {R R'} φ => by
    refine (homMk_ofAlgebraFunctor η φ).trans ?_
    exact (Category.assoc _ _ _).symm
  refine ⟨fun R B g => (α R).hom ≫ resolvedClass g, fun {R R' B B'} φ g g' h e => ?_,
    fun R B g hB hg => ?_⟩
  · change ((α R).hom ≫ resolvedClass g) ≫ resolvedClass h =
      discreteClass φ ≫ (α R').hom ≫ resolvedClass g'
    rw [hα, Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
      ← resolvedClass_comp, ← e]
    exact congrArg ((α R).hom ≫ ·) (resolvedClass_comp _ _)
  · obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq ((α R).hom ≫ resolvedClass g)
    refine ⟨e, (isInvertibleEdge_iff_isIso_class e).2 ?_, he⟩
    obtain ⟨h, h₁, h₂⟩ := exists_inv_resolvedClass
      (fun i hi => (Submodule.eq_bot_iff _).2 fun a ha => eq_zero_of_mem_degreeZeroDeg hi.ne ha)
      hB g hg.2 fun a ha _ => ⟨0, by
        rw [hg.1 (ha.trans (map_zero _).symm)]; exact ⟨map_zero _, map_zero _⟩⟩
    have : IsIso (resolvedClass g) := ⟨h, h₁, h₂⟩
    rw [he]
    exact inferInstanceAs (IsIso ((α R).hom ≫ resolvedClass g))

end DerivedGeometry

end
