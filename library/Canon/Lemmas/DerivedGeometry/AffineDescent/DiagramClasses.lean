import Canon.Lemmas.DerivedGeometry.AffineDescent.TupleCopowers
import Canon.Lemmas.DerivedGeometry.FlatDescent.HomologyClasses
import Canon.Lemmas.DerivedGeometry.MappingPrestack.TranslationModels
import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.InfinityCat.HomotopyIndex

/-!
# The classes of a diagram of semifree algebras that models one of animated algebras

When semifree algebras model animated algebras, a diagram of semifree algebras naturally
equivalent to one of animated algebras has, up to one functor from the homotopy category of
animated algebras, its classes of maps on homology; that functor takes models to classes.

## Main results

* `DerivedGeometry.exists_classTransport`.
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat

noncomputable section

namespace InfinityCat

/-- The classes of arrows of a diagram in a nerve. -/
theorem nerveToHo_comp_indexFunctor_eq {I D : Type u} [Category.{u} I] [Category.{u} D]
    (φ : nerve I ⟶ nerve D) : nerveToHo ⋙ indexFunctor φ = functorOfNerveMap φ :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ f =>
    (indexFunctor_map φ (nerve.edgeMk f)).trans
      ((Category.id_comp _).trans (Category.comp_id _)).symm

end InfinityCat

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k] {I : Type (u + 1)} [Category.{u + 1} I]

/-- The classes along a diagram of semifree algebras. -/
abbrev diagramClasses (c : nerve I ⟶ DGAlgebra k) : I ⥤ HomologyClasses k :=
  functorOfNerveMap (c ≫ homologyNerve k)

/-- The classes on homology reflect isomorphisms. -/
theorem reflectsIsomorphisms_indexFunctor_homologyNerve :
    (indexFunctor (homologyNerve k)).ReflectsIsomorphisms where
  reflects {a b} f hf := by
    have hDG : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
    have : Quasicategory (SimplicialNerve (semifreeAlgebras k).Obj) := hDG
    obtain ⟨v, rfl⟩ := Truncated.HomotopyCategory.mk_surjective a
    obtain ⟨w, rfl⟩ := Truncated.HomotopyCategory.mk_surjective b
    obtain ⟨X, rfl⟩ := exists_vertexOf_eq v
    obtain ⟨Y, rfl⟩ := exists_vertexOf_eq w
    obtain ⟨ψ, rfl⟩ := exists_classOfHom_eq f
    obtain ⟨φ, rfl⟩ := exists_homOfMap_eq ψ
    have h : IsIso ((homologyClasses k).map (homOfMap (X := X) (Y := Y) φ)) := by
      refine (congrArg (fun t : (homologyClasses k).obj X ⟶ (homologyClasses k).obj Y => IsIso t)
        ((indexFunctor_map _ _).trans (Arrow.mk_injective _ _
          (ComposableArrows.arrowEquiv.symm.injective (a₁ := Arrow.mk _) (a₂ := Arrow.mk _)
            ((mk₁_arrowBelow _ _).trans (homologyNerve_app_algebraEdge φ)))))).mp hf
    exact (isInvertibleEdge_iff_isIso_class _).1
      (isHomologyBijective_of_isIso φ).isInvertibleEdge

/-- A map bijective on homology has an invertible class. -/
theorem isIso_homologyClasses {X Y : (semifreeAlgebras k).Obj} {f : X.1 ⟶ Y.1}
    (hf : IsHomologyBijective f) :
    IsIso ((homologyClasses k).map (homOfMap (X := X) (Y := Y) f)) := by
  have hDG : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have : Quasicategory (SimplicialNerve (semifreeAlgebras k).Obj) := hDG
  have : IsIso (classOfHom (homOfMap (X := X) (Y := Y) f)) :=
    (isInvertibleEdge_iff_isIso_class _).1 hf.isInvertibleEdge
  refine (congrArg (fun t : (homologyClasses k).obj X ⟶ (homologyClasses k).obj Y => IsIso t)
    ((indexFunctor_map _ _).trans (Arrow.mk_injective _ _
      (ComposableArrows.arrowEquiv.symm.injective (a₁ := Arrow.mk _) (a₂ := Arrow.mk _)
        ((mk₁_arrowBelow _ _).trans (homologyNerve_app_algebraEdge f)))))).mp
    (inferInstanceAs (IsIso ((indexFunctor (homologyNerve k)).map
      (classOfHom (homOfMap (X := X) (Y := Y) f)))))

/-- **The classes of a model of a diagram of animated algebras.** -/
theorem exists_classTransport (hT : InfinityCat.IsEquivalence (toAnimated k))
    {c : nerve I ⟶ DGAlgebra k} {X : nerve I ⟶ animatedAlgebras k}
    (h : AreNaturallyEquivalent (c ≫ toAnimated k) X) :
    ∃ (Φ : ((truncation 2).obj (animatedAlgebras k : SSet.{u + 1})).HomotopyCategory ⥤
        HomologyClasses k) (μ : ∀ A, Φ.obj (modelled A) ≅ (homologyClasses k).obj A)
      (_ : diagramHo X ⋙ Φ ≅ diagramClasses c),
      Φ.ReflectsIsomorphisms ∧ ∀ {A B : (semifreeAlgebras k).Obj} (f : A.1 ⟶ B.1),
        Φ.map (modelledMap f) ≫ (μ B).hom =
          (μ A).hom ≫ (homologyClasses k).map (homOfMap (X := A) (Y := B) f) := by
  have := animatedAlgebras.quasicategory k
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have : (hoToAnimated k).IsEquivalence := isEquivalence_hoFunctor_map hT
  obtain ⟨η⟩ := h.nonempty_iso_hoFunctor
  let E := (hoToAnimated k).asEquivalence
  let K : ((truncation 2).obj (DGAlgebra k)).HomotopyCategory ⥤ HomologyClasses k :=
    indexFunctor (homologyNerve k)
  have hcomp : (hoFunctor.map (c ≫ toAnimated k)).toFunctor =
      (hoFunctor.map c).toFunctor ⋙ hoToAnimated k := by
    rw [hoFunctor.map_comp]
    rfl
  have hc : diagramHo c ⋙ K = diagramClasses c :=
    (congrArg (nerveToHo ⋙ ·) (mapHomotopyCategory_comp_indexFunctor (homologyNerve k) c)).trans
      (nerveToHo_comp_indexFunctor_eq _)
  refine ⟨E.inverse ⋙ K,
    fun A => K.mapIso (E.unitIso.app (Truncated.HomotopyCategory.mk (CoherentNerve.vertexOf A))).symm,
    Functor.isoWhiskerRight (Functor.isoWhiskerLeft nerveToHo (η.symm ≪≫ eqToIso hcomp)) _ ≪≫
      Functor.isoWhiskerLeft (diagramHo c) (Functor.isoWhiskerRight E.unitIso.symm K) ≪≫
        eqToIso hc, ?_, fun {A B} f => ?_⟩
  · have := reflectsIsomorphisms_indexFunctor_homologyNerve (k := k)
    exact inferInstanceAs (E.inverse ⋙ K).ReflectsIsomorphisms
  have hf : K.map (classOfHom (homOfMap (X := A) (Y := B) f)) =
      (homologyClasses k).map (homOfMap (X := A) (Y := B) f) :=
    (indexFunctor_map _ _).trans (Arrow.mk_injective _ _ (ComposableArrows.arrowEquiv.symm.injective
      (a₁ := Arrow.mk _) (a₂ := Arrow.mk _)
      ((mk₁_arrowBelow _ _).trans (homologyNerve_app_algebraEdge f))))
  rw [← hf]
  exact (K.map_comp _ _).symm.trans ((congrArg K.map
    (E.unitIso.inv.naturality (classOfHom (homOfMap (X := A) (Y := B) f)))).trans (K.map_comp _ _))

end DerivedGeometry

end
