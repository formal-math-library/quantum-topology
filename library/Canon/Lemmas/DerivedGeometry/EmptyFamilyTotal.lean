import Canon.Lemmas.DerivedGeometry.EmptyFamilyComparison
import Canon.Lemmas.DerivedGeometry.QCohFibration
import Canon.Lemmas.InfinityCat.RelativeNerveCone

/-!
# The family of sheaves on prestacks without points

The relative nerve of a constant diagram is a product.  So the categories `QCoh (G c)` of a functor
to prestacks without points form a family that is its base.

## Main results

* `InfinityCat.isIso_overProj`: the projection of the relative nerve of a constant diagram.
* `DerivedGeometry.isIso_proj_of_isEmpty`: the case of prestacks without points.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat

namespace InfinityCat

open Export (RelativeNerveSimplex relativeNerve)

variable {I : Type u} [SmallCategory I] {F : I ⥤ SSet.{u}} {S : SSet.{u}}
  (ε : F ⟶ (Functor.const I).obj S)

/-- The map of the diagram keeps the image in the constant one. -/
theorem app_map_app {i j : I} (f : i ⟶ j) (d : SimplexCategoryᵒᵖ) (y : (F.obj i).obj d) :
    (ε.app j).app d ((F.map f).app d y) = (ε.app i).app d y :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (ε.naturality f) d) y

/-- The images of the parts of a simplex are the faces of one simplex. -/
theorem app_family {n : SimplexCategory} (s : RelativeNerveSimplex F n) (m : SimplexCategory)
    (θ : m ⟶ n) : (ε.app _).app (op m) (s.family m θ) =
      S.map θ.op ((ε.app _).app (op n) (s.family n (𝟙 n))) := by
  have h := congrArg ((ε.app _).app (op m)) (s.compat n m θ (𝟙 n))
  have key : ∀ θ' : m ⟶ n, θ' = θ → ((ε.app _).app (op m) (s.family m θ') : S.obj (op m)) =
      (ε.app _).app (op m) (s.family m θ) := by
    rintro _ rfl
    rfl
  have h' := (app_map_app ε (s.chain.map (homOfLE ((𝟙 n : n ⟶ n).toOrderHom.monotone
    (Fin.le_last (θ.toOrderHom (Fin.last m.len)))))) (op m) (s.family m (θ ≫ 𝟙 n))).symm.trans h
  refine (key _ (Category.comp_id θ)).symm.trans (h'.trans ?_)
  exact ConcreteCategory.congr_hom ((ε.app _).naturality θ.op) _

/-- If the diagram is isomorphic to a constant one, its relative nerve is a product. -/
theorem isIso_overProj [IsIso ε] : IsIso (RelativeNerve.overProj ε) := by
  have h1 : ∀ (i : I) (d : SimplexCategoryᵒᵖ) (y : S.obj d),
      (ε.app i).app d (((inv ε).app i).app d y) = y := fun i d y =>
    ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app (IsIso.inv_hom_id ε) i) d) y
  have h2 : ∀ (i : I) (d : SimplexCategoryᵒᵖ) (y : (F.obj i).obj d),
      ((inv ε).app i).app d ((ε.app i).app d y) = y := fun i d y =>
    ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app (IsIso.hom_inv_id ε) i) d) y
  refine ⟨(β_ _ _).hom ≫ relativeNerveCone (inv ε), ?_, ?_⟩
  · refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun x => ?_
    refine Monadicity.simplex_ext (F := F) rfl fun m θ => ?_
    refine (h2 _ _ _).symm.trans ((congrArg (((inv ε).app _).app (op m)) ?_).trans (h2 _ _ _))
    exact (app_map_app ε _ _ _).trans ((h1 _ _ _).trans (app_family ε x m θ).symm)
  · refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun x => ?_
    refine Prod.ext rfl ?_
    exact (h1 _ _ _).trans (S.map_id_apply n x.2)

/-- A category that is equivalent to another one, with a chosen section, localises to it at its
isomorphisms. -/
theorem isLocalization_nerve_of_section {T B : Type (u + 1)} [Category.{u} T] [Category.{u} B]
    (pr : T ⥤ B) [pr.Full] [pr.Faithful] (sec : B ⥤ T) (hsec : sec ⋙ pr = 𝟭 _) {E : SSet.{u + 1}}
    (i : nerve B ⟶ E) [IsIso i] {W : MorphismProperty T}
    (hW : ∀ {A A' : T} (f : A ⟶ A'), W f ↔ IsIso f) :
    IsLocalization (nerveMap pr ≫ i) {e | W (e : ComposableArrows T 1).hom} := by
  have : Quasicategory E := quasicategory_of_iso (asIso i)
  have hobj : ∀ a, pr.obj (sec.obj a) = a := fun a => CategoryTheory.Functor.congr_obj hsec a
  let θ : pr ⋙ sec ⟶ 𝟭 T :=
    { app := fun x => pr.preimage (eqToHom (hobj (pr.obj x)))
      naturality := fun x y f => pr.map_injective (by
        have h := CategoryTheory.Functor.congr_hom hsec (pr.map f)
        simp only [Functor.comp_map, Functor.map_comp, Functor.map_preimage, Functor.id_map] at h ⊢
        rw [h]
        simp) }
  have hθ : ∀ x, IsIso (θ.app x) := fun x => by
    have : IsIso (pr.map (θ.app x)) := by
      simp only [θ, Functor.map_preimage]
      infer_instance
    exact isIso_of_reflects_iso _ pr
  refine isLocalization_of_isLocalizationAt_mem (SSet.isLocalizationAt_of_retraction
    (nerveMap pr ≫ i) (inv i ≫ nerveMap sec) ?_ (fun e he => ?_) (nerveHomotopy θ) ?_
    (ι₁_nerveHomotopy _) fun a => ?_)
  · have h : nerveMap sec ≫ nerveMap pr = 𝟙 (nerve B) := by
      refine Eq.trans ?_ (congrArg (fun F : B ⥤ B => nerveMap F) hsec)
      rfl
    rw [Category.assoc, reassoc_of% h, IsIso.inv_hom_id]
  · have he' : IsIso (show ComposableArrows T 1 from e).hom := (hW _).1 he
    have hn : (nerve B).IsInvertibleEdge ((nerveMap pr).app _ e) := by
      have : IsIso (pr.map (show ComposableArrows T 1 from e).hom) := inferInstance
      show (nerve B).IsInvertibleEdge ((show ComposableArrows T 1 from e) ⋙ pr : ComposableArrows B 1)
      rw [← ComposableArrows.mk₁_hom ((show ComposableArrows T 1 from e) ⋙ pr :
        ComposableArrows B 1)]
      exact @isInvertibleEdge_nerve_mk₁ B _ _ _ _ this
    exact InfinityCat.LocalizationExistence.isInvertibleEdge_app i hn
  · rw [ι₀_nerveHomotopy, Category.assoc, IsIso.hom_inv_id_assoc]
    rfl
  · obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective a
    refine (hW _).2 ?_
    rw [component_nerveHomotopy]
    exact hθ a

end InfinityCat

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k] {C : Type (u + 1)} [Category.{u} C]
  (G : C ⥤ Prestack k)

/-- **Over prestacks without points the family of sheaves is its base.** -/
theorem isIso_proj_of_isEmpty (hG : ∀ c d, IsEmpty ((G.obj c).points.obj d)) :
    IsIso (QCohFibration.proj G) := by
  have : ∀ c, IsIso ((QCohFibration.diagramProj G).app c) := fun c =>
    Prestack.isIso_qcohProj_of_isEmpty (hG (AsSmall.down.obj c).unop)
  have := NatIso.isIso_of_isIso_app (QCohFibration.diagramProj G)
  exact isIso_overProj _

end DerivedGeometry

end
