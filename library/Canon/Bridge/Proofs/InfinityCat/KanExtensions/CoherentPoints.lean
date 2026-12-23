import Canon.Bridge.Proofs.InfinityCat.KanExtensions.CoherentCopower
import Canon.Lemmas.InfinityCat.SpacesPointsComposition

/-!
# Objects of coherent nerves of spaces as colimits of their points

Let `Z` be an object of a simplicial category with Kan mapping objects such that a simplex of maps
`P ⟶ T` is the same as a natural composition on the simplices of maps `Z ⟶ P`, as for simplicial
sets and the point.  Then each `P` is the colimit of the constant diagram at `Z` on the space of
maps `Z ⟶ P`, by a cocone whose adjoint is the weak equivalence with the mapping space.

See more: Lurie, *Higher topos theory*, Corollary 4.4.4.9.

## Main results

* `InfinityCat.KanExtensions.exists_isColimitCocone_points`
-/

universe v u

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite SimplicialCategory
  CoherentNerve SSet

namespace InfinityCat.KanExtensions

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- Composition with the maps out of `Z` determines the maps out of the other objects. -/
def DetectsByPoints (Z : C) : Prop :=
  ∀ (P T : C) (d : SimplexCategoryᵒᵖ)
    (ψ : ∀ (c : SimplexCategoryᵒᵖ), (d ⟶ c) → (sHom Z P).obj c → (sHom Z T).obj c),
    (∀ (c c' : SimplexCategoryᵒᵖ) (θ : d ⟶ c) (g : c ⟶ c') (w : (sHom Z P).obj c),
      ψ c' (θ ≫ g) ((sHom Z P).map g w) = (sHom Z T).map g (ψ c θ w)) →
    ∃! f : (sHom P T).obj d, ∀ (c : SimplexCategoryᵒᵖ) (θ : d ⟶ c) (w : (sHom Z P).obj c),
      sComp w ((sHom P T).map θ f) = ψ c θ w

/-- Composition with a family of maps identifies the maps out of its target with the families of
composites if every natural family of composites comes from exactly one simplex. -/
theorem isIso_curry_familyComp {W : SSet.{max u v}} {Z P : C} (el : W ⟶ liftedHom Z P) (T : C)
    (h : ∀ (d : SimplexCategoryᵒᵖ)
      (ψ : ∀ (c : SimplexCategoryᵒᵖ), (d ⟶ c) → W.obj c → (sHom Z T).obj c),
      (∀ (c c' : SimplexCategoryᵒᵖ) (θ : d ⟶ c) (g : c ⟶ c') (w : W.obj c),
        ψ c' (θ ≫ g) (W.map g w) = (sHom Z T).map g (ψ c θ w)) →
      ∃! f : (sHom P T).obj d, ∀ (c : SimplexCategoryᵒᵖ) (θ : d ⟶ c) (w : W.obj c),
        sComp (el.app c w).down ((sHom P T).map θ f) = ψ c θ w) :
    IsIso (curry (familyComp el T)) := by
  have : ∀ d, IsIso ((curry (familyComp el T)).app d) := fun d => by
    refine (isIso_iff_bijective _).2 ⟨fun q q' hq => ?_, fun F => ?_⟩
    · obtain ⟨f, -, hf⟩ := h d (fun c θ w => sComp (el.app c w).down ((sHom P T).map θ q.down))
        (fun c c' θ g w => by
          rw [sComp_map, ← Functor.map_comp_apply, NatTrans.naturality_apply el g w]
          rfl)
      refine ULift.ext _ _ ((hf _ fun _ _ _ => rfl).trans (hf _ fun c θ w => ?_).symm)
      exact (congrArg ULift.down
        (ConcreteCategory.congr_hom (Functor.HomObj.congr_app hq c θ) w)).symm
    · obtain ⟨f, hf, -⟩ := h d (fun c θ w => (F.app c θ w).down)
        (fun c c' θ g w => congrArg ULift.down
          (ConcreteCategory.congr_hom (F.naturality g θ) w))
      refine ⟨ULift.up f, Functor.functorHom_ext fun c θ => ?_⟩
      ext w
      exact ULift.ext _ _ (hf c θ w)
  exact NatIso.isIso_of_isIso_app _

theorem isIso_curry_familyComp_id {Z : C} (hZ : DetectsByPoints Z) (P T : C) :
    IsIso (curry (familyComp (𝟙 (liftedHom Z P)) T)) := by
  refine isIso_curry_familyComp _ T fun d ψ hψ => ?_
  obtain ⟨f, hf, hu⟩ := hZ P T d (fun c θ w => ψ c θ (ULift.up.{u} w : (liftedHom Z P).obj c))
    (fun c c' θ g w => hψ c c' θ g _)
  exact ⟨f, fun c θ w => hf c θ w.down, fun f' hf' => hu f' fun c θ w => hf' c θ _⟩

/-- Every object is the colimit of the constant diagram at a detecting object on the maps out of
it, by the cocone adjoint to the weak equivalence with the mapping space. -/
theorem exists_isColimitCocone_points [∀ X Y : C, KanComplex (sHom X Y)] {Z : C}
    (hZ : DetectsByPoints Z) (P : C) :
    ∃ ν : liftedHom Z P ⟶ SSet.mapSpace (SimplicialNerve C) (CoherentNerve.vertexOf Z)
        (CoherentNerve.vertexOf P),
      Canon.IsWeakEquivalence ν ∧
        IsColimitCocone (MapSpace.family ν) (CoherentNerve.vertexOf P) := by
  obtain ⟨ν, hν, hνw⟩ := exists_mappingUnit Z P
  refine ⟨ν, hνw, ?_⟩
  have h := isColimitCocone_family (𝟙 (liftedHom Z P))
    (fun T => have := isIso_curry_familyComp_id hZ P T; .of_isIso _) ν hν
  rwa [Category.id_comp] at h

/-- In a full subcategory of simplicial sets an object with one simplex in each dimension
detects by points. -/
theorem detectsByPoints_fullSubcategory {Q : ObjectProperty SSet.{v}} (Z : Q.FullSubcategory)
    [∀ c, Unique (Z.obj.obj c)] : DetectsByPoints Z :=
  fun P T _ ψ hψ => SSet.existsUnique_sComp_points (X := P.obj) (T := T.obj) ψ hψ

end InfinityCat.KanExtensions
