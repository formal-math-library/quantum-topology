import Canon.Lemmas.CobordismGeneral.Localisation.DiagramFunctor
import Canon.Lemmas.CobordismGeneral.Localisation.NatEquiv
import Canon.Lemmas.InfinityCat.NerveQCat

/-!
# Invertible components and currying for natural equivalence

A natural transformation with components in a class that a map out of a nerve inverts becomes a
natural equivalence after that map, and so does a chain of diagrams: an edge of a complex of maps
between quasicategories is invertible when all its components are.  Natural equivalence of maps
out of a product agrees with natural equivalence of their transposes.

## Main results

* `CobordismGeneral.Localisation.natEquiv_nerveMap_comp`.
* `CobordismGeneral.Localisation.isInvertibleEdge_diagramMap_app`.
* `CobordismGeneral.Localisation.natEquiv_uncurry`, `CobordismGeneral.Localisation.natEquiv_curry`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  SSet

namespace CobordismGeneral.Localisation

/-- An invertible edge read as an edge with left and right inverses. -/
theorem isInvertibleEdge_mk' {E : SSet.{u}} {e : E _⦋1⦌} (h : E.IsInvertibleEdge e) :
    InfinityCat.IsInvertibleEdge (Edge.mk' e) :=
  let ⟨I⟩ := h
  InfinityCat.isInvertibleEdge_of_edge_eq (f := Edge.mk e rfl rfl) rfl
    ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩

/-- An edge of a complex of maps between quasicategories is invertible when all its components
are. -/
theorem isInvertibleEdge_of_components {K E : SSet.{u}} [Quasicategory K] [Quasicategory E]
    (e : ((ihom K).obj E) _⦋1⦌)
    (he : ∀ k : K _⦋0⦌, E.IsInvertibleEdge
      ((e.app (op ⦋1⦌) (𝟙 _)) (K.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op k))) :
    ((ihom K).obj E).IsInvertibleEdge e := by
  obtain ⟨h, rfl⟩ := InfinityCat.TwoCells.exists_funSimplex_eq (X := K) (Y := E) e
  let f : (⟨K, inferInstance⟩ : QCat.{u}) ⟶ ⟨E, inferInstance⟩ := ObjectProperty.homMk (ι₀ ≫ h)
  let g : (⟨K, inferInstance⟩ : QCat.{u}) ⟶ ⟨E, inferInstance⟩ := ObjectProperty.homMk (ι₁ ≫ h)
  have : Quasicategory (SimplicialCategory.sHom K E) :=
    inferInstanceAs (Quasicategory ((ihom K).obj E))
  have := InfinityCat.TwoCells.isIso_twoCell (f := f) (g := g) h rfl rfl
    fun k => isInvertibleEdge_mk' (he k)
  obtain ⟨m, hm, hm'⟩ := this.1
  exact (isInvertibleEdge_iff_isIso_homMk
      (InfinityCat.TwoCells.edgeOf (f := f) (g := g) h rfl rfl)).2
    ⟨CatEnrichedOrdinary.Hom.base m, congrArg CatEnrichedOrdinary.Hom.base hm,
      congrArg CatEnrichedOrdinary.Hom.base hm'⟩

variable {A B : Type (u + 1)} [Category.{u} A] [Category.{u} B] {W : MorphismProperty A}
  {L : SSet.{u + 1}} [Quasicategory L] {loc : nerve A ⟶ L}

/-- A natural transformation with components in a class inverted by a map out of the nerve
becomes a natural equivalence after that map. -/
theorem natEquiv_nerveMap_comp
    (hloc : ∀ e, W (e : ComposableArrows A 1).hom → L.IsInvertibleEdge (loc.app _ e))
    {F G : B ⥤ A} (η : F ⟶ G) (hη : ∀ b, W (η.app b)) :
    NatEquiv (nerveMap F ≫ loc) (nerveMap G ≫ loc) := by
  refine natEquiv_of_areNaturallyEquivalent
    ⟨InfinityCat.nerveHomotopy η ≫ loc, ?_, ?_, fun k => ?_⟩
  · rw [InfinityCat.ι₀_nerveHomotopy_assoc]
  · rw [InfinityCat.ι₁_nerveHomotopy_assoc]
  · obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective k
    refine isInvertibleEdge_mk' ?_
    rw [← Category.assoc, SSet.yonedaEquiv_comp, InfinityCat.component_nerveHomotopy η b]
    exact hloc _ (hη b)

/-- A map out of the nerve that inverts a class sends transformations with components in the
class to invertible edges of the complex of maps out of a small nerve. -/
theorem isInvertibleEdge_diagramMap_app {J : Type} [SmallCategory J]
    (hloc : ∀ e, W (e : ComposableArrows A 1).hom → L.IsInvertibleEdge (loc.app _ e))
    (c : ComposableArrows (J ⥤ A) 1) (hc : W.functorCategory J c.hom) :
    ((ihom (bigNerve.{u} J)).obj L).IsInvertibleEdge ((diagramMap J loc).app _ c) := by
  refine isInvertibleEdge_of_components _ fun k => ?_
  obtain ⟨j, rfl⟩ := nerveEquiv.symm.surjective k
  refine hloc (Functor.prod' ((SimplexCategory.toCat.map (𝟙 ⦋1⦌)).toFunctor)
    ((Functor.const _).obj (AsSmall.down.obj j)) ⋙ Functor.uncurry.obj c) ?_
  change W ((c.map' 0 1).app (AsSmall.down.obj j) ≫ (c.obj 1).map (𝟙 (AsSmall.down.obj j)))
  have e : c.hom.app (AsSmall.down.obj j) ≫ (c.obj 1).map (𝟙 (AsSmall.down.obj j)) =
      c.hom.app (AsSmall.down.obj j) :=
    (congrArg (fun φ => c.hom.app (AsSmall.down.obj j) ≫ φ) ((c.obj 1).map_id _)).trans
      (Category.comp_id _)
  exact Eq.mpr (congrArg (fun φ => W φ) e) (hc (AsSmall.down.obj j))

variable {K P E : SSet.{u}}

/-- Restricting the transposing map along a transpose is transposing twice. -/
theorem whiskerLeft_curry_uncurryMap {Q : SSet.{u}} (φ : P ⊗ Q ⟶ (ihom K).obj E) :
    (K ⊗ P) ◁ curry φ ≫ (α_ K P _).hom ≫ K ◁ (ihom.ev P).app _ ≫ (ihom.ev K).app E =
      (α_ K P Q).hom ≫ uncurry φ := by
  rw [associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    ← uncurry_eq, ← uncurry_eq, uncurry_curry]

/-- The first projection out of a reassociated product. -/
theorem associator_hom_comp_whiskerLeft_fst (K P Q : SSet.{u}) :
    (α_ K P Q).hom ≫ K ◁ fst P Q = fst (K ⊗ P) Q :=
  CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)

/-- The map that transposes maps into a complex of maps. -/
theorem exists_uncurryMap (K P E : SSet.{u}) :
    ∃ Φ : (ihom P).obj ((ihom K).obj E) ⟶ (ihom (K ⊗ P)).obj E,
      ∀ g : P ⟶ (ihom K).obj E, Φ.app _ (diagramVertex g) = diagramVertex (uncurry g) := by
  refine ⟨curry ((α_ K P _).hom ≫ K ◁ (ihom.ev P).app _ ≫ (ihom.ev K).app E), fun g => ?_⟩
  rw [diagramVertex, diagramVertex, ← SSet.yonedaEquiv_comp, ← curry_natural_left]
  refine congrArg (fun φ => SSet.yonedaEquiv (curry φ)) ?_
  exact (whiskerLeft_curry_uncurryMap (fst P Δ[0] ≫ g)).trans (by
    rw [uncurry_natural_left, ← Category.assoc]
    exact congrArg (· ≫ uncurry g) (associator_hom_comp_whiskerLeft_fst K P Δ[0]))

/-- The map that transposes maps out of a product. -/
theorem exists_curryMap (K P E : SSet.{u}) :
    ∃ Ψ : (ihom (K ⊗ P)).obj E ⟶ (ihom P).obj ((ihom K).obj E),
      ∀ f : K ⊗ P ⟶ E, Ψ.app _ (diagramVertex f) = diagramVertex (curry f) := by
  refine ⟨curry (curry ((α_ K P _).inv ≫ (ihom.ev (K ⊗ P)).app E)), fun f => ?_⟩
  rw [diagramVertex, diagramVertex, ← SSet.yonedaEquiv_comp, ← curry_natural_left,
    ← curry_natural_left]
  refine congrArg (fun φ => SSet.yonedaEquiv (curry φ)) ?_
  rw [← curry_natural_left, associator_inv_naturality_right_assoc, ← uncurry_eq, uncurry_curry]
  refine congrArg curry ?_
  rw [← Category.assoc]
  exact congrArg (· ≫ f) (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))

/-- Transposes of naturally equivalent maps into a complex of maps are naturally equivalent. -/
theorem natEquiv_uncurry {g g' : P ⟶ (ihom K).obj E} (h : NatEquiv g g') :
    NatEquiv (uncurry g) (uncurry g') := by
  obtain ⟨Φ, hΦ⟩ := exists_uncurryMap K P E
  have h' : ((ihom (K ⊗ P)).obj E).VertexIso _ _ :=
    nonempty_hoIso_map Φ (a := diagramVertex g) (b := diagramVertex g') h
  rwa [hΦ, hΦ] at h'

/-- Transposes of naturally equivalent maps out of a product are naturally equivalent. -/
theorem natEquiv_curry {f f' : K ⊗ P ⟶ E} (h : NatEquiv f f') :
    NatEquiv (curry f) (curry f') := by
  obtain ⟨Ψ, hΨ⟩ := exists_curryMap K P E
  have h' : ((ihom P).obj ((ihom K).obj E)).VertexIso _ _ :=
    nonempty_hoIso_map Ψ (a := diagramVertex f) (b := diagramVertex f') h
  rwa [hΨ, hΨ] at h'

end CobordismGeneral.Localisation
