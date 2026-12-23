import Canon.Bordism.Higher.CobordismHypothesisModels.Proofs.Diagrams.FirstObject
import Canon.Lemmas.CobordismGeneral.Localisation.Components
import Canon.Lemmas.CobordismGeneral.Localisation.HomotopyFunctor

/-!
# Diagrams in a localisation are localised diagrams

Let a map `ι` of the nerve of a category `A` to a quasicategory invert a class `W`, and suppose
that the simplices of the quasicategory, and those of its complex of diagrams on a small category
`J`, strictify to objects of `A` and to diagrams in `A`, with weak comparisons to the first object
on strict chains and to evaluation at the first vertex.  Then for every localisation `N A ⟶ L`
the diagrams of `A` present the diagrams of `L`: the map from the nerve of `J ⥤ A` to the complex
of maps from the nerve of `J` to `L` is a localisation at the levelwise class.

The strictifications give maps back out of the complexes of diagrams, because the first vertex
maps are localisations; all comparisons are checked after first vertex maps.

## Main results

* `CobordismGeneral.Localisation.isLocalizationAt_diagramMap`.
* `CobordismGeneral.Localisation.isLocalization_diagramFunctor`: diagrams in `A`, localised at the
  levelwise class, form the homotopy category of diagrams in a localisation.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  SSet

universe u

namespace CobordismGeneral.Localisation

open FirstVertex
open InfinityCat.DerivedRectification (nerveMapOfSmallHom natEquiv_nerveMapOfSmallHom_comp)

variable {A : Type (u + 1)} [Category.{u} A] {W : MorphismProperty A} {J : Type} [SmallCategory J]
  {X : SSet.{u + 1}} {ι : nerve A ⟶ X}

/-- The evaluation of the strict diagram of the second factor at the first vertex of the
first. -/
def firstValue (R : ((ihom (bigNerve.{u} J)).obj X).Elements ⥤ (J ⥤ A)) :
    (bigNerve.{u} J ⊗ (ihom (bigNerve.{u} J)).obj X).Elements ⥤ A :=
  Functor.prod' (CategoryOfElements.map (snd _ _) ⋙ R)
      (CategoryOfElements.map (fst _ _) ⋙ firstObject _ ⋙ AsSmall.down) ⋙
    Functor.uncurry.obj (𝟭 (J ⥤ A))

/-- The strictification followed by the map of diagrams, read on a product, is the nerve of
evaluation at the first vertex. -/
theorem tensorElements_uncurry_nerveMap
    (R : ((ihom (bigNerve.{u} J)).obj X).Elements ⥤ (J ⥤ A)) :
    tensorElements _ ≫ uncurry (nerveMapOfSmallHom.{u, u + 1} R ≫ diagramFamily A J) =
      nerveMapOfSmallHom.{u, u + 1} (firstValue R) := by
  refine SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _
    fun (c : ComposableArrows _ l.unop.len) => ?_
  refine Eq.trans ?_ (congrArg
    (fun d : ComposableArrows (AsSmall.{u + 1} J) l.unop.len =>
      Functor.prod' (c ⋙ CategoryOfElements.map (snd _ _) ⋙ R) (d ⋙ AsSmall.down) ⋙
        Functor.uncurry.obj (𝟭 (J ⥤ A)))
    (comp_firstObject (c ⋙ CategoryOfElements.map (fst _ _))).symm)
  rfl

/-- A map out of a first vertex localisation is determined, up to natural equivalence, after the
first vertex map. -/
theorem natEquiv_of_firstVertex
    (hfv : ∀ Y : SSet.{u + 1}, IsLocalizationAt (FixesFirst Y) (firstVertex Y))
    {Y E : SSet.{u + 1}} [Quasicategory E] {f g : Y ⟶ E}
    (h : NatEquiv (firstVertex Y ≫ f) (firstVertex Y ≫ g)) : NatEquiv f g :=
  natEquiv_of_comp (hfv Y) inferInstance h

variable {L : SSet.{u + 1}} [Quasicategory L] {loc : nerve A ⟶ L}

/-- The nerve of a functor on simplices after the map of simplices of a map is the nerve of the
composite functor. -/
theorem elementsMap_nerveMap {Y Z : SSet.{u + 1}} {B : Type (u + 1)} [Category.{u} B] (f : Y ⟶ Z)
    (R : Z.Elements ⥤ B) :
    elementsMap f ≫ nerveMapOfSmallHom.{u, u + 1} R =
      nerveMapOfSmallHom.{u, u + 1} (CategoryOfElements.map f ⋙ R) :=
  rfl

/-- An edge of a nerve inverted in the complex of diagrams stays inverted after a further map. -/
theorem isInvertibleEdge_nerveMap_comp {E : SSet.{u + 1}} {B : Type (u + 1)} [Category.{0} B]
    {B' : Type (u + 1)} [Category.{u} B'] {V : MorphismProperty B'} {q : nerve B' ⟶ E}
    (hq : ∀ e, V (e : ComposableArrows B' 1).hom → E.IsInvertibleEdge (q.app _ e))
    (R : B ⥤ B') (e : (nerve B) _⦋1⦌) (he : V (R.map (e : ComposableArrows B 1).hom)) :
    E.IsInvertibleEdge ((nerveMapOfSmallHom.{u, u + 1} R ≫ q).app _ e) :=
  hq _ he

/-- A map out of the simplices of a quasicategory that strictify, with a weak comparison on the
strict chains, is inverse to the map out of a localisation. -/
theorem exists_retraction
    (hfv : ∀ Y : SSet.{u + 1}, IsLocalizationAt (FixesFirst Y) (firstVertex Y))
    [Quasicategory X] (hι : ∀ e, W (e : ComposableArrows A 1).hom → X.IsInvertibleEdge (ι.app _ e))
    (hloc : IsLocalizationAt (fun e => W (e : ComposableArrows A 1).hom) loc)
    (R₀ : X.Elements ⥤ A) (hR₀ : ∀ e, FixesFirst X e → W (R₀.map (ComposableArrows.hom e)))
    (τ₀ : firstObject A ⟶ CategoryOfElements.map ι ⋙ R₀) (hτ₀ : ∀ x, W (τ₀.app x)) :
    ∃ (F : L ⟶ X) (Ψ : X ⟶ L), NatEquiv (loc ≫ F) ι ∧
      NatEquiv (firstVertex X ≫ Ψ) (nerveMapOfSmallHom.{u, u + 1} R₀ ≫ loc) ∧
        NatEquiv (F ≫ Ψ) (𝟙 L) := by
  obtain ⟨F, hF⟩ := exists_extension hloc inferInstance ι hι
  obtain ⟨Ψ, hΨ⟩ := exists_extension (hfv X) (E := L) inferInstance
    (nerveMapOfSmallHom.{u, u + 1} R₀ ≫ loc)
    fun e he => isInvertibleEdge_nerveMap_comp hloc.1 R₀ e (hR₀ e he)
  refine ⟨F, Ψ, hF, hΨ, natEquiv_of_comp hloc inferInstance ?_⟩
  rw [Category.comp_id, ← Category.assoc]
  refine natEquiv_trans (natEquiv_comp_right hF Ψ) (natEquiv_of_firstVertex hfv ?_)
  rw [← Category.assoc, ← firstVertex_naturality, Category.assoc]
  refine natEquiv_trans (natEquiv_comp_left _ hΨ) ?_
  rw [← Category.assoc, elementsMap_nerveMap, ← nerveMapOfSmallHom_firstObject]
  exact natEquiv_symm (natEquiv_nerveMapOfSmallHom_comp.{u, u + 1} hloc.1 τ₀ hτ₀)

/-- Naturally equivalent maps out of the nerve give naturally equivalent maps of diagrams. -/
theorem natEquiv_diagramMap {E : SSet.{u + 1}} {f g : nerve A ⟶ E} (h : NatEquiv f g) :
    NatEquiv (diagramMap J f) (diagramMap J g) := by
  have h' := natEquiv_curry (natEquiv_comp_left (uncurry (diagramFamily A J)) h)
  rw [curry_natural_right, curry_natural_right, curry_uncurry] at h'
  exact h'

variable (R₀ : X.Elements ⥤ A) (R : ((ihom (bigNerve.{u} J)).obj X).Elements ⥤ (J ⥤ A))
  {LJ : SSet.{u + 1}} {qJ : nerve (J ⥤ A) ⟶ LJ}

omit [Quasicategory L] in
/-- The map back along a localisation is a left inverse. -/
theorem natEquiv_comp_retraction
    (hfv : ∀ Y : SSet.{u + 1}, IsLocalizationAt (FixesFirst Y) (firstVertex Y))
    (hLJ : LJ.Quasicategory)
    (hqJ : IsLocalizationAt
      (fun e => W.functorCategory J (e : ComposableArrows (J ⥤ A) 1).hom) qJ)
    {F : L ⟶ X} (hF : NatEquiv (loc ≫ F) ι)
    {Ψ : (ihom (bigNerve.{u} J)).obj X ⟶ LJ}
    (hΨ : NatEquiv (firstVertex _ ≫ Ψ) (nerveMapOfSmallHom.{u, u + 1} R ≫ qJ))
    {G : LJ ⟶ (ihom (bigNerve.{u} J)).obj L} (hG : NatEquiv (qJ ≫ G) (diagramMap J loc))
    (τ : firstObject (J ⥤ A) ⟶ CategoryOfElements.map (diagramMap J ι) ⋙ R)
    (hτ : ∀ x, W.functorCategory J (τ.app x)) :
    NatEquiv (G ≫ (ihom (bigNerve.{u} J)).map F ≫ Ψ) (𝟙 LJ) := by
  refine natEquiv_of_comp hqJ hLJ ?_
  rw [Category.comp_id, ← Category.assoc]
  refine natEquiv_trans (natEquiv_comp_right hG _) ?_
  rw [← Category.assoc]
  have hd : NatEquiv (diagramMap J loc ≫ (ihom (bigNerve.{u} J)).map F) (diagramMap J ι) := by
    have := natEquiv_diagramMap (J := J) hF
    rwa [diagramMap, Functor.map_comp, ← Category.assoc] at this
  refine natEquiv_trans (natEquiv_comp_right hd _) (natEquiv_of_firstVertex hfv ?_)
  rw [← Category.assoc, ← firstVertex_naturality, Category.assoc]
  refine natEquiv_trans (natEquiv_comp_left _ hΨ) ?_
  rw [← Category.assoc, elementsMap_nerveMap, ← nerveMapOfSmallHom_firstObject]
  exact natEquiv_symm (natEquiv_nerveMapOfSmallHom_comp.{u, u + 1} hqJ.1 τ hτ)

/-- The round trip from a complex of diagrams evaluates as the map back of the values. -/
theorem natEquiv_uncurry_roundTrip
    (hfv : ∀ Y : SSet.{u + 1}, IsLocalizationAt (FixesFirst Y) (firstVertex Y))
    (hloc : IsLocalizationAt (fun e => W (e : ComposableArrows A 1).hom) loc)
    {Ψ₀ : X ⟶ L} (hΨ₀ : NatEquiv (firstVertex X ≫ Ψ₀) (nerveMapOfSmallHom.{u, u + 1} R₀ ≫ loc))
    {Ψ : (ihom (bigNerve.{u} J)).obj X ⟶ LJ}
    (hΨ : NatEquiv (firstVertex _ ≫ Ψ) (nerveMapOfSmallHom.{u, u + 1} R ≫ qJ))
    {G : LJ ⟶ (ihom (bigNerve.{u} J)).obj L} (hG : NatEquiv (qJ ≫ G) (diagramMap J loc))
    (κ : firstValue R ⟶ CategoryOfElements.map ((ihom.ev (bigNerve.{u} J)).app X) ⋙ R₀)
    (hκ : ∀ x, W (κ.app x)) :
    NatEquiv (uncurry (Ψ ≫ G)) ((ihom.ev (bigNerve.{u} J)).app X ≫ Ψ₀) := by
  refine natEquiv_of_firstVertex hfv (natEquiv_trans (natEquiv_trans ?_
    (natEquiv_nerveMapOfSmallHom_comp.{u, u + 1} hloc.1 κ hκ)) ?_)
  · rw [← tensorElements_uncurry_nerveMap, Category.assoc, ← uncurry_natural_right,
      ← firstVertex_tensor, Category.assoc, ← uncurry_natural_left]
    refine natEquiv_comp_left _ (natEquiv_uncurry ?_)
    rw [Category.assoc, ← Category.assoc (firstVertex _) Ψ G]
    refine natEquiv_trans (natEquiv_comp_right hΨ G) ?_
    rw [Category.assoc]
    exact natEquiv_comp_left _ hG
  · rw [← Category.assoc (firstVertex _), ← firstVertex_naturality, Category.assoc,
      ← elementsMap_nerveMap, Category.assoc]
    exact natEquiv_comp_left _ (natEquiv_symm hΨ₀)

omit [Quasicategory L] in
/-- A map to a complex of diagrams that evaluates as the map back of the values is, after the
comparison, the identity. -/
theorem natEquiv_comparison_comp {F : L ⟶ X} {Ψ₀ : X ⟶ L} (hFΨ : NatEquiv (F ≫ Ψ₀) (𝟙 L))
    {T : (ihom (bigNerve.{u} J)).obj X ⟶ (ihom (bigNerve.{u} J)).obj L}
    (hu : NatEquiv (uncurry T) ((ihom.ev (bigNerve.{u} J)).app X ≫ Ψ₀)) :
    NatEquiv ((ihom (bigNerve.{u} J)).map F ≫ T) (𝟙 _) := by
  have h := natEquiv_comp_left ((bigNerve.{u} J) ◁ (ihom (bigNerve.{u} J)).map F) hu
  have e : (bigNerve.{u} J) ◁ (ihom (bigNerve.{u} J)).map F ≫
      (ihom.ev (bigNerve.{u} J)).app X ≫ Ψ₀ = (ihom.ev (bigNerve.{u} J)).app L ≫ F ≫ Ψ₀ :=
    (ihom.ev (bigNerve.{u} J)).naturality_assoc F Ψ₀
  rw [e] at h
  have h' := natEquiv_trans h (natEquiv_comp_left ((ihom.ev (bigNerve.{u} J)).app L) hFΨ)
  have e' : (ihom.ev (bigNerve.{u} J)).app L ≫ 𝟙 L = uncurry (𝟙 _) :=
    (Category.comp_id _).trans (uncurry_id_eq_ev _ _).symm
  rw [e', ← uncurry_natural_left] at h'
  have h'' := natEquiv_curry h'
  rwa [curry_uncurry, curry_uncurry] at h''

/-- **Diagrams of a localisation.** With strictifications of the simplices of a quasicategory
under the nerve of `A` and of its complex of diagrams, diagrams in `A` present diagrams in every
localisation of the nerve of `A`. -/
theorem isLocalizationAt_diagramMap
    (hfv : ∀ Y : SSet.{u + 1}, IsLocalizationAt (FixesFirst Y) (firstVertex Y))
    [Quasicategory X] (hι : ∀ e, W (e : ComposableArrows A 1).hom → X.IsInvertibleEdge (ι.app _ e))
    (hloc : IsLocalizationAt (fun e => W (e : ComposableArrows A 1).hom) loc)
    (hR₀ : ∀ e, FixesFirst X e → W (R₀.map (ComposableArrows.hom e)))
    (τ₀ : firstObject A ⟶ CategoryOfElements.map ι ⋙ R₀) (hτ₀ : ∀ x, W (τ₀.app x))
    (hR : ∀ e, FixesFirst ((ihom (bigNerve.{u} J)).obj X) e →
      W.functorCategory J (R.map (ComposableArrows.hom e)))
    (τ : firstObject (J ⥤ A) ⟶ CategoryOfElements.map (diagramMap J ι) ⋙ R)
    (hτ : ∀ x, W.functorCategory J (τ.app x))
    (κ : firstValue R ⟶ CategoryOfElements.map ((ihom.ev (bigNerve.{u} J)).app X) ⋙ R₀)
    (hκ : ∀ x, W (κ.app x)) :
    IsLocalizationAt (fun e => W.functorCategory J (e : ComposableArrows (J ⥤ A) 1).hom)
      (diagramMap J loc) := by
  obtain ⟨F, Ψ₀, hF, hΨ₀, hFΨ⟩ := exists_retraction hfv hι hloc R₀ hR₀ τ₀ hτ₀
  obtain ⟨LJ, qJ, hLJ, hqJ⟩ := InfinityCat.exists_isLocalizationAt
    (X := nerve (J ⥤ A)) (fun e => W.functorCategory J (e : ComposableArrows (J ⥤ A) 1).hom)
  obtain ⟨Ψ, hΨ⟩ := exists_extension (hfv _) (E := LJ) hLJ (nerveMapOfSmallHom.{u, u + 1} R ≫ qJ)
    fun e he => isInvertibleEdge_nerveMap_comp hqJ.1 R e (hR e he)
  obtain ⟨G, hG⟩ := exists_extension hqJ (E := (ihom (bigNerve.{u} J)).obj L) inferInstance
    (diagramMap J loc) fun e he => isInvertibleEdge_diagramMap_app hloc.1 e he
  let FJ := (ihom (bigNerve.{u} J)).map F
  have h₁ : NatEquiv (G ≫ FJ ≫ Ψ) (𝟙 LJ) :=
    natEquiv_comp_retraction R hfv hLJ hqJ hF hΨ hG τ hτ
  have h₂ : NatEquiv ((FJ ≫ Ψ) ≫ G) (𝟙 _) := by
    rw [Category.assoc]
    exact natEquiv_comparison_comp hFΨ
      (natEquiv_uncurry_roundTrip R₀ R hfv hloc hΨ₀ hΨ hG κ hκ)
  have hGe : InfinityCat.IsEquivalence G :=
    ⟨hLJ, inferInstance, FJ ≫ Ψ, areNaturallyEquivalent_of_natEquiv (natEquiv_symm h₁),
      areNaturallyEquivalent_of_natEquiv h₂⟩
  exact isLocalizationAt_of_natEquiv inferInstance inferInstance
    (InfinityCat.isLocalizationAt_comp_of_isEquivalence hqJ hGe) hG

/-- A localisation of the nerve of diagrams gives a localisation functor to the homotopy category
of diagrams. -/
theorem isLocalization_diagramFunctor
    (h : IsLocalizationAt (fun e => W.functorCategory J (e : ComposableArrows (J ⥤ A) 1).hom)
      (diagramMap J loc)) :
    (diagramFunctor J loc).IsLocalization (W.functorCategory J) :=
  isLocalization_of_isLocalizationAt (W.functorCategory J) (diagramMap J loc) h _ fun _ => rfl

end CobordismGeneral.Localisation
