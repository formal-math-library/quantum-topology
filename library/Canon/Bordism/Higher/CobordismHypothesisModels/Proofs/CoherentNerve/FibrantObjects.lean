import Canon.Bordism.Higher.CobordismHypothesisModels.Proofs.Localisation.LocalisedHom
import Canon.Bordism.Higher.CobordismHypothesisModels.Proofs.Localisation.SimplicialCategory
import Canon.Bridge.Proofs.InfinityCat.PathObjectLocalization
import Canon.Lemmas.InfinityCat.CoherentInverse
import Canon.Lemmas.InfinityCat.CoherentQuasicategory
import Canon.Lemmas.InfinityCat.LeftStraighten.Deformation
import Canon.Lemmas.InfinityCat.LocalizationDeformation

/-!
# The coherent nerve of the objects with injectively fibrant values

Let `U : A ⥤ (E ⥤ SSet)` be fully faithful and Kan saturated.  The objects of `A` whose values are
injectively fibrant form a simplicial category, with the mapping spaces of their values.  It has
powers by simplices, so its coherent nerve is the localisation of its nerve at the levelwise weak
equivalences.

## Main definitions and results

* `CobordismGeneral.Models.FibrantObj U`: the simplicial category.
* `CobordismGeneral.Models.FibrantObj.isLocalizationAt_ofNerve`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits HigherCat

noncomputable section

namespace CobordismGeneral.Models

variable {A : Type (u + 1)} [Category.{u} A] {E : Type} [SmallCategory E]

/-- The power of an injectively fibrant diagram by a simplicial set is injectively fibrant. -/
theorem isInjectivelyFibrant_comp_ihom {Z : E ⥤ SSet.{u}} (hZ : Canon.IsInjectivelyFibrant Z)
    (K : SSet.{u}) : Canon.IsInjectivelyFibrant (Z ⋙ ihom K) := by
  intro A B i _ hw f
  have : HasLiftingProperty (initial.to K) (Canon.mapSpace.precomp i Z) :=
    Canon.mapSpace.rlp_precomp_of_isLevelwiseWeakEquivalence i hw hZ _
      (inferInstanceAs (Mono (initial.to K)))
  have sq : CommSq (initial.to _) (initial.to K) (Canon.mapSpace.precomp i Z)
      ((Canon.mapSpace.cotensorEquiv K).symm f) := ⟨initialIsInitial.hom_ext _ _⟩
  refine ⟨Canon.mapSpace.cotensorEquiv K sq.lift, ?_⟩
  rw [← Canon.mapSpace.cotensorEquiv_precomp, sq.fac_right, Equiv.apply_symm_apply]

/-- Injective fibrancy is invariant under isomorphisms. -/
theorem isInjectivelyFibrant_of_iso {Z Z' : E ⥤ SSet.{u}} (e : Z ≅ Z')
    (hZ : Canon.IsInjectivelyFibrant Z) : Canon.IsInjectivelyFibrant Z' := fun _ _ i hi hw f ↦ by
  obtain ⟨g, hg⟩ := hZ i hi hw (f ≫ e.inv)
  exact ⟨g ≫ e.hom, by rw [← Category.assoc, hg, Category.assoc, e.inv_hom_id, Category.comp_id]⟩

/-- The constant families are a weak equivalence to the power by a simplex. -/
theorem isWeakEquivalence_constantFamilyMaps (W : SSet.{u}) (m : ℕ) :
    IsWeakEquivalence (Canon.constantFamilyMaps (Δ[m] : SSet.{u}) W) := by
  let t : (Δ[m] : SSet.{u}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm (Fin.last m)
  let P : SSet.{u} := (ihom (Δ[m] : SSet.{u})).obj W
  let Φ : (Δ[m] : SSet.{u}) ⊗ (P ⊗ Δ[1]) ⟶ W :=
    lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ SSet.toLastVertex m) (snd _ _ ≫ fst _ _) ≫
      (ihom.ev (Δ[m] : SSet.{u})).app W
  refine (Bridge.isWeakEquivalence_iff _).1 (.of_isHomotopic (g := Canon.evalVertex t W)
    (.of_eq (Canon.constantFamilyMaps_evalVertex t W))
    (Canon.IsHomotopic.of_homotopy (MonoidalClosed.curry Φ) ?_ ?_).symm)
  · refine (MonoidalClosed.curry_natural_left _ _).symm.trans
      ((MonoidalClosed.curry_eq_iff _ _).2 (Eq.trans ?_ (MonoidalClosed.uncurry_id_eq_ev _ _).symm))
    ext c z
    exact congrArg (fun x ↦ ((ihom.ev (Δ[m] : SSet.{u})).app W).app c (x, z.2))
      (ConcreteCategory.congr_hom (NatTrans.congr_app (SSet.ι₀_toLastVertex m) c) z.1)
  · refine (MonoidalClosed.curry_natural_left _ _).symm.trans
      (Eq.trans (congrArg MonoidalClosed.curry ?_) (MonoidalClosed.curry_natural_left _ _))
    ext c z
    refine congrArg (fun x ↦ ((ihom.ev (Δ[m] : SSet.{u})).app W).app c (x, z.2))
      (SSet.stdSimplex.objEquiv.injective ?_)
    ext l : 3
    exact if_neg (t := SSet.stdSimplex.asOrderHom z.1 l) (show ¬((1 : Fin 2) = 0) by decide)

/-- The constant families, from a diagram to its power. -/
def constantFamilies (Z : E ⥤ SSet.{u}) (K : SSet.{u}) : Z ⟶ Z ⋙ ihom K where
  app j := Canon.constantFamilyMaps K (Z.obj j)
  naturality _ _ _ := (MonoidalClosed.curry_natural_left _ _).symm.trans
    ((congrArg MonoidalClosed.curry (whiskerLeft_snd _ _)).trans
      (MonoidalClosed.curry_natural_right _ _))

/-- An object of `A` whose value is injectively fibrant. -/
structure FibrantObj (U : A ⥤ E ⥤ SSet.{u}) : Type (u + 1) where
  /-- The object. -/
  obj : A
  /-- Its value is injectively fibrant. -/
  fibrant : Canon.IsInjectivelyFibrant (U.obj obj)

variable {U : A ⥤ E ⥤ SSet.{u}}

namespace FibrantObj

/-- The value of an object. -/
def space (X : FibrantObj U) : SpaceDiagram.{u} E :=
  ⟨U.obj X.obj⟩

instance : Category.{u} (FibrantObj U) where
  Hom X Y := X.obj ⟶ Y.obj
  id X := 𝟙 X.obj
  comp f g := f ≫ g

/-- The inclusion of the objects with injectively fibrant values. -/
def ι (U : A ⥤ E ⥤ SSet.{u}) : FibrantObj U ⥤ A where
  obj X := X.obj
  map f := f

/-- The power of an injectively fibrant value by a simplex is a value. -/
theorem essImage_power (hU : IsKanSaturated U) (X : FibrantObj U) (m : SimplexCategory) :
    U.essImage (U.obj X.obj ⋙ ihom (SSet.stdSimplex.obj m)) :=
  hU.closed X.obj _ (constantFamilies (U.obj X.obj) (SSet.stdSimplex.obj m))
    (fun _ ↦ isWeakEquivalence_constantFamilyMaps _ m.len)
    (isInjectivelyFibrant_comp_ihom X.fibrant _).kanComplex_obj

/-- The power of an object by a simplex. -/
def power (hU : IsKanSaturated U) (X : FibrantObj U) (m : SimplexCategory) : FibrantObj U where
  obj := (essImage_power hU X m).witness
  fibrant := isInjectivelyFibrant_of_iso (essImage_power hU X m).getIso.symm
    (isInjectivelyFibrant_comp_ihom X.fibrant (SSet.stdSimplex.obj m))

/-- The value of a power is the power of the value. -/
def powerIso (hU : IsKanSaturated U) (X : FibrantObj U) (m : SimplexCategory) :
    U.obj (power hU X m).obj ≅ U.obj X.obj ⋙ ihom (SSet.stdSimplex.obj m) :=
  (essImage_power hU X m).getIso

variable [U.Full] [U.Faithful]

instance : SimplicialCategory (FibrantObj U) where
  Hom X Y := X.space ⟶[SSet.{u}] Y.space
  id X := eId SSet.{u} X.space
  comp X Y Z := eComp SSet.{u} X.space Y.space Z.space
  id_comp X Y := e_id_comp SSet.{u} X.space Y.space
  comp_id X Y := e_comp_id SSet.{u} X.space Y.space
  assoc W X Y Z := e_assoc SSet.{u} W.space X.space Y.space Z.space
  homEquiv {X Y} := (Functor.FullyFaithful.ofFullyFaithful U).homEquiv.trans
    (eHomEquiv SSet.{u} (X := X.space) (Y := Y.space))
  homEquiv_id X :=
    (congrArg (eHomEquiv SSet.{u} (X := X.space) (Y := X.space)) (U.map_id X.obj)).trans
      (eHomEquiv_id SSet.{u} X.space)
  homEquiv_comp {X Y Z} f g :=
    (congrArg (eHomEquiv SSet.{u} (X := X.space) (Y := Z.space)) (U.map_comp f g)).trans
      (eHomEquiv_comp SSet.{u} (X := X.space) (Y := Y.space) (Z := Z.space) (U.map f) (U.map g))

/-- The mapping objects are Kan complexes. -/
instance kanComplex_sHom (X Y : FibrantObj U) : SSet.KanComplex (SimplicialCategory.sHom X Y) :=
  Canon.mapSpace.kanComplex Y.fibrant

/-- The evaluation of a power. -/
def powerEval (hU : IsKanSaturated U) (X : FibrantObj U) (m : SimplexCategory) :
    (SimplicialCategory.sHom (power hU X m) X).obj (op m) :=
  SSet.yonedaEquiv ((Canon.mapSpace.cotensorEquiv (SSet.stdSimplex.obj m)).symm
    (powerIso hU X m).hom)

/-- A map into a power, evaluated, is the simplex of maps that it is given by. -/
theorem sComp_powerEval (hU : IsKanSaturated U) {X Y : FibrantObj U} {m : SimplexCategory}
    (f : X ⟶ power hU Y m) :
    CoherentNerve.sComp (CoherentNerve.constSimplex f (op m)) (powerEval hU Y m) =
      SSet.yonedaEquiv ((Canon.mapSpace.cotensorEquiv (SSet.stdSimplex.obj m)).symm
        (U.map f ≫ (powerIso hU Y m).hom)) := by
  have h : (Canon.mapSpace.cotensorEquiv (SSet.stdSimplex.obj m)).symm
      (U.map f ≫ (powerIso hU Y m).hom) =
        (Canon.mapSpace.cotensorEquiv (SSet.stdSimplex.obj m)).symm (powerIso hU Y m).hom ≫
          Canon.mapSpace.precomp (U.map f) (U.obj Y.obj) := by
    rw [Equiv.symm_apply_eq, Canon.mapSpace.cotensorEquiv_precomp, Equiv.apply_symm_apply]
  exact (congrArg SSet.yonedaEquiv h).symm

/-- The powers by simplices. -/
def powers (hU : IsKanSaturated U) : CoherentNerve.Powers (FibrantObj U) where
  pow := power hU
  ev := powerEval hU
  bijective X Y m := by
    rw [funext (sComp_powerEval hU)]
    exact (SSet.yonedaEquiv.bijective.comp
      (Canon.mapSpace.cotensorEquiv (SSet.stdSimplex.obj m)).symm.bijective).comp
      ((powerIso hU Y m).homToEquiv.bijective.comp
        (Functor.FullyFaithful.ofFullyFaithful U).homEquiv.bijective)

/-- The diagonal of a power consists of the constant families. -/
theorem map_diag (hU : IsKanSaturated U) (X : FibrantObj U) (m : SimplexCategory) :
    U.map ((powers hU).diag X m) ≫ (powerIso hU X m).hom =
      constantFamilies (U.obj X.obj) (SSet.stdSimplex.obj m) := by
  have h : U.map ((powers hU).diag X m) ≫ (powerIso hU X m).hom =
      Canon.mapSpace.cotensorEquiv (SSet.stdSimplex.obj m)
        (SSet.yonedaEquiv.symm (CoherentNerve.constSimplex (𝟙 X) (op m))) := by
    refine (Canon.mapSpace.cotensorEquiv _).symm_apply_eq.1 (SSet.yonedaEquiv.eq_symm_apply.2 ?_)
    exact (sComp_powerEval hU ((powers hU).diag X m)).symm.trans ((powers hU).lift_ev _)
  rw [h, CoherentNerve.constSimplex_id]
  refine NatTrans.ext (funext fun j ↦ congrArg MonoidalClosed.curry (SSet.hom_ext fun l ↦ ?_))
  ext ⟨t, x⟩
  rfl

/-- The projections of a power are levelwise weak equivalences. -/
theorem diagramEquivalences_proj (hU : IsKanSaturated U) (X : FibrantObj U) (m : SimplexCategory)
    (t : Fin (m.len + 1)) : diagramEquivalences (ι U ⋙ U) ((powers hU).proj X m t) := fun j ↦ by
  have h : diagramEquivalences (ι U ⋙ U) ((powers hU).diag X m) := fun j ↦ by
    refine IsWeakEquivalence.of_comp_right (isWeakEquivalence_of_isIso
      ((powerIso hU X m).hom.app j)) ?_
    exact (congrArg IsWeakEquivalence (NatTrans.congr_app (map_diag hU X m) j)).mpr
      (isWeakEquivalence_constantFamilyMaps _ m.len)
  refine IsWeakEquivalence.of_comp_left (h j) ?_
  rw [← NatTrans.comp_app, ← CategoryTheory.Functor.map_comp, (powers hU).diag_proj,
    CategoryTheory.Functor.map_id]
  exact isWeakEquivalence_id _

/-- Maps in one component of the mapping space are joined by an edge. -/
theorem exists_edge_of_π₀_eq {X Y : FibrantObj U} (f g : X ⟶ Y)
    (h : SSet.π₀.mk (Canon.mapSpace.ofHom (U.map f)) =
      SSet.π₀.mk (Canon.mapSpace.ofHom (U.map g))) :
    ∃ e : (SimplicialCategory.sHom X Y) _⦋1⦌,
      (SimplicialCategory.sHom X Y).δ 1 e = SimplicialCategory.homEquiv' X Y f ∧
        (SimplicialCategory.sHom X Y).δ 0 e = SimplicialCategory.homEquiv' X Y g := by
  have : SSet.KanComplex (Canon.mapSpace (U.obj X.obj) (U.obj Y.obj)) := kanComplex_sHom X Y
  obtain ⟨e⟩ := Canon.nonempty_edge_of_π₀_mk_eq h
  exact ⟨e.edge, e.src_eq, e.tgt_eq⟩

/-- A levelwise weak equivalence is invertible in the coherent nerve. -/
theorem isInvertibleEdge_ofNerve {X Y : FibrantObj U} (f : X ⟶ Y)
    (hf : diagramEquivalences (ι U ⋙ U) f) :
    (SimplicialNerve (FibrantObj U)).IsInvertibleEdge
      ((CoherentNerve.ofNerve (FibrantObj U)).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) := by
  have hW : Canon.IsLevelwiseWeakEquivalence (U.map f) := fun j ↦
    (Bridge.isWeakEquivalence_iff _).2 (hf j)
  obtain ⟨g, hfg, hgf⟩ := Canon.mapSpace.exists_inverse_of_precomp _ X.fibrant
    (Canon.mapSpace.isWeakEquivalence_precomp_of_levelwise hW X.fibrant)
    (Canon.mapSpace.isWeakEquivalence_precomp_of_levelwise hW Y.fibrant)
  obtain ⟨g, rfl⟩ := U.map_surjective g
  rw [← U.map_comp, ← U.map_id] at hfg hgf
  obtain ⟨s, hs₁, hs₀⟩ := exists_edge_of_π₀_eq (X := X) (Y := X) (𝟙 _) (f ≫ g) hfg.symm
  obtain ⟨t, ht₁, ht₀⟩ := exists_edge_of_π₀_eq (X := Y) (Y := Y) (𝟙 _) (g ≫ f) hgf.symm
  obtain ⟨e, he, ⟨i⟩⟩ := CoherentNerve.exists_invStruct_of_homotopies f g s hs₁ hs₀ t ht₁ ht₀
  exact ⟨i.ofEq he⟩

/-- **Objects with injectively fibrant values localise at levelwise weak equivalences**: their
coherent nerve is the localisation of their nerve. -/
theorem isLocalizationAt_ofNerve (hU : IsKanSaturated U) :
    SSet.IsLocalizationAt (InfinityCat.nerveEdges (diagramEquivalences (ι U ⋙ U)))
      (CoherentNerve.ofNerve (FibrantObj U)) :=
  CoherentNerve.isLocalizationAt_ofNerve_of_powers (powers hU) (diagramEquivalences (ι U ⋙ U))
    (diagramEquivalences_proj hU) fun _ _ f hf ↦
      CobordismGeneral.Localisation.isInvertibleEdge_mk' (isInvertibleEdge_ofNerve f hf)

end FibrantObj

end CobordismGeneral.Models
