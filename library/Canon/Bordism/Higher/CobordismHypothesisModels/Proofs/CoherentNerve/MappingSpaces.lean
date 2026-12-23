import Canon.Bordism.Higher.CobordismHypothesisModels.Proofs.CoherentNerve.FibrantLocalisation
import Canon.Bordism.Higher.CobordismHypothesisModels.Proofs.CoherentNerve.Restriction
import Canon.Bordism.Higher.CobordismHypothesisModels.Proofs.CoherentNerve.StrictExtension
import Canon.Lemmas.InfinityCat.CoherentFamilyComposite
import Canon.Lemmas.InfinityCat.MapSpaceConjugation
import Canon.Lemmas.InfinityCat.RelativeLocalization.Comparison

/-!
# Mapping spaces of a localisation of diagrams

Let `L` be a localisation of the nerve of a category of diagrams at the levelwise weak equivalences.
It extends to the coherent nerve of the objects with injectively fibrant values, and the extension
is an equivalence.  So the mapping objects of these values are the mapping spaces of the
localisation, up to composition with invertible edges.  Restriction of diagrams corresponds to the
functor that it induces on localisations.

## Main definitions and results

* `CobordismGeneral.Models.FibrantObj.exists_extension`: the equivalence `T` that extends `L`.
* `CobordismGeneral.Models.FibrantObj.familyCls`: the class of the image of a family of maps.
* `CobordismGeneral.Models.FibrantObj.exists_mapSpace_comparison`: the comparison.
* `CobordismGeneral.Models.FibrantObj.homotopyClass_comp_eq_of_triangle`: its naturality.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
  SimplicialCategory InfinityCat CoherentNerve FurtherTheory.AnimatedEquivalence HigherCat

noncomputable section

namespace FurtherTheory.AnimatedEquivalence

/-- The action of a fully faithful functor on mapping spaces is a weak equivalence. -/
theorem isWeakEquivalence_push_of_isFullyFaithful {X Y : SSet.{u}} {p : X ⟶ Y}
    (hp : ∀ a b : X _⦋0⦌, IsHomotopyEquivalence (mapSpaceMap p a b)) {a b : X _⦋0⦌}
    {a' b' : Y _⦋0⦌} (ha : p.app _ a = a')
    (hb : p.app _ b = b') : HigherCat.IsWeakEquivalence (push p ha hb) := by
  subst ha hb
  have h : push p rfl rfl = mapSpaceMap p a b := MapSpace.hom_ext_family (by
    rw [← Category.id_comp (push p rfl rfl), family_push, MapSpace.family_id]
    exact (whiskerRight_mapSpaceMap_comp_eval p a b).symm)
  rw [h]
  exact IsHomotopyEquivalence.isWeakEquivalence (hp a b)

end FurtherTheory.AnimatedEquivalence

namespace CobordismGeneral.Localisation

variable {X L E K : SSet.{u}} [SSet.Quasicategory L] [SSet.Quasicategory E] {S : X _⦋1⦌ → Prop}
  {i : X ⟶ L} [Mono i]

/-- Two extensions along a localisation that is a monomorphism agree on the classes of families of
edges between values of it. -/
theorem cls_comp_eq_of_comp_eq (hi : IsLocalizationAt S i) {P Q : L ⟶ E} (h : i ≫ P = i ≫ Q)
    (a : K ⊗ Δ[1] ⟶ L) {k₀ k₁ : K ⟶ X} (a₀ : ι₀ ≫ a = k₀ ≫ i) (a₁ : ι₁ ≫ a = k₁ ≫ i)
    {f g : K ⟶ E} (p₀ : ι₀ ≫ a ≫ P = f) (p₁ : ι₁ ≫ a ≫ P = g) (q₀ : ι₀ ≫ a ≫ Q = f)
    (q₁ : ι₁ ≫ a ≫ Q = g) : MapEdge.cls (a ≫ P) p₀ p₁ = MapEdge.cls (a ≫ Q) q₀ q₁ := by
  obtain ⟨H, hH⟩ := exists_homotopy_of_comp_eq hi h
  have e (k : K ⟶ X) {b : K ⟶ L} (hb : b = k ≫ i) {c : K ⟶ E} (hc : b ≫ P = c) :
      (b ▷ Δ[1]) ≫ H.h = fst K Δ[1] ≫ c := by
    rw [hb, comp_whiskerRight_assoc, hH, whiskerRight_fst_assoc, ← hc, hb, Category.assoc]
  have sq := MapEdge.cls_square ((a ▷ Δ[1]) ≫ H.h) (a ≫ P) (fst K Δ[1] ≫ g) (fst K Δ[1] ≫ f)
    (a ≫ Q) p₀ p₁ (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _) (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _) q₀ q₁
    (by rw [ι₀_comp_assoc, H.h₀])
    (by rw [← comp_whiskerRight_assoc, e k₁ a₁ ((Category.assoc _ _ _).trans p₁)])
    (by rw [← comp_whiskerRight_assoc, e k₀ a₀ ((Category.assoc _ _ _).trans p₀)])
    (by rw [ι₁_comp_assoc, H.h₁])
  rwa [MapEdge.cls_fst, MapEdge.cls_fst, Category.comp_id, Category.id_comp] at sq

/-- A map between two localisations at one class, under their source, is an equivalence. -/
theorem isEquivalence_of_comp_eq {E : SSet.{u}} [SSet.Quasicategory E] {i : X ⟶ L} {j : X ⟶ E}
    (hi : IsLocalizationAt S i) (hj : IsLocalizationAt S j) {T : L ⟶ E} (h : i ≫ T = j) :
    InfinityCat.IsEquivalence T := by
  obtain ⟨T', hT', hij⟩ := exists_isEquivalence_of_isLocalizationAt hi hj
  exact hT'.of_areNaturallyEquivalent (areNaturallyEquivalent_of_natEquiv
    (natEquiv_of_comp hi inferInstance (h ▸ hij)))

end CobordismGeneral.Localisation

namespace CobordismGeneral.Models.FibrantObj

variable {A : Type (u + 1)} [Category.{u} A] {E : Type} [SmallCategory E]
  {U : A ⥤ E ⥤ SSet.{u}} [U.Full] [U.Faithful] {C : SSet.{u + 1}}
  {L : nerve A ⟶ C} {T : SimplicialNerve (FibrantObj U) ⟶ C}

/-- The vertex of an object under a map out of a nerve. -/
abbrev imageVertex (L : nerve A ⟶ C) (a : A) : C _⦋0⦌ :=
  L.app _ (nerveEquiv.symm a)

omit [U.Full] [U.Faithful] in
/-- A square of maps out of nerves sends vertices of objects to such. -/
theorem app_imageVertex {A' : Type (u + 1)} [Category.{u} A'] {C' : SSet.{u + 1}}
    {L' : nerve A' ⟶ C'} {R : A ⥤ A'} {h : C ⟶ C'} (hh : L ≫ h = nerveMap R ≫ L') (a : A) :
    h.app _ (imageVertex L a) = imageVertex L' (R.obj a) :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app hh (op ⦋0⦌)) (nerveEquiv.symm a)).trans
    (congrArg (L'.app (op ⦋0⦌)) (ComposableArrows.ext₀ (G := nerveEquiv.symm (R.obj a)) rfl))

omit [U.Full] [U.Faithful] in
/-- A square of maps out of nerves sends images of morphisms to such. -/
theorem app_map_edgeMk {A' : Type (u + 1)} [Category.{u} A'] {C' : SSet.{u + 1}}
    {L' : nerve A' ⟶ C'} {R : A ⥤ A'} {h : C ⟶ C'} (hh : L ≫ h = nerveMap R ≫ L') {a b : A}
    (f : a ⟶ b) : h.app _ ((nerve.edgeMk f).map L).edge = ((nerve.edgeMk (R.map f)).map L').edge :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app hh (op ⦋1⦌)) (ComposableArrows.mk₁ f)).trans
    (congrArg (L'.app (op ⦋1⦌)) (ComposableArrows.ext₁ (G := ComposableArrows.mk₁ (R.map f)) rfl rfl
      ((Category.id_comp _).trans (Category.comp_id _)).symm))

omit [U.Full] [U.Faithful] in
/-- A localisation sends the maps of its class to invertible edges. -/
theorem isInvertibleEdge_map_edgeMk [SSet.Quasicategory C] {W : MorphismProperty A}
    (hL : SSet.IsLocalizationAt (nerveEdges W) L) {a b : A} {f : a ⟶ b} (hf : W f) :
    InfinityCat.IsInvertibleEdge ((nerve.edgeMk f).map L) :=
  (isInvertibleEdge_iff_edge _).2 (hL.1 (ComposableArrows.mk₁ f) hf)

instance : Mono (ofNerve (FibrantObj U)) := by
  rw [NatTrans.mono_iff_mono_app]
  exact fun d => (mono_iff_injective _).2 (ofNerve_app_injective _ _)

/-- A localisation at the levelwise weak equivalences extends to an equivalence out of the coherent
nerve of the objects with injectively fibrant values. -/
theorem exists_extension [SSet.Quasicategory C] (hU : IsKanSaturated U)
    (hL : SSet.IsLocalizationAt (InfinityCat.nerveEdges (diagramEquivalences U)) L) :
    ∃ T : SimplicialNerve (FibrantObj U) ⟶ C,
      ofNerve (FibrantObj U) ≫ T = nerveMap (ι U) ≫ L ∧ InfinityCat.IsEquivalence T := by
  have := CoherentNerve.quasicategory_simplicialNerve (C := FibrantObj U)
  have hι := isLocalizationAt_ι_comp hU hL
  obtain ⟨T, hT⟩ := Localisation.exists_strict_extension (isLocalizationAt_ofNerve hU) _ hι.1
  exact ⟨T, hT, Localisation.isEquivalence_of_comp_eq (isLocalizationAt_ofNerve hU) hι hT⟩

section Families

variable (hT : ofNerve (FibrantObj U) ≫ T = nerveMap (ι U) ≫ L)

include hT in
/-- The extension sends an object to its vertex. -/
theorem app_vertexOf (X : FibrantObj U) : T.app _ (vertexOf X) = imageVertex L X.obj :=
  app_imageVertex hT X

variable {X Y : FibrantObj U} {K : SSet.{u + 1}} (e : K ⟶ liftedHom X Y)

include hT in
/-- The image of a family of maps starts at the vertex of the source. -/
theorem ι₀_bottomFamily_comp :
    ι₀ ≫ bottomFamily e ≫ T = SSet.const (imageVertex L X.obj) := by
  rw [← Category.assoc, ι₀_bottomFamily, const_comp, app_vertexOf hT]

include hT in
/-- The image of a family of maps ends at the vertex of the target. -/
theorem ι₁_bottomFamily_comp :
    ι₁ ≫ bottomFamily e ≫ T = SSet.const (imageVertex L Y.obj) := by
  rw [← Category.assoc, ι₁_bottomFamily, const_comp, app_vertexOf hT]

/-- The class of the image of a family of maps. -/
def familyCls : MapEdge.mapObj (SSet.const (imageVertex L X.obj) : K ⟶ C) ⟶
    MapEdge.mapObj (SSet.const (imageVertex L Y.obj)) :=
  MapEdge.cls (bottomFamily e ≫ T) (ι₀_bottomFamily_comp hT e) (ι₁_bottomFamily_comp hT e)

/-- The class of the family of a single map is that of its image. -/
theorem familyCls_const (f : X ⟶ Y) :
    familyCls hT (SSet.const ⟨homEquiv' X Y f⟩ : K ⟶ liftedHom X Y) =
      constCls K ((nerve.edgeMk ((ι U).map f)).map L) := by
  refine MapEdge.cls_congr ?_
  rw [bottomFamily_const, constEdge, Category.assoc]
  refine congrArg (snd K Δ[1] ≫ ·) (SSet.yonedaEquiv.injective ?_)
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact app_map_edgeMk hT f

/-- The image of a map followed by a family is the family of composites. -/
theorem constCls_comp_familyCls [SSet.Quasicategory C] {W : FibrantObj U} (f : W ⟶ X) :
    constCls K ((nerve.edgeMk ((ι U).map f)).map L) ≫ familyCls hT e =
      familyCls hT (e ≫ SSet.uliftFunctor.{u + 1, u}.map (sPrecomp f Y)) := by
  have hv (Z : FibrantObj U) := (const_comp (X := K) (vertexOf Z) T).trans
    (congrArg SSet.const (app_vertexOf hT Z))
  have key := congrArg (MapEdge.postcompHom T (hv W) (hv Y)) (constCls_comp_cls_bottomFamily f e)
  rw [MapEdge.postcompHom_comp T (hv W) (hv X), MapEdge.postcompHom_cls,
    MapEdge.postcompHom_cls] at key
  refine Eq.trans (congrArg (· ≫ _) ?_) key
  refine (familyCls_const hT f).symm.trans (Eq.symm ?_)
  refine (MapEdge.postcompHom_cls T (hv W) (hv X) _ _ _).trans (MapEdge.cls_congr ?_)
  rw [bottomFamily_const, constEdge]

/-- The mapping objects of injectively fibrant values are the mapping spaces of the localisation, up
to composition with invertible edges. -/
theorem exists_mapSpace_comparison [SSet.Quasicategory C] (hTe : InfinityCat.IsEquivalence T)
    (X Y : FibrantObj U) {x y : C _⦋0⦌} {α : Edge x (imageVertex L X.obj)}
    {β : Edge (imageVertex L Y.obj) y} (hα : InfinityCat.IsInvertibleEdge α)
    (hβ : InfinityCat.IsInvertibleEdge β) :
    ∃ c : liftedHom X Y ⟶ C.mapSpace x y, HigherCat.IsWeakEquivalence c ∧
      ∀ (K : SSet.{u + 1}) (e : K ⟶ liftedHom X Y),
        MapSpace.cls (e ≫ c) = constCls K α ≫ familyCls hT e ≫ constCls K β := by
  obtain ⟨κ, hκ⟩ := MapSpace.exists_conjugation α β
  have := hTe.1
  let p : SSet.mapSpace (SimplicialNerve (FibrantObj U)) (vertexOf X) (vertexOf Y) ⟶
    SSet.mapSpace C _ _ := push T (app_vertexOf hT X) (app_vertexOf hT Y)
  have hp : HigherCat.IsWeakEquivalence p :=
    isWeakEquivalence_push_of_isFullyFaithful (p := T)
      (isFullyFaithful_iff.1 hTe.isFullyFaithful_mapSpace) (app_vertexOf hT X) (app_vertexOf hT Y)
  refine ⟨mappingUnit X Y ≫ p ≫ κ, (isWeakEquivalence_mappingUnit X Y).comp (hp.comp
    (IsHomotopyEquivalence.isWeakEquivalence
      (MapSpace.isHomotopyEquivalence_of_conjugation hα hβ hκ))), fun K e => ?_⟩
  rw [← Category.assoc (mappingUnit X Y), ← Category.assoc e, hκ]
  refine congrArg (fun m => constCls K α ≫ m ≫ constCls K β) (MapEdge.cls_congr ?_)
  rw [← Category.assoc, family_push, family_mappingUnit]

/-- The comparison sends a map to a composite of its image with the chosen edge. -/
theorem nonempty_compStruct_edge [SSet.Quasicategory C] {y : C _⦋0⦌}
    {β : Edge (imageVertex L Y.obj) y} {c : liftedHom X Y ⟶ C.mapSpace (imageVertex L X.obj) y}
    (hc : ∀ (K : SSet.{u + 1}) (e : K ⟶ liftedHom X Y),
      MapSpace.cls (e ≫ c) = familyCls hT e ≫ constCls K β) (f : X ⟶ Y) :
    Nonempty (Edge.CompStruct ((nerve.edgeMk ((ι U).map f)).map L) β
      (SSet.mapSpace.edge (SSet.yonedaEquiv.symm (c.app (op ⦋0⦌) ⟨homEquiv' X Y f⟩)))) := by
  let e : (Δ[0] : SSet.{u + 1}) ⟶ liftedHom X Y := SSet.const ⟨homEquiv' X Y f⟩
  have he : SSet.yonedaEquiv.symm (c.app (op ⦋0⦌) ⟨homEquiv' X Y f⟩) = e ≫ c :=
    (SSet.yonedaEquiv_symm_zero _).trans (const_comp _ c).symm
  exact MapSpace.nonempty_compStruct_of_constCls_eq
    ((congrArg (· ≫ constCls Δ[0] β) (familyCls_const hT f).symm).trans ((hc _ e).symm.trans
      ((MapSpace.cls_eq_constCls_edge (e ≫ c)).trans
        (congrArg (fun g => constCls Δ[0] (SSet.mapSpace.edge g)) he.symm))))

end Families

section Square

variable {A' : Type (u + 1)} [Category.{u} A'] {E' : Type} [SmallCategory E']
  {U' : A' ⥤ E' ⥤ SSet.{u}} [U'.Full] [U'.Faithful] {C' : SSet.{u + 1}}
  {L' : nerve A' ⟶ C'} {T' : SimplicialNerve (FibrantObj U') ⟶ C'}
  (G : EnrichedFunctor SSet.{u} (FibrantObj U) (FibrantObj U')) {R : A ⥤ A'}
  (hG : underlying G ⋙ ι U' = ι U ⋙ R) {h : C ⟶ C'} (hh : L ≫ h = nerveMap R ≫ L')
  (hT : ofNerve (FibrantObj U) ≫ T = nerveMap (ι U) ≫ L)
  (hT' : ofNerve (FibrantObj U') ≫ T' = nerveMap (ι U') ≫ L')

include hG hh

/-- The functor sends the vertex of an object to that of its value. -/
theorem app_imageVertex_obj (Z : FibrantObj U) :
    h.app _ (imageVertex L Z.obj) = imageVertex L' (G.obj Z).obj :=
  (app_imageVertex hh Z.obj).trans
    (congrArg (imageVertex L') (Functor.congr_obj hG Z).symm)

/-- The functor sends constant maps at vertices of objects to such. -/
theorem const_imageVertex_comp {K : SSet.{u + 1}} (Z : FibrantObj U) :
    (SSet.const (imageVertex L Z.obj) : K ⟶ C) ≫ h = SSet.const (imageVertex L' (G.obj Z).obj) :=
  (const_comp _ h).trans (congrArg SSet.const (app_imageVertex_obj G hG hh Z))

include hT hT'

/-- The two maps out of the coherent nerve agree on the nerve. -/
theorem ofNerve_comp_square :
    ofNerve (FibrantObj U) ≫ T ≫ h = ofNerve (FibrantObj U) ≫ mapOfEnriched G ≫ T' := by
  rw [← Category.assoc, hT, Category.assoc, hh, ← Category.assoc (ofNerve _),
    ofNerve_comp_mapOfEnriched, Category.assoc, hT', ← Category.assoc, ← Category.assoc]
  exact congrArg (fun F => nerveMap F ≫ L') hG.symm

variable [SSet.Quasicategory C']

/-- The functor sends the image of a family of maps to that of its values. -/
theorem postcompHom_familyCls (hU : IsKanSaturated U) {X Y : FibrantObj U} {K : SSet.{u + 1}}
    (e : K ⟶ liftedHom X Y) :
    MapEdge.postcompHom h (const_imageVertex_comp G hG hh X)
        (const_imageVertex_comp G hG hh Y) (familyCls hT e) =
      familyCls hT' (e ≫ SSet.uliftFunctor.{u + 1, u}.map (G.map X Y)) := by
  have hb : bottomFamily e ≫ mapOfEnriched G =
      bottomFamily (e ≫ SSet.uliftFunctor.{u + 1, u}.map (G.map X Y)) :=
    BottomAction.nerveMap_comp_mapOfEnriched G _ _ _
  have := CoherentNerve.quasicategory_simplicialNerve (C := FibrantObj U)
  refine (MapEdge.postcompHom_cls h (const_imageVertex_comp G hG hh X)
    (const_imageVertex_comp G hG hh Y) _ _ _).trans ?_
  refine (MapEdge.cls_congr (Category.assoc _ _ _)).trans ((Localisation.cls_comp_eq_of_comp_eq
    (isLocalizationAt_ofNerve hU) (ofNerve_comp_square G hG hh hT hT') (bottomFamily e)
    (k₀ := SSet.const (nerveEquiv.symm X)) (k₁ := SSet.const (nerveEquiv.symm Y))
    ((ι₀_bottomFamily e).trans (const_comp _ _).symm)
    ((ι₁_bottomFamily e).trans (const_comp _ _).symm) ?_ ?_ ?_ ?_).trans
      (MapEdge.cls_congr ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ T') hb))))
  · rw [← Category.assoc (bottomFamily e), ← Category.assoc, ι₀_bottomFamily_comp hT,
      const_imageVertex_comp G hG hh]
  · rw [← Category.assoc (bottomFamily e), ← Category.assoc, ι₁_bottomFamily_comp hT,
      const_imageVertex_comp G hG hh]
  · rw [← Category.assoc (bottomFamily e), hb, ι₀_bottomFamily_comp hT']
  · rw [← Category.assoc (bottomFamily e), hb, ι₁_bottomFamily_comp hT']

variable [SSet.Quasicategory C] {X Y : FibrantObj U} {x y : C _⦋0⦌}
  {α : Edge x (imageVertex L X.obj)} {β : Edge (imageVertex L Y.obj) y}
  {c : liftedHom X Y ⟶ C.mapSpace x y}

/-- A map of mapping spaces given by triangles whose first sides compose with the image of `α` to
the image of a map `f` corresponds to restriction of diagrams followed by precomposition
with `f`. -/
theorem homotopyClass_comp_eq_of_triangle (hU : IsKanSaturated U)
    (hc : ∀ (K : SSet.{u + 1}) (e : K ⟶ liftedHom X Y),
      MapSpace.cls (e ≫ c) = constCls K α ≫ familyCls hT e ≫ constCls K β)
    {W : FibrantObj U'} (f : W ⟶ G.obj X) {y' : C' _⦋0⦌}
    {β' : Edge (imageVertex L' (G.obj Y).obj) y'}
    {c' : liftedHom W (G.obj Y) ⟶ C'.mapSpace (imageVertex L' W.obj) y'}
    (hc' : ∀ (K : SSet.{u + 1}) (e : K ⟶ liftedHom W (G.obj Y)),
      MapSpace.cls (e ≫ c') = familyCls hT' e ≫ constCls K β')
    {x₁ : C' _⦋0⦌} (hx : h.app _ x = x₁) (hy : h.app _ y = y') (hβ : h.app _ β.edge = β'.edge)
    {e₀ : Edge (imageVertex L' W.obj) x₁} {α₁ : Edge x₁ (imageVertex L' (G.obj X).obj)}
    (hα : h.app _ α.edge = α₁.edge)
    (hf : Edge.CompStruct e₀ α₁ ((nerve.edgeMk ((ι U').map f)).map L'))
    (φ : C.mapSpace x y ⟶ C'.mapSpace (imageVertex L' W.obj) y')
    (s : Δ[2] ⊗ C.mapSpace x y ⟶ C')
    (h₂ : SSet.stdSimplex.δ 2 ▷ _ ≫ s = fst _ _ ≫ SSet.yonedaEquiv.symm e₀.edge)
    (h₀ : SSet.stdSimplex.δ 0 ▷ _ ≫ s = SSet.mapSpace.arrows (𝟙 _) ≫ h)
    (h₁ : SSet.stdSimplex.δ 1 ▷ _ ≫ s = SSet.mapSpace.arrows φ) :
    HomotopyClass.mk (c ≫ φ) = HomotopyClass.mk
      (SSet.uliftFunctor.{u + 1, u}.map (G.map X Y ≫ sPrecomp f (G.obj Y)) ≫ c') := by
  let K := liftedHom X Y
  let g : K ⟶ liftedHom (G.obj X) (G.obj Y) := SSet.uliftFunctor.{u + 1, u}.map (G.map X Y)
  have hX := const_imageVertex_comp G hG hh (K := K) X
  have hY := const_imageVertex_comp G hG hh (K := K) Y
  have hcls : MapSpace.cls c = constCls K α ≫ familyCls hT (𝟙 K) ≫ constCls K β := by
    rw [← hc, Category.id_comp]
  have hmid : MapEdge.postcompHom h ((const_comp x h).trans (congrArg SSet.const hx))
      ((const_comp y h).trans (congrArg SSet.const hy)) (MapSpace.cls c) =
        constCls K α₁ ≫ familyCls hT' g ≫ constCls K β' := by
    refine (congrArg (MapEdge.postcompHom h _ _) hcls).trans ?_
    refine (MapEdge.postcompHom_comp h _ hX _ _ _).trans (congrArg₂ (· ≫ ·)
      (MapEdge.postcompHom_constCls h hx (app_imageVertex_obj G hG hh X) α α₁ hα)
      ((MapEdge.postcompHom_comp h hX hY _ _ _).trans (congrArg₂ (· ≫ ·) ?_
        (MapEdge.postcompHom_constCls h (app_imageVertex_obj G hG hh Y) hy β β' hβ))))
    refine (postcompHom_familyCls G hG hh hT hT' hU (𝟙 K)).trans ?_
    rw [Category.id_comp]
  obtain ⟨H⟩ := (MapSpace.nonempty_homotopy_iff _ _).2 <|
    ((MapSpace.cls_comp_of_triangle h hx hy e₀ φ s h₂ h₀ h₁ c).trans (congrArg (constCls K e₀ ≫ ·)
      ((MapEdge.postcompHom_cls h _ _ _ _ _).symm.trans hmid))).trans <|
    (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ familyCls hT' g ≫ constCls K β')
      (constCls_comp hf)).trans <|
    (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ constCls K β')
      (constCls_comp_familyCls hT' g f)).trans (hc' K _).symm
  rw [CategoryTheory.Functor.map_comp]
  exact HomotopyClass.mk_eq_of_homotopy H

end Square

end CobordismGeneral.Models.FibrantObj
