import Canon.Bridge.Proofs.HigherCat.CoherentMapping.Properties
import Canon.Lemmas.HigherCat.LoopingPath
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Invariance
import Mathlib.CategoryTheory.Localization.Predicate

/-!
# Morphisms between diagrams of Kan complexes in the localisation

Let `U : A ⥤ (J ⥤ SSet)` be a fully faithful functor whose values are diagrams of Kan complexes,
such that every diagram of Kan complexes that receives a levelwise weak equivalence from a value
of `U` is a value of `U` up to isomorphism. In the localisation of `A` at the maps that `U` sends
to levelwise weak equivalences, the morphisms from `a` to `b` are the path components of the
space of homotopy coherent natural transformations from `U a` to `U b`.

The components of the mapping space into the cobar construction of `U b` form a presheaf on the
localisation with a distinguished element at `b`, hence receive the morphisms to `b`; the inverse
map writes a map into the cobar construction as a morphism of `A` followed by the inverse of the
constant families, and is well defined because homotopic maps differ by the ends of a space of
paths.

## Main results

* `CobordismGeneral.Models.homEquivCoherent`: the bijection.
* `CobordismGeneral.Models.homEquivCoherent_map`, `homEquivCoherent_map_comp`,
  `homEquivCoherent_comp_map`: it carries a map to its natural transformation and composition
  with a map to precomposition and postcomposition.
-/

universe v u w

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat

namespace CobordismGeneral.Models

variable {A : Type u} [Category.{v} A] {J : Type} [SmallCategory J] (U : A ⥤ J ⥤ SSet.{w})

/-- The maps that a functor to diagrams sends to levelwise weak homotopy equivalences. -/
def diagramEquivalences : MorphismProperty A :=
  fun _ _ f ↦ ∀ j, IsWeakEquivalence ((U.map f).app j)

/-- A functor to diagrams of simplicial sets is *Kan saturated* when its values are diagrams of
Kan complexes and every diagram of Kan complexes receiving a levelwise weak equivalence from a
value is isomorphic to a value. -/
structure IsKanSaturated : Prop where
  /-- The values are diagrams of Kan complexes. -/
  kan : ∀ a j, SSet.KanComplex ((U.obj a).obj j)
  /-- The values are closed under levelwise weak equivalences to diagrams of Kan complexes. -/
  closed : ∀ (a : A) (Z : J ⥤ SSet.{w}) (f : U.obj a ⟶ Z),
    (∀ j, IsWeakEquivalence (f.app j)) → (∀ j, SSet.KanComplex (Z.obj j)) → U.essImage Z

variable {U}

/-- The cobar construction of a value is a diagram of Kan complexes. -/
theorem IsKanSaturated.kanComplex_replacement (hU : IsKanSaturated U) (b : A) (j : J) :
    SSet.KanComplex ((Canon.InjectiveReplacement.obj (U.obj b)).obj j) :=
  (Canon.InjectiveReplacement.isInjectivelyFibrant (hU.kan b)).kanComplex_obj j

/-- The constant families are levelwise weak equivalences. -/
theorem isWeakEquivalence_unit (Y : J ⥤ SSet.{w}) (j : J) :
    IsWeakEquivalence ((Canon.InjectiveReplacement.unit Y).app j) :=
  (Bridge.isWeakEquivalence_iff _).1
    (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit Y j)

/-- The components of the mapping spaces into a fixed diagram, as a functor on `A`. -/
abbrev componentFunctor (U : A ⥤ J ⥤ SSet.{w}) (Z : J ⥤ SSet.{w}) : A ⥤ (Type w)ᵒᵖ :=
  U ⋙ (Canon.mapSpace.functor Z ⋙ SSet.π₀Functor).rightOp

/-- Precomposition with a levelwise weak equivalence is a bijection of components. -/
theorem componentFunctor_inverts (hU : IsKanSaturated U) (b : A) :
    (diagramEquivalences U).IsInvertedBy
      (componentFunctor U (Canon.InjectiveReplacement.obj (U.obj b))) := fun a a' f hf ↦ by
  have h : IsIso (SSet.π₀Functor.map (Canon.mapSpace.precomp (U.map f)
      (Canon.InjectiveReplacement.obj (U.obj b)))) :=
    (isIso_iff_bijective _).2
      ((Canon.mapSpace.isWeakEquivalence_precomp_of_levelwise
        (fun j ↦ (Bridge.isWeakEquivalence_iff _).2 (hf j))
        (Canon.InjectiveReplacement.isInjectivelyFibrant (hU.kan b))).bijective_mapπ₀)
  exact @isIso_op _ _ _ _ _ h

/-- The components of the mapping spaces into the cobar construction of `U b`, as a functor on
the localisation. -/
noncomputable def componentPresheaf (hU : IsKanSaturated U) (b : A) :
    (diagramEquivalences U).Localization ⥤ (Type w)ᵒᵖ :=
  Localization.Construction.lift _ (componentFunctor_inverts hU b)

/-- On the maps of `A` the presheaf of components is given by precomposition. -/
theorem componentPresheaf_map (hU : IsKanSaturated U) {a a' : A} (b : A) (f : a ⟶ a') :
    (componentPresheaf hU b).map ((diagramEquivalences U).Q.map f) =
      (componentFunctor U (Canon.InjectiveReplacement.obj (U.obj b))).map f := by
  have h := Functor.congr_hom (Localization.Construction.fac
    (componentFunctor U (Canon.InjectiveReplacement.obj (U.obj b)))
    (componentFunctor_inverts hU b)) f
  exact h.trans ((Category.id_comp _).trans (Category.comp_id _))

/-- The presheaf of components turns composites into composites. -/
theorem componentPresheaf_map_comp (hU : IsKanSaturated U) (b : A)
    {X Y Z : (diagramEquivalences U).Localization} (n : X ⟶ Y) (n' : Y ⟶ Z)
    (x : ((componentPresheaf hU b).obj Z).unop) :
    ((componentPresheaf hU b).map (n ≫ n')).unop x =
      ((componentPresheaf hU b).map n).unop (((componentPresheaf hU b).map n').unop x) := by
  rw [Functor.map_comp, unop_comp]
  rfl

/-- The presheaf of components sends inverse morphisms to inverse maps. -/
theorem componentPresheaf_map_inv_hom (hU : IsKanSaturated U) (b : A)
    {X Y : (diagramEquivalences U).Localization} (e : X ≅ Y)
    (x : ((componentPresheaf hU b).obj Y).unop) :
    ((componentPresheaf hU b).map e.inv).unop (((componentPresheaf hU b).map e.hom).unop x) =
      x := by
  rw [← componentPresheaf_map_comp, e.inv_hom_id, CategoryTheory.Functor.map_id, unop_id]
  rfl

/-- The component of the mapping space into the cobar construction that a morphism of the
localisation gives. -/
noncomputable def toComponent (hU : IsKanSaturated U) {a b : A}
    (m : (diagramEquivalences U).Q.obj a ⟶ (diagramEquivalences U).Q.obj b) :
    SSet.π₀ (Canon.mapSpace (U.obj a) (Canon.InjectiveReplacement.obj (U.obj b))) :=
  ((componentPresheaf hU b).map m).unop
    (SSet.π₀.mk (Canon.mapSpace.ofHom (Canon.InjectiveReplacement.unit (U.obj b))))

/-- Every diagram of Kan complexes that receives a levelwise weak equivalence from a value is
the target of an isomorphism from a value. -/
theorem IsKanSaturated.exists_iso (hU : IsKanSaturated U) (b : A) :
    ∃ b', Nonempty (U.obj b' ≅ Canon.InjectiveReplacement.obj (U.obj b)) :=
  hU.closed b _ _ (isWeakEquivalence_unit (U.obj b)) (hU.kanComplex_replacement b)

/-- An object of `A` whose value is the cobar construction of `U b`. -/
noncomputable def replacement (hU : IsKanSaturated U) (b : A) : A :=
  (hU.exists_iso b).choose

/-- The identification of the value at the replacement with the cobar construction. -/
noncomputable def replacementIso (hU : IsKanSaturated U) (b : A) :
    U.obj (replacement hU b) ≅ Canon.InjectiveReplacement.obj (U.obj b) :=
  (hU.exists_iso b).choose_spec.some

variable [U.Full] [U.Faithful]

/-- The morphism of `A` of the constant families. -/
noncomputable def toReplacement (hU : IsKanSaturated U) (b : A) : b ⟶ replacement hU b :=
  U.preimage (Canon.InjectiveReplacement.unit (U.obj b) ≫ (replacementIso hU b).inv)

omit [U.Faithful] in
/-- The morphism of the constant families is a weak equivalence. -/
theorem toReplacement_mem (hU : IsKanSaturated U) (b : A) :
    diagramEquivalences U (toReplacement hU b) := fun j ↦ by
  rw [toReplacement, U.map_preimage]
  exact (isWeakEquivalence_unit (U.obj b) j).comp
    (isWeakEquivalence_of_isIso ((replacementIso hU b).inv.app j))

/-- The morphism of the localisation given by a map into the cobar construction. -/
noncomputable def ofMap (hU : IsKanSaturated U) {a b : A}
    (f : U.obj a ⟶ Canon.InjectiveReplacement.obj (U.obj b)) :
    (diagramEquivalences U).Q.obj a ⟶ (diagramEquivalences U).Q.obj b :=
  (diagramEquivalences U).Q.map (U.preimage (f ≫ (replacementIso hU b).inv)) ≫
    (Localization.Construction.wIso (toReplacement hU b) (toReplacement_mem hU b)).inv

/-- Homotopic maps into the cobar construction give one morphism of the localisation. -/
theorem ofMap_eq_of_π₀_eq (hU : IsKanSaturated U) {a b : A}
    {f g : U.obj a ⟶ Canon.InjectiveReplacement.obj (U.obj b)}
    (h : SSet.π₀.mk (Canon.mapSpace.ofHom f) = SSet.π₀.mk (Canon.mapSpace.ofHom g)) :
    ofMap hU f = ofMap hU g := by
  obtain ⟨H, h₀, h₁⟩ := Canon.mapSpace.exists_homotopy_of_π₀_eq
    (Canon.InjectiveReplacement.isInjectivelyFibrant (hU.kan b)) h
  let Z := Canon.InjectiveReplacement.obj (U.obj b)
  let P : J ⥤ SSet.{w} := Z ⋙ ihom Δ[1]
  let c : Z ⟶ P :=
    { app := fun j ↦ pathSpace.const (Z.obj j)
      naturality := fun _ _ φ ↦ (pathSpace.const_map (Z.map φ)).symm }
  let ev : Fin 2 → (P ⟶ Z) := fun i ↦
    { app := fun j ↦ pathSpace.ev (Z.obj j) i
      naturality := fun _ _ φ ↦ pathSpace.map_ev (Z.map φ) i }
  have hc : ∀ i, c ≫ ev i = 𝟙 Z := fun i ↦
    NatTrans.ext (funext fun j ↦ pathSpace.const_ev (Z.obj j) i)
  obtain ⟨p, ⟨e⟩⟩ := hU.closed b P (Canon.InjectiveReplacement.unit (U.obj b) ≫ c)
    (fun j ↦ (isWeakEquivalence_unit (U.obj b) j).comp (isWeakEquivalence_pathSpace_const _))
    (fun j ↦ by
      have := hU.kanComplex_replacement b j
      exact kanComplex_pathSpace _)
  let path : U.obj a ⟶ P :=
    { app := fun j ↦ MonoidalClosed.curry ((β_ _ _).hom ≫ H.app j)
      naturality := fun j k φ ↦ by
        refine Eq.trans (MonoidalClosed.curry_natural_left _ _).symm
          (Eq.trans ?_ (MonoidalClosed.curry_natural_right _ _))
        rw [BraidedCategory.braiding_naturality_right_assoc, Category.assoc]
        exact congrArg (fun t ↦ MonoidalClosed.curry ((β_ _ _).hom ≫ t)) (H.naturality φ) }
  have hpath : ∀ (i : Fin 2) (j : J), pathSpace.incl ((U.obj a).obj j) i ≫
      (β_ _ _).hom ≫ H.app j =
        CartesianMonoidalCategory.lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫
          H.app j := fun i j ↦ by
    rw [← Category.assoc]
    refine congrArg (· ≫ H.app j) ?_
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [pathSpace.incl]
  have hf : path ≫ ev 0 = f := NatTrans.ext (funext fun j ↦ by
    refine (pathSpace.comp_ev _ _).trans ?_
    rw [MonoidalClosed.uncurry_curry, hpath, ← h₀ j]
    refine congrArg (· ≫ H.app j) ?_
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp)
  have hg : path ≫ ev 1 = g := NatTrans.ext (funext fun j ↦ by
    refine (pathSpace.comp_ev _ _).trans ?_
    rw [MonoidalClosed.uncurry_curry, hpath, ← h₁ j]
    refine congrArg (· ≫ H.app j) ?_
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp)
  -- the ends of the space of paths are one morphism of the localisation
  let c' : replacement hU b ⟶ p := U.preimage ((replacementIso hU b).hom ≫ c ≫ e.inv)
  let ev' : Fin 2 → (p ⟶ replacement hU b) := fun i ↦
    U.preimage (e.hom ≫ ev i ≫ (replacementIso hU b).inv)
  have hcev : ∀ i, c' ≫ ev' i = 𝟙 _ := fun i ↦ U.map_injective (by
    simp only [c', ev', U.map_comp, U.map_preimage, U.map_id, Category.assoc,
      Iso.inv_hom_id_assoc]
    rw [reassoc_of% (hc i), Iso.hom_inv_id])
  have hc' : diagramEquivalences U c' := fun j ↦ by
    simp only [c', U.map_preimage, NatTrans.comp_app]
    exact (isWeakEquivalence_of_isIso ((replacementIso hU b).hom.app j)).comp
      ((isWeakEquivalence_pathSpace_const _).comp (isWeakEquivalence_of_isIso (e.inv.app j)))
  have : IsIso ((diagramEquivalences U).Q.map c') :=
    (Localization.Construction.wIso c' hc').isIso_hom
  have hev : (diagramEquivalences U).Q.map (ev' 0) = (diagramEquivalences U).Q.map (ev' 1) := by
    rw [← cancel_epi ((diagramEquivalences U).Q.map c'), ← Functor.map_comp, ← Functor.map_comp,
      hcev, hcev]
  let path' : a ⟶ p := U.preimage (path ≫ e.inv)
  have hi : ∀ i, U.preimage ((path ≫ ev i) ≫ (replacementIso hU b).inv) = path' ≫ ev' i :=
    fun i ↦ U.map_injective (by simp [path', ev'])
  rw [ofMap, ofMap, ← hf, ← hg, hi, hi, Functor.map_comp, Functor.map_comp, hev]

/-- The morphism of the localisation given by a component of the mapping space. -/
noncomputable def ofComponent (hU : IsKanSaturated U) {a b : A}
    (x : SSet.π₀ (Canon.mapSpace (U.obj a) (Canon.InjectiveReplacement.obj (U.obj b)))) :
    (diagramEquivalences U).Q.obj a ⟶ (diagramEquivalences U).Q.obj b :=
  ofMap hU (Canon.mapSpace.ofHom_surjective x.mk_surjective.choose).choose

/-- The morphism of the component of a map is the morphism of that map. -/
theorem ofComponent_mk (hU : IsKanSaturated U) {a b : A}
    (f : U.obj a ⟶ Canon.InjectiveReplacement.obj (U.obj b)) :
    ofComponent hU (SSet.π₀.mk (Canon.mapSpace.ofHom f)) = ofMap hU f := by
  refine ofMap_eq_of_π₀_eq hU ?_
  rw [(Canon.mapSpace.ofHom_surjective _).choose_spec]
  exact (SSet.π₀.mk (Canon.mapSpace.ofHom f)).mk_surjective.choose_spec

/-- Precomposition of components with a map of `A` is composition with it. -/
theorem ofComponent_componentFunctor (hU : IsKanSaturated U) {a a' b : A} (φ : a ⟶ a')
    (x : SSet.π₀ (Canon.mapSpace (U.obj a') (Canon.InjectiveReplacement.obj (U.obj b)))) :
    ofComponent hU (((componentFunctor U _).map φ).unop x) =
      (diagramEquivalences U).Q.map φ ≫ ofComponent hU x := by
  obtain ⟨y, rfl⟩ := x.mk_surjective
  obtain ⟨f, rfl⟩ := Canon.mapSpace.ofHom_surjective y
  change ofComponent hU (SSet.π₀.mk ((Canon.mapSpace.precomp (U.map φ) _).app _
    (Canon.mapSpace.ofHom f))) = _
  rw [Canon.mapSpace.precomp_ofHom, ofComponent_mk, ofComponent_mk, ofMap, ofMap, ← Category.assoc,
    ← Functor.map_comp]
  congr 2
  exact U.map_injective (by simp)

/-- A morphism of the localisation is recovered from its component. -/
theorem ofComponent_toComponent (hU : IsKanSaturated U) {a b : A}
    (m : (diagramEquivalences U).Q.obj a ⟶ (diagramEquivalences U).Q.obj b) :
    ofComponent hU (toComponent hU m) = m := by
  let P : MorphismProperty (diagramEquivalences U).Localization := fun X Y n ↦
    ∀ (a a' : A) (hX : (diagramEquivalences U).Q.obj a = X)
      (hY : (diagramEquivalences U).Q.obj a' = Y)
      (x : SSet.π₀ (Canon.mapSpace (U.obj a') (Canon.InjectiveReplacement.obj (U.obj b)))),
      ofComponent hU (((componentPresheaf hU b).map (eqToHom hX ≫ n ≫ eqToHom hY.symm)).unop x) =
        (eqToHom hX ≫ n ≫ eqToHom hY.symm) ≫ ofComponent hU x
  have hP : P = ⊤ := by
    have : P.IsStableUnderComposition := ⟨fun {X Y Z} n n' hn hn' a a' hX hZ x ↦ by
      obtain ⟨c, hc⟩ := (Localization.Construction.objEquiv (diagramEquivalences U)).surjective Y
      have e : eqToHom hX ≫ (n ≫ n') ≫ eqToHom hZ.symm =
          (eqToHom hX ≫ n ≫ eqToHom hc.symm) ≫ (eqToHom hc ≫ n' ≫ eqToHom hZ.symm) := by simp
      rw [e, Functor.map_comp, unop_comp]
      refine (hn a c hX hc _).trans ?_
      refine Eq.trans ?_ (Category.assoc _ _ _).symm
      exact congrArg (_ ≫ ·) (hn' c a' hc hZ x)⟩
    refine Localization.Construction.morphismProperty_eq_top P ?_ ?_
    · intro X Y φ a a' hX hY x
      obtain rfl : a = X := (Localization.Construction.objEquiv _).injective hX
      obtain rfl : a' = Y := (Localization.Construction.objEquiv _).injective hY
      simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
      rw [componentPresheaf_map]
      exact ofComponent_componentFunctor hU φ x
    · intro X Y w hw a a' hX hY x
      obtain rfl : a = Y := (Localization.Construction.objEquiv _).injective hX
      obtain rfl : a' = X := (Localization.Construction.objEquiv _).injective hY
      simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
      let i := Localization.Construction.wIso w hw
      obtain ⟨y, rfl⟩ : ∃ y, ((componentPresheaf hU b).map i.hom).unop y = x :=
        ⟨((componentPresheaf hU b).map i.inv).unop x, by
          exact componentPresheaf_map_inv_hom hU b i.symm x⟩
      change ofComponent hU (((componentPresheaf hU b).map i.inv).unop
        (((componentPresheaf hU b).map i.hom).unop y)) = i.inv ≫ _
      refine (congrArg (ofComponent hU) (componentPresheaf_map_inv_hom hU b i y)).trans ?_
      change ofComponent hU y = i.inv ≫ ofComponent hU (((componentPresheaf hU b).map
        ((diagramEquivalences U).Q.map w)).unop y)
      rw [componentPresheaf_map]
      refine Eq.trans ?_ (congrArg (i.inv ≫ ·) (ofComponent_componentFunctor hU w y).symm)
      exact (Iso.inv_hom_id_assoc i _).symm
  have hm : P m := hP ▸ trivial
  have := hm a b rfl rfl (SSet.π₀.mk (Canon.mapSpace.ofHom
    (Canon.InjectiveReplacement.unit (U.obj b))))
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at this
  refine this.trans ?_
  rw [ofComponent_mk, ofMap]
  change m ≫ (diagramEquivalences U).Q.map (toReplacement hU b) ≫ _ = m
  exact (congrArg (m ≫ ·) (Localization.Construction.wIso (toReplacement hU b)
    (toReplacement_mem hU b)).hom_inv_id).trans (Category.comp_id m)

/-- A component is recovered from its morphism of the localisation. -/
theorem toComponent_ofComponent (hU : IsKanSaturated U) {a b : A}
    (x : SSet.π₀ (Canon.mapSpace (U.obj a) (Canon.InjectiveReplacement.obj (U.obj b)))) :
    toComponent hU (ofComponent hU x) = x := by
  obtain ⟨y, rfl⟩ := x.mk_surjective
  obtain ⟨f, rfl⟩ := Canon.mapSpace.ofHom_surjective y
  rw [ofComponent_mk]
  let i := Localization.Construction.wIso (toReplacement hU b) (toReplacement_mem hU b)
  let z := SSet.π₀.mk (Canon.mapSpace.ofHom (replacementIso hU b).hom)
  have hz : ((componentPresheaf hU b).map i.hom).unop z =
      SSet.π₀.mk (Canon.mapSpace.ofHom (Canon.InjectiveReplacement.unit (U.obj b))) := by
    change ((componentPresheaf hU b).map
      ((diagramEquivalences U).Q.map (toReplacement hU b))).unop z = _
    rw [componentPresheaf_map]
    change SSet.π₀.mk ((Canon.mapSpace.precomp (U.map (toReplacement hU b)) _).app _
      (Canon.mapSpace.ofHom (replacementIso hU b).hom)) = _
    rw [Canon.mapSpace.precomp_ofHom, toReplacement, U.map_preimage, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
  refine (congrArg ((componentPresheaf hU b).map (ofMap hU f)).unop hz.symm).trans ?_
  refine (componentPresheaf_map_comp hU b (ofMap hU f) i.hom z).symm.trans ?_
  have hcomp : ofMap hU f ≫ i.hom =
      (diagramEquivalences U).Q.map (U.preimage (f ≫ (replacementIso hU b).inv)) :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) i.inv_hom_id).trans (Category.comp_id _))
  rw [hcomp, componentPresheaf_map]
  change SSet.π₀.mk ((Canon.mapSpace.precomp (U.map _) _).app _
      (Canon.mapSpace.ofHom (replacementIso hU b).hom)) = _
  rw [Canon.mapSpace.precomp_ofHom, U.map_preimage, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]

/-- The morphisms of the localisation are the components of the mapping spaces into the cobar
constructions. -/
noncomputable def homEquivComponent (hU : IsKanSaturated U) (a b : A) :
    ((diagramEquivalences U).Q.obj a ⟶ (diagramEquivalences U).Q.obj b) ≃
      SSet.π₀ (Canon.mapSpace (U.obj a) (Canon.InjectiveReplacement.obj (U.obj b))) where
  toFun := toComponent hU
  invFun := ofComponent hU
  left_inv := ofComponent_toComponent hU
  right_inv := toComponent_ofComponent hU

omit [U.Full] [U.Faithful] in
/-- The component of the morphism of a map is that of the map followed by the constant
families. -/
theorem toComponent_map (hU : IsKanSaturated U) {a b : A} (f : a ⟶ b) :
    toComponent hU ((diagramEquivalences U).Q.map f) = SSet.π₀.mk (Canon.mapSpace.ofHom
      (U.map f ≫ Canon.InjectiveReplacement.unit (U.obj b))) := by
  rw [toComponent, componentPresheaf_map]
  change SSet.π₀.mk ((Canon.mapSpace.precomp (U.map f) _).app _ (Canon.mapSpace.ofHom _)) = _
  rw [Canon.mapSpace.precomp_ofHom]

omit [U.Full] [U.Faithful] in
/-- A map in front acts by precomposition. -/
theorem toComponent_map_comp (hU : IsKanSaturated U) {a a' b : A} (f : a ⟶ a')
    (m : (diagramEquivalences U).Q.obj a' ⟶ (diagramEquivalences U).Q.obj b) :
    toComponent hU ((diagramEquivalences U).Q.map f ≫ m) = SSet.mapπ₀
      (Canon.mapSpace.precomp (U.map f) _) (toComponent hU m) := by
  refine (componentPresheaf_map_comp hU b _ m _).trans ?_
  rw [componentPresheaf_map]
  rfl

/-- A map behind acts by postcomposition with the map of cobar constructions. -/
theorem toComponent_comp_map (hU : IsKanSaturated U) {a b b' : A}
    (m : (diagramEquivalences U).Q.obj a ⟶ (diagramEquivalences U).Q.obj b) (g : b ⟶ b') :
    toComponent hU (m ≫ (diagramEquivalences U).Q.map g) = SSet.mapπ₀
      (Canon.mapSpace.postcomp _ (Canon.InjectiveReplacement.map (U.map g)))
      (toComponent hU m) := by
  obtain ⟨x, rfl⟩ : ∃ x, ofComponent hU x = m := ⟨_, ofComponent_toComponent hU m⟩
  obtain ⟨y, rfl⟩ := x.mk_surjective
  obtain ⟨f, rfl⟩ := Canon.mapSpace.ofHom_surjective y
  rw [toComponent_ofComponent, ofComponent_mk, ofMap]
  let p : a ⟶ replacement hU b := U.preimage (f ≫ (replacementIso hU b).inv)
  let i := Localization.Construction.wIso (toReplacement hU b) (toReplacement_mem hU b)
  let q : replacement hU b ⟶ replacement hU b' := U.preimage ((replacementIso hU b).hom ≫
    Canon.InjectiveReplacement.map (U.map g) ≫ (replacementIso hU b').inv)
  let i' := Localization.Construction.wIso (toReplacement hU b') (toReplacement_mem hU b')
  have hsq : g ≫ toReplacement hU b' = toReplacement hU b ≫ q := U.map_injective (by
    simp only [U.map_comp, toReplacement, q, U.map_preimage, Category.assoc,
      Iso.inv_hom_id_assoc]
    rw [← reassoc_of% (Canon.InjectiveReplacement.unit_map (U.map g))])
  have hpq : p ≫ q = U.preimage ((f ≫ Canon.InjectiveReplacement.map (U.map g)) ≫
      (replacementIso hU b').inv) := U.map_injective (by simp [p, q])
  have hg : i.inv ≫ (diagramEquivalences U).Q.map g =
      (diagramEquivalences U).Q.map q ≫ i'.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    change (diagramEquivalences U).Q.map g ≫ (diagramEquivalences U).Q.map _ =
      (diagramEquivalences U).Q.map _ ≫ (diagramEquivalences U).Q.map q
    rw [← Functor.map_comp, ← Functor.map_comp, hsq]
  have heq : ((diagramEquivalences U).Q.map p ≫ i.inv) ≫ (diagramEquivalences U).Q.map g =
      ofMap hU (f ≫ Canon.InjectiveReplacement.map (U.map g)) := by
    rw [Category.assoc, hg, ← Category.assoc, ← Functor.map_comp, hpq]
    rfl
  refine (congrArg (toComponent hU) heq).trans ?_
  rw [← ofComponent_mk, toComponent_ofComponent]
  exact congrArg SSet.π₀.mk (NatTrans.ext (funext fun j ↦ (Category.assoc _ _ _).symm))

/-- The components of homotopy coherent transformations and of maps into the cobar
construction. -/
noncomputable def coherentComponentEquiv {D : Type} [SmallCategory D] (F G : D ⥤ SSet.{w}) :
    SSet.π₀ (coherentNat F G) ≃
      SSet.π₀ (Canon.mapSpace F (Canon.InjectiveReplacement.obj G)) :=
  (SSet.π₀Functor.mapIso (Bridge.coherentNatIso F G)).toEquiv

/-- The family of a natural transformation becomes that transformation followed by the constant
families. -/
theorem coherentNatIso_ofNatTrans {D : Type} [SmallCategory D] {F G : D ⥤ SSet.{w}}
    (α : F ⟶ G) :
    (Bridge.coherentNatIso F G).hom.app _ (coherentNat.ofNatTrans α) =
      Canon.mapSpace.ofHom (α ≫ Canon.InjectiveReplacement.unit G) := by
  refine NatTrans.ext (funext fun j ↦ Canon.InjectiveReplacement.hom_ext fun m σ a ↦ ?_)
  refine (Canon.InjectiveReplacement.prism_homEquiv _ σ a).trans (SSet.hom_ext fun l ↦ ?_)
  ext ⟨⟨x, k⟩, t⟩
  change (α.app σ.right).app l ((F.map σ.hom).app l ((F.map a).app l x)) =
    (G.map (a ≫ σ.map (homOfLE (Fin.zero_le (Fin.last m))))).app l
      ((SSet.yonedaEquiv.symm ((α.app j).app l x)).app l
        (SSet.stdSimplex.objEquiv.symm (𝟙 l.unop)))
  rw [show (SSet.yonedaEquiv.symm ((α.app j).app l x)).app l
      (SSet.stdSimplex.objEquiv.symm (𝟙 l.unop)) = (α.app j).app l x from
    (G.obj j).map_id_apply _ _]
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app
    (α.naturality (a ≫ σ.map (homOfLE (Fin.zero_le (Fin.last m))))) l) x
  refine Eq.trans ?_ h
  change _ = (α.app σ.right).app l ((F.map (a ≫ σ.map _)).app l x)
  rw [Functor.map_comp]
  rfl

/-- The morphisms of the localisation are the components of the homotopy coherent natural
transformations. -/
noncomputable def homEquivCoherent (hU : IsKanSaturated U) (a b : A) :
    ((diagramEquivalences U).Q.obj a ⟶ (diagramEquivalences U).Q.obj b) ≃
      SSet.π₀ (coherentNat (U.obj a) (U.obj b)) :=
  (homEquivComponent hU a b).trans (coherentComponentEquiv _ _).symm

/-- A morphism and a component of coherent transformations correspond when their components of
the mapping space do. -/
theorem homEquivCoherent_eq_iff (hU : IsKanSaturated U) {a b : A}
    (m : (diagramEquivalences U).Q.obj a ⟶ (diagramEquivalences U).Q.obj b)
    (y : SSet.π₀ (coherentNat (U.obj a) (U.obj b))) :
    homEquivCoherent hU a b m = y ↔ toComponent hU m = coherentComponentEquiv _ _ y :=
  (coherentComponentEquiv (U.obj a) (U.obj b)).symm_apply_eq

/-- The morphism of a map corresponds to its natural transformation. -/
theorem homEquivCoherent_map (hU : IsKanSaturated U) {a b : A} (f : a ⟶ b) :
    homEquivCoherent hU a b ((diagramEquivalences U).Q.map f) =
      SSet.π₀.mk (coherentNat.ofNatTrans (U.map f)) := by
  rw [homEquivCoherent_eq_iff]
  refine (toComponent_map hU f).trans ?_
  exact congrArg SSet.π₀.mk (coherentNatIso_ofNatTrans (U.map f)).symm

/-- A map in front corresponds to precomposition. -/
theorem homEquivCoherent_map_comp (hU : IsKanSaturated U) {a a' b : A} (f : a ⟶ a')
    (m : (diagramEquivalences U).Q.obj a' ⟶ (diagramEquivalences U).Q.obj b) :
    homEquivCoherent hU a b ((diagramEquivalences U).Q.map f ≫ m) =
      SSet.mapπ₀ (coherentNat.precomp (U.map f) (U.obj b)) (homEquivCoherent hU a' b m) := by
  obtain ⟨x, rfl⟩ := (homEquivCoherent hU a' b).symm.surjective m
  rw [Equiv.apply_symm_apply]
  rw [homEquivCoherent_eq_iff]
  refine (toComponent_map_comp hU f _).trans ?_
  refine (congrArg _ (toComponent_ofComponent hU _)).trans ?_
  change SSet.mapπ₀ _ (SSet.mapπ₀ (Bridge.coherentNatIso _ _).hom x) =
    SSet.mapπ₀ (Bridge.coherentNatIso _ _).hom (SSet.mapπ₀ _ x)
  rw [← SSet.mapπ₀_comp_apply, ← SSet.mapπ₀_comp_apply, Bridge.precomp_coherentNatIso]

/-- A map behind corresponds to postcomposition. -/
theorem homEquivCoherent_comp_map (hU : IsKanSaturated U) {a b b' : A}
    (m : (diagramEquivalences U).Q.obj a ⟶ (diagramEquivalences U).Q.obj b) (g : b ⟶ b') :
    homEquivCoherent hU a b' (m ≫ (diagramEquivalences U).Q.map g) =
      SSet.mapπ₀ (coherentNat.postcomp (U.obj a) (U.map g)) (homEquivCoherent hU a b m) := by
  obtain ⟨x, rfl⟩ := (homEquivCoherent hU a b).symm.surjective m
  rw [Equiv.apply_symm_apply]
  rw [homEquivCoherent_eq_iff]
  refine (toComponent_comp_map hU _ g).trans ?_
  refine (congrArg _ (toComponent_ofComponent hU _)).trans ?_
  change SSet.mapπ₀ _ (SSet.mapπ₀ (Bridge.coherentNatIso _ _).hom x) =
    SSet.mapπ₀ (Bridge.coherentNatIso _ _).hom (SSet.mapπ₀ _ x)
  rw [← SSet.mapπ₀_comp_apply, ← SSet.mapπ₀_comp_apply, Bridge.postcomp_coherentNatIso]

end CobordismGeneral.Models
