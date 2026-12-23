import Canon.Lemmas.ComplementaryLemmas.DerivedFunctors.ConstantFunctors
import Canon.Lemmas.ComplementaryLemmas.DerivedFunctors.SupportedMaps
import Canon.Lemmas.ComplementaryLemmas.DerivedFunctors.Theory
import Canon.Lemmas.ComplementaryLemmas.DerivedFunctors.Unipotent
import Canon.Lemmas.ComplementaryLemmas.StableLifts.CompactMaps

/-!
# Colimits over families of open subsheaves

Let `Z` be a set of points of a sheaf and `k` a countable field. The sheaf with fibre `k` on `Z` has
countably many sections with support in a finite set, and uncountably many if all of `Z` is allowed
and infinite. So the functors that are colimits of direct images with support in open subsheaves
depend on the family of subsheaves, however the lift to stable ∞-categories is chosen.
-/

open CategoryTheory Limits Opposite AlgebraicGeometry.Perfectoid
  AlgebraicGeometry.Perfectoid.PerfdData Triangulated CompactThick

universe w u v w' w'' u₂ v₂

noncomputable section

namespace ComplementaryLemmas

section General

variable {C : Type u} [Category.{v} C] {P : PerfdData.{u, v, w'} C} {sm : CohomologicalSmoothness C}

variable (P) in
/-- The whole sheaf, as an open subsheaf. -/
def wholeOpenSubsheaf (F : Cᵒᵖ ⥤ Type v) :
    ObjectProperty.FullSubcategory (P.IsOpenSubfunctor (F := F)) :=
  ⟨⊤, fun _ _ => ⟨Set.univ, isOpen_univ, fun _ _ => iff_of_true trivial (Set.subset_univ _)⟩⟩

/-- If `j_! j^* A` is `A`, it embeds in the sheaves with larger support. -/
theorem mono_pushforwardSupported_map {D : (Cᵒᵖ ⥤ Cat.{v, v}) → Type u₂} [∀ X, Category.{v₂} (D X)]
    (T : P.SheafTheory sm D) {F : Cᵒᵖ ⥤ Type v} {Y : Cᵒᵖ ⥤ Cat.{v, v}} (β : F ⋙ typeToCat ⟶ Y)
    {U U' : ObjectProperty.FullSubcategory (P.IsOpenSubfunctor (F := F))} (f : U ⟶ U')
    {A : D (F ⋙ typeToCat)} (h : IsIso ((T.extZeroAdj U.obj U.property).counit.app A)) :
    Mono (((pushforwardSupported T β).map f).app A) := by
  let r := (T.supportedIso U').hom ≫ (T.extZeroAdj U'.obj U'.property).counit
  have h₁ : ((T.supported F).map f).app A ≫ r.app A =
      (T.supportedIso U).hom.app A ≫ (T.extZeroAdj U.obj U.property).counit.app A :=
    congr_app (T.supported_map f) A
  have : IsIso (((T.supported F).map f).app A ≫ r.app A) := h₁ ▸ IsIso.comp_isIso
  have : Mono ((T.pushforward β).map (((T.supported F).map f).app A) ≫
      (T.pushforward β).map (r.app A)) := by
    rw [← Functor.map_comp]
    infer_instance
  exact mono_of_mono ((T.pushforward β).map (((T.supported F).map f).app A))
    ((T.pushforward β).map (r.app A))

/-- If `j_! j^* A` is `A`, the direct image with support is the direct image. -/
def pushforwardSupportedIso {D : (Cᵒᵖ ⥤ Cat.{v, v}) → Type u₂} [∀ X, Category.{v₂} (D X)]
    (T : P.SheafTheory sm D) {F : Cᵒᵖ ⥤ Type v} {Y : Cᵒᵖ ⥤ Cat.{v, v}} (β : F ⋙ typeToCat ⟶ Y)
    {U : ObjectProperty.FullSubcategory (P.IsOpenSubfunctor (F := F))} {A : D (F ⋙ typeToCat)}
    (h : IsIso ((T.extZeroAdj U.obj U.property).counit.app A)) :
    ((pushforwardSupported T β).obj U).obj A ≅ (T.pushforward β).obj A :=
  (T.pushforward β).mapIso ((T.supportedIso U).app A ≪≫
    asIso ((T.extZeroAdj U.obj U.property).counit.app A))

end General

namespace DerivedFunctors

variable {C : Type u} [Category.{0} C] {P : PerfdData.{u, 0, w'} C} {sm : CohomologicalSmoothness C}
  {k : Type} [Field k] [∀ X : Cat.{0, 0}, HasDerivedCategory.{w''} (X ⥤ ModuleCat.{0} k)] {c : C}
  {hfin : ∀ T, Finite (c ⟶ T)} {hc : ∀ R ∈ P.vTopology c, R (𝟙 c)} {F : Cᵒᵖ ⥤ Type}

variable (k) in
/-- The sheaf with fibre `k` at the points in `Z` and zero at the others. -/
def indicatorSheaf (Z : Set (F.obj (op c))) : Sheaves k ((points c).obj (F ⋙ typeToCat)) :=
  have := isDiscrete_points c F
  inDegreeZero k (indicator k {x | x.of.as ∈ Z})

/-- Sections of the indicator sheaf of `Z` with support in `U` are functions on `Z ∩ U`. -/
theorem nonempty_hom_equiv {Y : Cᵒᵖ ⥤ Cat.{0, 0}} (β : F ⋙ typeToCat ⟶ Y)
    (U : ObjectProperty.FullSubcategory (P.IsOpenSubfunctor (F := F))) (Z : Set (F.obj (op c))) :
    Nonempty ((constantSheaf k ((points c).obj Y) ⟶
      ((pushforwardSupported (pointTheory (sm := sm) P k hfin hc) β).obj U).obj
        (indicatorSheaf k Z)) ≃ (↥(Z ∩ U.obj.obj (op c)) → k)) := by
  have := isDiscrete_points c F
  have := isDiscrete_points c U.obj.toFunctor
  have := full_points_ι c U.obj
  have := faithful_points_map c (Functor.whiskerRight U.obj.ι typeToCat)
  have := preservesFiniteLimits_points_ι c k U.obj
  let j := inclusion (points c) U.obj
  have e := supportedHomEquiv k j ((points c).map β).toFunctor
    ((Functor.const _).obj (ModuleCat.of k k)) (indicator k {x | x.of.as ∈ Z})
  have e' := constHomEquiv k {x | x.of.as ∈ Z} j
    (b := j ⋙ ((points c).map β).toFunctor ⋙ (Functor.const _).obj (ModuleCat.of k k)) (Iso.refl _)
  let E : (Σ u, PLift (j.obj u ∈ {x | x.of.as ∈ Z})) ≃ ↥(Z ∩ U.obj.obj (op c)) :=
    { toFun p := ⟨p.1.of.as.1, p.2.down, p.1.of.as.2⟩
      invFun x := ⟨⟨⟨⟨x.1, x.2.2⟩⟩⟩, ⟨x.2.1⟩⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  exact ⟨e.trans (e'.trans (E.arrowCongr (Equiv.refl k)))⟩

/-- The indicator sheaf of `Z` is the extension by zero of its restriction to `U`, if `U` contains
`Z`. -/
theorem isIso_extZeroAdj_counit (U : ObjectProperty.FullSubcategory (P.IsOpenSubfunctor (F := F)))
    {Z : Set (F.obj (op c))} (hZ : Z ⊆ U.obj.obj (op c)) :
    IsIso (((pointTheory (sm := sm) P k hfin hc).extZeroAdj U.obj U.property).counit.app
      (indicatorSheaf k Z)) := by
  have := isDiscrete_points c F
  have := full_points_ι c U.obj
  have := faithful_points_map c (Functor.whiskerRight U.obj.ι typeToCat)
  have := preservesFiniteLimits_points_ι c k U.obj
  refine isIso_lowerShriekAdj_counit k (inclusion (points c) U.obj) (fun f => ⟨_, ⟨asIso f⟩⟩)
    fun x hx => ?_
  have : IsEmpty (PLift (x ∈ {x : (points c).obj (F ⋙ typeToCat) | x.of.as ∈ Z})) :=
    ⟨fun h => hx ⟨⟨⟨⟨x.of.as, hZ h.down⟩⟩⟩, ⟨Iso.refl _⟩⟩⟩
  exact ModuleCat.isZero_of_subsingleton (ModuleCat.of k (PLift (x ∈ {x | x.of.as ∈ Z}) → k))

/-- The groupoid of points of a sheaf with one point has a terminal object. -/
theorem exists_isTerminal_points (S : Cᵒᵖ ⥤ Type) [Unique (S.obj (op c))] :
    ∃ y : (points c).obj (S ⋙ typeToCat), Nonempty (IsTerminal y) :=
  ⟨⟨⟨default⟩⟩, ⟨IsTerminal.ofUniqueHom (fun x => eqToHom (congrArg
    (fun s => (⟨⟨s⟩⟩ : (points c).obj (S ⋙ typeToCat))) (Unique.eq_default x.of.as)))
      fun _ _ => ((isDiscrete_points c S).subsingleton _ _).elim _ _⟩⟩

variable {S : Cᵒᵖ ⥤ Type} {β : F ⋙ typeToCat ⟶ S ⋙ typeToCat}
  (L : StableLift.{w} (pushforwardSupported (pointTheory (sm := sm) P k hfin hc) β))
  {J : Type} [SmallCategory J]
  (H : J ⥤ ObjectProperty.FullSubcategory (P.IsOpenSubfunctor (F := F)))
  {Z : Set (F.obj (op c))}

/-- **Sections with support in finitely many points**: the colimit has countably many. -/
theorem countable_hom_colimit [Unique (S.obj (op c))] [Countable k] [IsFiltered J] [Countable J]
    (h : ∀ j, (Z ∩ (H.obj j).obj.obj (op c)).Finite) :
    Countable (constantSheaf k _ ⟶ (L.colimit H).obj (indicatorSheaf k Z)) := by
  obtain ⟨y, ⟨hy⟩⟩ := exists_isTerminal_points (c := c) S
  refine L.countable_hom_colimit H (factorsFiniteSums_const k hy) fun j => ?_
  obtain ⟨e⟩ := nonempty_hom_equiv (k := k) (sm := sm) (hfin := hfin) (hc := hc) β (H.obj j) Z
  have : Finite ↥(Z ∩ (H.obj j).obj.obj (op c)) := h j
  exact e.countable_iff.2 inferInstance

/-- A set in one of the subsheaves: the colimit has all functions on it. -/
theorem exists_injective_hom_colimit (j : J) (h : Z ⊆ (H.obj j).obj.obj (op c)) :
    ∃ φ : (Z → k) → (constantSheaf k _ ⟶ (L.colimit H).obj (indicatorSheaf k Z)),
      Function.Injective φ := by
  let s : Cocone H :=
    { pt := wholeOpenSubsheaf P F
      ι := { app := fun j => ObjectProperty.homMk (homOfLE le_top) } }
  have := mono_pushforwardSupported_map (pointTheory (sm := sm) P k hfin hc) β (s.ι.app j)
    (isIso_extZeroAdj_counit (H.obj j) h)
  obtain ⟨φ, hφ⟩ := L.exists_injective_hom_colimit H (X := indicatorSheaf k Z) s j
    (constantSheaf k _)
  obtain ⟨e⟩ := nonempty_hom_equiv (k := k) (sm := sm) (hfin := hfin) (hc := hc) β (H.obj j) Z
  rw [Set.inter_eq_left.2 h] at e
  exact ⟨φ ∘ e.symm, hφ.comp e.symm.injective⟩

/-- **Colimits over different families of open subsheaves differ** if an infinite set lies in one
subsheaf of one of them and meets those of the other in finite sets. -/
theorem isEmpty_colimit_iso [Unique (S.obj (op c))] [Countable k] [IsFiltered J] [Countable J]
    {J' : Type} [SmallCategory J']
    (H' : J' ⥤ ObjectProperty.FullSubcategory (P.IsOpenSubfunctor (F := F))) (hZ : Z.Infinite)
    (h : ∀ j, (Z ∩ (H.obj j).obj.obj (op c)).Finite) (j' : J')
    (h' : Z ⊆ (H'.obj j').obj.obj (op c)) : IsEmpty (L.colimit H ≅ L.colimit H') := by
  refine ⟨fun e => ?_⟩
  have := countable_hom_colimit L H h
  obtain ⟨φ, hφ⟩ := exists_injective_hom_colimit L H' j' h'
  have := hZ.to_subtype
  have := uncountable_fun Z k
  exact not_injective_uncountable_countable _
    ((((Iso.refl _).homCongr (e.app (indicatorSheaf k Z))).symm.injective.comp hφ))

/-- **The colimit differs from the direct image** if the open subsheaves meet an infinite set in
finite sets. -/
theorem isEmpty_colimit_iso_pushforward [Unique (S.obj (op c))] [Countable k] [IsFiltered J]
    [Countable J] (hZ : Z.Infinite) (h : ∀ j, (Z ∩ (H.obj j).obj.obj (op c)).Finite) :
    IsEmpty (L.colimit H ≅ (pointTheory (sm := sm) P k hfin hc).pushforward β) := by
  refine ⟨fun e => ?_⟩
  have := countable_hom_colimit L H h
  have hZ' : Z ⊆ (wholeOpenSubsheaf P F).obj.obj (op c) := Set.subset_univ Z
  let i := pushforwardSupportedIso (pointTheory (sm := sm) P k hfin hc) β
    (isIso_extZeroAdj_counit (k := k) (wholeOpenSubsheaf P F) hZ')
  obtain ⟨φ⟩ := nonempty_hom_equiv (k := k) (sm := sm) (hfin := hfin) (hc := hc) β
    (wholeOpenSubsheaf P F) Z
  rw [Set.inter_eq_left.2 hZ'] at φ
  have := hZ.to_subtype
  have := uncountable_fun Z k
  exact not_injective_uncountable_countable _ (φ.symm.trans
    ((Iso.refl _).homCongr (i ≪≫ (e.app (indicatorSheaf k Z)).symm))).injective

/-- The colimit is not zero if one of the subsheaves has a point. -/
theorem exists_not_isZero_colimit (j : J) (h : ((H.obj j).obj.obj (op c)).Nonempty) :
    ∃ A, ¬ IsZero ((L.colimit H).obj A) := by
  obtain ⟨φ, hφ⟩ := exists_injective_hom_colimit L H j (Z := (H.obj j).obj.obj (op c)) subset_rfl
  have := h.to_subtype
  obtain ⟨a, b, hab⟩ := exists_pair_ne (↥((H.obj j).obj.obj (op c)) → k)
  exact ⟨_, fun h₀ => hab (hφ (h₀.eq_of_tgt _ _))⟩

end DerivedFunctors

end ComplementaryLemmas
