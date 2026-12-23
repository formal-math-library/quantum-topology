import Canon.HigherCat.NFold
import Canon.Lemmas.Checks.FunctorSpace.DirectionSpace
import Canon.Lemmas.Checks.FunctorSpace.Representables
import Canon.Lemmas.HigherCat.HoPullbackComplete

/-!
# Coherent transformations in one direction of the multi-indices

Let `G` be a diagram on the product of a category `E` with the multi-indices.  The diagram
corepresented by `(e, l)` is the product of the simplex `l i`, read in the direction `i`, with a
diagram that only sees `E` and the other directions.  So restriction of coherent transformations
along shapes in the direction `i` is a trivial fibration when it is one for the powers of the slices
of `G` in this direction.

## Main definitions

* `Checks.FunctorSpace.sliceSpace`: the slice of `G` as a simplicial space of coherent
  transformations.

## Main results

* `Checks.FunctorSpace.rlp_directionSpace`, `Checks.FunctorSpace.rlp_res_pairShape`.
* `Checks.FunctorSpace.isCompleteSegalSpace_sliceSpace`.
-/

open CategoryTheory Simplicial MonoidalCategory Opposite HomotopicalAlgebra
open SSet.modelCategoryQuillen
open HigherCat HigherFusion

universe u

namespace Checks.FunctorSpace

section General

variable {D : Type} [SmallCategory D] {p : D ⥤ SimplexCategoryᵒᵖ} {G : D ⥤ SSet.{u}}

/-- Restriction of coherent transformations along an isomorphism is an isomorphism. -/
instance isIso_precomp {F F' : D ⥤ SSet.{u}} (β : F' ⟶ F) [IsIso β] (G : D ⥤ SSet.{u}) :
    IsIso (HigherCat.coherentNat.precomp β G) :=
  ⟨HigherCat.coherentNat.precomp (inv β) G,
    by rw [← HigherCat.coherentNat.precomp_comp, IsIso.inv_hom_id,
      HigherCat.coherentNat.precomp_id],
    by rw [← HigherCat.coherentNat.precomp_comp, IsIso.hom_inv_id,
      HigherCat.coherentNat.precomp_id]⟩

/-- Restriction along a monomorphism of simplicial sets read along `p` is a trivial fibration when
it is one for the corepresented diagrams. -/
theorem rlp_directionSpace (hG : ∀ d, SSet.KanComplex (G.obj d)) {S T : SSet.{u}} (α : S ⟶ T)
    [Mono α] (h : ∀ d, (MorphismProperty.monomorphisms SSet.{u}).rlp
      (shapeSpace.res (pairShape.map d (Functor.whiskerLeft p α)) (coherentRan (𝟭 D) G)))
    (F : D ⥤ SSet.{u}) : (MorphismProperty.monomorphisms SSet.{u}).rlp
      (shapeSpace.res α (directionSpace p F G)) := by
  have hα : ∀ d, Function.Injective (α.app d) := fun d =>
    (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app _).1 ‹Mono α› d)
  have : ∀ d, Mono ((F ◁ Functor.whiskerLeft p (Functor.whiskerRight α discrete)).app d) :=
    fun d => (NatTrans.mono_iff_mono_app _).2 fun q => (mono_iff_injective _).2 fun x y h =>
      Prod.ext (Prod.ext_iff.1 h).1 (hα _ (Prod.ext_iff.1 h).2)
  have hf : Fibration (directionRes p F G α) :=
    HigherCat.coherentNat.fibration_precomp_of_mono
      (F ◁ Functor.whiskerLeft p (Functor.whiskerRight α discrete)) hG
  have hw : IsWeakEquivalence (directionRes p F G α) :=
    isWeakEquivalence_precomp_whiskerLeft (α := Functor.whiskerLeft p α) h hG F
  have e : Arrow.mk (shapeSpace.res α (directionSpace p F G)) ≅ Arrow.mk (directionRes p F G α) :=
    Arrow.isoMk (shapeDirectionIso p F G _) (shapeDirectionIso p F G _)
      (res_comp_shapeDirectionIso α).symm
  exact (MorphismProperty.arrow_mk_iso_iff _ e).2
    (TangleGeneral.rlp_monomorphisms_of_isWeakEquivalence hw)

end General

variable {E : Type} [SmallCategory E] {n : ℕ} (i : Fin n) (e₀ : E) (l : Fin n → SimplexCategory)

/-- The direction `i` of the multi-indices. -/
abbrev direction (E : Type) [SmallCategory E] (i : Fin n) :
    E × (Fin n → SimplexCategory)ᵒᵖ ⥤ SimplexCategoryᵒᵖ :=
  CategoryTheory.Prod.snd _ _ ⋙ (Pi.eval (fun _ : Fin n => SimplexCategory) i).op

/-- The diagram corepresented by `e₀` and the entries of `l` in the directions other than `i`. -/
def otherDirections : E × (Fin n → SimplexCategory)ᵒᵖ ⥤ Type u where
  obj e := ULift.{u} ((e₀ ⟶ e.1) × ∀ j : {j // j ≠ i}, e.2.unop j ⟶ l j)
  map g := ↾fun r => ULift.up (r.down.1 ≫ g.1, fun j => g.2.unop j ≫ r.down.2 j)
  map_id e := by
    refine ConcreteCategory.hom_ext _ _ fun r => ?_
    exact ULift.ext _ _ (Prod.ext (Category.comp_id r.down.1)
      (funext fun j => Category.id_comp (r.down.2 j)))
  map_comp g g' := by
    refine ConcreteCategory.hom_ext _ _ fun r => ?_
    exact ULift.ext _ _ (Prod.ext (Category.assoc r.down.1 g.1 g'.1).symm
      (funext fun j => Category.assoc (g'.2.unop j) (g.2.unop j) (r.down.2 j)))

variable {i e₀ l} {T : SimplexCategoryᵒᵖ ⥤ Type u}

variable (i e₀ l T) in
/-- An arrow out of `(e₀, l)` is an arrow in the direction `i` and one in the other directions. -/
def splitPair : pairShape (e₀, op l) (direction E i ⋙ T) ⋙ discrete.{u} ⟶
    (otherDirections i e₀ l ⋙ discrete) ⊗ (direction E i ⋙ pairShape (op (l i)) T ⋙ discrete) where
  app _ :=
    { app := fun _ => ↾fun y => ⟨ULift.up ⟨y.1.1, fun j => y.1.2.unop j⟩, ((y.1.2.unop i).op, y.2)⟩
      naturality := fun _ _ _ => rfl }
  naturality _ _ _ := rfl

instance isIso_splitPair : IsIso (splitPair i e₀ l T) := by
  have : ∀ e q, IsIso (((splitPair i e₀ l T).app e).app q) := fun e q => by
    refine (isIso_iff_bijective _).2 ⟨?_, ?_⟩
    · rintro ⟨⟨f, g⟩, t⟩ ⟨⟨f', g'⟩, t'⟩ h
      have h₁ := congrArg ULift.down (Prod.ext_iff.1 h).1
      have h₂ := Prod.ext_iff.1 (Prod.ext_iff.1 h).2
      refine Prod.ext (Prod.ext (Prod.ext_iff.1 h₁).1 (Quiver.Hom.unop_inj (funext fun j => ?_)))
        h₂.2
      by_cases hj : j = i
      · subst hj
        exact congrArg Quiver.Hom.unop h₂.1
      · exact congrFun (Prod.ext_iff.1 h₁).2 ⟨j, hj⟩
    · rintro ⟨⟨f, r⟩, k, t⟩
      refine ⟨⟨⟨f, Quiver.Hom.op fun j => if h : j = i then h ▸ k.unop else r ⟨j, h⟩⟩, t⟩, ?_⟩
      refine Prod.ext (ULift.ext _ _ (Prod.ext rfl (funext fun j => dif_neg j.2))) (Prod.ext ?_ rfl)
      exact congrArg Quiver.Hom.op (dif_pos rfl)
  have : ∀ e, IsIso ((splitPair i e₀ l T).app e) := fun e => NatIso.isIso_of_isIso_app _
  exact NatIso.isIso_of_isIso_app _

variable {G : E × (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{u}} {S : SimplexCategoryᵒᵖ ⥤ Type u}

variable (i e₀ l G) in
/-- The simplicial space of coherent transformations out of the simplices in the direction `i` and
the diagram corepresented in the other directions. -/
abbrev sliceSpace : SimplexCategoryᵒᵖ ⥤ SSet.{u} :=
  directionSpace (direction E i) (otherDirections i e₀ l ⋙ discrete) G

/-- Restriction along products with a corepresented diagram is restriction along products with a
simplex into the simplicial space of the direction. -/
theorem rlp_res_pairShape (α : S ⟶ T) (h : (MorphismProperty.monomorphisms SSet.{u}).rlp
      (shapeSpace.res (pairShape.map (op (l i)) α) (sliceSpace i e₀ l G))) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (shapeSpace.res (pairShape.map (e₀, op l)
      (Functor.whiskerLeft (direction E i) α)) (coherentRan (𝟭 _) G)) := by
  let β := pairShape.map (e₀, op l) (Functor.whiskerLeft (direction E i) α)
  let γ := pairShape.map (op (l i)) α
  have e₁ : Arrow.mk (shapeSpace.res β (coherentRan (𝟭 _) G)) ≅
      Arrow.mk (HigherCat.coherentNat.res β G) :=
    Arrow.isoMk (shapeSpaceResolutionIso _ G) (shapeSpaceResolutionIso _ G)
      (res_comp_shapeSpaceResolutionIso β).symm
  have e₂ : Arrow.mk (directionRes (direction E i) (otherDirections i e₀ l ⋙ discrete) G γ) ≅
      Arrow.mk (HigherCat.coherentNat.res β G) :=
    Arrow.isoMk (asIso (HigherCat.coherentNat.precomp (splitPair i e₀ l T) G))
      (asIso (HigherCat.coherentNat.precomp (splitPair i e₀ l S) G))
      ((HigherCat.coherentNat.precomp_comp _ _ G).symm.trans
        (HigherCat.coherentNat.precomp_comp _ _ G))
  have e₃ : Arrow.mk (shapeSpace.res γ (sliceSpace i e₀ l G)) ≅
      Arrow.mk (directionRes (direction E i) (otherDirections i e₀ l ⋙ discrete) G γ) :=
    Arrow.isoMk (shapeDirectionIso _ _ G _) (shapeDirectionIso _ _ G _)
      (res_comp_shapeDirectionIso γ).symm
  exact (MorphismProperty.arrow_mk_iso_iff _ (e₁ ≪≫ e₂.symm ≪≫ e₃.symm)).2 h

/-- In the direction `i` a slice is the identity. -/
def sliceSelf (i : Fin n) (l : Fin n → SimplexCategory) :
    sliceFunctor i l ⋙ Pi.eval (fun _ : Fin n => SimplexCategory) i ≅ 𝟭 SimplexCategory :=
  eqToIso (if_pos rfl)

/-- In the other directions a slice is constant. -/
def sliceOther (i : Fin n) (l : Fin n → SimplexCategory) (j : {j // j ≠ i}) :
    sliceFunctor i l ⋙ Pi.eval (fun _ : Fin n => SimplexCategory) j ≅
      (Functor.const SimplexCategory).obj (l j) :=
  eqToIso (if_neg j.2)

variable (i e₀ l) in
/-- The inclusion of the simplices in the direction `i`. -/
abbrev sliceInclusion : SimplexCategoryᵒᵖ ⥤ E × (Fin n → SimplexCategory)ᵒᵖ :=
  (sliceFunctor i l).op ⋙ Prod.sectR e₀ _

variable (i e₀ l) in
/-- An arrow out of an index of the slice is an arrow in the direction `i` and one in the other
directions. -/
def splitArrow (x : SimplexCategoryᵒᵖ) :
    corepresented.{u} ((sliceInclusion i e₀ l).obj x) ⋙ discrete.{u} ⟶
      (otherDirections i e₀ l ⋙ discrete) ⊗ (direction E i ⋙ corepresented x ⋙ discrete) where
  app e :=
    { app := fun _ => ↾fun f => ⟨ULift.up ⟨f.down.1, fun j => f.down.2.unop j ≫
          (sliceOther i l j).hom.app x.unop⟩,
        ULift.up (f.down.2.unop i ≫ (sliceSelf i l).hom.app x.unop).op⟩
      naturality := fun _ _ _ => rfl }
  naturality e e' g := by
    refine SSet.hom_ext fun q => ConcreteCategory.hom_ext _ _ fun f => ?_
    exact Prod.ext (ULift.ext _ _ (Prod.ext rfl (funext fun j => Category.assoc _ _ _)))
      (ULift.ext _ _ (congrArg Quiver.Hom.op (Category.assoc _ _ _)))

instance isIso_splitArrow (x : SimplexCategoryᵒᵖ) : IsIso (splitArrow.{u} i e₀ l x) := by
  have : ∀ e q, IsIso (((splitArrow.{u} i e₀ l x).app e).app q) := fun e q => by
    refine (isIso_iff_bijective _).2 ⟨?_, ?_⟩
    · rintro ⟨⟨f, g⟩⟩ ⟨⟨f', g'⟩⟩ h
      have h₁ := Prod.ext_iff.1 (congrArg ULift.down (Prod.ext_iff.1 h).1)
      have h₂ := congrArg (fun k => k.down.unop) (Prod.ext_iff.1 h).2
      refine ULift.ext _ _ (Prod.ext h₁.1 (Quiver.Hom.unop_inj (funext fun j => ?_)))
      by_cases hj : j = i
      · subst hj
        exact (cancel_mono ((sliceSelf j l).app x.unop).hom).1 h₂
      · exact (cancel_mono ((sliceOther i l ⟨j, hj⟩).app x.unop).hom).1 (congrFun h₁.2 ⟨j, hj⟩)
    · rintro ⟨⟨f, r⟩, ⟨k⟩⟩
      obtain ⟨g, hg⟩ := (Equiv.piSplitAt i fun j =>
        e.2.unop j ⟶ (sliceFunctor i l).obj x.unop j).surjective
          ⟨k.unop ≫ ((sliceSelf i l).app x.unop).inv,
            fun j => r j ≫ ((sliceOther i l j).app x.unop).inv⟩
      refine ⟨⟨f, Quiver.Hom.op g⟩, Prod.ext (ULift.ext _ _ (Prod.ext rfl (funext fun j => ?_)))
        (ULift.ext _ _ (Quiver.Hom.unop_inj ?_))⟩
      · exact ((Iso.eq_comp_inv _).1 (congrFun (Prod.ext_iff.1 hg).2 j))
      · exact ((Iso.eq_comp_inv _).1 (Prod.ext_iff.1 hg).1)
  have : ∀ e, IsIso ((splitArrow.{u} i e₀ l x).app e) := fun e => NatIso.isIso_of_isIso_app _
  exact NatIso.isIso_of_isIso_app _

/-- The splitting of arrows is natural in the simplex of the slice. -/
theorem map_comp_splitArrow {x x' : SimplexCategoryᵒᵖ} (u : x ⟶ x') :
    Functor.whiskerRight (corepresented.map.{u} ((sliceInclusion i e₀ l).map u)) discrete ≫
        splitArrow i e₀ l x =
      splitArrow i e₀ l x' ≫ ((otherDirections i e₀ l ⋙ discrete) ◁ Functor.whiskerLeft
        (direction E i) (Functor.whiskerRight (corepresented.map u) discrete)) := by
  refine NatTrans.ext (funext fun e => SSet.hom_ext fun q =>
    ConcreteCategory.hom_ext _ _ fun f => ?_)
  refine Prod.ext (ULift.ext _ _ (Prod.ext (Category.id_comp f.down.1) (funext fun j => ?_)))
    (ULift.ext _ _ (Quiver.Hom.unop_inj ?_))
  · refine (Category.assoc _ _ _).trans (congrArg (f.down.2.unop j ≫ ·) ?_)
    exact ((sliceOther i l j).hom.naturality u.unop).trans (Category.comp_id _)
  · refine (Category.assoc _ _ _).trans (Eq.trans (congrArg (f.down.2.unop i ≫ ·) ?_)
      (Category.assoc _ _ _).symm)
    exact (sliceSelf i l).hom.naturality u.unop

variable (i e₀ l G) in
/-- The simplicial space of a direction is the slice of the cobar resolution. -/
noncomputable def sliceSpaceIso : sliceSpace i e₀ l G ≅ sliceInclusion i e₀ l ⋙ cobar G :=
  NatIso.ofComponents
    (fun x => @asIso _ _ _ _ (HigherCat.coherentNat.precomp (splitArrow i e₀ l x) G)
      (isIso_precomp (splitArrow i e₀ l x) G))
    fun u => by
      refine (HigherCat.coherentNat.precomp_comp _ _ G).symm.trans
        (Eq.trans ?_ (HigherCat.coherentNat.precomp_comp _ _ G))
      exact congrArg (fun α => HigherCat.coherentNat.precomp α G) (map_comp_splitArrow u).symm

/-- The simplicial space of a direction is a complete Segal space when the slice is one. -/
theorem isCompleteSegalSpace_sliceSpace (hG : ∀ d, SSet.KanComplex (G.obj d))
    (h : IsCompleteSegalSpace (sliceInclusion i e₀ l ⋙ G)) :
    IsCompleteSegalSpace (sliceSpace i e₀ l G) := by
  refine IsCompleteSegalSpace.of_iso (sliceSpaceIso i e₀ l G).symm
    ((isCompleteSegalSpace_iff_of_isWeakEquivalence (Functor.whiskerLeft _ (cobar.unit G))
      (fun m => cobar.isWeakEquivalence_unit_app G _) (fun m => hG _)
        fun m => HigherCat.coherentNat.kanComplex_of_kanComplex hG).1 h)

end Checks.FunctorSpace
