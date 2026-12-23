/-
The map of nerves given by fully faithful functors of strings.
-/
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.NerveArrows
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.NerveLift
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.Truncated.Lifted
import Canon.Lemmas.FurtherTheory.FusionLoops.Segal.DwyerKan

/-!
# Fully faithful maps to the nerve of a larger universe

Functors from the categories of strings of a small diagram to those of a diagram of the next
universe give a map of nerves. It is fully faithful as soon as the functors are equivalences on the
strings with given ends.

## Main results

* `FurtherProofs.CatC.isWeakEquivalence_coreNerveLift`: an equivalence of categories of two
  universes gives a weak equivalence of the nerves of the groupoids of chains.
* `FurtherProofs.CatC.isDwyerKanEquivalence_homSpaceMap_nerveLift`
-/

open CategoryTheory HigherCat Simplicial Opposite HigherCat.NUpleSimplicialSpace
  BraidedDualizability.BrTensModel.Universe CobordismLurie.AnyUniverse FurtherProofs.TVRT

open TensorCat.TCPresentation (homSpaceArrow)

universe w

noncomputable section

namespace FurtherProofs.CatC

section Chains

/-- A map with composites on both sides that are weak equivalences is one. -/
theorem isWeakEquivalence_of_comp_comp {X Y : SSet.{w}} {f : X ⟶ Y} {g : Y ⟶ X}
    (h₁ : IsWeakEquivalence (f ≫ g)) (h₂ : IsWeakEquivalence (g ≫ f)) : IsWeakEquivalence f := by
  intro W _
  have h₁ := h₁ W
  have h₂ := h₂ W
  rw [HomotopyClass.precomp_comp] at h₁ h₂
  exact ⟨h₂.1.of_comp, h₁.2.of_comp⟩

/-- An equivalence of categories, on the nerves of the groupoids of chains. -/
theorem isWeakEquivalence_coreNerve_map {A B : Cat.{w, w}} (F : A ⥤ B) [F.IsEquivalence]
    (a : SimplexCategoryᵒᵖ) :
    IsWeakEquivalence (coreNerve.{w}.map (X := (A, a)) (Y := (B, a)) (F.toCatHom, 𝟙 a)) := by
  let G := F.mapComposableArrows a.unop.len
  have : G.IsEquivalence := inferInstanceAs ((Functor.whiskeringRight _ _ _).obj F).IsEquivalence
  have : G.core.IsEquivalence := inferInstanceAs G.asEquivalence.core.functor.IsEquivalence
  exact (Bridge.isWeakEquivalence_iff _).1 (isWeakEquivalence_nerveMap G.core)

/-- An equivalence of categories of two universes, on the nerves of the groupoids of chains. -/
theorem isWeakEquivalence_coreNerveLift {A : Cat.{0, 0}} {B : Cat.{1, 1}} (F : A ⥤ B)
    [F.IsEquivalence] (a : SimplexCategoryᵒᵖ) : IsWeakEquivalence (coreNerveLift F a) := by
  let g : coreNerve.{1}.obj (B, a) ⟶ SSet.uliftFunctor.{1, 0}.obj (coreNerve.{0}.obj (A, a)) :=
    { app := fun l => ↾fun s => ULift.up ((show ComposableArrows (Core (ComposableArrows B
        a.unop.len)) l.unop.len from s) ⋙ (F.inv.mapComposableArrows a.unop.len).core)
      naturality := fun _ _ _ => rfl }
  refine isWeakEquivalence_of_comp_comp (g := g) ?_ ?_
  · exact CobordismGeneral.Localisation.isWeakEquivalence_uliftFunctor_map
      (isWeakEquivalence_coreNerve_map (F ⋙ F.inv) a)
  · exact isWeakEquivalence_coreNerve_map (F.inv ⋙ F) a

end Chains

section Points

variable {C : SimplexCategoryᵒᵖ ⥤ Cat.{w, w}}

/-- Every object of the space of a simplicial category is a point. -/
theorem exists_eq_point (z : (columnNerve.obj C).Obj) : ∃ x, point C x = z :=
  ⟨((show ComposableArrows (Core (ComposableArrows (C.obj (op ⦋0⦌)) 0)) 0 from z).obj 0).of.obj 0,
    ComposableArrows.ext₀ (congrArg Core.mk (ComposableArrows.ext₀ rfl))⟩

/-- Over a discrete category of points an arrow is known by its edge. -/
theorem mono_homSpaceArrow [Quiver.IsThin (C.obj (op ⦋0⦌))]
    (hd : ∀ x y : C.obj (op ⦋0⦌), (x ⟶ y) → x = y) (x y : C.obj (op ⦋0⦌))
    (K : (Fin 1 → SimplexCategory)ᵒᵖ) :
    Mono ((homSpaceArrow (columnNerve.obj C) (point C x) (point C y)).app K) := by
  have := isIso_edgesMap hd x y
  have h := NatTrans.congr_app ((IsIso.eq_inv_comp (edgesMap x y)).2 (edgesMap_homSpaceArrow x y)) K
  have : Mono ((chainNerve.map (stringsIncl ![x, y]) ≫ (levelIso C (op ⦋1⦌)).hom).app K) :=
    (NatTrans.mono_iff_mono_app _).2 fun _ => (mono_iff_injective _).2 (stringsIncl_injective _)
  rw [h]
  exact mono_comp ((inv (edgesMap x y)).app K) _

end Points

/-- The edges under the images of arrows. -/
private theorem homSpaceMapOfEq_homSpaceArrow {n : ℕ} {X Y : NUpleSimplicialSpace.{w} (n + 1)}
    (f : X ⟶ Y) {x y : X.Obj} {x' y' : Y.Obj} (hx : objMap f x = x') (hy : objMap f y = y')
    (K : (Fin n → SimplexCategory)ᵒᵖ) :
    (homSpaceMapOfEq f hx hy).app K ≫ (homSpaceArrow Y x' y').app K =
      (homSpaceArrow X x y).app K ≫ f.app (op ((consFunctor n).obj (⦋1⦌, K.unop))) := by
  subst hx hy
  exact homSpaceMap_app_comp_fst f x y K

section Arrows

variable {Q : SegalGamma × SimplexCategoryᵒᵖ ⥤ Cat.{0, 0}}
  {Q' : SegalGamma × SimplexCategoryᵒᵖ ⥤ Cat.{1, 1}} {J : ∀ p, Q.obj p ⥤ Q'.obj p}
  (hJ : ∀ {p p' : SegalGamma × SimplexCategoryᵒᵖ} (f : p ⟶ p'),
    (Q.map f).toFunctor ⋙ J p' = J p ⋙ (Q'.map f).toFunctor) (m : SegalGamma)

/-- The functor on the edges with given ends. -/
def edgesFunctor (x y : Q.obj (m, op ⦋0⦌)) : Strings (C := (Functor.curry.obj Q).obj m) ![x, y] ⥤
    Strings (C := column Q' m) ![(J (m, op ⦋0⦌)).obj x, (J (m, op ⦋0⦌)).obj y] :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ J (m, op ⦋1⦌)) fun s i => by
    have h := Functor.congr_obj (hJ ((𝟙 m, (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op) :
      (m, op ⦋1⦌) ⟶ (m, op ⦋0⦌))) s.obj
    refine h.symm.trans ((congrArg (J (m, op ⦋0⦌)).obj (s.property i)).trans ?_)
    fin_cases i <;> rfl

/-- Fully faithful functors of strings with all strings between images in their image are
equivalences on the edges with given ends. -/
theorem isEquivalence_edgesFunctor {x y : Q.obj (m, op ⦋0⦌)}
    (hb : ∀ s s' : Strings (C := (Functor.curry.obj Q).obj m) ![x, y],
      Function.Bijective fun u : s.obj ⟶ s'.obj => (J (m, op ⦋1⦌)).map u)
    (he : ∀ e : Strings (C := column Q' m) ![(J (m, op ⦋0⦌)).obj x, (J (m, op ⦋0⦌)).obj y],
      ∃ s : Strings (C := (Functor.curry.obj Q).obj m) ![x, y],
        Nonempty ((J (m, op ⦋1⦌)).obj s.obj ≅ e.obj)) :
    (edgesFunctor hJ m x y).IsEquivalence where
  faithful := ⟨fun {s s'} _ _ h => InducedCategory.hom_ext ((hb s s').1 (congrArg (·.hom) h))⟩
  full := ⟨fun {s s'} v => by
    obtain ⟨u, hu⟩ := (hb s s').2 v.hom
    exact ⟨⟨u⟩, InducedCategory.hom_ext hu⟩⟩
  essSurj := ⟨fun e => by
    obtain ⟨s, ⟨i⟩⟩ := he e
    exact ⟨s, ⟨ObjectProperty.isoMk _ i⟩⟩⟩

/-- The map of nerves over one finite pointed set. -/
abbrev nerveLiftApp : columnNerve.obj ((Functor.curry.obj Q).obj m) ⋙ SSet.uliftFunctor.{1, 0} ⟶
    columnNerve.obj (column Q' m) :=
  (nerveLift J hJ).app m

theorem objMap_nerveLiftApp (x : Q.obj (m, op ⦋0⦌)) :
    objMap (nerveLiftApp hJ m) (ULift.up (point ((Functor.curry.obj Q).obj m) x)) =
      point (column Q' m) ((J (m, op ⦋0⦌)).obj x) :=
  ComposableArrows.ext₀ (congrArg Core.mk (ComposableArrows.ext₀ rfl))

variable [Quiver.IsThin (Q.obj (m, op ⦋0⦌))] [Quiver.IsThin (Q'.obj (m, op ⦋0⦌))]
  (hd : ∀ x y : Q.obj (m, op ⦋0⦌), (x ⟶ y) → x = y)
  (hd' : ∀ x y : Q'.obj (m, op ⦋0⦌), (x ⟶ y) → x = y) (x y : Q.obj (m, op ⦋0⦌))
  (K : (Fin 1 → SimplexCategory)ᵒᵖ)

include hd'

/-- On the edges with given ends, the map of nerves is given by the functor on these. -/
theorem edgesMap_nerveLiftApp :
    SSet.uliftFunctor.{1, 0}.map ((edgesMap (C := (Functor.curry.obj Q).obj m) x y).app K) ≫
        (homSpaceTo (𝟙 _) _ _).app K ≫ (homSpaceMapOfEq (nerveLiftApp hJ m)
          (objMap_nerveLiftApp hJ m x) (objMap_nerveLiftApp hJ m y)).app K =
      coreNerveLift (A := Cat.of (Strings (C := (Functor.curry.obj Q).obj m) ![x, y]))
          (B := Cat.of (Strings (C := column Q' m)
            ![(J (m, op ⦋0⦌)).obj x, (J (m, op ⦋0⦌)).obj y])) (edgesFunctor hJ m x y)
            (op (K.unop 0)) ≫
        (edgesMap (C := column Q' m) ((J (m, op ⦋0⦌)).obj x) ((J (m, op ⦋0⦌)).obj y)).app K := by
  have := mono_homSpaceArrow (C := column Q' m) hd' ((J (m, op ⦋0⦌)).obj x)
    ((J (m, op ⦋0⦌)).obj y) K
  have h₁ := homSpaceMapOfEq_homSpaceArrow (nerveLiftApp hJ m) (objMap_nerveLiftApp hJ m x)
    (objMap_nerveLiftApp hJ m y) K
  have h₂ := homSpaceTo_fst (𝟙 _) (point ((Functor.curry.obj Q).obj m) x)
    (point ((Functor.curry.obj Q).obj m) y) K
  have h₃ := NatTrans.congr_app (edgesMap_homSpaceArrow (C := (Functor.curry.obj Q).obj m) x y) K
  have h₄ := NatTrans.congr_app (edgesMap_homSpaceArrow (C := column Q' m)
    ((J (m, op ⦋0⦌)).obj x) ((J (m, op ⦋0⦌)).obj y)) K
  refine (cancel_mono ((homSpaceArrow (columnNerve.obj (column Q' m))
    (point _ ((J (m, op ⦋0⦌)).obj x)) (point _ ((J (m, op ⦋0⦌)).obj y))).app K)).1 ?_
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₁).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h₂))))).trans ?_
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) ((Functor.map_comp _ _ _).symm.trans
      (congrArg SSet.uliftFunctor.{1, 0}.map h₃)))))).trans
        (Eq.trans ?_ (congrArg (_ ≫ ·) h₄).symm)
  rfl

include hd

/-- Equivalences on the edges with given ends give weak equivalences of spaces of arrows. -/
theorem isWeakEquivalence_homSpaceMap_nerveLiftApp (he : (edgesFunctor hJ m x y).IsEquivalence) :
    IsWeakEquivalence ((homSpaceMap (nerveLiftApp hJ m) (ULift.up (point _ x))
      (ULift.up (point _ y))).app K) := by
  have key {x' y' : (columnNerve.obj (column Q' m)).Obj}
      (hx : objMap (nerveLiftApp hJ m) (ULift.up (point _ x)) = x')
      (hy : objMap (nerveLiftApp hJ m) (ULift.up (point _ y)) = y')
      (h : IsWeakEquivalence ((homSpaceMapOfEq (nerveLiftApp hJ m) hx hy).app K)) :
      IsWeakEquivalence ((homSpaceMap (nerveLiftApp hJ m) (ULift.up (point _ x))
        (ULift.up (point _ y))).app K) := by
    subst hx hy
    exact h
  refine key (objMap_nerveLiftApp hJ m x) (objMap_nerveLiftApp hJ m y) ?_
  have := isIso_edgesMap (C := (Functor.curry.obj Q).obj m) hd x y
  have := isIso_edgesMap (C := column Q' m) hd' ((J (m, op ⦋0⦌)).obj x) ((J (m, op ⦋0⦌)).obj y)
  have hi := (NatTrans.isIso_iff_isIso_app _).1 (isIso_homSpaceTo
    (𝟙 (columnNerve.obj ((Functor.curry.obj Q).obj m) ⋙ SSet.uliftFunctor.{1, 0})) (point _ x)
      (point _ y)) K
  have h₁ := (@isWeakEquivalence_coreNerveLift (Cat.of (Strings (C := (Functor.curry.obj Q).obj m)
    ![x, y])) (Cat.of (Strings (C := column Q' m) ![(J (m, op ⦋0⦌)).obj x,
      (J (m, op ⦋0⦌)).obj y])) (edgesFunctor hJ m x y) he (op (K.unop 0))).comp
        (isWeakEquivalence_of_isIso ((edgesMap (C := column Q' m) ((J (m, op ⦋0⦌)).obj x)
          ((J (m, op ⦋0⦌)).obj y)).app K))
  have h₂ := IsWeakEquivalence.of_comp_left (isWeakEquivalence_of_isIso _)
    ((congrArg IsWeakEquivalence (edgesMap_nerveLiftApp hJ m hd' x y K)).mpr h₁)
  have h₃ := IsWeakEquivalence.of_comp_left (@isWeakEquivalence_of_isIso _ _ _ hi) h₂
  exact h₃

end Arrows

/-- **The map of nerves** given by functors of strings is fully faithful when these are fully
faithful on the strings with given ends and reach all strings between images. -/
theorem isDwyerKanEquivalence_homSpaceMap_nerveLift
    {Q : SegalGamma × SimplexCategoryᵒᵖ ⥤ Cat.{0, 0}}
    {Q' : SegalGamma × SimplexCategoryᵒᵖ ⥤ Cat.{1, 1}} {J : ∀ p, Q.obj p ⥤ Q'.obj p}
    (hJ : ∀ {p p' : SegalGamma × SimplexCategoryᵒᵖ} (f : p ⟶ p'),
      (Q.map f).toFunctor ⋙ J p' = J p ⋙ (Q'.map f).toFunctor) (m : SegalGamma)
    [IsDiscrete (Q.obj (m, op ⦋0⦌))] [IsDiscrete (Q'.obj (m, op ⦋0⦌))]
    (hb : ∀ {x y : Q.obj (m, op ⦋0⦌)} (s s' : Strings (C := (Functor.curry.obj Q).obj m) ![x, y]),
      Function.Bijective fun u : s.obj ⟶ s'.obj => (J (m, op ⦋1⦌)).map u)
    (he : ∀ (x y : Q.obj (m, op ⦋0⦌))
      (e : Strings (C := column Q' m) ![(J (m, op ⦋0⦌)).obj x, (J (m, op ⦋0⦌)).obj y]),
      ∃ s : Strings (C := (Functor.curry.obj Q).obj m) ![x, y],
        Nonempty ((J (m, op ⦋1⦌)).obj s.obj ≅ e.obj))
    (x y : ((CobordismLurie.liftGamma.{1} (Functor.curry.obj Q ⋙ columnNerve)).obj m).Obj) :
    IsDwyerKanEquivalence (homSpaceMap ((nerveLift J hJ).app m) x y) := by
  have : Quiver.IsThin (Q.obj (m, op ⦋0⦌)) := fun _ _ => inferInstance
  have : Quiver.IsThin (Q'.obj (m, op ⦋0⦌)) := fun _ _ => inferInstance
  obtain ⟨x⟩ := x
  obtain ⟨y⟩ := y
  obtain ⟨x, rfl⟩ := exists_eq_point x
  obtain ⟨y, rfl⟩ := exists_eq_point y
  have kX (M) : SSet.KanComplex ((columnNerve.obj ((Functor.curry.obj Q).obj m) ⋙
      SSet.uliftFunctor.{1, 0}).obj M) :=
    @CobordismGeneral.Localisation.kanComplex_ulift.{1} _
      (kanComplex_coreNerve (Q.obj (m, op (M.unop 0)), op (M.unop 1)))
  have kY (M) : SSet.KanComplex ((columnNerve.obj (column Q' m)).obj M) :=
    kanComplex_coreNerve (Q'.obj (m, op (M.unop 0)), op (M.unop 1))
  exact FurtherTheory.FusionLoops.HigherCat.isDwyerKanEquivalence_of_forall_isWeakEquivalence
    (homSpaceMap (nerveLiftApp hJ m) (ULift.up (point _ x)) (ULift.up (point _ y)))
    (fun K => kanComplex_homSpace_obj kX _ _ K) (fun K => kanComplex_homSpace_obj kY _ _ K)
    fun K => isWeakEquivalence_homSpaceMap_nerveLiftApp hJ m (fun _ _ => IsDiscrete.eq_of_hom)
      (fun _ _ => IsDiscrete.eq_of_hom) x y K (isEquivalence_edgesFunctor hJ m hb (he x y))

end FurtherProofs.CatC
