/-
The arrows between two objects in the strings of length one.
-/
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.HoCatFamilies
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.StrictPart
import Canon.Lemmas.HigherCat.ComponentCategory
import Canon.Lemmas.HigherCat.LoopDelooping
import Canon.Lemmas.FurtherProofs.RelativeLoops.Proofs.Fibre

/-!
# Arrows between two objects as strings of length one

In the part of a 2-fold Segal space with a discrete space of objects the arrows between two objects
are the strings of length one with these ends. So their homotopy category is a full part of the
category of strings.

## Main definitions

* `FurtherProofs.CatC.HomCat S x y`, `StringCat S l`: the categories of arrows and of strings.
* `FurtherProofs.CatC.HomCat.toStringCat`: arrows as strings of length one.

## Main results

* `FurtherProofs.CatC.HomCat.full_and_faithful_toStringCat`
-/

open CategoryTheory Limits HigherCat Simplicial Opposite HigherCat.NUpleSimplicialSpace
  MonoidalCategory CartesianMonoidalCategory FurtherProofs.RelativeLoops

universe u

namespace FurtherProofs.CatC

variable {n : ℕ}

/-- The arrows between two objects, as points of the first level. -/
noncomputable def homToEdges {S : NUpleSimplicialSpace.{u} (n + 1)} (x y : S.Obj) :
    S.homSpace x y ⟶ S.curry.obj (op ⦋1⦌) :=
  hoPullbackFunctor.fst S.ends (lift (S.objPoint x) (S.objPoint y))

variable (X : NUpleSimplicialSpace.{u} (n + 1))

/-- The strings of length zero are the objects. -/
theorem exists_comp_objectsMap : ∃ r, r ≫ objectsMap X =
    (curryMap (strictPartι.app X)).app (op ⦋0⦌) :=
  exists_comp_eq_of_injective (fun k l => constSimplex_injective _ l) fun k l s => by
    obtain ⟨x, hx⟩ := exists_eq_constSimplex s
    exact ⟨x, hx.symm⟩

variable {X}

/-- The spaces of edges between two objects are pull-backs. -/
theorem isPullback_homSpace (x y : (strictPart.obj X).Obj) (M : (Fin n → SimplexCategory)ᵒᵖ) :
    IsPullback ((homToEdges x y).app M) (hoPullback.snd _ _) ((strictPart.obj X).ends.app M)
      ((lift ((strictPart.obj X).objPoint x) ((strictPart.obj X).objPoint y)).app M) := by
  obtain ⟨r, hr⟩ := exists_comp_objectsMap X
  have : Mono (r.app M) := by
    have h : Mono (r.app M ≫ (objectsMap X).app M) :=
      (congrArg (fun t => Mono (NatTrans.app t M)) hr).mpr
        (inferInstanceAs (Mono (discreteVertices X _).ι))
    exact mono_of_mono (r.app M) ((objectsMap X).app M)
  have h₀ : HasConstantPaths (((strictPart.obj X).curry.obj (op ⦋0⦌)).obj M) :=
    HasConstantPaths.of_mono (r.app M) (hasConstantPaths_discrete _)
  have h : HasConstantPaths (((strictPart.obj X).curry.obj (op ⦋0⦌) ⊗
      (strictPart.obj X).curry.obj (op ⦋0⦌)).obj M) := h₀.tensor h₀
  exact .of_iso_pullback ⟨h.hoPullback_condition _ _⟩ (pullbackIsoHoPullback h _ _).symm
    (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)

/-- The edges between two objects are the strings of length one with these ends. -/
theorem exists_isFibreOver_homToEdges : ∃ q : (strictPart.obj X).curry.obj (op ⦋1⦌) ⟶
    (Functor.const _).obj (discrete.obj (X.Obj × X.Obj)), ∀ x y : (strictPart.obj X).Obj,
      IsFibreOver q (x.1, y.1) (homToEdges x y) := by
  obtain ⟨r, hr⟩ := exists_comp_objectsMap X
  have hr' (M L s) : constSimplex X _ L ((r.app M).app L s) = s.1 :=
    congrArg (fun t => (t.app M).app L s) hr
  have inj (M L) : Function.Injective ((r.app M).app L) := fun s t h =>
    Subtype.ext (by rw [← hr', h, hr'])
  have pt (x : (strictPart.obj X).Obj) (M L t) :
      (r.app M).app L ((((strictPart.obj X).objPoint x).app M).app L t) = x.1 := by
    refine constSimplex_injective _ L ((hr' _ _ _).trans ?_)
    exact (ConcreteCategory.congr_hom
      ((X.map (toZero ((consFunctor n).obj (⦋0⦌, M.unop))).op).naturality
        (SimplexCategory.const L.unop ⦋0⦌ 0).op) x.1).symm
  refine ⟨(strictPart.obj X).ends ≫ (r ⊗ₘ r) ≫ { app := fun M => { app := fun L => 𝟙 _ } },
    fun x y => ?_⟩
  have sq M L := (Types.isPullback_iff _ _ _ _).1
    ((isPullback_homSpace x y M).map ((evaluation _ _).obj L))
  refine ⟨fun M L z z' h => (sq M L).2.1 _ _ ⟨h, point_obj_ext _ _⟩,
    fun M L z => ⟨?_, fun hz => ?_⟩⟩
  · rintro ⟨z, rfl⟩
    have h := congrArg (fun t => t z) (sq M L).1
    have h₀ := congrArg (fun t => (r.app M).app L (Prod.fst t)) h
    have h₁ := congrArg (fun t => (r.app M).app L (Prod.snd t)) h
    exact Prod.ext (h₀.trans (pt x M L _)) (h₁.trans (pt y M L _))
  · let t : (Δ[0] : SSet.{u}).obj L := SSet.stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0)
    exact ((sq M L).2.2 z t (Prod.ext (inj M L ((congrArg Prod.fst hz).trans (pt x M L t).symm))
      (inj M L ((congrArg Prod.snd hz).trans (pt y M L t).symm)))).imp fun _ => And.left

/-- The ends of an edge between two objects. -/
theorem objMap_ends_objMap_homToEdges {x y : (strictPart.obj X).Obj}
    (a : ((strictPart.obj X).homSpace x y).Obj) :
    objMap (strictPart.obj X).ends (objMap (homToEdges x y) a) =
      ((strictPart.obj X).objZero x, (strictPart.obj X).objZero y) := by
  have h {B : SSet.{u}} (b : B _⦋0⦌) : B.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op b = b := by
    simp [SimplexCategory.const_eq_id]
  refine (congrArg (fun t => t.app (op ⦋0⦌) a) (isPullback_homSpace x y _).w).trans ?_
  exact Prod.ext (h ((strictPart.obj X).objZero x)) (h ((strictPart.obj X).objZero y))

section HomCat

variable {S T : NUpleSimplicialSpace.{u} 2}

/-- The category of arrows between two objects. -/
abbrev HomCat (S : NUpleSimplicialSpace.{u} 2) (x y : S.Obj) : Type u :=
  hoCat (S.homSpace x y)

/-- The category of strings of length `l`. -/
abbrev StringCat (S : NUpleSimplicialSpace.{u} 2) (l : ℕ) : Type u :=
  hoCat (S.curry.obj (op ⦋l⦌))

/-- The functor on categories of arrows. -/
noncomputable def HomCat.map (f : S ⟶ T) (x y : S.Obj) :
    HomCat S x y ⥤ HomCat T (objMap f x) (objMap f y) :=
  hoCat.map (homSpaceMap f x y)

/-- The functor on categories of strings. -/
noncomputable def StringCat.map (f : S ⟶ T) (l : ℕ) : StringCat S l ⥤ StringCat T l :=
  hoCat.map ((curryMap f).app (op ⦋l⦌))

/-- Arrows as strings of length one. -/
noncomputable def HomCat.toStringCat (x y : S.Obj) : HomCat S x y ⥤ StringCat S 1 :=
  hoCat.map (homToEdges x y)

/-- Arrows as strings of length one, naturally. -/
theorem HomCat.map_comp_toStringCat (f : S ⟶ T) (x y : S.Obj) :
    HomCat.map f x y ⋙ HomCat.toStringCat _ _ = HomCat.toStringCat x y ⋙ StringCat.map f 1 :=
  (hoCat.map_comp _ _).symm.trans ((congrArg hoCat.map
    (hoPullbackFunctor.map_fst _ _ _ _ _)).trans (hoCat.map_comp _ _))

/-- A string of length one with given ends is an arrow. -/
theorem HomCat.exists_toStringCat_obj_eq {x y : S.Obj} {p : StringCat S 1}
    (h : objMap S.ends p.as = (S.objZero x, S.objZero y)) :
    ∃ a, (HomCat.toStringCat x y).obj a = p := by
  let a : mapSpace S.zeroSlice (S.objZero x) (S.objZero y) _⦋0⦌ :=
    mapSpace.point S.zeroSlice p.as (congrArg Prod.fst h) (congrArg Prod.snd h)
  refine ⟨hoCat.mk a, congrArg hoCat.mk ?_⟩
  have h {X Y Z : SSet.{u}} {a : Δ[0] ⟶ X} {b : Δ[0] ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
      (w : a ≫ f = b ≫ g) : (hoPullback.fst f g).app (op ⦋0⦌)
        (SSet.yonedaEquiv (hoPullback.lift w)) = SSet.yonedaEquiv a := by
    rw [← SSet.yonedaEquiv_comp, hoPullback.lift_fst]
  exact (h _).trans (SSet.yonedaEquiv_const _)

/-- The arrows between two objects are a full part of the strings of length one. -/
theorem HomCat.full_and_faithful_toStringCat {X : NUpleSimplicialSpace.{u} 2}
    (hf : HasVertexFibrations X) (hX : IsNFoldSegal X) (x y : (strictPart.obj X).Obj) :
    (HomCat.toStringCat x y).Full ∧ (HomCat.toStringCat x y).Faithful := by
  obtain ⟨q, hq⟩ := exists_isFibreOver_homToEdges (X := X)
  have hS := isNFoldSegal_strictPart hf hX
  refine full_and_faithful_hoCat_map _ (isSegalSpace_zeroSlice_of_isNFoldSegal (hS.homSpace x y))
    (isSegalSpace_zeroSlice_of_isNFoldSegal (hS.curry_obj ⦋1⦌)) fun a b => ?_
  have := (hq x y).isIso_homSpaceMap a b
  exact isWeakEquivalence_of_isIso ((homSpaceMap _ a b).app _)

end HomCat

end FurtherProofs.CatC
