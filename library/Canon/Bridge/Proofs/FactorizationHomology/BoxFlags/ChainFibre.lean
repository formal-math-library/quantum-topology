import Canon.Bridge.Proofs.FactorizationHomology.BoxFlags.Theta
import Canon.Bridge.Proofs.InfinityCat.ChainColimit.LevelShapes
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.NerveFunctor
import Mathlib.CategoryTheory.Core

/-!
# Chains of families of boxes of a given shape

Chains of families of boxes, with renumbering transformations between them, lie over the groupoid
of chains of pointed finite sets, isomorphisms lift, and the part over a chain is equivalent to
the order of flags of its forest.

## Main definitions

* `FactorizationHomology.chainShape`: the functor to the groupoid of shapes.
* `FactorizationHomology.flagFibre`: flags as chains of their shape.

## Main results

* `FactorizationHomology.liftsIsos_chainShape`
* `FactorizationHomology.isEquivalence_flagFibre`
-/

open CategoryTheory SSet Simplicial Opposite InfinityCat

noncomputable section

namespace FactorizationHomology

variable {n k : ℕ}

namespace BoxTuple

variable (n) in
/-- Families of boxes over pointed finite sets. -/
def indexFunctor : BoxTuple n ⥤ FinPtd.{0} where
  obj U := FinPtd.of U.card
  map f := f.1
  map_id _ := rfl
  map_comp _ _ := rfl

/-- A renumbering lies over an isomorphism. -/
theorem isIso_indexFunctor_map {U V : BoxTuple n} {f : U ⟶ V} (hf : reindexing f) :
    IsIso ((indexFunctor n).map f) := by
  obtain ⟨e, he⟩ := hf
  refine ⟨(fun b => some (e.symm b) : FinPtd.of.{0} V.card ⟶ FinPtd.of.{0} U.card), ?_, ?_⟩
  · refine funext fun a => ?_
    show (f.1 a).bind (fun b => some (e.symm b)) = some a
    exact (congrArg (Option.bind · _) (he a)).trans (congrArg some (e.symm_apply_apply a))
  · refine funext fun b => ?_
    show (some (e.symm b)).bind f.1 = some b
    exact (he _).trans (congrArg some (e.apply_symm_apply b))

end BoxTuple

/-- The groupoid of shapes of chains of a length. -/
abbrev ChainShapes (k : ℕ) : Type :=
  CategoryTheory.Core (ComposableArrows FinPtd.{0} k)

variable (n k) in
/-- Chains of families of boxes over their shapes. -/
abbrev chainShape : Canon.ChainLevel (BoxTuple.reindexing (n := n)) k ⥤ ChainShapes k :=
  Canon.ChainLevel.shape (BoxTuple.indexFunctor n) (fun _ _ _ => BoxTuple.isIso_indexFunctor_map) k

/-- Isomorphisms of index sets lift to renumberings. -/
theorem liftsIsosIn_indexFunctor :
    Canon.ChainLevel.LiftsIsosIn (BoxTuple.reindexing (n := n)) (BoxTuple.indexFunctor n) := by
  intro U X e
  obtain ⟨E, hE⟩ := ChainLevels.exists_equiv_of_isIso e.hom
  exact ⟨_, BoxTuple.renumber U E, rfl, ⟨E, fun _ => rfl⟩, ⟨E.symm, fun _ => rfl⟩,
    (Category.comp_id _).trans (funext fun a => (hE a).symm)⟩

/-- Isomorphisms of shapes lift to renumberings. -/
theorem liftsIsos_chainShape : (chainShape n k).LiftsIsos :=
  Canon.ChainLevel.liftsIsos_shape _ liftsIsosIn_indexFunctor k

variable {x : ComposableArrows FinPtd.{0} k}

/-- A flag gives morphisms of families of boxes between its levels. -/
theorem isHom_flag (z : ((chainForest x).freeShape n).Flag) {r r' : Fin (k + 1)} (h : r ≤ r') :
    BoxTuple.IsHom (⟨(x.obj r).card, fun a => z.1 ⟨r, a⟩⟩ : BoxTuple n)
      ⟨(x.obj r').card, fun a => z.1 ⟨r', a⟩⟩ (chainMap x h) := by
  have := ChainLevels.isHom_cross ((BoxForest.carries_one_iff _ z.1).2 z.2) le_rfl h
  simpa [ChainLevels.levelTuple, BoxForest.toRoot_one, BoxTuple.IsHom, BoxTuple.box,
    BoxTuple.card] using this

/-- The chain of families of boxes of a flag. -/
def flagChain (z : ((chainForest x).freeShape n).Flag) : ComposableArrows (BoxTuple n) k where
  obj r := ⟨(x.obj r).card, fun a => z.1 ⟨r, a⟩⟩
  map h := ⟨chainMap x (leOfHom h), isHom_flag z (leOfHom h)⟩
  map_id r := BoxTuple.hom_ext (chainMap_self x r le_rfl)
  map_comp f g := BoxTuple.hom_ext (funext fun a =>
    chainMap_comp x (leOfHom f) (leOfHom g) a)

variable (n x) in
/-- Flags as chains of families of boxes with refining transformations. -/
def flagLevel : ((chainForest x).freeShape n).Flag ⥤
    Canon.ChainLevel (BoxTuple.reindexing (n := n)) k where
  obj z := ⟨flagChain z⟩
  map {z z'} h :=
    ⟨{ app := fun r => ⟨some, BoxTuple.isHom_refine fun a => leOfHom h ⟨r, a⟩⟩
       naturality := fun r r' f => BoxTuple.hom_ext (funext fun a => by
        show (chainMap x (leOfHom f) a).bind some = chainMap x (leOfHom f) a
        simp) },
      fun _ => ⟨Equiv.refl _, fun _ => rfl⟩⟩
  map_id _ := WideSubcategory.hom_ext _ (NatTrans.ext (funext fun _ => rfl))
  map_comp _ _ := WideSubcategory.hom_ext _ (NatTrans.ext (funext fun _ => rfl))

variable (n x) in
/-- Chains of flags lie over their shape. -/
theorem flagLevel_comp_chainShape :
    flagLevel n x ⋙ chainShape n k = (Functor.const _).obj ⟨x⟩ := by
  refine CategoryTheory.Functor.ext (fun z => rfl) fun z z' h => ?_
  refine CoreHom.ext (Iso.ext (NatTrans.ext (funext fun r => ?_)))
  rfl

variable (n x) in
/-- Flags as the chains of their shape. -/
def flagFibre : ((chainForest x).freeShape n).Flag ⥤ (chainShape n k).Fiber ⟨x⟩ :=
  Functor.Fiber.inducedFunctor (flagLevel_comp_chainShape n x)

instance : (flagFibre n x).Faithful where
  map_injective _ := Subsingleton.elim _ _

instance : (flagFibre n x).Full where
  map_surjective {z z'} φ := by
    have := φ.2
    have hφ := CategoryTheory.IsHomLift.fac' (chainShape n k) (𝟙 (⟨x⟩ : ChainShapes k)) φ.1
    have hind : ∀ r a, (φ.1.hom.app r).1 a = some a := fun r a => by
      have h := congrFun (congrArg (fun i => i.hom.app r) (congrArg CoreHom.iso hφ)) a
      simp [Canon.ChainLevel.eqToHom_core, eqToHom_app] at h
      exact h
    have hle : z ≤ z' := fun ⟨r, a⟩ => (φ.1.hom.app r).2.1 a a (hind r a)
    exact ⟨homOfLE hle, Functor.Fiber.hom_ext (WideSubcategory.hom_ext _
      (NatTrans.ext (funext fun r => BoxTuple.hom_ext (funext fun a => (hind r a).symm))))⟩

/-- Every chain of a shape comes from a flag. -/
theorem exists_flagFibre_obj_eq (c : (chainShape n k).Fiber ⟨x⟩) :
    ∃ z, (flagFibre n x).obj z = c := by
  obtain ⟨c, hc⟩ := c
  obtain rfl : c.obj ⋙ BoxTuple.indexFunctor n = x := congrArg CategoryTheory.Core.of hc
  refine ⟨⟨fun p => (c.obj.obj p.1).box p.2, ⟨fun p q h => ?_, fun p p' hs hne => ?_,
    fun _ => Set.subset_univ _⟩⟩, Subtype.ext (WideSubcategory.ext ?_)⟩
  · obtain ⟨-, hle, h⟩ := chainParent_eq_some _ h
    exact (c.obj.map (homOfLE hle)).2.1 _ _ h
  · obtain ⟨q, hq, hq'⟩ := hs
    obtain ⟨h₁, hle, hm⟩ := chainParent_eq_some _ hq
    obtain ⟨h₂, hle', hm'⟩ := chainParent_eq_some _ hq'
    obtain ⟨r, a⟩ := p
    obtain ⟨r', a'⟩ := p'
    obtain rfl : r = r' := Fin.ext (by simp only at h₁ h₂; omega)
    exact (c.obj.map (homOfLE hle)).2.2 a a' q.2 hm hm' fun e => hne (by rw [e])
  · refine CategoryTheory.Functor.ext (fun r => rfl) fun r r' f => ?_
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact BoxTuple.hom_ext rfl

instance : (flagFibre n x).EssSurj where
  mem_essImage c := by
    obtain ⟨z, rfl⟩ := exists_flagFibre_obj_eq c
    exact ⟨z, ⟨Iso.refl _⟩⟩

/-- Flags are equivalent to the chains of their shape. -/
theorem isEquivalence_flagFibre : (flagFibre n x).IsEquivalence where

/-- So their nerves are weakly equivalent. -/
theorem isWeakEquivalence_nerveMap_flagFibre :
    Canon.IsWeakEquivalence (nerveMap (flagFibre n x)) :=
  have := isEquivalence_flagFibre (n := n) (x := x)
  Canon.IsWeakEquivalence.of_homotopy_inverse _ (nerveMap (flagFibre n x).inv)
    (SSet.NerveFunctor.nerveHomotopy (flagFibre n x).asEquivalence.unitIso.inv)
    (SSet.NerveFunctor.nerveHomotopy (flagFibre n x).asEquivalence.counitIso.hom)

end FactorizationHomology

end
