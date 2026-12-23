import Canon.HigherFusion.FusionTwo.Classification.SVectNondegenerate
import Canon.HigherFusion.FusionTwo.Classification.WittVertices
import Canon.Lemmas.HigherFusion.FusionTwo.WittContextUnits
import Mathlib.CategoryTheory.Category.Cat

/-!
# The Witt space of braided fusion categories over super vector spaces

The 4-groupoid `Witt(sVect)` is the realisation of the simplicial category of strings of Witt
equivalences: its space of `n`-simplices is the classifying space of the category of these strings
on `n + 1` objects.  Realisation is the diagonal simplicial set, and precomposition with the parity
makes it a superspace.  The strings on one object map to `BMF1C^ndeg(sVect)` by taking endomorphisms
of the unit, and into the Witt space as its vertices.

## Main definitions

* `HigherFusion.witt k`: the superspace `Witt(sVect)`.
* `HigherFusion.wittClass k`: the map of superspaces from the contexts on one object to it.
* `HigherFusion.omega k`: the map of superspaces from the contexts on one object to
  `BMF1C^ndeg(sVect)`.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite

namespace HigherFusion

variable (k : Type u) [Field k]

namespace WittContext

variable {k}

/-- A simplex of the diagonal is restricted along `φ` by restricting the string and each of its
contexts. -/
def restrictString {m n : SimplexCategory} (φ : m ⟶ n)
    (x : ComposableArrows (WittContext.{u, u} k n.len) n.len) :
    ComposableArrows (WittContext.{u, u} k m.len) m.len :=
  φ.toOrderHom.monotone.functor ⋙ x ⋙ ((WittContext k).map φ.op).toFunctor

/-- The diagonal simplicial set of the nerves of the categories of Morita contexts: an
`n`-simplex is a string of `n` weak equivalences of contexts on `n + 1` objects. -/
def diagonal : SSet.{u + 1} where
  obj n := ComposableArrows (WittContext.{u, u} k n.unop.len) n.unop.len
  map φ := ↾(restrictString φ.unop)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Restriction commutes with the action of an element of `ℤ/2`. -/
theorem reindex_map_pow {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1)) (z : Parity.{u + 1})
    (X : WittContext.{u, u} k n) :
    (WittContext.reindex f).map ((parityAction n).pow z X) =
      (parityAction m).pow z ((WittContext.reindex f).obj X) := by
  unfold IdInvolution.pow
  split
  · exact (WittContext.reindex f).map_id X
  · rfl

/-- The action of `Bℤ/2` on the diagonal: entry by entry, by the parity. -/
noncomputable abbrev diagonalModObj : ModObj BZTwo.{u + 1}.X (diagonal (k := k)) where
  smul :=
    { app := fun n => ↾fun x => Functor.prod' x.1 x.2 ⋙ (parityAction n.unop.len).actFunctor
      naturality := fun n m φ => by
        ext x
        refine CategoryTheory.Functor.ext (fun _ => rfl) fun i j f => ?_
        refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
        refine Eq.trans ?_ ((WittContext.reindex φ.unop.toOrderHom).map_comp _ _).symm
        exact congrArg (_ ≫ ·) (reindex_map_pow _ _ _).symm }
  one_smul := by
    ext n x
    exact CategoryTheory.Functor.ext (fun _ => rfl) fun i j f =>
      ((congrArg (_ ≫ ·) ((parityAction n.unop.len).pow_one _)).trans (Category.comp_id _)).trans
        ((Category.id_comp _).trans (Category.comp_id _)).symm
  mul_smul := by
    ext n x
    exact CategoryTheory.Functor.ext (fun _ => rfl) fun i j f =>
      ((congrArg (_ ≫ ·) ((parityAction n.unop.len).pow_mul _ _ _)).trans
        (Category.assoc _ _ _).symm).trans ((Category.id_comp _).trans (Category.comp_id _)).symm

end WittContext

/-- The Witt space over super vector spaces, `Witt(sVect)`: its points are braided fusion
categories whose Müger centre is identified with `sVect` and its paths come from Witt
equivalences over `sVect`, with `Aut^br(sVect)` acting by precomposing the identifications of
Müger centres with `sVect`.  An `n`-simplex is a string of `n` weak equivalences between strings of
`n` Witt equivalences, on `n + 1` objects; a vertex is a braided fusion category, given by a linear
Gray monoid of modules over it.

It is the homotopy fibre at `sVect` of the map that sends a braided multifusion category to its
Müger centre, on the space of all of these categories and their Witt equivalences:
`FurtherNotions.MugerFibre.isHomotopyPullback_witt`.  Over an algebraically closed field of
characteristic zero its paths between two braided fusion categories are the Witt equivalences, with
all their higher morphisms: `HigherFusion.WittContext.isWeakEquivalence_toPath`.  Loops at `sVect`
contract: `HigherFusion.WittContext.subsingleton_fundamentalGroup_witt_superContext`.

See more: dhjnppry-classification-fusion-2 p.9
See more: dhjnppry-classification-fusion-2 p.45
See more: dhjnppry-classification-fusion-2 p.55
Convention: the 4-groupoid is given as a space, the realisation of the simplicial space of `n + 1` objects with coherent Witt equivalences between them: the Čech nerve of its surjection from the vertices; module 2-categories are semistrict models up to completion; any field, the source's being ℂ. -/
noncomputable def witt : Superspace.{u + 1} :=
  { X := WittContext.diagonal (k := k), mod := WittContext.diagonalModObj }

/-- The map `[-]` to the Witt space: a string of contexts on one object is sent to the string of
constant contexts, so an `sVect`-nondegenerate braided fusion category to the vertex it is.  Over an
algebraically closed field of characteristic zero the components of the Witt space are the elements
of the super Witt group, and `[-]` sends a category to its class there:
`HigherFusion.exists_equiv_map_wittClass_eq_iff`.  The contexts on one object are a model of the
space of these categories, by endomorphisms of the unit:
`ShortProofs.HigherFusion.WittVertices.isEquivariantWeakEquivalence_omega`.

See more: dhjnppry-classification-fusion-2 p.9
Convention: it is defined on the contexts on one object, which stand for the braided fusion categories through endomorphisms of the unit. -/
noncomputable def wittClass : wittVertices.{u} k ⟶ witt k :=
  { hom :=
      { app := fun n => ↾fun x =>
          (x ⋙ WittContext.reindex fun _ : Fin (n.unop.len + 1) => (0 : Fin 1) :
            ComposableArrows (WittContext k n.unop.len) n.unop.len)
        naturality := fun _ _ _ => rfl }
    isModHom := ⟨by
      ext n x
      refine CategoryTheory.Functor.ext (fun _ => rfl) fun i j f => ?_
      refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
      refine Eq.trans ((WittContext.reindex _).map_comp _ _) ?_
      exact congrArg (_ ≫ ·) (WittContext.reindex_map_pow _ _ _)⟩ }

namespace WittContext

variable {k}

instance endMap_isEquivalence {X Y : WittContext.{u, u} k 0} (Φ : X ⟶ Y) :
    (Φ.1.functor.endMap 0).IsEquivalence :=
  Φ.2 0

/-- The braided fusion category of a context on one object: the endomorphisms of the unit, with
the map from `sVect` as identification of its Müger centre; at the 2-category of modules over
a braided fusion category it gives that category back
(`ShortProofs.HigherFusion.WittVertices.nonempty_hom_endUnit_context`).

See more: dhjnppry-classification-fusion-2 p.5
See more: dhjnppry-classification-fusion-2 p.22
See more: dhjnppry-classification-fusion-2 p.9
Convention: the endomorphisms of the unit are braided by the inverse interchange at the swapped pair, as for `EndUnit`, so that the delooping of a braided category returns it with its braiding. -/
def endUnit (X : WittContext.{u, u} k 0) : SVectNondegenerate k where
  carrier := X.1.toGrayCat.EndUnit 0
  isFusion := isFusion X 0
  embedding := X.1.central.fn 0
  embedding_linear := ⟨(X.1.central.linear 0).1, (X.1.central.linear 0).2,
    (mugerCenter_eq X 0).1, (mugerCenter_eq X 0).2.1⟩
  essImage_embedding := (mugerCenter_eq X 0).2.2

/-- A weak equivalence of contexts gives a compatible braided equivalence of the endomorphisms
of the units. -/
def endUnitMap {X Y : WittContext.{u, u} k 0} (Φ : X ⟶ Y) :
    SVectNondegenerate.Hom (endUnit X) (endUnit Y) where
  functor := Φ.1.functor.endMap 0
  braided := Φ.1.functor.endMapBraided 0
  equivalence := ⟨Φ.1.functor.endMap_additive 0, Φ.1.functor.endMap_linear 0,
    endMap_isEquivalence Φ⟩
  iso := Φ.1.compat.iso 0
  isMonoidal := Φ.1.compat.isMonoidal 0

/-- Taking endomorphisms of the unit, as a functor to braided fusion categories with Müger
centre `sVect`. -/
def endUnitFunctor : WittContext.{u, u} k 0 ⥤ SVectNondegenerate k where
  obj := endUnit
  map := endUnitMap
  map_id X := SVectNondegenerate.Hom.ext' rfl HEq.rfl (fun _ _ => HEq.rfl) fun _ => HEq.rfl
  map_comp {X Y Z} Φ Ψ := by
    refine SVectNondegenerate.Hom.ext'
      (LinearGrayCat.Functor.endMap_comp_eq Φ.1.functor Ψ.1.functor 0) ?_ ?_ ?_
    · refine HEq.trans ?_
        (heq_of_eq (SVectNondegenerate.Hom.comp_ε (endUnitMap Φ) (endUnitMap Ψ)).symm)
      change HEq (eqToHom (LinearGrayCat.Functor.endMap_id (Φ ≫ Ψ).1.functor 0).symm)
        (eqToHom (LinearGrayCat.Functor.endMap_id Ψ.1.functor 0).symm ≫
        (Ψ.1.functor.endMap 0).map (eqToHom (LinearGrayCat.Functor.endMap_id Φ.1.functor 0).symm))
      rw [eqToHom_map, eqToHom_trans]
      exact (eqToHom_heq_id_dom _ _ _).trans (eqToHom_heq_id_dom _ _ _).symm
    · intro a b
      refine HEq.trans ?_
        (heq_of_eq (SVectNondegenerate.Hom.comp_μ (endUnitMap Φ) (endUnitMap Ψ) a b).symm)
      change HEq (eqToHom (LinearGrayCat.Functor.endMap_comp (Φ ≫ Ψ).1.functor 0 a b).symm)
        (eqToHom (LinearGrayCat.Functor.endMap_comp Ψ.1.functor 0 _ _).symm ≫
          (Ψ.1.functor.endMap 0).map
            (eqToHom (LinearGrayCat.Functor.endMap_comp Φ.1.functor 0 a b).symm))
      rw [eqToHom_map, eqToHom_trans]
      refine (eqToHom_heq_id_cod _ _ _).trans ((eqToHom_heq_id_cod _ _ _).trans ?_).symm
      exact congr_arg_heq (fun W => 𝟙 W) (Functor.congr_obj
        (LinearGrayCat.Functor.endMap_comp_eq Φ.1.functor Ψ.1.functor 0) _).symm
    · intro e
      refine HEq.trans ?_
        (heq_of_eq (SVectNondegenerate.Hom.comp_iso (endUnitMap Φ) (endUnitMap Ψ) e).symm)
      refine (heq_of_eq (CentralCat.comp_app Φ.1 Ψ.1 0 e)).trans ?_
      exact eqToHom_comp_heq _ _

end WittContext

/-- The comparison of the vertices of `Witt(sVect)`, the contexts on one object, with
`BMF1C^ndeg(sVect)`: the map of superspaces given by the endomorphisms of the unit, sending the
2-category of modules over `A` to `A`.  It is the restriction of `Ω` to the connected fusion
2-categories whose centre is identified with `sVect`, and a weak equivalence:
`ShortProofs.HigherFusion.WittVertices.isEquivariantWeakEquivalence_omega`.  On connected components
it is a bijection, so every category over `sVect` occurs, and contexts with equivalent categories
are connected: `ShortProofs.HigherFusion.WittVertices.bijective_π₀_omega`.

See more: dhjnppry-classification-fusion-2 p.53
See more: dhjnppry-classification-fusion-2 p.22
See more: dhjnppry-classification-fusion-2 p.9
Convention: `Ω` restricted to the essential image of `A ↦ Mod(A)` on `sVect`-nondegenerate `A`, so the comparison runs from the semistrict models of the 2-categories of modules to the braided categories they stand for, and general centres `F` are not in its domain. -/
noncomputable def omega : wittVertices.{u} k ⟶ bmfNondegenerate k :=
  IdInvolution.superspaceMap WittContext.endUnitFunctor fun _ =>
    SVectNondegenerate.Hom.ext' rfl HEq.rfl (fun _ _ => HEq.rfl) fun _ => HEq.rfl

end HigherFusion
