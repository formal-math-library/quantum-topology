/-
Presentations of the Morita 4-category of braided tensor categories that respect the composition
of 3- and 4-morphisms coherently.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Defs
import Canon.CobordismLurie.HomotopyBicategory
import Canon.Lemmas.HigherCat.HomSpaceSegal
import Canon.PrTensor.Presentation
import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor
import Mathlib.CategoryTheory.Bicategory.InducedBicategory

/-!
# Coherent presentations of the Morita 4-category of braided tensor categories

The cells of the Morita 4-category of braided tensor categories, or of a sub-4-category `S` of it,
label the cells of its models (`PrTensor.BrTensPresentation`). For two central algebras `C` and
`D`, the 2-morphisms from `C` to `D` form a 2-category `Hom(C, D)` with the 3- and 4-morphisms
between them: centered bimodule categories, their functors and transformations. A presentation is
coherent if its labels are a functor of 2-categories on each `Hom(C, D)`.

## Main definitions

* `Supplements.CoherentPresentation S A`: the coherent presentations of `A` as `S`.
* `Supplements.CoherentPresentation.HomTwoCategory C D`: the 2-category `Hom(C, D)`.
* `Supplements.CoherentPresentation.IsPseudofunctor`: cells of a 2-fold Segal space, labelled by
  the cells of a bicategory, are the values of a pseudofunctor.
-/

universe w' w v u' u

open CategoryTheory Bicategory HigherCat HigherCat.NUpleSimplicialSpace PrTensor CobordismLurie

namespace Supplements

namespace CoherentPresentation

/-- The 2-morphism of the homotopy 2-category of `V` that an arrow `p` from `f` to `g` gives: its
path component. -/
noncomputable def twoMorphism {n : ℕ} {V : NUpleSimplicialSpace.{v} (n + 2)} {hV : IsNFoldSegal V}
    {a b : HomotopyBicategory V hV} {f g : (V.homSpace a.obj b.obj).Obj}
    (p : ((V.homSpace a.obj b.obj).homSpace f g).Obj) :
    (HomotopyBicategory.homMk f : a ⟶ b) ⟶ HomotopyBicategory.homMk g :=
  (SSet.π₀.mk (X := mapSpace (V.homSpace a.obj b.obj).zeroSlice (objZero _ f) (objZero _ g)) p :)

section Labels

variable {𝓑 : Type u'} [Bicategory.{w', w} 𝓑] {V : NUpleSimplicialSpace.{v} 2}
  (hV : IsNFoldSegal V) (obj : 𝓑 → V.Obj)
  (map : ∀ {a b : 𝓑}, (a ⟶ b) → (V.homSpace (obj a) (obj b)).Obj)
  (map₂ : ∀ {a b : 𝓑} {f g : a ⟶ b},
    (f ⟶ g) → ((V.homSpace (obj a) (obj b)).homSpace (map f) (map g)).Obj)

/-- Cells of a 2-fold Segal space `V` that are labelled by the cells of a bicategory `𝓑`, as cells
of the homotopy 2-category of `V`. -/
noncomputable def labels : PrelaxFunctorStruct 𝓑 (HomotopyBicategory (n := 0) V hV) where
  obj a := ⟨obj a⟩
  map f := HomotopyBicategory.homMk (n := 0) (by with_reducible_and_instances exact map f)
  map₂ η := twoMorphism (n := 0) (by with_reducible_and_instances exact map₂ η)

/-- Cells of a 2-fold Segal space `V` that are labelled by the cells of a bicategory `𝓑` are the
values of a pseudofunctor from `𝓑` to the homotopy 2-category of `V`. -/
def IsPseudofunctor : Prop :=
  ∃ F : 𝓑 ⥤ᵖ HomotopyBicategory (n := 0) V hV, F.toPrelaxFunctorStruct = labels hV obj map map₂

end Labels

variable {k : Type u} [Field k] {S : SubBrTens k} {X Y : S.Obj}

/-- The 3-morphisms of `S`, as the 1-morphisms of `Hom(C, D)`. -/
def threeMorphisms (C D : S.One X Y) :
    OneCellPredicate (InducedBicategory (CenteredBimod C.1 D.1) fun M : S.Two C D => M.1) where
  mem F := S.three F.hom
  id_mem M := S.three_id M.2
  comp_mem hF hG := S.three_comp hF hG

/-- The 2-category `Hom(C, D)` of a sub-4-category `S` of the Morita 4-category of braided tensor
categories. Its objects are the 2-morphisms of `S` from `C` to `D`, its 1-morphisms the 3-morphisms
of `S` and its 2-morphisms the 4-morphisms, that is centered bimodule categories, functors and all
transformations between them, with the composition of functors and of transformations. -/
abbrev HomTwoCategory (C D : S.One X Y) : Type (u + 2) :=
  PredicateSubbicategory (threeMorphisms C D)

/-- Labels in a 4-fold Segal space `W` by the cells of a sub-4-category `S` of the Morita 4-category
of braided tensor categories are coherent: for any two 1-morphisms `C` and `D` of `S` between the
same objects, the labels of the 2-morphisms from `C` to `D` and of the 3- and 4-morphisms between
them are the values of a pseudofunctor on `Hom(C, D)`. -/
def IsCoherentLabelling {W : NUpleSimplicialSpace.{v} 4} (hW : IsNFoldSegal W) (obj : S.Obj → W.Obj)
    (one : ∀ {X Y : S.Obj}, S.One X Y → (W.homSpace (obj X) (obj Y)).Obj)
    (two : ∀ {X Y : S.Obj} {C D : S.One X Y},
      S.Two C D → ((W.homSpace (obj X) (obj Y)).homSpace (one C) (one D)).Obj)
    (three : ∀ {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D}, S.Three M N →
      (((W.homSpace (obj X) (obj Y)).homSpace (one C) (one D)).homSpace (two M) (two N)).Obj)
    (four : ∀ {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D} {F G : S.Three M N}, (F.1 ⟶ G.1) →
      ((((W.homSpace (obj X) (obj Y)).homSpace (one C) (one D)).homSpace (two M) (two N)).homSpace
        (three F) (three G)).Obj) : Prop :=
  ∀ {X Y : S.Obj} (C D : S.One X Y),
    IsPseudofunctor (𝓑 := HomTwoCategory C D)
      (IsNFoldSegal.homSpace (n := 2) (hW.homSpace _ _) (one C) (one D)) (fun M => two M.as)
      (fun F => three (Subtype.map InducedBicategory.Hom.hom (fun _ h => h) F))
      (fun η => four (InducedBicategory.Hom₂.hom η))

end CoherentPresentation

set_option genInjectivity false in
/-- A **coherent presentation** of `A` as the symmetric monoidal sub-4-category `S` of the Morita
4-category `BrTens` of braided tensor categories.

The objects of the symmetric monoidal 4-category `A` are braided tensor categories, its 1-, 2-, 3-
and 4-morphisms are central algebras, centered bimodule categories, centered bimodule functors and
bimodule transformations, and its monoidal product and its compositions are those of `BrTens`, as
for every presentation (`PrTensor.BrTensPresentation`). Moreover 3- and 4-morphisms are composed as
functors and natural transformations are. The functors with a coherent presentation as all of
`BrTens` are exactly the Morita 4-categories of algebras with two compatible multiplications in the
2-category of locally presentable categories; so there is one, unique up to levelwise equivalence
(`Supplements.nonempty_coherentPresentation_iff`).

Convention: presented, not chosen, as in `BrTensPresentation`: the cells of BrTens, or of a part `S` of it, label those of a model `A`. Functors and transformations compose in `A` as in BrTens up to coherent isomorphism; composites of 1- and 2-morphisms and products are matched up to natural equivalence.

The law on the composition of 3- and 4-morphisms is the field `coherent`. For two 1-morphisms `C`
and `D` of `S` between the same objects, the centered bimodule categories from `C` to `D` that
belong to `S` form a 2-category `Hom(C, D)` with the functors between them that belong to `S` and
the transformations between these. The cells of `A⟨1⟩` from the 1-morphism labelled by `C` to the
one labelled by `D` form a 2-fold Segal space. The labels are the values of a pseudofunctor from
`Hom(C, D)` to its homotopy 2-category (`CobordismLurie.HomotopyBicategory`): a composite of
functors labels the composite of the arrows that its factors label, up to isomorphisms that are
natural and compatible with the associators and the unitors.

Every presentation matches composites up to natural equivalence
(`PrTensor.BrTensPresentation.MatchesComposition`), but not the associators: a change of the labels
of the 4-morphisms alone, by an automorphism of `k`, matches composites as before, and it sends an
associator that is multiplication by a scalar to another one.

See more: brochier-jordan-snyder-dualizability p.5 -/
structure CoherentPresentation {k : Type u} [Field k] (S : SubBrTens k)
    (A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4) extends BrTensPresentation S A where
  /-- Functors and transformations are composed in `A` as they are in `S`. -/
  coherent : CoherentPresentation.IsCoherentLabelling toBrTensPresentation.complete.1 obj one two
    three four

/-- In a coherent presentation the labels of the centered bimodule categories from `C` to `D`, of
their functors and of the transformations are the values of a pseudofunctor. -/
theorem CoherentPresentation.isPseudofunctor {k : Type u} [Field k] {S : SubBrTens k}
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4} (P : CoherentPresentation S A) {X Y : S.Obj}
    (C D : S.One X Y) :
    IsPseudofunctor (𝓑 := HomTwoCategory C D)
      (IsNFoldSegal.homSpace (n := 2) (P.complete.1.homSpace _ _) (P.one C) (P.one D))
      (fun M => P.two M.as)
      (fun F => P.three (Subtype.map InducedBicategory.Hom.hom (fun _ h => h) F))
      (fun η => P.four (InducedBicategory.Hom₂.hom η)) :=
  P.coherent C D

end Supplements
