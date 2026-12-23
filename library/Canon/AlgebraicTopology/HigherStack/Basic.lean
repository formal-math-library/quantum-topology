import Canon.AlgebraicTopology.SimplicialSpace.Rezk.Completion
import Canon.CategoryTheory.Sites.Grothendieck
import Mathlib.AlgebraicTopology.SingularSet
import Mathlib.CategoryTheory.Elements
import Mathlib.CategoryTheory.Sites.Spaces
import Mathlib.Topology.CWComplex.Classical.Basic
import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Topology.Sheaves.Stalks

universe u

open CategoryTheory Limits Opposite Simplicial Topology TopologicalSpace

namespace CategoryTheory

/-- The category `sPre(C)` of simplicial presheaves on `C`: functors `Cᵒᵖ ⥤ sSet`.
See more: Antieau–Elmanto, A primer for unstable motivic homotopy theory, p. 3, prose, unnumbered.
Catalogue: ht-def-simplicial-presheaf-2. -/
abbrev SimplicialPresheaf (C : Type u) [SmallCategory C] : Type (u + 1) := Cᵒᵖ ⥤ SSet.{u}

namespace SimplicialPresheaf

variable {C : Type u} [SmallCategory C]

/-- A presheaf of sets as a simplicial presheaf, each set viewed as a discrete simplicial set.
See more: Antieau–Elmanto, A primer for unstable motivic homotopy theory, p. 3, prose, unnumbered.
Catalogue: ht-def-simplicial-presheaf-2. -/
def ofPresheaf : (Cᵒᵖ ⥤ Type u) ⥤ SimplicialPresheaf C :=
  (Functor.whiskeringRight Cᵒᵖ (Type u) SSet.{u}).obj SSet.discrete

/-- The Yoneda embedding `C ⥤ sPre(C)`: `X` goes to the discrete simplicial presheaf `h_X` it
represents.
See more: Antieau–Elmanto, A primer for unstable motivic homotopy theory, p. 3, prose, unnumbered.
Catalogue: ht-con-yoneda-embedding. -/
def yoneda : C ⥤ SimplicialPresheaf C :=
  CategoryTheory.yoneda ⋙ ofPresheaf

/-- The simplicial mapping space `Map(Q, F)`, whose `n`-simplices are the maps `Q × Δ[n] ⟶ F`.
See more: Lurie, Higher topos theory, p. xv, Warning (unnumbered).
Catalogue: ht-not-default-meaning-of-sheaf-on-x-and-the-notations-shv-x-shv-se. -/
def mapSpace (Q F : SimplicialPresheaf C) : SSet.{u} :=
  (SSet.stdSimplex ⋙ MonoidalCategory.tensoringRight SSet.{u} ⋙
    (Functor.whiskeringLeft Cᵒᵖ SSet.{u} SSet.{u}).obj Q).op ⋙ CategoryTheory.yoneda.obj F

/-- Restriction `g^* : Map(Q', F) ⟶ Map(Q, F)` along `g : Q ⟶ Q'`.
See more: Lurie, Higher topos theory, p. xv, Warning (unnumbered).
Catalogue: ht-not-default-meaning-of-sheaf-on-x-and-the-notations-shv-x-shv-se. -/
def mapSpacePre {Q Q' : SimplicialPresheaf C} (g : Q ⟶ Q') (F : SimplicialPresheaf C) :
    mapSpace Q' F ⟶ mapSpace Q F :=
  Functor.whiskerRight (NatTrans.op (Functor.whiskerLeft
    (SSet.stdSimplex ⋙ MonoidalCategory.tensoringRight SSet.{u})
    ((Functor.whiskeringLeft Cᵒᵖ SSet.{u} SSet.{u}).map g))) (CategoryTheory.yoneda.obj F)

/-- Dugger's replacement `Q P = hocolim_{(W, x) ∈ ∫P} h_W` of a presheaf of sets `P`. At `V` it is
the nerve of the category of triples `(W, x ∈ P(W), a : V ⟶ W)`.
See more: Lurie, Higher topos theory, p. xv, Warning (unnumbered).
Catalogue: ht-not-default-meaning-of-sheaf-on-x-and-the-notations-shv-x-shv-se. -/
def hocolimReplacement (P : Cᵒᵖ ⥤ Type u) : SimplicialPresheaf C :=
  coyoneda ⋙ (Functor.whiskeringLeft _ _ (Type u)).obj
    ((CategoryOfElements.π P).op ⋙ unopUnop C) ⋙ Functor.elementsFunctor ⋙ nerveFunctor

/-- The map `Q P ⟶ Q P'` induced by `α : P ⟶ P'`: `(W, x, a) ↦ (W, α x, a)`.
See more: Lurie, Higher topos theory, p. xv, Warning (unnumbered).
Catalogue: ht-not-default-meaning-of-sheaf-on-x-and-the-notations-shv-x-shv-se. -/
def hocolimReplacement.map {P P' : Cᵒᵖ ⥤ Type u} (α : P ⟶ P') :
    hocolimReplacement P ⟶ hocolimReplacement P' where
  app V := nerveMap
    { obj := fun x => ⟨op ((CategoryOfElements.map α).obj x.1.unop), x.2⟩
      map := fun f => ⟨((CategoryOfElements.map α).map f.1.unop).op, f.2⟩ }

/-- `F` is a sheaf of spaces for `J`: objectwise Kan, and for every covering sieve `S ∈ J U`
restriction `Map(Q h_U, F) ⟶ Map(Q S, F)` is a weak equivalence (`F(U) ≃ holim_S F`).
See more: Lurie, Higher topos theory, p. xv, Warning (unnumbered).
Catalogue: ht-not-default-meaning-of-sheaf-on-x-and-the-notations-shv-x-shv-se. -/
def IsSheafOfSpaces (J : GrothendieckTopology C) (F : SimplicialPresheaf C) : Prop :=
  (∀ U, SSet.KanComplex (F.obj U)) ∧ ∀ (U : C) (S : Sieve U), S ∈ J U →
    SSet.IsWeakEquivalence (mapSpacePre (hocolimReplacement.map S.functorInclusion) F)

/-- An `n`-stack (`n ≤ ∞`) for `J`: a sheaf of spaces whose values are `n`-types, all
`π_i(|F(U)|, x)` trivial for `i > n`. For `n = ∞` this is a sheaf of spaces.
See more: Lurie, Higher topos theory, Preface, prose.
Catalogue: ht-def-n-stack. -/
def IsNStack (n : ℕ∞) (J : GrothendieckTopology C) (F : SimplicialPresheaf C) : Prop :=
  IsSheafOfSpaces J F ∧ ∀ (U : Cᵒᵖ) (i : ℕ), n < i → ∀ x : SSet.toTop.obj (F.obj U),
    Subsingleton (π_ i (SSet.toTop.obj (F.obj U)) x)

end SimplicialPresheaf

open SimplicialPresheaf

/-- `Shv(X)`: sheaves of spaces (not of sets) on `X`, for the site of opens of `X`.
See more: Lurie, Higher topos theory, p. xv, Warning (unnumbered).
Catalogue: ht-not-default-meaning-of-sheaf-on-x-and-the-notations-shv-x-shv-se. -/
abbrev _root_.TopCat.SheafOfSpaces (X : TopCat.{u}) : Type (u + 1) :=
  ObjectProperty.FullSubcategory (IsSheafOfSpaces (Opens.grothendieckTopology X))

/-- A sheaf `W` of simplicial spaces on `X` is a complete Segal sheaf if every stalk `W_x` is a
complete Segal space (Reedy fibrant and local for Rezk's map `g`).
See more: Rezk, A model for the homotopy theory of homotopy theory, §1.3, unnumbered.
Catalogue: ht-def-complete-segal-sheaf. -/
def _root_.TopCat.Sheaf.IsCompleteSegal {X : TopCat.{u}}
    (W : TopCat.Sheaf (SimplicialObject SSet.{u}) X) : Prop :=
  ∀ x : X, SimplicialObject.IsLocal SimplicialObject.completeSegalMap (TopCat.Presheaf.stalk W.1 x)

end CategoryTheory

namespace Topology

/-- An `n`-type: a CW complex `Z` with `π_i(Z, z)` trivial for all `i > n` and every basepoint.
See more: Lurie, Higher topos theory, Preface, prose.
Catalogue: ht-def-n-type. -/
structure NType (n : ℕ) where
  /-- The underlying space. -/
  carrier : Type u
  /-- The topology. -/
  [topologicalSpace : TopologicalSpace carrier]
  /-- A CW complex is Hausdorff. -/
  [t2Space : T2Space carrier]
  /-- The CW structure on the whole space. -/
  [cwComplex : CWComplex (Set.univ : Set carrier)]
  /-- The homotopy groups above `n` vanish at every basepoint. -/
  subsingleton_homotopyGroup : ∀ i : ℕ, n < i → ∀ z : carrier, Subsingleton (π_ i carrier z)

attribute [instance] NType.topologicalSpace NType.t2Space NType.cwComplex

end Topology

namespace ContinuousMap

/-- A map `f : X → Y` is `n`-truncated (`n ≥ -2`; `n ≤ -2` is read as `-2`) if every homotopy
fibre `{(x, γ) : γ a path from f x to y}` is `n`-truncated: `π_i` trivial for `i > n` at every
basepoint, and nonempty when `n = -2`.
See more: Lurie, Higher topos theory, Terminology, unnumbered.
Catalogue: ht-def-n-truncated-morphism-2. -/
def IsTruncated (n : ℤ) {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    Prop :=
  ∀ y : Y, (∀ i : ℕ, n < i → ∀ p : {q : X × C(unitInterval, Y) // q.2 0 = f q.1 ∧ q.2 1 = y},
    Subsingleton (π_ i _ p)) ∧
    (n ≤ -2 → Nonempty {q : X × C(unitInterval, Y) // q.2 0 = f q.1 ∧ q.2 1 = y})

end ContinuousMap
