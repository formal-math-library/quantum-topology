import Canon.AlgebraicTopology.CellularHomology.Basic
import Canon.AlgebraicTopology.GeneralizedCohomology.Basic
import Canon.Topology.Homotopy.HCofibration
import Mathlib.Algebra.DirectSum.Basic

universe u

open CategoryTheory Limits Opposite Topology

noncomputable section

namespace PointedTopCat

/-- The based quotient `X/A = X₊/A₊`, based at the image of `A₊`.
See more: May, A Concise Course in Algebraic Topology, §14.4, Definition, unnumbered.
Catalogue: ht-def-reduced-homology-theory. -/
def quotient (X : PointedTopCat.{u}) (A : Set X.right) : PointedTopCat.{u} :=
  of (PointedQuotient X.right A) (PointedQuotient.base _ A)

/-- The based quotient map `X → X/i(A)` of a based map `i : A → X`.
See more: May, A Concise Course in Algebraic Topology, §14.4, Definition, unnumbered.
Catalogue: ht-def-reduced-homology-theory. -/
def cofiberMap {A X : PointedTopCat.{u}} (i : A ⟶ X) : X ⟶ X.quotient (Set.range i.right) :=
  Under.homMk (TopCat.ofHom (PointedQuotient.mk _)) (by
    ext ⟨⟩
    exact Quot.sound ⟨⟨A.pt, ConcreteCategory.congr_hom (Under.w i) PUnit.unit⟩, trivial⟩)

/-- The based sphere `S⁰ = ∗₊`, the point with a disjoint basepoint. (Homeomorphic to
`PointedTopCat.sphereZero` of `Canon.AlgebraicTopology.LoopSpace.IteratedRecognition`, which is not
imported here because it pulls in the operad library.)
See more: May, A Concise Course in Algebraic Topology, §15.1, unnumbered, prose.
Catalogue: ht-con-canonical-generators-i-n-of-the-reduced-homology-of-spheres. -/
def sphereZeroPlus : PointedTopCat.{u} :=
  of (PointedQuotient PUnit.{u + 1} ∅) (PointedQuotient.base _ ∅)

end PointedTopCat

/-- The category of nondegenerately based spaces: the full subcategory of `PointedTopCat` on the
based spaces whose basepoint inclusion is an h-cofibration.
See more: May, A Concise Course in Algebraic Topology, §14.4, Definition, unnumbered.
Catalogue: ht-def-reduced-homology-theory. -/
abbrev WellPointedTopCat : Type (u + 1) :=
  ObjectProperty.FullSubcategory fun X : PointedTopCat.{u} ↦ IsWellPointed X.pt

namespace WellPointedTopCat

/-- A *reduced homology theory*: functors `Ẽ_q` from nondegenerately based spaces to abelian groups,
`q ∈ ℤ`, homotopy invariant, with exactness of `Ẽ_q(A) → Ẽ_q(X) → Ẽ_q(X/A)` for a cofibration
`A → X`, natural suspension isomorphisms `Ẽ_q(X) ≅ Ẽ_{q+1}(ΣX)`, additivity `⊕ Ẽ_q(Xᵢ) ≅ Ẽ_q(⋁ Xᵢ)`
and invariance under weak equivalences. No dimension axiom.
See more: May, A Concise Course in Algebraic Topology, §14.4, Definition, unnumbered.
Catalogue: ht-def-reduced-homology-theory. -/
structure ReducedHomologyTheory where
  /-- The functor `X ↦ Ẽ_q(X)`. -/
  E : ℤ → WellPointedTopCat.{u} ⥤ AddCommGrpCat.{u}
  /-- Based homotopic maps induce the same map. -/
  homotopy (q : ℤ) {X Y : WellPointedTopCat.{u}} {f g : X ⟶ Y} :
    PointedTopCat.homotopic f.hom g.hom → (E q).map f = (E q).map g
  /-- Exactness of `Ẽ_q(A) → Ẽ_q(X) → Ẽ_q(X/A)` for a cofibration `i : A → X`. -/
  exact (q : ℤ) {A X : WellPointedTopCat.{u}} (i : A ⟶ X) (hi : i.hom.right.hom.IsHCofibration)
    (hQ : IsWellPointed (X.obj.quotient (Set.range i.hom.right)).pt) :
    Function.Exact ((E q).map i).hom
      ((E q).map (ObjectProperty.homMk (Y := (⟨_, hQ⟩ : WellPointedTopCat.{u}))
        (PointedTopCat.cofiberMap i.hom))).hom
  /-- The suspension isomorphism `Σ : Ẽ_q(X) ≅ Ẽ_{q+1}(ΣX)`. -/
  σ (q : ℤ) (X : WellPointedTopCat.{u})
    (hX : IsWellPointed (PointedTopCat.suspension.obj X.obj).pt) :
    (E q).obj X ≅ (E (q + 1)).obj ⟨_, hX⟩
  /-- Naturality of `Σ`. -/
  σ_natural (q : ℤ) {X Y : WellPointedTopCat.{u}} (f : X ⟶ Y) (hX hY) :
    (E q).map f ≫ (σ q Y hY).hom = (σ q X hX).hom ≫
      (E (q + 1)).map (ObjectProperty.homMk (PointedTopCat.suspension.map f.hom))
  /-- Additivity: for a wedge `⋁ Xᵢ` the inclusions induce `⊕ Ẽ_q(Xᵢ) ≅ Ẽ_q(⋁ Xᵢ)`. -/
  additive (q : ℤ) {ι : Type u} [DecidableEq ι] (X : ι → WellPointedTopCat.{u})
    (c : Cofan fun i ↦ (X i).obj) (_ : IsColimit c) (hc : IsWellPointed c.pt.pt) :
    Function.Bijective (DirectSum.toAddMonoid fun i ↦
      ((E q).map (ObjectProperty.homMk (Y := (⟨_, hc⟩ : WellPointedTopCat.{u})) (c.inj i))).hom)
  /-- A weak equivalence induces an isomorphism. -/
  weakEquiv (q : ℤ) {X Y : WellPointedTopCat.{u}} (f : X ⟶ Y) :
    TopCat.IsWeakHomotopyEquivalence f.hom.right → IsIso ((E q).map f)

/-- A *reduced cohomology theory*: contravariant functors `Ẽ^q` from nondegenerately based spaces to
abelian groups, `q ∈ ℤ`, homotopy invariant, with exactness of `Ẽ^q(X/A) → Ẽ^q(X) → Ẽ^q(A)` for a
cofibration `A → X`, natural suspension isomorphisms `Ẽ^q(X) ≅ Ẽ^{q+1}(ΣX)`, additivity
`Ẽ^q(⋁ Xᵢ) ≅ ∏ Ẽ^q(Xᵢ)` and invariance under weak equivalences. No dimension axiom.
See more: May, A Concise Course in Algebraic Topology, §19.2, Definition, unnumbered.
Catalogue: ht-def-reduced-cohomology-theory. -/
structure ReducedCohomologyTheory where
  /-- The functor `X ↦ Ẽ^q(X)`. -/
  E : ℤ → WellPointedTopCat.{u}ᵒᵖ ⥤ AddCommGrpCat.{u}
  /-- Based homotopic maps induce the same map. -/
  homotopy (q : ℤ) {X Y : WellPointedTopCat.{u}} {f g : X ⟶ Y} :
    PointedTopCat.homotopic f.hom g.hom → (E q).map f.op = (E q).map g.op
  /-- Exactness of `Ẽ^q(X/A) → Ẽ^q(X) → Ẽ^q(A)` for a cofibration `i : A → X`. -/
  exact (q : ℤ) {A X : WellPointedTopCat.{u}} (i : A ⟶ X) (hi : i.hom.right.hom.IsHCofibration)
    (hQ : IsWellPointed (X.obj.quotient (Set.range i.hom.right)).pt) :
    Function.Exact
      ((E q).map (ObjectProperty.homMk (Y := (⟨_, hQ⟩ : WellPointedTopCat.{u}))
        (PointedTopCat.cofiberMap i.hom)).op).hom
      ((E q).map i.op).hom
  /-- The suspension isomorphism `Σ : Ẽ^q(X) ≅ Ẽ^{q+1}(ΣX)`. -/
  σ (q : ℤ) (X : WellPointedTopCat.{u})
    (hX : IsWellPointed (PointedTopCat.suspension.obj X.obj).pt) :
    (E q).obj (op X) ≅ (E (q + 1)).obj (op ⟨_, hX⟩)
  /-- Naturality of `Σ`. -/
  σ_natural (q : ℤ) {X Y : WellPointedTopCat.{u}} (f : X ⟶ Y) (hX hY) :
    (E q).map f.op ≫ (σ q X hX).hom = (σ q Y hY).hom ≫
      (E (q + 1)).map (ObjectProperty.homMk (PointedTopCat.suspension.map f.hom)).op
  /-- Additivity: for a wedge `⋁ Xᵢ` the inclusions induce `Ẽ^q(⋁ Xᵢ) ≅ ∏ Ẽ^q(Xᵢ)`. -/
  additive (q : ℤ) {ι : Type u} (X : ι → WellPointedTopCat.{u}) (c : Cofan fun i ↦ (X i).obj)
    (_ : IsColimit c) (hc : IsWellPointed c.pt.pt) :
    Function.Bijective fun (a : (E q).obj (op ⟨_, hc⟩)) (i : ι) ↦
      ((E q).map (ObjectProperty.homMk (X := X i) (Y := (⟨_, hc⟩ : WellPointedTopCat.{u}))
        (c.inj i)).op).hom a
  /-- A weak equivalence induces an isomorphism. -/
  weakEquiv (q : ℤ) {X Y : WellPointedTopCat.{u}} (f : X ⟶ Y) :
    TopCat.IsWeakHomotopyEquivalence f.hom.right → IsIso ((E q).map f.op)

namespace ReducedHomologyTheory

variable (T : ReducedHomologyTheory.{u})
  (hS : ∀ n, IsWellPointed ((PointedTopCat.iteratedSuspension.{u} n).obj
    PointedTopCat.sphereZeroPlus).pt)

/-- The canonical generators `iₙ ∈ H̃ₙ(Sⁿ)` of an ordinary theory with coefficients `ℤ`: `i₀` is the
generator of `H̃₀(S⁰)` fixed by the dimension-axiom identification `e : H̃₀(S⁰) ≅ ℤ` (`e i₀ = 1`),
and `iₙ₊₁ = Σiₙ`. Only `e` is used, so it is defined for any reduced theory given such `e`.
See more: May, A Concise Course in Algebraic Topology, §15.1, unnumbered, prose.
Catalogue: ht-con-canonical-generators-i-n-of-the-reduced-homology-of-spheres. -/
def sphereGenerator (e : (T.E 0).obj ⟨_, hS 0⟩ ≃+ ℤ) : ∀ n : ℕ, (T.E n).obj ⟨_, hS n⟩
  | 0 => e.symm 1
  | n + 1 => (T.σ n ⟨_, hS n⟩ (hS (n + 1))).hom.hom (sphereGenerator e n)

end ReducedHomologyTheory

end WellPointedTopCat
