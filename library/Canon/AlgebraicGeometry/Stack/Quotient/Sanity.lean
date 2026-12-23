import Canon.AlgebraicGeometry.Stack.Quotient
import Canon.Lemmas.AlgebraicGeometry.DiscreteQuotient
import Canon.Lemmas.AlgebraicGeometry.SquareRootScheme
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Sites.LocallySurjective
import Mathlib.CategoryTheory.Sites.SubcanonicalOver

/-!
# Tests for quotient stacks

* `G/G` is a point and `X/1` is `X`.
* The square roots of `-1` over `ℚ` modulo `μ₂` form a point, though there is no rational root:
  the quotient is neither the presheaf of orbits nor an object with a global lift.
* The point modulo `μ₂` is not a point, nor is `μ₂` modulo the trivial group, nor is the empty
  scheme modulo the trivial group.
-/

namespace AlgebraicGeometry.IsQuotientStack.Sanity

universe u

open CategoryTheory Limits Bicategory Opposite CartesianMonoidalCategory MonoidalCategory
open scoped MonObj

noncomputable section

variable {S : Scheme.{u}} (G X : Over S) [GrpObj G] [ModObj G X]

variable {G X} in
/-- An action that is free, with orbits the fibres of an invariant and locally surjective map to
a sheaf of sets, has that sheaf as quotient stack. -/
theorem isQuotientStack_discreteQuotientMap {P : (Over S)ᵒᵖ ⥤ Type u} (p : yoneda.obj X ⟶ P)
    (hp : ∀ ⦃T : Over S⦄ (g : T ⟶ G) (x : T ⟶ X), p.app (op T) (g • x) = p.app (op T) x)
    (hG : Smooth G.hom) (hP : Presieve.IsSheaf (Scheme.etaleTopology.over S) P)
    (hfib : ∀ ⦃T : Over S⦄ (x y : T ⟶ X), p.app (op T) x = p.app (op T) y →
      ∃! g : T ⟶ G, g • x = y)
    (hsurj : ∀ ⦃T : Over S⦄ (y : P.obj (op T)),
      Presheaf.imageSieve p y ∈ (Scheme.etaleTopology.over S) T) :
    IsQuotientStack (discreteQuotientMap p hp) where
  smooth := hG
  isStack := Pseudofunctor.isStack_typeToCat_of_isSheaf hP
  isGroupoid := isGroupoid_typeToCat P
  full T := ⟨fun {x y} f => by
    obtain ⟨g, hg, -⟩ := hfib _ _ (Discrete.eq_of_hom f)
    exact ⟨⟨g, hg⟩, Pseudofunctor.typeToCat_hom_eq _ _⟩⟩
  faithful T := ⟨fun {x y} g g' _ => Subtype.ext
    ((hfib _ _ (((hp g.1 _).symm).trans (congrArg _ g.2))).unique g.2 g'.2)⟩
  locally_exists T y := by
    refine ⟨_, hsurj y.as, fun T' f hf => ?_⟩
    obtain ⟨x, hx⟩ := hf
    exact ⟨x, ⟨eqToIso (Discrete.ext hx)⟩⟩

/-- An action that is simply transitive on the points of every scheme, on a scheme étale and
surjective over the base, has the point as quotient stack. -/
theorem isQuotientStack_toPoint [Etale X.hom] [Surjective X.hom] (hG : Smooth G.hom)
    (h : ∀ ⦃T : Over S⦄ (x y : T ⟶ X), ∃! g : T ⟶ G, g • x = y) :
    IsQuotientStack (toPoint G X) :=
  isQuotientStack_discreteQuotientMap _ _ hG isSheaf_pointPresheaf (fun _ x y _ => h x y)
    fun T _ => imageSieve_toPointPresheaf_mem X T

attribute [local instance] ModObj.regular in
/-- `G/G` is a point. -/
theorem isQuotientStack_regular (hG : Smooth G.hom) : IsQuotientStack (toPoint G G) := by
  refine isQuotientStack_discreteQuotientMap _ _ hG isSheaf_pointPresheaf (fun T x y _ => ?_)
    fun T _ => ?_
  · have e : ∀ g : T ⟶ G, g • x = g * x := fun g => rfl
    exact ⟨y * x⁻¹, (e _).trans (inv_mul_cancel_right y x),
      fun g hg => eq_mul_inv_of_mul_eq ((e g).symm.trans hg)⟩
  · rw [show Presheaf.imageSieve _ _ = ⊤ from
      top_unique fun T' f _ => ⟨(1 : T' ⟶ G), rfl⟩]
    exact GrothendieckTopology.top_mem _ _

attribute [local instance] ModObj.trivialAction in
/-- `X/1` is `X`. -/
theorem isQuotientStack_one (Y : Over S) :
    IsQuotientStack (discreteQuotientMap (G := 𝟙_ (Over S)) (X := Y) (𝟙 (yoneda.obj Y))
      fun T g x => by
        rw [show g = 1 from toUnit_unique _ _, one_smul]) := by
  have : (Scheme.etaleTopology.{u}).Subcanonical :=
    .of_le Scheme.etaleTopology_le_proetaleTopology
  refine isQuotientStack_discreteQuotientMap _ _ (inferInstanceAs (Smooth (𝟙 S)))
    (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _)
    (fun T x y hxy => ⟨1, (one_smul _ _).trans hxy, fun g _ => toUnit_unique _ _⟩)
    fun T y => ?_
  exact GrothendieckTopology.covering_of_eq_top _ (top_unique fun T' f _ => ⟨f ≫ y, rfl⟩)

section Laws

variable {T : Over S} {G X} {x y z : ActionPoint.{u} G X T}

/-- A morphism `x ⟶ y` carries `x` to `y`. -/
theorem hom_smul (g : x ⟶ y) : g.1 • x.point.down = y.point.down := g.2

/-- The later arrow stands first in the product. -/
theorem comp_val (g : x ⟶ y) (h : y ⟶ z) : (g ≫ h).1 = h.1 * g.1 := rfl

/-- Restriction is composition on points and on arrows. -/
theorem restrict_val {T' : Over S} (f : T' ⟶ T) (g : x ⟶ y) :
    ((actionRestrict G X f).obj x).point.down = f ≫ x.point.down ∧
      ((actionRestrict G X f).map g).1 = f ≫ g.1 :=
  ⟨rfl, rfl⟩

/-- The automorphisms of a point are the elements of its stabiliser. -/
def autEquivStabilizer :
    (x ⟶ x) ≃ MulAction.stabilizer (T ⟶ G) x.point.down :=
  Equiv.refl _

/-- Two points are isomorphic exactly when they lie in one orbit. -/
theorem nonempty_hom_iff :
    Nonempty (x ⟶ y) ↔ y.point.down ∈ MulAction.orbit (T ⟶ G) x.point.down :=
  ⟨fun ⟨g⟩ => ⟨g.1, g.2⟩, fun ⟨g, hg⟩ => ⟨⟨g, hg⟩⟩⟩

end Laws

section SquareRoots

open AlgebraicGeometry.SquareRoots

/-- The spectrum of the rationals. -/
abbrev specQ : Scheme.{0} := Spec (CommRingCat.of ℚ)

theorem smooth_muTwo : Smooth (squareRoots 1).hom := inferInstance

/-- The square roots of `-1` modulo `μ₂` form a point. -/
theorem isQuotientStack_sqrtNegOne :
    IsQuotientStack (toPoint (squareRoots 1) (squareRoots (-1))) :=
  isQuotientStack_toPoint _ _ smooth_muTwo fun _ => existsUnique_smul_eq

/-- That quotient has a rational point and the scheme has none. -/
theorem sqrtNegOne_global :
    IsEmpty (Over.mk (𝟙 specQ) ⟶ squareRoots (-1)) ∧
      Nonempty ((pointPresheaf specQ ⋙ typeToCat.{0}).toPseudofunctor'.obj
        (.mk (op (Over.mk (𝟙 specQ))))) :=
  ⟨isEmpty_point_neg_one, ⟨⟨PUnit.unit⟩⟩⟩

/-- The presheaf of orbits, one over a scheme on which `-1` is a square and none elsewhere, is not
the quotient stack, though the map to it is fully faithful and surjective on objects: descent
fails. -/
theorem not_isQuotientStack_nonemptyPresheaf :
    ¬ IsQuotientStack (discreteQuotientMap (G := squareRoots 1) (toNonempty (squareRoots (-1)))
      fun _ _ _ => rfl) := by
  intro h
  let F := (nonemptyPresheaf (squareRoots (-1)) ⋙ typeToCat.{0}).toPseudofunctor'
  have := h.isStack
  let R : Sieve (Over.mk (𝟙 specQ)) :=
    Presheaf.imageSieve (toPointPresheaf (squareRoots (-1))) PUnit.unit
  have hR : R ∈ (Scheme.etaleTopology.over specQ) (Over.mk (𝟙 specQ)) :=
    imageSieve_toPointPresheaf_mem _ _
  have hmem : ∀ i : R.arrows.category, Nonempty ((nonemptyPresheaf (squareRoots (-1))).obj (op i.obj.left)) := fun i => by
    obtain ⟨x, -⟩ := i.property
    exact ⟨⟨⟨⟨x⟩⟩⟩⟩
  let D : F.DescentData (fun i : R.arrows.category => i.obj.hom) :=
    { obj := fun i => ⟨(hmem i).some⟩
      hom := fun Y q i₁ i₂ f₁ f₂ _ _ => eqToHom (Discrete.ext rfl) }
  have := (Pseudofunctor.isStackFor' (F := F) R hR).essSurj
  exact isEmpty_point_neg_one.false
    ((F.toDescentData (fun i : R.arrows.category => i.obj.hom)).objPreimage D).as.down.down.some

attribute [local instance] ModObj.trivialAction in
/-- The classifying stack of `μ₂` is not a point. -/
theorem not_isQuotientStack_classifying :
    ¬ IsQuotientStack (toPoint (squareRoots 1) (𝟙_ (Over specQ))) := by
  intro h
  obtain ⟨g, hg⟩ := exists_ne_one
  have := h.faithful (Over.mk (𝟙 specQ))
  let x : ActionPoint.{0} (squareRoots 1) (𝟙_ (Over specQ)) (Over.mk (𝟙 specQ)) := .of (toUnit _)
  let a : x ⟶ x := ⟨g, toUnit_unique _ _⟩
  exact hg (congrArg Subtype.val
    (((toPoint (squareRoots 1) (𝟙_ (Over specQ))).app (.mk (op (Over.mk (𝟙 specQ))))).toFunctor.map_injective
      (Pseudofunctor.typeToCat_hom_eq _ _) : a = 𝟙 x))

attribute [local instance] ModObj.trivialAction in
/-- `μ₂` modulo the trivial group is not a point. -/
theorem not_isQuotientStack_unit :
    ¬ IsQuotientStack (toPoint (𝟙_ (Over specQ)) (squareRoots 1)) := by
  intro h
  obtain ⟨g, hg⟩ := exists_ne_one
  have := h.full (Over.mk (𝟙 specQ))
  let x : ActionPoint.{0} (𝟙_ (Over specQ)) (squareRoots 1) (Over.mk (𝟙 specQ)) := .of g
  let y : ActionPoint.{0} (𝟙_ (Over specQ)) (squareRoots 1) (Over.mk (𝟙 specQ)) := .of 1
  let a : x ⟶ y :=
    ((toPoint (𝟙_ (Over specQ)) (squareRoots 1)).app (.mk (op (Over.mk (𝟙 specQ))))).toFunctor.preimage
      (eqToHom (Discrete.ext rfl))
  have h1 : a.1 = 1 := toUnit_unique _ _
  exact hg ((one_smul _ g).symm.trans ((congrArg (· • g) h1.symm).trans a.2))

attribute [local instance] ModObj.trivialAction in
/-- The empty scheme modulo the trivial group is not a point. -/
theorem not_isQuotientStack_empty :
    ¬ IsQuotientStack (toPoint (𝟙_ (Over specQ)) (Over.mk (Scheme.emptyTo specQ))) := by
  intro h
  obtain ⟨R, hR, h⟩ := h.locally_exists (Over.mk (𝟙 specQ)) ⟨PUnit.unit⟩
  rw [GrothendieckTopology.mem_over_iff] at hR
  obtain ⟨𝒰, hle⟩ := Scheme.mem_grothendieckTopology_iff.1 hR
  obtain ⟨i, t, -⟩ := ((Scheme.ofArrows_mem_precoverage_iff _).1 𝒰.mem₀).1
    (Classical.arbitrary specQ)
  obtain ⟨x, -⟩ := h _ ((Sieve.overEquiv_iff _ _).1 (hle _ _ (Presieve.ofArrows.mk i)))
  exact IsEmpty.false (α := (∅ : Scheme.{0})) (x.left.base t)

end SquareRoots

end

end AlgebraicGeometry.IsQuotientStack.Sanity
