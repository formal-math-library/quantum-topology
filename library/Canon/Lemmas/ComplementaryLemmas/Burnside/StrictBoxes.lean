/-
Spatial refinements whose collections of little boxes do not depend on the parameters.
-/
import Canon.Lemmas.Bicategory.PosetLax
import Canon.Lemmas.Burnside.IdentityBoxes
import Canon.Lemmas.Burnside.RefinementOfBoxes
import Canon.Lemmas.Links3.Burnside.SquareFunctor

/-!
# Strict collections of little boxes

Let `F` be a strictly unitary lax 2-functor from a category to the Burnside category. A choice of
one collection of little boxes for every morphism, such that the collection of a composite is the
composite of the collections, labelled through the structure 2-morphism of `F`, gives a spatial
refinement of `F` whose maps do not depend on the parameters.

On a partial order it is enough to choose the collections for the strict inequalities. The functor
on the square with two elements on every edge and the pairs of them on the diagonal, for both ways
around the square, has such collections in dimension one.

## Main results

* `ComplementaryLemmas.StrictBoxes.refinement`: the refinement of a strict choice of collections.
* `ComplementaryLemmas.StrictBoxes.nonempty_spatialRefinement_of_data`: the same on a partial order.
* `ComplementaryLemmas.StrictBoxes.nonempty_spatialRefinement_square`: the functor on the square.
-/

universe v₁ u₁ u

open CategoryTheory Bicategory BoxMap Burnside HomotopyCoherentDiagram

namespace ComplementaryLemmas

namespace StrictBoxes

variable {k : ℕ}

section General

variable {C : Type u₁} [Category.{v₁} C]
  {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete C) FiniteSet.{u}}
  (e : ∀ ⦃x y : C⦄ (f : x ⟶ y), Config k (F.map f.toLoc).source)

/-- The collections of two equal morphisms are equal, up to the relabelling along the equality. -/
theorem eq_relabel_castHom {x y : C} {f f' : x ⟶ y} (h : f = f') :
    e f' = relabel (castHom F h) (e f) := by
  subst h
  rfl

/-- The spatial refinement of a strict choice of collections of little boxes, one for every
morphism: a sequence of morphisms has the collection of its composite for all parameters. -/
noncomputable def refinement
    (hid : ∀ x : C, e (𝟙 x) = relabel (F.mapId ⟨x⟩) (unitBox k (F.obj ⟨x⟩)))
    (hcomp : ∀ ⦃x y z : C⦄ (f : x ⟶ y) (g : y ⟶ z),
      e (f ≫ g) = relabel (F.mapComp f.toLoc g.toLoc) (boxComp (e g) (e f))) :
    SpatialRefinement F k :=
  SpatialRefinement.ofBoxes (fun _ _ p => ContinuousMap.const _ (e (composePath p)))
    (fun x _ => hid x)
    (fun p f g q _ _ => by
      have key : ∀ {x y z : C} (a : x ⟶ y) (b : y ⟶ z) (c : x ⟶ z) (h : a ≫ b = c),
          e c = relabel (compHom F a b c h) (boxComp (e b) (e a)) := by
        rintro x y z a b _ rfl
        exact hcomp a b
      exact key _ _ _ (composePath_split p f g q))
    (fun p f g q _ _ => eq_relabel_castHom e (composePath_contract p f g q))
    (fun q _ => eq_relabel_castHom e (composePath_id_first q))
    (fun p q _ _ _ => eq_relabel_castHom e (composePath_id_middle p q))
    (fun p _ => eq_relabel_castHom e (composePath_id_last p))

end General

section Order

variable {P : Type u₁} [PartialOrder P] (D : PosetLax.Data P FiniteSet.{u})
  (e : ∀ ⦃a b : P⦄ (h : a < b), Config k (D.map h).source)

/-- The collections of little boxes of all inequalities: the full boxes for the identities. -/
def boxesOfWitness : ∀ {a b : P} (w : PosetLax.Witness a b), Config k (D.mapW w).source
  | _, _, .refl a => unitBox k (D.obj a)
  | _, _, .lt h => e h

/-- A functor on a partial order has a spatial refinement if the strict inequalities have
collections of little boxes that compose. -/
theorem nonempty_spatialRefinement_of_data
    (hcomp : ∀ ⦃a b c : P⦄ (h₁ : a < b) (h₂ : b < c),
      e (h₁.trans h₂) = relabel (D.mapComp h₁ h₂) (boxComp (e h₂) (e h₁))) :
    Nonempty (SpatialRefinement D.toFunctor k) := by
  have hW : ∀ {a b c : P} (w₁ : PosetLax.Witness a b) (w₂ : PosetLax.Witness b c)
      (w : PosetLax.Witness a c), boxesOfWitness D e w =
        relabel (D.mapCompW' w₁ w₂ w)
          (boxComp (boxesOfWitness D e w₂) (boxesOfWitness D e w₁)) := by
    intro a b c w₁ w₂ w
    obtain rfl := Subsingleton.elim w (w₁.comp w₂)
    rw [D.mapCompW'_self]
    cases w₁ with
    | refl =>
      refine Eq.trans ?_ (congrArg (relabel _) (boxComp_unitBox_left (boxesOfWitness D e w₂)).symm)
      exact ((relabel_comp _ _ _).symm.trans
        (congrArg (relabel · (boxesOfWitness D e w₂)) (λ_ (D.mapW w₂)).inv_hom_id)).symm
    | lt h₁ =>
      cases w₂ with
      | refl =>
        refine Eq.trans ?_ (congrArg (relabel _) (boxComp_unitBox_right (e h₁)).symm)
        exact ((relabel_comp _ _ _).symm.trans
          (congrArg (relabel · (e h₁)) (ρ_ (D.map h₁)).inv_hom_id)).symm
      | lt h₂ => exact hcomp h₁ h₂
  have hid : ∀ {x : P} (w : PosetLax.Witness x x) (h : 𝟙 (D.obj x) = D.mapW w),
      boxesOfWitness D e w = relabel (eqToHom h) (unitBox k (D.obj x)) := by
    intro x w h
    obtain rfl := Subsingleton.elim w (PosetLax.Witness.refl x)
    rfl
  exact ⟨refinement (F := D.toFunctor)
    (fun a b f => boxesOfWitness D e (PosetLax.Witness.ofLE (leOfHom f)))
    (fun x => hid _ (congrArg D.mapW (Subsingleton.elim (PosetLax.Witness.refl x) _)))
    fun x y z f g => hW _ _ _⟩

end Order

section Square

open Published3.BurnsideFunctor

attribute [local instance] Cube.homOrder

/-- The first and the last third of the unit interval, as the little boxes of two elements. -/
noncomputable def thirds : Config 1 (onePointSpan Bool).source :=
  Config.ofCoord _ (fun b _ => bif b then 2 / 3 else 0) (fun b _ => bif b then 1 else 1 / 3)
    (fun b _ => by cases b <;> norm_num) (fun b _ => by cases b <;> norm_num)
    (fun b _ => by cases b <;> norm_num) fun a b hab _ =>
      ⟨0, by cases a <;> cases b <;> first | exact absurd rfl hab | norm_num⟩

/-- The little boxes of the elements on an inequality of the square: thirds on the edges, and
thirds of thirds on the diagonal. -/
noncomputable def squareBoxes (x y : Bool × Bool) :
    Config 1 (onePointSpan (SquareElements x y)).source := by
  obtain ⟨_ | _, _ | _⟩ := x <;> obtain ⟨_ | _, _ | _⟩ := y <;>
    first
    | exact thirds
    | exact (boxComp thirds thirds).reindex (fun p => ⟨p, rfl⟩)
        (fun _ _ h => congrArg Subtype.val h) _ fun _ _ _ => rfl

/-- **A refinement of dimension one.**  The functor on the square with two elements on every edge
whose elements on the diagonal are the pairs of elements of two edges, for both ways around the
square, has a spatial refinement of dimension one. -/
theorem nonempty_spatialRefinement_square :
    Nonempty (SpatialRefinement (squareFunctor fun _ => Equiv.refl _) 1) := by
  refine nonempty_spatialRefinement_of_data (squareData fun _ => Equiv.refl _)
    (fun a b _ => squareBoxes (coords a) (coords b)) fun a b c h₁ h₂ => ?_
  have key : ∀ {x y z : Bool × Bool} (h₁ : y < x) (h₂ : z < y), squareBoxes x z =
      relabel (⟨(Equiv.subtypeUnivEquiv fun _ => rfl).trans (squareComp (Equiv.refl _) h₁ h₂),
        fun _ => rfl, fun _ => rfl⟩ : Correspondence.Hom
          (onePointSpan (SquareElements x y) ≫ onePointSpan (SquareElements y z))
          (onePointSpan (SquareElements x z)))
        (boxComp (squareBoxes y z) (squareBoxes x y)) := by
    rintro ⟨_ | _, _ | _⟩ ⟨_ | _, _ | _⟩ ⟨_ | _, _ | _⟩ h₁ h₂ <;>
      first
      | rfl
      | exact absurd h₁ (by rw [lt_iff_le_not_ge]; decide)
      | exact absurd h₂ (by rw [lt_iff_le_not_ge]; decide)
  exact key (coords_lt h₁) (coords_lt h₂)

end Square

end StrictBoxes

end ComplementaryLemmas
