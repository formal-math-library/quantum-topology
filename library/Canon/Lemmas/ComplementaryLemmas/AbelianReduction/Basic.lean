import Canon.AlgebraicGeometry.Group.PDivisible.AbelianScheme
import Mathlib.CategoryTheory.Monoidal.Cartesian.Over

/-!
# The reductions of an abelian scheme

The base change of an abelian scheme is an abelian scheme, and the isomorphism between two base
changes in a row and the base change along the composite respects the group laws.  So the reductions
of an abelian scheme over `R` modulo the powers of `p` fit together as group schemes.  Translation
by a point other than the unit is an isomorphism that does not respect the group law.

## Main definitions

* `ComplementaryLemmas.AbelianReduction.reduction`: the reduction modulo `pⁿ⁺¹`.
* `ComplementaryLemmas.AbelianReduction.reductionIso`: the next reduction, reduced once more.
* `ComplementaryLemmas.AbelianReduction.translation`: translation by a point of a group object.

## Main results

* `ComplementaryLemmas.AbelianReduction.isAbelianScheme_reduction`: the reductions are abelian schemes.
* `ComplementaryLemmas.AbelianReduction.isMonHom_reductionIso`: `reductionIso` respects the group laws.
* `ComplementaryLemmas.AbelianReduction.not_isMonHom_translation_comp`: it no longer does so after a
  translation by a point other than the unit.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped Obj

noncomputable section

namespace ComplementaryLemmas.AbelianReduction

section Translation

variable {C : Type*} [Category C] [CartesianMonoidalCategory C] {G : C} [GrpObj G]

/-- Translation `x ↦ a * x` by a point `a` of a group object. -/
def translation (a : 𝟙_ C ⟶ G) : G ≅ G where
  hom := (toUnit G ≫ a) * 𝟙 G
  inv := (toUnit G ≫ a)⁻¹ * 𝟙 G
  hom_inv_id := by
    rw [comp_mul, GrpObj.comp_inv, ← Category.assoc, comp_toUnit, Category.comp_id,
      inv_mul_cancel_left]
  inv_hom_id := by
    rw [comp_mul, ← Category.assoc, comp_toUnit, Category.comp_id, mul_inv_cancel_left]

/-- Translation by a point moves the unit to the point. -/
theorem one_comp_translation (a : 𝟙_ C ⟶ G) : η ≫ (translation a).hom = a := by
  have h1 : (η : 𝟙_ C ⟶ G) = 1 := by rw [Hom.one_def, toUnit_unit, Category.id_comp]
  rw [translation, comp_mul, ← Category.assoc, toUnit_unique (η ≫ toUnit G) (𝟙 _),
    Category.id_comp, Category.comp_id, h1, _root_.mul_one]

/-- Translation by a point is a homomorphism only if the point is the unit. -/
theorem not_isMonHom_translation {a : 𝟙_ C ⟶ G} (ha : a ≠ η) :
    ¬ IsMonHom (translation a).hom := fun h =>
  ha ((one_comp_translation a).symm.trans h.one_hom)

/-- An isomorphism that respects the group laws no longer does so after a translation by a point
other than the unit. -/
theorem not_isMonHom_translation_comp {H : C} [GrpObj H] (e : G ≅ H) [IsMonHom e.hom]
    {a : 𝟙_ C ⟶ G} (ha : a ≠ η) : ¬ IsMonHom (translation a ≪≫ e).hom := fun h => by
  refine ha ?_
  have h1 := h.one_hom
  rw [Iso.trans_hom, ← Category.assoc, one_comp_translation, ← IsMonHom.one_hom (f := e.hom),
    cancel_mono] at h1
  exact h1

end Translation

section BaseChange

variable {S T U : Scheme.{u}}

/-- The base change of an abelian scheme is an abelian scheme. -/
theorem isAbelianScheme_pullback (f : T ⟶ S) (A : Over S) [GrpObj A] [IsAbelianScheme A] :
    IsAbelianScheme ((Over.pullback f).obj A) where
  toSmooth := inferInstanceAs (Smooth (pullback.snd A.hom f))
  toIsProper := inferInstanceAs (IsProper (pullback.snd A.hom f))
  toGeometricallyConnected := inferInstanceAs (GeometricallyConnected (pullback.snd A.hom f))

/-- Base change along a composite is base change in two steps, as a homomorphism of group
schemes. -/
theorem isMonHom_pullbackComp (g : U ⟶ T) (f : T ⟶ S) (A : Over S) [GrpObj A] :
    IsMonHom (M := (Over.pullback (g ≫ f)).obj A)
      (N := (Over.pullback g).obj ((Over.pullback f).obj A)) ((Over.pullbackComp g f).hom.app A) :=
  Category.comp_id ((Over.pullbackComp g f).hom.app A) ▸
    ((Functor.mapMonNatTrans (Over.pullbackComp g f).hom).app (.mk A) ≫
      (Functor.mapMonCompIso (F := Over.pullback f) (G := Over.pullback g)).hom.app
        (.mk A)).isMonHom_hom

/-- The base change along a composite is the base change in two steps. -/
def pullbackIso {g : U ⟶ T} {f : T ⟶ S} {h : U ⟶ S} (w : g ≫ f = h) (A : Over S) :
    (Over.pullback h).obj A ≅ (Over.pullback g).obj ((Over.pullback f).obj A) :=
  eqToIso (congrArg (fun k => (Over.pullback k).obj A) w.symm) ≪≫ (Over.pullbackComp g f).app A

/-- The isomorphism between the base change along a composite and the base change in two steps
respects the group laws. -/
theorem isMonHom_pullbackIso {g : U ⟶ T} {f : T ⟶ S} {h : U ⟶ S} (w : g ≫ f = h) (A : Over S)
    [GrpObj A] : IsMonHom (pullbackIso w A).hom := by
  subst w
  have h : (pullbackIso rfl A).hom = (Over.pullbackComp g f).hom.app A := Category.id_comp _
  exact h ▸ isMonHom_pullbackComp g f A

end BaseChange

section Reduction

variable {R : Type u} [CommRing R] (p : ℕ) (A : Over (Spec (.of R)))

/-- The reduction of a scheme over `R` modulo `pⁿ⁺¹`. -/
def reduction (n : ℕ) : Over (Spec (.of (R ⧸ Ideal.span {(p : R) ^ (n + 1)}))) :=
  (Over.pullback (Spec.map (CommRingCat.ofHom
    (Ideal.Quotient.mk (Ideal.span {(p : R) ^ (n + 1)}))))).obj A

instance [GrpObj A] (n : ℕ) : GrpObj (reduction p A n) :=
  inferInstanceAs (GrpObj ((Over.pullback _).obj A))

/-- The reductions of an abelian scheme are abelian schemes. -/
theorem isAbelianScheme_reduction [GrpObj A] [IsAbelianScheme A] (n : ℕ) :
    IsAbelianScheme (reduction p A n) :=
  isAbelianScheme_pullback _ A

/-- The reduction modulo `pⁿ⁺¹` is the reduction of the one modulo `pⁿ⁺²`. -/
def reductionIso (n : ℕ) : reduction p A n ≅ (Over.pullback (Spec.map (CommRingCat.ofHom
    (Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr
      (pow_dvd_pow (p : R) (Nat.le_succ (n + 1)))))))).obj (reduction p A (n + 1)) :=
  pullbackIso (by rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, Ideal.Quotient.factor_comp_mk]) A

/-- The isomorphisms between the reductions of a group scheme respect the group laws. -/
theorem isMonHom_reductionIso [GrpObj A] (n : ℕ) : IsMonHom (reductionIso p A n).hom :=
  isMonHom_pullbackIso _ A

end Reduction

end ComplementaryLemmas.AbelianReduction
