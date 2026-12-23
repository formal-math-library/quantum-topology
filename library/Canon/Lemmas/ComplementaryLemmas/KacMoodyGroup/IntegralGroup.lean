import Canon.Lemmas.ComplementaryLemmas.KacMoodyGroup.RegularFunctions
import Mathlib.Algebra.Group.Shrink

/-!
# Existence of the integral Kac–Moody group

For every Kac–Moody root datum there is an integral Kac–Moody group.
-/

noncomputable section

open CategoryTheory

universe u

namespace ComplementaryLemmas.KacMoodyGroup

open IntegralKacMoody

variable {I X : Type*} [Finite I] [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (D : KacMoodyRootDatum I X)

/-- The minimal Kac–Moody group over the rational numbers is small in every universe. -/
instance : Small.{u} (D.MinimalKacMoodyGroup ℚ) := by
  have : Small.{u} X := small_of_injective (Module.Free.chooseBasis ℤ X).equivFun.injective
  have : Small.{u} (Multiplicative X →* ℚˣ) := small_of_injective (β := X → ℚˣ)
    (f := fun t x ↦ t (.ofAdd x)) fun t t' h ↦ MonoidHom.ext (congrFun h)
  let gen : (Multiplicative X →* ℚˣ) ⊕ (ℤˣ × I × ℚ) → D.MinimalKacMoodyGroup ℚ :=
    Sum.elim (MinimalKacMoody.torus D ℚ) fun p ↦
      MinimalKacMoody.rootHom D ℚ p.1 p.2.1 (.ofAdd p.2.2)
  refine small_of_surjective (f := fun l : List _ ↦ (l.map gen).prod) fun g ↦ ?_
  induction g using MinimalKacMoody.induction_on with
  | torus t => exact ⟨[.inl t], List.prod_singleton⟩
  | rootHom s i a => exact ⟨[.inr (s, i, a.toAdd)], List.prod_singleton⟩
  | mul g h hg hh =>
    obtain ⟨l, rfl⟩ := hg
    obtain ⟨l', rfl⟩ := hh
    exact ⟨l ++ l', (congrArg List.prod List.map_append).trans List.prod_append⟩

variable [DecidableEq I]

/-- The minimal Kac–Moody group over the rational numbers, with its regular functions and its
Schubert pieces. -/
def regularGroup : FunctionGroup (D.MinimalKacMoodyGroup ℚ) (List I) where
  functions := regularFunctions D
  piece := schubertPiece D
  exists_mem := exists_mem_schubertPiece
  one_mem := one_mem_schubertPiece
  exists_mul_mem w w' := ⟨w ++ w', fun _ hg _ hh ↦ mul_mem_schubertPiece hg hh⟩
  exists_inv_mem w := ⟨w.reverse, fun _ hg ↦ inv_mem_schubertPiece hg⟩
  exists_int := exists_apply_one
  exists_mul := exists_apply_mul
  exists_inv := exists_apply_inv

instance (R : Type u) [CommRing R] : Small.{u} ((regularGroup D).Point R) :=
  small_of_injective (β := regularFunctions D → R) (f := fun χ ↦ χ.1) fun _ _ h ↦
    Subtype.ext (DFunLike.coe_injective h)

/-- The points over a ring, in the universe of this ring. -/
def shrinkPoint (R : Type u) [CommRing R] :
    Shrink.{u} ((regularGroup D).Point R) ≃* (regularGroup D).Point R := Shrink.mulEquiv

/-- The groups of points of the integral group. -/
def integralFunctor : CommRingCat.{u} ⥤ GrpCat.{u} where
  obj R := .of (Shrink.{u} ((regularGroup D).Point R))
  map {R S} φ := GrpCat.ofHom ((shrinkPoint D S).symm.toMonoidHom.comp
    (((regularGroup D).mapPoint φ.hom).comp (shrinkPoint D R).toMonoidHom))
  map_id R := GrpCat.hom_ext (MonoidHom.ext fun g ↦ (shrinkPoint D R).symm_apply_apply g)
  map_comp {R S T} φ ψ := by
    refine GrpCat.hom_ext (MonoidHom.ext fun g ↦ congrArg (shrinkPoint D T).symm ?_)
    exact congrArg ((regularGroup D).mapPoint ψ.hom) ((shrinkPoint D S).apply_symm_apply
      ((regularGroup D).mapPoint φ.hom (shrinkPoint D R g))).symm

/-- The integral Kac–Moody group of a root datum. -/
def integralGroup : KacMoodyRootDatum.IntegralKacMoodyGroup.{u} D where
  functor := integralFunctor D
  value {R} g := (shrinkPoint D R g).1
  value_map {R S} φ g := congrArg Subtype.val ((shrinkPoint D S).apply_symm_apply _)
  value_injective R := Subtype.val_injective.comp (shrinkPoint D R).injective
  mem_range_value {R} χ := by
    constructor
    · rintro ⟨g, rfl⟩
      exact (shrinkPoint D R g).2
    · exact fun h ↦ ⟨(shrinkPoint D R).symm ⟨χ, h⟩,
        congrArg Subtype.val ((shrinkPoint D R).apply_symm_apply _)⟩
  ofMinimal := (shrinkPoint D (ULift.{u} ℚ)).symm.toMonoidHom.comp
    ((regularGroup D).ofGroup (ULift.ringEquiv.{0, u} (R := ℚ)).symm.toRingHom)
  value_ofMinimal g f := congrArg (fun χ : (regularGroup D).Point (ULift.{u} ℚ) ↦ χ.1 f)
    ((shrinkPoint D (ULift.{u} ℚ)).apply_symm_apply _)
  borel R := ((regularGroup D).points R (MinimalKacMoody.borel D ℚ) ⟨[], subset_rfl⟩).comap
    (shrinkPoint D R).toMonoidHom
  mem_borel g := Iff.rfl
  unipotentRadical R := ((regularGroup D).points R (MinimalKacMoody.unipotentRadical D ℚ)
    ⟨[], fun _ h ↦ Subgroup.mem_sup_right h⟩).comap (shrinkPoint D R).toMonoidHom
  mem_unipotentRadical g := Iff.rfl

/-- **Existence.** Every Kac–Moody root datum has an integral Kac–Moody group. -/
theorem nonempty_integralKacMoodyGroup : Nonempty (KacMoodyRootDatum.IntegralKacMoodyGroup.{u} D) :=
  ⟨integralGroup D⟩

end ComplementaryLemmas.KacMoodyGroup
