/-
Tests for the action groupoid of the homomorphisms into a group up to conjugation.
-/
import Canon.FiniteGauge.HomGroupoid
import Canon.Lemmas.Covering.OrbitCount
import Mathlib.CategoryTheory.Groupoid
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.GroupTheory.Subgroup.Centralizer

/-!
# Tests for `FiniteGauge.HomGroupoid`

* The objects of `HomGroupoid H G` are the homomorphisms `H →* G`, the object of `r` being
  `HomGroupoid.of r`.
* The arrows from `r` to `r'` are the elements `g` of `G` with `g r g⁻¹ = r'`: every arrow has
  such a label, every `g` is the label of an arrow from `r` to `g r g⁻¹`, an arrow is determined
  by its label, and arrows compose by multiplying labels.  So an arrow from `r` to `r'` exists
  exactly when `r'` is a conjugate of `r`, every arrow is invertible, and the endomorphisms of
  `r` are the centraliser of its image: as many, and the same group by the label.
* The one-object case: the endomorphisms of the trivial homomorphism are the whole group, and
  for a trivial `H` it is the only object, so that the groupoid is the group `G` as a groupoid
  with one object.
* The action is the conjugation action `MonoidHom.conjMulAction` which the lemmas on the
  classification of bundles use.
* For a commutative group there are arrows only from a homomorphism to itself.
* For the integers, whose homomorphisms are given by the image of `1`, it is the groupoid of
  the group acting on itself by conjugation: the isomorphism classes are the conjugacy classes.
* An example: for the homomorphisms from the integers to the permutations of three letters,
  which are given by the image of `1`, the transposition `(1 2)` is an arrow from the
  homomorphism with value `(0 1)` to the one with value `(0 2)`; the `3`-cycle `c = (0 1) (1 2)`
  is an arrow from the homomorphism with value `(0 1)` to the one with value `c (0 1) c⁻¹ = (1 2)`
  and not to the one with value `c⁻¹ (0 1) c = (0 2)`, which fixes the side of the conjugation;
  there is no arrow from the homomorphism with value `(0 1)` to the trivial one.
-/

namespace FiniteGauge

namespace HomGroupoid

open CategoryTheory

variable {H G : Type*} [Monoid H] [Group G]

/-- The objects of the action groupoid are the homomorphisms: `of` is a bijection from the
homomorphisms to the objects, with inverse `toMonoidHom`. -/
theorem bijective_of : Function.Bijective (of : (H →* G) → HomGroupoid H G) :=
  ⟨fun _ _ h => congrArg toMonoidHom h, fun ρ => ⟨toMonoidHom ρ, rfl⟩⟩

/-- The homomorphism of the object of a homomorphism `r` is `r`. -/
theorem toMonoidHom_of (r : H →* G) : toMonoidHom (of r : HomGroupoid H G) = r :=
  rfl

/-- An arrow of the action groupoid from `r` to `r'` has a label `g` in the group, and
`r' γ = g * r γ * g⁻¹` for all `γ`. -/
theorem hom_apply {r r' : H →* G} (φ : (of r : HomGroupoid H G) ⟶ of r') (γ : H) :
    r' γ = label φ * r γ * (label φ)⁻¹ := by
  have h : (MulAut.conj (label φ)).toMonoidHom.comp r = r' := φ.property
  exact (DFunLike.congr_fun h γ).symm

/-- An arrow of the action groupoid is determined by its label. -/
theorem hom_ext {ρ ρ' : HomGroupoid H G} (φ ψ : ρ ⟶ ρ') (h : label φ = label ψ) : φ = ψ :=
  Subtype.ext h

/-- Every element `g` of the group is the label of an arrow from `r` to `g r g⁻¹`. -/
theorem exists_hom_label_eq (r : H →* G) (g : G) :
    ∃ φ : (of r : HomGroupoid H G) ⟶ of ((MulAut.conj g).toMonoidHom.comp r), label φ = g :=
  ⟨⟨g, rfl⟩, rfl⟩

/-- Arrows compose by multiplying their labels: the arrow `g : ρ ⟶ ρ'` followed by
`h : ρ' ⟶ ρ''` has the label `h * g`. -/
theorem label_comp {ρ ρ' ρ'' : HomGroupoid H G} (φ : ρ ⟶ ρ') (ψ : ρ' ⟶ ρ'') :
    label (φ ≫ ψ) = label ψ * label φ :=
  rfl

/-- The identity arrow has the label `1`. -/
theorem label_id (ρ : HomGroupoid H G) : label (𝟙 ρ) = 1 :=
  rfl

/-- An arrow from `r` to `r'` exists exactly when `r'` is a conjugate of `r`. -/
theorem nonempty_hom_iff (r r' : H →* G) :
    Nonempty ((of r : HomGroupoid H G) ⟶ of r') ↔ ∃ g : G, ∀ γ, r' γ = g * r γ * g⁻¹ := by
  constructor
  · rintro ⟨φ⟩
    exact ⟨label φ, hom_apply φ⟩
  · rintro ⟨g, hg⟩
    exact ⟨⟨g, MonoidHom.ext fun γ => (hg γ).symm⟩⟩

/-- Every arrow of the action groupoid is invertible: it is a groupoid. -/
theorem isIso_hom {ρ ρ' : HomGroupoid H G} (φ : ρ ⟶ ρ') : IsIso φ := by
  have h : (label φ)⁻¹ • ρ'.back = ρ.back := by
    have h1 : label φ • ρ.back = ρ'.back := φ.property
    rw [← h1, inv_smul_smul]
  exact ⟨⟨⟨(label φ)⁻¹, h⟩, Subtype.ext (inv_mul_cancel (label φ)),
    Subtype.ext (mul_inv_cancel (label φ))⟩⟩

/-- The action of the group on the objects is the conjugation action
`MonoidHom.conjMulAction` on the homomorphisms: an arrow with label `g` from `r` ends at the
homomorphism `g • r` of that action. -/
theorem hom_eq_conjMulAction {r r' : H →* G} (φ : (of r : HomGroupoid H G) ⟶ of r') :
    r' = (letI := MonoidHom.conjMulAction H G; label φ • r) :=
  (φ.property).symm

/-- The endomorphisms of `r` in the action groupoid are as many as the elements of the
centraliser of the image of `r`. -/
theorem card_end (r : H →* G) :
    Nat.card (End (of r : HomGroupoid H G)) =
      Nat.card (Subgroup.centralizer (Set.range r)) := by
  rw [← MonoidHom.stabilizer_conjMulAction]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun _ => Iff.rfl)

/-- The endomorphisms of `r` in the action groupoid are the centraliser of the image of `r`, as
a group: the label is an isomorphism of groups from the endomorphisms of `r` onto the
centraliser. -/
theorem exists_end_mulEquiv_centralizer (r : H →* G) :
    ∃ e : End (of r : HomGroupoid H G) ≃* Subgroup.centralizer (Set.range r),
      ∀ φ, (e φ : G) = label φ := by
  refine ⟨{ toFun := fun φ => ⟨label φ, ?_⟩
            invFun := fun c => ⟨c.1, MonoidHom.ext fun γ => ?_⟩
            left_inv := fun φ => rfl
            right_inv := fun c => rfl
            map_mul' := fun φ ψ => rfl }, fun φ => rfl⟩
  · rintro _ ⟨γ, rfl⟩
    have h := hom_apply φ γ
    rw [eq_mul_inv_iff_mul_eq] at h
    exact h
  · have h := c.2 (r γ) ⟨γ, rfl⟩
    change c.1 * r γ * c.1⁻¹ = r γ
    rw [mul_inv_eq_iff_eq_mul]
    exact h.symm

/-- The endomorphisms of the trivial homomorphism are the whole group `G`, the label being an
isomorphism of groups. -/
theorem exists_end_one_mulEquiv :
    ∃ e : End (of (1 : H →* G) : HomGroupoid H G) ≃* G, ∀ φ, e φ = label φ := by
  refine ⟨{ toFun := fun φ => label φ
            invFun := fun g => ⟨g, MonoidHom.ext fun γ => ?_⟩
            left_inv := fun φ => rfl
            right_inv := fun g => rfl
            map_mul' := fun φ ψ => rfl }, fun φ => rfl⟩
  change g * 1 * g⁻¹ = 1
  rw [mul_one, mul_inv_cancel]

/-- The one-object case: when `H` is trivial, the trivial homomorphism is the only object, so
that the action groupoid is the group `G` as a groupoid with one object. -/
theorem eq_of_one [Subsingleton H] (ρ : HomGroupoid H G) : ρ = of 1 := by
  obtain ⟨r, rfl⟩ := bijective_of.2 ρ
  refine congrArg of (MonoidHom.ext fun γ => ?_)
  rw [Subsingleton.elim γ 1, map_one, map_one]

/-- For a commutative group there are arrows only from a homomorphism to itself. -/
theorem nonempty_hom_iff_of_commGroup {A : Type*} [CommGroup A] (r r' : H →* A) :
    Nonempty ((of r : HomGroupoid H A) ⟶ of r') ↔ r = r' := by
  rw [nonempty_hom_iff]
  constructor
  · rintro ⟨g, hg⟩
    refine MonoidHom.ext fun γ => ?_
    rw [hg γ, mul_comm, inv_mul_cancel_left]
  · rintro rfl
    exact ⟨1, fun γ => by rw [one_mul, inv_one, mul_one]⟩

/-- For the integers, whose homomorphisms are given by the image of `1`, the action groupoid
is the group acting on itself by conjugation: there is an arrow from the homomorphism with
value `a` to the one with value `b` exactly when `a` and `b` are conjugate. -/
theorem nonempty_hom_zpowersHom_iff (a b : G) :
    Nonempty ((of (zpowersHom G a) : HomGroupoid (Multiplicative ℤ) G) ⟶ of (zpowersHom G b)) ↔
      IsConj a b := by
  rw [nonempty_hom_iff, isConj_iff]
  constructor
  · rintro ⟨g, hg⟩
    have h := hg (Multiplicative.ofAdd 1)
    change b ^ (1 : ℤ) = g * a ^ (1 : ℤ) * g⁻¹ at h
    rw [zpow_one, zpow_one] at h
    exact ⟨g, h.symm⟩
  · rintro ⟨g, rfl⟩
    refine ⟨g, fun n => ?_⟩
    change (g * a * g⁻¹) ^ (Multiplicative.toAdd n) = g * a ^ (Multiplicative.toAdd n) * g⁻¹
    rw [conj_zpow]

/-- An example: in the permutations of three letters, the transposition `(1 2)` is the label of
an arrow from the homomorphism of the integers with value `(0 1)` to the one with value
`(0 2)`. -/
theorem exists_hom_zpowersHom_swap :
    ∃ φ : (of (zpowersHom _ (Equiv.swap (0 : Fin 3) 1)) :
        HomGroupoid (Multiplicative ℤ) (Equiv.Perm (Fin 3))) ⟶
          of (zpowersHom _ (Equiv.swap (0 : Fin 3) 2)),
      label φ = Equiv.swap (1 : Fin 3) 2 := by
  refine ⟨⟨Equiv.swap (1 : Fin 3) 2, MonoidHom.ext fun n => ?_⟩, rfl⟩
  change Equiv.swap (1 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1 ^ (Multiplicative.toAdd n) *
    (Equiv.swap (1 : Fin 3) 2)⁻¹ = Equiv.swap (0 : Fin 3) 2 ^ (Multiplicative.toAdd n)
  rw [← conj_zpow]
  exact congrArg (· ^ (Multiplicative.toAdd n)) (by decide)

/-- A value that fixes the side of the conjugation: the `3`-cycle `c = (0 1) (1 2)`, which sends
`0` to `1` and `1` to `2`, is the label of an arrow from the homomorphism of the integers with
value `(0 1)` to the one with value `c (0 1) c⁻¹ = (1 2)`. -/
theorem exists_hom_zpowersHom_cycle :
    ∃ φ : (of (zpowersHom _ (Equiv.swap (0 : Fin 3) 1)) :
        HomGroupoid (Multiplicative ℤ) (Equiv.Perm (Fin 3))) ⟶
          of (zpowersHom _ (Equiv.swap (1 : Fin 3) 2)),
      label φ = Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2 := by
  refine ⟨⟨Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2, MonoidHom.ext fun n => ?_⟩, rfl⟩
  change Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2 *
      Equiv.swap (0 : Fin 3) 1 ^ (Multiplicative.toAdd n) *
    (Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2)⁻¹ =
      Equiv.swap (1 : Fin 3) 2 ^ (Multiplicative.toAdd n)
  rw [← conj_zpow]
  exact congrArg (· ^ (Multiplicative.toAdd n)) (by decide)

/-- The same `3`-cycle `c` is not the label of an arrow from the homomorphism with value `(0 1)`
to the one with value `c⁻¹ (0 1) c = (0 2)`: the arrow labelled `c` goes to `c ρ c⁻¹`, not to
`c⁻¹ ρ c`. -/
theorem not_exists_hom_zpowersHom_cycle :
    ¬ ∃ φ : (of (zpowersHom _ (Equiv.swap (0 : Fin 3) 1)) :
        HomGroupoid (Multiplicative ℤ) (Equiv.Perm (Fin 3))) ⟶
          of (zpowersHom _ (Equiv.swap (0 : Fin 3) 2)),
      label φ = Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2 := by
  rintro ⟨φ, hφ⟩
  have h := hom_apply φ (Multiplicative.ofAdd 1)
  rw [hφ] at h
  change Equiv.swap (0 : Fin 3) 2 ^ (1 : ℤ) =
    Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1 ^ (1 : ℤ) *
      (Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2)⁻¹ at h
  rw [zpow_one, zpow_one] at h
  exact absurd h (by decide)

/-- Something that fails: there is no arrow from the homomorphism of the integers with value
`(0 1)` to the trivial homomorphism, which is not conjugate to it. -/
theorem isEmpty_hom_zpowersHom_swap_one :
    IsEmpty ((of (zpowersHom _ (Equiv.swap (0 : Fin 3) 1)) :
      HomGroupoid (Multiplicative ℤ) (Equiv.Perm (Fin 3))) ⟶ of 1) := by
  refine ⟨fun φ => ?_⟩
  have h := hom_apply φ (Multiplicative.ofAdd 1)
  change (1 : Equiv.Perm (Fin 3)) =
    label φ * Equiv.swap (0 : Fin 3) 1 ^ (1 : ℤ) * (label φ)⁻¹ at h
  rw [zpow_one, eq_mul_inv_iff_mul_eq, one_mul, left_eq_mul] at h
  exact absurd h (by decide)

end HomGroupoid

end FiniteGauge
