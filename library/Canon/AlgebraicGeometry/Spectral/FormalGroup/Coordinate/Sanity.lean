import Canon.AlgebraicGeometry.Spectral.FormalGroup.Coordinate
import Mathlib.Data.ZMod.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.RingTheory.Nilpotent.Basic

universe u

open CategoryTheory

namespace AlgebraicGeometry

section Helpers

variable (R : Type u) [CommRing R]

/-- The additive formal group `Ĝ_a = Â¹` with its addition, `A ↦ Nil(A)`. -/
def additiveFormalGroup : CommAlgCat.{u} R ⥤ AddCommGrpCat.{u} where
  obj A := AddCommGrpCat.of ↥(nilradical (A : Type u))
  map f := AddCommGrpCat.ofHom
    { toFun := fun x => ⟨f.hom x.1, mem_nilradical.2 ((mem_nilradical.1 x.2).map f.hom)⟩
      map_zero' := Subtype.ext (map_zero f.hom)
      map_add' := fun x y => Subtype.ext (map_add f.hom x.1 y.1) }
  map_id _ := rfl
  map_comp _ _ := rfl

variable {R}

/-- The standard coordinate `t` on `Ĝ_a` (base-changed along `X`), the identity of `Nil`. -/
def idCoordinate {C : Type*} [Category C] (X : C ⥤ CommAlgCat.{u} R) :
    FormalGroupCoordinate X (X ⋙ additiveFormalGroup R) where
  toFun _ x := x
  bijective _ := Function.bijective_id
  naturality _ _ := rfl
  map_zero _ := rfl

/-- The coordinate `-t` on `Ĝ_a` (base-changed along `X`). -/
def negCoordinate {C : Type*} [Category C] (X : C ⥤ CommAlgCat.{u} R) :
    FormalGroupCoordinate X (X ⋙ additiveFormalGroup R) where
  toFun c x := (-x : (additiveFormalGroup R).obj (X.obj c))
  bijective c := (Equiv.neg ((additiveFormalGroup R).obj (X.obj c))).bijective
  naturality f x := Subtype.ext (map_neg (X.map f).hom x.1).symm
  map_zero c := Subtype.ext (show -(0 : (X.obj c : Type u)) = 0 from neg_zero)

end Helpers

/-- `Â¹(ℤ/8) = Nil(ℤ/8) = {0, 2, 4, 6}` has four points: the formal affine line is neither the
affine line `𝔸¹` (eight points) nor its first-order neighbourhood `{a² = 0}` (two points).
Catalogue: ht-con-formal-affine-line. -/
theorem card_formalAffineLine_obj_zmod_eight :
    Nat.card ((formalAffineLine ℤ).obj (CommAlgCat.of ℤ (ZMod 8))) = 4 := by
  have key : ∀ x : ZMod 8, IsNilpotent x ↔ x ^ 3 = 0 := by
    intro x
    refine ⟨fun hx => ?_, fun h => ⟨3, h⟩⟩
    obtain ⟨n, hn⟩ := hx
    rcases (by decide : ∀ y : ZMod 8, y ^ 3 = 0 ∨ y ^ 2 = 1) x with h | h
    · exact h
    · have h0 : (x ^ 2) ^ n = 0 := by rw [← pow_mul, mul_comm, pow_mul, hn, zero_pow two_ne_zero]
      rw [h, one_pow] at h0
      exact absurd h0 (by decide)
  calc Nat.card ((formalAffineLine ℤ).obj (CommAlgCat.of ℤ (ZMod 8)))
      = Nat.card {x : ZMod 8 // x ^ 3 = 0} :=
        Nat.card_congr (Equiv.subtypeEquivRight fun x => mem_nilradical.trans (key x))
    _ = 4 := by rw [Nat.card_eq_fintype_card]; decide

/-- Over the reduced ring `ℤ` the formal affine line has only its base point: `Â¹(ℤ) = {0}`.
Catalogue: ht-con-formal-affine-line. -/
theorem subsingleton_formalAffineLine_obj_int :
    Subsingleton ((formalAffineLine ℤ).obj (CommAlgCat.of ℤ ℤ)) :=
  ⟨fun x y => Subtype.ext ((mem_nilradical.1 (Subtype.property x)).eq_zero.trans
    (mem_nilradical.1 (Subtype.property y)).eq_zero.symm)⟩

/-- The additive formal group `Ĝ_a` has a coordinate, the standard coordinate `t`.
Catalogue: ht-def-coordinate-on-a-formal-group-2. -/
theorem nonempty_coordinate_additiveFormalGroup :
    Nonempty (FormalGroupCoordinate (𝟭 (CommAlgCat.{0} ℤ)) (𝟭 _ ⋙ additiveFormalGroup ℤ)) :=
  ⟨idCoordinate _⟩

/-- A coordinate respects base points: the translation `x ↦ x + 2` of `Ĝ_a` over `ℤ/4` is a natural
bijection `Ĝ_a ≅ Â¹`, but it is not a coordinate.
Catalogue: ht-def-coordinate-on-a-formal-group-2. -/
theorem not_exists_coordinate_translation_two :
    ¬ ∃ t : FormalGroupCoordinate (𝟭 (CommAlgCat.{0} (ZMod 4))) (additiveFormalGroup (ZMod 4)),
      ∀ (A : CommAlgCat.{0} (ZMod 4)) (x : (additiveFormalGroup (ZMod 4)).obj A),
        @Eq (A : Type) (Subtype.val (t.toFun A x)) (Subtype.val x + 2) := by
  rintro ⟨t, ht⟩
  have h := ht (CommAlgCat.of (ZMod 4) (ZMod 4)) 0
  rw [t.map_zero] at h
  change (0 : ZMod 4) = 0 + 2 at h
  exact absurd h (by decide)

/-- A coordinate is an isomorphism: the zero map `Ĝ_a → Â¹` over `ℤ/4` is natural and preserves the
base point, but it is not a coordinate.
Catalogue: ht-def-coordinate-on-a-formal-group-2. -/
theorem not_exists_coordinate_const_zero :
    ¬ ∃ t : FormalGroupCoordinate (𝟭 (CommAlgCat.{0} (ZMod 4))) (additiveFormalGroup (ZMod 4)),
      ∀ (A : CommAlgCat.{0} (ZMod 4)) (x : (additiveFormalGroup (ZMod 4)).obj A),
        t.toFun A x = ((formalAffineLine (ZMod 4)).obj A).point := by
  rintro ⟨t, ht⟩
  have h2 : (2 : ZMod 4) ∈ nilradical (ZMod 4) := mem_nilradical.2 ⟨2, by decide⟩
  let A := CommAlgCat.of (ZMod 4) (ZMod 4)
  have h := (t.bijective A).1 ((ht A (⟨2, h2⟩ : nilradical (ZMod 4))).trans (ht A 0).symm)
  have h3 : (2 : ZMod 4) = 0 := congrArg Subtype.val h
  exact absurd h3 (by decide)

/-- A coordinatized formal group is a pair, not a formal group that has a coordinate:
`(Ĝ_a, t)` and `(Ĝ_a, -t)` over `ℤ` have the same formal group and are different.
Catalogue: ht-def-coordinatized-formal-group. -/
theorem exists_formalGroupWithCoordinate_ne_of_toFunctor_eq :
    ∃ P Q : FormalGroupWithCoordinate ℤ, P.toFunctor = Q.toFunctor ∧ P ≠ Q := by
  refine ⟨⟨_, idCoordinate (𝟭 _)⟩, ⟨_, negCoordinate (𝟭 _)⟩, rfl, fun h => ?_⟩
  simp only [FormalGroupWithCoordinate.mk.injEq, heq_eq_eq, true_and] at h
  have h2 : (2 : ZMod 8) ∈ nilradical (ZMod 8) := mem_nilradical.2 ⟨3, by decide⟩
  have h' := congrArg (fun t : FormalGroupCoordinate (𝟭 (CommAlgCat.{0} ℤ))
      (𝟭 _ ⋙ additiveFormalGroup ℤ) => Subtype.val (t.toFun (CommAlgCat.of ℤ (ZMod 8))
        (⟨2, h2⟩ : nilradical (ZMod 8)))) h
  change (2 : ZMod 8) = -2 at h'
  exact absurd h' (by decide)

/-- The formal group of any coordinatized formal group over `ℤ` has exactly four `ℤ/8`-points, since
the coordinate identifies them with `Nil(ℤ/8)`.
Catalogue: ht-def-coordinatized-formal-group. -/
theorem card_toFunctor_obj_zmod_eight (P : FormalGroupWithCoordinate ℤ) :
    Nat.card (P.toFunctor.obj (CommAlgCat.of ℤ (ZMod 8))) = 4 :=
  (Nat.card_congr (Equiv.ofBijective _ (P.coordinate.bijective (CommAlgCat.of ℤ (ZMod 8))))).trans
    card_formalAffineLine_obj_zmod_eight

/-- Over the zero ring a formal group has at most one coordinate: `Coord(Ĝ_a)(0)` is a subsingleton,
because every algebra over the zero ring is zero.
Catalogue: ht-not-coord-g-functor-of-coordinates. -/
theorem subsingleton_coordinateFunctor_obj_punit :
    Subsingleton ((coordinateFunctor (additiveFormalGroup ℤ)).obj
      (CommAlgCat.of ℤ PUnit.{1})) := by
  constructor
  intro t t'
  refine FormalGroupCoordinate.ext (funext fun B => funext fun x => ?_)
  have h01 : (0 : B.right) = 1 := (map_zero B.hom.hom).symm.trans
    ((congrArg B.hom.hom (rfl : (0 : CommAlgCat.of ℤ PUnit.{1}) = 1)).trans (map_one B.hom.hom))
  have hs : Subsingleton B.right := subsingleton_of_zero_eq_one h01
  exact Subtype.ext (@Subsingleton.elim _ hs _ _)

/-- `Coord(Ĝ_a)(ℤ/8)` has two different points, the base changes of `t` and `-t`, which differ at
`2 ∈ Nil(ℤ/8)`.
Catalogue: ht-not-coord-g-functor-of-coordinates. -/
theorem exists_ne_coordinateFunctor_obj_zmod_eight :
    ∃ t t' : (coordinateFunctor (additiveFormalGroup ℤ)).obj (CommAlgCat.of ℤ (ZMod 8)),
      t ≠ t' := by
  refine ⟨idCoordinate (Under.forget _), negCoordinate (Under.forget _), fun h => ?_⟩
  have h2 : (2 : ZMod 8) ∈ nilradical (ZMod 8) := mem_nilradical.2 ⟨3, by decide⟩
  have h' := congrArg (fun t : FormalGroupCoordinate (Under.forget (CommAlgCat.of ℤ (ZMod 8)))
      (Under.forget (CommAlgCat.of ℤ (ZMod 8)) ⋙ additiveFormalGroup ℤ) =>
    Subtype.val (t.toFun (Under.mk (𝟙 (CommAlgCat.of ℤ (ZMod 8))))
      (⟨2, h2⟩ : nilradical (ZMod 8)))) h
  change (2 : ZMod 8) = -2 at h'
  exact absurd h' (by decide)

namespace MultiplicativePrep

/-- `Ĝ_m(A)`, the units `u` of `A` with `u - 1` nilpotent. -/
def unipotentUnits (A : Type u) [CommRing A] : Subgroup Aˣ where
  carrier := {v | (v : A) - 1 ∈ nilradical A}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    change ((a * b : Aˣ) : A) - 1 ∈ nilradical A
    have e : ((a * b : Aˣ) : A) - 1 = (a : A) * ((b : A) - 1) + ((a : A) - 1) := by
      push_cast; ring
    rw [e]
    exact add_mem (Ideal.mul_mem_left _ _ hb) ha
  inv_mem' {a} ha := by
    change ((a⁻¹ : Aˣ) : A) - 1 ∈ nilradical A
    have e : ((a⁻¹ : Aˣ) : A) - 1 = -((a⁻¹ : Aˣ) : A) * ((a : A) - 1) := by
      rw [neg_mul, mul_sub, Units.inv_mul]; ring
    rw [e]
    exact Ideal.mul_mem_left _ _ ha

lemma mem_unipotentUnits {A : Type u} [CommRing A] {v : Aˣ} :
    v ∈ unipotentUnits A ↔ (v : A) - 1 ∈ nilradical A :=
  Iff.rfl

lemma mem_unipotentUnits_map {A B : Type u} [CommRing A] [CommRing B] (g : A →+* B) {v : Aˣ}
    (hv : v ∈ unipotentUnits A) : Units.map (g : A →* B) v ∈ unipotentUnits B := by
  change ((Units.map (g : A →* B) v : Bˣ) : B) - 1 ∈ nilradical B
  rw [Units.coe_map, MonoidHom.coe_coe, ← map_one g, ← map_sub]
  exact mem_nilradical.2 ((mem_nilradical.1 hv).map g)

/-- The coordinate `t = u - 1` on `Ĝ_m(A)`, as a bijection `Ĝ_m(A) ≃ Nil(A)`. -/
noncomputable def unipotentCoord (A : Type u) [CommRing A] :
    Additive (unipotentUnits A) ≃ nilradical A where
  toFun x := ⟨((Additive.toMul x : unipotentUnits A) : Aˣ) - 1,
    mem_unipotentUnits.1 (Additive.toMul x).2⟩
  invFun y := Additive.ofMul ⟨(IsNilpotent.isUnit_add_one (mem_nilradical.1 y.2)).unit, by
    rw [mem_unipotentUnits, IsUnit.unit_spec, add_sub_cancel_right]; exact y.2⟩
  left_inv x := by
    apply Additive.toMul.injective
    apply Subtype.ext
    apply Units.ext
    simp
  right_inv y := Subtype.ext (by simp)

end MultiplicativePrep

open MultiplicativePrep in
/-- The multiplicative formal group `Ĝ_m` over `R`, `A ↦ {u ∈ Aˣ | u - 1 nilpotent}`
under multiplication. -/
def multiplicativeFormalGroupPrep (R : Type u) [CommRing R] :
    CommAlgCat.{u} R ⥤ AddCommGrpCat.{u} where
  obj A := AddCommGrpCat.of (Additive (unipotentUnits (A : Type u)))
  map {A B} f := AddCommGrpCat.ofHom (MonoidHom.toAdditive
    { toFun := fun v => ⟨Units.map (f.hom.toRingHom : (A : Type u) →* B) v.1,
        mem_unipotentUnits_map f.hom.toRingHom v.2⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun v w => Subtype.ext (map_mul _ v.1 w.1) })
  map_id _ := rfl
  map_comp _ _ := rfl

open MultiplicativePrep in
/-- The standard coordinate `t = u - 1` on `Ĝ_m` over `R`. -/
noncomputable def multiplicativeCoordinatePrep (R : Type u) [CommRing R] :
    FormalGroupCoordinate (𝟭 (CommAlgCat.{u} R)) (multiplicativeFormalGroupPrep R) where
  toFun A x := unipotentCoord (A : Type u) x
  bijective A := (unipotentCoord (A : Type u)).bijective
  naturality {A B} f x := Subtype.ext <| by
    have h := map_sub f.hom
      (((Additive.toMul x : unipotentUnits (A : Type u)) : (A : Type u)ˣ) : A) 1
    rw [map_one] at h
    exact h.symm
  map_zero A := Subtype.ext (sub_self (1 : (A : Type u)))

/-- The standard coordinate `t = u - 1` on the multiplicative formal group `Ĝ_m` over `ℤ`: the
natural bijection `Ĝ_m(A) ≃ Nil(A)`, `u ↦ u - 1`, sending `1` to `0`. It is not additive: the group
law in `t` is `x + y + xy` (`gmCoordinate_prepWitness_two_add_two`).
Catalogue: ht-def-coordinate-on-a-formal-group-2. -/
noncomputable def gmCoordinate_prepWitness :
    FormalGroupCoordinate (𝟭 (CommAlgCat.{0} ℤ)) (multiplicativeFormalGroupPrep ℤ) :=
  multiplicativeCoordinatePrep ℤ

/-- The coordinatized formal group `(Ĝ_m, t)` over `ℤ`, with `t = u - 1`.
Catalogue: ht-def-coordinatized-formal-group. -/
noncomputable def gmWithCoord_prepWitness :
    FormalGroupWithCoordinate ℤ :=
  ⟨multiplicativeFormalGroupPrep ℤ, gmCoordinate_prepWitness⟩

/-- The coordinate `t = u - 1` on `Ĝ_m` is not additive: over `ℤ/8` the point `u = 3` has `t = 2`,
and `t(u · u) = t(9) = 0`, whereas `2 + 2 = 4`.
Catalogue: ht-def-coordinate-on-a-formal-group-2. -/
theorem gmCoordinate_prepWitness_two_add_two :
    ∃ x : (multiplicativeFormalGroupPrep ℤ).obj (CommAlgCat.of ℤ (ZMod 8)),
      (gmCoordinate_prepWitness.toFun _ x).1 = 2 ∧
      (gmCoordinate_prepWitness.toFun _ (x + x)).1 = 0 := by
  let v : (ZMod 8)ˣ := ⟨3, 3, by decide, by decide⟩
  have hm : v ∈ MultiplicativePrep.unipotentUnits (ZMod 8) := mem_nilradical.2 ⟨3, by decide⟩
  refine ⟨Additive.ofMul ⟨v, hm⟩, ?_, ?_⟩
  · change (3 : ZMod 8) - 1 = 2
    decide
  · change (3 * 3 : ZMod 8) - 1 = 0
    decide

end AlgebraicGeometry

