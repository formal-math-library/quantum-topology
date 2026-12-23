import Canon.AlgebraicGeometry.Spectral.FormalGroup.Coordinate
import Canon.AlgebraicGeometry.Spectral.FormalGroup.Coordinate.Sanity
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Nilpotent.Basic

universe u

open CategoryTheory AlgebraicGeometry

namespace HT.Witnesses.AlgebraicGeometry.Spectral.FormalGroup.Coordinate

/-- `Ĝ_m(A)`: the units `u` of `A` with `u - 1` nilpotent. -/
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

variable (R : Type u) [CommRing R]

/-- The multiplicative formal group `Ĝ_m` over `R`, `A ↦ {u ∈ Aˣ | u - 1 nilpotent}`. -/
def multiplicativeFormalGroup : CommAlgCat.{u} R ⥤ AddCommGrpCat.{u} where
  obj A := AddCommGrpCat.of (Additive (unipotentUnits (A : Type u)))
  map {A B} f := AddCommGrpCat.ofHom (MonoidHom.toAdditive
    { toFun := fun v => ⟨Units.map (f.hom.toRingHom : (A : Type u) →* B) v.1,
        mem_unipotentUnits_map f.hom.toRingHom v.2⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun v w => Subtype.ext (map_mul _ v.1 w.1) })
  map_id _ := rfl
  map_comp _ _ := rfl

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

@[simp]
lemma coe_unipotentCoord (A : Type u) [CommRing A] (x : Additive (unipotentUnits A)) :
    (unipotentCoord A x : A) = ((Additive.toMul x : unipotentUnits A) : Aˣ) - 1 :=
  rfl

/-- The standard coordinate `t = u - 1` on `Ĝ_m`. -/
noncomputable def multiplicativeCoordinate :
    FormalGroupCoordinate (𝟭 (CommAlgCat.{u} R)) (multiplicativeFormalGroup R) where
  toFun A x := unipotentCoord (A : Type u) x
  bijective A := (unipotentCoord (A : Type u)).bijective
  naturality {A B} f x := Subtype.ext <| by
    have h := map_sub f.hom
      (((Additive.toMul x : unipotentUnits (A : Type u)) : (A : Type u)ˣ) : A) 1
    rw [map_one] at h
    exact h.symm
  map_zero A := Subtype.ext (sub_self (1 : (A : Type u)))

/-- The coordinatized formal group `(Ĝ_m, t)` over `ℤ`, with `t = u - 1`. -/
noncomputable def multiplicativeFormalGroupWithCoordinate : FormalGroupWithCoordinate ℤ :=
  ⟨multiplicativeFormalGroup ℤ, multiplicativeCoordinate ℤ⟩

/-- The coordinate `t` on `Ĝ_m` is not additive: over `ℤ/8` the point `u = 3` has `t = 2`, and
`t(u · u) = t(9) = 0`, whereas `2 + 2 = 4`. The group law in `t` is `x + y + xy`. -/
theorem multiplicativeCoordinate_two_add_two :
    ∃ x : (multiplicativeFormalGroup ℤ).obj (CommAlgCat.of ℤ (ZMod 8)),
      ((multiplicativeCoordinate ℤ).toFun _ x).1 = 2 ∧
      ((multiplicativeCoordinate ℤ).toFun _ (x + x)).1 = 0 := by
  let v : (ZMod 8)ˣ := ⟨3, 3, by decide, by decide⟩
  have hm : v ∈ unipotentUnits (ZMod 8) := mem_nilradical.2 ⟨3, by decide⟩
  refine ⟨Additive.ofMul ⟨v, hm⟩, ?_, ?_⟩
  · change (3 : ZMod 8) - 1 = 2
    decide
  · change (3 * 3 : ZMod 8) - 1 = 0
    decide

end HT.Witnesses.AlgebraicGeometry.Spectral.FormalGroup.Coordinate

