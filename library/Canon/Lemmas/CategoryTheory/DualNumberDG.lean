/-
The dual numbers as a differential graded symmetric monoidal category with one object.
-/
import Mathlib.Algebra.DualNumber
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The dual numbers as a differential graded symmetric monoidal category

The graded commutative algebra `ℚ[ε]/ε²`, with `ε` of odd degree and the differential `dε = c`,
is a differential graded symmetric monoidal category over `ℚ` with one object: its morphisms are
the dual numbers, composed and tensored by multiplication.  As `ε² = 0`, the signs of the
graded interchange law do not occur, so that it is a symmetric monoidal category in the plain
sense, with the differential as further structure.

## Main definitions

* `CategoryTheory.DualNumberDG c`: the one-object symmetric monoidal category `ℚ[ε]/ε²`.
* `CategoryTheory.DualNumberDG.d c`: its differential, the `ℚ`-linear map with `d 1 = 0` and
  `dε = c`.
* `CategoryTheory.DualNumberDG.scale c c' s`: the functor `ε ↦ sε` from `ℚ[ε]/ε²` with `dε = c`
  to `ℚ[ε]/ε²` with `dε = c'`, a lax symmetric monoidal functor with identity comparison maps.
-/

open CategoryTheory MonoidalCategory

namespace CategoryTheory

/-- The differential graded symmetric monoidal category with one object whose algebra of
endomorphisms is `ℚ[ε]/ε²` with the differential `dε = c`. -/
def DualNumberDG (_c : ℚ) : Type := Unit

namespace DualNumberDG

variable {c c' : ℚ}

/-- The morphisms are the dual numbers, composed by multiplication. -/
instance category : Category (DualNumberDG c) where
  Hom _ _ := DualNumber ℚ
  id _ := 1
  comp f g := (f : DualNumber ℚ) * g
  id_comp f := one_mul (f : DualNumber ℚ)
  comp_id f := mul_one (f : DualNumber ℚ)
  assoc f g h := mul_assoc (f : DualNumber ℚ) g h

variable (c) in
/-- The object of `DualNumberDG c`. -/
def star : DualNumberDG c := ()

/-- The dual number `x` as an endomorphism of the object of `DualNumberDG c`. -/
def endMk (x : DualNumber ℚ) : star c ⟶ star c := x

/-- The dual number that a morphism of `DualNumberDG c` is. -/
def endVal {X Y : DualNumberDG c} (f : X ⟶ Y) : DualNumber ℚ := f

/-- The tensor product of morphisms is their product. -/
instance monoidalCategory : MonoidalCategory (DualNumberDG c) where
  tensorObj _ _ := star c
  whiskerLeft _ _ _ f := f
  whiskerRight f _ := f
  tensorHom f g := (show DualNumber ℚ from f) * (show DualNumber ℚ from g)
  tensorUnit := star c
  associator _ _ _ := Iso.refl _
  leftUnitor _ := Iso.refl _
  rightUnitor _ := Iso.refl _
  tensorHom_def f g := rfl
  id_tensorHom_id _ _ := one_mul (1 : DualNumber ℚ)
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ :=
    mul_mul_mul_comm (show DualNumber ℚ from f₁) f₂ g₁ g₂
  whiskerLeft_id _ _ := rfl
  id_whiskerRight _ _ := rfl
  associator_naturality f₁ f₂ f₃ :=
    (mul_one ((show DualNumber ℚ from f₁) * f₂ * f₃)).trans
      ((mul_assoc (show DualNumber ℚ from f₁) f₂ f₃).trans (one_mul _).symm)
  leftUnitor_naturality f :=
    (mul_one (show DualNumber ℚ from f)).trans (one_mul (show DualNumber ℚ from f)).symm
  rightUnitor_naturality f :=
    (mul_one (show DualNumber ℚ from f)).trans (one_mul (show DualNumber ℚ from f)).symm
  pentagon _ _ _ _ := by
    change (1 : DualNumber ℚ) * (1 * 1) = 1 * 1
    rw [one_mul]
  triangle _ _ := one_mul (1 : DualNumber ℚ)

/-- The symmetry is the identity. -/
instance symmetricCategory : SymmetricCategory (DualNumberDG c) where
  braiding _ _ := Iso.refl _
  braiding_naturality_right _ _ _ f :=
    (mul_one (show DualNumber ℚ from f)).trans (one_mul (show DualNumber ℚ from f)).symm
  braiding_naturality_left f _ :=
    (mul_one (show DualNumber ℚ from f)).trans (one_mul (show DualNumber ℚ from f)).symm
  hexagon_forward _ _ _ := by
    change (1 : DualNumber ℚ) * (1 * 1) = 1 * (1 * 1)
    rfl
  hexagon_reverse _ _ _ := by
    change (1 : DualNumber ℚ) * (1 * 1) = 1 * (1 * 1)
    rfl
  symmetry _ _ := one_mul (1 : DualNumber ℚ)

/-- The differential of `ℚ[ε]/ε²` with `dε = c`: the `ℚ`-linear map `a + bε ↦ bc`. -/
def d (c : ℚ) : DualNumber ℚ →ₗ[ℚ] DualNumber ℚ where
  toFun x := TrivSqZeroExt.inl (x.snd * c)
  map_add' x y := by
    rw [TrivSqZeroExt.snd_add, add_mul, TrivSqZeroExt.inl_add]
  map_smul' r x := by
    rw [TrivSqZeroExt.snd_smul, smul_eq_mul, mul_assoc, ← smul_eq_mul, TrivSqZeroExt.inl_smul,
      RingHom.id_apply]

/-- The differential of `ℚ[ε]/ε²` with `dε = c` sends `a + bε` to `bc`. -/
theorem d_apply (c : ℚ) (x : DualNumber ℚ) : d c x = TrivSqZeroExt.inl (x.snd * c) :=
  rfl

/-- The differential sends `ε` to `c`. -/
theorem d_eps (c : ℚ) : d c DualNumber.eps = algebraMap ℚ (DualNumber ℚ) c := by
  rw [d_apply, DualNumber.snd_eps, one_mul]
  rfl

/-- The differential sends `1` to `0`. -/
theorem d_one (c : ℚ) : d c 1 = 0 := by
  rw [d_apply, TrivSqZeroExt.snd_one, zero_mul, TrivSqZeroExt.inl_zero]

/-- The differential squares to zero. -/
theorem d_d (c : ℚ) (x : DualNumber ℚ) : d c (d c x) = 0 := by
  rw [d_apply, d_apply, TrivSqZeroExt.snd_inl, zero_mul, TrivSqZeroExt.inl_zero]

/-- The graded Leibniz rule, `ε` being of odd degree: `d (xy) = (dx) y + x̄ (dy)`, where
`x̄ = a - bε` for `x = a + bε`. -/
theorem d_mul (c : ℚ) (x y : DualNumber ℚ) :
    d c (x * y) = d c x * y + (TrivSqZeroExt.inl x.fst - TrivSqZeroExt.inr x.snd) * d c y := by
  ext
  · simp [d_apply]
    ring
  · simp [d_apply]
    ring

/-- The map `a + bε ↦ a + sbε` of the dual numbers. -/
def scaleMap (s : ℚ) (x : DualNumber ℚ) : DualNumber ℚ :=
  TrivSqZeroExt.inl x.fst + TrivSqZeroExt.inr (s * x.snd)

/-- The map `a + bε ↦ a + sbε` sends `1` to `1`. -/
theorem scaleMap_one (s : ℚ) : scaleMap s 1 = 1 := by
  ext <;> simp [scaleMap]

/-- The map `a + bε ↦ a + sbε` respects products. -/
theorem scaleMap_mul (s : ℚ) (x y : DualNumber ℚ) :
    scaleMap s (x * y) = scaleMap s x * scaleMap s y := by
  ext
  · simp [scaleMap]
  · simp [scaleMap]
    ring

/-- The map `a + bε ↦ a + sbε` sends `ε` to `sε`. -/
theorem scaleMap_eps (s : ℚ) : scaleMap s DualNumber.eps = s • DualNumber.eps := by
  ext <;> simp [scaleMap]

/-- The map `a + bε ↦ a + sbε` intertwines the differentials `dε = c` and `dε = c'` when
`s c' = c`. -/
theorem d_scaleMap {c c' s : ℚ} (h : s * c' = c) (x : DualNumber ℚ) :
    d c' (scaleMap s x) = scaleMap s (d c x) := by
  subst h
  ext
  · simp [d_apply, scaleMap]
    ring
  · simp [d_apply, scaleMap]

variable (c c') in
/-- The functor `ε ↦ sε` from `ℚ[ε]/ε²` with `dε = c` to `ℚ[ε]/ε²` with `dε = c'`. -/
def scale (s : ℚ) : DualNumberDG c ⥤ DualNumberDG c' where
  obj _ := star c'
  map f := scaleMap s f
  map_id _ := scaleMap_one s
  map_comp f g := scaleMap_mul s f g

/-- The functor `ε ↦ sε` is lax symmetric monoidal, with identities as comparison maps. -/
instance scale.laxBraided (s : ℚ) : (scale c c' s).LaxBraided where
  ε := 𝟙 _
  μ _ _ := 𝟙 _
  μ_natural_left f _ :=
    (mul_one (scaleMap s f)).trans (one_mul (scaleMap s f)).symm
  μ_natural_right _ f :=
    (mul_one (scaleMap s f)).trans (one_mul (scaleMap s f)).symm
  associativity _ _ _ := by
    change (1 : DualNumber ℚ) * (1 * scaleMap s 1) = 1 * (1 * 1)
    rw [scaleMap_one]
  left_unitality _ := by
    change (1 : DualNumber ℚ) = 1 * (1 * scaleMap s 1)
    rw [scaleMap_one, one_mul, one_mul]
  right_unitality _ := by
    change (1 : DualNumber ℚ) = 1 * (1 * scaleMap s 1)
    rw [scaleMap_one, one_mul, one_mul]
  braided _ _ := by
    change (1 : DualNumber ℚ) * scaleMap s 1 = 1 * 1
    rw [scaleMap_one]

/-- The comparison maps of the functor `ε ↦ sε` are identities. -/
theorem μ_scale (s : ℚ) (X Y : DualNumberDG c) :
    Functor.LaxMonoidal.μ (scale c c' s) X Y = 𝟙 _ :=
  rfl

/-- The unit comparison map of the functor `ε ↦ sε` is the identity. -/
theorem ε_scale (s : ℚ) : Functor.LaxMonoidal.ε (scale c c' s) = 𝟙 _ :=
  rfl

end DualNumberDG

end CategoryTheory
