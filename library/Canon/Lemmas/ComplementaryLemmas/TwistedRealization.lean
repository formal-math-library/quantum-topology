import Canon.Lemmas.ComplementaryLemmas.FilteredTensorCategory

/-!
# A faithful functor that respects tensor products only object by object

The category `Twist` has two objects `0, 1`, added modulo 2, and `End(0) = End(1) = ℚˣ`, with the
product of `ℚˣ` as tensor product of maps. The functor `twist` sends both objects to `ℚ[0]`, and
`a ∈ ℚˣ` to `a` on the object `0` and to `a⁻¹` on `1`. So `twist(𝟙) ≅ ℚ[0]` and
`twist(X ⊗ Y) ≅ twist(X) ⊗ twist(Y)` for all `X, Y`, but no such isomorphisms are natural.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal TensorProduct

noncomputable section

namespace ComplementaryLemmas

/-- The objects `0, 1` of a symmetric monoidal category with all `End(i) = ℚˣ`. -/
structure Twist where
  /-- The class modulo 2. -/
  deg : ZMod 2

namespace Twist

instance : Category Twist where
  Hom X Y := {_a : ℚˣ // X.deg = Y.deg}
  id _ := ⟨1, rfl⟩
  comp f g := ⟨f.1 * g.1, f.2.trans g.2⟩
  id_comp _ := Subtype.ext (one_mul _)
  comp_id _ := Subtype.ext (mul_one _)
  assoc _ _ _ := Subtype.ext (mul_assoc _ _ _)

theorem hom_ext {X Y : Twist} {f g : X ⟶ Y} (h : f.1 = g.1) : f = g := Subtype.ext h

theorem id_val (X : Twist) : (𝟙 X : X ⟶ X).1 = 1 := rfl

theorem comp_val {X Y Z : Twist} (f : X ⟶ Y) (g : Y ⟶ Z) : (f ≫ g).1 = f.1 * g.1 := rfl

/-- The isomorphism `1 ∈ ℚˣ` between equal objects. -/
def isoOfEq {X Y : Twist} (h : X.deg = Y.deg) : X ≅ Y where
  hom := ⟨1, h⟩
  inv := ⟨1, h.symm⟩
  hom_inv_id := hom_ext (one_mul 1)
  inv_hom_id := hom_ext (one_mul 1)

theorem isoOfEq_hom {X Y : Twist} (h : X.deg = Y.deg) : (isoOfEq h).hom.1 = 1 := rfl

theorem isoOfEq_inv {X Y : Twist} (h : X.deg = Y.deg) : (isoOfEq h).inv.1 = 1 := rfl

instance : MonoidalCategoryStruct Twist where
  tensorObj X Y := ⟨X.deg + Y.deg⟩
  tensorUnit := ⟨0⟩
  tensorHom f g := ⟨f.1 * g.1, congrArg₂ (· + ·) f.2 g.2⟩
  whiskerLeft X _ _ f := ⟨f.1, congrArg (X.deg + ·) f.2⟩
  whiskerRight f Y := ⟨f.1, congrArg (· + Y.deg) f.2⟩
  associator X Y Z := isoOfEq (add_assoc X.deg Y.deg Z.deg)
  leftUnitor X := isoOfEq (zero_add X.deg)
  rightUnitor X := isoOfEq (add_zero X.deg)

theorem tensorHom_val {X Y X' Y' : Twist} (f : X ⟶ Y) (g : X' ⟶ Y') :
    (f ⊗ₘ g).1 = f.1 * g.1 := rfl

theorem whiskerLeft_val (X : Twist) {Y Z : Twist} (f : Y ⟶ Z) : (X ◁ f).1 = f.1 := rfl

theorem whiskerRight_val {X Y : Twist} (f : X ⟶ Y) (Z : Twist) : (f ▷ Z).1 = f.1 := rfl

theorem associator_val (X Y Z : Twist) : (α_ X Y Z).hom.1 = 1 := rfl

theorem leftUnitor_val (X : Twist) : (λ_ X).hom.1 = 1 := rfl

theorem rightUnitor_val (X : Twist) : (ρ_ X).hom.1 = 1 := rfl

instance : MonoidalCategory Twist where
  tensorHom_def _ _ := hom_ext rfl
  id_tensorHom_id _ _ := hom_ext (one_mul 1)
  tensorHom_comp_tensorHom _ _ _ _ := hom_ext (mul_mul_mul_comm _ _ _ _)
  whiskerLeft_id _ _ := rfl
  id_whiskerRight _ _ := rfl
  associator_naturality _ _ _ := hom_ext (by
    simp only [comp_val, tensorHom_val, associator_val, mul_one, one_mul, mul_assoc])
  leftUnitor_naturality _ := hom_ext (by
    simp only [comp_val, whiskerLeft_val, leftUnitor_val, mul_one, one_mul])
  rightUnitor_naturality _ := hom_ext (by
    simp only [comp_val, whiskerRight_val, rightUnitor_val, mul_one, one_mul])
  pentagon _ _ _ _ := hom_ext (by
    simp only [comp_val, whiskerLeft_val, whiskerRight_val, associator_val, mul_one])
  triangle _ _ := hom_ext (by
    simp only [comp_val, whiskerLeft_val, whiskerRight_val, associator_val, leftUnitor_val,
      rightUnitor_val, mul_one])

instance : BraidedCategory Twist where
  braiding X Y := isoOfEq (add_comm X.deg Y.deg)
  braiding_naturality_right _ _ _ _ := hom_ext (mul_comm _ _)
  braiding_naturality_left _ _ := hom_ext (mul_comm _ _)
  hexagon_forward _ _ _ := hom_ext rfl
  hexagon_reverse _ _ _ := hom_ext rfl

/-- The number by which `a ∈ End(X) = ℚˣ` acts: `a` for `X = 0` and `a⁻¹` for `X = 1`. -/
def scale (X : Twist) : ℚˣ →* ℚˣ := if X.deg = 0 then MonoidHom.id ℚˣ else invMonoidHom

theorem scale_injective (X : Twist) : Function.Injective X.scale := by
  rw [scale]
  split_ifs
  exacts [Function.injective_id, inv_injective]

/-- Multiplication by a number, as an endomorphism of `ℚ[0]`. -/
def homothety (a : ℚ) : FDFilteredVectCat.unit ℚ ⟶ FDFilteredVectCat.unit ℚ :=
  ObjectProperty.homMk ⟨a • LinearMap.id, fun i => by
    rintro _ ⟨x, hx, rfl⟩
    exact ((FDFilteredVectCat.unit ℚ).obj.fil i).smul_mem a hx⟩

theorem homothety_one : homothety 1 = 𝟙 _ :=
  ObjectProperty.hom_ext _ (FilteredVectCat.Hom.ext (one_smul ℚ LinearMap.id))

theorem homothety_mul (a b : ℚ) : homothety (a * b) = homothety a ≫ homothety b :=
  ObjectProperty.hom_ext _ (FilteredVectCat.Hom.ext (LinearMap.ext fun x : ℚ =>
    (by ring : a * b * x = b * (a * x))))

theorem homothety_injective : Function.Injective homothety := fun a b h => by
  have h1 : a * 1 = b * 1 := congrArg (fun φ => φ.hom.hom (1 : ℚ)) h
  rwa [mul_one, mul_one] at h1

end Twist

open Twist

/-- The functor to filtered vector spaces that sends both objects to `ℚ[0]`, and `a ∈ ℚˣ` to `a` on
the object `0` and to `a⁻¹` on the object `1`. -/
def twist : Twist ⥤ FDFilteredVectCat ℚ where
  obj _ := FDFilteredVectCat.unit ℚ
  map {X _} f := homothety (X.scale f.1 : ℚˣ)
  map_id X := by rw [id_val, map_one, Units.val_one, homothety_one]
  map_comp {X Y Z} f g := by
    obtain ⟨X⟩ := X
    obtain ⟨Y⟩ := Y
    obtain ⟨a, h⟩ := f
    obtain rfl : X = Y := h
    rw [comp_val, map_mul, Units.val_mul, homothety_mul]

instance : twist.Faithful where
  map_injective {X _ _ _} h := hom_ext (X.scale_injective (Units.ext (homothety_injective h)))

/-- No tensor product structure on `twist` is natural: `2 ∈ End(0)` and the object `1` would give
`2 = 2⁻¹`. -/
theorem isEmpty_monoidal_twist : IsEmpty twist.Monoidal := by
  refine ⟨fun h => ?_⟩
  let c : ℚˣ := Units.mk0 2 two_ne_zero
  let m : ℚ ⊗[ℚ] ℚ →ₗ[ℚ] ℚ := (μ twist ⟨0⟩ ⟨1⟩).hom.hom
  have hm : m (((c : ℚ) * 1) ⊗ₜ 1) = (c⁻¹ : ℚˣ) * m (1 ⊗ₜ 1) :=
    congrArg (fun φ => φ.hom.hom ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)))
      (μ_natural_left twist (⟨c, rfl⟩ : (⟨0⟩ : Twist) ⟶ ⟨0⟩) ⟨1⟩)
  let d : ℚ →ₗ[ℚ] ℚ ⊗[ℚ] ℚ := (Functor.OplaxMonoidal.δ twist ⟨0⟩ ⟨1⟩).hom.hom
  have hd : d (m (1 ⊗ₜ 1)) = 1 ⊗ₜ 1 := congrArg (fun φ => φ.hom.hom ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)))
    (Functor.Monoidal.μ_δ twist ⟨0⟩ ⟨1⟩)
  rw [← smul_eq_mul, ← TensorProduct.smul_tmul', map_smul, smul_eq_mul] at hm
  have h0 : m (1 ⊗ₜ 1) = 0 := by
    have : (c : ℚ) = 2 := rfl
    rw [Units.val_inv_eq_inv_val, this] at hm
    linarith
  rw [h0, map_zero] at hd
  have := congrArg (TensorProduct.lid ℚ ℚ) hd
  rw [map_zero, TensorProduct.lid_tmul, one_smul] at this
  exact zero_ne_one this

end ComplementaryLemmas
