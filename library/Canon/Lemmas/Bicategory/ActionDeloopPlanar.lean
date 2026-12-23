import Canon.CategoryTheory.Bicategory.Semistrict.PlanarPivotal
import Canon.Lemmas.Bicategory.ActionDeloopAdjoint

/-!
# Monoidal planar pivotal structures on the delooping of an action

On the semistrict monoidal 2-category `ActionDeloop.monoidal D` a planar pivotal structure with
the units `χ x a` is monoidal when the units are compatible with the two actions of the tensor
data `D`.

## Main definitions and results

* `ActionDeloop.planarMonoidal D χ hχ hl hr`: the monoidal planar pivotal structure with the
  units `χ x a`.
* `ActionDeloop.onePlanar D`: the monoidal planar pivotal structure with identity units.
* `ActionDeloop.trivialPlanar Q χ hχ`: the monoidal planar pivotal structure on the trivial
  tensor data with the units `χ a`.
* `ActionDeloop.adj_unit_elt_eq_twist`: in every monoidal planar pivotal structure the chosen
  unit of a 1-morphism at an object `x` is the chosen unit of the 1-morphism with the same
  element at the unit object, twisted by `x`.
-/

open CategoryTheory Bicategory

namespace ActionDeloop

variable {Q A K : Type} [AddCommGroup A] [CommMonoid K] [Monoid Q] (D : TensorData Q A K)

/-- The monoidal planar pivotal structure on `monoidal D` with the units `χ x a`, for a family
`χ` of units which is multiplicative in `a`, with `χ (x * y) (D.act x a) = χ y a` and
`χ (x * y) a = D.twist y (χ x a)`. -/
def planarMonoidal (χ : Q → A → Kˣ) (hχ : ∀ x a b, χ x (a + b) = χ x a * χ x b)
    (hl : ∀ x y a, χ (x * y) (D.act x a) = χ y a)
    (hr : ∀ x y a, χ (x * y) a = Units.map (D.twist y) (χ x a)) : (monoidal D).PlanarPivotal where
  toPlanarPivotal := planar χ hχ
  dual_tensorLeft _ _ _ _ := hom_ext (by simp)
  dual_tensorRight _ _ _ _ := hom_ext (by simp)
  unit_tensorLeft _ _ _ _ := elt_injective (by simp [hl])
  counit_tensorLeft _ _ _ _ := elt_injective (by simp [hl])
  unit_tensorRight _ _ _ _ := elt_injective (by simp [hr])
  counit_tensorRight _ _ _ _ := elt_injective (by simp [hr])

section PlanarPivotal

variable {D} (P : (monoidal D).PlanarPivotal)

/-- In a monoidal planar pivotal structure on `monoidal D` the chosen unit of a left tensor
product `z ⊠ f` is that of `f`. -/
theorem adj_unit_elt_tensorLeft (z : Obj Q A K) {x y : Obj Q A K} (f : x ⟶ y) :
    Hom₂.elt (P.adj (((monoidal D).tensorLeft z).obj f)).unit = Hom₂.elt (P.adj f).unit := by
  simpa using congrArg Hom₂.elt (P.unit_tensorLeft z f)

/-- In a monoidal planar pivotal structure on `monoidal D` the chosen unit of a right tensor
product `f ⊠ z` is that of `f` twisted by `z`. -/
theorem adj_unit_elt_tensorRight (z : Obj Q A K) {x y : Obj Q A K} (f : x ⟶ y) :
    Hom₂.elt (P.adj (((monoidal D).tensorRight z).obj f)).unit =
      D.twist z.as (Hom₂.elt (P.adj f).unit) := by
  simpa using congrArg Hom₂.elt (P.unit_tensorRight z f)

/-- In a monoidal planar pivotal structure on `monoidal D` the chosen unit of a 1-morphism `f`
at an object `x` is the chosen unit of the 1-morphism with the same element at the unit object,
twisted by `x`. -/
theorem adj_unit_elt_eq_twist {x y : Obj Q A K} (f : x ⟶ y) :
    Hom₂.elt (P.adj f).unit =
      D.twist x.as (Hom₂.elt (P.adj (hom (⟨1⟩ : Obj Q A K) (Hom.elt f))).unit) := by
  rw [← adj_unit_elt_tensorRight P x (hom ⟨1⟩ (Hom.elt f))]
  exact adj_unit_elt_congr P.toPlanarPivotal (Obj.ext (one_mul x.as).symm)
    ((eq_of_hom f).symm.trans (Obj.ext (one_mul x.as).symm)) rfl

end PlanarPivotal

variable (χ : Q → A → Kˣ) (hχ : ∀ x a b, χ x (a + b) = χ x a * χ x b)
  (hl : ∀ x y a, χ (x * y) (D.act x a) = χ y a)
  (hr : ∀ x y a, χ (x * y) a = Units.map (D.twist y) (χ x a))

/-- The element of the chosen unit of `f` in `planarMonoidal D χ hχ hl hr` is `χ x f`. -/
@[simp]
theorem planarMonoidal_adj_unit_elt {x y : Obj Q A K} (f : x ⟶ y) :
    Hom₂.elt ((planarMonoidal D χ hχ hl hr).adj f).unit = χ x.as (Hom.elt f) :=
  rfl

/-- The element of the chosen counit of `f` in `planarMonoidal D χ hχ hl hr` is
`(χ x f)⁻¹`. -/
@[simp]
theorem planarMonoidal_adj_counit_elt {x y : Obj Q A K} (f : x ⟶ y) :
    Hom₂.elt ((planarMonoidal D χ hχ hl hr).adj f).counit = ((χ x.as (Hom.elt f))⁻¹ : Kˣ) :=
  rfl

/-- The element of the chosen adjoint of `f` in `planarMonoidal D χ hχ hl hr` is the negative
of the element of `f`. -/
@[simp]
theorem planarMonoidal_dual_elt {x y : Obj Q A K} (f : x ⟶ y) :
    Hom.elt ((planarMonoidal D χ hχ hl hr).dual f) = -Hom.elt f :=
  rfl

section Trivial

variable {Q A K : Type} [AddCommGroup A] [CommMonoid K] [Monoid Q] (χ : A → Kˣ)
  (hχ : ∀ a b, χ (a + b) = χ a * χ b)

/-- Units which do not depend on the object are compatible with the trivial action on
1-morphisms. -/
theorem trivialData_act_comp (x : Q) (a : A) : χ ((trivialData Q A K).act x a) = χ a :=
  rfl

/-- Units which do not depend on the object are compatible with the trivial action on
2-morphisms. -/
theorem trivialData_twist_comp (y : Q) (a : A) :
    χ a = Units.map ((trivialData Q A K).twist y) (χ a) :=
  Units.ext rfl

variable (Q) in
/-- The monoidal planar pivotal structure on `monoidal (trivialData Q A K)` with the units
`χ a`, the same at every object, for a multiplicative family `χ` of units. -/
def trivialPlanar : (monoidal (trivialData Q A K)).PlanarPivotal :=
  planarMonoidal (trivialData Q A K) (fun _ => χ) (fun _ => hχ)
    (fun x _ => trivialData_act_comp χ x) (fun _ => trivialData_twist_comp χ)

/-- The element of the chosen unit of `f` in `trivialPlanar Q χ hχ` is `χ f`. -/
@[simp]
theorem trivialPlanar_adj_unit_elt {x y : Obj Q A K} (f : x ⟶ y) :
    Hom₂.elt ((trivialPlanar Q χ hχ).adj f).unit = χ (Hom.elt f) :=
  rfl

/-- The element of the chosen counit of `f` in `trivialPlanar Q χ hχ` is `(χ f)⁻¹`. -/
@[simp]
theorem trivialPlanar_adj_counit_elt {x y : Obj Q A K} (f : x ⟶ y) :
    Hom₂.elt ((trivialPlanar Q χ hχ).adj f).counit = ((χ (Hom.elt f))⁻¹ : Kˣ) :=
  rfl

/-- The element of the chosen adjoint of `f` in `trivialPlanar Q χ hχ` is the negative of the
element of `f`. -/
@[simp]
theorem trivialPlanar_dual_elt {x y : Obj Q A K} (f : x ⟶ y) :
    Hom.elt ((trivialPlanar Q χ hχ).dual f) = -Hom.elt f :=
  rfl

end Trivial

section One

variable {Q A K : Type} [AddCommGroup A] [CommMonoid K] [Monoid Q] (D : TensorData Q A K)

/-- The monoidal planar pivotal structure on `monoidal D` with identity units: the chosen
adjoint of a 1-morphism `a` is `-a`, with the unit `1` and the counit `1`. -/
def onePlanar : (monoidal D).PlanarPivotal :=
  planarMonoidal D (fun _ _ => 1) (fun _ _ _ => (mul_one 1).symm) (fun _ _ _ => rfl)
    (fun _ y _ => (map_one (Units.map (D.twist y))).symm)

/-- The element of the chosen unit of `f` in `onePlanar D` is `1`. -/
@[simp]
theorem onePlanar_adj_unit_elt {x y : Obj Q A K} (f : x ⟶ y) :
    Hom₂.elt ((onePlanar D).adj f).unit = 1 :=
  rfl

/-- The element of the chosen counit of `f` in `onePlanar D` is `1`. -/
@[simp]
theorem onePlanar_adj_counit_elt {x y : Obj Q A K} (f : x ⟶ y) :
    Hom₂.elt ((onePlanar D).adj f).counit = 1 :=
  congrArg Units.val (inv_one : (1 : Kˣ)⁻¹ = 1)

/-- The element of the chosen adjoint of `f` in `onePlanar D` is the negative of the element of
`f`. -/
@[simp]
theorem onePlanar_dual_elt {x y : Obj Q A K} (f : x ⟶ y) :
    Hom.elt ((onePlanar D).dual f) = -Hom.elt f :=
  rfl

end One

end ActionDeloop
