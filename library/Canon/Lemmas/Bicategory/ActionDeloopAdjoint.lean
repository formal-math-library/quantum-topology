import Canon.CategoryTheory.Bicategory.Pivotal
import Canon.Lemmas.Bicategory.ActionDeloop

/-!
# Adjunctions and planar pivotal structures in the delooping of an action

In the delooping `ActionDeloop.Obj Q A K` of a monoid `Q` acting on a commutative group `A` a
1-morphism `a` has the right adjoint `-a`, and a unit and a counit of an adjunction are elements
of `K` inverse to each other.  A planar pivotal structure is a choice of a unit `χ x a` for
every object `x` and every element `a`, multiplicative in `a`.

## Main definitions and results

* `ActionDeloop.adjOfUnit`: the adjunction with a given unit.
* `ActionDeloop.planar χ hχ`: the planar pivotal structure with the units `χ x a`.
* `ActionDeloop.dual_elt`, `ActionDeloop.adj_unit_elt_comp`, `ActionDeloop.adj_unit_elt_id`,
  `ActionDeloop.adj_unit_elt_mul_adj_counit_elt`: in every planar pivotal structure the chosen
  adjoint of `a` is `-a`, the units are multiplicative, and the counit is the inverse of the
  unit.
* `ActionDeloop.rightTrace_elt`: the element of the right planar trace of a 2-endomorphism.
-/

open CategoryTheory Bicategory

namespace ActionDeloop

variable {Q A K : Type} [AddCommGroup A] [CommMonoid K]

/-- The unit and the counit of an adjunction have inverse elements. -/
theorem unit_elt_mul_counit_elt {x y : Obj Q A K} {f : x ⟶ y} {g : y ⟶ x} (adj : f ⊣ g) :
    Hom₂.elt adj.unit * Hom₂.elt adj.counit = 1 := by
  have h := congrArg Hom₂.elt adj.left_triangle
  simpa [leftZigzag, bicategoricalComp] using h

/-- A right adjoint of a 1-morphism `a` is `-a`. -/
theorem elt₁_eq_neg_of_adjunction {x y : Obj Q A K} {f : x ⟶ y} {g : y ⟶ x} (adj : f ⊣ g) :
    Hom.elt g = -Hom.elt f := by
  have h : (0 : A) = Hom.elt f + Hom.elt g := elt₁_eq_of_hom₂ adj.unit
  exact eq_neg_of_add_eq_zero_right h.symm

/-- The unit of the identity adjunction has the element `1`. -/
@[simp]
theorem id_unit_elt (x : Obj Q A K) : Hom₂.elt (Bicategory.Adjunction.id x).unit = 1 := by
  simp [Bicategory.Adjunction.id]

/-- The counit of the identity adjunction has the element `1`. -/
@[simp]
theorem id_counit_elt (x : Obj Q A K) : Hom₂.elt (Bicategory.Adjunction.id x).counit = 1 := by
  simp [Bicategory.Adjunction.id]

/-- The element of the unit of a composite of adjunctions is the product of the elements of
their units. -/
@[simp]
theorem comp_unit_elt {x y z : Obj Q A K} {f₁ : x ⟶ y} {g₁ : y ⟶ x} {f₂ : y ⟶ z} {g₂ : z ⟶ y}
    (adj₁ : f₁ ⊣ g₁) (adj₂ : f₂ ⊣ g₂) :
    Hom₂.elt (adj₁.comp adj₂).unit = Hom₂.elt adj₁.unit * Hom₂.elt adj₂.unit := by
  simp [Bicategory.Adjunction.comp, bicategoricalComp]

/-- The element of the counit of a composite of adjunctions is the product of the elements of
their counits. -/
@[simp]
theorem comp_counit_elt {x y z : Obj Q A K} {f₁ : x ⟶ y} {g₁ : y ⟶ x} {f₂ : y ⟶ z} {g₂ : z ⟶ y}
    (adj₁ : f₁ ⊣ g₁) (adj₂ : f₂ ⊣ g₂) :
    Hom₂.elt (adj₁.comp adj₂).counit = Hom₂.elt adj₁.counit * Hom₂.elt adj₂.counit := by
  simp [Bicategory.Adjunction.comp, bicategoricalComp]

/-- The element of the mate of a 2-morphism `α` under two adjunctions is the product of the
elements of the unit of the second, of `α` and of the counit of the first. -/
@[simp]
theorem conjugateEquiv_elt {x y : Obj Q A K} {l₁ l₂ : x ⟶ y} {r₁ r₂ : y ⟶ x} (adj₁ : l₁ ⊣ r₁)
    (adj₂ : l₂ ⊣ r₂) (α : l₂ ⟶ l₁) :
    Hom₂.elt (conjugateEquiv adj₁ adj₂ α) =
      Hom₂.elt adj₂.unit * Hom₂.elt α * Hom₂.elt adj₁.counit := by
  rw [conjugateEquiv_apply']
  simp [mul_assoc]

/-- The adjunction between a 1-morphism `f` and a 1-morphism `g` whose elements add up to `0`,
with the unit `k` and the counit `k⁻¹`. -/
def adjOfUnit {x y : Obj Q A K} (f : x ⟶ y) (g : y ⟶ x) (h : Hom.elt f + Hom.elt g = 0)
    (k : Kˣ) : f ⊣ g where
  unit := cell k (by rw [id_elt₁, comp_elt₁, h])
  counit := cell (k⁻¹ : Kˣ) (by rw [id_elt₁, comp_elt₁, add_comm, h])
  left_triangle := elt_injective (by simp [leftZigzag, bicategoricalComp])
  right_triangle := elt_injective (by simp [rightZigzag, bicategoricalComp])

/-- The unit of `adjOfUnit f g h k` has the element `k`. -/
@[simp]
theorem adjOfUnit_unit_elt {x y : Obj Q A K} (f : x ⟶ y) (g : y ⟶ x)
    (h : Hom.elt f + Hom.elt g = 0) (k : Kˣ) : Hom₂.elt (adjOfUnit f g h k).unit = k :=
  rfl

/-- The counit of `adjOfUnit f g h k` has the element `k⁻¹`. -/
@[simp]
theorem adjOfUnit_counit_elt {x y : Obj Q A K} (f : x ⟶ y) (g : y ⟶ x)
    (h : Hom.elt f + Hom.elt g = 0) (k : Kˣ) :
    Hom₂.elt (adjOfUnit f g h k).counit = (k⁻¹ : Kˣ) :=
  rfl

/-- The 1-morphism `-a` from `y` to `x` of a 1-morphism `a` from `x` to `y`. -/
def neg {x y : Obj Q A K} (f : x ⟶ y) : y ⟶ x :=
  Hom.mk (-Hom.elt f) (Hom.eq f).symm

/-- The element of `neg f` is the negative of the element of `f`. -/
@[simp]
theorem neg_elt {x y : Obj Q A K} (f : x ⟶ y) : Hom.elt (neg f) = -Hom.elt f :=
  rfl

/-- The planar pivotal structure with the units `χ x a`: the chosen adjoint of a 1-morphism `a`
at the object `x` is `-a`, with the unit `χ x a` and the counit `(χ x a)⁻¹`. -/
def planar (χ : Q → A → Kˣ) (hχ : ∀ x a b, χ x (a + b) = χ x a * χ x b) :
    PlanarPivotal (Obj Q A K) where
  dual f := neg f
  adj {x _} f := adjOfUnit f (neg f) (by simp) (χ x.as (Hom.elt f))
  dual_id _ := hom_ext (by simp)
  dual_comp _ _ := hom_ext (by simp [add_comm])
  unit_id x := elt_injective (by
    have h := hχ x.as 0 0
    rw [add_zero] at h
    simpa using congrArg Units.val (left_eq_mul.1 h))
  counit_id x := elt_injective (by
    have h := hχ x.as 0 0
    rw [add_zero] at h
    simpa using congrArg Units.val (left_eq_mul.1 h))
  unit_comp {x y _} f g := elt_injective (by
    simp [hχ, bicategoricalComp, show y.as = x.as from (Hom.eq f).symm])
  counit_comp {x y _} f g := elt_injective (by
    simp [hχ, bicategoricalComp, mul_comm, show y.as = x.as from (Hom.eq f).symm])
  dual_dual _ := hom_ext (by simp)
  mate_eq {x y f g} α := by
    rw [Equiv.eq_symm_apply]
    refine elt_injective ?_
    obtain rfl : f = g := hom_ext (elt₁_eq_of_hom₂ α)
    simp only [conjugateEquiv_elt, adjOfUnit_unit_elt, adjOfUnit_counit_elt, comp_elt,
      eqToHom_elt, one_mul, mul_one, neg_elt]
    generalize χ y.as (-Hom.elt f) = u
    generalize χ x.as (Hom.elt f) = v
    calc (u : K) * (v * Hom₂.elt α * (v⁻¹ : Kˣ)) * (u⁻¹ : Kˣ)
        = (u * (u⁻¹ : Kˣ)) * (v * (v⁻¹ : Kˣ)) * Hom₂.elt α := by ac_rfl
      _ = Hom₂.elt α := by rw [Units.mul_inv, Units.mul_inv, one_mul, one_mul]

/-- The element of the chosen unit of `f` in `planar χ hχ` is `χ x f`. -/
@[simp]
theorem planar_adj_unit_elt (χ : Q → A → Kˣ) (hχ : ∀ x a b, χ x (a + b) = χ x a * χ x b)
    {x y : Obj Q A K} (f : x ⟶ y) :
    Hom₂.elt ((planar χ hχ).adj f).unit = χ x.as (Hom.elt f) :=
  rfl

/-- The element of the chosen counit of `f` in `planar χ hχ` is `(χ x f)⁻¹`. -/
@[simp]
theorem planar_adj_counit_elt (χ : Q → A → Kˣ) (hχ : ∀ x a b, χ x (a + b) = χ x a * χ x b)
    {x y : Obj Q A K} (f : x ⟶ y) :
    Hom₂.elt ((planar χ hχ).adj f).counit = ((χ x.as (Hom.elt f))⁻¹ : Kˣ) :=
  rfl

/-- The element of the chosen adjoint of `f` in `planar χ hχ` is the negative of the element
of `f`. -/
@[simp]
theorem planar_dual_elt (χ : Q → A → Kˣ) (hχ : ∀ x a b, χ x (a + b) = χ x a * χ x b)
    {x y : Obj Q A K} (f : x ⟶ y) : Hom.elt ((planar χ hχ).dual f) = -Hom.elt f :=
  rfl

section PlanarPivotal

variable (P : PlanarPivotal (Obj Q A K))

/-- In every planar pivotal structure the chosen adjoint of a 1-morphism `a` is `-a`. -/
theorem dual_elt {x y : Obj Q A K} (f : x ⟶ y) : Hom.elt (P.dual f) = -Hom.elt f :=
  elt₁_eq_neg_of_adjunction (P.adj f)

/-- In every planar pivotal structure the chosen counit of a 1-morphism is the inverse of its
chosen unit. -/
theorem adj_unit_elt_mul_adj_counit_elt {x y : Obj Q A K} (f : x ⟶ y) :
    Hom₂.elt (P.adj f).unit * Hom₂.elt (P.adj f).counit = 1 :=
  unit_elt_mul_counit_elt (P.adj f)

/-- In every planar pivotal structure the chosen unit of an identity 1-morphism is `1`. -/
theorem adj_unit_elt_id (x : Obj Q A K) : Hom₂.elt (P.adj (𝟙 x)).unit = 1 := by
  simpa using congrArg Hom₂.elt (P.unit_id x)

/-- In every planar pivotal structure the chosen counit of an identity 1-morphism is `1`. -/
theorem adj_counit_elt_id (x : Obj Q A K) : Hom₂.elt (P.adj (𝟙 x)).counit = 1 := by
  simpa using congrArg Hom₂.elt (P.counit_id x)

/-- In every planar pivotal structure the chosen unit of a composite is the product of the
chosen units. -/
theorem adj_unit_elt_comp {x y z : Obj Q A K} (f : x ⟶ y) (g : y ⟶ z) :
    Hom₂.elt (P.adj (f ≫ g)).unit = Hom₂.elt (P.adj f).unit * Hom₂.elt (P.adj g).unit := by
  simpa [bicategoricalComp] using congrArg Hom₂.elt (P.unit_comp f g)

/-- The chosen units of 1-morphisms with the same element, between equal objects, have the same
element. -/
theorem adj_unit_elt_congr {x y x' y' : Obj Q A K} {f : x ⟶ y} {f' : x' ⟶ y'} (hx : x = x')
    (hy : y = y') (h : Hom.elt f = Hom.elt f') :
    Hom₂.elt (P.adj f).unit = Hom₂.elt (P.adj f').unit := by
  subst hx hy
  obtain rfl : f = f' := hom_ext h
  rfl

/-- The chosen counits of 1-morphisms with the same element, between equal objects, have the
same element. -/
theorem adj_counit_elt_congr {x y x' y' : Obj Q A K} {f : x ⟶ y} {f' : x' ⟶ y'} (hx : x = x')
    (hy : y = y') (h : Hom.elt f = Hom.elt f') :
    Hom₂.elt (P.adj f).counit = Hom₂.elt (P.adj f').counit := by
  subst hx hy
  obtain rfl : f = f' := hom_ext h
  rfl

/-- The element of the right planar trace of a 2-endomorphism `α` of a 1-morphism `f` is the
product of the elements of the chosen unit of the chosen adjoint of `f`, of `α` and of the
chosen counit of `f`. -/
theorem rightTrace_elt {x y : Obj Q A K} {f : x ⟶ y} (α : f ⟶ f) :
    Hom₂.elt (P.rightTrace α) =
      Hom₂.elt (P.adj (P.dual f)).unit * Hom₂.elt α * Hom₂.elt (P.adj f).counit := by
  simp [PlanarPivotal.rightTrace, mul_assoc]

end PlanarPivotal

end ActionDeloop
