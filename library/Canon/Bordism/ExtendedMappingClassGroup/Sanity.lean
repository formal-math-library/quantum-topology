/-
Tests for the extended mapping class group of a marked surface.
-/
import Canon.Bordism.ExtendedMappingClassGroup
import Canon.Lemmas.Bordism.MarkedTorusComposite

/-!
# Tests for the extended mapping class group of a marked surface

* The product is the composition of morphisms of marked surfaces, the second factor first: the
  class of a product of two classes of diffeomorphisms is the class of the composed
  diffeomorphism, and the integer is `s₂ + s₁` minus Wall's triple index.  The unit is
  `(id, 0)` and the inverse of `(f, s)` is `(f⁻¹, -s)`.
* The central extension: forgetting the integer is onto the isotopy classes and carries
  products, the unit and inverses to composed classes, the class of the identity and inverse
  classes; the elements `(id, n)` are the values of an injective homomorphism from the integers,
  they are central, they are the elements over the class of the identity, and two elements lie
  over the same class exactly when they differ by one of them.  Forgetting the integer and the
  directions is a homomorphism to the mapping class group `Surface.MarkedMod` of the surface
  with its marked points, and the integers lie in its kernel.
* The cocycle `c(f₁, f₂)` with `(f₁, 0) * (f₂, 0) = (f₁ ∘ f₂, -c(f₁, f₂))` is Wall's triple
  index `σ((f₁ ∘ f₂)_* L, (f₁)_* L, L)`: it appears in the coordinate `-s`, it satisfies the
  cocycle identity and it vanishes when one class is the class of the identity.
* The integers add up when a factor carries the Lagrangian subgroup to itself, and on a surface
  whose first cohomology vanishes.
* Values on the torus `ℝ² / ℤ²`, with the winding classes `a` and `b`.  Marked at the origin,
  with the subgroup `ℤ a`, the Dehn twist `T` has `(T, s₂) * (T, s₁) = (T ∘ T, s₂ + s₁ + 1)`,
  so `(T, 0) ^ 2 = (T ∘ T, 1)` and the elements `(f, 0)` are not closed under the product; with
  the subgroup `ℤ b`, which `T` fixes, `(T, s₂) * (T, s₁) = (T ∘ T, s₂ + s₁)`.  Without marked
  points, the twist `U : (x, y) ↦ (x, x + y)` and the Dehn twist `T` have
  `(U, s₂) * (T, s₁) = (U ∘ T, s₂ + s₁)`, whose class carries `ℤ a` onto `ℤ (2 a - b)`, and
  which is not `(T, s₁) * (U, s₂)`: the group is not commutative.
-/

namespace BordismB.ExtendedMappingClassGroupSanity

open scoped Manifold ContDiff
open AlgebraicTopology MarkedSurface

variable {S : MarkedSurface}

section Product

/-- **The product is the composition of morphisms of marked surfaces**: `g * f` is the
composite `g ∘ f`, the morphism `f` followed by `g`. -/
theorem mul_eq_comp (g f : Morphism S S) : g * f = g.comp f :=
  rfl

/-- **The product formula**:
`(f₂, s₂) * (f₁, s₁) = (f₂ ∘ f₁, s₂ + s₁ - σ((f₂ ∘ f₁)_* L, (f₂)_* L, L))`. -/
theorem mk_mul_mk (c₂ c₁ : Quot (Morphism.Isotopic (S₁ := S) (S₂ := S))) (s₂ s₁ : ℤ) :
    (⟨c₂, s₂⟩ * ⟨c₁, s₁⟩ : Morphism S S) =
      ⟨Morphism.compClass c₂ c₁, s₂ + s₁ - S.wallIndex
        (Morphism.push (Morphism.compClass c₂ c₁) S.lagrangian) (Morphism.push c₂ S.lagrangian)
        S.lagrangian (S.cupForm_push_apply_eq_zero _) (S.cupForm_push_apply_eq_zero _)
        S.cupForm_apply_eq_zero⟩ :=
  rfl

/-- **The class of a product** of the classes of two diffeomorphisms of marked surfaces is the
class of the composed diffeomorphism, the diffeomorphism of the second factor first. -/
theorem isotopyClass_mk_mul_mk (g f : Morphism.MarkedDiffeo S S) (s₂ s₁ : ℤ) :
    (⟨Quot.mk _ g, s₂⟩ * ⟨Quot.mk _ f, s₁⟩ : Morphism S S).isotopyClass =
      Quot.mk _ (f.trans g) ∧ ∀ x, (f.trans g).1 x = g.1 (f.1 x) :=
  ⟨rfl, fun _ => rfl⟩

/-- **The unit** is `(id, 0)`: the class of the identity diffeomorphism with the integer `0`. -/
theorem one_eq :
    (1 : Morphism S S) = ⟨Quot.mk _ ⟨Diffeomorph.refl (𝓡 2) S.surface.carrier ∞,
      Morphism.isMarkedDiffeo_refl S⟩, 0⟩ :=
  rfl

/-- **The inverse** of `(f, s)` is `(f⁻¹, -s)`: the class of the inverse diffeomorphism with the
opposite integer. -/
theorem inv_mk (f : Morphism.MarkedDiffeo S S) (s : ℤ) :
    (⟨Quot.mk _ f, s⟩ : Morphism S S)⁻¹ = ⟨Quot.mk _ ⟨f.1.symm, f.2.symm⟩, -s⟩ :=
  rfl

end Product

section Extension

/-- **Forgetting the integer is onto the isotopy classes and carries products to composed
classes.** -/
theorem isotopyClass_surjective_and_mul :
    Function.Surjective (Morphism.isotopyClass : Morphism S S → _) ∧
      ∀ g f : Morphism S S,
        (g * f).isotopyClass = Morphism.compClass g.isotopyClass f.isotopyClass :=
  ⟨fun c => ⟨⟨c, 0⟩, rfl⟩, fun _ _ => rfl⟩

/-- Forgetting the integer carries the unit to the class of the identity and inverses to
inverse classes. -/
theorem isotopyClass_one_and_inv (f : Morphism S S) :
    (1 : Morphism S S).isotopyClass = Morphism.oneClass S ∧
      f⁻¹.isotopyClass = Morphism.invClass f.isotopyClass :=
  ⟨rfl, rfl⟩

/-- **Multiplying by `(id, n)` on the left adds `n` to the integer**:
`(id, n) * (f, s) = (f, n + s)`. -/
theorem mk_oneClass_mul (n : ℤ) (f : Morphism S S) :
    (⟨Morphism.oneClass S, n⟩ * f : Morphism S S) = ⟨f.isotopyClass, n + f.weight⟩ :=
  Morphism.ext (Morphism.oneClass_compClass _)
    (Morphism.comp_weight_of_push_eq ⟨Morphism.oneClass S, n⟩ f (Morphism.push_oneClass _))

/-- **Multiplying by `(id, n)` on the right adds `n` to the integer**:
`(f, s) * (id, n) = (f, s + n)`. -/
theorem mul_mk_oneClass (n : ℤ) (f : Morphism S S) :
    (f * ⟨Morphism.oneClass S, n⟩ : Morphism S S) = ⟨f.isotopyClass, f.weight + n⟩ :=
  Morphism.ext (Morphism.compClass_oneClass _)
    (Morphism.comp_weight_of_push_eq_right f ⟨Morphism.oneClass S, n⟩ (Morphism.push_oneClass _))

/-- The homomorphism `n ↦ (id, n)` from the integers to the extended mapping class group. -/
noncomputable def central (S : MarkedSurface) : Multiplicative ℤ →* Morphism S S where
  toFun n := ⟨Morphism.oneClass S, Multiplicative.toAdd n⟩
  map_one' := rfl
  map_mul' m n := (mk_oneClass_mul (Multiplicative.toAdd m)
    ⟨Morphism.oneClass S, Multiplicative.toAdd n⟩).symm

/-- The value of the homomorphism of the integers at `n` is `(id, n)`. -/
theorem central_ofAdd (n : ℤ) :
    central S (Multiplicative.ofAdd n) = ⟨Morphism.oneClass S, n⟩ :=
  rfl

/-- **The integers embed**: the homomorphism `n ↦ (id, n)` is injective. -/
theorem central_injective : Function.Injective (central S) :=
  fun _ _ h => congrArg Morphism.weight h

/-- **The elements `(id, n)` are central.** -/
theorem central_mem_center (n : Multiplicative ℤ) :
    central S n ∈ Subgroup.center (Morphism S S) :=
  Subgroup.mem_center_iff.2 fun f => by
    change f * ⟨Morphism.oneClass S, Multiplicative.toAdd n⟩ =
      ⟨Morphism.oneClass S, Multiplicative.toAdd n⟩ * f
    rw [mul_mk_oneClass, mk_oneClass_mul, add_comm]

/-- **The elements over the class of the identity are the elements `(id, n)`**: the image of
the integers is the kernel of the map which forgets the integer. -/
theorem isotopyClass_eq_oneClass_iff (f : Morphism S S) :
    f.isotopyClass = Morphism.oneClass S ↔ f ∈ (central S).range := by
  constructor
  · intro h
    exact ⟨Multiplicative.ofAdd f.weight, Morphism.ext h.symm rfl⟩
  · rintro ⟨n, rfl⟩
    rfl

/-- **The fibres of the map which forgets the integer are the cosets of the integers**: two
elements lie over the same isotopy class exactly when one is the other times some `(id, n)`. -/
theorem isotopyClass_eq_iff (f g : Morphism S S) :
    f.isotopyClass = g.isotopyClass ↔ ∃ n : Multiplicative ℤ, g = central S n * f := by
  constructor
  · intro h
    refine ⟨Multiplicative.ofAdd (g.weight - f.weight), ?_⟩
    rw [central_ofAdd, mk_oneClass_mul]
    exact Morphism.ext h.symm (by ring)
  · rintro ⟨n, rfl⟩
    exact (Morphism.oneClass_compClass _).symm

/-- The mapping class, in the mapping class group `Surface.MarkedMod` of the surface with its
marked points, of an element `(f, s)` of the extended mapping class group: the class of a
diffeomorphism of the isotopy class `f`, the integer and the directions at the marked points
being forgotten.  It is a homomorphism of groups. -/
noncomputable def toMarkedMod (S : MarkedSurface) :
    Morphism S S →*
      Surface.MarkedMod S.surface.orientation (S.points : Set S.surface.carrier) where
  toFun f := Quot.liftOn f.isotopyClass
    (fun d => (QuotientGroup.mk
      ⟨d.1.toHomeomorph, Morphism.toHomeomorph_mem_markedDiffeoGroup d⟩ :
        Surface.MarkedMod S.surface.orientation (S.points : Set S.surface.carrier)))
    fun _ _ h => Surface.MarkedMod.mk_eq_mk_iff.2 h.smoothIsotopicThrough
  map_one' := rfl
  map_mul' g f := by
    obtain ⟨cg, sg⟩ := g
    obtain ⟨cf, sf⟩ := f
    induction cg using Quot.ind with | mk g₀ => ?_
    induction cf using Quot.ind with | mk f₀ => ?_
    rfl

/-- **The homomorphism to the mapping class group of the surface with its marked points**
sends `(f, s)` to the mapping class of the diffeomorphism `f`. -/
theorem toMarkedMod_mk (f : Morphism.MarkedDiffeo S S) (s : ℤ) :
    toMarkedMod S ⟨Quot.mk _ f, s⟩ =
      QuotientGroup.mk ⟨f.1.toHomeomorph, Morphism.toHomeomorph_mem_markedDiffeoGroup f⟩ :=
  rfl

/-- **The integers lie in the kernel** of the homomorphism to the mapping class group of the
surface with its marked points. -/
theorem range_central_le_ker_toMarkedMod : (central S).range ≤ (toMarkedMod S).ker := by
  rintro _ ⟨n, rfl⟩
  rfl

/-- The cocycle of the extended mapping class group on two isotopy classes, for the section
`f ↦ (f, 0)` of the map which forgets the integer: the integer `c(f₁, f₂)` with
`(f₁, 0) * (f₂, 0) = (f₁ ∘ f₂, -c(f₁, f₂))`. -/
noncomputable def cocycle (S : MarkedSurface)
    (c₁ c₂ : Quot (Morphism.Isotopic (S₁ := S) (S₂ := S))) : ℤ :=
  -(⟨c₁, 0⟩ * ⟨c₂, 0⟩ : Morphism S S).weight

/-- **The cocycle is Wall's triple index** `c(f₁, f₂) = σ((f₁ ∘ f₂)_* L, (f₁)_* L, L)` of the
subgroups onto which `f₁ ∘ f₂` and `f₁` carry the Lagrangian subgroup `L`, and of `L`. -/
theorem cocycle_eq_wallIndex (c₁ c₂ : Quot (Morphism.Isotopic (S₁ := S) (S₂ := S))) :
    cocycle S c₁ c₂ = S.wallIndex (Morphism.push (Morphism.compClass c₁ c₂) S.lagrangian)
      (Morphism.push c₁ S.lagrangian) S.lagrangian (S.cupForm_push_apply_eq_zero _)
      (S.cupForm_push_apply_eq_zero _) S.cupForm_apply_eq_zero := by
  change -((0 : ℤ) + 0 - _) = _
  ring

/-- **The cocycle appears in the coordinate `-s`**:
`(f₁, s₁) * (f₂, s₂) = (f₁ ∘ f₂, s₁ + s₂ - c(f₁, f₂))`. -/
theorem mk_mul_mk_eq_cocycle (c₁ c₂ : Quot (Morphism.Isotopic (S₁ := S) (S₂ := S)))
    (s₁ s₂ : ℤ) :
    (⟨c₁, s₁⟩ * ⟨c₂, s₂⟩ : Morphism S S) =
      ⟨Morphism.compClass c₁ c₂, s₁ + s₂ - cocycle S c₁ c₂⟩ :=
  Morphism.ext rfl (by
    rw [cocycle_eq_wallIndex]
    rfl)

/-- **The cocycle identity**: `c(f₂, f₃) - c(f₁ ∘ f₂, f₃) + c(f₁, f₂ ∘ f₃) - c(f₁, f₂) = 0`,
which is the associativity of the product of `(f₁, 0)`, `(f₂, 0)` and `(f₃, 0)`. -/
theorem cocycle_identity (c₁ c₂ c₃ : Quot (Morphism.Isotopic (S₁ := S) (S₂ := S))) :
    cocycle S c₂ c₃ - cocycle S (Morphism.compClass c₁ c₂) c₃ +
      cocycle S c₁ (Morphism.compClass c₂ c₃) - cocycle S c₁ c₂ = 0 := by
  have h := congrArg Morphism.weight
    (mul_assoc (⟨c₁, 0⟩ : Morphism S S) ⟨c₂, 0⟩ ⟨c₃, 0⟩)
  rw [mk_mul_mk_eq_cocycle c₁ c₂, mk_mul_mk_eq_cocycle _ c₃, mk_mul_mk_eq_cocycle c₂ c₃,
    mk_mul_mk_eq_cocycle c₁ _] at h
  have h' : (0 : ℤ) + 0 - cocycle S c₁ c₂ + 0 - cocycle S (Morphism.compClass c₁ c₂) c₃ =
      0 + (0 + 0 - cocycle S c₂ c₃) - cocycle S c₁ (Morphism.compClass c₂ c₃) := h
  linarith

/-- **The cocycle is normalised**: `c(id, f) = 0` and `c(f, id) = 0`. -/
theorem cocycle_oneClass (c : Quot (Morphism.Isotopic (S₁ := S) (S₂ := S))) :
    cocycle S (Morphism.oneClass S) c = 0 ∧ cocycle S c (Morphism.oneClass S) = 0 := by
  have h₁ := congrArg Morphism.weight (mk_oneClass_mul 0 (⟨c, 0⟩ : Morphism S S))
  have h₂ := congrArg Morphism.weight (mul_mk_oneClass 0 (⟨c, 0⟩ : Morphism S S))
  have h₁' : -cocycle S (Morphism.oneClass S) c = 0 + 0 := (neg_neg _).trans h₁
  have h₂' : -cocycle S c (Morphism.oneClass S) = 0 + 0 := (neg_neg _).trans h₂
  constructor <;> linarith

/-- **The integers add up when the first factor carries the Lagrangian subgroup to itself**:
if `(f₂)_* L = L`, the integer of `(f₂, s₂) * (f₁, s₁)` is `s₂ + s₁`. -/
theorem mul_weight_of_push_eq (g f : Morphism S S)
    (h : Morphism.push g.isotopyClass S.lagrangian = S.lagrangian) :
    (g * f).weight = g.weight + f.weight :=
  Morphism.comp_weight_of_push_eq g f h

/-- **The integers add up when the second factor carries the Lagrangian subgroup to itself**:
if `(f₁)_* L = L`, the integer of `(f₂, s₂) * (f₁, s₁)` is `s₂ + s₁`. -/
theorem mul_weight_of_push_eq_right (g f : Morphism S S)
    (h : Morphism.push f.isotopyClass S.lagrangian = S.lagrangian) :
    (g * f).weight = g.weight + f.weight :=
  Morphism.comp_weight_of_push_eq_right g f h

/-- **No extension when the first cohomology vanishes**, as for the sphere: the integers of a
product add up, so the group is the product of the group of isotopy classes and the integers. -/
theorem mul_weight_of_subsingleton [Subsingleton (singularCohomologyB ℤ S.surface.carrier ℤ 1)]
    (g f : Morphism S S) : (g * f).weight = g.weight + f.weight :=
  Morphism.comp_weight_of_push_eq g f (Subsingleton.elim _ _)

end Extension

section Torus

/-- **The Dehn twist times itself picks up an integer.**  On the torus marked at the origin
with the Lagrangian subgroup `ℤ a`, the Dehn twist `T : (x, y) ↦ (x + y, y)` has
`(T, s₂) * (T, s₁) = (T ∘ T, s₂ + s₁ + 1)`: the subgroups `(T ∘ T)_* L`, `T_* L` and `L` are
the lines of `a - 2 b`, `a - b` and `a`, with Wall's triple index `-1`. -/
theorem dehnTwist_mul_dehnTwist (s₁ s₂ : ℤ) :
    (⟨Quot.mk _ (originTorusDehnTwist _ _), s₂⟩ * ⟨Quot.mk _ (originTorusDehnTwist _ _), s₁⟩ :
        Morphism originTorusOne originTorusOne) =
      ⟨Quot.mk _ (Morphism.MarkedDiffeo.trans (S₂ := originTorusOne) (originTorusDehnTwist _ _)
        (originTorusDehnTwist _ _)), s₂ + s₁ + 1⟩ :=
  Morphism.comp_originTorusDehnTwist s₁ s₂

/-- **The square of `(T, 0)` is `(T ∘ T, 1)`**, on the torus marked at the origin with the
Lagrangian subgroup `ℤ a`. -/
theorem dehnTwist_sq :
    (⟨Quot.mk _ (originTorusDehnTwist _ _), 0⟩ : Morphism originTorusOne originTorusOne) ^ 2 =
      ⟨Quot.mk _ (Morphism.MarkedDiffeo.trans (S₂ := originTorusOne) (originTorusDehnTwist _ _)
        (originTorusDehnTwist _ _)), 1⟩ :=
  (pow_two _).trans (dehnTwist_mul_dehnTwist 0 0)

/-- **The elements `(f, 0)` are not closed under the product**: there are a marked surface and
two elements of its extended mapping class group with the integer `0` whose product does not
have the integer `0`.  So `f ↦ (f, 0)` does not split the extension. -/
theorem exists_mul_weight_ne_zero :
    ∃ (S : MarkedSurface) (g f : Morphism S S),
      g.weight = 0 ∧ f.weight = 0 ∧ (g * f).weight ≠ 0 :=
  ⟨originTorusOne, ⟨Quot.mk _ (originTorusDehnTwist _ _), 0⟩,
    ⟨Quot.mk _ (originTorusDehnTwist _ _), 0⟩, rfl, rfl, fun h => by
      rw [dehnTwist_mul_dehnTwist 0 0] at h
      exact absurd h (by decide)⟩

/-- **A subgroup fixed by the twist gives no correction.**  On the torus marked at the origin
with the Lagrangian subgroup `ℤ b`, which the Dehn twist `T` carries to itself,
`(T, s₂) * (T, s₁) = (T ∘ T, s₂ + s₁)`: the same diffeomorphisms multiply with another integer
when the Lagrangian subgroup is another one. -/
theorem dehnTwist_mul_dehnTwist_two (s₁ s₂ : ℤ) :
    (⟨Quot.mk _ (originTorusDehnTwist _ _), s₂⟩ * ⟨Quot.mk _ (originTorusDehnTwist _ _), s₁⟩ :
        Morphism originTorusTwo originTorusTwo) =
      ⟨Quot.mk _ (Morphism.MarkedDiffeo.trans (S₂ := originTorusTwo) (originTorusDehnTwist _ _)
        (originTorusDehnTwist _ _)), s₂ + s₁⟩ :=
  Morphism.comp_originTorusDehnTwist_fixed s₁ s₂

/-- **The order of the factors.**  On the torus without marked points with the Lagrangian
subgroup `ℤ a`, let `T` be the Dehn twist `(x, y) ↦ (x + y, y)` and `U` the twist
`(x, y) ↦ (x, x + y)`.  Then `(U, s₂) * (T, s₁) = (U ∘ T, s₂ + s₁)`, the class of `T` followed
by `U`. -/
theorem shear_mul_dehnTwist (s₁ s₂ : ℤ) :
    (⟨Quot.mk _ plainTorusShear, s₂⟩ * ⟨Quot.mk _ plainTorusDehnTwist, s₁⟩ :
        Morphism plainTorusOne plainTorusOne) =
      ⟨Quot.mk _ (plainTorusDehnTwist.trans plainTorusShear), s₂ + s₁⟩ :=
  Morphism.comp_shear_dehnTwist s₁ s₂

/-- **The product acts on the first cohomology as the composed class.**  With the twists `T`
and `U` of the torus without marked points, the class of `(U, s₂) * (T, s₁)` carries the
subgroup `ℤ a` onto `ℤ (2 a - b)`, as `U ∘ T` does; the composite `T ∘ U` in the other order
carries it onto `ℤ (a - b)`. -/
theorem push_shear_mul_dehnTwist (s₁ s₂ : ℤ) :
    Morphism.push (⟨Quot.mk _ plainTorusShear, s₂⟩ * ⟨Quot.mk _ plainTorusDehnTwist, s₁⟩ :
        Morphism plainTorusOne plainTorusOne).isotopyClass
        (Submodule.span ℤ {Manifold.FlatTorus.windingClassOne ℤ}) =
      Submodule.span ℤ {(2 : ℤ) • Manifold.FlatTorus.windingClassOne ℤ +
        (-1 : ℤ) • Manifold.FlatTorus.windingClassTwo ℤ} :=
  Morphism.push_mk_dehnTwist_trans_shear

/-- **The extended mapping class group of the torus is not commutative**: with the twists `T`
and `U` of the torus without marked points, `(U, s₂) * (T, s₁)` is not `(T, s₁) * (U, s₂)`, as
`U ∘ T` and `T ∘ U` are not isotopic. -/
theorem shear_mul_dehnTwist_ne (s₁ s₂ : ℤ) :
    (⟨Quot.mk _ plainTorusShear, s₂⟩ * ⟨Quot.mk _ plainTorusDehnTwist, s₁⟩ :
        Morphism plainTorusOne plainTorusOne) ≠
      ⟨Quot.mk _ plainTorusDehnTwist, s₁⟩ * ⟨Quot.mk _ plainTorusShear, s₂⟩ :=
  fun h => Morphism.mk_dehnTwist_trans_shear_ne (congrArg Morphism.isotopyClass h)

end Torus

end BordismB.ExtendedMappingClassGroupSanity
