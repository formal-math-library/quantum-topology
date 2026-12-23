/-
Tests for the invariant sections of a hermitian line bundle over a groupoid.
-/
import Canon.FiniteGauge.InvariantSection
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.CategoryTheory.CodiscreteCategory
import Mathlib.CategoryTheory.Groupoid
import Mathlib.CategoryTheory.Groupoid.Discrete
import Mathlib.CategoryTheory.SingleObj
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Tests for `FiniteGauge.IsInvariantSection`

* The condition in full: `F ψ` sends `s c` to `s c'` for every morphism `ψ : c ⟶ c'`.  The zero
  family is an invariant section, and so are the sums and the complex multiples of invariant
  sections; an invariant section pulls back along a functor of groupoids.
* Over a connected groupoid an invariant section is determined by its value at one object, and
  the invariant sections of a constant line bundle are the constant families.  Over the groupoid
  with two objects and one morphism between any two, the family `(1, 1)` of the constant line
  bundle `ℂ` is an invariant section and the family `(0, 1)` is not.
* A unitary character `χ` of a group `G` is a hermitian line bundle over the groupoid with one
  object and the elements of `G` as morphisms.  Its invariant sections are the complex numbers
  that all the `χ g` fix: every number when `χ` is trivial, and only zero otherwise; for the
  character `z ↦ z` of the circle group only zero.
* The invariant section construction of the source, over a connected groupoid: a vector at one
  object is the value of an invariant section if and only if the automorphisms of the object fix
  it; any two invariant sections are proportional, and there is a non-zero one if and only if
  the line bundle has no holonomy.  So the space of invariant sections has dimension zero or
  one, and dimension one exactly when there is no holonomy.  The inner product of two invariant
  sections is the same at all objects.
* Over a groupoid that is not connected the space can be larger: over the discrete groupoid on
  `n` objects every family of the constant line bundle `ℂ` is an invariant section, and the
  space has dimension `n`.
-/

namespace FiniteGauge

namespace IsInvariantSection

universe u v w u' v'

open CategoryTheory

section General

variable {C : Type u} [Category.{v} C] [IsGroupoid C] {F : C ⥤ HermitianSpace.{w}}
  [∀ c : C, Fact (Module.finrank ℂ (F.obj c) = 1)]

/-- The condition in full: a family `s` is an invariant section of `F` if and only if for every
morphism `ψ : c ⟶ c'` the map `F ψ` sends `s c` to `s c'`. -/
theorem iff_forall_map_apply_eq (F : C ⥤ HermitianSpace.{w})
    [∀ c : C, Fact (Module.finrank ℂ (F.obj c) = 1)] (s : ∀ c : C, F.obj c) :
    IsInvariantSection F s ↔ ∀ ⦃c c' : C⦄ (ψ : c ⟶ c'), F.map ψ (s c) = s c' :=
  Iff.rfl

/-- The zero family is an invariant section. -/
theorem zero (F : C ⥤ HermitianSpace.{w}) [∀ c : C, Fact (Module.finrank ℂ (F.obj c) = 1)] :
    IsInvariantSection F 0 :=
  (iff_forall_map_apply_eq F 0).2 fun _ _ ψ => map_zero (ConcreteCategory.hom (F.map ψ))

/-- The sum of two invariant sections is an invariant section. -/
theorem add {s t : ∀ c : C, F.obj c} (hs : IsInvariantSection F s)
    (ht : IsInvariantSection F t) : IsInvariantSection F (s + t) :=
  (iff_forall_map_apply_eq F _).2 fun c c' ψ => by
    change ConcreteCategory.hom (F.map ψ) (s c + t c) = s c' + t c'
    rw [map_add]
    exact congrArg₂ _ ((iff_forall_map_apply_eq F s).1 hs ψ)
      ((iff_forall_map_apply_eq F t).1 ht ψ)

/-- A complex multiple of an invariant section is an invariant section. -/
theorem smul {s : ∀ c : C, F.obj c} (a : ℂ) (hs : IsInvariantSection F s) :
    IsInvariantSection F (a • s) :=
  (iff_forall_map_apply_eq F _).2 fun c c' ψ => by
    change ConcreteCategory.hom (F.map ψ) (a • s c) = a • s c'
    rw [map_smul]
    exact congrArg _ ((iff_forall_map_apply_eq F s).1 hs ψ)

/-- An invariant section of `F` pulls back along a functor `G` of groupoids to an invariant
section of the composite of `G` and `F`, which is again a line bundle. -/
theorem comp {D : Type u'} [Category.{v'} D] [IsGroupoid D] (G : D ⥤ C)
    [∀ d : D, Fact (Module.finrank ℂ ((G ⋙ F).obj d) = 1)] {s : ∀ c : C, F.obj c}
    (hs : IsInvariantSection F s) : IsInvariantSection (G ⋙ F) fun d => s (G.obj d) :=
  (iff_forall_map_apply_eq (G ⋙ F) _).2 fun _ _ ψ =>
    (iff_forall_map_apply_eq F s).1 hs (G.map ψ)

/-- Over a connected groupoid, two invariant sections with the same value at one object are
equal. -/
theorem eq_of_apply_eq (hC : ∀ c c' : C, Nonempty (c ⟶ c')) {s t : ∀ c : C, F.obj c}
    (hs : IsInvariantSection F s) (ht : IsInvariantSection F t) (c₀ : C)
    (h : s c₀ = t c₀) : s = t := by
  funext c
  obtain ⟨ψ⟩ := hC c₀ c
  rw [← (iff_forall_map_apply_eq F s).1 hs ψ, ← (iff_forall_map_apply_eq F t).1 ht ψ, h]

/-- Over a connected groupoid, a vector `x` of the line `F c₀` is the value at `c₀` of an
invariant section of `F` if and only if `F ψ` fixes `x` for every automorphism `ψ` of `c₀`. -/
theorem exists_apply_eq_iff (hC : ∀ c c' : C, Nonempty (c ⟶ c')) (c₀ : C) (x : F.obj c₀) :
    (∃ s, IsInvariantSection F s ∧ s c₀ = x) ↔ ∀ ψ : c₀ ⟶ c₀, F.map ψ x = x := by
  constructor
  · rintro ⟨s, hs, rfl⟩ ψ
    exact (iff_forall_map_apply_eq F s).1 hs ψ
  · intro h
    have hcomp : ∀ {a b c : C} (f : a ⟶ b) (g : b ⟶ c) (y : F.obj a),
        F.map (f ≫ g) y = F.map g (F.map f y) := by
      intro a b c f g y
      rw [F.map_comp]
      rfl
    have hind : ∀ {c : C} (f g : c₀ ⟶ c), F.map f x = F.map g x := by
      intro c f g
      have h1 := h (f ≫ inv g)
      have h2 : F.map f x = F.map g (F.map (f ≫ inv g) x) := by
        rw [← hcomp, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
      rw [h2, h1]
    have hs : IsInvariantSection F fun c => F.map (hC c₀ c).some x :=
      (iff_forall_map_apply_eq F fun c => F.map (hC c₀ c).some x).2 fun c c' ψ => by
        rw [← hcomp]
        exact hind _ _
    exact ⟨_, hs, h _⟩

/-- The invariant section construction of the source: over a connected groupoid every invariant
section is a complex multiple of a given non-zero one. -/
theorem exists_smul_eq (hC : ∀ c c' : C, Nonempty (c ⟶ c')) {s t : ∀ c : C, F.obj c}
    (hs : IsInvariantSection F s) (ht : IsInvariantSection F t) (h0 : s ≠ 0) :
    ∃ a : ℂ, t = a • s := by
  obtain ⟨c₀, hc₀⟩ := Function.ne_iff.1 h0
  obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_nonzero' (s c₀) hc₀).1
    (Fact.out : Module.finrank ℂ (F.obj c₀) = 1) (t c₀)
  exact ⟨a, eq_of_apply_eq hC ht (hs.smul a) c₀ ha.symm⟩

/-- The invariant section construction of the source: a line bundle `F` over a connected
groupoid has a non-zero invariant section if and only if it has no holonomy, that is, `F ψ` is
the identity for every automorphism `ψ`. -/
theorem exists_ne_zero_iff [Nonempty C] (hC : ∀ c c' : C, Nonempty (c ⟶ c')) :
    (∃ s, IsInvariantSection F s ∧ s ≠ 0) ↔ ∀ (c : C) (ψ : c ⟶ c), F.map ψ = 𝟙 (F.obj c) := by
  constructor
  · rintro ⟨s, hs, h0⟩ c ψ
    have hc : s c ≠ 0 := fun h => h0 (eq_of_apply_eq hC hs (zero F) c h)
    apply LinearIsometryEquiv.ext
    intro y
    obtain ⟨a, rfl⟩ := (finrank_eq_one_iff_of_nonzero' (s c) hc).1
      (Fact.out : Module.finrank ℂ (F.obj c) = 1) y
    change ConcreteCategory.hom (F.map ψ) (a • s c) = a • s c
    rw [map_smul]
    exact congrArg _ ((iff_forall_map_apply_eq F s).1 hs ψ)
  · intro h
    obtain ⟨c₀⟩ := ‹Nonempty C›
    obtain ⟨x, hx, -⟩ := finrank_eq_one_iff'.1 (Fact.out : Module.finrank ℂ (F.obj c₀) = 1)
    obtain ⟨s, hs, hsx⟩ := (exists_apply_eq_iff hC c₀ x).2 fun ψ => by rw [h c₀ ψ]; rfl
    exact ⟨s, hs, fun h0 => hx (by rw [← hsx, h0]; rfl)⟩

/-- The invariant section construction of the source: over a connected groupoid the space `V_F`
of invariant sections has dimension zero or one. -/
theorem finrank_le_one (hC : ∀ c c' : C, Nonempty (c ⟶ c')) :
    Module.finrank ℂ {s : ∀ c : C, F.obj c // IsInvariantSection F s} ≤ 1 := by
  by_cases h : ∃ s : {s : ∀ c : C, F.obj c // IsInvariantSection F s}, s ≠ 0
  · obtain ⟨s, hs⟩ := h
    refine _root_.finrank_le_one s fun t => ?_
    obtain ⟨a, ha⟩ := exists_smul_eq hC s.2 t.2 fun h0 => hs (Subtype.ext h0)
    exact ⟨a, Subtype.ext ha.symm⟩
  · exact _root_.finrank_le_one 0 fun t =>
      ⟨0, by rw [not_not.1 fun ht => h ⟨t, ht⟩, smul_zero]⟩

/-- The invariant section construction of the source: over a connected groupoid the space `V_F`
of invariant sections has dimension one if and only if `F` has no holonomy. -/
theorem finrank_eq_one_iff [Nonempty C] (hC : ∀ c c' : C, Nonempty (c ⟶ c')) :
    Module.finrank ℂ {s : ∀ c : C, F.obj c // IsInvariantSection F s} = 1 ↔
      ∀ (c : C) (ψ : c ⟶ c), F.map ψ = 𝟙 (F.obj c) := by
  rw [← exists_ne_zero_iff hC]
  constructor
  · intro h
    obtain ⟨s, hs, -⟩ := finrank_eq_one_iff'.1 h
    exact ⟨s.1, s.2, fun h0 => hs (Subtype.ext h0)⟩
  · rintro ⟨s, hs, h0⟩
    refine finrank_eq_one (⟨s, hs⟩ : {s : ∀ c : C, F.obj c // IsInvariantSection F s})
      (fun h => h0 (congrArg Subtype.val h)) fun t => ?_
    obtain ⟨a, ha⟩ := exists_smul_eq hC hs t.2 h0
    exact ⟨a, Subtype.ext ha.symm⟩

/-- The inner product of two invariant sections is the same at the two ends of every
morphism: over a connected groupoid it does not depend on the object. -/
theorem inner_eq {s t : ∀ c : C, F.obj c} (hs : IsInvariantSection F s)
    (ht : IsInvariantSection F t) {c c' : C} (ψ : c ⟶ c') :
    inner ℂ (s c) (t c) = inner ℂ (s c') (t c') := by
  rw [← (iff_forall_map_apply_eq F s).1 hs ψ, ← (iff_forall_map_apply_eq F t).1 ht ψ]
  exact ((ConcreteCategory.hom (F.map ψ)).inner_map_map _ _).symm

end General

section Constant

variable {C : Type u} [Category.{v} C] [IsGroupoid C]

/-- The constant functor at the line `ℂ` is a line bundle. -/
local instance fact_finrank_const_obj (c : C) :
    Fact (Module.finrank ℂ (((Functor.const C).obj (⟨ℂ⟩ : HermitianSpace.{0})).obj c) = 1) :=
  ⟨Module.finrank_self ℂ⟩

/-- Over a connected groupoid, the invariant sections of the constant line bundle `ℂ` are the
constant families of complex numbers. -/
theorem const_iff (hC : ∀ c c' : C, Nonempty (c ⟶ c')) (s : C → ℂ) :
    IsInvariantSection ((Functor.const C).obj (⟨ℂ⟩ : HermitianSpace.{0})) s ↔
      ∀ c c' : C, s c = s c' := by
  rw [iff_forall_map_apply_eq]
  constructor
  · intro h c c'
    obtain ⟨ψ⟩ := hC c c'
    exact h ψ
  · intro h c c' ψ
    exact h c c'

/-- In the category with the two objects `false` and `true` and exactly one morphism between
any two objects every morphism is an isomorphism. -/
local instance isGroupoid_codiscrete_bool : IsGroupoid (Codiscrete Bool) :=
  ⟨fun _ => ⟨⟨default, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩⟩

/-- Over the groupoid with the two objects `false` and `true` and exactly one morphism between
any two objects, the invariant sections of the constant line bundle `ℂ` are the pairs of equal
complex numbers. -/
theorem const_codiscrete_bool_iff (s : Codiscrete Bool → ℂ) :
    IsInvariantSection ((Functor.const (Codiscrete Bool)).obj (⟨ℂ⟩ : HermitianSpace.{0})) s ↔
      s ⟨false⟩ = s ⟨true⟩ := by
  rw [const_iff fun _ _ => ⟨default⟩]
  constructor
  · intro h
    exact h _ _
  · rintro h ⟨_ | _⟩ ⟨_ | _⟩
    · rfl
    · exact h
    · exact h.symm
    · rfl

/-- Over the groupoid with two objects and one morphism between any two, the family `(1, 1)` of
complex numbers is an invariant section of the constant line bundle `ℂ`, and the family `(0, 1)`
is not. -/
theorem const_codiscrete_bool_complex :
    IsInvariantSection ((Functor.const (Codiscrete Bool)).obj (⟨ℂ⟩ : HermitianSpace.{0}))
        (fun _ => (1 : ℂ)) ∧
      ¬IsInvariantSection ((Functor.const (Codiscrete Bool)).obj (⟨ℂ⟩ : HermitianSpace.{0}))
        (fun c => if c.as then (1 : ℂ) else 0) := by
  constructor
  · exact (const_codiscrete_bool_iff fun _ => (1 : ℂ)).2 rfl
  · rw [const_codiscrete_bool_iff]
    simp

/-- Over a groupoid that is not connected the invariant sections need not be proportional: over
the discrete groupoid on a type `ι`, whose only morphisms are the identities, every family of
complex numbers is an invariant section of the constant line bundle `ℂ`. -/
theorem const_discrete (ι : Type u) (s : Discrete ι → ℂ) :
    IsInvariantSection ((Functor.const (Discrete ι)).obj (⟨ℂ⟩ : HermitianSpace.{0})) s := by
  rw [iff_forall_map_apply_eq]
  rintro ⟨c⟩ ⟨c'⟩ ⟨⟨h⟩⟩
  cases h
  rfl

/-- Over the discrete groupoid on `n` objects the space of invariant sections of the constant
line bundle `ℂ` has dimension `n`: it is the whole product of the lines. -/
theorem finrank_const_discrete (n : ℕ) :
    Module.finrank ℂ {s : Discrete (Fin n) → ℂ //
      IsInvariantSection ((Functor.const (Discrete (Fin n))).obj (⟨ℂ⟩ : HermitianSpace.{0})) s} =
        n := by
  have e : {s : Discrete (Fin n) → ℂ //
      IsInvariantSection ((Functor.const (Discrete (Fin n))).obj (⟨ℂ⟩ : HermitianSpace.{0})) s}
        ≃ₗ[ℂ] (Fin n → ℂ) :=
    { toFun := fun s i => s.1 ⟨i⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun f => ⟨fun c => f c.as, const_discrete (Fin n) fun c => f c.as⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [e.finrank_eq, Module.finrank_fin_fun]

end Constant

section Character

/-- The hermitian line bundle of a unitary character `χ` of a group `G`, over the groupoid with
one object and the elements of `G` as morphisms: the line is `ℂ`, and the morphism `g` acts on it
as the multiplication by `χ g`. -/
noncomputable abbrev characterFunctor {G : Type u} [Group G] (χ : G →* Circle) :
    SingleObj G ⥤ HermitianSpace.{0} where
  obj _ := ⟨ℂ⟩
  map {_ _} g := (⟨LinearEquiv.smulOfUnit (Units.mk0 ((χ g : Circle) : ℂ) (χ g).coe_ne_zero),
    fun z => by
      change ‖((χ g : Circle) : ℂ) • z‖ = ‖z‖
      rw [norm_smul, Circle.norm_coe, one_mul]⟩ : ℂ ≃ₗᵢ[ℂ] ℂ)
  map_id _ := by
    apply LinearIsometryEquiv.ext
    intro z
    change ((χ 1 : Circle) : ℂ) • z = z
    rw [map_one, Circle.coe_one, one_smul]
  map_comp f g := by
    apply LinearIsometryEquiv.ext
    intro z
    change ((χ (g * f) : Circle) : ℂ) • z = ((χ g : Circle) : ℂ) • ((χ f : Circle) : ℂ) • z
    rw [map_mul, Circle.coe_mul, mul_smul]

/-- The values of the line bundle of a character are lines. -/
local instance fact_finrank_characterFunctor_obj {G : Type u} [Group G] (χ : G →* Circle)
    (c : SingleObj G) : Fact (Module.finrank ℂ ((characterFunctor χ).obj c) = 1) :=
  ⟨Module.finrank_self ℂ⟩

/-- The line bundle of a character `χ` has the line `ℂ`, on which `g` acts as the multiplication
by `χ g`. -/
theorem characterFunctor_map_apply {G : Type u} [Group G] (χ : G →* Circle) (g : G) (z : ℂ) :
    (characterFunctor χ).map (X := SingleObj.star G) (Y := SingleObj.star G) g z =
      (χ g : ℂ) * z :=
  rfl

/-- The invariant sections of the line bundle of a character `χ` of `G` are the complex numbers
`z` with `χ g * z = z` for all `g`. -/
theorem characterFunctor_iff {G : Type u} [Group G] (χ : G →* Circle)
    (s : SingleObj G → ℂ) :
    IsInvariantSection (characterFunctor χ) s ↔
      ∀ g : G, (χ g : ℂ) * s (SingleObj.star G) = s (SingleObj.star G) := by
  refine (iff_forall_map_apply_eq (characterFunctor χ) s).trans ⟨fun h g => ?_, fun h c c' g => ?_⟩
  · exact h (c := SingleObj.star G) (c' := SingleObj.star G) g
  · exact h g

/-- The line bundle of a character `χ` has a non-zero invariant section if and only if `χ` is
the trivial character; then every complex number is one. -/
theorem exists_characterFunctor_ne_zero_iff {G : Type u} [Group G] (χ : G →* Circle) :
    (∃ s : SingleObj G → ℂ, IsInvariantSection (characterFunctor χ) s ∧
        s (SingleObj.star G) ≠ 0) ↔ χ = 1 := by
  constructor
  · rintro ⟨s, hs, h0⟩
    ext g
    have h := (characterFunctor_iff χ s).1 hs g
    rw [MonoidHom.one_apply, Circle.coe_one]
    exact mul_right_cancel₀ h0 (h.trans (one_mul _).symm)
  · rintro rfl
    have h1 : IsInvariantSection (characterFunctor (1 : G →* Circle)) fun _ => (1 : ℂ) :=
      (characterFunctor_iff 1 fun _ => (1 : ℂ)).2 fun g => by
        rw [MonoidHom.one_apply, Circle.coe_one, one_mul]
    exact ⟨fun _ => 1, h1, one_ne_zero⟩

/-- The line bundle of the character `z ↦ z` of the circle group has the zero section as its
only invariant section: multiplication by `-1` fixes no other complex number. -/
theorem characterFunctor_id_iff (s : SingleObj Circle → ℂ) :
    IsInvariantSection (characterFunctor (MonoidHom.id Circle)) s ↔ s = 0 := by
  constructor
  · intro hs
    by_contra h0
    have hstar : s (SingleObj.star Circle) ≠ 0 := fun h => h0 (funext fun _ => h)
    have h1 := (exists_characterFunctor_ne_zero_iff (MonoidHom.id Circle)).1 ⟨s, hs, hstar⟩
    have h2 : (-1 : Circle) = 1 := DFunLike.congr_fun h1 (-1)
    have h3 : ((-1 : Circle) : ℂ) = 1 := by rw [h2, Circle.coe_one]
    norm_num at h3
  · rintro rfl
    exact zero _

/-- The space of invariant sections of the line bundle of a character `χ` of a group has
dimension one when `χ` is trivial and dimension zero otherwise. -/
theorem finrank_characterFunctor {G : Type u} [Group G] (χ : G →* Circle) [Decidable (χ = 1)] :
    Module.finrank ℂ {s : SingleObj G → ℂ // IsInvariantSection (characterFunctor χ) s} =
      if χ = 1 then 1 else 0 := by
  have hC : ∀ c c' : SingleObj G, Nonempty (c ⟶ c') := fun _ _ => ⟨(1 : G)⟩
  have _ : Nonempty (SingleObj G) := ⟨SingleObj.star G⟩
  split_ifs with h
  · rw [finrank_eq_one_iff (F := characterFunctor χ) hC]
    intro c ψ
    apply LinearIsometryEquiv.ext
    intro z
    change ((χ ψ : Circle) : ℂ) • z = z
    rw [h, MonoidHom.one_apply, Circle.coe_one, one_smul]
  · have h1 : Module.finrank ℂ
        {s : SingleObj G → ℂ // IsInvariantSection (characterFunctor χ) s} ≤ 1 :=
      finrank_le_one (F := characterFunctor χ) hC
    have h2 : Module.finrank ℂ
        {s : SingleObj G → ℂ // IsInvariantSection (characterFunctor χ) s} ≠ 1 := fun h1 => by
      obtain ⟨s, hs, h0⟩ : ∃ s : SingleObj G → ℂ,
          IsInvariantSection (characterFunctor χ) s ∧ s ≠ 0 :=
        (exists_ne_zero_iff (F := characterFunctor χ) hC).2
          ((finrank_eq_one_iff (F := characterFunctor χ) hC).1 h1)
      exact h ((exists_characterFunctor_ne_zero_iff χ).1
        ⟨s, hs, fun h' => h0 (funext fun _ => h')⟩)
    omega

end Character

end IsInvariantSection

end FiniteGauge
