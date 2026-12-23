import Canon.CategoryTheory.Enriched.DGZeroHomology
import Canon.CategoryTheory.Enriched.DGQuasiIso
import Canon.Lemmas.CategoryTheory.Enriched.DualNumberDG
import Canon.Lemmas.CategoryTheory.Enriched.OfChainDGCategory
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Tests for the category `H₀` of a differential graded category

General properties (the objects, the morphism sets as the quotients of the cycles of degree `0` by
the boundaries, composition), the differential graded category of the dual numbers `k[ε]` with
`d ε = c`, where the endomorphism ring of `H₀` is `k / (c)`, and the comparison with
`EnrichedDGCategory.HomotopyCategory`, with `EnrichedDGCategory.quasiIso` and with
`ChainDGCategory.ZeroHomologyCategory`.
-/

namespace CategoryTheory

namespace EnrichedDGCategory

namespace ZeroHomologySanity

universe w v u

section General

variable {k : Type w} [CommRing k] {C : Type u} [EnrichedDGCategory.{v} k C]

/-- The relation defining `H₀C` is the relation `homotopyRel` defining
`EnrichedDGCategory.HomotopyCategory`: the difference is the differential of an element of
degree `1`. -/
theorem isHomologous_iff_homotopyRel {X Y : ZeroCycles k C} (f g : X ⟶ Y) :
    IsHomologous k C f g ↔ homotopyRel k C f g :=
  Iff.rfl

/-- Being homologous is a congruence on `Z⁰C`, so that the morphisms of `H₀C` are the classes of
closed morphisms modulo boundaries and nothing more is identified. -/
instance isHomologous_congruence : Congruence (IsHomologous k C) :=
  inferInstanceAs (Congruence (homotopyRel k C))

variable (k C) in
/-- The functor from `Z⁰C` to `H₀C` that sends a closed morphism of degree `0` to its class. -/
def toZeroHomology : ZeroCycles k C ⥤ ZeroHomology k C :=
  Quotient.functor (IsHomologous k C)

/-- The objects of `H₀C` are exactly the objects of `C`. -/
def objEquiv : ZeroHomology k C ≃ C where
  toFun X := X.as.as
  invFun X := ⟨(EnrichedDGCategory.ZeroCycles.mk X)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The object of `H₀C` over an object `X` of `C` is the image of the object of `Z⁰C` over `X`. -/
theorem toZeroHomology_obj (X : C) :
    (toZeroHomology k C).obj (EnrichedDGCategory.ZeroCycles.mk X) = (objEquiv (k := k)).symm X :=
  rfl

/-- Every morphism of `H₀C` is the class of a closed morphism of degree `0`. -/
theorem toZeroHomology_map_surjective (X Y : ZeroCycles k C) :
    Function.Surjective ((toZeroHomology k C).map : (X ⟶ Y) → _) :=
  (Quotient.functor (IsHomologous k C)).map_surjective

/-- Two closed morphisms of degree `0` have the same class in `H₀C` exactly when their difference
is the differential of an element of degree `1`. Together with the surjectivity this identifies
the morphism set of `H₀C` with `H₀ (Hom_C (X, Y))`, cycles modulo boundaries. -/
theorem toZeroHomology_map_eq_iff {X Y : ZeroCycles k C} (f g : X ⟶ Y) :
    (toZeroHomology k C).map f = (toZeroHomology k C).map g ↔
      ∃ z : (hom (k := k) X.as Y.as).X 1,
        ((hom (k := k) X.as Y.as).d 1 0).hom z = Subtype.val f - Subtype.val g :=
  Quotient.functor_map_eq_iff _ f g

/-- The morphism set of `H₀C` from `X` to `Y` is the quotient of the module of cycles of degree
`0` of `Hom_C (X, Y)` by the submodule of the boundaries. -/
noncomputable def homEquiv (X Y : ZeroCycles k C) :
    ((toZeroHomology k C).obj X ⟶ (toZeroHomology k C).obj Y) ≃
      (LinearMap.ker ((hom (k := k) X.as Y.as).d 0 (-1)).hom ⧸
        (LinearMap.range ((hom (k := k) X.as Y.as).d 1 0).hom).comap
          (LinearMap.ker ((hom (k := k) X.as Y.as).d 0 (-1)).hom).subtype) :=
  Equiv.ofBijective
    (Quot.lift (fun f : X ⟶ Y ↦ Submodule.Quotient.mk
      (show LinearMap.ker ((hom (k := k) X.as Y.as).d 0 (-1)).hom from f)) fun f g h ↦ by
      have h' : (toZeroHomology k C).map f = (toZeroHomology k C).map g := Quot.sound h
      obtain ⟨z, hz⟩ := (toZeroHomology_map_eq_iff f g).1 h'
      exact (Submodule.Quotient.eq _
        (x := show LinearMap.ker ((hom (k := k) X.as Y.as).d 0 (-1)).hom from f)
        (y := g)).2 ⟨z, hz⟩)
    ⟨by
      rintro ⟨f⟩ ⟨g⟩ h
      obtain ⟨z, hz⟩ := (Submodule.Quotient.eq _
        (x := show LinearMap.ker ((hom (k := k) X.as Y.as).d 0 (-1)).hom from f)
        (y := g)).1 h
      exact (toZeroHomology_map_eq_iff f g).2 ⟨z, hz⟩,
    fun x ↦ x.induction_on fun f ↦ ⟨(toZeroHomology k C).map f, rfl⟩⟩

/-- `homEquiv` sends the class of a cycle in `H₀C` to its class modulo the boundaries. -/
theorem homEquiv_map {X Y : ZeroCycles k C} (f : X ⟶ Y) :
    homEquiv X Y ((toZeroHomology k C).map f) =
      Submodule.Quotient.mk
        (show LinearMap.ker ((hom (k := k) X.as Y.as).d 0 (-1)).hom from f) :=
  rfl

/-- Composition in `H₀C` is induced by the composition of `C`: the composite of the classes of
`f` and `g` is the class of `g ∘ f`, and the identity is the class of the identity of `C`. -/
theorem toZeroHomology_map_comp {X Y Z : ZeroCycles k C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (toZeroHomology k C).map f ≫ (toZeroHomology k C).map g =
        (toZeroHomology k C).map
          ⟨comp (k := k) 0 0 0 rfl (Subtype.val g) (Subtype.val f), Subtype.property (f ≫ g)⟩ ∧
      𝟙 ((toZeroHomology k C).obj X) =
        (toZeroHomology k C).map ⟨id (k := k) X.as, Subtype.property (𝟙 X)⟩ :=
  ⟨((toZeroHomology k C).map_comp f g).symm, ((toZeroHomology k C).map_id X).symm⟩

/-- The quasi-isomorphisms of `C` are the closed morphisms of degree `0` whose class in `H₀C` is
invertible. -/
theorem quasiIso_iff_isIso_toZeroHomology_map {X Y : ZeroCycles k C} (f : X ⟶ Y) :
    quasiIso k C f ↔ IsIso ((toZeroHomology k C).map f) :=
  Iff.rfl

end General

section DualNumber

variable {k : Type u} [CommRing k]

/-- The example: in `H₀` of the dual numbers `k[ε]` with `d ε = c`, two scalars have the same
class exactly when they differ by a multiple of `c`. -/
theorem toZeroHomology_map_dualNumberZ_eq_iff (c a b : k) :
    (toZeroHomology k (DualNumberObj c)).map (dualNumberZ c a) =
        (toZeroHomology k (DualNumberObj c)).map (dualNumberZ c b) ↔ ∃ z, c * z = a - b :=
  (Quotient.functor_map_eq_iff _ _ _).trans (homotopyRel_dualNumberZ_iff c a b)

/-- Every endomorphism in `H₀` of the dual numbers is the class of a scalar; with the test above,
the endomorphism ring is `k / (c)`. -/
theorem exists_eq_toZeroHomology_map_dualNumberZ (c : k)
    (φ : (toZeroHomology k (DualNumberObj c)).obj (dualNumberPt c) ⟶
      (toZeroHomology k (DualNumberObj c)).obj (dualNumberPt c)) :
    ∃ a, φ = (toZeroHomology k (DualNumberObj c)).map (dualNumberZ c a) := by
  obtain ⟨f, rfl⟩ := toZeroHomology_map_surjective _ _ φ
  obtain ⟨a, rfl⟩ := exists_eq_dualNumberZ c f
  exact ⟨a, rfl⟩

/-- Classes of scalars compose by multiplication. -/
theorem toZeroHomology_map_dualNumberZ_comp (c a b : k) :
    (toZeroHomology k (DualNumberObj c)).map (dualNumberZ c a) ≫
        (toZeroHomology k (DualNumberObj c)).map (dualNumberZ c b) =
      (toZeroHomology k (DualNumberObj c)).map (dualNumberZ c (b * a)) := by
  rw [← Functor.map_comp, dualNumberZ_comp]

/-- A computed value: over `ℤ` with `d ε = 2`, the object of `H₀` has exactly two endomorphisms,
the classes of `0` and `1`. -/
theorem card_end_dualNumber_int_two :
    Nat.card ((toZeroHomology ℤ (DualNumberObj (2 : ℤ))).obj (dualNumberPt 2) ⟶
      (toZeroHomology ℤ (DualNumberObj (2 : ℤ))).obj (dualNumberPt 2)) = 2 := by
  refine Nat.card_eq_two_iff.2
    ⟨(toZeroHomology ℤ (DualNumberObj (2 : ℤ))).map (dualNumberZ 2 0),
      (toZeroHomology ℤ (DualNumberObj (2 : ℤ))).map (dualNumberZ 2 1), ?_, ?_⟩
  · rw [Ne, toZeroHomology_map_dualNumberZ_eq_iff]
    rintro ⟨z, hz⟩
    omega
  · refine Set.eq_univ_of_forall fun φ ↦ ?_
    obtain ⟨a, rfl⟩ := exists_eq_toZeroHomology_map_dualNumberZ _ φ
    rcases Int.even_or_odd' a with ⟨m, rfl | rfl⟩
    · exact Or.inl ((toZeroHomology_map_dualNumberZ_eq_iff _ _ _).2 ⟨m, by ring⟩)
    · exact Or.inr ((toZeroHomology_map_dualNumberZ_eq_iff _ _ _).2 ⟨m, by ring⟩)

/-- With the zero differential nothing is identified: distinct scalars have distinct classes. -/
theorem toZeroHomology_map_dualNumberZ_zero_injective :
    Function.Injective fun a : k ↦
      (toZeroHomology k (DualNumberObj (0 : k))).map (dualNumberZ 0 a) := fun a b h ↦ by
  obtain ⟨z, hz⟩ := (toZeroHomology_map_dualNumberZ_eq_iff 0 a b).1 h
  rw [zero_mul] at hz
  exact sub_eq_zero.1 hz.symm

/-- Over the field `ℚ` with `d ε = 1` the morphism complex is acyclic, and the object of `H₀` has
one endomorphism only: the identity is zero. -/
theorem subsingleton_end_dualNumber_rat_one :
    Subsingleton ((toZeroHomology ℚ (DualNumberObj (1 : ℚ))).obj (dualNumberPt 1) ⟶
      (toZeroHomology ℚ (DualNumberObj (1 : ℚ))).obj (dualNumberPt 1)) := by
  refine ⟨fun φ ψ ↦ ?_⟩
  obtain ⟨a, rfl⟩ := exists_eq_toZeroHomology_map_dualNumberZ _ φ
  obtain ⟨b, rfl⟩ := exists_eq_toZeroHomology_map_dualNumberZ _ ψ
  exact (toZeroHomology_map_dualNumberZ_eq_iff _ _ _).2 ⟨a - b, one_mul _⟩

/-- Over the field `ℚ` with the zero differential, the endomorphisms of the object of `H₀` are
the scalars: `a ↦ [a]` is a bijection from `ℚ`. -/
theorem bijective_toZeroHomology_map_dualNumberZ_rat_zero :
    Function.Bijective fun a : ℚ ↦
      (toZeroHomology ℚ (DualNumberObj (0 : ℚ))).map (dualNumberZ 0 a) :=
  ⟨toZeroHomology_map_dualNumberZ_zero_injective, fun φ ↦
    (exists_eq_toZeroHomology_map_dualNumberZ 0 φ).elim fun a ha ↦ ⟨a, ha.symm⟩⟩

/-- `H₀C` is not `Z⁰C`: over `ℤ` with `d ε = 2`, the scalars `2` and `0` are distinct closed
morphisms of degree `0` with the same class, so the functor to `H₀` is not faithful. -/
theorem not_faithful_toZeroHomology_dualNumber_int_two :
    ¬ (toZeroHomology ℤ (DualNumberObj (2 : ℤ))).Faithful := fun h ↦ by
  have h₁ : (toZeroHomology ℤ (DualNumberObj (2 : ℤ))).map (dualNumberZ 2 2) =
      (toZeroHomology ℤ (DualNumberObj (2 : ℤ))).map (dualNumberZ 2 0) :=
    (toZeroHomology_map_dualNumberZ_eq_iff _ _ _).2 ⟨1, by norm_num⟩
  have h₂ := dualNumberZ_injective (2 : ℤ) (h.map_injective h₁)
  omega

end DualNumber

section ChainDG

open ChainDGCategory

variable {R : Type u} [CommRing R] {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]
  [ChainDGCategory R C]

/-- The comparison with `ChainDGCategory.ZeroHomologyCategory`: for a `ChainDGCategory`, two
closed morphisms of degree `0` have the same class there exactly when they have the same class in
`H₀` of the morphism complexes. -/
theorem zeroHomologyCategory_map_eq_iff {X Y : ZeroCycleCategory C} (f g : X ⟶ Y) :
    (Quotient.functor (zeroBoundaryRel C)).map f = (Quotient.functor (zeroBoundaryRel C)).map g ↔
      (toZeroHomology R (Enriched C)).map ((toUnderlying C).map f) =
        (toZeroHomology R (Enriched C)).map ((toUnderlying C).map g) :=
  (Quotient.functor_map_eq_iff _ _ _).trans
    ((homotopyRel_toUnderlying_map_iff f g).symm.trans (Quotient.functor_map_eq_iff _ _ _).symm)

end ChainDG

end ZeroHomologySanity

end EnrichedDGCategory

end CategoryTheory
