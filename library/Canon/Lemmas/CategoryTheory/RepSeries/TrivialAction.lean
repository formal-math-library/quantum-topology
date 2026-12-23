/-
Representations on which a subgroup acts trivially, as a class of objects of the category of
finite-dimensional representations.
-/
import Canon.Lemmas.CategoryTheory.RepSeries.Shear
import Canon.Lemmas.TensorCat.SignRep
import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
import Mathlib.CategoryTheory.Monoidal.Subcategory

/-!
# Representations on which a subgroup acts trivially

For a subgroup `N` of a group `G`, the finite-dimensional representations of `G` on which every
element of `N` acts as the identity form the class `trivialOn N`; for a normal subgroup these
are the representations of the quotient `G ⧸ N`.

* The class contains the zero representation and the unit representation, and it is closed
  under subobjects, quotients, tensor products and both duals (`trivialOn_containsZero`,
  `trivialOn_isClosedUnderSubobjects`, `trivialOn_isClosedUnderQuotients`,
  `trivialOn_isMonoidal`, `trivialOn_rightDual`, `trivialOn_leftDual`).
* For a finite group in characteristic zero it is closed under extensions, hence a Serre class
  (`trivialOn_isSerreClass`). In characteristic two the sheared plane shows that this fails
  (`not_trivialOn_shearRep`).
* A central element that acts on a simple representation `X` by an involution acts as the
  identity on `X ⊗ Xᘁ` (`tensor_rightDual_ρ_eq_id_of_simple`).
* A class of objects of a rigid monoidal category that is closed under subobjects and contains
  `X ⊗ Xᘁ` for every object `X` contains every object (`prop_of_forall_tensor_rightDual`).

This file supplies the classes of representations that the
tests of the upper central series and of commutators of tensor subcategories use.
-/

open CategoryTheory MonoidalCategory Limits ZeroObject

universe v u

namespace CategoryTheory.RepSeries

attribute [local instance] Abelian.hasFiniteBiproducts

attribute [local instance] BraidedCategory.rigidCategoryOfRightRigidCategory

section Retract

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [RightRigidCategory C]

/-- The right dual of the unit object that a rigid structure provides is isomorphic to the unit
object. -/
noncomputable def rightDualUnitIso :
    (RightRigidCategory.rightDual (𝟙_ C)).rightDual ≅ 𝟙_ C :=
  rightDualIso (RightRigidCategory.rightDual (𝟙_ C)).exact exactPairingUnit

/-- The tensor product `A ⊗ Bᘁ` is a retract of `(A ⊞ B) ⊗ (A ⊞ B)ᘁ`. -/
theorem tensor_rightDual_retract (A B : C) :
    ((biprod.inl : A ⟶ A ⊞ B) ⊗ₘ (biprod.snd : A ⊞ B ⟶ B)ᘁ) ≫
      ((biprod.fst : A ⊞ B ⟶ A) ⊗ₘ (biprod.inr : B ⟶ A ⊞ B)ᘁ) = 𝟙 (A ⊗ Bᘁ) := by
  rw [tensorHom_comp_tensorHom, ← comp_rightAdjointMate, biprod.inl_fst, biprod.inr_snd,
    rightAdjointMate_id, id_tensorHom_id]

omit [Abelian C] [MonoidalCategory C] [RightRigidCategory C] in
/-- A class of objects that is closed under subobjects contains every retract of its
objects. -/
theorem prop_of_retract (Q : ObjectProperty C) [Q.IsClosedUnderSubobjects] {X W : C} (f : X ⟶ W)
    (r : W ⟶ X) (hfr : f ≫ r = 𝟙 X) (hW : Q W) : Q X :=
  have : IsSplitMono f := IsSplitMono.mk' ⟨r, hfr⟩
  Q.prop_of_mono f hW

/-- A class of objects that is closed under subobjects and contains `X ⊗ Xᘁ` for every object
`X` contains every object: `A` is a retract of `(A ⊞ 𝟙) ⊗ (A ⊞ 𝟙)ᘁ`. -/
theorem prop_of_forall_tensor_rightDual (Q : ObjectProperty C) [Q.IsClosedUnderSubobjects]
    (h : ∀ X : C, Q (X ⊗ Xᘁ)) (A : C) : Q A :=
  Q.prop_of_iso (whiskerLeftIso A rightDualUnitIso ≪≫ ρ_ A)
    (prop_of_retract Q _ _ (tensor_rightDual_retract A (𝟙_ C)) (h _))

end Retract

section Rep

variable {k : Type} [Field k] {G : Type} [Group G]

/-- The finite-dimensional representations of `G` over `k` on which every element of the
subgroup `N` acts as the identity. -/
def trivialOn (N : Subgroup G) : ObjectProperty (Action (FGModuleCat k) G) :=
  fun X => ∀ n ∈ N, X.ρ n = 𝟙 X.V

/-- The zero representation has trivial action. -/
theorem trivialOn_containsZero (N : Subgroup G) : (trivialOn (k := k) N).ContainsZero where
  exists_zero := ⟨0, isZero_zero _, fun _ _ =>
    ((Action.forget (FGModuleCat k) G).map_isZero (isZero_zero _)).eq_of_src _ _⟩

/-- A subrepresentation of a representation on which `N` acts trivially is one. -/
theorem trivialOn_isClosedUnderSubobjects (N : Subgroup G) :
    (trivialOn (k := k) N).IsClosedUnderSubobjects where
  prop_of_mono := by
    intro X Y f _ hY n hn
    have : Mono f.hom := (Action.forget (FGModuleCat k) G).map_mono f
    rw [← cancel_mono f.hom, f.comm, hY n hn, Category.comp_id, Category.id_comp]

/-- A quotient of a representation on which `N` acts trivially is one. -/
theorem trivialOn_isClosedUnderQuotients (N : Subgroup G) :
    (trivialOn (k := k) N).IsClosedUnderQuotients where
  prop_of_epi := by
    intro X Y f _ hX n hn
    have : Epi f.hom := (Action.forget (FGModuleCat k) G).map_epi f
    rw [← cancel_epi f.hom, ← f.comm, hX n hn, Category.comp_id, Category.id_comp]

/-- The unit representation and the tensor product of two representations on which `N` acts
trivially are such representations. -/
theorem trivialOn_isMonoidal (N : Subgroup G) : (trivialOn (k := k) N).IsMonoidal where
  prop_unit := fun _ _ => rfl
  prop_tensor := by
    intro X Y hX hY n hn
    rw [Action.tensor_ρ, hX n hn, hY n hn, id_tensorHom_id]
    rfl

/-- The right dual of a representation on which `N` acts trivially is one. -/
theorem trivialOn_rightDual {N : Subgroup G} {X : Action (FGModuleCat k) G}
    (hX : trivialOn N X) : trivialOn N Xᘁ := by
  intro n hn
  rw [Action.rightDual_ρ, hX _ (inv_mem hn), rightAdjointMate_id]
  rfl

/-- The left dual of a representation on which `N` acts trivially is one. -/
theorem trivialOn_leftDual {N : Subgroup G} {X : Action (FGModuleCat k) G}
    (hX : trivialOn N X) : trivialOn N (ᘁX) := by
  intro n hn
  rw [Action.leftDual_ρ, hX _ (inv_mem hn), leftAdjointMate_id]
  rfl

/-- In a ring, `(1 + u) ^ n = 1 + n • u` when `u * u = 0`. -/
theorem one_add_pow_of_mul_self_eq_zero {R : Type*} [Ring R] {u : R} (hu : u * u = 0) (n : ℕ) :
    (1 + u) ^ n = 1 + n • u := by
  induction n with
  | zero => simp only [pow_zero, zero_nsmul, add_zero]
  | succ n ih =>
    rw [pow_succ, ih, add_mul, one_mul, mul_add, mul_one, smul_mul_assoc, hu, smul_zero,
      add_zero, succ_nsmul]
    abel

/-- In a ring, `a ^ n = 1 + n • (a - 1)` when `(a - 1) * (a - 1) = 0`. -/
theorem pow_eq_one_add_nsmul {R : Type*} [Ring R] {a : R} (h : (a - 1) * (a - 1) = 0) (n : ℕ) :
    a ^ n = 1 + n • (a - 1) := by
  simpa only [nsmul_eq_mul, add_sub_cancel] using one_add_pow_of_mul_self_eq_zero h n

/-- For a finite group in characteristic zero, an extension of two representations on which
`N` acts trivially is such a representation: the representations on which `N` acts trivially
form a Serre class. -/
theorem trivialOn_isSerreClass [CharZero k] [Finite G] (N : Subgroup G) :
    (trivialOn (k := k) N).IsSerreClass where
  exists_zero := (trivialOn_containsZero N).exists_zero
  prop_of_mono := (trivialOn_isClosedUnderSubobjects N).prop_of_mono
  prop_of_epi := (trivialOn_isClosedUnderQuotients N).prop_of_epi
  prop_X₂_of_shortExact := by
    intro S hS h₁ h₃ n hn
    have := hS.mono_f
    have := hS.epi_g
    have : Mono ((Action.forget (FGModuleCat k) G).map S.f) :=
      (Action.forget (FGModuleCat k) G).map_mono S.f
    have : Epi ((Action.forget (FGModuleCat k) G).map S.g) :=
      (Action.forget (FGModuleCat k) G).map_epi S.g
    have hS' := hS.map (Action.forget (FGModuleCat k) G)
    let u : S.X₂.V ⟶ S.X₂.V := S.X₂.ρ n - 𝟙 _
    have hug : u ≫ S.g.hom = 0 := by
      rw [Preadditive.sub_comp, S.g.comm, h₃ n hn, Category.comp_id, Category.id_comp, sub_self]
    have hfu : S.f.hom ≫ u = 0 := by
      rw [Preadditive.comp_sub, ← S.f.comm, h₁ n hn, Category.comp_id, Category.id_comp,
        sub_self]
    have huu : u ≫ u = 0 := by
      have := hS'.mono_f
      obtain ⟨l, hl⟩ : ∃ l : S.X₂.V ⟶ S.X₁.V, l ≫ S.f.hom = u :=
        ⟨hS'.exact.lift u hug, hS'.exact.lift_f u hug⟩
      calc u ≫ u = (l ≫ S.f.hom) ≫ u := by rw [hl]
        _ = 0 := by rw [Category.assoc, hfu, Limits.comp_zero]
    have h := pow_eq_one_add_nsmul (R := End S.X₂.V) (a := S.X₂.ρ n) huu (Nat.card G)
    rw [← map_pow, pow_card_eq_one', map_one, left_eq_add] at h
    have hc : (Nat.card G : k) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
    have hu : u = 0 := by
      change S.X₂.ρ n - 1 = 0
      rw [← one_smul k (S.X₂.ρ n - 1), ← inv_mul_cancel₀ hc, mul_smul, Nat.cast_smul_eq_nsmul, h,
        smul_zero]
    exact sub_eq_zero.1 hu

/-- A central element of `G` that acts on a simple representation `X` by an involution acts as
the identity on `X ⊗ Xᘁ`: it acts on `X` as the identity or as minus the identity. -/
theorem tensor_rightDual_ρ_eq_id_of_simple (X : Action (FGModuleCat k) G) [Simple X] (g : G)
    (hcomm : ∀ h : G, h * g = g * h) (hsq : X.ρ (g * g) = 𝟙 X.V) :
    (X ⊗ Xᘁ).ρ g = 𝟙 (X ⊗ Xᘁ).V := by
  have hc : ∀ h : G, X.ρ h ≫ X.ρ g = X.ρ g ≫ X.ρ h := fun h => by
    rw [← End.mul_def, ← End.mul_def, ← map_mul, ← map_mul, hcomm h]
  have hs : X.ρ g ≫ X.ρ g = 𝟙 X.V := by
    rw [← End.mul_def, ← map_mul]
    exact hsq
  rcases ρ_eq_id_or_eq_neg_id_of_simple X g hc hs with h | h
  · exact tensor_rightDual_ρ_eq_id X g 1 (one_mul 1) (by rw [h, one_smul])
  · exact tensor_rightDual_ρ_eq_id X g (-1) (by norm_num) (by rw [h, neg_smul, one_smul])

/-- The line of a character `χ` is not a representation on which `N` acts trivially when `χ`
is not trivial on `N`. -/
theorem not_trivialOn_characterLine {N : Subgroup G} (χ : G →* k) {n : G} (hn : n ∈ N)
    (hχ : χ n ≠ 1) : ¬ trivialOn N (TensorCat.characterLine χ) := fun h => by
  have h1 := congrArg
    (fun f : (TensorCat.characterLine χ).V ⟶ (TensorCat.characterLine χ).V => f.hom.hom (1 : k))
    (h n hn)
  change χ n * (1 : k) = 1 at h1
  rw [mul_one] at h1
  exact hχ h1

/-- In characteristic two the group `ℤˣ` with two elements acts trivially on `X ⊗ Xᘁ` for
every simple representation `X`, which is isomorphic to the unit representation. -/
theorem trivialOn_tensor_rightDual_of_simple_of_two_eq_zero (h2 : (2 : k) = 0)
    (X : Action (FGModuleCat k) ℤˣ) [Simple X] :
    trivialOn (⊤ : Subgroup ℤˣ) (X ⊗ Xᘁ) := fun g _ => by
  obtain ⟨e⟩ := nonempty_iso_unit_of_simple_of_two_eq_zero h2 X
  have hg : X.ρ g = 𝟙 X.V := by
    have h1 := e.hom.comm g
    have h3 : Mono e.hom.hom := by
      have : IsIso e.hom.hom := (Action.forget _ _).map_isIso e.hom
      infer_instance
    rw [← cancel_mono e.hom.hom, h1, Category.id_comp]
    exact Category.comp_id _
  exact tensor_rightDual_ρ_eq_id X g 1 (one_mul 1) (by rw [hg, one_smul])

/-- In characteristic two the group with two elements does not act trivially on the sheared
plane, an extension of the unit representation by itself. -/
theorem not_trivialOn_shearRep (h2 : (2 : k) = 0) :
    ¬ trivialOn (⊤ : Subgroup ℤˣ) (shearRep h2) :=
  fun h => shearRep_ρ_ne_id h2 (h (-1) trivial)

end Rep

end CategoryTheory.RepSeries
