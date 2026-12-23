import Canon.CategoryTheory.Monoidal.Closed.DoldPuppe
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Monoidal.Closed.Types
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.Ideal.Span

namespace CategoryTheory

open MonoidalCategory MonoidalClosed Functor.LaxMonoidal
open scoped TensorProduct

namespace DoldPuppeSanity

/-- An element of `F(A, B)` in `Type` read as a morphism `A ⟶ B`. -/
def ihomToHom {A B : Type} (p : (ihom A).obj B) : A ⟶ B := p

/-- An element of `F(A, B)` in `ModuleCat R` read as a morphism `A ⟶ B`. -/
def ihomToHomM {R : Type} [CommRing R] {A B : ModuleCat.{0} R} (p : (ihom A).obj B) : A ⟶ B := p

/-- The constant functor `Type ⥤ Type` at `Bool`. -/
def boolConst : Type ⥤ Type where
  obj _ := Bool
  map _ := 𝟙 Bool

/-- The lax monoidal structure on `boolConst` given by the monoid `(Bool, ∧, true)`. -/
instance boolConst.laxMonoidal : boolConst.LaxMonoidal where
  ε := TypeCat.ofHom fun _ => true
  μ _ _ := TypeCat.ofHom fun (p : Bool × Bool) => p.1 && p.2
  μ_natural_left _ _ := ConcreteCategory.hom_ext _ _ fun _ => rfl
  μ_natural_right _ _ := ConcreteCategory.hom_ext _ _ fun _ => rfl
  associativity _ _ _ := ConcreteCategory.hom_ext _ _ fun p => by
    obtain ⟨⟨a, b⟩, c⟩ := p
    cases a <;> cases b <;> cases c <;> rfl
  left_unitality _ := ConcreteCategory.hom_ext _ _ fun p => by
    obtain ⟨u, b⟩ := p
    cases b <;> rfl
  right_unitality _ := ConcreteCategory.hom_ext _ _ fun p => by
    obtain ⟨b, u⟩ := p
    cases b <;> rfl

/-- For the lax monoidal functor `restrictScalars (R → R ⧸ I)`, every
`φ : M ⊗_R N → M ⊗_{R ⧸ I} N` is an isomorphism, since `R → R ⧸ I` is surjective; the inverse
is `m ⊗ n ↦ m ⊗ n`. -/
theorem isIso_μ_restrictScalars_quotient {R : Type} [CommRing R] (I : Ideal R)
    (M N : ModuleCat.{0} (R ⧸ I)) :
    IsIso (Functor.LaxMonoidal.μ (ModuleCat.restrictScalars (Ideal.Quotient.mk I)) M N) := by
  let f := Ideal.Quotient.mk I
  let g₀ : M ⊗[R ⧸ I] N →+ (ModuleCat.restrictScalars f).obj M ⊗[R]
      (ModuleCat.restrictScalars f).obj N :=
    TensorProduct.liftAddHom
      { toFun := fun m => (TensorProduct.mk R ((ModuleCat.restrictScalars f).obj M)
          ((ModuleCat.restrictScalars f).obj N) m).toAddMonoidHom
        map_zero' := by ext; exact TensorProduct.zero_tmul _ _
        map_add' := fun _ _ => by ext; exact TensorProduct.add_tmul _ _ _ }
      (fun c m n => by
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
        exact TensorProduct.smul_tmul (R := R) r
          (show (ModuleCat.restrictScalars f).obj M from m)
          (show (ModuleCat.restrictScalars f).obj N from n))
  have hμ : ∀ (m : M) (n : N), Functor.LaxMonoidal.μ (ModuleCat.restrictScalars f) M N
      ((show (ModuleCat.restrictScalars f).obj M from m) ⊗ₜ[R]
        (show (ModuleCat.restrictScalars f).obj N from n)) = m ⊗ₜ[R ⧸ I] n :=
    ModuleCat.restrictScalars_μ_tmul f M N
  refine (ConcreteCategory.isIso_iff_bijective _).2
    (Function.bijective_iff_has_inverse.2 ⟨g₀, fun t => ?_, fun t => ?_⟩)
  · induction t using TensorProduct.induction_on with
    | zero => exact (congrArg g₀ (map_zero _)).trans g₀.map_zero
    | tmul m n => exact congrArg g₀ (hμ m n)
    | add t₁ t₂ h₁ h₂ =>
      exact (congrArg g₀ (map_add _ t₁ t₂)).trans
        ((g₀.map_add _ _).trans (congrArg₂ (· + ·) h₁ h₂))
  · induction t using TensorProduct.induction_on with
    | zero => exact (congrArg _ g₀.map_zero).trans (map_zero _)
    | tmul m n => exact hμ m n
    | add t₁ t₂ h₁ h₂ =>
      exact (congrArg _ (g₀.map_add t₁ t₂)).trans
        ((map_add _ _ _).trans (congrArg₂ (· + ·) h₁ h₂))

end DoldPuppeSanity

open DoldPuppeSanity

namespace MonoidalClosed

/-- Degenerate: in `(Type, ×)` the dual `D Bool = F(Bool, ∗)` has at most one element.
Catalogue: ht-def-dual-object-in-a-closed-monoidal-category. -/
theorem subsingleton_dual_bool : Subsingleton (dual (Bool : Type)) :=
  show Subsingleton ((Bool : Type) ⟶ 𝟙_ Type) from
    ⟨fun _ _ => ConcreteCategory.hom_ext _ _ fun _ => rfl⟩

/-- Degenerate: in `(Type, ×)` the dual of the empty type is inhabited (by the empty map).
Catalogue: ht-def-dual-object-in-a-closed-monoidal-category. -/
theorem nonempty_dual_pempty : Nonempty (dual (PEmpty.{1} : Type)) :=
  show Nonempty ((PEmpty.{1} : Type) ⟶ 𝟙_ Type) from ⟨TypeCat.ofHom fun x => x.elim⟩

/-- In `Type`, `λ(g, g')(x, x') = (g x, g' x')`.
Catalogue: ht-con-general-pairing-and-its-specializations-and-in-a-closed-cate. -/
theorem pairing_apply_types {X Y X' Y' : Type} (g : X ⟶ Y) (g' : X' ⟶ Y') (x : X) (x' : X') :
    ihomToHom (pairing X Y X' Y' ((g, g') : (X ⟶ Y) × (X' ⟶ Y'))) ((x, x') : X × X') =
      ((g x, g' x') : Y × Y') :=
  rfl

/-- Characterisation: `ν` is the specialization of `λ` at `Y = Y' = S`, followed by
`F(1, S ∧ S ≅ S)`.
Catalogue: ht-con-general-pairing-and-its-specializations-and-in-a-closed-cate. -/
theorem dualPairing_eq_pairing {C : Type*} [Category C] [MonoidalCategory C]
    [SymmetricCategory C] [MonoidalClosed C] (X Y : C) :
    dualPairing X Y = pairing X (𝟙_ C) Y (𝟙_ C) ≫ (ihom (X ⊗ Y)).map (λ_ (𝟙_ C)).hom :=
  curry_natural_right _ _

/-- In `ModuleCat R`, `ν(φ ⊗ ψ)(m ⊗ n) = φ(m) ψ(n)`.
Catalogue: ht-con-general-pairing-and-its-specializations-and-in-a-closed-cate. -/
theorem dualPairing_apply_moduleCat {R : Type} [CommRing R] (M N : ModuleCat.{0} R)
    (φ : (ihom M).obj (𝟙_ (ModuleCat.{0} R))) (ψ : (ihom N).obj (𝟙_ (ModuleCat.{0} R)))
    (m : M) (n : N) :
    ihomToHomM (dualPairing M N (φ ⊗ₜ[R] ψ)) (m ⊗ₜ[R] n) =
      ((ihomToHomM φ m : R) * (ihomToHomM ψ n : R) : R) :=
  rfl

/-- In `ModuleCat R`, `μ(m)(φ) = φ(m)`, the classical map to the double dual.
Catalogue: ht-con-biduality-map. -/
theorem toBidual_apply_moduleCat {R : Type} [CommRing R] (M : ModuleCat.{0} R) (m : M)
    (φ : (ihom M).obj (𝟙_ (ModuleCat.{0} R))) :
    ihomToHomM (toBidual M m) φ = ihomToHomM φ m :=
  rfl

/-- Non-instance: in `(Type, ×)`, `μ : Bool → DD Bool` is not an isomorphism (its target is a
point).
Catalogue: ht-con-biduality-map. -/
theorem not_isIso_toBidual_bool : ¬ IsIso (toBidual (Bool : Type)) := by
  intro h
  have hs : Subsingleton ((ihom ((ihom (Bool : Type)).obj (𝟙_ Type))).obj (𝟙_ Type)) :=
    show Subsingleton (((ihom (Bool : Type)).obj (𝟙_ Type)) ⟶ 𝟙_ Type) from
      ⟨fun _ _ => ConcreteCategory.hom_ext _ _ fun _ => rfl⟩
  exact Bool.noConfusion
    (((isIso_iff_bijective _).1 h).1 (a₁ := true) (a₂ := false) (hs.elim _ _))

/-- Degenerate: in `(Type, ×)` the point is finite.
Catalogue: ht-def-dualizable-object-3. -/
theorem isFinite_punit : IsFinite (PUnit.{1} : Type) :=
  ⟨TypeCat.ofHom fun _ => ((PUnit.unit, TypeCat.ofHom fun _ => PUnit.unit) :
      PUnit.{1} × ((PUnit.{1} : Type) ⟶ 𝟙_ Type)),
    ConcreteCategory.hom_ext _ _ fun _ => rfl⟩

/-- Non-instance: in `(Type, ×)` the two-point type is not finite: the triangle would force
every `b : Bool` to equal the first coordinate of `η(∗)`.
Catalogue: ht-def-dualizable-object-3. -/
theorem not_isFinite_bool : ¬ IsFinite (Bool : Type) := by
  rintro ⟨η, h⟩
  let π := CartesianMonoidalCategory.fst (Bool : Type) ((ihom (Bool : Type)).obj (𝟙_ Type))
  have e₁ : π (η PUnit.unit) = true := by
    have := ConcreteCategory.congr_hom (h =≫ CartesianMonoidalCategory.fst _ _)
      ((PUnit.unit, true) : PUnit.{1} × Bool)
    exact this
  have e₂ : π (η PUnit.unit) = false := by
    have := ConcreteCategory.congr_hom (h =≫ CartesianMonoidalCategory.fst _ _)
      ((PUnit.unit, false) : PUnit.{1} × Bool)
    exact this
  exact Bool.noConfusion (e₁.symm.trans e₂)

/-- Degenerate: in `(Type, ×)` the empty type is not finite (there is no `η : ∗ → ∅ × D∅`).
Catalogue: ht-def-dualizable-object-3. -/
theorem not_isFinite_pempty : ¬ IsFinite (PEmpty.{1} : Type) := by
  rintro ⟨η, -⟩
  let π : PEmpty.{1} × ((ihom (PEmpty.{1} : Type)).obj (𝟙_ Type)) → PEmpty.{1} := fun p => p.1
  exact (π (η PUnit.unit)).elim

/-- Test (the free module of rank one): the unit `R` of `ModuleCat R` is finite, with
`η(1) = 1 ⊗ id`.
Catalogue: ht-def-dualizable-object-3. -/
theorem isFinite_unit_moduleCat {R : Type} [CommRing R] : IsFinite (𝟙_ (ModuleCat.{0} R)) := by
  refine ⟨(ρ_ _).inv ≫ _ ◁ curry (ρ_ _).hom, ?_⟩
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro r s
  change (r : R) ⊗ₜ[R] ((1 : R) • (s : R)) = ((r : R) • (s : R)) ⊗ₜ[R] (1 : R)
  calc (r : R) ⊗ₜ[R] ((1 : R) • (s : R)) = r ⊗ₜ[R] (s • (1 : R)) := by
        rw [one_smul, smul_eq_mul, mul_one]
    _ = (s • r) ⊗ₜ[R] (1 : R) := (TensorProduct.smul_tmul s r 1).symm
    _ = (r • s) ⊗ₜ[R] (1 : R) := by rw [smul_eq_mul, smul_eq_mul, mul_comm]

/-- Test (the free module of rank two, a finite object other than the unit): `R²` is finite in
`ModuleCat R`, with `η(1) = e₀ ⊗ e₀* + e₁ ⊗ e₁*`.
Catalogue: ht-def-dualizable-object-3. -/
theorem isFinite_pi_fin_two_moduleCat {R : Type} [CommRing R] :
    IsFinite (ModuleCat.of R (Fin 2 → R)) := by
  let X := ModuleCat.of R (Fin 2 → R)
  let e : Fin 2 → (ihom X).obj (𝟙_ (ModuleCat.{0} R)) := fun i =>
    (ModuleCat.ofHom (LinearMap.proj i : (Fin 2 → R) →ₗ[R] R) : X ⟶ 𝟙_ (ModuleCat.{0} R))
  let v : (Fin 2 → R) ⊗[R] ((ihom X).obj (𝟙_ (ModuleCat.{0} R))) :=
    ∑ i, (Pi.single i 1 : Fin 2 → R) ⊗ₜ[R] e i
  let η : 𝟙_ (ModuleCat.{0} R) ⟶ X ⊗ (ihom X).obj (𝟙_ (ModuleCat.{0} R)) :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton R _ v)
  refine ⟨η, ?_⟩
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro r x
  have h₁ : (η ▷ X).hom (r ⊗ₜ[R] x) = ((show R from r) • v) ⊗ₜ[R] x := rfl
  have h₂ : ((λ_ X).hom ≫ (ρ_ X).inv).hom (r ⊗ₜ[R] x) =
      ((show R from r) • x) ⊗ₜ[R] (1 : R) := rfl
  have hv : ((α_ X _ X).hom ≫ X ◁ ((β_ _ X).hom ≫ (ihom.ev X).app (𝟙_ (ModuleCat.{0} R)))).hom
      (v ⊗ₜ[R] x) = (Pi.single 0 1 : Fin 2 → R) ⊗ₜ[R] (x 0 : R) +
        (Pi.single 1 1 : Fin 2 → R) ⊗ₜ[R] (x 1 : R) := by
    simp only [v, Fin.sum_univ_two, TensorProduct.add_tmul, map_add]
    rfl
  have hs : ∀ (i : Fin 2) (c : R), (Pi.single i 1 : Fin 2 → R) ⊗ₜ[R] c =
      (c • (Pi.single i 1 : Fin 2 → R)) ⊗ₜ[R] (1 : R) := fun i c => by
    rw [TensorProduct.smul_tmul, smul_eq_mul, mul_one]
  rw [h₂, ModuleCat.hom_comp, LinearMap.comp_apply, h₁, ← TensorProduct.smul_tmul', map_smul, hv,
    hs, hs, ← TensorProduct.add_tmul, TensorProduct.smul_tmul']
  congr 2
  funext i
  fin_cases i <;>
    simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Pi.add_apply, Pi.smul_apply, ne_eq,
      Pi.single_eq_same, Pi.single_eq_of_ne, Fin.zero_eq_one_iff, Fin.one_eq_zero_iff,
      Nat.reduceAdd, OfNat.ofNat_ne_one, not_false_eq_true, smul_eq_mul, mul_one, mul_zero,
      add_zero, zero_add]

/-- Degenerate: for the identity functor of `Type`, the point satisfies the condition.
Catalogue: ht-def-dold-puppe-s-term-for-a-finite-object-compatible-with-a-mono. -/
theorem isStrongAtFinite_id_punit : IsStrongAtFinite (𝟭 Type) (PUnit.{1} : Type) :=
  ⟨isFinite_punit, fun Y => (inferInstance : IsIso (𝟙 ((PUnit.{1} : Type) ⊗ Y)))⟩

/-- Non-instance: for the identity functor, `Bool` fails the condition although every `φ` is
an identity: finiteness is part of it.
Catalogue: ht-def-dold-puppe-s-term-for-a-finite-object-compatible-with-a-mono. -/
theorem not_isStrongAtFinite_id_bool : ¬ IsStrongAtFinite (𝟭 Type) (Bool : Type) :=
  fun h => not_isFinite_bool h.isFinite

/-- Non-instance: for the lax monoidal functor `boolConst` (the monoid `(Bool, ∧, true)`), the
finite object `∗` fails the condition, since `φ : Bool × Bool → Bool` is not injective.
Catalogue: ht-def-dold-puppe-s-term-for-a-finite-object-compatible-with-a-mono. -/
theorem not_isStrongAtFinite_boolConst : ¬ IsStrongAtFinite boolConst (PUnit.{1} : Type) := by
  intro h
  have := ((isIso_iff_bijective _).1 (h.isIso_μ PUnit.{1})).1
    (a₁ := ((true, false) : Bool × Bool)) (a₂ := ((false, false) : Bool × Bool)) rfl
  exact Bool.noConfusion (congrArg (fun p : Bool × Bool => p.1) this)

/-- Degenerate: extension of scalars `S ⊗_R - : ModuleCat R ⥤ ModuleCat S` along a ring map
`f : R →+* S` (strong monoidal) satisfies the condition at the unit `R`: the unit is finite in
every closed symmetric monoidal category and a strong `Φ` has every `φ` invertible.
Catalogue: ht-def-dold-puppe-s-term-for-a-finite-object-compatible-with-a-mono. -/
theorem isStrongAtFinite_extendScalars_unit {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) : IsStrongAtFinite (ModuleCat.extendScalars f) (𝟙_ (ModuleCat.{0} R)) :=
  ⟨isFinite_unit_moduleCat, fun _ => inferInstance⟩

/-- Model: restriction of scalars `ModuleCat (R ⧸ I) ⥤ ModuleCat R` along `R → R ⧸ I`, lax
monoidal and not strong (its unit map `R → R ⧸ I` is not invertible for `I ≠ ⊥`), satisfies the
condition at the finite free module `(R ⧸ I)²` (not the unit unless `I = ⊤`): every
`φ : M ⊗_R N → M ⊗_{R ⧸ I} N` is invertible because `R → R ⧸ I` is surjective. The family;
its concrete member is `isStrongAtFinite_restrictScalars_zmod_two`.
Catalogue: ht-def-dold-puppe-s-term-for-a-finite-object-compatible-with-a-mono. -/
theorem isStrongAtFinite_restrictScalars_quotient {R : Type} [CommRing R] (I : Ideal R) :
    IsStrongAtFinite (ModuleCat.restrictScalars (Ideal.Quotient.mk I))
      (ModuleCat.of (R ⧸ I) (Fin 2 → R ⧸ I)) :=
  ⟨isFinite_pi_fin_two_moduleCat, isIso_μ_restrictScalars_quotient I _⟩

/-- Model: restriction of scalars `ModuleCat (ℤ ⧸ 2) ⥤ ModuleCat ℤ` along `ℤ → ℤ ⧸ (2)`, lax
monoidal and not strong (its unit map `ℤ → ℤ ⧸ (2)` is not invertible), satisfies the condition
at the finite free module `(ℤ ⧸ (2))²`, which is not the unit.
Catalogue: ht-def-dold-puppe-s-term-for-a-finite-object-compatible-with-a-mono. -/
theorem isStrongAtFinite_restrictScalars_zmod_two :
    IsStrongAtFinite (ModuleCat.restrictScalars (Ideal.Quotient.mk (Ideal.span {(2 : ℤ)})))
      (ModuleCat.of (ℤ ⧸ Ideal.span {(2 : ℤ)}) (Fin 2 → ℤ ⧸ Ideal.span {(2 : ℤ)})) :=
  isStrongAtFinite_restrictScalars_quotient _

end MonoidalClosed

end CategoryTheory
