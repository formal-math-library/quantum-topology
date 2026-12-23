/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/CategoryTheory/Monoidal/Functor.lean
  Copyright (c) 2018 Michael Jendrusch. Authors: Michael Jendrusch, Kim Morrison, Bhavik Mehta
-/
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Functor.FullyFaithful
import Mathlib.CategoryTheory.FiberedCategory.Fibered
import Mathlib.CategoryTheory.Groupoid
import Mathlib.CategoryTheory.Idempotents.Karoubi
import Mathlib.CategoryTheory.Monoidal.Comon_
import Mathlib.CategoryTheory.Monoidal.CommMon_
import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
import Mathlib.CategoryTheory.Monoidal.Internal.Types.Basic
import Mathlib.GroupTheory.Perm.Basic

namespace Aliases.CategoryC

open CategoryTheory MonoidalCategory

universe v₁ v₂ u₁ u₂

section Monoidal

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
variable {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]

/-- A monoidal structure on `F` in Mathlib is the same as the source's triple `(ψ, ψ2, ψ0)`:
a natural isomorphism `ψ2`, an isomorphism `ψ0`, the associativity hexagon and two unit squares.
Concretely, `F.Monoidal` is nonempty exactly when there are an isomorphism
`ψ0 : 𝟙_ D ≅ F.obj (𝟙_ C)` and isomorphisms `ψ2 X Y : F.obj X ⊗ F.obj Y ≅ F.obj (X ⊗ Y)`,
natural in each variable, satisfying these coherence conditions.
Catalogue: qt-def-monoidal-functor. -/
theorem nonempty_monoidal_iff (F : C ⥤ D) :
    Nonempty F.Monoidal ↔
      ∃ (ψ0 : 𝟙_ D ≅ F.obj (𝟙_ C)) (ψ2 : ∀ X Y : C, F.obj X ⊗ F.obj Y ≅ F.obj (X ⊗ Y)),
        (∀ {X Y : C} (f : X ⟶ Y) (X' : C),
          F.map f ▷ F.obj X' ≫ (ψ2 Y X').hom = (ψ2 X X').hom ≫ F.map (f ▷ X')) ∧
        (∀ {X Y : C} (X' : C) (f : X ⟶ Y),
          F.obj X' ◁ F.map f ≫ (ψ2 X' Y).hom = (ψ2 X' X).hom ≫ F.map (X' ◁ f)) ∧
        (∀ X Y Z : C,
          (ψ2 X Y).hom ▷ F.obj Z ≫ (ψ2 (X ⊗ Y) Z).hom ≫ F.map (α_ X Y Z).hom =
            (α_ (F.obj X) (F.obj Y) (F.obj Z)).hom ≫ F.obj X ◁ (ψ2 Y Z).hom ≫
              (ψ2 X (Y ⊗ Z)).hom) ∧
        (∀ X : C, (λ_ (F.obj X)).hom =
          ψ0.hom ▷ F.obj X ≫ (ψ2 (𝟙_ C) X).hom ≫ F.map (λ_ X).hom) ∧
        (∀ X : C, (ρ_ (F.obj X)).hom =
          F.obj X ◁ ψ0.hom ≫ (ψ2 X (𝟙_ C)).hom ≫ F.map (ρ_ X).hom) := by
  constructor
  · rintro ⟨M⟩
    exact ⟨Functor.Monoidal.εIso F, Functor.Monoidal.μIso F,
      fun f X' => Functor.LaxMonoidal.μ_natural_left F f X',
      fun X' f => Functor.LaxMonoidal.μ_natural_right F X' f,
      fun X Y Z => Functor.LaxMonoidal.associativity F X Y Z,
      fun X => Functor.LaxMonoidal.left_unitality F X,
      fun X => Functor.LaxMonoidal.right_unitality F X⟩
  · rintro ⟨ψ0, ψ2, h1, h2, h3, h4, h5⟩
    exact ⟨(Functor.CoreMonoidal.mk (F := F) ψ0 ψ2 @h1 @h2 h3 h4 h5).toMonoidal⟩

/-- For a strict monoidal functor (`F (X ⊗ Y) = F X ⊗ F Y` with `μ` the identity), a Mathlib
braided structure over its monoidal structure exists exactly when `F` carries each symmetry
`τ_{X,Y}` to `τ'_{XF,YF}`; Mathlib's `Functor.Braided` widens this to strong monoidal functors.
The condition is stated by transporting along the equalities `F.obj X ⊗ F.obj Y = F.obj (X ⊗ Y)`
with `eqToHom`.
Catalogue: qt-def-symmetric-monoidal-functor-3. -/
theorem exists_braided_iff_of_strict [SymmetricCategory C] [SymmetricCategory D] (F : C ⥤ D)
    [M : F.Monoidal] (h : ∀ X Y : C, F.obj X ⊗ F.obj Y = F.obj (X ⊗ Y))
    (hμ : ∀ X Y : C, Functor.LaxMonoidal.μ F X Y = eqToHom (h X Y)) :
    (∃ B : F.Braided, B.toMonoidal = M) ↔
      ∀ X Y : C, F.map (β_ X Y).hom =
        eqToHom (h X Y).symm ≫ (β_ (F.obj X) (F.obj Y)).hom ≫ eqToHom (h Y X) := by
  constructor
  · rintro ⟨B, rfl⟩ X Y
    have hB := B.braided X Y
    rw [hμ, hμ] at hB
    rw [← hB]
    simp
  · intro hF
    refine ⟨{ M with braided := fun X Y => ?_ }, rfl⟩
    rw [hμ, hμ, hF]
    simp

end Monoidal

section FullyFaithful

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]

/-- `Functor.Full` with `Functor.Faithful`, and `Functor.FullyFaithful`, both say that every
map on hom-sets induced by `F` is bijective.
Catalogue: nt-def-fully-faithful-functor. -/
theorem fullyFaithful_iff_bijective (F : A ⥤ B) :
    ((F.Full ∧ F.Faithful) ↔
        ∀ a a' : A, Function.Bijective (F.map : (a ⟶ a') → (F.obj a ⟶ F.obj a'))) ∧
      (Nonempty F.FullyFaithful ↔
        ∀ a a' : A, Function.Bijective (F.map : (a ⟶ a') → (F.obj a ⟶ F.obj a'))) := by
  refine ⟨⟨fun ⟨_, _⟩ a a' => ⟨F.map_injective, F.map_surjective⟩, fun h =>
    ⟨⟨fun {a a'} => (h a a').2⟩, ⟨fun {a a'} _ _ e => (h a a').1 e⟩⟩⟩,
    Functor.FullyFaithful.nonempty_iff_map_bijective F⟩

end FullyFaithful

section Fibered

variable {𝒮 : Type u₁} {𝒳 : Type u₂} [Category.{v₁} 𝒮] [Category.{v₂} 𝒳]

lemma isHomLift_iff_eq (p : 𝒳 ⥤ 𝒮) {a b : 𝒳} (f : p.obj a ⟶ p.obj b) (φ : a ⟶ b) :
    p.IsHomLift f φ ↔ f = p.map φ :=
  ⟨fun _ => IsHomLift.eq_of_isHomLift p f φ, fun h => h ▸ IsHomLift.map p φ⟩

/-- Mathlib's strongly cartesian arrow over its own image is the source's cartesian arrow:
every `ψ : ζ → η` with a factorisation `pφ ∘ h = pψ` lifts uniquely through `φ` over `h`,
i.e. there is a unique `θ : ζ ⟶ ξ` with `p.map θ = h` and `θ ≫ φ = ψ`.
Catalogue: qt-def-cartesian-morphism-in-a-category-over-a-base. -/
theorem isStronglyCartesian_iff (p : 𝒳 ⥤ 𝒮) {ξ η : 𝒳} (φ : ξ ⟶ η) :
    p.IsStronglyCartesian (p.map φ) φ ↔
      ∀ {ζ : 𝒳} (ψ : ζ ⟶ η) (h : p.obj ζ ⟶ p.obj ξ), h ≫ p.map φ = p.map ψ →
        ∃! θ : ζ ⟶ ξ, p.map θ = h ∧ θ ≫ φ = ψ := by
  constructor
  · intro hφ ζ ψ h hh
    have : p.IsHomLift (h ≫ p.map φ) ψ := hh ▸ IsHomLift.map p ψ
    obtain ⟨θ, ⟨h1, h2⟩, h3⟩ := hφ.universal_property' h ψ
    refine ⟨θ, ⟨((isHomLift_iff_eq p h θ).1 h1).symm, h2⟩, fun θ' ⟨e1, e2⟩ => h3 θ' ⟨?_, e2⟩⟩
    exact (isHomLift_iff_eq p h θ').2 e1.symm
  · intro H
    refine ⟨fun {ζ} g ψ hψ => ?_⟩
    obtain ⟨θ, ⟨h1, h2⟩, h3⟩ := H ψ g (IsHomLift.eq_of_isHomLift p _ ψ)
    refine ⟨θ, ⟨(isHomLift_iff_eq p g θ).2 h1.symm, h2⟩, fun θ' ⟨e1, e2⟩ => h3 θ' ⟨?_, e2⟩⟩
    exact ((isHomLift_iff_eq p g θ').1 e1).symm

/-- Mathlib's `Functor.IsFibered` holds exactly when every arrow of the base with target under
an object has a (strongly) cartesian lift ending at that object.
Catalogue: qt-def-fibered-category. -/
theorem isFibered_iff (p : 𝒳 ⥤ 𝒮) :
    p.IsFibered ↔ ∀ {U V : 𝒮} (f : U ⟶ V) (η : 𝒳), p.obj η = V →
      ∃ (ξ : 𝒳) (φ : ξ ⟶ η), p.IsStronglyCartesian f φ := by
  constructor
  · intro _ U V f η hη
    obtain ⟨ξ, φ, _⟩ := IsPreFibered.exists_isCartesian p hη f
    exact ⟨ξ, φ, inferInstance⟩
  · intro h
    exact Functor.IsFibered.of_exists_isStronglyCartesian fun a _ f => h f a rfl

end Fibered

section Groupoid

/-- A category structure extends to a Mathlib `Groupoid` exactly when all its morphisms are
isomorphisms.
Catalogue: ht-def-groupoid. -/
theorem exists_groupoid_iff (C : Type u₁) [inst : Category.{v₁} C] :
    (∃ G : Groupoid.{v₁} C, G.toCategory = inst) ↔ ∀ {X Y : C} (f : X ⟶ Y), IsIso f := by
  constructor
  · rintro ⟨G, rfl⟩ X Y f
    infer_instance
  · intro h
    exact ⟨Groupoid.ofIsIso h, rfl⟩

/-- The poset `0 < 1` as a category is not a Mathlib `Groupoid`: the arrow `0 ⟶ 1` is not
invertible.
Catalogue: ht-def-groupoid. -/
theorem exists_groupoid_iff_value :
    ¬ ∃ G : Groupoid.{0} (Fin 2), G.toCategory = Preorder.smallCategory (Fin 2) := by
  intro h
  have h01 : (0 : Fin 2) ≤ 1 := by decide
  have := (exists_groupoid_iff (Fin 2)).1 h (homOfLE h01)
  have h10 : (1 : Fin 2) ≤ 0 := leOfHom (inv (homOfLE h01))
  exact absurd h10 (by decide)

end Groupoid

section Karoubi

variable {C : Type u₁} [Category.{v₁} C]

open Idempotents

/-- The objects of Mathlib's `Karoubi C` are the pairs `(b, e)` with `e` idempotent, and its
morphisms `(b, e) → (b', e')` are the arrows `f : b → b'` with `e' ∘ f = f = f ∘ e`, composed
as in `C`, with identity `e`.
The statement checks this against the source's definition of the Karoubi envelope. An endomorphism
`e : b ⟶ b` underlies an object of `Karoubi C` iff
`e ≫ e = e`. An arrow `f : P.X ⟶ Q.X` underlies a morphism `P ⟶ Q` iff `f ≫ Q.p = f` and
`P.p ≫ f = f`. Composition is computed in `C`, and the identity of `P` has underlying arrow `P.p`.
Catalogue: qt-def-karoubi-envelope-2. -/
theorem karoubi_iff {P Q R : Karoubi C} (f : P.X ⟶ Q.X) :
    (∀ (b : C) (e : b ⟶ b),
      (∃ B : Karoubi C, (⟨B.X, B.p⟩ : Σ X : C, X ⟶ X) = ⟨b, e⟩) ↔ e ≫ e = e) ∧
    ((∃ g : P ⟶ Q, g.f = f) ↔ f ≫ Q.p = f ∧ P.p ≫ f = f) ∧
      (∀ (g : P ⟶ Q) (h : Q ⟶ R), (g ≫ h).f = g.f ≫ h.f) ∧ (𝟙 P : P ⟶ P).f = P.p := by
  refine ⟨fun b e => ⟨?_, fun h => ⟨⟨b, e, h⟩, rfl⟩⟩,
    ⟨?_, fun ⟨h1, h2⟩ => ⟨⟨f, by rw [h1, h2]⟩, rfl⟩⟩, fun _ _ => rfl, rfl⟩
  · rintro ⟨B, h⟩
    cases h
    exact B.idem
  · rintro ⟨g, rfl⟩
    exact ⟨Karoubi.comp_p g, Karoubi.p_comp g⟩

/-- Mathlib's `toKaroubi` sends `b` to the object `(b, 1_b)` of `Karoubi C` and `f` to `f`, and
is fully faithful. -/
theorem toKaroubi_obj_map (b b' : C) :
    ((toKaroubi C).obj b).X = b ∧ ((toKaroubi C).obj b).p = 𝟙 b ∧
      (∀ f : b ⟶ b', ((toKaroubi C).map f).f = f) ∧
      Function.Bijective ((toKaroubi C).map : (b ⟶ b') → _) :=
  ⟨rfl, rfl, fun _ => rfl, (toKaroubi C).map_injective, (toKaroubi C).map_surjective⟩

end Karoubi

section Comonoid

open Opposite MonObj ComonObj

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]

/-- A monoid `(A, μ, η)` in `C` gives the comonoid `(op A, μ.op, η.op)` in `Cᵒᵖ`. -/
lemma exists_comonObj_op (A : Mon C) :
    ∃ _ : ComonObj (op A.X), Δ[op A.X] = μ[A.X].op ∧ ε[op A.X] = η[A.X].op :=
  ⟨{ counit := η[A.X].op
     comul := μ[A.X].op
     counit_comul := Quiver.Hom.unop_inj (by simp)
     comul_counit := Quiver.Hom.unop_inj (by simp)
     comul_assoc := Quiver.Hom.unop_inj (by simp) }, rfl, rfl⟩

/-- For comonoids `(op A, μ.op, η.op)`, `(op B, μ.op, η.op)` in `Cᵒᵖ`, the arrow `g.op` is a
comonoid homomorphism iff `g : B → A` is a monoid homomorphism. -/
lemma isComonHom_op_iff (A B : Mon C) [ComonObj (op A.X)] [ComonObj (op B.X)]
    (hA : Δ[op A.X] = μ[A.X].op) (hA' : ε[op A.X] = η[A.X].op)
    (hB : Δ[op B.X] = μ[B.X].op) (hB' : ε[op B.X] = η[B.X].op) (g : B.X ⟶ A.X) :
    IsComonHom g.op ↔ η[B.X] ≫ g = η[A.X] ∧ μ[B.X] ≫ g = (g ⊗ₘ g) ≫ μ[A.X] := by
  constructor
  · intro h
    have h1 := congrArg Quiver.Hom.unop (IsComonHom.hom_counit g.op)
    have h2 := congrArg Quiver.Hom.unop (IsComonHom.hom_comul g.op)
    rw [hA', hB'] at h1
    rw [hA, hB] at h2
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by rw [hA', hB']; exact congrArg Quiver.Hom.op h1,
      by rw [hA, hB]; exact congrArg Quiver.Hom.op h2⟩

/-- An arrow of comonoids that is no `IsComonHom` underlies no `Comon.Hom`. -/
lemma not_exists_comon_hom {M N : Comon C} {g : M.X ⟶ N.X} (hg : ¬ IsComonHom g) :
    ¬ ∃ f : M ⟶ N, f.hom = g := by
  rintro ⟨f, rfl⟩
  exact hg f.isComonHom_hom

/-- Mathlib's `IsComonHom` and `Comon.Hom` need both of the source's clauses: in `Typeᵒᵖ`, with
`(ℕ, ·, 1)` read as the comonoid `(op ℕ, μ.op, η.op)`, the arrow dual to
`n ↦ if n = 2 then 3 else n` preserves the counit but not the comultiplication, the arrow dual to
`n ↦ 0` preserves the comultiplication (`0 = 0 · 0`) but not the counit (`1 ↦ 0`), and neither
is a comonoid homomorphism, while the arrow dual to `n ↦ n ^ 2` preserves both and is one.
This is checked against the usual definition of a homomorphism of comonoid objects, which asks
for compatibility with both the comultiplication and the counit.
Catalogue: qt-def-homomorphism-of-comonoid-objects. -/
theorem isComonHom_value :
    let N := MonTypeEquivalenceMon.inverse.obj (MonCat.of ℕ);
    let g : N.X ⟶ N.X := TypeCat.ofHom fun n : ℕ => (if n = 2 then 3 else n : ℕ);
    let z : N.X ⟶ N.X := TypeCat.ofHom fun _ : ℕ => (0 : ℕ);
    let q : N.X ⟶ N.X := TypeCat.ofHom fun n : ℕ => (n ^ 2 : ℕ);
    ∃ _ : ComonObj (op N.X), Δ[op N.X] = μ[N.X].op ∧ ε[op N.X] = η[N.X].op ∧
      (g.op ≫ ε = ε ∧ ¬ IsComonHom g.op ∧ ¬ ∃ f : Comon.Hom ⟨op N.X⟩ ⟨op N.X⟩, f.hom = g.op) ∧
      (z.op ≫ Δ = Δ ≫ (z.op ⊗ₘ z.op) ∧ ¬ IsComonHom z.op ∧
        ¬ ∃ f : Comon.Hom ⟨op N.X⟩ ⟨op N.X⟩, f.hom = z.op) ∧
      (q.op ≫ ε = ε ∧ q.op ≫ Δ = Δ ≫ (q.op ⊗ₘ q.op) ∧ IsComonHom q.op ∧
        ∃ f : Comon.Hom ⟨op N.X⟩ ⟨op N.X⟩, f.hom = q.op) := by
  intro N g z q
  obtain ⟨c, h1, h2⟩ := exists_comonObj_op N
  have hg : ¬ IsComonHom g.op := by
    rw [isComonHom_op_iff N N h1 h2 h1 h2]
    rintro ⟨-, h⟩
    have h4 := types_congr_hom h ((2 : ℕ), (2 : ℕ))
    have h5 : (4 : ℕ) = 9 := h4
    exact absurd h5 (by decide)
  have hz : ¬ IsComonHom z.op := by
    rw [isComonHom_op_iff N N h1 h2 h1 h2]
    rintro ⟨h, -⟩
    have h4 := types_congr_hom h PUnit.unit
    have h5 : (0 : ℕ) = 1 := h4
    exact absurd h5 (by decide)
  have hq : IsComonHom q.op := by
    rw [isComonHom_op_iff N N h1 h2 h1 h2]
    constructor
    · ext x
      rfl
    · ext ⟨a, b⟩
      exact mul_pow (M := ℕ) a b 2
  refine ⟨c, h1, h2, ⟨?_, hg, not_exists_comon_hom hg⟩, ⟨?_, hz, not_exists_comon_hom hz⟩,
    ⟨hq.hom_counit, hq.hom_comul, hq, ⟨⟨q.op⟩, rfl⟩⟩⟩
  · rw [h2]
    apply Quiver.Hom.unop_inj
    ext x
    rfl
  · rw [h1]
    apply Quiver.Hom.unop_inj
    ext ⟨a, b⟩
    rfl

/-- In `Cᵒᵖ`, the comonoid `(op A, μ.op, η.op)` is cocommutative iff `A` is commutative. -/
lemma isCommComonObj_op_iff [BraidedCategory C] (A : Mon C) [ComonObj (op A.X)]
    (hA : Δ[op A.X] = μ[A.X].op) :
    Nonempty (IsCommComonObj (op A.X)) ↔ (β_ A.X A.X).hom ≫ μ[A.X] = μ[A.X] := by
  constructor
  · rintro ⟨h⟩
    have h1 := congrArg Quiver.Hom.unop h.comul_comm
    rw [hA] at h1
    exact h1
  · intro h
    exact ⟨⟨by rw [hA]; exact congrArg Quiver.Hom.op h⟩⟩

/-- In `Type`, a monoid object is commutative iff its multiplication is, pointwise. -/
lemma braiding_mul_iff_type (A : Mon (Type u₁)) :
    (β_ A.X A.X).hom ≫ μ[A.X] = μ[A.X] ↔ ∀ a b : A.X, μ[A.X] (a, b) = μ[A.X] (b, a) := by
  constructor
  · intro h a b
    exact types_congr_hom h (b, a)
  · intro h
    ext ⟨a, b⟩
    exact h b a

/-- Mathlib's `IsCommComonObj` separates cocommutative comonoids from comonoids: in `Typeᵒᵖ`
(braided by the opposite of the symmetry of `Type`), the comonoid `(op S₃, μ.op, η.op)` dual to
the group `Equiv.Perm (Fin 3)` is not cocommutative, and the one dual to `(ℕ, ·, 1)` is.
This is checked against the definition of a cocommutative comonoid object.
Catalogue: qt-def-cocommutative-comonoid-object. -/
theorem isCommComonObj_value :
    (let P := MonTypeEquivalenceMon.inverse.obj (MonCat.of (Equiv.Perm (Fin 3)));
      ∃ _ : ComonObj (op P.X), Δ[op P.X] = μ[P.X].op ∧ ε[op P.X] = η[P.X].op ∧
        IsEmpty (IsCommComonObj (op P.X))) ∧
    (let N := MonTypeEquivalenceMon.inverse.obj (MonCat.of ℕ);
      ∃ _ : ComonObj (op N.X), Δ[op N.X] = μ[N.X].op ∧ ε[op N.X] = η[N.X].op ∧
        Nonempty (IsCommComonObj (op N.X))) := by
  refine ⟨?_, ?_⟩
  · intro P
    obtain ⟨c, h1, h2⟩ := exists_comonObj_op P
    refine ⟨c, h1, h2, ⟨fun h => ?_⟩⟩
    have h3 := (braiding_mul_iff_type P).1 ((isCommComonObj_op_iff P h1).1 ⟨h⟩)
      (Equiv.swap (0 : Fin 3) 1) (Equiv.swap (1 : Fin 3) 2)
    have h4 := congrArg (fun σ : Equiv.Perm (Fin 3) => σ 0) h3
    revert h4
    decide
  · intro N
    obtain ⟨c, h1, h2⟩ := exists_comonObj_op N
    refine ⟨c, h1, h2, (isCommComonObj_op_iff N h1).2 ((braiding_mul_iff_type N).2 ?_)⟩
    intro a b
    exact Nat.mul_comm a b

end Comonoid

section CommMonoid

open MonObj

/-- In `Type` (finite products, final object `PUnit`), a monoid object `(M, η, μ)` carries
Mathlib's `IsCommMonObj` iff `μ (a, b) = μ (b, a)` for all `a, b`; the group `Equiv.Perm (Fin 3)`
gives a `Mon` but no `CommMon`, and `(ℕ, ·, 1)` gives a `CommMon`.
Catalogue: ht-def-commutative-monoid-object. -/
theorem commMon_value :
    (∀ A : Mon (Type u₁),
      Nonempty (IsCommMonObj A.X) ↔ ∀ a b : A.X, μ[A.X] (a, b) = μ[A.X] (b, a)) ∧
    (let P := MonTypeEquivalenceMon.inverse.obj (MonCat.of (Equiv.Perm (Fin 3)));
      (∀ a b : Equiv.Perm (Fin 3), μ[P.X] (a, b) = a * b) ∧ IsEmpty (IsCommMonObj P.X) ∧
        ¬ ∃ B : CommMon (Type), B.toMon = P) ∧
    (let N := MonTypeEquivalenceMon.inverse.obj (MonCat.of ℕ);
      ∃ B : CommMon (Type), B.toMon = N) := by
  have key : ∀ A : Mon (Type u₁),
      Nonempty (IsCommMonObj A.X) ↔ ∀ a b : A.X, μ[A.X] (a, b) = μ[A.X] (b, a) := fun A =>
    ⟨fun ⟨h⟩ => (braiding_mul_iff_type A).1 h.mul_comm,
      fun h => ⟨⟨(braiding_mul_iff_type A).2 h⟩⟩⟩
  have notComm : IsEmpty (IsCommMonObj
      (MonTypeEquivalenceMon.inverse.obj (MonCat.of (Equiv.Perm (Fin 3)))).X) := by
    refine ⟨fun h => ?_⟩
    have h3 := (braiding_mul_iff_type
      (MonTypeEquivalenceMon.inverse.obj (MonCat.of (Equiv.Perm (Fin 3))))).1 h.mul_comm
      (Equiv.swap (0 : Fin 3) 1) (Equiv.swap (1 : Fin 3) 2)
    have h4 := congrArg (fun σ : Equiv.Perm (Fin 3) => σ 0) h3
    revert h4
    decide
  refine ⟨key, ⟨fun _ _ => rfl, notComm, ?_⟩, ?_⟩
  · rintro ⟨B, hB⟩
    have : ∀ A : Mon (Type), A = MonTypeEquivalenceMon.inverse.obj
        (MonCat.of (Equiv.Perm (Fin 3))) → IsCommMonObj A.X → False := by
      rintro A rfl h
      exact notComm.false h
    exact this B.toMon hB B.comm
  · intro N
    have : IsCommMonObj N.X := ⟨(braiding_mul_iff_type N).2 fun a b => Nat.mul_comm a b⟩
    exact ⟨{ X := N.X, comm := this }, rfl⟩

end CommMonoid

end Aliases.CategoryC
