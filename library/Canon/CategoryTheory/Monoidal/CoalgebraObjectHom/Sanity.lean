/-
Tests for homomorphisms of coalgebra objects.
-/
import Canon.CategoryTheory.Monoidal.CoalgebraObjectHom
import Mathlib.Algebra.Category.CoalgCat.ComonEquivalence

/-!
# Tests for homomorphisms of coalgebra objects

* A morphism is a homomorphism of coalgebra objects exactly when it commutes with the
  comultiplications and with the counits; identities, composites and inverses are homomorphisms.
* In the category of modules over a commutative ring a linear map between coalgebras is a
  homomorphism of coalgebra objects exactly when it is a homomorphism of coalgebras.
* Over `ℚ`, with the coalgebras `ℚ` and `ℚ × ℚ`: the inclusion of the first axis is a
  homomorphism; the first projection commutes with the comultiplications but not with the counits;
  the map `x ↦ (x / 2, x / 2)` commutes with the counits but not with the comultiplications; the
  zero map of `ℚ` is not a homomorphism.
-/

namespace CategoryTheory.CoalgebraObjectHomSanity

open MonoidalCategory ComonObj

universe v u

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A A' A'' : C}
  [ComonObj A] [ComonObj A'] [ComonObj A'']

/-- The two conditions of the definition: compatibility with the comultiplications and with the
counits. -/
theorem isCoalgebraObjectHom_iff (f : A ⟶ A') :
    IsCoalgebraObjectHom f ↔ f ≫ Δ[A'] = Δ[A] ≫ (f ⊗ₘ f) ∧ f ≫ ε[A'] = ε[A] :=
  ⟨fun _ => ⟨IsComonHom.hom_comul f, IsComonHom.hom_counit f⟩, fun h => ⟨h.2, h.1⟩⟩

/-- The identity is a homomorphism of coalgebra objects. -/
theorem isCoalgebraObjectHom_id : IsCoalgebraObjectHom (𝟙 A) :=
  inferInstance

/-- A composite of homomorphisms of coalgebra objects is one. -/
theorem isCoalgebraObjectHom_comp (f : A ⟶ A') (g : A' ⟶ A'') (hf : IsCoalgebraObjectHom f)
    (hg : IsCoalgebraObjectHom g) : IsCoalgebraObjectHom (f ≫ g) :=
  inferInstance

/-- The inverse of an invertible homomorphism of coalgebra objects is one. -/
theorem isCoalgebraObjectHom_inv (e : A ≅ A') (h : IsCoalgebraObjectHom e.hom) :
    IsCoalgebraObjectHom e.inv :=
  inferInstance

end General

section Modules

variable {R : Type u} [CommRing R] (X Y : CoalgCat.{u} R)

/-- In the category of modules, a linear map between two coalgebras is a homomorphism of coalgebra
objects exactly when it commutes with the comultiplications and the counits of the coalgebras. -/
theorem isCoalgebraObjectHom_ofHom_iff (f : X →ₗ[R] Y) :
    IsCoalgebraObjectHom (ModuleCat.ofHom f : ModuleCat.of R X ⟶ ModuleCat.of R Y) ↔
      Coalgebra.comul ∘ₗ f = TensorProduct.map f f ∘ₗ Coalgebra.comul ∧
        Coalgebra.counit ∘ₗ f = Coalgebra.counit := by
  rw [isCoalgebraObjectHom_iff]
  exact and_congr ModuleCat.hom_ext_iff ModuleCat.hom_ext_iff

/-- A homomorphism of coalgebras is a homomorphism of coalgebra objects of the category of
modules. -/
theorem isCoalgebraObjectHom_ofHom_coalgHom (f : X →ₗc[R] Y) :
    IsCoalgebraObjectHom (ModuleCat.ofHom f.toLinearMap : ModuleCat.of R X ⟶ ModuleCat.of R Y) :=
  (isCoalgebraObjectHom_ofHom_iff X Y f.toLinearMap).2 ⟨f.map_comp_comul.symm, f.counit_comp⟩

end Modules

section Rational

/-- The coalgebra `ℚ`, with `Δ 1 = 1 ⊗ 1` and `ε = id`. -/
def line : CoalgCat.{0} ℚ := CoalgCat.of ℚ ℚ

/-- The coalgebra `ℚ × ℚ`, the sum of two copies of the line: its two axes are spanned by
grouplike elements, and `ε (a, b) = a + b`. -/
def plane : CoalgCat.{0} ℚ := CoalgCat.of ℚ (ℚ × ℚ)

/-- The inclusion of the first axis is a homomorphism of coalgebra objects. -/
theorem isCoalgebraObjectHom_inl :
    IsCoalgebraObjectHom
      (ModuleCat.ofHom (LinearMap.inl ℚ ℚ ℚ) : ModuleCat.of ℚ line ⟶ ModuleCat.of ℚ plane) :=
  (isCoalgebraObjectHom_ofHom_iff line plane _).2
    ⟨Prod.comul_comp_inl ℚ ℚ ℚ, Prod.counit_comp_inl ℚ ℚ ℚ⟩

/-- The first projection commutes with the comultiplications. -/
theorem fst_comp_comul :
    (ModuleCat.ofHom (LinearMap.fst ℚ ℚ ℚ) : ModuleCat.of ℚ plane ⟶ ModuleCat.of ℚ line) ≫
        Δ[ModuleCat.of ℚ line] =
      Δ[ModuleCat.of ℚ plane] ≫ (ModuleCat.ofHom (LinearMap.fst ℚ ℚ ℚ) ⊗ₘ
        ModuleCat.ofHom (LinearMap.fst ℚ ℚ ℚ)) :=
  ModuleCat.hom_ext (Prod.comul_comp_fst ℚ ℚ ℚ)

/-- The first projection is not a homomorphism of coalgebra objects: it does not commute with the
counits, since `ε (0, 1) = 1`. -/
theorem not_isCoalgebraObjectHom_fst :
    ¬ IsCoalgebraObjectHom
      (ModuleCat.ofHom (LinearMap.fst ℚ ℚ ℚ) : ModuleCat.of ℚ plane ⟶ ModuleCat.of ℚ line) := by
  intro h
  have h2 := ((isCoalgebraObjectHom_ofHom_iff plane line _).1 h).2
  have h3 : Coalgebra.counit (R := ℚ) (((0, 1) : ℚ × ℚ).1) =
      Coalgebra.counit (R := ℚ) ((0, 1) : ℚ × ℚ) := LinearMap.congr_fun h2 ((0, 1) : ℚ × ℚ)
  rw [Prod.counit_apply, CommSemiring.counit_apply, CommSemiring.counit_apply] at h3
  norm_num at h3

/-- The map `x ↦ (x / 2, x / 2)`. -/
def halfDiagonal : ℚ →ₗ[ℚ] ℚ × ℚ := (1 / 2 : ℚ) • (LinearMap.inl ℚ ℚ ℚ + LinearMap.inr ℚ ℚ ℚ)

/-- The map `x ↦ (x / 2, x / 2)` commutes with the counits. -/
theorem halfDiagonal_comp_counit :
    (ModuleCat.ofHom halfDiagonal : ModuleCat.of ℚ line ⟶ ModuleCat.of ℚ plane) ≫
        ε[ModuleCat.of ℚ plane] = ε[ModuleCat.of ℚ line] := by
  refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
  change Coalgebra.counit (R := ℚ) (halfDiagonal 1) = Coalgebra.counit (R := ℚ) (1 : ℚ)
  rw [Prod.counit_apply, CommSemiring.counit_apply, CommSemiring.counit_apply,
    CommSemiring.counit_apply]
  simp [halfDiagonal]
  norm_num

/-- The map `x ↦ (x / 2, x / 2)` is not a homomorphism of coalgebra objects: it does not commute
with the comultiplications. -/
theorem not_isCoalgebraObjectHom_halfDiagonal :
    ¬ IsCoalgebraObjectHom
      (ModuleCat.ofHom halfDiagonal : ModuleCat.of ℚ line ⟶ ModuleCat.of ℚ plane) := by
  intro h
  have h2 := ((isCoalgebraObjectHom_ofHom_iff line plane _).1 h).1
  have h3 : LinearMap.mul' ℚ ℚ (TensorProduct.map (LinearMap.fst ℚ ℚ ℚ) (LinearMap.snd ℚ ℚ ℚ)
        (Coalgebra.comul (R := ℚ) (halfDiagonal 1))) =
      LinearMap.mul' ℚ ℚ (TensorProduct.map (LinearMap.fst ℚ ℚ ℚ) (LinearMap.snd ℚ ℚ ℚ)
        (TensorProduct.map halfDiagonal halfDiagonal (Coalgebra.comul (R := ℚ) (1 : ℚ)))) :=
    congrArg (LinearMap.mul' ℚ ℚ ∘ₗ TensorProduct.map (LinearMap.fst ℚ ℚ ℚ)
      (LinearMap.snd ℚ ℚ ℚ)) (LinearMap.congr_fun h2 (1 : ℚ))
  simp [halfDiagonal, Prod.comul_apply, CommSemiring.comul_apply] at h3

/-- The zero map of the line is not a homomorphism of coalgebra objects. -/
theorem not_isCoalgebraObjectHom_zero :
    ¬ IsCoalgebraObjectHom
      (ModuleCat.ofHom (0 : ℚ →ₗ[ℚ] ℚ) : ModuleCat.of ℚ line ⟶ ModuleCat.of ℚ line) := by
  intro h
  have h2 := ((isCoalgebraObjectHom_ofHom_iff line line _).1 h).2
  have h3 : Coalgebra.counit (R := ℚ) (0 : ℚ) = Coalgebra.counit (R := ℚ) (1 : ℚ) :=
    LinearMap.congr_fun h2 (1 : ℚ)
  rw [CommSemiring.counit_apply, CommSemiring.counit_apply] at h3
  exact zero_ne_one h3

end Rational

end CategoryTheory.CoalgebraObjectHomSanity
