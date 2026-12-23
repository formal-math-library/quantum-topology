import Canon.Algebra.Category.ModuleCat.Stable
import Mathlib.Algebra.Field.Opposite
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace

universe v u

open CategoryTheory

namespace IsQuasiFrobeniusRing

/-- The zero ring is quasi-Frobenius: every right module over it is zero, hence both projective and
injective. -/
theorem punit : IsQuasiFrobeniusRing PUnit.{u + 1} where
  projective_iff_injective M := by
    have : Subsingleton M := Module.subsingleton PUnit.{u + 1}ᵐᵒᵖ M
    exact ⟨fun _ => ⟨fun _ _ _ _ _ _ _ _ _ => ⟨0, fun _ => Subsingleton.elim _ _⟩⟩,
      fun _ => inferInstance⟩

/-- A division ring is quasi-Frobenius: every right vector space is free, hence projective, and
injective by Baer's criterion (the only right ideals are `0` and the ring). -/
theorem of_divisionRing (K : Type u) [DivisionRing K] : IsQuasiFrobeniusRing K where
  projective_iff_injective M := by
    refine ⟨fun _ => Module.Baer.injective fun I g => ?_, fun _ => inferInstance⟩
    rcases Ideal.eq_bot_or_top I with rfl | rfl
    · refine ⟨0, fun x hx => ?_⟩
      rw [Ideal.mem_bot] at hx
      subst hx
      rw [LinearMap.zero_apply]
      exact g.map_zero.symm
    · refine ⟨LinearMap.toSpanSingleton Kᵐᵒᵖ M (g ⟨1, Submodule.mem_top⟩), fun x hx => ?_⟩
      change x • g ⟨1, Submodule.mem_top⟩ = g ⟨x, hx⟩
      rw [← g.map_smul]
      congr 1
      ext
      simp

/-- `ℤᵐᵒᵖ` has no `2`-torsion. -/
theorem intOp_nsmul_two_cancel (z w : ℤᵐᵒᵖ) (h : (2 : ℕ) • z = (2 : ℕ) • w) : z = w := by
  have h' := congrArg (MulOpposite.opAddEquiv (α := ℤ)).symm h
  rw [map_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul] at h'
  exact (MulOpposite.opAddEquiv (α := ℤ)).symm.injective (by push_cast at h'; omega)

/-- `ℤ` is not quasi-Frobenius: the regular right module `ℤ_ℤ` is projective, but it is not
injective, since the identity of `ℤ` does not extend along multiplication by `2`. -/
theorem not_int : ¬ IsQuasiFrobeniusRing ℤ := by
  intro h
  have hP : Module.Projective ℤᵐᵒᵖ (ModuleCat.of ℤᵐᵒᵖ ℤᵐᵒᵖ) :=
    inferInstanceAs (Module.Projective ℤᵐᵒᵖ ℤᵐᵒᵖ)
  have hI : Module.Injective ℤᵐᵒᵖ ℤᵐᵒᵖ :=
    (h.projective_iff_injective (ModuleCat.of ℤᵐᵒᵖ ℤᵐᵒᵖ)).1 hP
  have hf : Function.Injective ((2 : ℕ) • LinearMap.id : ℤᵐᵒᵖ →ₗ[ℤᵐᵒᵖ] ℤᵐᵒᵖ) :=
    fun x y hxy => intOp_nsmul_two_cancel x y hxy
  obtain ⟨φ, hφ⟩ := hI.out _ hf (LinearMap.id : ℤᵐᵒᵖ →ₗ[ℤᵐᵒᵖ] ℤᵐᵒᵖ)
  have key : (2 : ℕ) • φ 1 = 1 := by
    rw [← map_nsmul]
    exact hφ 1
  have key' := congrArg (MulOpposite.opAddEquiv (α := ℤ)).symm key
  rw [map_nsmul, nsmul_eq_mul] at key'
  have h1 : (MulOpposite.opAddEquiv (α := ℤ)).symm 1 = 1 := rfl
  rw [h1] at key'
  push_cast at key'
  omega

end IsQuasiFrobeniusRing

namespace ModuleCat

/-- Stable homotopy is a congruence on `Mod-R`: an equivalence relation on each hom-set,
compatible with composition on both sides. -/
theorem stableHomRel_congruence (R : Type u) [Ring R] : Congruence (stableHomRel.{v} R) where
  equivalence :=
    { refl := fun _ =>
        ⟨ModuleCat.of Rᵐᵒᵖ PUnit.{v + 1}, inferInstanceAs (Module.Projective Rᵐᵒᵖ PUnit), 0, 0,
          by simp⟩
      symm := fun ⟨P, hP, a, b, h⟩ => ⟨P, hP, a, -b, by
        rw [Preadditive.comp_neg, ← h, neg_sub]⟩
      trans := fun {f g k} ⟨P, hP, a, b, h⟩ ⟨Q, hQ, c, d, h'⟩ =>
        ⟨ModuleCat.of Rᵐᵒᵖ (P × Q), inferInstanceAs (Module.Projective Rᵐᵒᵖ (P × Q)),
          ModuleCat.ofHom (a.hom.prod c.hom), ModuleCat.ofHom (b.hom.coprod d.hom), by
            rw [← sub_add_sub_cancel f g k, h, h']
            ext x
            simp⟩ }
  comp_left f := fun ⟨P, hP, a, b, h⟩ => ⟨P, hP, f ≫ a, b, by
    rw [← Preadditive.comp_sub, h, Category.assoc]⟩
  comp_right g := fun ⟨P, hP, a, b, h⟩ => ⟨P, hP, a, b ≫ g, by
    rw [← Preadditive.sub_comp, h, Category.assoc]⟩

/-- The regular right module `R_R` (projective) is a zero object of the stable module category. -/
theorem isZero_stable_regular (R : Type u) [Ring R] :
    Limits.IsZero ((StableModuleCat.quotient R).obj (ModuleCat.of Rᵐᵒᵖ Rᵐᵒᵖ)) := by
  have : (StableModuleCat.quotient R : ModuleCat.{u} Rᵐᵒᵖ ⥤ _).Full :=
    CategoryTheory.Quotient.full_functor _
  have key : ∀ {X Y : ModuleCat.{u} Rᵐᵒᵖ} (f g : X ⟶ Y) (a : X ⟶ ModuleCat.of Rᵐᵒᵖ Rᵐᵒᵖ)
      (b : ModuleCat.of Rᵐᵒᵖ Rᵐᵒᵖ ⟶ Y), f - g = a ≫ b →
      (StableModuleCat.quotient R).map f = (StableModuleCat.quotient R).map g :=
    fun f g a b h => CategoryTheory.Quotient.sound _ ⟨ModuleCat.of Rᵐᵒᵖ Rᵐᵒᵖ, inferInstanceAs (Module.Projective Rᵐᵒᵖ Rᵐᵒᵖ), a, b, h⟩
  refine ⟨fun Y => ⟨⟨⟨(StableModuleCat.quotient R).map 0⟩, fun f => ?_⟩⟩,
    fun Y => ⟨⟨⟨(StableModuleCat.quotient R).map 0⟩, fun f => ?_⟩⟩⟩
  · obtain ⟨f, rfl⟩ := (StableModuleCat.quotient R).map_surjective f
    exact key _ _ (𝟙 _) f (by simp)
  · obtain ⟨f, rfl⟩ := (StableModuleCat.quotient R).map_surjective f
    exact key _ _ f (𝟙 _) (by simp)

/-- `ℤ/2` as a right `ℤ`-module (helper for the non-instances below). -/
abbrev zmodTwo : ModuleCat.{0} ℤᵐᵒᵖ :=
  letI : Module ℤᵐᵒᵖ (ZMod 2) :=
    Module.compHom (ZMod 2) (RingEquiv.toOpposite ℤ).symm.toRingHom
  ModuleCat.of ℤᵐᵒᵖ (ZMod 2)

/-- Every map from `ℤ/2` to a projective right `ℤ`-module vanishes (projectives embed in
free modules, which have no `2`-torsion). -/
theorem zmodTwo_hom_projective_eq_zero (P : ModuleCat.{0} ℤᵐᵒᵖ) [Module.Projective ℤᵐᵒᵖ P]
    (a : zmodTwo ⟶ P) (x : zmodTwo) : a.hom x = 0 := by
  obtain ⟨s, hs⟩ := (Module.projective_def' (R := ℤᵐᵒᵖ) (P := P)).1 inferInstance
  have h2 : (2 : ℕ) • a.hom x = 0 := by
    rw [← map_nsmul]
    have : (2 : ℕ) • x = 0 := by
      have h : ∀ y : ZMod 2, (2 : ℕ) • y = 0 := fun y => by
        rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
      exact h x
    rw [this, map_zero]
  have h0 : s (a.hom x) = 0 := by
    have h2' : (2 : ℕ) • s (a.hom x) = 0 := by rw [← map_nsmul, h2, map_zero]
    ext i
    apply IsQuasiFrobeniusRing.intOp_nsmul_two_cancel
    have := congrArg (fun z => z i) h2'
    simpa using this
  have hs' := LinearMap.congr_fun hs (a.hom x)
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_apply] at hs'
  rw [← hs', h0, map_zero]

/-- The identity of `ℤ/2` does not factor through a projective right `ℤ`-module. -/
theorem zmodTwo_not_factor (P : ModuleCat.{0} ℤᵐᵒᵖ) [Module.Projective ℤᵐᵒᵖ P]
    (a : zmodTwo ⟶ P) (b : P ⟶ zmodTwo) (h : 𝟙 zmodTwo = a ≫ b) : False := by
  have := congrArg (fun φ => φ.hom (1 : ZMod 2)) h
  simp only [ModuleCat.hom_id, LinearMap.id_apply, ModuleCat.hom_comp, LinearMap.comp_apply,
    zmodTwo_hom_projective_eq_zero P a, map_zero] at this
  exact (by decide : (1 : ZMod 2) ≠ 0) this

/-- Over `ℤ`, the module `ℤ/2` is not a zero object of the stable module category: its identity
is not stably homotopic to zero. -/
theorem stable_id_zmodTwo_ne_zero :
    (StableModuleCat.quotient ℤ).map (𝟙 zmodTwo) ≠ (StableModuleCat.quotient ℤ).map 0 := by
  intro h
  have : Congruence (stableHomRel.{0} ℤ) := stableHomRel_congruence ℤ
  obtain ⟨P, hP, a, b, hab⟩ := (CategoryTheory.Quotient.functor_map_eq_iff _ _ _).1 h
  exact zmodTwo_not_factor P a b (by rw [← hab, sub_zero])

/-- The zero map from the regular right module `R_R` to the zero module is a stable equivalence
(although it is not an isomorphism when `R ≠ 0`). -/
theorem isStableEquivalence_regular_to_zero (R : Type u) [Ring R] :
    IsStableEquivalence (0 : ModuleCat.of Rᵐᵒᵖ Rᵐᵒᵖ ⟶ ModuleCat.of Rᵐᵒᵖ PUnit.{u + 1}) :=
  ⟨0, ⟨ModuleCat.of Rᵐᵒᵖ Rᵐᵒᵖ, inferInstanceAs (Module.Projective Rᵐᵒᵖ Rᵐᵒᵖ), -𝟙 _, 𝟙 _,
      by simp⟩,
    ⟨ModuleCat.of Rᵐᵒᵖ PUnit.{u + 1}, inferInstanceAs (Module.Projective Rᵐᵒᵖ PUnit), 0, 0,
      by ext⟩⟩

/-- Over `ℤ`, the zero map `ℤ/2 → 0` is not a stable equivalence. -/
theorem not_isStableEquivalence_zmodTwo_to_zero :
    ¬ IsStableEquivalence (0 : zmodTwo ⟶ ModuleCat.of ℤᵐᵒᵖ PUnit.{1}) := by
  rintro ⟨g, ⟨P, hP, a, b, hab⟩, -⟩
  exact zmodTwo_not_factor P a (-b) (by rw [Preadditive.comp_neg, ← hab]; simp)

end ModuleCat
