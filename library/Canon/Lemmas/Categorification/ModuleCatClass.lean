/-
Classes of modules in the Grothendieck group of the category of all modules, and a functor
on abelian groups that is additive but not exact.
-/
import Canon.Lemmas.Categorification.ClassGroup
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Finsupp.Defs

/-!
# The category of all modules: classes vanish, and tensoring is not exact

Without a finiteness condition the Grothendieck group carries no information: a module `M`
sits in a short exact sequence `0 ⟶ M ⟶ N ⟶ N ⟶ 0`, where `N` is the sum of countably many
copies of `M`, so its class is zero.

* `ModuleCat.grothendieckClass_eq_zero`: the class of every module is zero.
* `ModuleCat.mono_two_smul_id`, `ModuleCat.not_mono_tensorLeft_zmod_two`: the functor
  `ℤ/2 ⊗ -` on abelian groups is additive, but it takes the injective multiplication by `2`
  on the integers to a map that is not a monomorphism.
-/

universe u

namespace ModuleCat

open CategoryTheory CategoryTheory.Abelian MonoidalCategory TensorProduct

/-- In the category of all modules over a ring the class of every module in the Grothendieck
group is zero: the sum `N` of countably many copies of a module `M` is the middle term of a
short exact sequence `0 ⟶ M ⟶ N ⟶ N ⟶ 0`. -/
theorem grothendieckClass_eq_zero {R : Type u} [Ring R] (M : ModuleCat.{u} R) :
    grothendieckClass M = 0 := by
  let f : M →ₗ[R] (ℕ →₀ M) := Finsupp.lsingle 0
  let g : (ℕ →₀ M) →ₗ[R] (ℕ →₀ M) := Finsupp.lcomapDomain Nat.succ Nat.succ_injective
  have hgf : g ∘ₗ f = 0 := by
    ext c
    simp [f, g, Finsupp.lcomapDomain]
  let S : ShortComplex (ModuleCat.{u} R) :=
    ShortComplex.mk (ModuleCat.ofHom f) (ModuleCat.ofHom g) (ModuleCat.hom_ext hgf)
  have hexact : S.Exact := by
    rw [ShortComplex.moduleCat_exact_iff]
    intro v hv
    refine ⟨(v : ℕ →₀ M) 0, ?_⟩
    change Finsupp.single 0 ((v : ℕ →₀ M) 0) = v
    ext n
    cases n with
    | zero => simp
    | succ m =>
      have h1 : (g v) m = 0 := by
        have : g v = 0 := hv
        rw [this]
        rfl
      have h2 : (g v) m = (v : ℕ →₀ M) (m + 1) := rfl
      rw [Finsupp.single_apply, if_neg (Nat.succ_ne_zero m).symm, ← h2, h1]
  have hmono : Mono S.f := (ModuleCat.mono_iff_injective _).2 (Finsupp.single_injective 0)
  have hepi : Epi S.g := by
    refine (ModuleCat.epi_iff_surjective _).2 fun w => ⟨Finsupp.mapDomain Nat.succ w, ?_⟩
    exact Finsupp.comapDomain_mapDomain Nat.succ Nat.succ_injective w
  have hS : S.ShortExact := { exact := hexact, mono_f := hmono, epi_g := hepi }
  have h : grothendieckClass S.X₂ = grothendieckClass S.X₁ + grothendieckClass S.X₂ :=
    grothendieckClass_of_shortExact hS
  exact add_eq_right.1 h.symm

/-- Multiplication by `2` on the integers is a monomorphism of abelian groups. -/
theorem mono_two_smul_id :
    Mono (ModuleCat.ofHom ((2 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ))) :=
  (ModuleCat.mono_iff_injective _).2 fun (a b : ℤ) h => by
    have h' : (2 : ℤ) * a = 2 * b := h
    exact mul_left_cancel₀ two_ne_zero h'

/-- The functor `ℤ/2 ⊗ -` on abelian groups does not carry the multiplication by `2` on the
integers to a monomorphism: the image is the zero map of a group with two elements. -/
theorem not_mono_tensorLeft_zmod_two :
    ¬ Mono ((tensorLeft (ModuleCat.of ℤ (ZMod 2))).map
      (ModuleCat.ofHom ((2 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)))) := by
  intro hm
  have h0 : (tensorLeft (ModuleCat.of ℤ (ZMod 2))).map
      (ModuleCat.ofHom ((2 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ))) = 0 := by
    refine MonoidalCategory.tensor_ext fun m n => ?_
    change m ⊗ₜ[ℤ] ((2 : ℤ) • n) = 0
    have hm2 : ∀ y : ZMod 2, (2 : ℤ) • y = 0 := by decide
    rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', hm2 m, TensorProduct.zero_tmul]
  have h1 : 𝟙 ((tensorLeft (ModuleCat.of ℤ (ZMod 2))).obj (ModuleCat.of ℤ ℤ)) = 0 := by
    rw [← cancel_mono ((tensorLeft (ModuleCat.of ℤ (ZMod 2))).map
      (ModuleCat.ofHom ((2 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)))), h0, Limits.comp_zero,
      Limits.comp_zero]
  have h2 : ((1 : ZMod 2) ⊗ₜ[ℤ] (1 : ℤ) : ZMod 2 ⊗[ℤ] ℤ) = 0 :=
    congrArg (fun φ : (tensorLeft (ModuleCat.of ℤ (ZMod 2))).obj (ModuleCat.of ℤ ℤ) ⟶ _ =>
      φ.hom ((1 : ZMod 2) ⊗ₜ[ℤ] (1 : ℤ))) h1
  have h3 := congrArg (TensorProduct.rid ℤ (ZMod 2)) h2
  rw [TensorProduct.rid_tmul, map_zero, one_smul] at h3
  exact one_ne_zero h3

end ModuleCat
