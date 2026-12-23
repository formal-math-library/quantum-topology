import Canon.CategoryTheory.Linear.QuasiIsomorphism
import Canon.Lemmas.CategoryTheory.Linear.DegreeZeroDG
import Canon.Lemmas.CategoryTheory.Linear.LoweredDualNumbers
import Canon.Lemmas.CategoryTheory.Linear.QuasiIsoTensor
import Mathlib.Algebra.DualNumber
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Ideal.Quotient.Basic

/-!
Tests of differential graded symmetric monoidal functors and of h-split ones.

* On the Koszul categories `KoszulDG c` of a ring element `c` (one object, endomorphisms
  `a + bε` with `dε = c`, homology `R ⧸ (c)` in degree zero): the functors `scalar c m`, which
  tell invertibility in homology from invertibility of the structure morphism itself.
* On modules in degree zero: a commutative algebra `A` as the functor `algebraFunctor R A` with
  structure morphism the multiplication `A ⊗ A ⟶ A` and with a unit morphism `R ⟶ A`; it is
  h-split exactly when the multiplication is bijective, which fails for `R × R`.
* The structure morphisms on the identity functor of modules are the multiplications by a scalar.
* On linear symmetric monoidal categories in degree zero: Mathlib's lax symmetric monoidal
  functors, for which h-split means that the structure morphisms are invertible.
-/

namespace CategoryTheory.KoszulFunctorSanity

universe u

open ChainDGCategory DGSymmetricMonoidalCategory

open KoszulDG (closedDegZero_iff zeroBoundaryRel_iff mem_deg eps_mem_deg)

variable {R : Type u} [CommRing R]

/-- The identity functor of the Koszul category of `c`, with the scalar `m` as its one structure
morphism `F(a) ⊗ F(a') ⟶ F(a ⊗ a')`. The functors of the source are not assumed to take units to
units (Costello, §4.1), and this one has a unit morphism only when `m` is invertible
(`exists_unit_scalar_iff`); `algebraFunctor` below has one and is not h-split. -/
def scalar (c m : R) : DGSymmetricMonoidalFunctor R (KoszulDG c) (KoszulDG c) where
  toFunctor := 𝟭 (KoszulDG c)
  map_add _ _ := rfl
  map_smul _ _ := rfl
  map_mem h := h
  map_d _ := rfl
  μ _ _ := ((m, 0) : R × R)
  μ_mem _ _ := (closedDegZero_iff c _).2 rfl
  μ_natural f g := KoszulDG.mul_comm _ _
  associativity _ _ _ := by
    show KoszulDG.mul (KoszulDG.mul (m, 0) (1, 0)) (KoszulDG.mul (m, 0) (1, 0)) =
      KoszulDG.mul (1, 0) (KoszulDG.mul (KoszulDG.mul (1, 0) (m, 0)) (m, 0))
    rw [KoszulDG.mul_one, KoszulDG.one_mul, KoszulDG.one_mul]
  symmetry _ _ := KoszulDG.mul_comm _ _

/-- The one object of the Koszul category is a unit of its tensor product, with the identity as
unit constraints. The functor `scalar c m` has a unit morphism `ε : 1 ⟶ F(1)`, closed of degree
zero with `(ε ⊗ id) ≫ μ ≫ F(id) = id`, exactly when `m` is invertible. -/
theorem exists_unit_scalar_iff (c m : R) :
    (∃ ε : (KoszulDG.star : KoszulDG c) ⟶ (scalar c m).obj .star,
      closedDegZero (KoszulDG c) ε ∧
        tensorHom ε (𝟙 ((scalar c m).obj .star)) ≫ (scalar c m).μ .star .star ≫
          (scalar c m).map (𝟙 KoszulDG.star) = 𝟙 _) ↔ IsUnit m := by
  constructor
  · rintro ⟨ε, -, h⟩
    have h' : KoszulDG.mul (KoszulDG.mul ε (1, 0)) (KoszulDG.mul (m, 0) (1, 0)) =
        ((1, 0) : R × R) := h
    have h1 := congrArg (fun p : R × R => p.1) h'
    simp only [KoszulDG.mul, mul_one] at h1
    exact IsUnit.of_mul_eq_one _ ((mul_comm _ _).trans h1)
  · rintro ⟨u, rfl⟩
    refine ⟨(((↑u⁻¹ : R), (0 : R)) : R × R), (closedDegZero_iff c _).2 rfl, ?_⟩
    show KoszulDG.mul (KoszulDG.mul ((↑u⁻¹ : R), (0 : R)) (1, 0))
      (KoszulDG.mul ((u : R), 0) (1, 0)) = ((1, 0) : R × R)
    exact Prod.ext (by simp [KoszulDG.mul]) (by simp [KoszulDG.mul])

/-- The scalar `n` as a closed morphism of degree zero of the Koszul category. -/
def scalarCycle (c n : R) :
    (⟨KoszulDG.star⟩ : ZeroCycleCategory (KoszulDG c)) ⟶ ⟨KoszulDG.star⟩ :=
  ⟨((n, 0) : R × R), (closedDegZero_iff c _).2 rfl⟩

/-- The class of the scalar `m` is invertible in the degree zero homology of the Koszul category
of `c` exactly when `m` is invertible modulo `c`. -/
theorem isIso_scalarCycle_iff (c m : R) :
    IsIso ((Quotient.functor (zeroBoundaryRel (KoszulDG c))).map (scalarCycle c m)) ↔
      ∃ n b : R, m * n = 1 + c * b := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ := (Quotient.functor (zeroBoundaryRel (KoszulDG c))).map_surjective
      (inv ((Quotient.functor (zeroBoundaryRel (KoszulDG c))).map (scalarCycle c m)))
    have e : (Quotient.functor (zeroBoundaryRel (KoszulDG c))).map (scalarCycle c m ≫ g) =
        (Quotient.functor (zeroBoundaryRel (KoszulDG c))).map (𝟙 _) := by
      rw [Functor.map_comp, hg, IsIso.hom_inv_id, Functor.map_id]
    obtain ⟨b, hb⟩ := (zeroBoundaryRel_iff c _ _).1 ((Quotient.functor_map_eq_iff _ _ _).1 e)
    refine ⟨g.hom.1, b, ?_⟩
    have hb' : c * b = m * g.hom.1 - 1 := hb
    rw [hb']
    ring
  · rintro ⟨n, b, h⟩
    have e : (Quotient.functor (zeroBoundaryRel (KoszulDG c))).map
        (scalarCycle c m ≫ scalarCycle c n) =
        (Quotient.functor (zeroBoundaryRel (KoszulDG c))).map (𝟙 _) :=
      (Quotient.functor_map_eq_iff _ _ _).2 ((zeroBoundaryRel_iff c _ _).2 ⟨b, by
        show c * b = m * n - 1
        rw [h]
        ring⟩)
    have e' : (Quotient.functor (zeroBoundaryRel (KoszulDG c))).map
        (scalarCycle c n ≫ scalarCycle c m) =
        (Quotient.functor (zeroBoundaryRel (KoszulDG c))).map (𝟙 _) :=
      (Quotient.functor_map_eq_iff _ _ _).2 ((zeroBoundaryRel_iff c _ _).2 ⟨b, by
        show c * b = n * m - 1
        rw [mul_comm n m, h]
        ring⟩)
    rw [Functor.map_comp, Functor.map_id] at e e'
    exact ⟨⟨_, e, e'⟩⟩

/-- The identity functor of the Koszul category of `c` with structure morphism `m` is h-split
exactly when `m` is invertible modulo `c`, that is, invertible in the homology `R ⧸ (c)`. -/
theorem isHSplit_scalar_iff (c m : R) :
    (scalar c m).IsHSplit ↔ ∃ n b : R, m * n = 1 + c * b := by
  rw [← isIso_scalarCycle_iff]
  exact ⟨fun h => h .star .star, fun h _ _ => h⟩

/-- Over the integers with `dε = 2` the structure morphism `3` is h-split: its class in the
homology `ℤ ⧸ (2)` is the unit. -/
theorem isHSplit_scalar_two_three : (scalar (2 : ℤ) 3).IsHSplit :=
  (isHSplit_scalar_iff 2 3).2 ⟨1, 1, rfl⟩

/-- The h-split functor with `dε = 2` and structure morphism `3` is not split: `3` has no inverse
among the integral dual numbers. -/
theorem not_isSplit_scalar_two_three : ¬ ∀ X Y, IsIso ((scalar (2 : ℤ) 3).μ X Y) := by
  intro h
  have hi : IsIso ((scalar (2 : ℤ) 3).μ .star .star) := h .star .star
  have e := congrArg (fun p : ℤ × ℤ => p.1) (IsIso.hom_inv_id ((scalar (2 : ℤ) 3).μ .star .star))
  have e' : (3 : ℤ) * (inv ((scalar (2 : ℤ) 3).μ .star .star) : ℤ × ℤ).1 = 1 := e
  omega

/-- Over the integers with `dε = 2` the structure morphism `2` is not h-split: it is a cycle, but
its class in the homology `ℤ ⧸ (2)` is zero. -/
theorem not_isHSplit_scalar_two_two : ¬ (scalar (2 : ℤ) 2).IsHSplit := by
  rw [isHSplit_scalar_iff]
  rintro ⟨n, b, h⟩
  omega

/-- With zero differential, h-split means that the structure morphism is invertible. -/
theorem isHSplit_scalar_zero_iff (m : R) : (scalar (0 : R) m).IsHSplit ↔ IsUnit m := by
  rw [isHSplit_scalar_iff, isUnit_iff_exists_inv]
  exact ⟨fun ⟨n, b, h⟩ => ⟨n, by rw [h, zero_mul, add_zero]⟩,
    fun ⟨n, h⟩ => ⟨n, 0, by rw [h, zero_mul, add_zero]⟩⟩

/-- With zero differential over the integers the structure morphism `2` is not h-split: its class
in the homology `ℤ` can be cancelled, but it is not invertible. -/
theorem not_isHSplit_scalar_zero_two : ¬ (scalar (0 : ℤ) 2).IsHSplit := by
  rw [isHSplit_scalar_zero_iff, Int.isUnit_iff]
  omega

/-- When `dε = 1` the Koszul category is acyclic, and every structure morphism is h-split, even
zero. -/
theorem isHSplit_scalar_one (m : R) : (scalar (1 : R) m).IsHSplit :=
  (isHSplit_scalar_iff 1 m).2 ⟨0, -1, by ring⟩

/-- **The functor `scalar c m` in words.**  The Koszul category of `c` has one object, whose
endomorphisms `a + bε` are the dual numbers: composition and the tensor product of morphisms are
their product, scalars have degree zero, multiples of `ε` degree one, and `d (a + bε) = cb`.  With
the scalar `m` as comparison map the identity functor is h-split exactly when `m` is a unit of
`R ⧸ (c)`, while the comparison map is invertible exactly when `m` is a unit of `R`. -/
theorem exists_equiv_dualNumber (c m : R) :
    ∃ e : ((KoszulDG.star : KoszulDG c) ⟶ KoszulDG.star) ≃ₗ[R] DualNumber R,
      (∀ X : KoszulDG c, X = KoszulDG.star) ∧
      (∀ f g, e (f ≫ g) = e f * e g) ∧ (∀ f g, e (tensorHom f g) = e f * e g) ∧
      (∀ n f, f ∈ homDeg KoszulDG.star KoszulDG.star n ↔
        (n ≠ 0 → (e f).fst = 0) ∧ (n ≠ 1 → (e f).snd = 0)) ∧
      (∀ f, e (d KoszulDG.star KoszulDG.star f) = algebraMap R _ (c * (e f).snd)) ∧
      e ((scalar c m).μ KoszulDG.star KoszulDG.star) = algebraMap R _ m ∧
      ((scalar c m).IsHSplit ↔ IsUnit (Ideal.Quotient.mk (Ideal.span {c}) m)) ∧
      (IsIso ((scalar c m).μ KoszulDG.star KoszulDG.star) ↔ IsUnit m) := by
  refine ⟨LinearEquiv.refl R (R × R), fun X => ?_,
    fun _ _ => TrivSqZeroExt.ext rfl (DualNumber.snd_mul _ _).symm,
    fun _ _ => TrivSqZeroExt.ext rfl (DualNumber.snd_mul _ _).symm,
    fun _ _ => Iff.rfl, fun _ => rfl, rfl, ?_, ?_⟩
  · cases X; rfl
  · rw [isHSplit_scalar_iff, isUnit_iff_exists_inv]
    constructor
    · rintro ⟨n, b, h⟩
      refine ⟨Ideal.Quotient.mk _ n, ?_⟩
      rw [← map_mul, h, map_add, map_one, add_eq_left]
      exact Ideal.Quotient.eq_zero_iff_mem.2
        (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self c))
    · rintro ⟨n, h⟩
      obtain ⟨n, rfl⟩ := Ideal.Quotient.mk_surjective n
      rw [← map_mul, ← map_one (Ideal.Quotient.mk _), Ideal.Quotient.mk_eq_mk_iff_sub_mem,
        Ideal.mem_span_singleton'] at h
      obtain ⟨b, hb⟩ := h
      exact ⟨n, b, by rw [mul_comm c, hb]; ring⟩
  · constructor
    · intro h
      have e := congrArg (fun p : R × R => p.1)
        (IsIso.hom_inv_id ((scalar c m).μ KoszulDG.star KoszulDG.star))
      exact IsUnit.of_mul_eq_one _ e
    · rintro ⟨u, rfl⟩
      refine ⟨((↑u⁻¹ : R), (0 : R)), ?_, ?_⟩
      · show KoszulDG.mul ((u : R), 0) (↑u⁻¹, 0) = (1, 0)
        simp [KoszulDG.mul]
      · show KoszulDG.mul (↑u⁻¹, 0) ((u : R), 0) = (1, 0)
        simp [KoszulDG.mul]

/-- A differential graded symmetric monoidal functor between Koszul categories is the identity on
scalars, sends `ε` to a multiple `tε`, and the differentials satisfy `c = c' t`; its structure
morphisms are scalars. -/
theorem exists_map_eq (c c' : R) (F : DGSymmetricMonoidalFunctor R (KoszulDG c) (KoszulDG c')) :
    ∃ t : R, c = c' * t ∧
      (∀ a b : R, (F.map (X := .star) (Y := .star) ((a, b) : R × R) : R × R) = (a, t * b)) ∧
      ∀ X Y : KoszulDG c, (F.μ X Y : R × R).2 = 0 := by
  have hε : (F.map (X := .star) (Y := .star) ((0, 1) : R × R) : R × R).1 = 0 :=
    (mem_deg.1 (F.map_mem (eps_mem_deg (1 : R)))).1 (by decide)
  have hmap : ∀ a b : R, (F.map (X := .star) (Y := .star) ((a, b) : R × R) : R × R) =
      (a, (F.map (X := .star) (Y := .star) ((0, 1) : R × R) : R × R).2 * b) := fun a b => by
    have hab : ((a, b) : R × R) = a • ((1, 0) : R × R) + b • ((0, 1) : R × R) :=
      Prod.ext (by simp) (by simp)
    have h1 : F.map (X := .star) (Y := .star) ((1, 0) : R × R) = ((1, 0) : R × R) :=
      F.map_id .star
    have h := (congrArg (F.map (X := .star) (Y := .star)) hab).trans
      ((F.map_add (X := .star) (Y := .star) _ _).trans
        (congrArg₂ (· + ·) (F.map_smul (X := .star) (Y := .star) a ((1, 0) : R × R))
          (F.map_smul (X := .star) (Y := .star) b ((0, 1) : R × R))))
    rw [h1] at h
    refine h.trans (Prod.ext ?_ ?_)
    · show a * (1 : R) + b * (F.map (X := .star) (Y := .star) ((0, 1) : R × R) : R × R).1 = a
      rw [hε, mul_one, mul_zero, add_zero]
    · show a * (0 : R) + b * (F.map (X := .star) (Y := .star) ((0, 1) : R × R) : R × R).2 = _
      rw [mul_zero, zero_add, mul_comm]
  refine ⟨_, ?_, hmap, fun X Y => ((closedDegZero_iff c' _).1 (F.μ_mem X Y))⟩
  have hd := congrArg (fun p : R × R => p.1)
    (F.map_d (X := .star) (Y := .star) ((0, 1) : R × R))
  have hd' : (F.map (X := .star) (Y := .star) ((c * 1, 0) : R × R) : R × R).1 =
      c' * (F.map (X := .star) (Y := .star) ((0, 1) : R × R) : R × R).2 := hd
  rw [hmap] at hd'
  simpa using hd'

/-- A differential graded functor keeps degrees.  Over `ℤ/4` the assignment `ε ↦ 2` is a map of
algebras of the dual numbers and commutes with the zero differentials, yet the image of `ε` under
a differential graded functor has no scalar part. -/
theorem map_eps_fst_zmod_four
    (F : DGSymmetricMonoidalFunctor (ZMod 4) (KoszulDG (0 : ZMod 4)) (KoszulDG (0 : ZMod 4))) :
    (F.map (X := .star) (Y := .star) ((0, 1) : ZMod 4 × ZMod 4) : ZMod 4 × ZMod 4).1 = 0 :=
  (mem_deg.1 (F.map_mem (eps_mem_deg (1 : ZMod 4)))).1 (by decide)

/-- Negative degrees are kept as well: with `ε` in degree `-1`, the image of `ε` has no scalar part
either. -/
theorem map_lowered_eps_fst_zmod_four
    (F : DGSymmetricMonoidalFunctor (ZMod 4) (LoweredDual (ZMod 4)) (LoweredDual (ZMod 4))) :
    (F.map (X := .star _) (Y := .star _) ((0, 1) : ZMod 4 × ZMod 4) : ZMod 4 × ZMod 4).1 = 0 :=
  (LoweredDual.mem_deg.1 (F.map_mem (X := .star _) (Y := .star _) (n := -1)
    (LoweredDual.mem_deg.2 ⟨fun _ => rfl, fun h => absurd rfl h⟩))).1 (by decide)

/-- There is no differential graded symmetric monoidal functor from the acyclic Koszul category
(`dε = 1`) to the one with zero differential: it would send the boundary `1 = dε` to zero. -/
theorem isEmpty_functor_one_zero [Nontrivial R] :
    IsEmpty (DGSymmetricMonoidalFunctor R (KoszulDG (1 : R)) (KoszulDG (0 : R))) := by
  refine ⟨fun F => ?_⟩
  obtain ⟨t, h, -⟩ := exists_map_eq 1 0 F
  rw [zero_mul] at h
  exact one_ne_zero h

section General

universe v₁ v₂ u₁ u₂

variable {B : Type u₂} [Category.{v₂} B] [Preadditive B] [Linear R B] [ChainDGCategory R B]

/-- Rescaling the homogeneous parts multiplies a morphism of degree `n` by the `n`-th scalar. -/
theorem gradedScale_of_mem (c : ℤ → R) {X Y : B} {n : ℤ} {f : X ⟶ Y} (hf : f ∈ homDeg X Y n) :
    gradedScale c X Y f = c n • f := by
  obtain ⟨m, rfl⟩ : ∃ m : homDeg X Y n, (m : X ⟶ Y) = f := ⟨⟨f, hf⟩, rfl⟩
  simp only [gradedScale, LinearMap.comp_apply, LinearEquiv.coe_coe,
    DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_coe, ← DirectSum.lof_eq_of R,
    DirectSum.toModule_lof, LinearMap.smul_apply, Submodule.subtype_apply]

/-- The inverse of an invertible closed morphism of degree zero is closed of degree zero. -/
theorem closedDegZero_inv {X Y : B} (f : X ⟶ Y) [IsIso f] (hf : closedDegZero B f) :
    closedDegZero B (inv f) := by
  let π : ∀ X Y : B, (X ⟶ Y) →ₗ[R] (X ⟶ Y) :=
    gradedScale (C := B) (fun n => if n = 0 then (1 : R) else 0)
  have hπ : ∀ g : Y ⟶ X, π X X (f ≫ g) = f ≫ π Y X g := fun g => by
    refine DirectSum.Decomposition.inductionOn (homDeg Y X) ?_ (@fun n m => ?_)
      (fun a b ha hb => ?_) g
    · simp only [Limits.comp_zero, map_zero]
    · have h1 := gradedScale_of_mem (fun n => if n = 0 then (1 : R) else 0) m.2
      have h2 := gradedScale_of_mem (fun n => if n = 0 then (1 : R) else 0)
        (comp_mem hf.1 m.2)
      show gradedScale _ X X (f ≫ m) = f ≫ gradedScale _ Y X m
      rw [h1, h2, Linear.comp_smul, zero_add]
    · rw [Preadditive.comp_add, map_add, ha, hb, map_add, Preadditive.comp_add]
  have hmem : ∀ g : Y ⟶ X, π Y X g ∈ homDeg Y X 0 := fun g => by
    refine DirectSum.Decomposition.inductionOn (homDeg Y X) ?_ (@fun n m => ?_)
      (fun a b ha hb => ?_) g
    · rw [map_zero]
      exact zero_mem _
    · show gradedScale _ Y X m ∈ homDeg Y X 0
      rw [gradedScale_of_mem (fun n => if n = 0 then (1 : R) else 0) m.2]
      by_cases hn : n = 0
      · subst hn
        exact Submodule.smul_mem _ _ m.2
      · rw [if_neg hn, zero_smul]
        exact zero_mem _
    · rw [map_add]
      exact add_mem ha hb
  have hone : π X X (𝟙 X) = 𝟙 X := by
    show gradedScale _ X X (𝟙 X) = 𝟙 X
    rw [gradedScale_of_mem (fun n => if n = 0 then (1 : R) else 0) (id_mem X), if_pos rfl,
      one_smul]
  have hinv : π Y X (inv f) = inv f := by
    have h := hπ (inv f)
    rw [IsIso.hom_inv_id, hone] at h
    rw [← Category.id_comp (π Y X (inv f)), ← IsIso.inv_hom_id f, Category.assoc, ← h,
      Category.comp_id]
  have hdeg : inv f ∈ homDeg Y X 0 := hinv ▸ hmem (inv f)
  refine ⟨hdeg, ?_⟩
  have hd := d_comp (R := R) f hdeg
  rw [IsIso.hom_inv_id, hf.2, Limits.zero_comp, smul_zero, add_zero,
    show d X X (𝟙 X) = 0 from (closed B).id_mem X] at hd
  rw [← Category.id_comp (d Y X (inv f)), ← IsIso.inv_hom_id f, Category.assoc, ← hd,
    Limits.comp_zero]

variable {A : Type u₁} [Category.{v₁} A] [Preadditive A] [Linear R A] [ChainDGCategory R A]
  [DGSymmetricMonoidalCategory R A] [DGSymmetricMonoidalCategory R B]

/-- A split functor is h-split: an invertible structure morphism has an invertible homology
class. -/
theorem isHSplit_of_isSplit (F : DGSymmetricMonoidalFunctor R A B)
    (h : ∀ X Y : A, IsIso (F.μ X Y)) :
    F.IsHSplit := fun X Y => by
  have hi : IsIso (F.μ X Y) := h X Y
  have : IsIso (⟨F.μ X Y, F.μ_mem X Y⟩ :
      (⟨tensorObj (F.obj X) (F.obj Y)⟩ : ZeroCycleCategory B) ⟶ ⟨F.obj (tensorObj X Y)⟩) :=
    ⟨⟨(⟨inv (F.μ X Y), closedDegZero_inv _ (F.μ_mem X Y)⟩ :
        (⟨F.obj (tensorObj X Y)⟩ : ZeroCycleCategory B) ⟶ ⟨tensorObj (F.obj X) (F.obj Y)⟩),
      WideSubcategory.hom_ext _ (IsIso.hom_inv_id (F.μ X Y)),
      WideSubcategory.hom_ext _ (IsIso.inv_hom_id (F.μ X Y))⟩⟩
  exact Functor.map_isIso _ _

/-- Invariance under quasi-isomorphism: let `α X : F X ⟶ F' X` be closed morphisms of degree
zero that are quasi-isomorphisms and commute with the structure morphisms of `F` and `F'`. Then
`F` is h-split exactly when `F'` is. -/
theorem isHSplit_iff_of_quasiIso (F F' : DGSymmetricMonoidalFunctor R A B)
    (α : ∀ X : A, F.obj X ⟶ F'.obj X) (hα : ∀ X, closedDegZero B (α X))
    (hq : ∀ X, quasiIso B (⟨α X, hα X⟩ : (⟨F.obj X⟩ : ZeroCycleCategory B) ⟶ ⟨F'.obj X⟩))
    (hμ : ∀ X Y : A, tensorHom (α X) (α Y) ≫ F'.μ X Y = F.μ X Y ≫ α (tensorObj X Y)) :
    F.IsHSplit ↔ F'.IsHSplit := by
  have key : ∀ X Y : A,
      quasiIso B (⟨F.μ X Y, F.μ_mem X Y⟩ : (⟨tensorObj (F.obj X) (F.obj Y)⟩ :
          ZeroCycleCategory B) ⟶ ⟨F.obj (tensorObj X Y)⟩) ↔
        quasiIso B (⟨F'.μ X Y, F'.μ_mem X Y⟩ : (⟨tensorObj (F'.obj X) (F'.obj Y)⟩ :
          ZeroCycleCategory B) ⟶ ⟨F'.obj (tensorObj X Y)⟩) := fun X Y => by
    let π := Quotient.functor (zeroBoundaryRel B)
    let T : (⟨tensorObj (F.obj X) (F.obj Y)⟩ : ZeroCycleCategory B) ⟶
        ⟨tensorObj (F'.obj X) (F'.obj Y)⟩ :=
      ⟨tensorHom (α X) (α Y), closedDegZero_tensorHom (hα X) (hα Y)⟩
    let M : (⟨tensorObj (F.obj X) (F.obj Y)⟩ : ZeroCycleCategory B) ⟶
        ⟨F.obj (tensorObj X Y)⟩ := ⟨F.μ X Y, F.μ_mem X Y⟩
    let M' : (⟨tensorObj (F'.obj X) (F'.obj Y)⟩ : ZeroCycleCategory B) ⟶
        ⟨F'.obj (tensorObj X Y)⟩ := ⟨F'.μ X Y, F'.μ_mem X Y⟩
    let a : (⟨F.obj (tensorObj X Y)⟩ : ZeroCycleCategory B) ⟶ ⟨F'.obj (tensorObj X Y)⟩ :=
      ⟨α (tensorObj X Y), hα (tensorObj X Y)⟩
    have e : π.map T ≫ π.map M' = π.map M ≫ π.map a := by
      rw [← Functor.map_comp, ← Functor.map_comp]
      exact congrArg _ (WideSubcategory.hom_ext _ (hμ X Y))
    have hT : IsIso (π.map T) := quasiIso_tensorHom (hα X) (hα Y) (hq X) (hq Y)
    have ha : IsIso (π.map a) := hq (tensorObj X Y)
    constructor
    · intro h
      have hM : IsIso (π.map M) := h
      have hc : IsIso (π.map T ≫ π.map M') := e ▸ (inferInstance : IsIso (π.map M ≫ π.map a))
      exact IsIso.of_isIso_comp_left (π.map T) (π.map M')
    · intro h
      have hM' : IsIso (π.map M') := h
      have hc : IsIso (π.map M ≫ π.map a) := e ▸ (inferInstance : IsIso (π.map T ≫ π.map M'))
      exact IsIso.of_isIso_comp_right (π.map M) (π.map a)
  exact forall_congr' fun X => forall_congr' fun Y => key X Y

end General

section Algebra

open DegreeZeroDG MonoidalCategory

open scoped TensorProduct

/-- The structure morphism of a functor from the Koszul category with zero differential to the
modules in degree zero, as a multiplication on the module that is the value of the one object. -/
def structureMul
    (F : DGSymmetricMonoidalFunctor R (KoszulDG (0 : R)) (DegreeZeroDG R (ModuleCat.{u} R))) :
    (show ModuleCat.{u} R from F.obj .star) ⊗ (show ModuleCat.{u} R from F.obj .star) ⟶
      (show ModuleCat.{u} R from F.obj .star) :=
  F.μ .star .star

/-- A functor from the Koszul category with zero differential to modules gives a commutative
multiplication, since it respects the symmetries. -/
theorem structureMul_comm
    (F : DGSymmetricMonoidalFunctor R (KoszulDG (0 : R)) (DegreeZeroDG R (ModuleCat.{u} R)))
    (x y : show ModuleCat.{u} R from F.obj .star) :
    structureMul F (x ⊗ₜ[R] y) = structureMul F (y ⊗ₜ[R] x) := by
  have h := F.symmetry .star .star
  have hid : F.map (braiding (KoszulDG.star : KoszulDG (0 : R)) .star).hom = 𝟙 _ := F.map_id _
  rw [hid, Category.comp_id] at h
  have h' : (β_ (show ModuleCat.{u} R from F.obj .star)
      (show ModuleCat.{u} R from F.obj .star)).hom ≫ structureMul F = structureMul F := h
  exact congrArg (fun f => f (y ⊗ₜ[R] x)) h'

/-- The multiplication of such a functor is associative, since the structure morphism is. -/
theorem structureMul_assoc
    (F : DGSymmetricMonoidalFunctor R (KoszulDG (0 : R)) (DegreeZeroDG R (ModuleCat.{u} R)))
    (x y z : show ModuleCat.{u} R from F.obj .star) :
    structureMul F (structureMul F (x ⊗ₜ[R] y) ⊗ₜ[R] z) =
      structureMul F (x ⊗ₜ[R] structureMul F (y ⊗ₜ[R] z)) := by
  have h := F.associativity .star .star .star
  have hid : F.map (associator (KoszulDG.star : KoszulDG (0 : R)) .star .star).hom = 𝟙 _ :=
    F.map_id _
  rw [hid, Category.comp_id] at h
  have h' : (structureMul F ⊗ₘ 𝟙 _) ≫ structureMul F =
      (α_ _ _ _).hom ≫ (𝟙 _ ⊗ₘ structureMul F) ≫ structureMul F := h
  exact congrArg (fun f => f ((x ⊗ₜ[R] y) ⊗ₜ[R] z)) h'

/-- A commutative and associative multiplication `m` on a module `M`, with or without a unit, as a
functor from the Koszul category with zero differential. -/
noncomputable def multiplicationFunctor (M : Type u) [AddCommGroup M] [Module R M]
    (m : M →ₗ[R] M →ₗ[R] M) (hc : ∀ x y, m x y = m y x)
    (ha : ∀ x y z, m (m x y) z = m x (m y z)) :
    DGSymmetricMonoidalFunctor R (KoszulDG (0 : R)) (DegreeZeroDG R (ModuleCat.{u} R)) where
  obj _ := ModuleCat.of R M
  map f := (f : R × R).1 • 𝟙 (ModuleCat.of R M)
  map_id _ := one_smul_id (ModuleCat.of R M)
  map_comp f g := smul_id_comp (ModuleCat.of R M) (f : R × R).1 (g : R × R).1
  map_add f g := add_smul_id (ModuleCat.of R M) (f : R × R).1 (g : R × R).1
  map_smul r f := mul_smul_id (ModuleCat.of R M) r (f : R × R).1
  map_mem {_ _ n f} hf := (mem_homDeg_iff (C := ModuleCat.{u} R)).2 fun hn => by
    rw [(KoszulDG.mem_deg.1 hf).1 hn, zero_smul]
  map_d f := zero_mul_smul_id (ModuleCat.of R M) (f : R × R).2
  μ _ _ := ModuleCat.ofHom (TensorProduct.lift m)
  μ_mem _ _ := closedDegZero_all _
  μ_natural f g := by
    refine ModuleCat.MonoidalCategory.tensor_ext fun x y => ?_
    show m ((f : R × R).1 • x) ((g : R × R).1 • y) = ((f : R × R).1 * (g : R × R).1) • m x y
    rw [map_smul, map_smul, LinearMap.smul_apply, smul_smul, mul_comm]
  associativity _ _ _ := by
    refine ModuleCat.MonoidalCategory.tensor_ext₃' fun x y z => ?_
    show (1 : R) • m (m x y) z = m x (m y z)
    rw [one_smul, ha]
  symmetry _ _ := by
    refine ModuleCat.MonoidalCategory.tensor_ext fun x y => ?_
    show m y x = (1 : R) • m x y
    rw [one_smul, hc]

/-- The module to which such a functor sends the one object. -/
abbrev value
    (F : DGSymmetricMonoidalFunctor R (KoszulDG (0 : R)) (DegreeZeroDG R (ModuleCat.{u} R))) :
    ModuleCat.{u} R :=
  F.obj .star

/-- **The functors from the Koszul category with zero differential to modules are the commutative
and associative multiplications**; none of the two laws can be left out, and there need be no
unit. -/
theorem exists_functor_iff (M : Type u) [AddCommGroup M] [Module R M] (m : M →ₗ[R] M →ₗ[R] M) :
    (∃ (F : DGSymmetricMonoidalFunctor R (KoszulDG (0 : R)) (DegreeZeroDG R (ModuleCat.{u} R)))
      (e : value F ≃ₗ[R] M), ∀ x y, e (structureMul F (x ⊗ₜ[R] y)) = m (e x) (e y)) ↔
      (∀ x y, m x y = m y x) ∧ ∀ x y z, m (m x y) z = m x (m y z) := by
  constructor
  · rintro ⟨F, e, he⟩
    constructor
    · intro x y
      obtain ⟨x, rfl⟩ := e.surjective x
      obtain ⟨y, rfl⟩ := e.surjective y
      rw [← he, ← he, structureMul_comm]
    · intro x y z
      obtain ⟨x, rfl⟩ := e.surjective x
      obtain ⟨y, rfl⟩ := e.surjective y
      obtain ⟨z, rfl⟩ := e.surjective z
      rw [← he, ← he, ← he, ← he, structureMul_assoc]
  · rintro ⟨hc, ha⟩
    exact ⟨multiplicationFunctor M m hc ha, LinearEquiv.refl R M, fun _ _ => rfl⟩

variable (R) (A : Type u) [CommRing A] [Algebra R A]

/-- A commutative algebra `A` over `R` as a symmetric monoidal functor in the lax sense, from the
Koszul category with zero differential to the modules over `R` in degree zero. The one object
goes to `A`, a morphism `a + bε` to the multiplication by the scalar `a`, and the structure
morphism is the multiplication `A ⊗ A ⟶ A`. -/
noncomputable def algebraFunctor :
    DGSymmetricMonoidalFunctor R (KoszulDG (0 : R)) (DegreeZeroDG R (ModuleCat.{u} R)) where
  obj _ := ModuleCat.of R A
  map f := (f : R × R).1 • 𝟙 (ModuleCat.of R A)
  map_id _ := one_smul_id (ModuleCat.of R A)
  map_comp f g := smul_id_comp (ModuleCat.of R A) (f : R × R).1 (g : R × R).1
  map_add f g := add_smul_id (ModuleCat.of R A) (f : R × R).1 (g : R × R).1
  map_smul r f := mul_smul_id (ModuleCat.of R A) r (f : R × R).1
  map_mem {_ _ n f} hf := (mem_homDeg_iff (C := ModuleCat.{u} R)).2 fun hn => by
    rw [(KoszulDG.mem_deg.1 hf).1 hn, zero_smul]
  map_d f := zero_mul_smul_id (ModuleCat.of R A) (f : R × R).2
  μ _ _ := algebraMul R A
  μ_mem _ _ := closedDegZero_all _
  μ_natural f g := algebraMul_natural R A (f : R × R).1 (g : R × R).1
  associativity _ _ _ := algebraMul_assoc_bilin R A
  symmetry _ _ := algebraMul_comm_bilin R A

/-- The functor of a commutative algebra has a unit morphism, the map `r ↦ r • 1` from the unit
object `R` of the modules to `A`, and it satisfies the left and right unit laws of a lax
monoidal functor. The unit object of the Koszul category is its one object, with the identity
as unit constraints, and `λ`, `ρ` are the unit constraints of the modules. -/
theorem exists_unit_algebraFunctor :
    ∃ ε : (𝟙_ (ModuleCat.{u} R) : DegreeZeroDG R (ModuleCat.{u} R)) ⟶
        (algebraFunctor R A).obj .star,
      tensorHom ε (𝟙 ((algebraFunctor R A).obj .star)) ≫ (algebraFunctor R A).μ .star .star ≫
          (algebraFunctor R A).map (𝟙 KoszulDG.star) = (λ_ (ModuleCat.of R A)).hom ∧
        tensorHom (𝟙 ((algebraFunctor R A).obj .star)) ε ≫ (algebraFunctor R A).μ .star .star ≫
          (algebraFunctor R A).map (𝟙 KoszulDG.star) = (ρ_ (ModuleCat.of R A)).hom := by
  refine ⟨algebraUnit R A, ?_, ?_⟩
  · rw [Functor.map_id]
    exact algebraUnit_mul_bilin R A
  · rw [Functor.map_id]
    exact algebraMul_unit_bilin R A

/-- The functor of a commutative algebra `A` is h-split exactly when the multiplication
`A ⊗ A → A` is bijective: in degree zero there are no boundaries, and a quasi-isomorphism is an
isomorphism. -/
theorem isHSplit_algebraFunctor_iff :
    (algebraFunctor R A).IsHSplit ↔ Function.Bijective (LinearMap.mul' R A) := by
  rw [← isIso_algebraMul_iff]
  constructor
  · intro h
    exact (quasiIso_iff_isIso _).1 (h .star .star)
  · intro h X Y
    exact (quasiIso_iff_isIso _).2 h

/-- The functor of the product algebra `R × R` over a nontrivial ring is not h-split, although it
has a unit morphism: the multiplication sends `(1, 0) ⊗ (0, 1)`, which is not zero, to zero. -/
theorem not_isHSplit_algebraFunctor_prod [Nontrivial R] :
    ¬ (algebraFunctor R (R × R)).IsHSplit := by
  rw [isHSplit_algebraFunctor_iff]
  intro h
  have e : LinearMap.mul' R (R × R) (((1 : R), (0 : R)) ⊗ₜ[R] ((0 : R), (1 : R))) =
      LinearMap.mul' R (R × R) 0 := by
    rw [LinearMap.mul'_apply, map_zero]
    exact Prod.ext (mul_zero _) (zero_mul _)
  have k := congrArg (fun t => TensorProduct.lid R R
    (TensorProduct.map (LinearMap.fst R R R) (LinearMap.snd R R R) t)) (h.1 e)
  simp at k

/-- The functor of the ground ring, as an algebra over itself, is h-split: its structure morphism
is the unit constraint `R ⊗ R ≅ R`. -/
theorem isHSplit_algebraFunctor_self : (algebraFunctor R R).IsHSplit := by
  rw [isHSplit_algebraFunctor_iff]
  have e : LinearMap.mul' R R = (TensorProduct.lid R R).toLinearMap :=
    TensorProduct.ext' fun a b => by simp
  rw [e]
  exact (TensorProduct.lid R R).bijective

/-- **The comparison maps on the identity functor of modules** are the multiplications by one
scalar, as they are natural: an element of a module is the image of `1` under a map from `R`. -/
theorem exists_identity_functor_iff (μ : ∀ X Y : ModuleCat.{u} R, X ⊗ Y ⟶ X ⊗ Y) :
    (∃ F : DGSymmetricMonoidalFunctor R (DegreeZeroDG R (ModuleCat.{u} R))
        (DegreeZeroDG R (ModuleCat.{u} R)), F.toFunctor = 𝟭 _ ∧ ∀ X Y, F.μ X Y ≍ μ X Y) ↔
      ∃ m : R, ∀ X Y, μ X Y = m • 𝟙 (X ⊗ Y) := by
  constructor
  · rintro ⟨⟨F, _, _, _, _, ν, _, hν, _, _⟩, h, hμ⟩
    dsimp only at h
    subst h
    have hμ' (X Y : ModuleCat.{u} R) : μ X Y = ν X Y := (eq_of_heq (hμ X Y)).symm
    let U := ModuleCat.of R R
    refine ⟨TensorProduct.lid R R (μ U U (1 ⊗ₜ[R] 1)), fun X Y =>
      ModuleCat.MonoidalCategory.tensor_ext fun x y => ?_⟩
    let f : U ⟶ X := ModuleCat.ofHom (LinearMap.toSpanSingleton R X x)
    let g : U ⟶ Y := ModuleCat.ofHom (LinearMap.toSpanSingleton R Y y)
    have h : (f ⊗ₘ g) ≫ μ X Y = μ U U ≫ (f ⊗ₘ g) := by
      rw [hμ', hμ']
      exact hν (X := U) (Y := U) f g
    have h1 : μ X Y (x ⊗ₜ[R] y) = (f ⊗ₘ g) (μ U U ((1 : R) ⊗ₜ[R] (1 : R))) := by
      have := congrArg (fun k => k ((1 : R) ⊗ₜ[R] (1 : R))) h
      refine Eq.trans ?_ this
      show μ X Y (x ⊗ₜ[R] y) = μ X Y (((1 : R) • x) ⊗ₜ[R] ((1 : R) • y))
      rw [one_smul, one_smul]
    obtain ⟨m, hm⟩ := (TensorProduct.lid R R).symm.surjective (μ U U ((1 : R) ⊗ₜ[R] (1 : R)))
    rw [← hm] at h1 ⊢
    rw [LinearEquiv.apply_symm_apply]
    refine h1.trans ?_
    show ((1 : R) • x) ⊗ₜ[R] (m • y) = m • (x ⊗ₜ[R] y)
    rw [one_smul, TensorProduct.tmul_smul]
  · rintro ⟨m, hm⟩
    obtain rfl : μ = fun X Y => m • 𝟙 (X ⊗ Y) := funext fun X => funext (hm X)
    refine ⟨{
      toFunctor := 𝟭 _
      map_add _ _ := rfl
      map_smul _ _ := rfl
      map_mem h := h
      map_d _ := rfl
      μ X Y := m • 𝟙 _
      μ_mem _ _ := closedDegZero_all _
      μ_natural f g := by
        rw [Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.id_comp]
        rfl
      associativity X Y Z := by
        simp only [map_smul, LinearMap.smul_apply, Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.id_comp, DGSymmetricMonoidalCategory.tensorHom_id]
        rfl
      symmetry X Y := by
        rw [Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.id_comp]
        rfl }, rfl, fun _ _ => HEq.rfl⟩

end Algebra

section LaxBraided

universe v₁ v₂ u₁ u₂

open DegreeZeroDG MonoidalCategory

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear R C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear R C] [SymmetricCategory C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear R D] [MonoidalCategory D]
  [MonoidalPreadditive D] [MonoidalLinear R D] [SymmetricCategory D]

/-- A linear lax symmetric monoidal functor in Mathlib's sense, between linear symmetric monoidal
categories read in degree zero: the same functor with the same structure morphisms. -/
def ofLaxBraided (F : C ⥤ D) [F.LaxBraided] [F.Additive] [F.Linear R] :
    DGSymmetricMonoidalFunctor R (DegreeZeroDG R C) (DegreeZeroDG R D) where
  obj := F.obj
  map := F.map
  map_id := F.map_id
  map_comp := F.map_comp
  map_add _ _ := F.map_add
  map_smul r f := F.map_smul r f
  map_mem hf := map_mem_homDeg (C := C) F hf
  map_d _ := F.map_zero _ _
  μ X Y := Functor.LaxMonoidal.μ F X Y
  μ_mem _ _ := closedDegZero_all _
  μ_natural f g := μ_natural_bilin (C := C) F f g
  associativity X Y Z := associativity_bilin (C := C) F X Y Z
  symmetry X Y := (Functor.LaxBraided.braided (F := F) X Y).symm

/-- For a linear lax symmetric monoidal functor of Mathlib between categories in degree zero,
h-split means that every structure morphism `F X ⊗ F Y ⟶ F (X ⊗ Y)` is invertible. -/
theorem isHSplit_ofLaxBraided_iff (F : C ⥤ D) [F.LaxBraided] [F.Additive] [F.Linear R] :
    (ofLaxBraided (R := R) F).IsHSplit ↔ ∀ X Y : C, IsIso (Functor.LaxMonoidal.μ F X Y) :=
  forall_congr' fun _ => forall_congr' fun _ => quasiIso_iff_isIso (R := R) (C := D) _

/-- The identity functor of a linear symmetric monoidal category in degree zero is h-split. -/
theorem isHSplit_ofLaxBraided_id : (ofLaxBraided (R := R) (𝟭 C)).IsHSplit :=
  (isHSplit_ofLaxBraided_iff (𝟭 C)).2 fun _ _ => inferInstance

/-- **Mathlib's lax symmetric monoidal functors.**  Linear symmetric monoidal categories `C` and
`D` are differential graded ones with all morphisms in degree zero.  There a linear lax symmetric
monoidal functor `F : C ⥤ D` is a differential graded one with the same comparison maps, and it is
h-split exactly when these are invertible. -/
theorem exists_eq_laxBraided (F : C ⥤ D) [F.LaxBraided] [F.Additive] [F.Linear R] :
    ∃ (_ : ChainDGCategory R C) (_ : ChainDGCategory R D) (_ : DGSymmetricMonoidalCategory R C)
      (_ : DGSymmetricMonoidalCategory R D) (G : DGSymmetricMonoidalFunctor R C D),
      (∀ (X Y : C) (f : X ⟶ Y), f ∈ homDeg X Y 0) ∧
      (∀ (X Y : D) (f : X ⟶ Y), f ∈ homDeg X Y 0) ∧
      G.toFunctor = F ∧ (∀ X Y : C, G.μ X Y ≍ Functor.LaxMonoidal.μ F X Y) ∧
      (G.IsHSplit ↔ ∀ X Y : C, IsIso (Functor.LaxMonoidal.μ F X Y)) :=
  ⟨inferInstanceAs (ChainDGCategory R (DegreeZeroDG R C)),
    inferInstanceAs (ChainDGCategory R (DegreeZeroDG R D)),
    inferInstanceAs (DGSymmetricMonoidalCategory R (DegreeZeroDG R C)),
    inferInstanceAs (DGSymmetricMonoidalCategory R (DegreeZeroDG R D)), ofLaxBraided (R := R) F,
    fun _ _ => DegreeZeroDG.mem_homDeg_zero, fun _ _ => DegreeZeroDG.mem_homDeg_zero, rfl,
    fun _ _ => HEq.rfl, isHSplit_ofLaxBraided_iff F⟩

end LaxBraided

/-- An endofunctor of the dual numbers over `ℤ/2` that kills `ε` sends `1 + ε` to `1`. -/
theorem map_one_add_eps_of_map_eps_eq_zero
    (F : DGSymmetricMonoidalFunctor (ZMod 2) (KoszulDG (0 : ZMod 2)) (KoszulDG (0 : ZMod 2)))
    (h : (F.map (X := .star) (Y := .star) ((0, 1) : ZMod 2 × ZMod 2) : ZMod 2 × ZMod 2) = 0) :
    (F.map (X := .star) (Y := .star) ((1, 1) : ZMod 2 × ZMod 2) : ZMod 2 × ZMod 2) = (1, 0) := by
  have e := F.map_add (X := .star) (Y := .star) ((1, 0) : ZMod 2 × ZMod 2)
    ((0, 1) : ZMod 2 × ZMod 2)
  have e₁ : (F.map (X := .star) (Y := .star) ((1, 0) : ZMod 2 × ZMod 2) : ZMod 2 × ZMod 2) =
      (1, 0) := F.map_id KoszulDG.star
  exact e.trans ((congrArg₂ (· + ·) e₁ h).trans (add_zero _))

end CategoryTheory.KoszulFunctorSanity
