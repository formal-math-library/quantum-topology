import Canon.Algebra.Homology.MatrixFactorization.HomModule
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.Module.PUnit

/-!
# Tests for `Duplex.homModule`

The module `Hom_MF(M, N)` is linked with the morphisms of the category of two-periodic
complexes and of its full subcategory of free ones. It contains the identity, the multiplication
by `w` (written through the differentials), the composites, and the pair of the differentials
as a homomorphism to the shift. It is computed for the sources `R --1--> R --w--> R` and
`R --w--> R --1--> R`, for the endomorphisms of a rank-one factorization, between the two
rank-one factorizations of `6` over the integers, and between `ℤ` and `ℤ/2` in degree zero.
-/

namespace Duplex

universe v u

open CategoryTheory

section

variable {R : Type u} [CommRing R] {w : R} (M N : Duplex.{v} R w)

/-- Link. Sending a morphism of two-periodic complexes to its pair of components is an
`R`-linear bijection from the morphisms `M ⟶ N` onto `Hom_MF(M, N)`. -/
theorem exists_linearEquiv_homModule :
    ∃ e : (M ⟶ N) ≃ₗ[R] homModule M N, ∀ f : M ⟶ N, (e f).1 = (Hom.f₀ f, Hom.f₁ f) :=
  ⟨{  toFun := fun f => ⟨(Hom.f₀ f, Hom.f₁ f), (Hom.comm₀ f).symm, (Hom.comm₁ f).symm⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun g => ⟨g.1.1, g.1.2, g.2.1.symm, g.2.2.symm⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }, fun _ => rfl⟩

/-- Link. For matrix factorizations in the strict sense, with free modules, the elements of
`Hom_MF` are the morphisms of the category of matrix factorizations. -/
theorem exists_equiv_homModule_obj (M N : MatrixFactorization.{v} R w) :
    ∃ e : (M ⟶ N) ≃ homModule M.obj N.obj, ∀ f : M ⟶ N, (e f).1 = (Hom.f₀ f.hom, Hom.f₁ f.hom) :=
  ⟨⟨fun f => ⟨(Hom.f₀ f.hom, Hom.f₁ f.hom), (Hom.comm₀ f.hom).symm, (Hom.comm₁ f.hom).symm⟩,
    fun g => ObjectProperty.homMk ⟨g.1.1, g.1.2, g.2.1.symm, g.2.2.symm⟩,
    fun _ => rfl, fun _ => rfl⟩, fun _ => rfl⟩

/-- A homomorphism is its pair of components and nothing more. -/
theorem homModule_ext (f g : homModule M N) (h₀ : f.1.1 = g.1.1) (h₁ : f.1.2 = g.1.2) : f = g :=
  Subtype.ext (Prod.ext h₀ h₁)

/-- The scalar action is componentwise. -/
theorem homModule_smul (a : R) (f : homModule M N) : (a • f).1 = (a • f.1.1, a • f.1.2) :=
  rfl

/-- The sum of two homomorphisms is componentwise. -/
theorem homModule_add (f g : homModule M N) : (f + g).1 = (f.1.1 + g.1.1, f.1.2 + g.1.2) :=
  rfl

/-- The pair of identity maps is a homomorphism `M → M`. -/
theorem exists_homModule_id : ∃ f : homModule M M, f.1 = (LinearMap.id, LinearMap.id) :=
  ⟨⟨(LinearMap.id, LinearMap.id), rfl, rfl⟩, rfl⟩

/-- Multiplication by `w` is a homomorphism `M → M`; it is `d¹ ∘ d⁰` in degree zero and
`d⁰ ∘ d¹` in degree one. -/
theorem exists_homModule_potential :
    ∃ f : homModule M M, f.1 = (M.d₁ ∘ₗ M.d₀, M.d₀ ∘ₗ M.d₁) :=
  ⟨⟨(M.d₁ ∘ₗ M.d₀, M.d₀ ∘ₗ M.d₁), rfl, rfl⟩, rfl⟩

/-- The composite of two homomorphisms, formed componentwise, is a homomorphism. -/
theorem exists_homModule_comp {P : Duplex.{v} R w} (f : homModule M N) (g : homModule N P) :
    ∃ h : homModule M P, h.1 = (g.1.1 ∘ₗ f.1.1, g.1.2 ∘ₗ f.1.2) := by
  refine ⟨⟨(g.1.1 ∘ₗ f.1.1, g.1.2 ∘ₗ f.1.2), ?_, ?_⟩, rfl⟩
  · show P.d₀ ∘ₗ g.1.1 ∘ₗ f.1.1 = (g.1.2 ∘ₗ f.1.2) ∘ₗ M.d₀
    rw [← LinearMap.comp_assoc, g.2.1, LinearMap.comp_assoc, f.2.1, LinearMap.comp_assoc]
  · show P.d₁ ∘ₗ g.1.2 ∘ₗ f.1.2 = (g.1.1 ∘ₗ f.1.1) ∘ₗ M.d₁
    rw [← LinearMap.comp_assoc, g.2.2, LinearMap.comp_assoc, f.2.2, LinearMap.comp_assoc]

/-- The two differentials of `M` form a homomorphism from `M` to its shift. -/
theorem exists_homModule_shift : ∃ f : homModule M (shift.obj M), f.1 = (M.d₀, M.d₁) :=
  ⟨⟨(M.d₀, M.d₁), rfl, rfl⟩, rfl⟩

end

section

variable {R : Type u} [CommRing R]

/-- The rank-one factorization `R --a--> R --b--> R` of `w = b a`. -/
abbrev ofMul (a b w : R) (h : b * a = w) : Duplex.{u} R w where
  X₀ := ModuleCat.of R R
  X₁ := ModuleCat.of R R
  d₀ := a • LinearMap.id
  d₁ := b • LinearMap.id
  d₁_comp_d₀ := by
    ext
    simp [← h, mul_comm]
  d₀_comp_d₁ := by
    ext
    simp [← h, mul_comm]

/-- A homomorphism from `R --1--> R --w--> R` to `N` is determined by the image of `1` in `N⁰`,
and every element of `N⁰` is such an image. -/
theorem bijective_homModule_ofMul_one_left (w : R) (N : Duplex.{u} R w) :
    Function.Bijective fun f : homModule (ofMul 1 w w (mul_one w)) N =>
      (f.1.1 : R →ₗ[R] N.X₀) 1 := by
  constructor
  · intro f g h
    have h₀ : f.1.1 = g.1.1 := LinearMap.ext_ring h
    have hf : f.1.2 = N.d₀ ∘ₗ f.1.1 := by
      rw [f.2.1]
      ext
      simp
    have hg : g.1.2 = N.d₀ ∘ₗ g.1.1 := by
      rw [g.2.1]
      ext
      simp
    exact Subtype.ext (Prod.ext h₀ (by rw [hf, hg, h₀]))
  · intro n
    refine ⟨⟨(LinearMap.toSpanSingleton R N.X₀ n, LinearMap.toSpanSingleton R N.X₁ (N.d₀ n)),
      ?_, ?_⟩, ?_⟩
    · ext
      simp
    · ext
      have h := LinearMap.congr_fun N.d₁_comp_d₀ n
      simp only [LinearMap.comp_apply] at h
      simp [h]
    · simp

/-- A homomorphism from `R --w--> R --1--> R` to `N` is determined by the image of `1` in `N¹`,
and every element of `N¹` is such an image. -/
theorem bijective_homModule_ofMul_one_right (w : R) (N : Duplex.{u} R w) :
    Function.Bijective fun f : homModule (ofMul w 1 w (one_mul w)) N =>
      (f.1.2 : R →ₗ[R] N.X₁) 1 := by
  constructor
  · intro f g h
    have h₁ : f.1.2 = g.1.2 := LinearMap.ext_ring h
    have hf : f.1.1 = N.d₁ ∘ₗ f.1.2 := by
      rw [f.2.2]
      ext
      simp
    have hg : g.1.1 = N.d₁ ∘ₗ g.1.2 := by
      rw [g.2.2]
      ext
      simp
    exact Subtype.ext (Prod.ext (by rw [hf, hg, h₁]) h₁)
  · intro n
    refine ⟨⟨(LinearMap.toSpanSingleton R N.X₀ (N.d₁ n), LinearMap.toSpanSingleton R N.X₁ n),
      ?_, ?_⟩, ?_⟩
    · ext
      have h := LinearMap.congr_fun N.d₀_comp_d₁ n
      simp only [LinearMap.comp_apply] at h
      simp [h]
    · ext
      simp
    · simp

/-- A homomorphism between different factorizations of `w = b a`: the pair `(1, b)` from
`R --a--> R --b--> R` to `R --ba--> R --1--> R`. -/
theorem exists_homModule_rankOne (a b : R) :
    ∃ f : homModule (ofMul a b (b * a) rfl) (ofMul (b * a) 1 (b * a) (one_mul _)),
      f.1 = (LinearMap.id, b • LinearMap.id) :=
  ⟨⟨(LinearMap.id, b • LinearMap.id), by
      ext
      simp [ofMul, mul_comm], by
      ext
      simp [ofMul]⟩, rfl⟩

/-- When `a` is not a zero divisor, an endomorphism of `R --a--> R --b--> R` is the
multiplication by one element of `R` in both degrees: evaluating the component of degree zero
at `1` is a bijection onto `R`, and the two components agree. -/
theorem bijective_homModule_rankOne_of_left (a b w : R) (h : b * a = w)
    (ha : ∀ x : R, a * x = 0 → x = 0) :
    (Function.Bijective fun f : homModule (ofMul a b w h) (ofMul a b w h) =>
        (f.1.1 : R →ₗ[R] R) 1) ∧
      ∀ f : homModule (ofMul a b w h) (ofMul a b w h), (f.1.2 : R →ₗ[R] R) = f.1.1 := by
  have key : ∀ f : homModule (ofMul a b w h) (ofMul a b w h),
      (f.1.2 : R →ₗ[R] R) = f.1.1 := by
    intro f
    refine LinearMap.ext_ring ?_
    have h1 := LinearMap.congr_fun f.2.1 (1 : R)
    have e1 : a • (f.1.1 : R →ₗ[R] R) 1 = (f.1.2 : R →ₗ[R] R) (a • (1 : R)) := h1
    rw [map_smul, smul_eq_mul, smul_eq_mul] at e1
    have h2 : a * ((f.1.1 : R →ₗ[R] R) 1 - (f.1.2 : R →ₗ[R] R) 1) = 0 := by
      rw [mul_sub, e1, sub_self]
    exact (sub_eq_zero.1 (ha _ h2)).symm
  refine ⟨⟨fun f g hfg => ?_, fun c => ?_⟩, key⟩
  · have h₀ : f.1.1 = g.1.1 := LinearMap.ext_ring hfg
    exact Subtype.ext (Prod.ext h₀ (by rw [key f, key g, h₀]))
  · refine ⟨⟨(c • LinearMap.id, c • LinearMap.id), ?_, ?_⟩, ?_⟩
    · ext
      simp [mul_comm]
    · ext
      simp [mul_comm]
    · simp

/-- When `b` is not a zero divisor, likewise: an endomorphism of `R --a--> R --b--> R` is the
multiplication by one element of `R` in both degrees. -/
theorem bijective_homModule_rankOne_of_right (a b w : R) (h : b * a = w)
    (hb : ∀ x : R, b * x = 0 → x = 0) :
    (Function.Bijective fun f : homModule (ofMul a b w h) (ofMul a b w h) =>
        (f.1.1 : R →ₗ[R] R) 1) ∧
      ∀ f : homModule (ofMul a b w h) (ofMul a b w h), (f.1.2 : R →ₗ[R] R) = f.1.1 := by
  have key : ∀ f : homModule (ofMul a b w h) (ofMul a b w h),
      (f.1.2 : R →ₗ[R] R) = f.1.1 := by
    intro f
    refine LinearMap.ext_ring ?_
    have h1 := LinearMap.congr_fun f.2.2 (1 : R)
    have e1 : b • (f.1.2 : R →ₗ[R] R) 1 = (f.1.1 : R →ₗ[R] R) (b • (1 : R)) := h1
    rw [map_smul, smul_eq_mul, smul_eq_mul] at e1
    have h2 : b * ((f.1.2 : R →ₗ[R] R) 1 - (f.1.1 : R →ₗ[R] R) 1) = 0 := by
      rw [mul_sub, e1, sub_self]
    exact sub_eq_zero.1 (hb _ h2)
  refine ⟨⟨fun f g hfg => ?_, fun c => ?_⟩, key⟩
  · have h₀ : f.1.1 = g.1.1 := LinearMap.ext_ring hfg
    exact Subtype.ext (Prod.ext h₀ (by rw [key f, key g, h₀]))
  · refine ⟨⟨(c • LinearMap.id, c • LinearMap.id), ?_, ?_⟩, ?_⟩
    · ext
      simp [mul_comm]
    · ext
      simp [mul_comm]
    · simp

end

/-- Over the integers, the homomorphisms from `ℤ --2--> ℤ --3--> ℤ` to `ℤ --3--> ℤ --2--> ℤ`,
two factorizations of `6`, are the integer multiples of the pair `(2, 3)`. -/
theorem homModule_six :
    (∃ f : homModule (ofMul (2 : ℤ) 3 6 rfl) (ofMul (3 : ℤ) 2 6 rfl),
        f.1 = ((2 : ℤ) • LinearMap.id, (3 : ℤ) • LinearMap.id)) ∧
      ∀ f : homModule (ofMul (2 : ℤ) 3 6 rfl) (ofMul (3 : ℤ) 2 6 rfl),
        ∃ k : ℤ, f.1 = ((2 * k) • LinearMap.id, (3 * k) • LinearMap.id) := by
  refine ⟨⟨⟨((2 : ℤ) • LinearMap.id, (3 : ℤ) • LinearMap.id), ?_, ?_⟩, rfl⟩, fun f => ?_⟩
  · ext
    simp
  · ext
    simp
  · have h1 := LinearMap.congr_fun f.2.1 (1 : ℤ)
    have e1 : (3 : ℤ) • (f.1.1 : ℤ →ₗ[ℤ] ℤ) 1 = (f.1.2 : ℤ →ₗ[ℤ] ℤ) ((2 : ℤ) • (1 : ℤ)) := h1
    rw [map_smul, smul_eq_mul, smul_eq_mul] at e1
    obtain ⟨c, hc⟩ : ∃ c : ℤ, (f.1.1 : ℤ →ₗ[ℤ] ℤ) 1 = c := ⟨_, rfl⟩
    obtain ⟨c', hc'⟩ : ∃ c' : ℤ, (f.1.2 : ℤ →ₗ[ℤ] ℤ) 1 = c' := ⟨_, rfl⟩
    rw [hc, hc'] at e1
    have e2 : (3 : ℤ) * c = 2 * c' := e1
    refine ⟨c / 2, Prod.ext (LinearMap.ext_ring ?_) (LinearMap.ext_ring ?_)⟩
    · refine hc.trans ?_
      simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, mul_one]
      omega
    · refine hc'.trans ?_
      simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, mul_one]
      omega

/-- The pair of identity maps is not a homomorphism from `ℤ --2--> ℤ --3--> ℤ` to
`ℤ --3--> ℤ --2--> ℤ`: it does not commute with the differentials. -/
theorem not_exists_homModule_six_id :
    ¬ ∃ f : homModule (ofMul (2 : ℤ) 3 6 rfl) (ofMul (3 : ℤ) 2 6 rfl),
      f.1 = (LinearMap.id, LinearMap.id) := by
  rintro ⟨f, hf⟩
  obtain ⟨k, hk⟩ := homModule_six.2 f
  have h := congrArg (fun p : (ℤ →ₗ[ℤ] ℤ) × (ℤ →ₗ[ℤ] ℤ) => p.1 1) (hf.symm.trans hk)
  simp at h
  omega

/-- The integers in degree zero, as a two-periodic complex with zero differentials. -/
abbrev intZero : Duplex.{0} ℤ 0 where
  X₀ := ModuleCat.of ℤ ℤ
  X₁ := ModuleCat.of ℤ PUnit
  d₀ := 0
  d₁ := 0
  d₁_comp_d₀ := by simp
  d₀_comp_d₁ := by simp

/-- The integers modulo two in degree zero, with zero differentials. -/
abbrev zmodZero : Duplex.{0} ℤ 0 where
  X₀ := ModuleCat.of ℤ (ZMod 2)
  X₁ := ModuleCat.of ℤ PUnit
  d₀ := 0
  d₁ := 0
  d₁_comp_d₀ := by simp
  d₀_comp_d₁ := by simp

/-- Reduction modulo two is a nonzero homomorphism from `ℤ` to `ℤ/2`, both in degree zero. -/
theorem exists_homModule_intZero_zmodZero_ne_zero : ∃ f : homModule intZero zmodZero, f ≠ 0 := by
  refine ⟨⟨((Int.castAddHom (ZMod 2)).toIntLinearMap, 0), rfl, rfl⟩, fun h => ?_⟩
  have h1 : ((Int.castAddHom (ZMod 2)).toIntLinearMap : ℤ →ₗ[ℤ] ZMod 2) 1 =
      (0 : ℤ →ₗ[ℤ] ZMod 2) 1 :=
    congrArg (fun f : homModule intZero zmodZero => (f.1.1 : ℤ →ₗ[ℤ] ZMod 2) 1) h
  simp at h1

/-- There is no nonzero homomorphism back: the direction of the homomorphisms matters. -/
theorem homModule_zmodZero_intZero_eq_zero (f : homModule zmodZero intZero) : f = 0 := by
  refine Subtype.ext (Prod.ext ?_ (LinearMap.ext fun x => Subsingleton.elim _ _))
  refine LinearMap.ext fun x => ?_
  have h2 : (2 : ℤ) • (f.1.1 : ZMod 2 →ₗ[ℤ] ℤ) x = 0 := by
    rw [← map_smul]
    have : (2 : ℤ) • x = 0 := by
      revert x
      decide
    rw [this, map_zero]
  exact (smul_eq_zero.1 h2).resolve_left (by norm_num)

end Duplex
