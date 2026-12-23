import Canon.Algebra.Homology.MatrixFactorization.AllCategory
import Canon.Algebra.Homology.MatrixFactorization.ArcFactorization
import Canon.Algebra.Homology.MatrixFactorization.Category
import Mathlib.Algebra.Module.ZMod
import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors

namespace MatrixFactorization

universe v u

open CategoryTheory Limits

section General

variable {R : Type u} [CommRing R] {w : R}

/-- The objects of `MF^all_w` form the type `MatrixFactorization R w` of factorizations. -/
theorem allCategory_carrier : (AllCategory.{v} R w).carrier = MatrixFactorization.{v} R w :=
  rfl

/-- Objects: a duplex underlies an object of `MF^all_w` exactly when both its modules are free. -/
theorem exists_duplex_eq_iff (D : Duplex.{v} R w) :
    (∃ M : AllCategory.{v} R w, AllCategory.duplex M = D) ↔
      Module.Free R D.X₀ ∧ Module.Free R D.X₁ :=
  ⟨by rintro ⟨M, rfl⟩; exact M.property, fun h => ⟨⟨D, h⟩, rfl⟩⟩

/-- Morphisms: the morphisms `M ⟶ N` of `MF^all_w` are exactly the homomorphisms of the underlying
duplexes, with nothing identified and nothing added. -/
theorem hom_bijective (M N : AllCategory.{v} R w) :
    Function.Bijective fun f : M ⟶ N => (f.hom : AllCategory.duplex M ⟶ AllCategory.duplex N) :=
  ⟨fun _ _ h => ObjectProperty.hom_ext _ h, fun f => ⟨ObjectProperty.homMk f, rfl⟩⟩

/-- Composition in `MF^all_w` is composition of the two components. -/
theorem comp_hom {M N P : AllCategory.{v} R w} (f : M ⟶ N) (g : N ⟶ P) :
    (f ≫ g).hom.f₀ = g.hom.f₀ ∘ₗ f.hom.f₀ ∧ (f ≫ g).hom.f₁ = g.hom.f₁ ∘ₗ f.hom.f₁ :=
  ⟨rfl, rfl⟩

/-- The `R`-module structure of `Hom_MF(M, N)` is the componentwise one of homomorphisms of
duplexes. -/
theorem smul_add_hom {M N : AllCategory.{v} R w} (r : R) (f g : M ⟶ N) :
    (r • f + g).hom.f₀ = r • f.hom.f₀ + g.hom.f₀ ∧ (r • f + g).hom.f₁ = r • f.hom.f₁ + g.hom.f₁ :=
  ⟨rfl, rfl⟩

/-- Composition in `MF^all_w` is `R`-bilinear. -/
theorem smul_add_comp_and_comp_smul_add {M N P : AllCategory.{v} R w} (r : R) (f f' : M ⟶ N)
    (g g' : N ⟶ P) :
    (r • f + f') ≫ g = r • (f ≫ g) + f' ≫ g ∧ f ≫ (r • g + g') = r • (f ≫ g) + f ≫ g' :=
  ⟨by rw [Preadditive.add_comp, Linear.smul_comp], by rw [Preadditive.comp_add, Linear.comp_smul]⟩

/-- `MF^all_w` has a zero object: the factorization `0 → 0 → 0`. -/
theorem hasZeroObject_allCategory : HasZeroObject (AllCategory.{v} R w) :=
  ⟨⟨⟨⟨ModuleCat.of R PUnit, ModuleCat.of R PUnit, 0, 0,
        LinearMap.ext fun _ => Subsingleton.elim _ _, LinearMap.ext fun _ => Subsingleton.elim _ _⟩,
      Module.Free.of_subsingleton R PUnit, Module.Free.of_subsingleton R PUnit⟩,
    (IsZero.iff_id_eq_zero _).2 <| ObjectProperty.hom_ext _ <| Duplex.Hom.ext
      (LinearMap.ext fun _ => Subsingleton.elim _ _)
      (LinearMap.ext fun _ => Subsingleton.elim _ _)⟩⟩

/-- `MF^all_w` is additive: the direct sum `M ⊕ N` of two factorizations, with the inclusions and
projections of its two summands, is their biproduct. -/
theorem exists_binaryBicone_directSum (M N : AllCategory.{v} R w) :
    ∃ b : BinaryBicone M N, b.pt = directSum M N ∧ Nonempty b.IsBilimit :=
  ⟨{  pt := directSum M N
      fst := ObjectProperty.homMk ⟨LinearMap.fst R _ _, LinearMap.fst R _ _, rfl, rfl⟩
      snd := ObjectProperty.homMk ⟨LinearMap.snd R _ _, LinearMap.snd R _ _, rfl, rfl⟩
      inl := ObjectProperty.homMk ⟨LinearMap.inl R _ _, LinearMap.inl R _ _,
        LinearMap.ext fun _ => Prod.ext rfl (map_zero N.obj.d₀).symm,
        LinearMap.ext fun _ => Prod.ext rfl (map_zero N.obj.d₁).symm⟩
      inr := ObjectProperty.homMk ⟨LinearMap.inr R _ _, LinearMap.inr R _ _,
        LinearMap.ext fun _ => Prod.ext (map_zero M.obj.d₀).symm rfl,
        LinearMap.ext fun _ => Prod.ext (map_zero M.obj.d₁).symm rfl⟩
      inl_fst := rfl
      inl_snd := rfl
      inr_fst := rfl
      inr_snd := rfl }, rfl,
    ⟨isBinaryBilimitOfTotal _ <| ObjectProperty.hom_ext _ <| Duplex.Hom.ext
      (LinearMap.ext fun x => Prod.ext (add_zero x.1) (zero_add x.2))
      (LinearMap.ext fun x => Prod.ext (add_zero x.1) (zero_add x.2))⟩⟩

/-- `MF^all_w` has binary biproducts. -/
theorem hasBinaryBiproducts_allCategory : HasBinaryBiproducts (AllCategory.{v} R w) :=
  ⟨fun M N => by
    obtain ⟨b, -, ⟨hb⟩⟩ := exists_binaryBicone_directSum M N
    exact HasBinaryBiproduct.mk ⟨b, hb⟩⟩

/-- The `R`-module `Hom_MF(M, M)` computed for `M = (R → 0 → R)`, a factorization of `0`: taking
the value at `1` of the component in degree `0` is an `R`-linear isomorphism of `Hom_MF(M, M)` onto
`R`, which sends the identity to `1` and composites to products. -/
theorem exists_linearEquiv_end :
    ∃ (M : AllCategory.{u} R (0 : R)) (e : (M ⟶ M) ≃ₗ[R] R),
      e (𝟙 M) = 1 ∧ ∀ f g : M ⟶ M, e (f ≫ g) = e g * e f := by
  let M : AllCategory.{u} R (0 : R) := ⟨⟨ModuleCat.of R R, ModuleCat.of R PUnit, 0, 0,
    LinearMap.ext fun _ => (zero_smul R _).symm, LinearMap.ext fun _ => Subsingleton.elim _ _⟩,
    Module.Free.self R, Module.Free.of_subsingleton R PUnit⟩
  refine ⟨M, ⟨⟨⟨fun f => f.hom.f₀ (1 : R), fun _ _ => rfl⟩, fun _ _ => rfl⟩,
    fun r => ObjectProperty.homMk ⟨r • LinearMap.id, 0, rfl,
      LinearMap.ext fun _ => (smul_zero r).trans (map_zero _).symm⟩,
    fun f => ObjectProperty.hom_ext _ <| Duplex.Hom.ext (LinearMap.ext fun (x : R) => ?_)
      (LinearMap.ext fun _ => Subsingleton.elim _ _), fun r => by
      show (r • (LinearMap.id : R →ₗ[R] R)) (1 : R) = r
      rw [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, mul_one]⟩,
    rfl, fun f g => ?_⟩
  · show f.hom.f₀ (1 : R) • x = f.hom.f₀ x
    rw [smul_eq_mul, mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  · show g.hom.f₀ (f.hom.f₀ (1 : R)) = g.hom.f₀ (1 : R) * f.hom.f₀ (1 : R)
    rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]

end General

section Examples

/-- The source's example of an empty set of variables: over a field every duplex is a
factorization, so `MF^all_0` over `ℚ` is the category of all 2-periodic complexes of `ℚ`-vector
spaces. -/
theorem exists_duplex_eq_of_field {K : Type u} [Field K] {w : K} (D : Duplex.{v} K w) :
    ∃ M : AllCategory.{v} K w, AllCategory.duplex M = D :=
  ⟨⟨D, Module.Free.of_divisionRing K _, Module.Free.of_divisionRing K _⟩, rfl⟩

/-- Factorizations of infinite rank are objects of `MF^all_w`: `ℤ^(ℕ) → 0 → ℤ^(ℕ)` is one. -/
theorem exists_duplex_eq_of_infinite_rank :
    ∃ M : AllCategory.{0} ℤ 0,
      AllCategory.duplex M =
        ⟨ModuleCat.of ℤ (ℕ →₀ ℤ), ModuleCat.of ℤ PUnit, 0, 0, by simp, by simp⟩ :=
  ⟨⟨_, (inferInstance : Module.Free ℤ (ℕ →₀ ℤ)), Module.Free.of_subsingleton ℤ PUnit⟩, rfl⟩

/-- The duplex `ℤ/2 → 0 → ℤ/2` over `ℤ` is not an object of `MF^all_0`: its module in degree `0`
is not free. -/
theorem not_exists_duplex_eq_zmod_zero :
    ¬ ∃ M : AllCategory.{0} ℤ 0,
      AllCategory.duplex M =
        ⟨ModuleCat.of ℤ (ZMod 2), ModuleCat.of ℤ PUnit, 0, 0, by simp, by simp⟩ := by
  rintro ⟨M, hM⟩
  have h : Module.Free ℤ (ZMod 2) := by
    have h₀ : Module.Free ℤ (AllCategory.duplex M).X₀ := M.property.1
    rw [hM] at h₀
    exact h₀
  have e : (1 : ZMod 2) = 0 :=
    Module.IsTorsionFree.isSMulRegular (IsRegular.of_ne_zero (two_ne_zero (α := ℤ))) (by decide)
  revert e
  decide

/-- The duplex `0 → ℤ/2 → 0` over `ℤ` is not an object of `MF^all_0`: its module in degree `1` is
not free. -/
theorem not_exists_duplex_eq_zero_zmod :
    ¬ ∃ M : AllCategory.{0} ℤ 0,
      AllCategory.duplex M =
        ⟨ModuleCat.of ℤ PUnit, ModuleCat.of ℤ (ZMod 2), 0, 0, by simp, by simp⟩ := by
  rintro ⟨M, hM⟩
  have h : Module.Free ℤ (ZMod 2) := by
    have h₁ : Module.Free ℤ (AllCategory.duplex M).X₁ := M.property.2
    rw [hM] at h₁
    exact h₁
  have e : (1 : ZMod 2) = 0 :=
    Module.IsTorsionFree.isSMulRegular (IsRegular.of_ne_zero (two_ne_zero (α := ℤ))) (by decide)
  revert e
  decide

/-- Morphisms see both degrees: a factorization whose module in degree `1` is not zero is not a
zero object of `MF^all_w`, whatever its module in degree `0`; so `0 → ℤ → 0` is not one. -/
theorem not_isZero_of_nontrivial {R : Type u} [CommRing R] {w : R} (M : AllCategory.{v} R w)
    [Nontrivial (AllCategory.duplex M).X₁] : ¬ IsZero M := fun h => by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne (AllCategory.duplex M).X₁
  have e := congrArg (fun f : M ⟶ M => f.hom.f₁) ((IsZero.iff_id_eq_zero M).1 h)
  exact hxy ((LinearMap.congr_fun e x).trans (LinearMap.congr_fun e y).symm)

/-- The factorization `0 → ℤ → 0` of `0`, whose module in degree `0` is zero, is not a zero object
of `MF^all_0`: its identity is not the zero homomorphism. -/
theorem not_isZero_of_duplex_eq (M : AllCategory.{0} ℤ 0)
    (hM : AllCategory.duplex M =
      ⟨ModuleCat.of ℤ PUnit, ModuleCat.of ℤ ℤ, 0, 0, by simp, by simp⟩) : ¬ IsZero M := by
  have : Nontrivial (AllCategory.duplex M).X₁ := by
    rw [hM]
    exact (inferInstance : Nontrivial ℤ)
  exact not_isZero_of_nontrivial M

/-- Homotopic homomorphisms stay distinct in `MF^all_w`: on the contractible factorization
`ℤ --1--> ℤ --0--> ℤ` the identity is homotopic to zero and is not zero. -/
theorem exists_id_ne_zero_and_homotopic :
    ∃ M : AllCategory.{0} ℤ 0, 𝟙 M ≠ 0 ∧
      Duplex.homotopic (𝟙 M : M ⟶ M).hom (0 : AllCategory.duplex M ⟶ AllCategory.duplex M) := by
  let M : AllCategory.{0} ℤ 0 := ⟨⟨ModuleCat.of ℤ ℤ, ModuleCat.of ℤ ℤ, LinearMap.id, 0, by simp,
    by simp⟩, Module.Free.self ℤ, Module.Free.self ℤ⟩
  refine ⟨M, fun h => ?_, ⟨⟨0, LinearMap.id, ?_, ?_⟩⟩⟩
  · have e := congrArg (fun f : M ⟶ M => f.hom.f₀ (1 : ℤ)) h
    exact one_ne_zero (α := ℤ) e
  · exact LinearMap.ext fun (x : ℤ) => by
      show x - 0 = x + 0
      rw [sub_zero, add_zero]
  · exact LinearMap.ext fun (x : ℤ) => by
      show x - 0 = 0 + x
      rw [sub_zero, zero_add]

end Examples

section Potential

variable {R : Type u} [CommRing R] {w : R}

/-- The composite law of an object of `MF^all_w`, for any potential: `d₁ ∘ d₀` and `d₀ ∘ d₁` are
both multiplication by `w` itself. -/
theorem d₁_d₀_apply_and_d₀_d₁_apply (M : AllCategory.{v} R w) (x : (AllCategory.duplex M).X₀)
    (y : (AllCategory.duplex M).X₁) :
    (AllCategory.duplex M).d₁ ((AllCategory.duplex M).d₀ x) = w • x ∧
      (AllCategory.duplex M).d₀ ((AllCategory.duplex M).d₁ y) = w • y :=
  ⟨LinearMap.congr_fun (AllCategory.duplex M).d₁_comp_d₀ x,
    LinearMap.congr_fun (AllCategory.duplex M).d₀_comp_d₁ y⟩

/-- Over a domain and for a nonzero potential, both maps of an object of `MF^all_w` are
injective. -/
theorem injective_d₀_and_injective_d₁ [IsDomain R] (hw : w ≠ 0) (M : AllCategory.{v} R w) :
    Function.Injective (AllCategory.duplex M).d₀ ∧
      Function.Injective (AllCategory.duplex M).d₁ := by
  have h₀ : Module.Free R (AllCategory.duplex M).X₀ := M.property.1
  have h₁ : Module.Free R (AllCategory.duplex M).X₁ := M.property.2
  refine ⟨fun x x' h => ?_, fun y y' h => ?_⟩
  · have e := congrArg (AllCategory.duplex M).d₁ h
    rw [(d₁_d₀_apply_and_d₀_d₁_apply M x 0).1, (d₁_d₀_apply_and_d₀_d₁_apply M x' 0).1] at e
    exact smul_right_injective _ hw e
  · have e := congrArg (AllCategory.duplex M).d₀ h
    rw [(d₁_d₀_apply_and_d₀_d₁_apply M 0 y).2, (d₁_d₀_apply_and_d₀_d₁_apply M 0 y').2] at e
    exact smul_right_injective _ hw e

/-- Over a domain and for a nonzero potential, the two modules of an object of `MF^all_w` have the
same rank: the two matrices of a factorization are square of the same size. -/
theorem rank_X₀_eq_rank_X₁ [IsDomain R] (hw : w ≠ 0) (M : AllCategory.{v} R w) :
    Module.rank R (AllCategory.duplex M).X₀ = Module.rank R (AllCategory.duplex M).X₁ :=
  le_antisymm (LinearMap.rank_le_of_injective _ (injective_d₀_and_injective_d₁ hw M).1)
    (LinearMap.rank_le_of_injective _ (injective_d₀_and_injective_d₁ hw M).2)

/-- For the nonzero potential `6` over `ℤ` no object of `MF^all_6` has modules `ℤ` and `0`. -/
theorem not_exists_X₀_eq_and_X₁_eq :
    ¬ ∃ M : AllCategory.{0} ℤ 6, (AllCategory.duplex M).X₀ = ModuleCat.of ℤ ℤ ∧
      (AllCategory.duplex M).X₁ = ModuleCat.of ℤ PUnit := by
  rintro ⟨M, h₀, h₁⟩
  have e := rank_X₀_eq_rank_X₁ (by norm_num : (6 : ℤ) ≠ 0) M
  rw [h₀, h₁] at e
  have e₀ : Module.rank ℤ (ModuleCat.of ℤ ℤ) = 1 := Module.rank_self ℤ
  have e₁ : Module.rank ℤ (ModuleCat.of ℤ PUnit) = 0 := rank_punit ℤ
  rw [e₀, e₁] at e
  exact one_ne_zero e

/-- The potential `x^{n+1} - y^{n+1}` of the source's example is not zero in `ℚ[[x, y]]`. -/
theorem X_pow_sub_X_pow_ne_zero (n : ℕ) :
    (MvPowerSeries.X 0 ^ (n + 1) - MvPowerSeries.X 1 ^ (n + 1) : MvPowerSeries (Fin 2) ℚ) ≠ 0 := by
  classical
  intro h
  have e := congrArg (MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) (n + 1))) h
  rw [map_sub, MvPowerSeries.coeff_X_pow, MvPowerSeries.coeff_X_pow, if_pos rfl, if_neg, sub_zero,
    map_zero] at e
  · exact one_ne_zero e
  · intro h'
    have := DFunLike.congr_fun h' (0 : Fin 2)
    simp at this

/-- The source's example: over `R = ℚ[[x, y]]` the arc factorization `L^x_y`,
`R --π_xy--> R --(x - y)--> R`, is an object of `MF^all_w` for the nonzero potential
`w = x^{n+1} - y^{n+1}`. -/
theorem exists_duplex_eq_arcFactorization (n : ℕ) :
    ∃ M : AllCategory.{0} (MvPowerSeries (Fin 2) ℚ)
        (MvPowerSeries.X 0 ^ (n + 1) - MvPowerSeries.X 1 ^ (n + 1)),
      AllCategory.duplex M =
        Duplex.arcFactorization n (MvPowerSeries.X 0) (MvPowerSeries.X 1) :=
  ⟨⟨Duplex.arcFactorization n (MvPowerSeries.X 0) (MvPowerSeries.X 1), Module.Free.self _,
    Module.Free.self _⟩, rfl⟩

/-- Homomorphisms commute with both maps, and for a nonzero potential this is a real constraint.
For `x ≠ y` in a domain `A`, every endomorphism of the arc factorization `L^x_y` in `MF^all_w`,
`w = x^{n+1} - y^{n+1}`, is multiplication by one and the same element of `A` in both degrees:
`f ↦ f⁰(1)` is an `A`-linear isomorphism of `Hom_MF(L^x_y, L^x_y)` onto `A`, sending the identity
to `1` and composites to products. -/
theorem exists_linearEquiv_end_arcFactorization {A : Type u} [CommRing A] [IsDomain A] (n : ℕ)
    {x y : A} (hxy : x ≠ y) :
    ∃ (M : AllCategory.{u} A (x ^ (n + 1) - y ^ (n + 1))) (e : (M ⟶ M) ≃ₗ[A] A),
      AllCategory.duplex M = Duplex.arcFactorization n x y ∧ e (𝟙 M) = 1 ∧
        (∀ (f : M ⟶ M) (a : (AllCategory.duplex M).X₀), f.hom.f₀ a = e f • a) ∧
        (∀ (f : M ⟶ M) (b : (AllCategory.duplex M).X₁), f.hom.f₁ b = e f • b) ∧
        ∀ f g : M ⟶ M, e (f ≫ g) = e g * e f := by
  let M : AllCategory.{u} A (x ^ (n + 1) - y ^ (n + 1)) :=
    ⟨Duplex.arcFactorization n x y, Module.Free.self A, Module.Free.self A⟩
  have h₀ : ∀ (f : M ⟶ M) (a : A), f.hom.f₀ a = f.hom.f₀ (1 : A) * a := fun f a => by
    rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  have h₁ : ∀ (f : M ⟶ M) (b : A), f.hom.f₁ b = f.hom.f₀ (1 : A) * b := fun f b => by
    have c : f.hom.f₀ ((x - y) * b) = (x - y) * f.hom.f₁ b := LinearMap.congr_fun f.hom.comm₁ b
    rw [h₀ f, mul_left_comm] at c
    exact (mul_left_cancel₀ (sub_ne_zero.2 hxy) c).symm
  refine ⟨M, ⟨⟨⟨fun f => f.hom.f₀ (1 : A), fun _ _ => rfl⟩, fun _ _ => rfl⟩,
    fun r => ObjectProperty.homMk ⟨r • LinearMap.id, r • LinearMap.id,
      LinearMap.ext fun (a : A) => (mul_smul_comm r _ a).symm,
      LinearMap.ext fun (a : A) => (mul_smul_comm r _ a).symm⟩,
    fun f => ObjectProperty.hom_ext _ <| Duplex.Hom.ext (LinearMap.ext fun (a : A) => ?_)
      (LinearMap.ext fun (b : A) => ?_), fun r => ?_⟩,
    rfl, rfl, h₀, h₁, fun f g => ?_⟩
  · show f.hom.f₀ (1 : A) * a = f.hom.f₀ a
    exact (h₀ f a).symm
  · show f.hom.f₀ (1 : A) * b = f.hom.f₁ b
    exact (h₁ f b).symm
  · show r * 1 = r
    exact mul_one r
  · show g.hom.f₀ (f.hom.f₀ (1 : A)) = g.hom.f₀ (1 : A) * f.hom.f₀ (1 : A)
    exact h₀ g _

/-- The source's case of the last test: the two variables of `ℚ[[x, y]]` are distinct. -/
theorem X_zero_ne_X_one : (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ) ≠ MvPowerSeries.X 1 := by
  classical
  intro h
  have e := congrArg (MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) 1)) h
  rw [MvPowerSeries.coeff_X, MvPowerSeries.coeff_X, if_pos rfl, if_neg] at e
  · exact one_ne_zero e
  · intro h'
    have := DFunLike.congr_fun h' (0 : Fin 2)
    simp at this

/-- The source's case of the endomorphisms: over `R = ℚ[[x, y]]`, `f ↦ f⁰(1)` identifies
`Hom_MF(L^x_y, L^x_y)` with `R`. -/
theorem exists_linearEquiv_end_arcFactorization_X (n : ℕ) :
    ∃ (M : AllCategory.{0} (MvPowerSeries (Fin 2) ℚ)
        (MvPowerSeries.X 0 ^ (n + 1) - MvPowerSeries.X 1 ^ (n + 1)))
      (e : (M ⟶ M) ≃ₗ[MvPowerSeries (Fin 2) ℚ] MvPowerSeries (Fin 2) ℚ),
      AllCategory.duplex M =
          Duplex.arcFactorization n (MvPowerSeries.X 0) (MvPowerSeries.X 1) ∧
        e (𝟙 M) = 1 ∧ ∀ f g : M ⟶ M, e (f ≫ g) = e g * e f := by
  have : IsDomain (MvPowerSeries (Fin 2) ℚ) := NoZeroDivisors.to_isDomain _
  obtain ⟨M, e, hM, h1, -, -, hmul⟩ := exists_linearEquiv_end_arcFactorization n X_zero_ne_X_one
  exact ⟨M, e, hM, h1, hmul⟩

end Potential

end MatrixFactorization
