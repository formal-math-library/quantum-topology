import Canon.Algebra.Homology.MatrixFactorization.Category
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.Localization.FractionRing

universe u

open CategoryTheory MvPolynomial

local notation "𝒫" => MvPolynomial (Fin 2) ℤ

noncomputable section

namespace MatrixFactorization

namespace CategorySanity

/-- The rank-one factorization `R --x--> R --y--> R` of `w = x y`. -/
abbrev rankOne {R : Type u} [CommRing R] (x y : R) {w : R} (h : x * y = w) :
    MatrixFactorization.{u} R w :=
  ⟨{ X₀ := ModuleCat.of R R
     X₁ := ModuleCat.of R R
     d₀ := x • LinearMap.id
     d₁ := y • LinearMap.id
     d₁_comp_d₀ := LinearMap.ext fun a => show y • x • a = w • a by rw [smul_smul, mul_comm, h]
     d₀_comp_d₁ := LinearMap.ext fun a => show x • y • a = w • a by rw [smul_smul, h] },
    Module.Free.self R, Module.Free.self R⟩

/-- The contractible factorization `R --1--> R --w--> R`. -/
abbrev contractible (R : Type u) [CommRing R] (w : R) : MatrixFactorization.{u} R w :=
  rankOne 1 w (one_mul w)

/-- `ℤ --0--> ℤ --0--> ℤ`, a `(ℤ, 0)`-factorization. -/
abbrev zeroDiff : MatrixFactorization.{0} ℤ 0 := rankOne 0 0 (mul_zero 0)

/-- The factorization `R --x₀--> R --x₁--> R` of `x₀ x₁` over `R = ℤ[x₀, x₁]`. -/
abbrev xy : MatrixFactorization.{0} 𝒫 (X 0 * X 1) := rankOne (X 0) (X 1) rfl

/-- The factorization `R --x₁--> R --x₀--> R` of `x₀ x₁` over `R = ℤ[x₀, x₁]`. -/
abbrev yx : MatrixFactorization.{0} 𝒫 (X 0 * X 1) := rankOne (X 1) (X 0) (mul_comm _ _)

/-- `ℤ^(ℕ) --id--> ℤ^(ℕ) --id--> ℤ^(ℕ)`, an infinite-rank `(ℤ, 1)`-factorization. -/
abbrev infiniteRank : MatrixFactorization.{0} ℤ 1 :=
  ⟨{ X₀ := ModuleCat.of ℤ (ℕ →₀ ℤ)
     X₁ := ModuleCat.of ℤ (ℕ →₀ ℤ)
     d₀ := LinearMap.id
     d₁ := LinearMap.id
     d₁_comp_d₀ := by rw [one_smul, LinearMap.id_comp]
     d₀_comp_d₁ := by rw [one_smul, LinearMap.id_comp] },
    (inferInstance : Module.Free ℤ (ℕ →₀ ℤ)), (inferInstance : Module.Free ℤ (ℕ →₀ ℤ))⟩

/-- `ℤ --0--> ℤ^(ℕ) --0--> ℤ`, a `(ℤ, 0)`-factorization with `rk M⁰ = 1`, `rk M¹ = ℵ₀`. -/
abbrev mixedRank : MatrixFactorization.{0} ℤ 0 :=
  ⟨{ X₀ := ModuleCat.of ℤ ℤ
     X₁ := ModuleCat.of ℤ (ℕ →₀ ℤ)
     d₀ := 0
     d₁ := 0
     d₁_comp_d₀ := by rw [zero_smul, LinearMap.zero_comp]
     d₀_comp_d₁ := by rw [zero_smul, LinearMap.zero_comp] },
    Module.Free.self ℤ, (inferInstance : Module.Free ℤ (ℕ →₀ ℤ))⟩

end CategorySanity

open CategorySanity

/-- The rank-one factorization `R --x--> R --y--> R` has rank one.
Catalogue: qt-def-rank-of-a-matrix-factorization-sanity-1. -/
theorem rank_rankOne {R : Type u} [CommRing R] [Nontrivial R] (x y : R) {w : R}
    (h : x * y = w) : (rankOne x y h).rank = 1 :=
  Module.rank_self R

/-- The factorization `ℤ^(ℕ) ⇄ ℤ^(ℕ)` has infinite rank `ℵ₀`.
Catalogue: qt-def-rank-of-a-matrix-factorization-sanity-2. -/
theorem rank_infiniteRank : infiniteRank.rank = Cardinal.aleph0 :=
  show Module.rank ℤ (ℕ →₀ ℤ) = _ from (rank_finsupp_self' (R := ℤ)).trans Cardinal.mk_nat

/-- Degenerate case `w = 0`: the rank is that of `M⁰`, here `1`, although `rk M¹ = ℵ₀`.
Catalogue: qt-def-rank-of-a-matrix-factorization-sanity-3. -/
theorem rank_mixedRank : mixedRank.rank = 1 :=
  Module.rank_self ℤ

/-- Over `ℤ[x₀, x₁]`, the differential `d⁰` of `(x₀ · x₁) ⊕ (x₁ · x₀)` sends `(1, 1)` to `(x₀, x₁)`.
Catalogue: qt-con-direct-sum-m-n-of-matrix-factorizations-sanity-1. -/
theorem directSum_d₀_apply :
    (directSum xy yx).obj.d₀ ((1, 1) : 𝒫 × 𝒫) = ((X 0, X 1) : 𝒫 × 𝒫) := by
  show ((X 0 : 𝒫) • (1 : 𝒫), (X 1 : 𝒫) • (1 : 𝒫)) = _
  simp

/-- Rank is additive: `rk (M ⊕ N) = rk M + rk N`.
Catalogue: qt-con-direct-sum-m-n-of-matrix-factorizations-sanity-2. -/
theorem rank_directSum {R : Type u} [CommRing R] [StrongRankCondition R] {w : R}
    (M N : MatrixFactorization.{u} R w) : (directSum M N).rank = M.rank + N.rank := by
  have := M.property.1
  have := N.property.1
  exact (rank_prod' : Module.rank R (M.obj.X₀ × N.obj.X₀) = _)

/-- The shift carries a sign: `d⁰` of `(x₀ · x₁)⟨1⟩` is `-x₁`.
Catalogue: qt-con-shifted-factorization-m-1-and-the-shift-functor-on-mf-all-w-sanity-1. -/
theorem signedShift_d₀_apply : (signedShift.obj xy).obj.d₀ (1 : 𝒫) = (-X 1 : 𝒫) := by
  show -((X 1 : 𝒫) • (1 : 𝒫)) = _
  simp

/-- `⟨2⟩ = Id` on objects: shifting twice returns the factorization.
Catalogue: qt-con-shifted-factorization-m-1-and-the-shift-functor-on-mf-all-w-sanity-2. -/
theorem signedShift_signedShift_obj {R : Type u} [CommRing R] {w : R}
    (M : MatrixFactorization.{u} R w) : signedShift.obj (signedShift.obj M) = M := by
  obtain ⟨⟨X₀, X₁, d₀, d₁, h₀, h₁⟩, p⟩ := M
  simp [signedShift]

/-- The `R`-module structure on `HomMF(M, N)` is componentwise: `a (f⁰, f¹) = (a f⁰, a f¹)`.
Catalogue: qt-def-homomorphism-of-matrix-factorizations-hommf-m-n-sanity-1. -/
theorem smul_hom {R : Type u} [CommRing R] {w : R} {M N : MatrixFactorization.{u} R w} (r : R)
    (f : M ⟶ N) : (r • f).hom.f₀ = r • f.hom.f₀ ∧ (r • f).hom.f₁ = r • f.hom.f₁ :=
  ⟨rfl, rfl⟩

/-- The pair `(id, 0)` is not a homomorphism of `ℤ --1--> ℤ --0--> ℤ` to itself: the square with
`d⁰` must commute.
Catalogue: qt-def-homomorphism-of-matrix-factorizations-hommf-m-n-sanity-2. -/
theorem not_exists_hom_id_zero :
    ¬ ∃ f : contractible ℤ 0 ⟶ contractible ℤ 0, f.hom.f₀ = LinearMap.id ∧ f.hom.f₁ = 0 := by
  rintro ⟨f, h₀, h₁⟩
  have e := LinearMap.congr_fun f.hom.comm₀ (1 : ℤ)
  rw [h₀, h₁] at e
  change (0 : ℤ) = (1 : ℤ) • (1 : ℤ) at e
  simp at e

/-- In MF^all_w the identity of the contractible factorization `ℤ --1--> ℤ --0--> ℤ` is not zero.
Catalogue: qt-con-the-category-mf-all-w-of-matrix-factorizations-of-w-sanity-1. -/
theorem id_ne_zero_contractible : 𝟙 (contractible ℤ 0) ≠ 0 := fun h => by
  have e := congrArg (fun f : contractible ℤ 0 ⟶ contractible ℤ 0 => f.hom.f₀ (1 : ℤ)) h
  change (1 : ℤ) = 0 at e
  exact one_ne_zero e

/-- `M ⊕ N` as a binary bicone in MF^all_w, with inclusions `(inl, inl)`, `(inr, inr)` and
projections `(fst, fst)`, `(snd, snd)`. -/
def directSumBicone {R : Type u} [CommRing R] {w : R} (M N : MatrixFactorization.{u} R w) :
    Limits.BinaryBicone M N where
  pt := directSum M N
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
  inr_snd := rfl

/-- MF^all_w is additive: `M ⊕ N`, with the inclusions and projections of its factors, is a
binary biproduct of `M` and `N` in MF^all_w.
Catalogue: qt-con-the-category-mf-all-w-of-matrix-factorizations-of-w-sanity-2. -/
theorem isBilimit_directSumBicone {R : Type u} [CommRing R] {w : R}
    (M N : MatrixFactorization.{u} R w) : Nonempty (directSumBicone M N).IsBilimit :=
  ⟨Limits.isBinaryBilimitOfTotal _ <| ObjectProperty.hom_ext _ <| Duplex.Hom.ext
    (LinearMap.ext fun x => Prod.ext (add_zero x.1) (zero_add x.2))
    (LinearMap.ext fun x => Prod.ext (add_zero x.1) (zero_add x.2))⟩

/-- The identity of `R --1--> R --w--> R` is homotopic to zero, via `h = (0, id)`.
Catalogue: qt-def-chain-homotopy-for-matrix-factorizations-sanity-1. -/
theorem contractible_homotopy (R : Type u) [CommRing R] (w : R) :
    Nonempty (Homotopy (𝟙 (contractible R w)) 0) :=
  ⟨{ h₀ := 0
     h₁ := LinearMap.id
     eq₀ := show LinearMap.id - 0 =
         LinearMap.id ∘ₗ ((1 : R) • LinearMap.id) + (w • LinearMap.id) ∘ₗ 0 by simp
     eq₁ := show LinearMap.id - 0 =
         0 ∘ₗ (w • LinearMap.id) + ((1 : R) • LinearMap.id) ∘ₗ LinearMap.id by simp }⟩

/-- The identity of `ℤ --0--> ℤ --0--> ℤ` is not homotopic to zero.
Catalogue: qt-def-chain-homotopy-for-matrix-factorizations-sanity-2. -/
theorem isEmpty_homotopy_zeroDiff : IsEmpty (Homotopy (𝟙 zeroDiff) 0) :=
  ⟨fun h => by
    have e := LinearMap.congr_fun h.eq₀ (1 : ℤ)
    change (1 : ℤ) - 0 = h.h₁ ((0 : ℤ) • (1 : ℤ)) + (0 : ℤ) • h.h₀ (1 : ℤ) at e
    simp at e⟩

/-- A contractible factorization becomes a zero object of HMF^all_w.
Catalogue: qt-def-homotopy-category-of-matrix-factorizations-sanity-1. -/
theorem isZero_contractible (R : Type u) [CommRing R] (w : R) :
    Limits.IsZero ((Quotient.functor homotopic).obj (contractible R w) : HomotopyCategory R w) := by
  rw [Limits.IsZero.iff_id_eq_zero, ← CategoryTheory.Functor.map_id,
    ← (Quotient.functor homotopic).map_zero (contractible R w) (contractible R w)]
  exact CategoryTheory.Quotient.sound _ (contractible_homotopy R w)

/-- The factorization `ℤ --0--> ℤ --0--> ℤ` is not a zero object of HMF^all_0.
Catalogue: qt-def-homotopy-category-of-matrix-factorizations-sanity-2. -/
theorem not_isZero_zeroDiff :
    ¬ Limits.IsZero ((Quotient.functor homotopic).obj zeroDiff : HomotopyCategory ℤ 0) := by
  rw [Limits.IsZero.iff_id_eq_zero, ← CategoryTheory.Functor.map_id,
    ← (Quotient.functor homotopic).map_zero zeroDiff zeroDiff, Quotient.functor_map_eq_iff]
  exact fun ⟨h⟩ => isEmpty_homotopy_zeroDiff.false h

/-- `ℤ --0--> ℤ^(ℕ) --0--> ℤ` is not an object of HMF'_0: `M¹` has infinite rank although `M⁰`
has rank one.
Catalogue: qt-def-category-hmf-w-of-finite-rank-factorizations-up-to-homotopy-sanity-1. -/
theorem not_exists_finiteRank_mixedRank :
    ¬ ∃ X : FiniteRankHomotopyCategory ℤ 0, X.obj.as = mixedRank := by
  rintro ⟨X, hX⟩
  have h : IsFiniteRank X.obj.as := X.property
  rw [hX] at h
  obtain ⟨-, h₁⟩ := h
  have : Module.Finite ℤ (ℕ →₀ ℤ) := h₁
  have := Module.Finite.finite_basis (Finsupp.basisSingleOne (R := ℤ) (ι := ℕ))
  exact not_finite ℕ

/-- The contractible `ℤ --1--> ℤ --0--> ℤ` is an object of HMF'_0, and a zero object there.
Catalogue: qt-def-category-hmf-w-of-finite-rank-factorizations-up-to-homotopy-sanity-2. -/
theorem isZero_contractible_finiteRank :
    Limits.IsZero (⟨(Quotient.functor homotopic).obj (contractible ℤ 0),
      (⟨Module.Finite.self ℤ, Module.Finite.self ℤ⟩ : Module.Finite ℤ ℤ ∧ Module.Finite ℤ ℤ)⟩ :
        FiniteRankHomotopyCategory ℤ 0) :=
  (Limits.IsZero.iff_id_eq_zero _).2 <| ObjectProperty.hom_ext _ <|
    (Limits.IsZero.iff_id_eq_zero _).1 (isZero_contractible ℤ 0)

/-- Agreement (A12 iii): a homomorphism `f : M → N` of factorizations in `MatrixFactorization R w`
(Mathlib's full-subcategory category structure) is exactly a pair `(f⁰, f¹)` of linear maps making
both squares with `d₀`, `d₁` commute, and the `R`-module structure on `HomMF(M, N) = M ⟶ N`
(Mathlib's `Linear.fullSubcategory`) is componentwise, `a (f⁰, f¹) = (a f⁰, a f¹)`.
Catalogue: qt-def-homomorphism-of-matrix-factorizations-hommf-m-n. -/
theorem hom_mathlib_agreement {R : Type u} [CommRing R] {w : R}
    (M N : MatrixFactorization.{u} R w) (f₀ : M.obj.X₀ →ₗ[R] N.obj.X₀)
    (f₁ : M.obj.X₁ →ₗ[R] N.obj.X₁) :
    ((∃ f : M ⟶ N, f.hom.f₀ = f₀ ∧ f.hom.f₁ = f₁) ↔
      (f₁ ∘ₗ M.obj.d₀ = N.obj.d₀ ∘ₗ f₀ ∧ f₀ ∘ₗ M.obj.d₁ = N.obj.d₁ ∘ₗ f₁)) ∧
    (inferInstance : Linear R (MatrixFactorization.{u} R w)) = Linear.fullSubcategory _ ∧
    ∀ (a : R) (f : M ⟶ N), (a • f).hom.f₀ = a • f.hom.f₀ ∧ (a • f).hom.f₁ = a • f.hom.f₁ := by
  refine ⟨⟨?_, fun ⟨h₀, h₁⟩ => ⟨ObjectProperty.homMk ⟨f₀, f₁, h₀, h₁⟩, rfl, rfl⟩⟩, rfl,
    fun a f => ⟨rfl, rfl⟩⟩
  rintro ⟨f, rfl, rfl⟩
  exact ⟨f.hom.comm₀, f.hom.comm₁⟩

/-- Agreement (A12 iii): MF^all_w is `MatrixFactorization R w` with Mathlib's
`Preadditive.fullSubcategory` structure, in which the sum of homomorphisms is componentwise
`(f⁰, f¹) + (g⁰, g¹) = (f⁰ + g⁰, f¹ + g¹)` and zero is `(0, 0)`; it has binary biproducts
(`M ⊕ N`), and its `R`-linear structure is Mathlib's `Linear.fullSubcategory`.
Catalogue: qt-con-the-category-mf-all-w-of-matrix-factorizations-of-w. -/
theorem category_mathlib_agreement {R : Type u} [CommRing R] {w : R} :
    (inferInstance : Preadditive (MatrixFactorization.{u} R w)) =
      Preadditive.fullSubcategory _ ∧
    (∀ (M N : MatrixFactorization.{u} R w) (f g : M ⟶ N),
      (f + g).hom.f₀ = f.hom.f₀ + g.hom.f₀ ∧ (f + g).hom.f₁ = f.hom.f₁ + g.hom.f₁ ∧
        (0 : M ⟶ N).hom.f₀ = 0 ∧ (0 : M ⟶ N).hom.f₁ = 0) ∧
    Limits.HasBinaryBiproducts (MatrixFactorization.{u} R w) ∧
    (inferInstance : Linear R (MatrixFactorization.{u} R w)) = Linear.fullSubcategory _ :=
  ⟨rfl, fun _ _ _ _ => ⟨rfl, rfl, rfl, rfl⟩,
    ⟨fun M N => Limits.HasBinaryBiproduct.mk
      ⟨directSumBicone M N, (isBilimit_directSumBicone M N).some⟩⟩, rfl⟩

/-- The rank of `ℤ --0--> ℤ --0--> ℤ` is `1`: a rank counting both `M⁰` and `M¹` gives `2`.
Catalogue: qt-def-rank-of-a-matrix-factorization. -/
theorem rank_zero_differential_eq_one :
    rank (⟨⟨ModuleCat.of ℤ ℤ, ModuleCat.of ℤ ℤ, 0, 0, by simp, by simp⟩, Module.Free.self ℤ,
      Module.Free.self ℤ⟩ : MatrixFactorization.{0} ℤ 0) = 1 :=
  Module.rank_self ℤ

/-- `d⁰` of `(ℤ --id--> ℤ --0--> ℤ) ⊕ (ℤ --0--> ℤ --id--> ℤ)` sends `(1, 1)` to `(1, 0)`: pairing
the degrees crosswise (`d_M⁰ × d_N¹`) gives `(1, 1)`.
Catalogue: qt-con-direct-sum-m-n-of-matrix-factorizations. -/
theorem directSum_d₀_apply_one_one :
    (directSum
      (⟨⟨ModuleCat.of ℤ ℤ, ModuleCat.of ℤ ℤ, LinearMap.id, 0, by simp, by simp⟩,
        Module.Free.self ℤ, Module.Free.self ℤ⟩ : MatrixFactorization.{0} ℤ 0)
      (⟨⟨ModuleCat.of ℤ ℤ, ModuleCat.of ℤ ℤ, 0, LinearMap.id, by simp, by simp⟩,
        Module.Free.self ℤ, Module.Free.self ℤ⟩ : MatrixFactorization.{0} ℤ 0)).obj.d₀
      ((1, 1) : ℤ × ℤ) = ((1, 0) : ℤ × ℤ) :=
  rfl

/-- `d⁰` of `(ℤ --0--> ℤ --id--> ℤ)⟨1⟩` is `-id`: the unsigned swap gives `id`.
Catalogue: qt-con-shifted-factorization-m-1-and-the-shift-functor-on-mf-all-w. -/
theorem signedShift_d₀_apply_one :
    (signedShift.obj (⟨⟨ModuleCat.of ℤ ℤ, ModuleCat.of ℤ ℤ, 0, LinearMap.id, by simp, by simp⟩,
      Module.Free.self ℤ, Module.Free.self ℤ⟩ : MatrixFactorization.{0} ℤ 0)).obj.d₀ (1 : ℤ) =
      (-1 : ℤ) :=
  rfl

/-- The identity of `ℤ --id--> ℤ --0--> ℤ` is homotopic to zero via `h = (0, id)`: with the sign
of `d h` flipped, `h¹ = id` and `h¹ = -id` would both be needed.
Catalogue: qt-def-chain-homotopy-for-matrix-factorizations. -/
theorem nonempty_homotopy_id_zero_of_d₀_eq_id :
    Nonempty (Homotopy (𝟙 (⟨⟨ModuleCat.of ℤ ℤ, ModuleCat.of ℤ ℤ, LinearMap.id, 0, by simp,
      by simp⟩, Module.Free.self ℤ, Module.Free.self ℤ⟩ : MatrixFactorization.{0} ℤ 0)) 0) :=
  ⟨{ h₀ := 0
     h₁ := LinearMap.id
     eq₀ := by ext; rfl
     eq₁ := by ext; rfl }⟩

/-- `ℤ --id--> ℤ --0--> ℤ` is a zero object of HMF^all_0: a quotient by equality keeps `𝟙 ≠ 0`.
Catalogue: qt-def-homotopy-category-of-matrix-factorizations. -/
theorem isZero_of_d₀_eq_id :
    Limits.IsZero ((Quotient.functor homotopic).obj (⟨⟨ModuleCat.of ℤ ℤ, ModuleCat.of ℤ ℤ,
      LinearMap.id, 0, by simp, by simp⟩, Module.Free.self ℤ, Module.Free.self ℤ⟩ :
        MatrixFactorization.{0} ℤ 0) : HomotopyCategory ℤ 0) := by
  rw [Limits.IsZero.iff_id_eq_zero, ← CategoryTheory.Functor.map_id,
    ← (Quotient.functor homotopic).map_zero]
  exact CategoryTheory.Quotient.sound _ nonempty_homotopy_id_zero_of_d₀_eq_id

/-- `ℤ --0--> ℤ^(ℕ) --0--> ℤ` is not an object of HMF'_0: asking only `M⁰` to be finitely
generated would let it in.
Catalogue: qt-def-category-hmf-w-of-finite-rank-factorizations-up-to-homotopy. -/
theorem not_exists_finiteRank_of_X₁_infinite :
    ¬ ∃ X : FiniteRankHomotopyCategory ℤ 0, X.obj.as = (⟨⟨ModuleCat.of ℤ ℤ,
      ModuleCat.of ℤ (ℕ →₀ ℤ), 0, 0, by simp, by simp⟩, Module.Free.self ℤ,
        (inferInstance : Module.Free ℤ (ℕ →₀ ℤ))⟩ : MatrixFactorization.{0} ℤ 0) := by
  rintro ⟨X, hX⟩
  have h : IsFiniteRank X.obj.as := X.property
  rw [hX] at h
  have : Module.Finite ℤ (ℕ →₀ ℤ) := h.2
  have := Module.Finite.finite_basis (Finsupp.basisSingleOne (R := ℤ) (ι := ℕ))
  exact not_finite ℕ

/-- In `HomMF(M, M)` for `M = ℤ --0--> ℤ --0--> ℤ`, `(2 • 𝟙)⁰ = 2 • id`: a trivial `R`-action on
homomorphisms gives `id`.
Catalogue: qt-def-homomorphism-of-matrix-factorizations-hommf-m-n. -/
theorem two_smul_id_f₀ :
    ((2 : ℤ) • 𝟙 (⟨⟨ModuleCat.of ℤ ℤ, ModuleCat.of ℤ ℤ, 0, 0, by simp, by simp⟩,
      Module.Free.self ℤ, Module.Free.self ℤ⟩ : MatrixFactorization.{0} ℤ 0)).hom.f₀ =
      (2 : ℤ) • LinearMap.id :=
  rfl

/-- In MF^all_0 the identity of the contractible `ℤ --id--> ℤ --0--> ℤ` is not zero: taking
homomorphisms up to homotopy would make it zero.
Catalogue: qt-con-the-category-mf-all-w-of-matrix-factorizations-of-w. -/
theorem id_ne_zero_of_d₀_eq_id :
    𝟙 (⟨⟨ModuleCat.of ℤ ℤ, ModuleCat.of ℤ ℤ, LinearMap.id, 0, by simp, by simp⟩,
      Module.Free.self ℤ, Module.Free.self ℤ⟩ : MatrixFactorization.{0} ℤ 0) ≠ 0 := fun h => by
  have e := congrArg (fun f => f.hom.f₀ (1 : ℤ)) h
  change (1 : ℤ) = 0 at e
  exact one_ne_zero e

section HomotopyRelation

/-- Homotopy is an equivalence relation on each `Hom_MF(M, N)`. -/
theorem homotopic_equivalence {R : Type u} [CommRing R] {w : R}
    (M N : MatrixFactorization.{u} R w) : Equivalence fun f g : M ⟶ N => homotopic f g :=
  ⟨fun f => Congruence.equivalence.refl f, fun h => Congruence.equivalence.symm h,
    fun h h' => Congruence.equivalence.trans h h'⟩

/-- Homotopy respects composition on both sides. -/
theorem homotopic_comp {R : Type u} [CommRing R] {w : R} {L M N : MatrixFactorization.{u} R w}
    {f f' : L ⟶ M} {g g' : M ⟶ N} (hf : homotopic f f') (hg : homotopic g g') :
    homotopic (f ≫ g) (f' ≫ g') :=
  Congruence.equivalence.trans (HomRel.comp_right g hf) (HomRel.comp_left f' hg)

/-- `f` and `g` are homotopic exactly when `f - g` is null-homotopic. -/
theorem homotopic_iff_sub_homotopic_zero {R : Type u} [CommRing R] {w : R}
    {M N : MatrixFactorization.{u} R w} (f g : M ⟶ N) :
    homotopic f g ↔ homotopic (f - g) 0 := by
  constructor
  · intro h
    have := homotopic_add h (Congruence.equivalence.refl (-g))
    rwa [← sub_eq_add_neg, add_neg_cancel] at this
  · intro h
    have := homotopic_add h (Congruence.equivalence.refl g)
    rwa [sub_add_cancel, zero_add] at this

/-- The null-homotopic homomorphisms form a two-sided ideal. -/
theorem homotopic_zero_ideal {R : Type u} [CommRing R] {w : R}
    {L M N : MatrixFactorization.{u} R w} :
    (∀ f g : M ⟶ N, homotopic f 0 → homotopic g 0 → homotopic (f + g) 0) ∧
    (∀ (f : L ⟶ M) (g : M ⟶ N), homotopic f 0 → homotopic (f ≫ g) 0) ∧
    (∀ (f : L ⟶ M) (g : M ⟶ N), homotopic g 0 → homotopic (f ≫ g) 0) := by
  refine ⟨fun f g hf hg => ?_, fun f g hf => ?_, fun f g hg => ?_⟩
  · simpa using homotopic_add hf hg
  · simpa using HomRel.comp_right g hf
  · simpa using HomRel.comp_left f hg

end HomotopyRelation

section HomotopyExamples

/-- The identity of `ℤ --id--> ℤ --0--> ℤ` is null-homotopic. -/
theorem homotopic_id_zero_of_d₀_eq_id :
    homotopic (𝟙 (⟨⟨ModuleCat.of ℤ ℤ, ModuleCat.of ℤ ℤ, LinearMap.id, 0, by simp, by simp⟩,
      Module.Free.self ℤ, Module.Free.self ℤ⟩ : MatrixFactorization.{0} ℤ 0)) 0 :=
  ⟨{ h₀ := 0
     h₁ := LinearMap.id
     eq₀ := by ext; rfl
     eq₁ := by ext; rfl }⟩

/-- Over `ℤ[x₀, x₁]`, multiplication by `x₀ = ∂w/∂x₁` on the factorization `(x₀, x₁)` of
`w = x₀ x₁` is null-homotopic, via `h = (0, id)`. -/
theorem homotopic_X_zero_smul_id_zero : homotopic ((X 0 : 𝒫) • 𝟙 xy) 0 :=
  ⟨{ h₀ := 0
     h₁ := LinearMap.id
     eq₀ := LinearMap.ext fun a => by
       show (X 0 : 𝒫) • a - 0 = (X 0 : 𝒫) • a + (X 1 : 𝒫) • (0 : 𝒫)
       simp
     eq₁ := LinearMap.ext fun a => by
       show (X 0 : 𝒫) • a - 0 = (0 : 𝒫) + (X 0 : 𝒫) • a
       simp }⟩

/-- Likewise multiplication by `x₁ = ∂w/∂x₀` is null-homotopic, via `h = (id, 0)`. -/
theorem homotopic_X_one_smul_id_zero : homotopic ((X 1 : 𝒫) • 𝟙 xy) 0 :=
  ⟨{ h₀ := LinearMap.id
     h₁ := 0
     eq₀ := LinearMap.ext fun a => by
       show (X 1 : 𝒫) • a - 0 = (0 : 𝒫) + (X 1 : 𝒫) • a
       simp
     eq₁ := LinearMap.ext fun a => by
       show (X 1 : 𝒫) • a - 0 = (X 1 : 𝒫) • a + (X 0 : 𝒫) • (0 : 𝒫)
       simp }⟩

/-- The identity of the factorization `(x₀, x₁)` of `x₀ x₁` over `ℤ[x₀, x₁]` is not
null-homotopic: `1` does not lie in the ideal `(x₀, x₁)`. -/
theorem not_homotopic_id_zero_xy : ¬ homotopic (𝟙 xy) 0 := by
  rintro ⟨h⟩
  have e := LinearMap.congr_fun h.eq₀ (1 : 𝒫)
  change (1 : 𝒫) - 0 = h.h₁ ((X 0 : 𝒫) • (1 : 𝒫)) + (X 1 : 𝒫) • h.h₀ (1 : 𝒫) at e
  rw [map_smul] at e
  have e' := congrArg (constantCoeff (R := ℤ) (σ := Fin 2)) e
  simp at e'

/-- With zero differentials nothing is identified: on `ℤ --0--> ℤ --0--> ℤ`, homotopic
endomorphisms are equal. -/
theorem eq_of_homotopic_zeroDiff (f g : zeroDiff ⟶ zeroDiff) (h : homotopic f g) : f = g := by
  obtain ⟨h⟩ := h
  have e₀ : f.hom.f₀ - g.hom.f₀ = 0 := by
    rw [h.eq₀]; ext; show h.h₁ ((0 : ℤ) • (1 : ℤ)) + (0 : ℤ) • h.h₀ (1 : ℤ) = 0; simp
  have e₁ : f.hom.f₁ - g.hom.f₁ = 0 := by
    rw [h.eq₁]; ext; show h.h₀ ((0 : ℤ) • (1 : ℤ)) + (0 : ℤ) • h.h₁ (1 : ℤ) = 0; simp
  exact ObjectProperty.hom_ext _ (Duplex.Hom.ext (sub_eq_zero.1 e₀) (sub_eq_zero.1 e₁))

end HomotopyExamples

section HomotopyCategoryTests

variable {R : Type u} [CommRing R] {w : R}

/-- The quotient adds nothing: two homomorphisms have the same class in HMF^all_w exactly when
they are homotopic, that is, when their difference is null-homotopic. -/
theorem homotopyCategory_map_eq_iff {M N : MatrixFactorization.{u} R w} (f g : M ⟶ N) :
    (toHomotopyCategory R w).map f = (toHomotopyCategory R w).map g ↔ homotopic (f - g) 0 :=
  (Quotient.functor_map_eq_iff _ f g).trans (homotopic_iff_sub_homotopic_zero f g)

/-- Every morphism of HMF^all_w is the class of a homomorphism of factorizations. -/
theorem homotopyCategory_map_surjective (M N : MatrixFactorization.{u} R w) :
    Function.Surjective fun f : M ⟶ N => (toHomotopyCategory R w).map f :=
  (Quotient.functor homotopic).map_surjective

/-- HMF^all_w has the objects of MF^all_w. -/
theorem homotopyCategory_obj_bijective :
    Function.Bijective (toHomotopyCategory R w).obj :=
  ⟨fun _ _ h => congrArg Quotient.as h, fun X => ⟨X.as, rfl⟩⟩

/-- In HMF of `w = x₀ x₁` over `ℤ[x₀, x₁]`, the variable `x₀` acts by zero on the identity of
the factorization `(x₀, x₁)`. -/
theorem homotopyCategory_X_zero_smul_id :
    (X 0 : 𝒫) • 𝟙 ((toHomotopyCategory 𝒫 (X 0 * X 1)).obj xy) = 0 :=
  show (Quotient.functor homotopic).map ((X 0 : 𝒫) • 𝟙 xy) = (Quotient.functor homotopic).map 0 from
    CategoryTheory.Quotient.sound _ homotopic_X_zero_smul_id_zero

/-- The factorization `(x₀, x₁)` of `x₀ x₁` is not a zero object of HMF. -/
theorem homotopyCategory_not_isZero_xy :
    ¬ Limits.IsZero ((toHomotopyCategory 𝒫 (X 0 * X 1)).obj xy) := by
  rw [Limits.IsZero.iff_id_eq_zero]
  show ¬ (Quotient.functor homotopic).map (𝟙 xy) = (Quotient.functor homotopic).map 0
  rw [Quotient.functor_map_eq_iff]
  exact not_homotopic_id_zero_xy

end HomotopyCategoryTests

section RankTests

namespace CategorySanity

/-- The rank-one factorization `{π, x₀ - x₁}` of `x₀ⁿ⁺¹ - x₁ⁿ⁺¹` over `ℤ[x₀, x₁]`, with
`π = ∑ᵢ x₀ⁱ x₁ⁿ⁻ⁱ`: the factorization of an arc, up to a scalar of the potential. -/
abbrev arcLike (n : ℕ) : MatrixFactorization.{0} 𝒫 (X 0 ^ (n + 1) - X 1 ^ (n + 1)) :=
  rankOne (∑ i ∈ Finset.range (n + 1), X 0 ^ i * X 1 ^ (n + 1 - 1 - i)) (X 0 - X 1)
    (geom_sum₂_mul (X 0) (X 1) (n + 1))

end CategorySanity

/-- Over an integral domain and for `w ≠ 0` the two modules of a factorization have the same
rank, finite or not: `rk M = rk M⁰ = rk M¹`. Both differentials are injective, as `d¹ d⁰` and
`d⁰ d¹` are multiplication by `w` on free, hence torsion-free, modules. -/
theorem rank_eq_rank_X₁ {R : Type u} [CommRing R] [IsDomain R] {w : R} (hw : w ≠ 0)
    (M : MatrixFactorization.{u} R w) : M.rank = Module.rank R M.obj.X₁ := by
  have := M.property.1
  have := M.property.2
  have h₀ : Function.Injective M.obj.d₀ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have e := LinearMap.congr_fun M.obj.d₁_comp_d₀ x
    rw [LinearMap.comp_apply, hx, map_zero] at e
    exact (smul_eq_zero.1 e.symm).resolve_left hw
  have h₁ : Function.Injective M.obj.d₁ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have e := LinearMap.congr_fun M.obj.d₀_comp_d₁ x
    rw [LinearMap.comp_apply, hx, map_zero] at e
    exact (smul_eq_zero.1 e.symm).resolve_left hw
  exact le_antisymm (LinearMap.rank_le_of_injective _ h₀) (LinearMap.rank_le_of_injective _ h₁)

/-- The source's rank: over an integral domain the rank of a factorization is the dimension, over
the field of fractions, of the vector space `Frac R ⊗ M⁰`. -/
theorem rank_eq_rank_fractionRing_tensor {R : Type u} [CommRing R] [IsDomain R] {w : R}
    (M : MatrixFactorization.{u} R w) :
    M.rank = Module.rank (FractionRing R) (TensorProduct R (FractionRing R) M.obj.X₀) := by
  have := M.property.1
  rw [Module.rank_baseChange, Cardinal.lift_id]
  rfl

/-- Likewise `rk M` is the dimension of `Frac R ⊗ M¹`, when `w ≠ 0`. -/
theorem rank_eq_rank_fractionRing_tensor_X₁ {R : Type u} [CommRing R] [IsDomain R] {w : R}
    (hw : w ≠ 0) (M : MatrixFactorization.{u} R w) :
    M.rank = Module.rank (FractionRing R) (TensorProduct R (FractionRing R) M.obj.X₁) := by
  have := M.property.2
  rw [Module.rank_baseChange, Cardinal.lift_id, rank_eq_rank_X₁ hw]

/-- The shifted factorization has the same rank, over an integral domain and for `w ≠ 0`. -/
theorem rank_signedShift {R : Type u} [CommRing R] [IsDomain R] {w : R} (hw : w ≠ 0)
    (M : MatrixFactorization.{u} R w) : (signedShift.obj M).rank = M.rank :=
  (rank_eq_rank_X₁ hw M).symm

/-- The factorization `{x₀, x₁} ⊕ {x₁, x₀}` of `x₀ x₁` has rank two. -/
theorem rank_directSum_xy_yx : (directSum xy yx).rank = 2 := by
  rw [rank_directSum, rank_rankOne, rank_rankOne, one_add_one_eq_two]

/-- The arc-like factorization `{π, x₀ - x₁}` of `x₀ⁿ⁺¹ - x₁ⁿ⁺¹` has rank one. -/
theorem rank_arcLike (n : ℕ) : (arcLike n).rank = 1 :=
  rank_rankOne _ _ _

end RankTests

section FiniteRankTests

/-- Every rank-one factorization `{x, y}` has finite rank. -/
theorem isFiniteRank_rankOne {R : Type u} [CommRing R] (x y : R) {w : R} (h : x * y = w) :
    IsFiniteRank (rankOne x y h) :=
  ⟨Module.Finite.self R, Module.Finite.self R⟩

/-- The arc-like factorization `{π, x₀ - x₁}` of `x₀ⁿ⁺¹ - x₁ⁿ⁺¹` has finite rank. -/
theorem isFiniteRank_arcLike (n : ℕ) : IsFiniteRank (arcLike n) :=
  isFiniteRank_rankOne _ _ _

/-- A direct sum has finite rank exactly when both summands have. -/
theorem isFiniteRank_directSum_iff {R : Type u} [CommRing R] {w : R}
    (M N : MatrixFactorization.{u} R w) :
    IsFiniteRank (directSum M N) ↔ IsFiniteRank M ∧ IsFiniteRank N := by
  constructor
  · rintro ⟨h₀, h₁⟩
    have : Module.Finite R (M.obj.X₀ × N.obj.X₀) := h₀
    have : Module.Finite R (M.obj.X₁ × N.obj.X₁) := h₁
    exact ⟨⟨Module.Finite.of_surjective (LinearMap.fst R M.obj.X₀ N.obj.X₀)
        LinearMap.fst_surjective,
      Module.Finite.of_surjective (LinearMap.fst R M.obj.X₁ N.obj.X₁) LinearMap.fst_surjective⟩,
      ⟨Module.Finite.of_surjective (LinearMap.snd R M.obj.X₀ N.obj.X₀) LinearMap.snd_surjective,
      Module.Finite.of_surjective (LinearMap.snd R M.obj.X₁ N.obj.X₁) LinearMap.snd_surjective⟩⟩
  · rintro ⟨⟨_, _⟩, ⟨_, _⟩⟩
    exact ⟨(Module.Finite.prod : Module.Finite R (M.obj.X₀ × N.obj.X₀)),
      (Module.Finite.prod : Module.Finite R (M.obj.X₁ × N.obj.X₁))⟩

/-- The shift of a factorization has finite rank exactly when the factorization has. -/
theorem isFiniteRank_signedShift_iff {R : Type u} [CommRing R] {w : R}
    (M : MatrixFactorization.{u} R w) : IsFiniteRank (signedShift.obj M) ↔ IsFiniteRank M :=
  and_comm

/-- Over an integral domain and for `w ≠ 0`, finite rank means that the rank is finite. -/
theorem isFiniteRank_iff_rank_lt_aleph0 {R : Type u} [CommRing R] [IsDomain R] {w : R}
    (hw : w ≠ 0) (M : MatrixFactorization.{u} R w) :
    IsFiniteRank M ↔ M.rank < Cardinal.aleph0 := by
  have := M.property.1
  have := M.property.2
  have h₁ := rank_eq_rank_X₁ hw M
  unfold IsFiniteRank
  rw [← Module.rank_lt_aleph0_iff, ← Module.rank_lt_aleph0_iff, ← h₁]
  exact and_self_iff

/-- The factorization `ℤ^(ℕ) ⇄ ℤ^(ℕ)` of `1` does not have finite rank. -/
theorem not_isFiniteRank_infiniteRank : ¬ IsFiniteRank infiniteRank := by
  rintro ⟨h₀, -⟩
  have : Module.Finite ℤ (ℕ →₀ ℤ) := h₀
  have := Module.Finite.finite_basis (Finsupp.basisSingleOne (R := ℤ) (ι := ℕ))
  exact not_finite ℕ

end FiniteRankTests

section FiniteRankCategoryTests

/-- The objects of HMF'_w are the finite rank factorizations: a factorization underlies an object
exactly when it has finite rank. -/
theorem exists_toFactorization_eq_iff {R : Type u} [CommRing R] {w : R}
    (M : MatrixFactorization.{u} R w) :
    (∃ X : FiniteRankHomotopyCategory R w, X.toFactorization = M) ↔ IsFiniteRank M :=
  ⟨fun ⟨X, hX⟩ => hX ▸ X.property, fun h => ⟨⟨⟨M⟩, h⟩, rfl⟩⟩

/-- No object of HMF'_0 has `ℤ --0--> ℤ^(ℕ) --0--> ℤ` as its factorization: `rk M⁰ = 1`, but `M¹`
is not finitely generated, so cutting the objects out by `rk M < ℵ₀` would let it in. -/
theorem not_exists_toFactorization_eq_of_X₁_infinite :
    ¬ ∃ X : FiniteRankHomotopyCategory ℤ 0, X.toFactorization = (⟨⟨ModuleCat.of ℤ ℤ,
      ModuleCat.of ℤ (ℕ →₀ ℤ), 0, 0, by simp, by simp⟩, Module.Free.self ℤ,
        (inferInstance : Module.Free ℤ (ℕ →₀ ℤ))⟩ : MatrixFactorization.{0} ℤ 0) := by
  rintro ⟨X, hX⟩
  have h : IsFiniteRank X.toFactorization := X.property
  rw [hX] at h
  have : Module.Finite ℤ (ℕ →₀ ℤ) := h.2
  have := Module.Finite.finite_basis (Finsupp.basisSingleOne (R := ℤ) (ι := ℕ))
  exact not_finite ℕ

/-- In HMF'_w two homomorphisms of finite rank factorizations give the same morphism exactly when
their difference is homotopic to `0`. -/
theorem finiteRank_homMk_eq_iff {R : Type u} [CommRing R] {w : R}
    {M N : MatrixFactorization.{u} R w} (hM : IsFiniteRank M) (hN : IsFiniteRank N)
    (f g : M ⟶ N) :
    (ObjectProperty.homMk ((Quotient.functor homotopic).map f) :
        (⟨(Quotient.functor homotopic).obj M, hM⟩ : FiniteRankHomotopyCategory R w) ⟶
          ⟨(Quotient.functor homotopic).obj N, hN⟩) =
      ObjectProperty.homMk ((Quotient.functor homotopic).map g) ↔ homotopic (f - g) 0 := by
  rw [← homotopyCategory_map_eq_iff]
  exact ⟨fun h => congrArg (fun φ => φ.hom) h, fun h => ObjectProperty.hom_ext _ h⟩

/-- HMF'_w is a full subcategory of HMF^all_w: every morphism of HMF^all_w between finite rank
factorizations is a morphism of HMF'_w, and every morphism of HMF'_w is the class of a
homomorphism of factorizations. -/
theorem finiteRank_exists_homMk_eq {R : Type u} [CommRing R] {w : R}
    (X Y : FiniteRankHomotopyCategory R w) :
    (∀ ψ : X.obj ⟶ Y.obj, ∃ φ : X ⟶ Y, φ.hom = ψ) ∧
      ∀ φ : X ⟶ Y, ∃ f : X.toFactorization ⟶ Y.toFactorization,
        (Quotient.functor homotopic).map f = φ.hom :=
  ⟨fun ψ => ⟨ObjectProperty.homMk ψ, rfl⟩,
    fun φ => (Quotient.functor homotopic).map_surjective φ.hom⟩

/-- `{x₀, x₁}` is an object of HMF' which is not a zero object. -/
theorem not_isZero_xy_finiteRank :
    ¬ Limits.IsZero (⟨(Quotient.functor homotopic).obj xy,
      (⟨Module.Finite.self 𝒫, Module.Finite.self 𝒫⟩ : Module.Finite 𝒫 𝒫 ∧ Module.Finite 𝒫 𝒫)⟩ :
        FiniteRankHomotopyCategory 𝒫 (X 0 * X 1)) := by
  intro h
  refine homotopyCategory_not_isZero_xy ((Limits.IsZero.iff_id_eq_zero _).2 ?_)
  exact congrArg (fun φ => φ.hom) ((Limits.IsZero.iff_id_eq_zero _).1 h)

end FiniteRankCategoryTests

end MatrixFactorization
