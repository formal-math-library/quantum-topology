import Canon.AlgebraicGeometry.AbelianVariety.Virtual
import Canon.AlgebraicGeometry.AbelianVariety.Endomorphism
import Canon.AlgebraicGeometry.AbelianVariety.Basic
import Canon.AlgebraicGeometry.AbelianVariety.Dual
import Canon.AlgebraicGeometry.AbelianVariety.Polarization
import Canon.NumberTheory.Motive.BObject
import Mathlib.LinearAlgebra.Trace
import Mathlib.CategoryTheory.Preadditive.EndoFunctor

open CategoryTheory Limits
open scoped TensorProduct
universe u v w

namespace CategoryTheory.Endofunctor.Algebra
variable {C : Type u} [Category.{v} C]

section Preadditive
variable [Preadditive C] (T : C ⥤ C) [T.Additive]
variable (R : Type w) [Semiring R] [Linear R C] [T.Linear R]

/-- `T`-algebra morphisms form an `R`-module, `T` additive and `R`-linear (over Mathlib's
`Endofunctor.algebraPreadditive`).
Original citation: Kottwitz, Points on some Shimura varieties over finite fields.
See more: Kottwitz, Points on some Shimura varieties (JAMS 1992), §10, prose (before Lemma 10.13).
Catalogue: nt-con-category-r-c-b-of-b-objects-in-the-c-polarizable-virtual-abe. -/
instance homModule (A B : Algebra T) : Module R (A ⟶ B) :=
  letI : SMul R (A ⟶ B) := ⟨fun r f => ⟨r • f.f, by
    rw [Functor.map_smul, Linear.smul_comp, Linear.comp_smul, f.h]⟩⟩
  Function.Injective.module R
    { toFun := fun f : A ⟶ B => f.f, map_zero' := rfl, map_add' := fun _ _ => rfl }
    (fun _ _ h => ext h) (fun _ _ => rfl)

/-- `T`-algebras form an `R`-linear category, `T` additive and `R`-linear.
Original citation: Kottwitz, Points on some Shimura varieties over finite fields.
See more: Kottwitz, Points on some Shimura varieties (JAMS 1992), §10, prose (before Lemma 10.13).
Catalogue: nt-con-category-r-c-b-of-b-objects-in-the-c-polarizable-virtual-abe. -/
instance linear : Linear R (Algebra T) where
  homModule := homModule T R
  smul_comp _ _ _ r f g := ext (show (r • f.f) ≫ g.f = r • (f.f ≫ g.f) from
    Linear.smul_comp _ _ _ r f.f g.f)
  comp_smul _ _ _ f r g := ext (show f.f ≫ (r • g.f) = r • (f.f ≫ g.f) from
    Linear.comp_smul _ _ _ f.f r g.f)

end Preadditive

end CategoryTheory.Endofunctor.Algebra

namespace ComplementaryLemmas
open AlgebraicGeometry

/-- `φ : A → A^∨` is a polarization: it is the homomorphism up to isogeny of a class in `NS(A) ⊗ ℚ`
some positive multiple of which is ample. So `n φ = φ_L` for some `n > 0` and some ample sheaf `L`,
where `φ_L(a) = t_a^*L ⊗ L⁻¹`.
Original citation: Kottwitz, Points on some Shimura varieties over finite fields.
See more: Kottwitz, Points on some Shimura varieties (JAMS 1992), §9, prose, unnumbered (p. 401).
See more: deligne-travaux-de-shimura, 4.3.
Catalogue: nt-def-c-polarized-virtual-b-abelian-variety-a-i-over-k-r-up-to-iso. -/
def IsPolarizing {K : Type u} [Field K] {A : IsogenyCategory K ℚ} (N : NeronSeveri A)
    (φ : A ⟶ N.dual) : Prop :=
  ∃ q : ℚ ⊗[ℤ] N.carrier, N.IsPolarization q ∧ N.homQ q = φ

open MonoidalCategory in
/-- `κ : A → A^∨∨` is the canonical map for the Poincaré bundles `P` on `A × A^∨` and `P'` on
`A^∨ × A^∨∨`: it sends a point `a` to the sheaf that `P` has on `a × A^∨`, which is to say that
`(1 × κ)^*P'` is `P` with the factors exchanged.
Original citation: Milne (2008), Abelian Varieties, §9.
See more: Edixhoven, van der Geer, Moonen, Abelian Varieties (preliminary version), (7.7), (7.9);
(6.19).
Catalogue: nt-def-c-polarized-virtual-b-abelian-variety-a-i-over-k-r-up-to-iso. -/
def IsBidualityHom {S : Scheme.{u}} {A A' A'' : Over S} (P : (A ⊗ A').left.Modules)
    (P' : (A' ⊗ A'').left.Modules) (κ : A ⟶ A'') : Prop :=
  Nonempty ((Scheme.Modules.pullback (A' ◁ κ).left).obj P' ≅
    (Scheme.Modules.pullback (β_ A' A).hom.left).obj P)

end ComplementaryLemmas

namespace AlgebraicGeometry
open ComplementaryLemmas in
/-- Duality over `K`: for every abelian variety `A` the dual `A^∨ = Pic⁰(A)` with its Poincaré
bundle, the transpose `f^∨` of a homomorphism `f`, which is the inverse image of sheaves
(`ComplementaryLemmas.IsTranspose`), and the canonical map `κ_A : A → A^∨∨`
(`ComplementaryLemmas.IsBidualityHom`). The polarizations are the maps `A → A^∨` that come from ample
sheaves (`ComplementaryLemmas.IsPolarizing`). All of this is determined by `K` up to isomorphism, and the
other fields are theorems on it: biduality; every `A` has a polarization; and given one, `φ`, the
polarizations are the symmetric isogenies `ψ` for which `φ⁻¹ψ` is positive for the Rosati
involution.
(`f^∨` on `ℚ`-isogenies is `1 ⊗ f^∨`, written out as `LinearMap.lTensor ℚ` in the laws.)
See more: Kottwitz, Points on some Shimura varieties (JAMS 1992), §14, prose, unnumbered (p. 418).
Original citation: Kottwitz, Points on some Shimura varieties over finite fields.
See more: Kottwitz, Points on some Shimura varieties (JAMS 1992), §9, prose, unnumbered (p. 401).
See more: Snowden, Course on Mazur's theorem, Lecture 4; Edixhoven, van der Geer, Moonen, Abelian
Varieties.
Original citation: Milne (2008), Abelian Varieties, §9.
See more: Edixhoven, van der Geer, Moonen, Abelian Varieties (preliminary version), (7.7), (7.9);
(6.19).
See more: deligne-travaux-de-shimura, 4.3.
Catalogue: nt-def-c-polarized-virtual-b-abelian-variety-a-i-over-k-r-up-to-iso. -/
structure IsogenyCategory.Duality (K : Type u) [Field K] where
  /-- The dual `A^∨ = Pic⁰(A)` with its Poincaré bundle, the group `NS(A)` and `L ↦ φ_L`. -/
  neronSeveri (A : IsogenyCategory K ℚ) : NeronSeveri A
  /-- The transpose `f^∨ : B^∨ → A^∨` of `f : A → B`. -/
  dualHom (A B : IsogenyCategory K ℚ) : HomGroup A.toOver B.toOver →+
    HomGroup (neronSeveri B).dual.toOver (neronSeveri A).dual.toOver
  /-- `f^∨` sends a sheaf on `B` to its inverse image under `f`. -/
  isTranspose_dualHom {A B : IsogenyCategory K ℚ} (f : HomGroup A.toOver B.toOver) :
    IsTranspose (neronSeveri A).poincare.bundle.1 (neronSeveri B).poincare.bundle.1
      f.hom (dualHom A B f).hom
  /-- The canonical homomorphism `κ_A : A → A^∨∨`. -/
  doubleDual (A : IsogenyCategory K ℚ) :
    HomGroup A.toOver (neronSeveri (neronSeveri A).dual).dual.toOver
  /-- `κ_A` sends a point of `A` to the sheaf on `A^∨` that it defines. -/
  isBidualityHom_doubleDual (A : IsogenyCategory K ℚ) :
    IsBidualityHom (neronSeveri A).poincare.bundle.1
      (neronSeveri (neronSeveri A).dual).poincare.bundle.1 (doubleDual A).hom
  /-- Biduality: `κ_A` is an isomorphism. -/
  isIso_doubleDual (A : IsogenyCategory K ℚ) : IsIso (doubleDual A).hom
  /-- Every `A` has a polarization. -/
  exists_isPolarization (A : IsogenyCategory K ℚ) :
    ∃ φ : A ⟶ (neronSeveri A).dual, IsPolarizing (neronSeveri A) φ
  /-- Positivity of the Rosati involution `f ↦ f^* = φ⁻¹ f^∨ φ`: `Tr(f f^*) > 0` for `f ≠ 0`. -/
  trace_rosati_pos {A : IsogenyCategory K ℚ} (φ : A ⟶ (neronSeveri A).dual) [IsIso φ] :
    IsPolarizing (neronSeveri A) φ → ∀ f : End A, f ≠ 0 →
      0 < LinearMap.trace ℚ (End A) (LinearMap.mulLeft ℚ
        (f * End.of (φ ≫ (LinearMap.lTensor ℚ (dualHom A A).toIntLinearMap f :
          (neronSeveri A).dual ⟶ (neronSeveri A).dual) ≫ inv φ)))
  /-- For a polarization `φ`, a symmetric isogeny `ψ` is a polarization iff `Tr(z^* y z) > 0` for
  `z ≠ 0`, where `y = φ⁻¹ ψ` and `z^* = φ⁻¹ z^∨ φ` (`φ`-Rosati). -/
  isPolarization_iff_trace_pos {A : IsogenyCategory K ℚ} (φ ψ : A ⟶ (neronSeveri A).dual)
    [IsIso φ] [IsIso ψ] : IsPolarizing (neronSeveri A) φ →
    ((1 : ℚ) ⊗ₜ[ℤ] doubleDual A : A ⟶ (neronSeveri (neronSeveri A).dual).dual) ≫
      (LinearMap.lTensor ℚ (dualHom A (neronSeveri A).dual).toIntLinearMap ψ :
        (neronSeveri (neronSeveri A).dual).dual ⟶ (neronSeveri A).dual) = ψ →
    (IsPolarizing (neronSeveri A) ψ ↔ ∀ z : End A, z ≠ 0 →
      0 < LinearMap.trace ℚ (End A) (LinearMap.mulLeft ℚ
        (End.of (φ ≫ (LinearMap.lTensor ℚ (dualHom A A).toIntLinearMap z :
          (neronSeveri A).dual ⟶ (neronSeveri A).dual) ≫ inv φ) * End.of (ψ ≫ inv φ) * z)))

namespace IsogenyCategory
variable {K : Type u} [Field K]
/-- The dual abelian variety `A^∨ = Pic⁰(A)`.
Original citation: Kottwitz, Points on some Shimura varieties over finite fields.
See more: Kottwitz, Points on some Shimura varieties (JAMS 1992), §14, prose, unnumbered (p. 418).
Catalogue: nt-def-c-polarized-virtual-b-abelian-variety-a-i-over-k-r-up-to-iso. -/
abbrev Duality.dual (D : Duality K) (A : IsogenyCategory K ℚ) : IsogenyCategory K ℚ :=
  (D.neronSeveri A).dual

/-- `φ ∈ Hom⁰(A, A^∨)` is a polarization: a positive multiple of it is `φ_L` for an ample sheaf `L`.
Original citation: Kottwitz, Points on some Shimura varieties over finite fields.
See more: Kottwitz, Points on some Shimura varieties (JAMS 1992), §14, prose, unnumbered (p. 418).
Catalogue: nt-def-c-polarized-virtual-b-abelian-variety-a-i-over-k-r-up-to-iso. -/
abbrev Duality.IsPolarization (D : Duality K) {A : IsogenyCategory K ℚ} (φ : A ⟶ D.dual A) : Prop :=
  ComplementaryLemmas.IsPolarizing (D.neronSeveri A) φ

/-- A polarization is an isogeny.
Original citation: Kottwitz, Points on some Shimura varieties over finite fields.
See more: Kottwitz, Points on some Shimura varieties (JAMS 1992), §14, prose, unnumbered (p. 418).
Catalogue: nt-def-c-polarized-virtual-b-abelian-variety-a-i-over-k-r-up-to-iso. -/
theorem Duality.isIso_of_isPolarization (D : Duality K) {A : IsogenyCategory K ℚ}
    {φ : A ⟶ D.dual A} (hφ : D.IsPolarization φ) : IsIso φ := by
  obtain ⟨q, hq, rfl⟩ := hφ
  exact ComplementaryLemmas.isIso_homQ _ hq

/-- The twist `A ↦ A^τ` is additive: `(f + g)^τ = f^τ + g^τ`.
Original citation: Kottwitz, Points on some Shimura varieties over finite fields.
See more: Kottwitz, Points on some Shimura varieties (JAMS 1992), §10, prose (before Lemma 10.13).
Catalogue: nt-con-category-r-c-b-of-b-objects-in-the-c-polarizable-virtual-abe. -/
instance twist_additive {R : Type v} [CommRing R] (τ : K →+* K) :
    (twist (R := R) τ).Additive where
  map_add {A B} {f g} := map_add (LinearMap.lTensor R (HomGroup.baseChange τ A.toOver B.toOver)) f g

/-- The twist `A ↦ A^τ` is `R`-linear: `(r f)^τ = r f^τ`.
Original citation: Kottwitz, Points on some Shimura varieties over finite fields.
See more: Kottwitz, Points on some Shimura varieties (JAMS 1992), §10, prose (before Lemma 10.13).
Catalogue: nt-con-category-r-c-b-of-b-objects-in-the-c-polarizable-virtual-abe. -/
instance twist_linear {R : Type v} [CommRing R] (τ : K →+* K) :
    (twist (R := R) τ).Linear R where
  map_smul {A B} (f : R ⊗[ℤ] HomGroup A.toOver B.toOver) r := by
    change LinearMap.lTensor R (HomGroup.baseChange τ A.toOver B.toOver) (r • f) =
      r • LinearMap.lTensor R (HomGroup.baseChange τ A.toOver B.toOver) f
    induction f using TensorProduct.induction_on with
    | zero => rw [smul_zero, map_zero, smul_zero]
    | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]
    | tmul s g => rw [TensorProduct.smul_tmul', LinearMap.lTensor_tmul, LinearMap.lTensor_tmul,
        TensorProduct.smul_tmul']

/-- `A` up to `S`-isogeny: the same abelian variety, `Hom_S = S ⊗_ℤ Hom`.
Original citation: Kottwitz, Points on some Shimura varieties over finite fields.
See more: Kottwitz, Points on some Shimura varieties (JAMS 1992), §17, prose, unnumbered (p. 434).
Catalogue: nt-def-q-isogeny-between-symmetrized-virtual-b-abelian-varieties. -/
abbrev changeCoeff (S : Type w) [CommRing S] (A : IsogenyCategory K ℚ) : IsogenyCategory K S :=
  ⟨A.toOver⟩

/-- `f ↦ 1 ⊗ f : Hom_ℚ(A, B) → Hom_S(A, B)`, `S` a `ℚ`-algebra.
Original citation: Kottwitz, Points on some Shimura varieties over finite fields.
See more: Kottwitz, Points on some Shimura varieties (JAMS 1992), §17, prose, unnumbered (p. 434).
Catalogue: nt-def-q-isogeny-between-symmetrized-virtual-b-abelian-varieties. -/
noncomputable def baseChangeHom (S : Type w) [CommRing S] [Algebra ℚ S] {A B : IsogenyCategory K ℚ}
    (f : A ⟶ B) : A.changeCoeff S ⟶ B.changeCoeff S :=
  LinearMap.rTensor (HomGroup A.toOver B.toOver) (algebraMap ℚ S).toAddMonoidHom.toIntLinearMap f

/-- The Galois action `σ(f) = (σ ⊗ id)(f)` on `Hom_S = S ⊗_ℤ Hom`, `σ` a ring endomorphism of `S`.
Original citation: Kottwitz, Points on some Shimura varieties over finite fields.
See more: Kottwitz, Points on some Shimura varieties (JAMS 1992), §17, prose, unnumbered (p. 434).
Catalogue: nt-con-1-cocycle-of-gal-q-bar-q-in-i-attached-to-a-q-isogenous-symm. -/
noncomputable def galoisAct {S : Type w} [CommRing S] (σ : S →+* S) {A B : IsogenyCategory K S}
    (f : A ⟶ B) : A ⟶ B :=
  LinearMap.rTensor (HomGroup A.toOver B.toOver) σ.toAddMonoidHom.toIntLinearMap f

/-- `f ↦ f^∨` on `S`-isogenies: `s ⊗ f ↦ s ⊗ f^∨`.
Original citation: Kottwitz, Points on some Shimura varieties over finite fields.
See more: Kottwitz, Points on some Shimura varieties (JAMS 1992), §17, prose, unnumbered (p. 434).
Catalogue: nt-def-symmetrized-virtual-b-abelian-variety. -/
noncomputable def Duality.dualMap (D : Duality K) (S : Type w) [CommRing S]
    {A B : IsogenyCategory K ℚ} (f : A.changeCoeff S ⟶ B.changeCoeff S) :
    (D.dual B).changeCoeff S ⟶ (D.dual A).changeCoeff S :=
  LinearMap.lTensor S (D.dualHom A B).toIntLinearMap f

/-- `φ : A → A^∨` is symmetric: `φ^∨ ∘ κ_A = φ`, i.e. `φ` is its own dual under `A ≅ A^∨∨`.
Original citation: Kottwitz, Points on some Shimura varieties over finite fields.
See more: Kottwitz, Points on some Shimura varieties (JAMS 1992), §17, prose, unnumbered (p. 434).
Catalogue: nt-def-symmetrized-virtual-b-abelian-variety. -/
def Duality.IsSymmetric (D : Duality K) {A : IsogenyCategory K ℚ} (φ : A ⟶ D.dual A) : Prop :=
  ((1 : ℚ) ⊗ₜ[ℤ] D.doubleDual A : A ⟶ D.dual (D.dual A)) ≫
    D.dualMap ℚ (A := A) (B := D.dual A) φ = φ

end IsogenyCategory

variable {p : ℕ} [Fact p.Prime]
set_option hygiene false in
local notation "𝔽ₚᵃ" => AlgebraicClosure (ZMod p)
set_option hygiene false in
local notation "ℤ₍ₚ₎" => Localization.AtPrime (Ideal.span {(p : ℤ)})
variable {D : IsogenyCategory.Duality 𝔽ₚᵃ} {c : ℚ} {r : ℕ+} {B : Type}

variable (p) in
/-- `u : σ^r A → A` is a prime-to-`p` quasi-isogeny: `u = 1 ⊗ u₀` is the image of an isomorphism
`u₀` of `IsogenyCategory 𝔽ₚᵃ ℤ₍ₚ₎` under the coefficient change `ℤ₍ₚ₎ → ℚ`.
Original citation: Kottwitz, Points on some Shimura varieties over finite fields.
See more: Kottwitz, Points on some Shimura varieties (JAMS 1992), §10, prose, unnumbered (p. 402).
Catalogue: nt-def-c-polarized-virtual-b-abelian-variety-a-i-over-k-r-up-to-iso. -/
def VirtualAbelianVariety.IsPrimeToP
    (X : Endofunctor.InvertibleAlgebra
      (IsogenyCategory.twist (R := ℚ) (iterateFrobenius 𝔽ₚᵃ p r))) : Prop :=
  ∃ u : (IsogenyCategory.twist (iterateFrobenius 𝔽ₚᵃ p r)).obj (X.obj.a.changeCoeff ℤ₍ₚ₎) ≅
      X.obj.a.changeCoeff ℤ₍ₚ₎,
    LinearMap.rTensor _ (localizationToRat p).toAddMonoidHom.toIntLinearMap u.hom = X.obj.str

variable (p) in
/-- A virtual abelian variety over `k_r` up to isogeny: `(A, u : σ^r A → A)`, `u` a prime-to-`p`
quasi-isogeny (`VirtualAbelianVariety.IsPrimeToP`), with morphisms the `ℚ`-isogenies `f`
(`Hom = ℚ ⊗ Hom`) such that `f u = u' σ^r(f)`.
See more: Kottwitz, Points on some Shimura varieties (JAMS 1992), §14, prose, unnumbered (p. 418).
Original citation: Kottwitz, Points on some Shimura varieties over finite fields.
See more: Kottwitz, Points on some Shimura varieties (JAMS 1992), §10, prose, unnumbered (p. 402).
Catalogue: nt-def-c-polarized-virtual-b-abelian-variety-a-i-over-k-r-up-to-iso. -/
abbrev VirtualAbelianVariety.UpToIsogeny (r : ℕ+) : Type _ :=
  ObjectProperty.FullSubcategory (VirtualAbelianVariety.IsPrimeToP p (r := r))

variable (D c) in
/-- A `c`-polarization of `(A, u)`: a polarization `λ : A → A^∨` with `π_A π_A^* = c` (Rosati `*`).
Original citation: Kottwitz, Points on some Shimura varieties over finite fields.
See more: Kottwitz, Points on some Shimura varieties (JAMS 1992), §14, prose, unnumbered (p. 418).
Catalogue: nt-def-c-polarized-virtual-b-abelian-variety-a-i-over-k-r-up-to-iso. -/
structure VirtualAbelianVariety.CPolarization (X : VirtualAbelianVariety.UpToIsogeny p r) where
  /-- The polarization `λ : A → A^∨`, an isogeny. -/ pol : X.obj.obj.a ≅ D.dual X.obj.obj.a
  /-- `λ` is a polarization. -/ isPolarization : D.IsPolarization pol.hom
  /-- `π_A π_A^* = c`. -/ rosati : (pol.hom ≫ D.dualMap ℚ (A := X.obj.obj.a) (B := X.obj.obj.a)
      (Endofunctor.InvertibleAlgebra.frob (IsogenyCategory.relativeFrobenius p r) X.obj) ≫
      pol.inv) ≫
    Endofunctor.InvertibleAlgebra.frob (IsogenyCategory.relativeFrobenius p r) X.obj =
      c • 𝟙 X.obj.obj.a

variable (p) in
/-- Virtual `B`-abelian varieties `(A, i)` over `k_r` up to isogeny, `i : B → End(A, u)` a
`ℚ`-algebra map: Canon's §3 `B`-objects `BObject ℚ B` of virtual abelian varieties up to isogeny.
Original citation: Kottwitz, Points on some Shimura varieties over finite fields.
See more: Kottwitz, Points on some Shimura varieties (JAMS 1992), §10, prose (before Lemma 10.13).
Catalogue: nt-con-category-r-c-b-of-b-objects-in-the-c-polarizable-virtual-abe. -/
abbrev VirtualBAbelianVariety (r : ℕ+) (B : Type) [Ring B] [Algebra ℚ B] : Type _ :=
  CategoryTheory.BObject ℚ B (VirtualAbelianVariety.UpToIsogeny p r)

/-- The abelian variety `A` over `𝔽ₚᵃ` (up to isogeny) underlying `(A, u, i)`.
Original citation: Kottwitz, Points on some Shimura varieties over finite fields.
See more: Kottwitz, Points on some Shimura varieties (JAMS 1992), §10, prose (before Lemma 10.13).
Catalogue: nt-con-category-r-c-b-of-b-objects-in-the-c-polarizable-virtual-abe. -/
abbrev VirtualBAbelianVariety.av [Ring B] [Algebra ℚ B] (X : VirtualBAbelianVariety p r B) :
    IsogenyCategory 𝔽ₚᵃ ℚ :=
  X.obj.V.obj.obj.a

/-- `i(b) ∈ End(A)` for a virtual `B`-abelian variety `(A, i)`.
Original citation: Kottwitz, Points on some Shimura varieties over finite fields.
See more: Kottwitz, Points on some Shimura varieties (JAMS 1992), §10, prose (before Lemma 10.13).
Catalogue: nt-con-category-r-c-b-of-b-objects-in-the-c-polarizable-virtual-abe. -/
noncomputable def VirtualBAbelianVariety.act [Ring B] [Algebra ℚ B]
    (X : VirtualBAbelianVariety p r B) (b : B) : End X.av :=
  (X.obj.ρ b).hom.hom.f

variable (D c r B) in
/-- `𝒴_{r,c}^B`: the `B`-objects `(A, i)` of virtual abelian varieties with `A` `c`-polarizable.
Original citation: Kottwitz, Points on some Shimura varieties over finite fields.
See more: Kottwitz, Points on some Shimura varieties (JAMS 1992), §10, prose (before Lemma 10.13).
Catalogue: nt-con-category-r-c-b-of-b-objects-in-the-c-polarizable-virtual-abe. -/
abbrev CPolarizableVirtualBAbelianVariety [Ring B] [Algebra ℚ B] : Type _ :=
  ObjectProperty.FullSubcategory fun X : VirtualBAbelianVariety p r B =>
    Nonempty (VirtualAbelianVariety.CPolarization D c X.obj.V)

/-- `X` is an `X_π` (`π ∈ F̄` algebraic): simple in `𝒴_{r,c}^B`, `minpoly_F(π)(π_X) = 0` (`F` acting
by `i`).
Original citation: Kottwitz, Points on some Shimura varieties over finite fields.
See more: Kottwitz, Points on some Shimura varieties (JAMS 1992), §10, prose (before Lemma 10.13).
Catalogue: nt-con-construction-of-the-simple-b-object-x-from-a-c-number-f-bar. -/
def CPolarizableVirtualBAbelianVariety.IsSimpleOfCNumber [Ring B] [Algebra ℚ B] {F Ω : Type*}
    [Field F] [Field Ω] [Algebra F Ω] [Algebra F B] (π : Ω)
    (X : CPolarizableVirtualBAbelianVariety D c r B) : Prop :=
  Simple X ∧ _root_.IsIntegral F π ∧ (minpoly F π).sum (fun n a => X.obj.act (algebraMap F B a) *
    End.of (Endofunctor.InvertibleAlgebra.frob (IsogenyCategory.relativeFrobenius p r)
      X.obj.obj.V.obj) ^ n) = 0

variable (D c r B) in
/-- A `c`-polarized virtual `B`-abelian variety `(A, λ, i)`: `λ ∈ Hom_B(A, A^∨)` a `c`-polarization.
Original citation: Kottwitz, Points on some Shimura varieties over finite fields.
See more: Kottwitz, Points on some Shimura varieties (JAMS 1992), §14, prose, unnumbered (p. 418).
Catalogue: nt-def-c-polarized-virtual-b-abelian-variety-a-i-over-k-r-up-to-iso. -/
structure CPolarizedVirtualBAbelianVariety [Ring B] [Algebra ℚ B] [StarRing B] where
  /-- The virtual `B`-abelian variety `(A, i)`. -/ toVirtualB : VirtualBAbelianVariety p r B
  /-- The `c`-polarization `λ`. -/
  toCPolarization : VirtualAbelianVariety.CPolarization D c toVirtualB.obj.V
  /-- `λ ∈ Hom_B(A, A^∨)`. -/
  pol_comm (b : B) : toVirtualB.act b ≫ toCPolarization.pol.hom = toCPolarization.pol.hom ≫
    D.dualMap ℚ (A := toVirtualB.av) (B := toVirtualB.av) (toVirtualB.act (star b))

variable (D r B) in
/-- A symmetrized virtual `B`-abelian variety `(A', ι, i')`: `ι` a symmetric `B`-isogeny (any sign).
Original citation: Kottwitz, Points on some Shimura varieties over finite fields.
See more: Kottwitz, Points on some Shimura varieties (JAMS 1992), §17, prose, unnumbered (p. 434).
Catalogue: nt-def-symmetrized-virtual-b-abelian-variety. -/
structure SymmetrizedVirtualBAbelianVariety [Ring B] [Algebra ℚ B] [StarRing B] where
  /-- The virtual `B`-abelian variety `(A', i')`. -/ toVirtualB : VirtualBAbelianVariety p r B
  /-- The symmetric isogeny `ι : A' → A'^∨`. -/ sym : toVirtualB.av ≅ D.dual toVirtualB.av
  /-- `ι` is symmetric. -/ isSymmetric : D.IsSymmetric sym.hom
  /-- `ι` commutes with `B`. -/ sym_comm (b : B) : toVirtualB.act b ≫ sym.hom =
    sym.hom ≫ D.dualMap ℚ (A := toVirtualB.av) (B := toVirtualB.av) (toVirtualB.act (star b))

/-- A `ℚ̄`-isogeny `f : (A, λ, i) → (A', ι, i')`, coefficients in `Ω`: `f^*(ι) = dλ`, `d ∈ Ω^×`.
Original citation: Kottwitz, Points on some Shimura varieties over finite fields.
See more: Kottwitz, Points on some Shimura varieties (JAMS 1992), §17, prose, unnumbered (p. 434).
Catalogue: nt-def-q-isogeny-between-symmetrized-virtual-b-abelian-varieties. -/
structure CPolarizedVirtualBAbelianVariety.QIsogeny [Ring B] [Algebra ℚ B] [StarRing B]
    (Ω : Type w) [Field Ω] [Algebra ℚ Ω] (X : CPolarizedVirtualBAbelianVariety D c r B)
    (Y : SymmetrizedVirtualBAbelianVariety D r B) where
  /-- The isogeny `f : A → A'`. -/
  iso : X.toVirtualB.av.changeCoeff Ω ≅ Y.toVirtualB.av.changeCoeff Ω
  /-- `f ∘ u = u' ∘ σ^r(f)`. -/
  comm_str : (IsogenyCategory.twist (iterateFrobenius 𝔽ₚᵃ p r)).map iso.hom ≫
      IsogenyCategory.baseChangeHom Ω Y.toVirtualB.obj.V.obj.obj.str =
    IsogenyCategory.baseChangeHom Ω X.toVirtualB.obj.V.obj.obj.str ≫ iso.hom
  /-- `f` commutes with `B`. -/
  comm_act (b : B) : IsogenyCategory.baseChangeHom Ω (X.toVirtualB.act b) ≫ iso.hom =
    iso.hom ≫ IsogenyCategory.baseChangeHom Ω (Y.toVirtualB.act b)
  /-- The scalar `d`. -/ scalar : Ωˣ
  /-- `f^∨ ∘ ι ∘ f = dλ`. -/ pullback : iso.hom ≫ IsogenyCategory.baseChangeHom Ω Y.sym.hom ≫
      D.dualMap Ω (A := X.toVirtualB.av) (B := Y.toVirtualB.av) iso.hom =
    (scalar : Ω) • IsogenyCategory.baseChangeHom Ω (A := X.toVirtualB.av)
      (B := D.dual X.toVirtualB.av) X.toCPolarization.pol.hom

/-- The 1-cocycle `σ ↦ f⁻¹ ∘ σ(f)` of `Gal(Ω/ℚ)` in `(Ω ⊗ End A)^×` attached to a `ℚ̄`-isogeny `f`.
Original citation: Kottwitz, Points on some Shimura varieties over finite fields.
See more: Kottwitz, Points on some Shimura varieties (JAMS 1992), §17, prose, unnumbered (p. 434).
Catalogue: nt-con-1-cocycle-of-gal-q-bar-q-in-i-attached-to-a-q-isogenous-symm. -/
noncomputable def CPolarizedVirtualBAbelianVariety.QIsogeny.cocycle [Ring B] [Algebra ℚ B]
    [StarRing B] {Ω : Type w} [Field Ω] [Algebra ℚ Ω] {X : CPolarizedVirtualBAbelianVariety D c r B}
    {Y : SymmetrizedVirtualBAbelianVariety D r B} (f : X.QIsogeny Ω Y) (σ : Ω ≃ₐ[ℚ] Ω) :
    End (X.toVirtualB.av.changeCoeff Ω) :=
  IsogenyCategory.galoisAct (σ : Ω →+* Ω) f.iso.hom ≫ f.iso.inv

end AlgebraicGeometry
