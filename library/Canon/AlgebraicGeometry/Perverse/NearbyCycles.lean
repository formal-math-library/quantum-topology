import Canon.AlgebraicGeometry.Perverse.Lisse
import Canon.AlgebraicGeometry.Perverse.Recollement
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic

universe w v u

open CategoryTheory Limits Pretriangulated IsLocalRing

noncomputable section

namespace AlgebraicGeometry.Scheme

set_option linter.checkUnivs false in
/-- A pull–push formalism on schemes: a category `D(X)` for every scheme `X`, an inverse image
`f^* : D(Y) ⥤ D(X)` and a direct image `f_* : D(X) ⥤ D(Y)` for every `f : X ⟶ Y`, with
`f^* ⊣ f_*`, `𝟙^* ≅ 𝟭` and `(f ≫ g)^* ≅ f^* ∘ g^*` (for `ℓ`-adic complexes, `D^b_c(X, ℚ̄_ℓ)`,
`f^*` and `Rf_*`); the laws for `f_*` follow by adjunction.
See more: Zhu, An introduction to affine Grassmannians and the geometric Satake equivalence,
§A.2, unnumbered (p. 89).
Catalogue: rt-con-nearby-cycles. -/
structure PullPushFormalism where
  /-- The category `D(X)` of sheaves (complexes) on `X`. -/
  D : Scheme.{u} → Type w
  /-- `D(X)` is a category. -/
  [category : ∀ X, Category.{v} (D X)]
  /-- The inverse image `f^*`. -/
  pull {X Y : Scheme.{u}} (f : X ⟶ Y) : D Y ⥤ D X
  /-- The direct image `f_*`. -/
  push {X Y : Scheme.{u}} (f : X ⟶ Y) : D X ⥤ D Y
  /-- `f^* ⊣ f_*`. -/
  adj {X Y : Scheme.{u}} (f : X ⟶ Y) : pull f ⊣ push f
  /-- `𝟙^* ≅ 𝟭`. -/
  pullId (X : Scheme.{u}) : pull (𝟙 X) ≅ 𝟭 (D X)
  /-- `(f ≫ g)^* ≅ f^* ∘ g^*`. -/
  pullComp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) : pull (f ≫ g) ≅ pull g ⋙ pull f

attribute [instance] PullPushFormalism.category

/-- Auxiliary: a strictly local test scheme over `S` with a geometric point: a strictly henselian
local ring `A` with ANY map `S̃ = Spec A ⟶ S`, and a geometric point `t̄ : Spec Ω ⟶ S̃`, `Ω`
separably closed, given by `A →+* Ω`; `s̄` is the closed point `Spec κ(A)`, `κ(A)` separably
closed. This is not Zhu's `t → s` (for which `S̃ = S_(s)`: `StrictHenselSpecialization`); ULA
quantifies over it.
See more: Zhu, An introduction to affine Grassmannians and the geometric Satake equivalence,
§A.2, unnumbered (p. 89) (auxiliary; the printed notion is `StrictHenselSpecialization`).
Catalogue: rt-con-nearby-cycles. -/
structure StrictSpecialization (S : Scheme.{u}) where
  /-- The strictly henselian local ring `A`, `Spec A = S̃`. -/ A : CommRingCat.{u}
  [henselian : HenselianLocalRing A]
  [isSepClosed : IsSepClosed (ResidueField A)]
  /-- The map `S̃ ⟶ S`. -/ toBase : Spec A ⟶ S
  /-- The residue field of `t̄`. -/ Ω : Type u
  [field : Field Ω]
  [isSepClosed_Ω : IsSepClosed Ω]
  /-- The geometric point `t̄ ⟶ S̃`, as a ring map. -/
  generic : A →+* Ω

attribute [instance] StrictSpecialization.henselian StrictSpecialization.isSepClosed
  StrictSpecialization.field StrictSpecialization.isSepClosed_Ω

namespace StrictSpecialization

variable {S : Scheme.{u}} (sp : StrictSpecialization S)

/-- The closed geometric point `s̄ = Spec κ(A) ⟶ S̃`. See more: Zhu, An introduction to affine
Grassmannians and the geometric Satake equivalence, §A.2, unnumbered (p. 89).
Catalogue: rt-con-nearby-cycles. -/
def special : Spec (.of (ResidueField sp.A)) ⟶ Spec sp.A :=
  Spec.map (CommRingCat.ofHom (IsLocalRing.residue sp.A))

/-- The geometric point `t̄ = Spec Ω ⟶ S̃`. See more: Zhu, An introduction to affine
Grassmannians and the geometric Satake equivalence, §A.2, unnumbered (p. 89).
Catalogue: rt-con-nearby-cycles. -/
def point : Spec (.of sp.Ω) ⟶ Spec sp.A := Spec.map (CommRingCat.ofHom sp.generic)

end StrictSpecialization

/-- Zhu's specialisation `t → s` over `S`: `t̄` is a geometric point of `S_(s)`, the strict
henselisation of `S` at `s̄ = Spec κ(A) ⟶ S̃ ⟶ S`. `S̃ = Spec A ⟶ S` is `S_(s)` by the universal
property among strictly henselian local schemes over `S` through `s̄`: for every strictly
henselian local `B`, `g : Spec B ⟶ S` and `e : Spec κ(B) ⟶ Spec κ(A)` with
`Spec κ(B) ⟶ Spec B ⟶ S` equal to `e ≫ s̄ ≫ (S̃ ⟶ S)`, exactly one `h : Spec B ⟶ S̃` lies over
`S` and sends the closed point along `e`.
Not proved: that the property forces `κ(A)` separable algebraic over `κ(s)`.
See more: Zhu, An introduction to affine Grassmannians and the geometric Satake equivalence,
§A.2, unnumbered (p. 89).
Catalogue: rt-con-nearby-cycles. -/
structure StrictHenselSpecialization (S : Scheme.{u}) extends StrictSpecialization S where
  /-- `S̃ ⟶ S` is the strict henselisation of `S` at `s̄`. -/
  isStrictHenselization : ∀ (B : CommRingCat.{u}) [HenselianLocalRing B]
    [IsSepClosed (ResidueField B)] (g : Spec B ⟶ S)
    (e : Spec (.of (ResidueField B)) ⟶ Spec (.of (ResidueField A))),
    Spec.map (CommRingCat.ofHom (IsLocalRing.residue B)) ≫ g =
      e ≫ Spec.map (CommRingCat.ofHom (IsLocalRing.residue A)) ≫ toBase →
    ∃! h : Spec B ⟶ Spec A, h ≫ toBase = g ∧
      Spec.map (CommRingCat.ofHom (IsLocalRing.residue B)) ≫ h =
        e ≫ Spec.map (CommRingCat.ofHom (IsLocalRing.residue A))

namespace PullPushFormalism

variable (F : PullPushFormalism.{w, v, u}) {X S : Scheme.{u}}

local notation "ρ[" F ", " f ", " sp "]" =>
  pull F (pullback.fst f (StrictSpecialization.toBase sp)) ⋙
    pull F (pullback.fst (pullback.snd f (StrictSpecialization.toBase sp))
      (StrictSpecialization.special sp))
/-- `i^* j_* j^* π^* : D(X) ⥤ D(X_s̄)`. -/
local notation "Ψ[" F ", " f ", " sp "]" =>
  pull F (pullback.fst f (StrictSpecialization.toBase sp)) ⋙
    pull F (pullback.fst (pullback.snd f (StrictSpecialization.toBase sp))
      (StrictSpecialization.point sp)) ⋙
    push F (pullback.fst (pullback.snd f (StrictSpecialization.toBase sp))
      (StrictSpecialization.point sp)) ⋙
    pull F (pullback.fst (pullback.snd f (StrictSpecialization.toBase sp))
      (StrictSpecialization.special sp))

/-- Auxiliary: `i^* j_* j^* π^* K` on `X_s̄ = X_S̃ ×_S̃ s̄` for any strictly local test scheme
`S̃ ⟶ S`, `π : X ×_S S̃ ⟶ X`, `j : X_S̃ ×_S̃ t̄ ⟶ X_S̃`, `i : X_s̄ ⟶ X_S̃`.
See more: Zhu, An introduction to affine Grassmannians and the geometric Satake equivalence,
§A.2, unnumbered (p. 89) (auxiliary; the printed notion is `nearbyCyclesAt`).
Catalogue: rt-con-nearby-cycles. -/
def nearbyCycles (f : X ⟶ S) (sp : StrictSpecialization S) :
    F.D X ⥤ F.D (pullback (pullback.snd f sp.toBase) sp.special) :=
  Ψ[F, f, sp]

/-- Auxiliary: `i^* π^* K ⟶ i^* j_* j^* π^* K`, `i^*` of the unit of `j^* ⊣ j_*`, for any strictly
local test scheme `S̃ ⟶ S`.
See more: Zhu, An introduction to affine Grassmannians and the geometric Satake equivalence,
§A.2, unnumbered (p. 89) (auxiliary; the printed notion is `specializationMapAt`).
Catalogue: rt-con-nearby-cycles. -/
def specializationMap (f : X ⟶ S) (sp : StrictSpecialization S) : ρ[F, f, sp] ⟶ Ψ[F, f, sp] :=
  Functor.whiskerLeft _ (Functor.whiskerRight
    (F.adj (pullback.fst (pullback.snd f sp.toBase) sp.point)).unit _)

/-- Nearby cycles along Zhu's `t → s` (`S̃ = S_(s)`): `Ψ_{t→s}(K) = i^* j_* j^* π^* K` on
`X_s̄ = X_S̃ ×_S̃ s̄`, for `π : X ×_S S̃ ⟶ X`, `j : X_S̃ ×_S̃ t̄ ⟶ X_S̃`, `i : X_s̄ ⟶ X_S̃`
(classical `Ψ` on a trait).
Zhu prints `j_t : X ×_S t → X`; read here as `X ×_S t̄ ⟶ X ×_S S_(s)` (Definition A.2.1, proof of
Lemma A.2.2).
See more: Zhu, An introduction to affine Grassmannians and the geometric Satake equivalence,
§A.2, unnumbered (p. 89).
Catalogue: rt-con-nearby-cycles. -/
def nearbyCyclesAt (f : X ⟶ S) (sp : StrictHenselSpecialization S) :
    F.D X ⥤ F.D (pullback (pullback.snd f sp.toBase) sp.special) :=
  F.nearbyCycles f sp.toStrictSpecialization

/-- The specialisation map `i^* π^* K ⟶ Ψ_{t→s}(K)` along Zhu's `t → s` (`S̃ = S_(s)`), `i^*` of
the unit of `j^* ⊣ j_*`.
See more: Zhu, An introduction to affine Grassmannians and the geometric Satake equivalence,
§A.2, unnumbered (p. 89).
Catalogue: rt-con-nearby-cycles. -/
def specializationMapAt (f : X ⟶ S) (sp : StrictHenselSpecialization S) :
    ρ[F, f, sp.toStrictSpecialization] ⟶ Ψ[F, f, sp.toStrictSpecialization] :=
  F.specializationMap f sp.toStrictSpecialization

variable [∀ X, Preadditive (F.D X)] [∀ X, HasZeroObject (F.D X)] [∀ X, HasShift (F.D X) ℤ]
  [∀ X (n : ℤ), (shiftFunctor (F.D X) n).Additive] [∀ X, Pretriangulated (F.D X)]

/-- Auxiliary: `Φ : D(X) ⥤ D(X_s̄)` with `i^*π^*K ⟶ Ψ(K) ⟶ Φ(K) ⟶ i^*π^*K[1]` distinguished, the
first map the specialisation map, for any strictly local test scheme `S̃ ⟶ S`.
See more: Arinkin–Gaitsgory–Kazhdan–Raskin–Rozenblyum–Varshavsky, The stack of local systems
with restricted variation and geometric Langlands theory with nilpotent singular support, §H.2.6
(auxiliary; the printed notion is `VanishingCyclesAt`).
Catalogue: rt-def-vanishing-cycles-functor. -/
structure VanishingCycles (f : X ⟶ S) (sp : StrictSpecialization S) where
  /-- The functor `Φ`. -/
  functor : F.D X ⥤ F.D (pullback (pullback.snd f sp.toBase) sp.special)
  /-- The canonical map `can : Ψ ⟶ Φ`. -/
  can : Ψ[F, f, sp] ⟶ functor
  /-- The connecting map `Φ ⟶ i^*π^*[1]`. -/
  δ : functor ⟶ (ρ[F, f, sp]) ⋙ shiftFunctor _ (1 : ℤ)
  /-- `i^*π^*K ⟶ Ψ(K) ⟶ Φ(K) ⟶ i^*π^*K[1]` is distinguished. -/
  distinguished : ∀ K, Triangle.mk ((F.specializationMap f sp).app K) (can.app K) (δ.app K) ∈
    distTriang _

/-- Vanishing cycles `Φ_{t→s}` along Zhu's `t → s` (`S̃ = S_(s)`; `Φ_g` for `g : Y ⟶ 𝔸¹`,
`s = 0`): `Φ : D(X) ⥤ D(X_s̄)` with `i^*π^*K ⟶ Ψ(K) ⟶ Φ(K) ⟶ i^*π^*K[1]` distinguished, the
first map the specialisation map.
See more: Arinkin–Gaitsgory–Kazhdan–Raskin–Rozenblyum–Varshavsky, The stack of local systems
with restricted variation and geometric Langlands theory with nilpotent singular support, §H.2.6.
Catalogue: rt-def-vanishing-cycles-functor. -/
abbrev VanishingCyclesAt (f : X ⟶ S) (sp : StrictHenselSpecialization S) :=
  F.VanishingCycles f sp.toStrictSpecialization

/-- `K` is universally locally acyclic (ULA) relative to `f : X ⟶ S`: for every strictly
henselian local `S̃ ⟶ S` and geometric point `t̄` of `S̃`, `i^*π^*K ⟶ Ψ_{t→s}(K)` is invertible.
See more: Gaitsgory, On a vanishing conjecture appearing in the geometric Langlands
correspondence, §3.6, unnumbered (recalled).
See more: Zhu, An introduction to affine Grassmannians and the geometric Satake equivalence,
Definition A.2.1.
Catalogue: rt-def-universal-local-acyclicity. -/
def IsUniversallyLocallyAcyclic (F : PullPushFormalism.{w, v, u}) (f : X ⟶ S) (K : F.D X) :
    Prop :=
  ∀ sp : StrictSpecialization.{u} S, IsIso ((F.specializationMap f sp).app K)

end PullPushFormalism

/-- BBD 4.4.4's datum on a strictly henselian trait `S = Spec R`, uniformiser `ϖ`: a field `k(η')`
separable algebraic over `Frac R` (an extension of `k(η)` inside a separable closure `k(η̄)`)
with `ℓⁿ`-th roots of `ϖ` for all `n`, `ℓ` a prime invertible on `S`. `S` is BBD's strict
henselisation `S^h` itself. One root per `n` asked; all follow by Hensel (not proved here).
See more: Beilinson–Bernstein–Deligne, Faisceaux pervers, §4.4.4.
Catalogue:
rt-con-generalized-nearby-cycles-functor-intermediate-residue-field. -/
structure TameTraitExtension (ℓ : ℕ) where
  /-- The strictly henselian discrete valuation ring `R`, `S = Spec R`. -/ R : CommRingCat.{u}
  [isDomain : IsDomain R]
  [isDVR : IsDiscreteValuationRing R]
  [henselian : HenselianLocalRing R]
  [isSepClosed : IsSepClosed (ResidueField R)]
  /-- The field `k(η')`. -/ L : Type u
  [field : Field L]
  [algebra : Algebra R L]
  injective : Function.Injective (algebraMap R L)
  isAlgebraic : Algebra.IsAlgebraic R L
  /-- `k(η')` is separable over `k(η) = Frac R`. -/
  isSeparable : letI : FaithfulSMul R L := (faithfulSMul_iff_algebraMap_injective R L).mpr injective
    letI := FractionRing.liftAlgebra R L
    Algebra.IsSeparable (FractionRing R) L
  prime : ℓ.Prime
  ne_zero : (ℓ : ResidueField R) ≠ 0
  /-- The uniformiser `ϖ`. -/ ϖ : R
  irreducible : Irreducible ϖ
  exists_pow_eq : ∀ n : ℕ, ∃ x : L, x ^ ℓ ^ n = algebraMap R L ϖ

attribute [instance] TameTraitExtension.isDomain TameTraitExtension.isDVR
  TameTraitExtension.henselian TameTraitExtension.isSepClosed TameTraitExtension.field
  TameTraitExtension.algebra

/-- `S' ⟶ S`, `S'` the spectrum of the integral closure of `R` in `k(η')`. -/
local notation "ι[" E "]" => Spec.map (CommRingCat.ofHom (algebraMap (TameTraitExtension.R E)
  (integralClosure (TameTraitExtension.R E) (TameTraitExtension.L E))))
/-- `η' ⟶ S'`. -/
local notation "η[" E "]" => Spec.map (CommRingCat.ofHom (algebraMap
  (integralClosure (TameTraitExtension.R E) (TameTraitExtension.L E)) (TameTraitExtension.L E)))
/-- `s' ⟶ S'`, `s'` the reduced closed fibre of `S'/S`: `R'` modulo the radical of `𝔪_R R'`. -/
local notation "σ[" E "]" => Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.radical
  (Ideal.map (algebraMap (TameTraitExtension.R E) (integralClosure (TameTraitExtension.R E)
    (TameTraitExtension.L E))) (IsLocalRing.maximalIdeal (TameTraitExtension.R E))))))

/-- BBD's generalised nearby cycles `ψ'(K) = i'^* j'_* K : D(X'_η') ⥤ D(X'_s')`, `X' = X ×_S S'`,
`j' : X'_η' = X' ×_S' η' ⟶ X'`, `i' : X'_s' = X' ×_{S'} s' ⟶ X'`, `s'` the reduced closed fibre
of `S'/S` (`Spec` of `R'` modulo the radical of `𝔪_R R'`): 4.4.1 takes the two fibres of `X'/S'`,
not the thickening `X' ×_S s = X' ×_{S'} Spec (R'/ϖR')`, which is not reduced.
Not proved: that this radical is the maximal ideal of `R'` (`R'` is local as `R` is henselian).
See more: Beilinson–Bernstein–Deligne, Faisceaux pervers, §4.4.4.
Catalogue:
rt-con-generalized-nearby-cycles-functor-intermediate-residue-field. -/
def PullPushFormalism.generalizedNearbyCycles (F : PullPushFormalism.{w, v, u}) {ℓ : ℕ}
    (E : TameTraitExtension.{u} ℓ) {X : Scheme.{u}} (f : X ⟶ Spec E.R) :
    F.D (pullback (pullback.snd f ι[E]) η[E]) ⥤ F.D (pullback (pullback.snd f ι[E]) σ[E]) :=
  F.push (pullback.fst (pullback.snd f ι[E]) η[E]) ⋙
    F.pull (pullback.fst (pullback.snd f ι[E]) σ[E])

end AlgebraicGeometry.Scheme
