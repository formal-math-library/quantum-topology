import Canon.RepresentationTheory.Smooth.Norm
import Canon.AlgebraicGeometry.Variety.AdelicPoints
import Canon.AlgebraicGeometry.Group.MultiplicativeType
import Canon.NumberTheory.Automorphic.GlobalField.Place
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.GroupTheory.Commensurable

universe u
open CategoryTheory AlgebraicGeometry
noncomputable section

/-- An abstract norm on a set `X`: a real function `‖·‖` on `X` with `‖x‖ ≥ 1` for all `x`.
See more: clay-harmonic-analysis-trace-formula, §18.1.
Catalogue: nt-def-norm-kottwitz-style-abstract-norm-on-a-set. -/
structure AbstractNorm (X : Type*) where
  /-- The function `x ↦ ‖x‖`. -/
  toFun : X → ℝ
  /-- `‖x‖ ≥ 1`. -/
  one_le : ∀ x, 1 ≤ toFun x

namespace AbstractNorm
variable {X : Type*}

/-- An abstract norm is applied as a function.
See more: clay-harmonic-analysis-trace-formula, §18.1.
Catalogue: nt-def-norm-kottwitz-style-abstract-norm-on-a-set. -/
instance : CoeFun (AbstractNorm X) fun _ => X → ℝ := ⟨toFun⟩

/-- `ν₂` dominates `ν₁` (`ν₁ ≺ ν₂`): `‖x‖₁ ≤ c ‖x‖₂^R` for all `x`, for some real `c, R > 0`.
See more: clay-harmonic-analysis-trace-formula, §18.1.
Catalogue: nt-def-norm-kottwitz-style-abstract-norm-on-a-set. -/
def IsDominatedBy (ν₁ ν₂ : AbstractNorm X) : Prop :=
  ∃ c R : ℝ, 0 < c ∧ 0 < R ∧ ∀ x, ν₁ x ≤ c * ν₂ x ^ R

/-- `ν₁` and `ν₂` are equivalent: each dominates the other.
See more: clay-harmonic-analysis-trace-formula, §18.1.
Catalogue: nt-def-norm-kottwitz-style-abstract-norm-on-a-set. -/
def IsEquivalent (ν₁ ν₂ : AbstractNorm X) : Prop :=
  ν₁.IsDominatedBy ν₂ ∧ ν₂.IsDominatedBy ν₁

variable {F A B : Type*} [NormedField F] [CommRing A] [Algebra F A] [CommRing B] [Algebra F B]

/-- The norm `‖x‖ = sup {1, |f₁(x)|, …, |f_m(x)|}` on `X(F) = Hom_F(A, F)` of a finite set
`s = {f₁, …, f_m} ⊆ A` (meant to generate `A`); it is `1` for `s = ∅`.
See more: clay-harmonic-analysis-trace-formula, §18.2, eq. (18.2.1).
Catalogue: nt-def-norm-on-x-f-kottwitz-norm-function. -/
def ofFinset (s : Finset A) : AbstractNorm (A →ₐ[F] F) where
  toFun x := max 1 ((s.sup fun f => ‖x f‖₊ : NNReal) : ℝ)
  one_le _ := le_max_left _ _

variable (F A) in
/-- The norms on `X(F)`, `X = Spec A`: the abstract norms equivalent to `ofFinset s` for a finite
set `s` of generators of `A` as an `F`-algebra (empty if `A` is not finitely generated).
See more: clay-harmonic-analysis-trace-formula, §18.2, eq. (18.2.1).
Catalogue: nt-def-norm-on-x-f-kottwitz-norm-function. -/
def affineNormClass : Set (AbstractNorm (A →ₐ[F] F)) :=
  {ν | ∃ s : Finset A, Algebra.adjoin F (s : Set A) = ⊤ ∧ ν.IsEquivalent (ofFinset s)}

variable (F A) in
/-- `B ⊆ X(F)` is bounded: some norm on `X(F)` is bounded above on `B`.
See more: clay-harmonic-analysis-trace-formula, §18.3.
Catalogue: nt-def-bounded-subset-with-respect-to-a-norm. -/
def IsAffineBounded (S : Set (A →ₐ[F] F)) : Prop :=
  ∃ ν ∈ affineNormClass F A, BddAbove ((fun x => ν x) '' S)

/-- The push-forward `g_*ν` on the image of `g : Y → X`: `(g_*ν)(x) = inf {ν(y) | g(y) = x}`.
See more: clay-harmonic-analysis-trace-formula, §18.6.
Catalogue: nt-def-norm-descent-property-for-a-morphism-of-affine-schemes. -/
def pushforward {Y : Type*} (g : Y → X) (ν : AbstractNorm Y) : AbstractNorm (Set.range g) where
  toFun x := ⨅ y : {y // g y = x.1}, ν y.1
  one_le x := by
    obtain ⟨y, hy⟩ := x.2
    have : Nonempty {y // g y = x.1} := ⟨⟨y, hy⟩⟩
    exact le_ciInf fun y => ν.one_le y.1

/-- Norm descent for `g : Y → X` and norms `νX`, `νY`: the restriction of `νX` to the image of `g`
is equivalent to `g_*νY`.
See more: clay-harmonic-analysis-trace-formula, §18.6.
Catalogue: nt-def-norm-descent-property-for-a-morphism-of-affine-schemes. -/
def HasDescent {Y : Type*} (g : Y → X) (νX : AbstractNorm X) (νY : AbstractNorm Y) : Prop :=
  IsEquivalent ⟨fun x => νX x.1, fun x => νX.one_le x.1⟩ (νY.pushforward g)

end AbstractNorm

/-- `φ : Spec B → Spec A` (given by `φ^# : A →ₐ[F] B`) has the norm descent property: for some
norms on `X(F)` and `Y(F)`, the induced `Y(F) → X(F)`, `y ↦ y ∘ φ^#`, has norm descent.
See more: clay-harmonic-analysis-trace-formula, §18.6.
Catalogue: nt-def-norm-descent-property-for-a-morphism-of-affine-schemes. -/
def AlgHom.HasNormDescent {F A B : Type*} [NormedField F] [CommRing A] [Algebra F A] [CommRing B]
    [Algebra F B] (φ : A →ₐ[F] B) : Prop :=
  ∃ νX ∈ AbstractNorm.affineNormClass F A, ∃ νY ∈ AbstractNorm.affineNormClass F B,
    νX.HasDescent (fun y : B →ₐ[F] F => y.comp φ) νY

namespace AlgebraicGeometry.Scheme

variable {F : Type u} [NormedField F] {X : Scheme.{u}}

/-- A finite cover of the `F`-scheme `π : X → Spec F` by affine opens `U_i`, with finite sets of
generators of each `Γ(X, U_i)` as an `F`-algebra (through `π`): the data of a norm on `X(F)`.
See more: clay-harmonic-analysis-trace-formula, §18.5.
Catalogue: nt-con-canonical-equivalence-class-of-norms-on-the-f-points-of-an-a. -/
structure NormedAffineCover (π : X ⟶ Spec (.of F)) where
  /-- The index set. -/
  ι : Type
  /-- The cover is finite. -/
  finite : Finite ι
  /-- The opens `U_i`. -/
  U : ι → X.Opens
  /-- Each `U_i` is affine. -/
  isAffine : ∀ i, IsAffineOpen (U i)
  /-- The `U_i` cover `X`. -/
  iSup_eq_top : ⨆ i, U i = ⊤
  /-- Generators of `Γ(X, U_i)`. -/
  gens : ∀ i, Finset Γ(X, U i)
  /-- They generate `Γ(X, U_i)` as an `F`-algebra. -/
  adjoin_eq_top : ∀ i, letI : Algebra F Γ(X, U i) :=
    ((π.appLE ⊤ (U i) le_top).hom.comp (Scheme.ΓSpecIso (.of F)).inv.hom).toAlgebra
    Algebra.adjoin F (gens i : Set Γ(X, U i)) = ⊤

variable {π : X ⟶ Spec (.of F)}

/-- The norm `‖p‖ = inf {‖p‖_i | p ∈ U_i(F)}` on `X(F)` of a normed affine cover, with
`‖p‖_i = sup {1, |f(p)| : f a generator of Γ(X, U_i)}`.
See more: clay-harmonic-analysis-trace-formula, §18.5.
Catalogue: nt-con-canonical-equivalence-class-of-norms-on-the-f-points-of-an-a. -/
def NormedAffineCover.norm (C : NormedAffineCover π) :
    AbstractNorm {p : Spec (.of F) ⟶ X // p ≫ π = 𝟙 _} where
  toFun p := ⨅ i : {i // p.1 default ∈ C.U i}, max 1 (((C.gens i).sup fun f =>
    ‖((Scheme.ΓSpecIso (.of F)).hom.hom ((p.1.appLE (C.U i) ⊤ (by
      rintro y -; rw [Subsingleton.elim y default]; exact i.2)).hom f) : F)‖₊ : NNReal) : ℝ)
  one_le p := by
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1
      (C.iSup_eq_top ▸ TopologicalSpace.Opens.mem_top (p.1 default) : p.1 default ∈ ⨆ i, C.U i)
    have : Nonempty {i // p.1 default ∈ C.U i} := ⟨⟨i, hi⟩⟩
    exact le_ciInf fun _ => le_max_left _ _

variable (π) in
/-- The canonical class of norms on `X(F)` for a scheme `X` over `F`: the abstract norms
equivalent to the norm of some normed finite affine cover (empty unless `X` is of finite type).
See more: clay-harmonic-analysis-trace-formula, §18.5.
Catalogue: nt-con-canonical-equivalence-class-of-norms-on-the-f-points-of-an-a. -/
def normClass : Set (AbstractNorm {p : Spec (.of F) ⟶ X // p ≫ π = 𝟙 _}) :=
  {ν | ∃ C : NormedAffineCover π, ν.IsEquivalent C.norm}

end AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.AffineGroupScheme

variable {K : Type u} [Field K] (O : Type*) [CommRing O] [Algebra O K]
  (T : CommAlgCat.{u} K ⥤ GrpCat.{u})

/-- The arithmetic subgroup `T(O) ⊆ T(K)`: the `t` with `χ(t) ∈ K_s` integral over `O` for every
`χ ∈ X^*(T)` (`t` viewed in `T(K_s)`); for `T` split by `L` it is `Hom(X^*(T), O_Lˣ)^{Gal(L/K)}`.
See more: clay-harmonic-analysis-trace-formula, p.312, prose ('Arithmetic subgroups of tori').
Catalogue: nt-def-arithmetic-subgroup-of-a-torus. -/
def integralCharacterSubgroup : Subgroup (T.obj (.of K K)) where
  carrier := {t | ∀ χ ∈ galoisCharacterGroup T,
    ((algebraMap K (SeparableClosure K)).comp (algebraMap O K)).IsIntegralElem
      ((χ (.of K (SeparableClosure K)) (AlgHom.id K _)
        ((T.map (CommAlgCat.ofHom (Algebra.ofId K (SeparableClosure K)))).hom t) :
          (SeparableClosure K)ˣ) : SeparableClosure K)}
  one_mem' χ _ := by
    rw [map_one, map_one, Units.val_one, ← map_one ((algebraMap K _).comp (algebraMap O K))]
    exact RingHom.isIntegralElem_map _
  mul_mem' ha hb χ hχ := by
    rw [map_mul, map_mul, Units.val_mul]
    exact RingHom.IsIntegralElem.mul _ (ha χ hχ) (hb χ hχ)
  inv_mem' ha χ hχ := by
    rw [map_inv, map_inv]
    exact ha χ⁻¹ (inv_mem hχ)

/-- `Γ ⊆ T(K)` is an arithmetic subgroup of the torus `T`: it is commensurable with `T(O)`. The
body does not use `_hT : IsTorus T`; it is a binder because off tori `T(O)` is not the integral
points (for `𝔾_a`, with no nontrivial characters, `T(O)` is all of `T(K)`, and `ℤ ⊆ ℚ` would not
be arithmetic).
See more: clay-harmonic-analysis-trace-formula, p.312, prose ('Arithmetic subgroups of tori').
Catalogue: nt-def-arithmetic-subgroup-of-a-torus. -/
def IsArithmeticSubgroup [(T ⋙ forget GrpCat).IsCorepresentable] (_hT : IsTorus T)
    (Γ : Subgroup (T.obj (.of K K))) : Prop :=
  Γ.Commensurable (integralCharacterSubgroup O T)

end AlgebraicGeometry.AffineGroupScheme
