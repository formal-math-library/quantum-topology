import Canon.AlgebraicTopology.Quasicategory.Basic
import Canon.AlgebraicTopology.Quasicategory.CommMon
import Canon.AlgebraicTopology.Quasicategory.GeometricRealization
import Canon.CategoryTheory.InfinityTwo.Basic
import Canon.InfinityCat.FullyFaithful
import Canon.InfinityCat.UnitTransformation
import Mathlib.AlgebraicTopology.Quasicategory.Basic
import Mathlib.Data.ENat.Defs
import Canon.AlgebraicGeometry.Spectral.Cospectrum
import Canon.AlgebraicTopology.Quasicategory.CommMon.Grouplike
import Canon.AlgebraicTopology.Quasicategory.Stable
import Canon.AlgebraicTopology.Spectrum.EInfinityRing.Adic
import Canon.InfinityCat.Localization
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
/-!
# Finite flat modules

A module `M` over an `E∞` ring space `A` is finite flat when its zeroth homotopy group is finitely
generated and projective over `π₀A` and determines the other homotopy groups by base change
(`EInfinityRingSpace.RingSpaceHomotopyModule.IsFiniteFlat`). The algebraic part of the condition is
`Module.IsFiniteFlatGraded`.
-/

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite Simplicial TensorProduct
open scoped Topology Topology.Homotopy unitInterval

/-- Finite flatness on homotopy groups, for `R = π₀A`, `A n = πₙ₊₁A`, `M k = πₖM` (`k ∈ ℤ`) and
`μ n : π₀M ⊗_R πₙ₊₁A → πₙ₊₁M`: `π₀M` is finitely generated projective over `R`, `πₖM = 0` for
`k < 0`, and every `μ n` is bijective.
See more: Lurie, Elliptic Cohomology I, Definition 6.1.1.
Catalogue: ht-def-finite-flat-module. -/
def Module.IsFiniteFlatGraded {R : Type*} [CommRing R] {A : ℕ → Type*} {M : ℤ → Type*}
    [∀ n, AddCommGroup (A n)] [∀ n, Module R (A n)] [∀ k, AddCommGroup (M k)]
    [∀ k, Module R (M k)] (μ : ∀ n : ℕ, M 0 ⊗[R] A n →ₗ[R] M ((n : ℤ) + 1)) : Prop :=
  Module.Projective R (M 0) ∧ Module.Finite R (M 0) ∧
    (∀ n : ℕ, Subsingleton (M (-((n : ℤ) + 1)))) ∧ ∀ n, Function.Bijective (μ n)

namespace EInfinityRingSpace

variable {P : Operad.EInfinityPair.{u}} {A : EInfinityRingSpace P}

namespace RingSpaceHomotopyModule

/-- A finite flat structure on an `A`-module `M`: the ring `π₀A`, the `π₀A`-modules `πₖM` (sum the
loop product, `[a]·[γ] = [t ↦ a·γ(t)]`) and `πₙ₊₁A`, and the comparison maps
`π₀M ⊗_{π₀A} πₙ₊₁A → πₙ₊₁M`, `[ξ] ⊗ [γ] ↦ [(s, t) ↦ γ(s)·ξ(t)]`, satisfying
`Module.IsFiniteFlatGraded`.
See more: Lurie, Elliptic Cohomology I, Definition 6.1.1.
Catalogue: ht-def-finite-flat-module. -/
structure FiniteFlatStructure (M : A.RingSpaceHomotopyModule) where
  /-- The ring `π₀A`. -/
  R : A.Pi0Ring
  /-- The `π₀A`-module `πₖM`. -/
  mod (k : ℤ) : ModuleCat.{u} R.ring
  /-- Its identification with `πₖM`. -/
  equiv (k : ℤ) : mod k ≃ M.homotopyGroup k
  map_add (k : ℤ) (x y : mod k) : equiv k (x + y) = equiv k x * equiv k y
  map_smul (k : ℤ) (a : A.carrier)
    (γ γ' : Ω^ (Fin (k.toNat + 2)) (M.seq.space ((-k).toNat + 2)) (M.seq.base ((-k).toNat + 2))) :
    (∀ t, γ' t = M.act _ (a, γ t)) → equiv k (R.equiv.symm (.mk a) • (equiv k).symm ⟦γ⟧) = ⟦γ'⟧
  /-- The `π₀A`-modules `πₙ₊₁A`. -/
  homotopy (n : ℕ) : A.HomotopyModule R n
  /-- The comparison map `π₀M ⊗_{π₀A} πₙ₊₁A → πₙ₊₁M`. -/
  comparison (n : ℕ) : mod 0 ⊗[R.ring] (homotopy n).mod →ₗ[R.ring] mod ((n : ℤ) + 1)
  comparison_tmul (n : ℕ) (ξ : Ω^ (Fin 2) (M.seq.space 2) (M.seq.base 2))
    (γ : Ω^ (Fin (n + 1)) A.carrier A.zero)
    (ζ : Ω^ (Fin (n + 1 + 2)) (M.seq.space 2) (M.seq.base 2)) :
      ComplementaryLemmas.IsHomotopyProduct M γ ξ ζ →
      equiv ((n : ℤ) + 1) (comparison n ((equiv 0).symm ⟦ξ⟧ ⊗ₜ (homotopy n).equiv.symm ⟦γ⟧)) = ⟦ζ⟧
  isFiniteFlatGraded :
    Module.IsFiniteFlatGraded (A := fun n => (homotopy n).mod) (M := fun k => mod k) comparison

/-- `M` is finite flat: `π₀M` is finitely generated projective over `π₀A` and
`π₀M ⊗_{π₀A} πₙA ≅ πₙM` for every `n`.
See more: Lurie, Elliptic Cohomology I, Definition 6.1.1.
Catalogue: ht-def-finite-flat-module. -/
def IsFiniteFlat (M : A.RingSpaceHomotopyModule) : Prop := Nonempty M.FiniteFlatStructure

/-- `M` is finite flat of rank `d`: finite flat, with `π₀M` of rank `d` at every prime of `π₀A`.
See more: Lurie, Elliptic Cohomology I, Definition 6.1.1.
Catalogue: ht-def-finite-flat-module. -/
def IsFiniteFlatOfRank (M : A.RingSpaceHomotopyModule) (d : ℕ) : Prop :=
  ∃ s : M.FiniteFlatStructure, ∀ p, Module.rankAtStalk (R := s.R.ring) (s.mod 0) p = d

end RingSpaceHomotopyModule

variable (A) in
/-- `Mod^ff_A`: the category of finite flat `A`-modules, a full subcategory of the `A`-modules.
See more: Lurie, Elliptic Cohomology I, Definition 6.1.1.
See more: Lurie, Elliptic Cohomology II, p. 139, prose (proof of Proposition 3.2.2).
Catalogue: ht-not-notation-for-finite-abelian-p-groups-and-finite-flat-modules. -/
abbrev FiniteFlatModule : Type _ :=
  ObjectProperty.FullSubcategory fun M : A.RingSpaceHomotopyModule => M.IsFiniteFlat

end EInfinityRingSpace

namespace ComplementaryLemmas

open EInfinityRingSpace

variable {P : Operad.EInfinityPair.{u}} {A B : EInfinityRingSpace P}

/-- A module over `B`, regarded as a module over `A` along a map `f : A → B`: the same spectrum, on
which a point `a` of `A` acts as `f(a)`. -/
def restrictScalars (f : Hom A B) (M : B.RingSpaceHomotopyModule) : A.RingSpaceHomotopyModule where
  seq := M.seq
  act i := (M.act i).comp (f.toContinuousMap.prodMap (.id _))
  act_base i a := M.act_base i _
  toLoop_act i a y t := M.toLoop_act i _ y t
  act_one i := by
    have h := M.act_one i
    rwa [← show f.toContinuousMap A.one = B.one from (f.isHom_mul _ _).trans
      (congrArg (B.mulAct.act default) (Subsingleton.elim _ _))] at h
  act_zero i := by
    have h := M.act_zero i
    rwa [← show f.toContinuousMap A.zero = B.zero from (f.isHom_add _ _).trans
      (congrArg (B.addAct.act default) (Subsingleton.elim _ _))] at h
  act_mul i c := by
    refine Eq.mpr (congrArg₂ _ (ContinuousMap.ext fun p => ?_) rfl) ((M.act_mul i c).comp
      (.refl (f.toContinuousMap.prodMap (f.toContinuousMap.prodMap (.id (M.seq.space i))))))
    refine congrArg (fun b => M.act i (b, p.2.2)) ((f.isHom_mul c _).trans
      (congrArg (B.mulAct.act c) (funext fun j => ?_)))
    fin_cases j <;> rfl
  act_add i c := by
    refine Eq.mpr (congrArg₂ _ (ContinuousMap.ext fun p => ?_) rfl) ((M.act_add i c).comp
      (.refl (f.toContinuousMap.prodMap (f.toContinuousMap.prodMap (.id (M.seq.space i))))))
    refine congrArg (fun b => M.seq.toLoop i (M.act i (b, p.2.2))) ((f.isHom_add c _).trans
      (congrArg (B.addAct.act c) (funext fun j => ?_)))
    fin_cases j <;> rfl

/-- A continuous map is an *isomorphism up to degree* `n` if it is bijective on path components and
on the homotopy groups of degrees `1, …, n`, at every base point. -/
def IsIsoUpTo {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (n : ℕ∞)
    (f : C(X, Y)) : Prop :=
  Function.Bijective f.onPathComponents ∧
    ∀ k : ℕ, (k + 1 : ℕ) ≤ n → ∀ x : X, Function.Bijective (f.onHomotopyGroup (Fin (k + 1)) x)

end ComplementaryLemmas
