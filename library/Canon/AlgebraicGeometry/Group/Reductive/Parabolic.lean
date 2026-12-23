import Canon.AlgebraicGeometry.Group.Reductive.Split
import Mathlib.Algebra.DualNumber
import Mathlib.GroupTheory.Complement
import Canon.LinearAlgebra.RootSystem.Parabolic

universe u

open CategoryTheory

noncomputable section

namespace AlgebraicGeometry.AffineGroupScheme

variable {K : Type u} [Field K] {G : CommAlgCat.{u} K ⥤ GrpCat.{u}}
  [(G ⋙ forget GrpCat).IsCorepresentable]

local notation "K̄" => AlgebraicClosure K
local notation "res" => CommAlgCat.restrictScalarsAlgebraMap K (AlgebraicClosure K)

namespace ClosedSubgroup

/-- `P ≤ G` is a parabolic subgroup: `P` is smooth (the sources' closed subgroups are varieties)
and `P_{K̄}` contains a Borel subgroup `B` of `G_{K̄}`. For `P` defined over `K` this is a
parabolic `K`-subgroup of `G`.
See more: clay-harmonic-analysis-trace-formula, §6, prose.
See more: getz-hahn, Definition 2.47.
See more: sikora-character-varieties, §2, p. 5, prose.
Catalogue: nt-def-parabolic-subgroup-2. -/
def IsParabolic (P : ClosedSubgroup G) : Prop :=
  IsSmooth P.group ∧ ∃ B : ClosedSubgroup (res ⋙ G), B.IsBorel ∧
    ∀ R, (B.ι.app R).hom.range ≤ (P.ι.app ((res).obj R)).hom.range

/-- `P` is a minimal parabolic `K`-subgroup: a parabolic `K`-subgroup containing no strictly
smaller parabolic `K`-subgroup.
See more: clay-harmonic-analysis-trace-formula, §7, prose.
Catalogue: nt-def-minimal-parabolic-k-subgroup. -/
def IsMinimalParabolic (P : ClosedSubgroup G) : Prop :=
  P.IsParabolic ∧ ∀ Q : ClosedSubgroup G, Q.IsParabolic →
    (∀ R, (Q.ι.app R).hom.range ≤ (P.ι.app R).hom.range) →
      ∀ R, (P.ι.app R).hom.range ≤ (Q.ι.app R).hom.range

/-- `P` is a standard parabolic `K`-subgroup with respect to `P₀` (a minimal parabolic
`K`-subgroup): a parabolic `K`-subgroup containing `P₀`; these are the `P_I`, `I ⊆ _kΔ`.
See more: clay-harmonic-analysis-trace-formula, §7, prose.
Catalogue: nt-def-base-of-the-relative-root-system-and-the-parabolic-k-subgrou. -/
def IsStandardParabolic (P₀ P : ClosedSubgroup G) : Prop :=
  P.IsParabolic ∧ ∀ R, (P₀.ι.app R).hom.range ≤ (P.ι.app R).hom.range

/-- The root space `g_α ⊆ Lie(G)` of a character `α` of a torus `S ≤ G`: the `x` with
`Ad(s) x = α(s) x` in `G(R[ε])` for every `K`-algebra `R` and every `s ∈ S(R)`, where
`c • (a + bε) = a + cbε`.
See more: clay-harmonic-analysis-trace-formula, §7, prose.
Catalogue: nt-def-the-subalgebra-g-and-the-root-subgroup-u-for-a-k-root. -/
def rootSpace (S : ClosedSubgroup G) (α : characterGroup S.group) : Set (lieAlgebra G) :=
  {x | ∀ (R : CommAlgCat.{u} K) (s : S.group.obj R),
    let e : DualNumber K →ₐ[K] DualNumber R := DualNumber.lift
      ⟨(Algebra.ofId K (DualNumber R), DualNumber.eps), DualNumber.eps_mul_eps,
        fun _ => Commute.all _ _⟩
    let g := (G.map (CommAlgCat.ofHom (IsScalarTower.toAlgHom K R (DualNumber R)))).hom
      ((S.ι.app R).hom s)
    let y := (G.map (CommAlgCat.ofHom e)).hom x.1
    g * y * g⁻¹ = (G.map (CommAlgCat.ofHom ((TrivSqZeroExt.map
      (((α.1 R s : Rˣ) : R) • LinearMap.id)).restrictScalars K))).hom y}

end ClosedSubgroup

end AlgebraicGeometry.AffineGroupScheme

namespace RootPairing

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] (P : RootPairing ι R M N)

/-- `Φ_I`: the roots that are integral combinations of the roots indexed by `I` (for `I ⊆ Δ`, the
root subsystem of the standard Levi `M_I`; in the relative root system, `_kΦ_I`). For `I` inside a
base and `R` of characteristic zero it is `RootPairing.rootSubsystem I` (`R`-linear combinations).
See more: clay-harmonic-analysis-trace-formula, §6, prose.
Catalogue: nt-def-levi-decomposition-levi-factor. -/
def rootsSpannedBy (I : Set ι) : Set ι :=
  {i | P.root i ∈ AddSubgroup.closure (P.root '' I)}

end RootPairing
