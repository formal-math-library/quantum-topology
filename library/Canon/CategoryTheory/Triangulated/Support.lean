import Canon.CategoryTheory.Triangulated.Singularity
import Canon.AlgebraicGeometry.IndCoh.KoszulDuality
import Canon.AlgebraicGeometry.IndCoh.Support
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.RingTheory.MvPolynomial.Tower
import Mathlib.RingTheory.Spectrum.Prime.RingHom
import Mathlib.Topology.Algebra.Module.Alternating.Basic

universe u v w w'

open CategoryTheory

namespace AlgebraicGeometry

/-- `A(N) := Spec Sym(N)`, the total space of an `A`-module `N`: the affine scheme over `Spec A`
(through `A → Sym N`) representing `R ↦ Hom_A(N, R)`.
See more: Beilinson–Drinfeld, *Quantization of Hitchin's integrable system and Hecke
eigensheaves*, Proposition 7.12.15, notation preceding the statement.
Catalogue: rt-not-spec-sym. -/
noncomputable abbrev SpecSym (A N : Type u) [CommRing A] [AddCommGroup N] [Module A N] :
    Scheme.{u} :=
  Spec (.of (SymmetricAlgebra A N))

/-- `HH•(pt/V) := ⊕ₙ H^n(HC(pt/V))` for a `k`-module `V` (the tangent space at `pt`), as a
classical algebra: `HC(pt/V) = Sym(V) ⊗ k` is formal, so `HH•(pt/V) = Sym(V)`, `V` in degree `2`
(`PointHochschildCohomology.grade`), and `Spec HH•(pt/V) = V^*`.
See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and the geometric Langlands
conjecture*, §5.1.2, unnumbered (paragraph after Lemma 5.1.4).
Catalogue: rt-con-classical-hochschild-cohomology-algebra-hh. -/
abbrev PointHochschildCohomology (k V : Type u) [CommRing k] [AddCommGroup V] [Module k V] :
    Type u :=
  HochschildActingAlgebra k V k

/-- `HH^n(pt/V)`: `Sym^{n/2}(V)` for `n ≥ 0` even, `0` for `n` odd or negative.
See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and the geometric Langlands
conjecture*, §5.1.2, unnumbered (paragraph after Lemma 5.1.4).
Catalogue: rt-con-classical-hochschild-cohomology-algebra-hh. -/
def PointHochschildCohomology.grade (k V : Type u) [CommRing k] [AddCommGroup V] [Module k V]
    (n : ℤ) : Submodule k (PointHochschildCohomology k V) :=
  if 0 ≤ n ∧ Even n then HochschildActingAlgebra.grading k _ k (n / 2).toNat else ⊥

end AlgebraicGeometry

namespace CategoryTheory.Abelian

/-- `h^i(X, F) := dim_k H^i(X, F)`, with `H^i(X, F) = Ext^i(𝒪_X, F)` in a `k`-linear abelian
category of `𝒪_X`-modules (`O = 𝒪_X`); `0` when `H^i(X, F)` is infinite-dimensional.
See more: Simpson, *Moduli of representations of the fundamental group of a smooth projective
variety I*, p. 58, prose.
Catalogue: rt-not-h-i-notation. -/
noncomputable def cohomologyDim (k : Type u) [Field k] {C : Type v} [Category.{w} C] [Abelian C]
    [Linear k C] [HasExt.{w'} C] (O F : C) (i : ℕ) : ℕ :=
  Module.finrank k (Ext O F i)

end CategoryTheory.Abelian

namespace SymmetricAlgebra

variable {k : Type u} [CommRing k] {V : Type v} [AddCommGroup V] [Module k V] {N : Type w}
  [AddCommGroup N] [Module (SymmetricAlgebra k V) N]

/-- The support of `(N, d)`, for any `Sym V`-linear endomorphism `d` of a `Sym V`-module `N` (no
grading or `d ∘ d = 0` assumed): the classical support, in `Spec Sym V`, of `ker d / im d`. The
support of a DG `Sym(V[-2])`-module `A` is its application to `A.d` (`DGModule.support`).
See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and the geometric Langlands
conjecture*, §1.3.5, unnumbered.
Catalogue: rt-def-support-graded-module. -/
def cohomologySupport (d : N →ₗ[SymmetricAlgebra k V] N) :
    Set (PrimeSpectrum (SymmetricAlgebra k V)) :=
  Module.support (SymmetricAlgebra k V)
    (LinearMap.ker d ⧸ (LinearMap.range d).comap (LinearMap.ker d).subtype)

variable [Module k N] [IsScalarTower k (SymmetricAlgebra k V) N] in
/-- The support of a DG `Sym(V[-2])`-module `A` (`V` in degree `2`): the classical support, in
`Spec Sym V`, of its cohomology `H•(A) = A.cohomology` as a (graded) `Sym V`-module, i.e.
`cohomologySupport A.d`.
See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and the geometric Langlands
conjecture*, §1.3.5, unnumbered.
Catalogue: rt-def-support-graded-module. -/
def DGModule.support (A : DGModule k V N) : Set (PrimeSpectrum (SymmetricAlgebra k V)) :=
  cohomologySupport A.d

end SymmetricAlgebra

namespace CategoryTheory.Pretriangulated.EvenGradedAction

variable {T : Type*} [Category* T] [Preadditive T] [HasShift T ℤ]
  {A : Type*} [CommRing A] {𝒜 : ℕ → AddSubgroup A} [GradedRing 𝒜] (ρ : EvenGradedAction T 𝒜)

/-- `supp_A(t) ⊆ Spec A` for `t` in a preadditive `T` with a `ℤ`-shift (no triangulated or
compact-generation hypothesis) acted on by the evenly graded `A`: the conical Zariski-closed
`⋂ Y_a` over the homogeneous `a` with `t ∈ T_{Y_a}`. Under AG's hypotheses (§3.3.6) this is the
minimal conical Zariski-closed `Y` with `t ∈ T_Y`. `supp_A(0) = ∅` (`a = 1`).
See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and the geometric Langlands
conjecture*, Definition 3.3.4.
Catalogue: rt-def-support-object-triangulated-category. -/
def support (t : T) : Set (PrimeSpectrum A) :=
  PrimeSpectrum.zeroLocus {a | ∃ (n : ℕ) (b : 𝒜 n), (b : A) = a ∧ ρ.torsion b t}

end CategoryTheory.Pretriangulated.EvenGradedAction

namespace AlgebraicGeometry.QuasiSmooth

open MvPolynomial

variable {k : Type u} [CommRing k] {σ τ : Type v} [Fintype τ] [DecidableEq τ]
  (f : τ → MvPolynomial σ k) (z : σ → k)

/-- `H¹(T_z Z) = coker(df_z : k^σ → k^τ)` for `Z = 𝔸^σ ×_{𝔸^τ} {0}` the derived zero locus of `f`
and `z ∈ Z(k)`: `k^τ` modulo the Jacobian columns `(∂f_j/∂x_i(z))_j` (`T_z Z = [k^σ → k^τ]`).
See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and the geometric Langlands
conjecture*, §6.1.2, unnumbered.
Catalogue: rt-def-support-cohomology-t-z-1-module-sym. -/
abbrev TangentH1 : Type _ :=
  (τ → k) ⧸ Submodule.span k (Set.range fun i : σ => fun j => aeval z (pderiv i (f j)))

/-- `𝒪(Sing Z) → Sym H¹(T_z Z)`, `x_i ↦ z_i`, `y_j ↦ [e_j]`: its `Spec` is the fibre
`Sing(Z)_z = {z} ×_Z Sing(Z)^cl` of the scheme of singularities over `z`.
See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and the geometric Langlands
conjecture*, §6.1.2, unnumbered.
Catalogue: rt-def-support-cohomology-t-z-1-module-sym. -/
noncomputable def singFiberMap (hz : ∀ j, aeval z (f j) = 0) :
    SingRing f →ₐ[k] SymmetricAlgebra k (TangentH1 f z) :=
  Ideal.Quotient.liftₐ _ (aeval (Sum.elim (algebraMap k _ ∘ z)
    fun j => SymmetricAlgebra.ι k (TangentH1 f z) (Submodule.mkQ _ (Pi.single j 1)))) <| by
    have key (c : τ → k) : ∑ j, algebraMap k (SymmetricAlgebra k (TangentH1 f z)) (c j) *
        SymmetricAlgebra.ι k (TangentH1 f z) (Submodule.mkQ _ (Pi.single j 1)) =
        SymmetricAlgebra.ι k (TangentH1 f z) (Submodule.mkQ _ c) := by
      conv_rhs => rw [← Finset.univ_sum_single c, map_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Algebra.smul_def, ← LinearMap.map_smul, ← LinearMap.map_smul, ← Pi.single_smul',
        smul_eq_mul, mul_one]
    intro a ha
    refine RingHom.mem_ker.1 ((Ideal.span_le.2 ?_) ha)
    rintro _ (⟨j, rfl⟩ | ⟨i, rfl⟩) <;> rw [SetLike.mem_coe, RingHom.mem_ker]
    · rw [aeval_rename, Sum.elim_comp_inl, aeval_algebraMap_apply, hz, map_zero]
    · simp only [map_sum, map_mul, aeval_rename, Sum.elim_comp_inl, aeval_X, Sum.elim_inr,
        aeval_algebraMap_apply]
      have hc : Submodule.mkQ (Submodule.span k (Set.range fun i : σ => fun j =>
          aeval z (pderiv i (f j)))) (fun j => aeval z (pderiv i (f j))) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ⟨i, rfl⟩)
      rw [key, hc, map_zero]

/-- `Sing(Z)_z → Sing(Z)`, `Spec` of `singFiberMap`: identifies `Spec Sym H¹(T_z Z)` with the
fibre `{z} ×_Z Sing(Z)^cl` of the scheme of singularities.
See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and the geometric Langlands
conjecture*, §6.1.2, unnumbered.
Catalogue: rt-def-support-cohomology-t-z-1-module-sym. -/
noncomputable def singFiberInclusion (hz : ∀ j, aeval z (f j) = 0) :
    PrimeSpectrum (SymmetricAlgebra k (TangentH1 f z)) → PrimeSpectrum (SingRing f) :=
  PrimeSpectrum.comap (singFiberMap f z hz).toRingHom

/-- `supp_{Sym H¹(T_z Z)}(H•(M)) ⊆ Sing(Z)_z ⊆ Sing(Z)` for a `T_z(Z)[-1]`-module `M`, entering
through `H = H•(M)`, a graded module over `Sym H¹(T_z Z)` (generators in degree `2`): the
classical support of `H`, carried into `Sing(Z)` by `singFiberInclusion`.
See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and the geometric Langlands
conjecture*, §6.1.2, unnumbered.
Catalogue: rt-def-support-cohomology-t-z-1-module-sym. -/
def singFiberSupport (hz : ∀ j, aeval z (f j) = 0) (H : Type w) [AddCommGroup H]
    [Module (SymmetricAlgebra k (TangentH1 f z)) H] : Set (PrimeSpectrum (SingRing f)) :=
  singFiberInclusion f z hz '' Module.support (SymmetricAlgebra k (TangentH1 f z)) H

end AlgebraicGeometry.QuasiSmooth

namespace Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- `supp(ω) ⊆ M` for an `n`-form `ω` on an open `U ⊆ M`: the smallest closed `C ⊆ M` with
`ω = 0` on `U ∩ (M - C)`, i.e. the closure in `M` of `{x ∈ U | ω_x ≠ 0}`; `ω_x` is an alternating
`n`-form on `T_x M`.
See more: Nadler–Zaslow, *Constructible sheaves and the Fukaya category*, §4.4, unnumbered.
Catalogue: rt-def-support-differential-form. -/
def formSupport {n : ℕ} {U : TopologicalSpace.Opens M}
    (ω : ∀ x : U, TangentSpace I (x : M) [⋀^Fin n]→L[𝕜] 𝕜) : Set M :=
  closure (Subtype.val '' {x | ω x ≠ 0})

end Manifold
