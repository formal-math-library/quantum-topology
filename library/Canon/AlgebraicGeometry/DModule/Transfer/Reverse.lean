import Canon.AlgebraicGeometry.DModule.Transfer
import Canon.DerivedGeometry.DifferentialOperator

/-!
# The transfer bimodule for direct images

For a real analytic map `f : M → N` the sheaf `𝒟_{N ← M}` consists of the differential operators
along `f` from the densities on `N` to the densities on `M`.

## Main definitions

* `ComplementaryLemmas.operatorsAlong φ X Y`: the differential operators of finite order along a ring map
  `φ : B → A`, from a `B`-module `X` to an `A`-module `Y`.
* `transferBimoduleRev hf U V h`: the sections of `𝒟_{N ← M}` on `U ⊆ M` that act on the densities on
  `V ⊆ N`, for `f(U) ⊆ V`.
-/

universe u v

open scoped Manifold ContDiff
open TopologicalSpace Set DerivedGeometry

noncomputable section

namespace ComplementaryLemmas

variable {k A B : Type*} [CommRing k] [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]

/-- The differential operators of finite order along `φ : B → A`, from a `B`-module `X` to an
`A`-module `Y`: the elements of `B` act on `Y` through `φ`. -/
def operatorsAlong (φ : B →ₐ[k] A) (X Y : Type*) [AddCommGroup X] [Module k X] [Module B X]
    [IsScalarTower k B X] [AddCommGroup Y] [Module k Y] [Module A Y] [IsScalarTower k A Y] :
    Submodule A (X →ₗ[k] Y) :=
  letI := Module.compHom Y φ.toRingHom
  haveI : IsScalarTower k B Y :=
    ⟨fun c b y => (congrArg (· • y) (map_smul φ c b)).trans (smul_assoc c (φ b) y)⟩
  { carrier := {P | ∃ n, IsDifferentialOperatorLE B n P}
    add_mem' := by
      rintro P Q ⟨m, hP⟩ ⟨n, hQ⟩
      exact ⟨max m n, (hP.mono (le_max_left m n)).add (hQ.mono (le_max_right m n))⟩
    zero_mem' := ⟨0, .zero 0⟩
    smul_mem' := by
      rintro a P ⟨n, hP⟩
      have ha : IsDifferentialOperatorLE B 0 (Algebra.lsmul k k Y a) :=
        fun b y => smul_comm a (φ b) y
      exact ⟨0 + n, ha.comp hP⟩ }

end ComplementaryLemmas

open ComplementaryLemmas

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ω M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type v} [TopologicalSpace N]
  [ChartedSpace H' N] [IsManifold J ω N]

/-- The sections of the transfer bimodule `𝒟_{N ← M}` of a real analytic map `f : M → N`: the
differential operators of finite order along `f` that take densities on `V ⊆ N` to densities on
`U ⊆ M`, for `f(U) ⊆ V`.  This is `𝒟_{M → N}` with the densities of `M` twisted in on the left and the
inverse densities of `N` on the right, the side on which the functions on `N` act.  The left action
of `𝒟_N` and the right action of `𝒟_M` are in `Reverse/Action.lean`.

See more: Kashiwara, The Riemann–Hilbert problem for holonomic systems, §4.3. -/
def transferBimoduleRev {f : M → N} (hf : ContMDiff I J ω f) (U : Opens M) (V : Opens N)
    (h : MapsTo f U V) : Submodule (realAnalyticSubalgebra I M U)
      (densitySections J N V →ₗ[ℂ] densitySections I M U) :=
  operatorsAlong (realAnalyticPullback hf h) (densitySections J N V) (densitySections I M U)

end
