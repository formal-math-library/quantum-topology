import Canon.Algebra.Vertex.Conformal.Segal
import Canon.Algebra.Vertex.FieldTheory.Basic
import Canon.Algebra.Vertex.Virasoro.Basic
import Canon.Geometry.Manifold.Bordism.DisjointUnion
import Canon.Geometry.Manifold.RiemannSurface
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.RingTheory.Binomial


open VertexOperator Topology
open scoped MatrixGroups ComplexConjugate UpperHalfPlane Manifold ContDiff

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace VertexOperator

variable {V M : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup M] [Module ℂ M]

def BorcherdsIdentity (Y : V →ₗ[ℂ] VertexOperator ℂ V) (YM : V →ₗ[ℂ] VertexOperator ℂ M) :
    Prop :=
  ∀ (a b : V) (v : M) (m n r : ℤ),
    ∑ᶠ j : ℕ, Ring.choose (m : ℂ) j • ncoeff (YM (ncoeff (Y a) (r + j) b)) (m + n - j) v =
      ∑ᶠ j : ℕ, ((-1) ^ j * Ring.choose (r : ℂ) j) •
        (ncoeff (YM a) (m + r - j) (ncoeff (YM b) (n + j) v) -
          (-1 : ℂ) ^ r • ncoeff (YM b) (n + r - j) (ncoeff (YM a) (m + j) v))

end VertexOperator

/-- A chiral algebra of a two-dimensional conformal field theory: the space `V` spanned by its
holomorphic primary fields and their descendants, with the vacuum, the field `Y(a, z)` of every
state `a`, their operator products as the Borcherds identity, and the energy-momentum tensor: a
conformal vector whose modes give a Virasoro algebra of central charge `centralCharge` and whose
zero mode grades `V` by weights in `ℕ`.

See more: standard textbooks
Convention: bosonic, with single-valued correlation functions, so each spin `h - h̄` is an integer and a field with `h̄ = 0` has integer weight, at least the vacuum's weight `0`; a vertex operator algebra in Borcherds' form, fields given by states, not Beilinson–Drinfeld's D-module on a curve. -/
structure ChiralAlgebra (V : Type*) [AddCommGroup V] [Module ℂ V] where
  vacuum : V
  field : V →ₗ[ℂ] VertexOperator ℂ V
  conformalVector : V
  centralCharge : ℂ
  vacuum_ne_zero : vacuum ≠ 0
  ncoeff_field_vacuum : ∀ n : ℤ, ncoeff (field vacuum) n = if n = -1 then 1 else 0
  ncoeff_neg_one_vacuum : ∀ a : V, ncoeff (field a) (-1) vacuum = a
  ncoeff_vacuum_of_nonneg : ∀ (a : V) (n : ℤ), 0 ≤ n → ncoeff (field a) n vacuum = 0
  borcherds : BorcherdsIdentity field field
  ncoeff_one_conformalVector :
    ncoeff (field conformalVector) 1 conformalVector = (2 : ℂ) • conformalVector
  ncoeff_two_conformalVector : ncoeff (field conformalVector) 2 conformalVector = 0
  ncoeff_three_conformalVector :
    ncoeff (field conformalVector) 3 conformalVector = (centralCharge / 2) • vacuum
  ncoeff_conformalVector_of_four_le :
    ∀ j : ℤ, 4 ≤ j → ncoeff (field conformalVector) j conformalVector = 0
  translation : ∀ (a : V) (n : ℤ), ncoeff (field (ncoeff (field conformalVector) 0 a)) n =
    -(n : ℂ) • ncoeff (field a) (n - 1)
  iSup_eigenspace :
    ⨆ k : ℕ, Module.End.eigenspace (ncoeff (field conformalVector) 1) (k : ℂ) = ⊤

namespace ChiralAlgebra

variable {V : Type*} [AddCommGroup V] [Module ℂ V] (A : ChiralAlgebra V)

def toVertexAlgebra : VertexAlgebra ℂ V where
  vacuum := A.vacuum
  translation := ncoeff (A.field A.conformalVector) 0
  Y := A.field
  Y_vacuum := A.ncoeff_field_vacuum
  ncoeff_vacuum := A.ncoeff_vacuum_of_nonneg
  ncoeff_neg_one_vacuum := A.ncoeff_neg_one_vacuum
  translation_vacuum := A.ncoeff_vacuum_of_nonneg _ 0 le_rfl
  lie_translation a n := by
    ext v
    have h := A.borcherds A.conformalVector a v 0 n 0
    rw [finsum_eq_single _ 0 fun j hj => by
        rw [Int.cast_zero, Ring.choose_zero_pos ℂ (Nat.pos_of_ne_zero hj), zero_smul],
      finsum_eq_single _ 0 fun j hj => by
        rw [Int.cast_zero, Ring.choose_zero_pos ℂ (Nat.pos_of_ne_zero hj), mul_zero,
          zero_smul] ] at h
    simp only [Nat.cast_zero, add_zero, zero_add, sub_zero, Int.cast_zero, Ring.choose_zero_right,
      one_smul, pow_zero, mul_one, zpow_zero] at h
    rw [A.translation, LinearMap.smul_apply, neg_smul] at h
    rw [LieRing.of_associative_ring_bracket, LinearMap.sub_apply, Module.End.mul_apply,
      Module.End.mul_apply, ← h, LinearMap.smul_apply, neg_smul, ← Int.cast_smul_eq_zsmul ℂ]
  locality a b := by
    obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ k : ℤ, (N : ℤ) ≤ k → ncoeff (A.field a) k b = 0 :=
      ⟨(-((HahnModule.of ℂ).symm (A.field a b)).order).toNat, fun k hk =>
        ncoeff_eq_zero_of_lt_order _ _ _ (by omega)⟩
    refine ⟨N, fun m n => ?_⟩
    ext v
    have h := A.borcherds a b v m n N
    rw [finsum_eq_zero_of_forall_eq_zero fun j => by
      rw [hN _ (by omega)]
      simp only [map_zero, Pi.zero_apply, LinearMap.zero_apply, smul_zero] ] at h
    rw [finsum_eq_finsetSum_of_support_subset (s := Finset.range (N + 1)) _ fun j hj => by
      rw [Function.mem_support] at hj
      by_contra hjN
      apply hj
      rw [Finset.mem_coe, Finset.mem_range] at hjN
      rw [Int.cast_natCast, Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by omega),
        Nat.cast_zero, mul_zero, zero_smul] ] at h
    simp only [smul_sub, Finset.sum_sub_distrib, Int.cast_natCast, Ring.choose_natCast,
      zpow_natCast] at h
    rw [LinearMap.zero_apply, LinearMap.sum_apply]
    simp only [← Int.cast_smul_eq_zsmul ℂ, LinearMap.smul_apply,
      LieRing.of_associative_ring_bracket, LinearMap.sub_apply, Module.End.mul_apply, smul_sub,
      Finset.sum_sub_distrib]
    rw [h]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      push_cast
      rfl
    · rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      have hp : (-1 : ℂ) ^ (N - i) = (-1) ^ i * (-1) ^ N := by
        rw [← pow_add, show i + N = (N - i) + 2 * i by omega, pow_add, pow_mul, neg_one_sq,
          one_pow, mul_one]
      rw [smul_smul, Nat.add_sub_cancel, Nat.choose_symm (by omega), Nat.cast_sub (by omega),
        show n + ((N : ℤ) - i) = n + N - i by ring, show (m + N - ((N : ℤ) - i)) = m + i by ring]
      push_cast
      rw [hp]
      ring_nf

def mode (a : V) (h n : ℤ) : Module.End ℂ V := ncoeff (A.field a) (n + h - 1)

def modeAlgebra : LieSubalgebra ℂ (Module.End ℂ V) :=
  LieSubalgebra.lieSpan ℂ _ (Set.range fun p : V × ℤ => ncoeff (A.field p.1) p.2)

variable {M : Type*} [AddCommGroup M] [Module ℂ M]

/-- `YM` is a representation of the chiral algebra `A` on `M`: the action of its fields by operator
products, in which the vacuum acts by the identity and the Borcherds identity holds.

See more: standard textbooks
Convention: the orbit `[φ_i]` of primary fields is a representation which is also irreducible (`IsIrreducible`) and has a highest weight vector (`IsHighestWeightVector`); this predicate is the action alone. -/
def IsRepresentation (YM : V →ₗ[ℂ] VertexOperator ℂ M) : Prop :=
  (∀ n : ℤ, ncoeff (YM A.vacuum) n = if n = -1 then 1 else 0) ∧ BorcherdsIdentity A.field YM

/-- `v` is a highest weight vector of weight `h` for the action `YM`: it is nonzero, `L₀ v = h v`,
and every mode of positive index of a field of definite weight kills it.  In an irreducible
representation assembled from an orbit of Virasoro primaries it is the state of a primary field of
lowest weight.

See more: standard textbooks
Convention: the mode `n` of a field of weight `ha` is its coefficient `n + ha - 1`; the predicate is meant for a representation of `A` and is stated for the linear action. -/
def IsHighestWeightVector (YM : V →ₗ[ℂ] VertexOperator ℂ M) (v : M) (h : ℂ) : Prop :=
  v ≠ 0 ∧ ncoeff (YM A.conformalVector) 1 v = h • v ∧
    ∀ (a : V) (ha : ℕ), ncoeff (A.field A.conformalVector) 1 a = (ha : ℂ) • a →
      ∀ n : ℤ, 0 < n → ncoeff (YM a) (n + ha - 1) v = 0

/-- The action `YM` is irreducible: `M` is nonzero and its only subspaces stable under all modes of
all fields are zero and `M`.

See more: standard textbooks
Convention: meant for a representation of a chiral algebra; only the subspaces stable under the modes enter, so the vacuum and the algebra are not needed to state it. -/
def IsIrreducible (YM : V →ₗ[ℂ] VertexOperator ℂ M) : Prop :=
  Nontrivial M ∧ ∀ N : Submodule ℂ M,
    (∀ (a : V) (n : ℤ), ∀ x ∈ N, ncoeff (YM a) n x ∈ N) → N = ⊥ ∨ N = ⊤

end ChiralAlgebra

namespace CFT

/-- A holomorphic family of configurations of `n` points on Riemann surfaces of genus `g`, over an
open set `base` of `ℂ^k`, whose coordinates are the parameters `(z_i, m_a)`: a complex manifold
`total` of dimension `k + 1` with a proper holomorphic submersion to `base`, every fibre of which
is a surface of genus `g`, hence a compact Riemann surface, and `n` holomorphic sections with
distinct values on every fibre. -/
structure ConfigurationFamily (g n k : ℕ) where
  /-- The parameters. -/
  base : TopologicalSpace.Opens (Fin k → ℂ)
  /-- The union of the surfaces. -/
  total : Type
  [topologicalSpace : TopologicalSpace total]
  [t2Space : T2Space total]
  [chartedSpace : ChartedSpace (ℂ × (Fin k → ℂ)) total]
  [isManifold : IsManifold 𝓘(ℂ, ℂ × (Fin k → ℂ)) ω total]
  /-- The parameters of a point. -/
  proj : total → base
  isProperMap_proj : IsProperMap proj
  mdifferentiable_proj : MDifferentiable 𝓘(ℂ, ℂ × (Fin k → ℂ)) 𝓘(ℂ, Fin k → ℂ) proj
  surjective_mfderiv_proj : ∀ x,
    Function.Surjective (mfderiv 𝓘(ℂ, ℂ × (Fin k → ℂ)) 𝓘(ℂ, Fin k → ℂ) proj x)
  hasGenus_fibre : ∀ b, Surface.HasGenus {x // proj x = b} g
  /-- The insertion points. -/
  point : Fin n → base → total
  mdifferentiable_point : ∀ i,
    MDifferentiable 𝓘(ℂ, Fin k → ℂ) 𝓘(ℂ, ℂ × (Fin k → ℂ)) (point i)
  proj_point : ∀ i b, proj (point i b) = b
  point_injective : ∀ b, Function.Injective fun i => point i b

section Instances

variable {g n k : ℕ} (f : ConfigurationFamily g n k)

instance : TopologicalSpace f.total := f.topologicalSpace

instance : T2Space f.total := f.t2Space

instance : ChartedSpace (ℂ × (Fin k → ℂ)) f.total := f.chartedSpace

instance : IsManifold 𝓘(ℂ, ℂ × (Fin k → ℂ)) ω f.total := f.isManifold

end Instances

/-- A conformal field theory with primary fields labelled by `Φ` is rational: `G g α f y` being
the unnormalised correlation function of the fields `α` on the configuration at the parameters `y`
of the family `f`, for each genus and each list of fields there is a finite number `N` such that
in every holomorphic family of configurations, near every parameter, the correlation function is
a sum `∑ F I (y) * conj (F' I (y))` of `N` products of a holomorphic and an antiholomorphic
function. The two factors need not be conjugate to each other.

See more: standard textbooks
Convention: moduli and points enter as parameters of holomorphic families; the correlation function is given in each family, coordinates at the points and the anomaly's trivialisation fixed; conformal blocks enter only as the two factors, taken locally in the parameters, with `N` fixed per genus and field list. -/
def IsRational {Φ : Type*}
    (G : ∀ (g : ℕ) (α : List Φ) {k : ℕ} (f : ConfigurationFamily g α.length k), f.base → ℂ) :
    Prop :=
  ∀ g α, ∃ N : ℕ, ∀ (k : ℕ) (f : ConfigurationFamily g α.length k) (x : f.base),
    ∃ U ∈ 𝓝 (x : Fin k → ℂ), ∃ F F' : Fin N → (Fin k → ℂ) → ℂ,
      (∀ I, AnalyticOnNhd ℂ (F I) U) ∧ (∀ I, AnalyticOnNhd ℂ (F' I) U) ∧
        ∀ y : f.base, (y : Fin k → ℂ) ∈ U → G g α f y = ∑ I, F I y * conj (F' I y)

end CFT

/-- A function of the modulus `τ` of a torus is modular invariant when it takes equal values at
`τ` and at `g • τ` for every `g` of the modular group.

See more: standard textbooks
Convention: the partition function enters only as a function on the upper half-plane, with values in any type; `SL(2, ℤ)` acts through `PSL(2, ℤ)`, as its kernel is `±1`. -/
def UpperHalfPlane.IsModularInvariant {K : Type*} (Z : ℍ → K) : Prop :=
  ∀ (g : SL(2, ℤ)) (τ : ℍ), Z (g • τ) = Z τ
