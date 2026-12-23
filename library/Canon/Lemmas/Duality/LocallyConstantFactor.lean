/-
Multiplying rational cochains by locally constant functions; values of cocycles on homotopic
images of a cycle.
-/
import Canon.Lemmas.Bordism.FundamentalCycleCollar
import Canon.Lemmas.Duality.CupPairing
import Canon.Lemmas.Duality.Oriented.ConvexChartDuality
import Canon.Lemmas.SingularCohomology.Simplex
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Locally constant factors, homotopic cycles

A locally constant rational function `μ` is constant on each singular simplex, so it multiplies
cochains, commuting with the coboundary and with cup products; this is the cup product with the
class of `μ` in degree zero.  A cochain which is a cocycle where a homotopy runs takes equal
values on the two images of a cycle.

## Main definitions

* `AlgebraicTopology.scaleCochain μ φ`: the cochain `σ ↦ μ (σ v₀) * φ σ`.
-/

open CategoryTheory Simplicial Opposite Set

noncomputable section

namespace AlgebraicTopology

universe u

section Homotopy

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- A cochain which is a cocycle on a set containing a homotopy takes the same value on the
images of a cycle under the two ends of the homotopy. -/
theorem linearCombination_singularChainPush_eq_of_homotopy (H : C(unitInterval × X, Y)) {T : Set Y}
    (hH : ∀ p, H p ∈ T) {n : ℕ} {φ : singularCochain Y ℚ n} (hφ : φ ∈ cocyclesOn T n)
    {c : singularChain X n} (hc : singularChainBoundary X n c = 0) :
    Finsupp.linearCombination ℤ φ (singularChainPush n (homotopySlice H 1) c) =
      Finsupp.linearCombination ℤ φ (singularChainPush n (homotopySlice H 0) c) := by
  obtain ⟨r, hr, hr0, -⟩ := exists_singularChainBoundary_prismOperator H n c
  rw [hr0 hc, sub_zero] at hr
  rw [← sub_eq_zero, ← map_sub, ← hr, ← linearCombination_singularCoboundary_eq (R := ℚ)]
  exact (mem_cocyclesOn.1 hφ).linearCombination_eq_zero
    (prismOperator_mem_singularChainsIn H n (S := univ) (fun x _ t => hH (t, x))
      ((mem_singularChainsIn_iff c).2 fun _ _ _ => mem_univ _))

end Homotopy

section Scale

variable {X : Type u} [TopologicalSpace X]

/-- The product of a rational cochain with a function, taken at the first vertex. -/
def scaleCochain (μ : X → ℚ) {k : ℕ} (φ : singularCochain X ℚ k) : singularCochain X ℚ k :=
  fun σ => μ (SingularSimplex.toMap σ (stdSimplex.vertex 0)) * φ σ

variable {μ : X → ℚ}

/-- A locally constant function has one value on a singular simplex. -/
theorem eq_of_toMap (hμ : IsLocallyConstant μ) {k : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋k⦌) (s t : stdSimplex ℝ (Fin (k + 1))) :
    μ (SingularSimplex.toMap σ s) = μ (SingularSimplex.toMap σ t) := by
  have : PreconnectedSpace (stdSimplex ℝ (Fin (k + 1))) :=
    Subtype.preconnectedSpace (convex_stdSimplex ℝ (Fin (k + 1))).isPreconnected
  exact (hμ.comp_continuous (SingularSimplex.toMap σ).continuous).apply_eq_of_preconnectedSpace s t

/-- The product is additive in the cochain. -/
theorem scaleCochain_add {k : ℕ} (φ ψ : singularCochain X ℚ k) :
    scaleCochain μ (φ + ψ) = scaleCochain μ φ + scaleCochain μ ψ :=
  funext fun _ => mul_add _ _ _

/-- The product commutes with rational multiples. -/
theorem scaleCochain_smul {k : ℕ} (r : ℚ) (φ : singularCochain X ℚ k) :
    scaleCochain μ (r • φ) = r • scaleCochain μ φ :=
  funext fun _ => mul_left_comm _ _ _

/-- Two factors multiply. -/
theorem scaleCochain_scaleCochain (ν : X → ℚ) {k : ℕ} (φ : singularCochain X ℚ k) :
    scaleCochain μ (scaleCochain ν φ) = scaleCochain (fun x => μ x * ν x) φ :=
  funext fun _ => (mul_assoc _ _ _).symm

/-- The product vanishes where the cochain does. -/
theorem IsVanishingOn.scaleCochain {S : Set X} {k : ℕ} {φ : singularCochain X ℚ k}
    (hφ : IsVanishingOn φ S) : IsVanishingOn (scaleCochain μ φ) S := fun σ hσ => by
  show _ * φ σ = 0
  rw [hφ σ hσ, mul_zero]

/-- Pull-backs of products. -/
theorem singularCochainMap_scaleCochain {Y : Type u} [TopologicalSpace Y] (f : C(Y, X)) {k : ℕ}
    (φ : singularCochain X ℚ k) :
    singularCochainMap ℚ ℚ k f (scaleCochain μ φ) =
      scaleCochain (μ ∘ f) (singularCochainMap ℚ ℚ k f φ) :=
  rfl

/-- The coboundary commutes with a locally constant factor. -/
theorem singularCoboundary_scaleCochain (hμ : IsLocallyConstant μ) {k : ℕ}
    (φ : singularCochain X ℚ k) :
    singularCoboundary ℚ X ℚ k (scaleCochain μ φ) =
      scaleCochain μ (singularCoboundary ℚ X ℚ k φ) := by
  funext σ
  rw [scaleCochain, singularCoboundary_apply, singularCoboundary_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [scaleCochain, SingularSimplex.toMap_δ_apply, eq_of_toMap hμ σ _ (stdSimplex.vertex 0),
    mul_smul_comm]

/-- A product with a locally constant factor of a cocycle is a cocycle. -/
theorem scaleCochain_mem_singularCocycles (hμ : IsLocallyConstant μ) {k : ℕ}
    {φ : singularCochain X ℚ k} (hφ : φ ∈ singularCocyclesB ℚ X ℚ k) :
    scaleCochain μ φ ∈ singularCocyclesB ℚ X ℚ k := by
  rw [singularCocyclesB, LinearMap.mem_ker] at hφ ⊢
  rw [singularCoboundary_scaleCochain hμ, hφ]
  exact funext fun _ => mul_zero _

/-- A product with a locally constant factor of a coboundary is a coboundary. -/
theorem scaleCochain_mem_singularCoboundaries (hμ : IsLocallyConstant μ) {k : ℕ}
    {φ : singularCochain X ℚ k} (hφ : φ ∈ singularCoboundariesB ℚ X ℚ k) :
    scaleCochain μ φ ∈ singularCoboundariesB ℚ X ℚ k := by
  cases k with
  | zero =>
    rw [(Submodule.mem_bot ℚ).1 hφ]
    exact (Submodule.mem_bot ℚ).2 (funext fun _ => mul_zero _)
  | succ i =>
    obtain ⟨η, rfl⟩ := hφ
    exact ⟨scaleCochain μ η, singularCoboundary_scaleCochain hμ η⟩

/-- A locally constant factor passes through a cup product. -/
theorem cochainCupAux_scaleCochain (hμ : IsLocallyConstant μ) {p q n : ℕ}
    (φ : singularCochain X ℚ p) (ψ : singularCochain X ℚ q) :
    (cochainCupAux (LinearMap.mul ℚ ℚ) p q n (scaleCochain μ φ) ψ : singularCochain X ℚ n) =
      scaleCochain μ (cochainCupAux (LinearMap.mul ℚ ℚ) p q n φ ψ) := by
  funext σ
  simp only [scaleCochain, cochainCupAux_apply, LinearMap.mul_apply', SingularSimplex.toMap_map_op_apply]
  rw [eq_of_toMap hμ σ _ (stdSimplex.vertex 0), mul_assoc]

/-- The cup product with a cocycle of degree zero is the product with its function. -/
theorem cochainCupAux_zero_left {ψ : singularCochain X ℚ 0} {n : ℕ}
    (φ : singularCochain X ℚ n) :
    (cochainCupAux (LinearMap.mul ℚ ℚ) 0 n n ψ φ : singularCochain X ℚ n) =
      scaleCochain (fun x => ψ (SingularSimplex.vertexAt x)) φ := by
  funext σ
  rw [cochainCupAux_apply, LinearMap.mul_apply', scaleCochain,
    map_backFace_self _ n n rfl σ]
  congr 1
  congr 1
  refine SingularSimplex.ext_toMap fun t => ?_
  rw [SingularSimplex.toMap_map_op_apply, SingularSimplex.vertexAt, SingularSimplex.toMap_ofMap,
    ContinuousMap.const_apply]
  congr 1
  rw [Subsingleton.elim t (stdSimplex.vertex 0), stdSimplex.map_vertex]
  congr 1

/-- The function of a cocycle of degree zero on a locally path connected space is locally
constant. -/
theorem isLocallyConstant_of_mem_singularCocycles [LocallyPathConnectedSpace X]
    {ψ : singularCochain X ℚ 0} (hψ : ψ ∈ singularCocyclesB ℚ X ℚ 0) :
    IsLocallyConstant fun x => ψ (SingularSimplex.vertexAt x) := by
  refine (IsLocallyConstant.iff_exists_open _).2 fun x =>
    ⟨pathComponent x, IsOpen.pathComponent x, mem_pathComponent_self x, fun y hy => ?_⟩
  have h1 := congrFun (LinearMap.mem_ker.1 hψ) (SingularSimplex.ofPath hy.somePath)
  rw [singularCoboundary_zero_ofPath, Pi.zero_apply, sub_eq_zero] at h1
  exact h1

end Scale

end AlgebraicTopology
