import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.ContMDiffMap
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Topology.Germ
import Mathlib.Topology.Sets.Opens

open Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  (I' : ModelWithCorners ℝ E' H') {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

def smoothGermAt (x : M) : Subring (Germ (𝓝 x) ℝ) where
  carrier := {g | ∃ φ : M → ℝ, (∀ᶠ z in 𝓝 x, ContMDiffAt I 𝓘(ℝ) ∞ φ z) ∧
    (φ : Germ (𝓝 x) ℝ) = g}
  mul_mem' := by
    rintro _ _ ⟨φ, hφ, rfl⟩ ⟨ψ, hψ, rfl⟩
    exact ⟨φ * ψ, (hφ.and hψ).mono fun z h => h.1.mul h.2, rfl⟩
  one_mem' := ⟨1, .of_forall fun _ => contMDiffAt_const, rfl⟩
  add_mem' := by
    rintro _ _ ⟨φ, hφ, rfl⟩ ⟨ψ, hψ, rfl⟩
    exact ⟨φ + ψ, (hφ.and hψ).mono fun z h => h.1.add h.2, rfl⟩
  zero_mem' := ⟨0, .of_forall fun _ => contMDiffAt_const, rfl⟩
  neg_mem' := by rintro _ ⟨φ, hφ, rfl⟩; exact ⟨-φ, hφ.mono fun z h => h.neg, rfl⟩

namespace smoothGermAt

def eval (x : M) : smoothGermAt I x →+* ℝ :=
  Germ.valueRingHom.comp (smoothGermAt I x).subtype

def maximalIdeal (x : M) : Ideal (smoothGermAt I x) :=
  RingHom.ker (eval I x)

variable {I I'}

instance instAlgebraReal (x : M) : Algebra ℝ (smoothGermAt I x) :=
  RingHom.toAlgebra <| ((Germ.coeRingHom (𝓝 x)).comp (Pi.constRingHom M ℝ)).codRestrict _
    fun c => ⟨fun _ => c, .of_forall fun _ => contMDiffAt_const, rfl⟩

def pullback {x : M} {y : N} {f : M → N} (hf : ∀ᶠ z in 𝓝 x, ContMDiffAt I I' ∞ f z)
    (hxy : f x = y) : smoothGermAt I' y →+* smoothGermAt I x where
  toFun g := ⟨g.1.compTendsto f (hxy ▸ hf.self_of_nhds.continuousAt), by
    obtain ⟨_, φ, hφ, rfl⟩ := g
    refine ⟨φ ∘ f, (hf.and ((hxy ▸ hf.self_of_nhds.continuousAt :
      Tendsto f (𝓝 x) (𝓝 y)).eventually hφ)).mono fun z h => h.2.comp z h.1, rfl⟩⟩
  map_one' := rfl
  map_mul' := by rintro ⟨_, φ, -, rfl⟩ ⟨_, ψ, -, rfl⟩; rfl
  map_zero' := rfl
  map_add' := by rintro ⟨_, φ, -, rfl⟩ ⟨_, ψ, -, rfl⟩; rfl

def truncatedPullback (k : ℕ) {x : M} {y : N} {f : M → N}
    (hf : ∀ᶠ z in 𝓝 x, ContMDiffAt I I' ∞ f z) (hxy : f x = y) :
    smoothGermAt I' y ⧸ maximalIdeal I' y ^ (k + 1) →+*
      smoothGermAt I x ⧸ maximalIdeal I x ^ (k + 1) :=
  Ideal.quotientMap _ (pullback hf hxy) <| le_trans (Ideal.pow_right_mono (by
    rintro ⟨_, φ, -, rfl⟩ (h : φ y = 0)
    exact (show φ (f x) = 0 from hxy ▸ h)) _) (Ideal.le_comap_pow _ _)

end smoothGermAt

open smoothGermAt

def IsSmoothFamily {ES HS : Type*} [NormedAddCommGroup ES] [NormedSpace ℝ ES]
    [TopologicalSpace HS]
    (IS : ModelWithCorners ℝ ES HS) {S : Type*} [TopologicalSpace S] [ChartedSpace HS S]
    (F : S × M → N) (U : Set M) : Prop :=
  ContMDiffOn (IS.prod I) I' ∞ F (univ ×ˢ U)
