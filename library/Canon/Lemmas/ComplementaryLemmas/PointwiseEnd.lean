import Mathlib.Algebra.Algebra.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.IsUniformGroup.Constructions
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.UniformSpace.DiscreteUniformity
import Mathlib.Topology.UniformSpace.Pi

/-!
# The endomorphisms of a discrete module

The endomorphism ring of a module, with the topology of pointwise convergence for the discrete
topology of the module, is a complete and separated topological ring.
-/

open Topology UniformSpace

noncomputable section

namespace ComplementaryLemmas

variable (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]

/-- The ring of endomorphisms of the discrete module `M`, with the topology of pointwise
convergence. -/
def PointwiseEnd : Type _ := Module.End R M

namespace PointwiseEnd

instance : Ring (PointwiseEnd R M) := inferInstanceAs (Ring (Module.End R M))

instance : Algebra R (PointwiseEnd R M) := inferInstanceAs (Algebra R (Module.End R M))

variable {R M}

/-- The values of an endomorphism. -/
def eval : PointwiseEnd R M →+ M → M where
  toFun f v := (show Module.End R M from f) v
  map_zero' := rfl
  map_add' _ _ := rfl

theorem ext {f g : PointwiseEnd R M} (h : ∀ v, eval f v = eval g v) : f = g := LinearMap.ext h

theorem eval_mul (f g : PointwiseEnd R M) (v : M) : eval (f * g) v = eval f (eval g v) := rfl

/-- The value at a given vector. -/
def evalAt (v : M) : PointwiseEnd R M →+ M := (Pi.evalAddMonoidHom (fun _ : M => M) v).comp eval

variable (R M)

instance : UniformSpace (PointwiseEnd R M) :=
  letI : UniformSpace M := ⊥
  UniformSpace.comap eval inferInstance

instance : IsUniformAddGroup (PointwiseEnd R M) := by
  let : UniformSpace M := ⊥
  exact IsUniformAddGroup.comap eval

theorem isUniformEmbedding_eval :
    letI : UniformSpace M := ⊥
    IsUniformEmbedding (eval : PointwiseEnd R M → M → M) :=
  letI : UniformSpace M := ⊥
  ⟨⟨rfl⟩, fun _ _ h => LinearMap.ext (congrFun h)⟩

instance : T2Space (PointwiseEnd R M) := by
  let : UniformSpace M := ⊥
  exact (isUniformEmbedding_eval R M).isEmbedding.t2Space

variable {R M} in
theorem continuous_iff {X : Type*} [TopologicalSpace X] {f : X → PointwiseEnd R M} :
    Continuous f ↔ ∀ v, IsLocallyConstant fun x => eval (f x) v := by
  let : UniformSpace M := ⊥
  have : DiscreteTopology M := inferInstance
  rw [(isUniformEmbedding_eval R M).isEmbedding.continuous_iff, continuous_pi_iff]
  exact forall_congr' fun v => (IsLocallyConstant.iff_continuous _).symm

instance : IsTopologicalRing (PointwiseEnd R M) where
  continuous_add := continuous_add
  continuous_neg := continuous_neg
  continuous_mul := continuous_iff.2 fun v => by
    have h := continuous_iff.1 (continuous_id (X := PointwiseEnd R M))
    refine (IsLocallyConstant.iff_exists_open _).2 fun p => ?_
    refine ⟨{q | eval q.1 (eval p.2 v) = eval p.1 (eval p.2 v)} ∩ {q | eval q.2 v = eval p.2 v},
      ((h _).isOpen_fiber _).preimage continuous_fst |>.inter
        (((h _).isOpen_fiber _).preimage continuous_snd), ⟨rfl, rfl⟩, fun q hq => ?_⟩
    rw [eval_mul, eval_mul, hq.2, hq.1]

instance : CompleteSpace (PointwiseEnd R M) := by
  let : UniformSpace M := ⊥
  have : DiscreteTopology M := inferInstance
  rw [completeSpace_iff_isComplete_range (isUniformEmbedding_eval R M).isUniformInducing]
  refine IsClosed.isComplete ?_
  have : Set.range (eval : PointwiseEnd R M → M → M) =
      {f | ∀ v w, f (v + w) = f v + f w} ∩ {f | ∀ (r : R) v, f (r • v) = r • f v} := by
    refine Set.Subset.antisymm ?_ fun f hf => ⟨({ toFun := f, map_add' := hf.1, map_smul' := hf.2 } :
      Module.End R M), rfl⟩
    rintro _ ⟨f, rfl⟩
    exact ⟨map_add (show Module.End R M from f), map_smul (show Module.End R M from f)⟩
  rw [this]
  simp only [Set.ofPred_forall]
  refine (isClosed_iInter fun v => isClosed_iInter fun w => ?_).inter
    (isClosed_iInter fun r => isClosed_iInter fun v => ?_)
  · have h : Continuous fun f : M → M => (f v, f w) :=
      (continuous_apply v).prodMk (continuous_apply w)
    exact isClosed_eq (continuous_apply _)
      ((continuous_of_discreteTopology (f := fun p : M × M => p.1 + p.2)).comp h)
  · exact isClosed_eq (continuous_apply _)
      ((continuous_of_discreteTopology (f := fun x : M => r • x)).comp (continuous_apply v))

variable {R M}

/-- The endomorphisms that kill a given vector are a neighbourhood of zero. -/
theorem setOf_eval_eq_zero_mem_nhds (v : M) : {f : PointwiseEnd R M | eval f v = 0} ∈ 𝓝 0 :=
  ((continuous_iff.1 continuous_id v).isOpen_fiber 0).mem_nhds rfl

/-- Every neighbourhood of zero contains the endomorphisms that kill suitable finitely many
vectors. -/
theorem exists_finset_of_mem_nhds {U : Set (PointwiseEnd R M)} (hU : U ∈ 𝓝 0) :
    ∃ s : Finset M, {f | ∀ v ∈ s, eval f v = 0} ⊆ U := by
  let : UniformSpace M := ⊥
  have : DiscreteTopology M := inferInstance
  rw [(isUniformEmbedding_eval R M).isEmbedding.isInducing.nhds_eq_comap, map_zero, nhds_pi,
    Filter.mem_comap] at hU
  obtain ⟨t, ht, htU⟩ := hU
  obtain ⟨⟨I, w⟩, ⟨hI, hw⟩, hIt⟩ := (Filter.hasBasis_pi fun v : M =>
    (nhds (0 : M)).basis_sets).mem_iff.1 ht
  refine ⟨hI.toFinset, fun f hf => htU (hIt fun v hv => ?_)⟩
  rw [hf v (hI.mem_toFinset.2 hv)]
  exact mem_of_mem_nhds (hw v hv)

/-- A series of endomorphisms of which only finitely many terms are not zero at any given vector
converges to the endomorphism of the finite sums. -/
theorem hasSum_iff {ι : Type*} {f : ι → PointwiseEnd R M} {x : PointwiseEnd R M}
    (hf : ∀ v, (Function.support fun i => eval (f i) v).Finite) :
    HasSum f x ↔ ∀ v, eval x v = ∑ᶠ i, eval (f i) v := by
  let : UniformSpace M := ⊥
  have : DiscreteTopology M := inferInstance
  have h (v : M) : HasSum (fun i => eval (f i) v) (∑ᶠ i, eval (f i) v) := by
    rw [finsum_eq_sum _ (hf v)]
    exact hasSum_sum_of_ne_finset_zero fun i hi => by simpa using hi
  rw [← (isUniformEmbedding_eval R M).isEmbedding.isInducing.hasSum_iff, Pi.hasSum]
  exact forall_congr' fun v => ⟨fun hx => hx.unique (h v), fun hx => by rw [hx]; exact h v⟩

end PointwiseEnd

end ComplementaryLemmas
