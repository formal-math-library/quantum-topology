/-
An open set about the diagonal and the divisors of marked points whose closure misses the tori.
-/
import Canon.HeegaardFloer.Holomorphic.NearlySymmetricTriple
import Canon.Lemmas.HeegaardFloer.ComplexStructurePath
import Canon.Lemmas.SymmetricProduct.Topology
import Mathlib.Topology.Separation.Regular

/-!
# Data for nearly symmetric structures on a closed surface

For two families of pairwise disjoint closed sets on a closed Riemann surface and finitely many
marked points off them, the diagonal and the divisors of the marked points form a closed set of
the symmetric product that does not meet the two compact tori.  So they have an open
neighbourhood whose closure misses the tori, and the complex structure of the symmetric product
is nearly symmetric for it (Ozsváth and Szabó, Section 3.1).

## Main results

* `FloerAnalysis.exists_isNearlySymmetric_disjoint_closure`.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer

namespace FloerAnalysis

variable {S : Type*} [TopologicalSpace S] {d : ℕ}

/-- The torus of a family of compact sets is compact. -/
private theorem isCompact_torus_of_isCompact {γ : Fin d → Set S} (h : ∀ k, IsCompact (γ k)) :
    IsCompact (torus γ) := by
  have h' : {p : Fin d → S | ∀ k, p k ∈ γ k} = Set.univ.pi γ := by ext p; simp
  have := (isCompact_univ_pi h).image (SymmetricProductSpace.mk : C(Fin d → S, _)).continuous
  rw [torus, torus.model, h']
  exact this

/-- A tuple with one entry in each of pairwise disjoint sets has no repeated entry, and its
image is on no divisor of a point off these sets. -/
private theorem notMem_union_of_mem_torus {γ : Fin d → Set S}
    (hdis : Pairwise (Function.onFun Disjoint γ)) {B : Set S} (hB : Disjoint B (⋃ k, γ k))
    {x : SymmetricProductSpace S d} (hx : x ∈ torus γ) :
    x ∉ SymmetricProductSpace.mk '' {p | ¬ Function.Injective p} ∪
      SymmetricProductSpace.mk '' {p | ∃ k, p k ∈ B} := by
  obtain ⟨p, hp, rfl⟩ := hx
  rintro (⟨q, hq, he⟩ | ⟨q, ⟨k, hk⟩, he⟩) <;>
    obtain ⟨σ, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff q p).1 he
  · refine hq fun i j hij => σ.symm.injective ?_
    by_contra hne
    have hi := hp (σ.symm i)
    have hj := hp (σ.symm j)
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at hi hj
    exact Set.disjoint_left.1 (hdis hne) hi (hij ▸ hj)
  · have := hp (σ.symm k)
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at this
    exact Set.disjoint_left.1 hB hk (Set.mem_iUnion.2 ⟨σ.symm k, this⟩)

variable [CompactSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]

/-- On a closed Riemann surface, finitely many marked points off two families of pairwise
disjoint closed sets, with any Hermitian metric, belong to data for nearly symmetric structures
whose open set has closure off the two tori. -/
theorem exists_isNearlySymmetric_disjoint_closure {a b : Fin d → Set S}
    (ha : ∀ k, IsClosed (a k)) (hb : ∀ k, IsClosed (b k))
    (hda : Pairwise (Function.onFun Disjoint a)) (hdb : Pairwise (Function.onFun Disjoint b))
    {B : Set S} (hB : B.Finite) (hBd : Disjoint B (⋃ k, a k ∪ b k))
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p)
    (hg : ∀ (p : S) (v w : ℂ), g.inner p (Complex.I * v) (Complex.I * w) = g.inner p v w) :
    ∃ V : Set (SymmetricProductSpace S d), (∃ J, IsNearlySymmetric a b B V g J) ∧
      Disjoint (closure V) (torus a ∪ torus b) := by
  have : CompactSpace (SymmetricProductSpace S d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  set K := SymmetricProductSpace.mk '' {p : Fin d → S | ¬ Function.Injective p} ∪
    SymmetricProductSpace.mk '' {p : Fin d → S | ∃ k, p k ∈ B}
  have hK : IsCompact K := by
    refine IsCompact.union ?_ ?_ <;>
      refine IsCompact.image (IsClosed.isCompact ?_) SymmetricProductSpace.mk.continuous
    · have : {p : Fin d → S | ¬ Function.Injective p} =
          ⋃ (i : Fin d) (j : Fin d) (_ : i ≠ j), {p | p i = p j} := by
        ext p
        simp only [Function.Injective, not_forall, mem_ofPred_eq, mem_iUnion, exists_prop]
        exact exists_congr fun i => exists_congr fun j => and_comm
      rw [this]
      exact isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun j =>
        isClosed_iUnion_of_finite fun _ => isClosed_eq (continuous_apply i) (continuous_apply j)
    · have : {p : Fin d → S | ∃ k, p k ∈ B} = ⋃ k, (fun p : Fin d → S => p k) ⁻¹' B := by
        ext p
        simp
      rw [this]
      exact isClosed_iUnion_of_finite fun k => hB.isClosed.preimage (continuous_apply k)
  have hsep : Disjoint K (torus a ∪ torus b) := Set.disjoint_right.2 fun x hx => hx.elim
    (notMem_union_of_mem_torus hda (hBd.mono_right (iUnion_mono fun _ => subset_union_left)))
    (notMem_union_of_mem_torus hdb (hBd.mono_right (iUnion_mono fun _ => subset_union_right)))
  have hT : IsClosed (torus a ∪ torus b) :=
    ((isCompact_torus_of_isCompact fun k => (ha k).isCompact).union
      (isCompact_torus_of_isCompact fun k => (hb k).isCompact)).isClosed
  obtain ⟨V, hV, hKV, hVT⟩ := normal_exists_closure_subset hK.isClosed hT.isOpen_compl
    hsep.subset_compl_right
  have hdis : Disjoint (closure V) (torus a ∪ torus b) :=
    Set.subset_compl_iff_disjoint_right.1 hVT
  refine ⟨V, ⟨_, ⟨⟨hB, hBd, hV, (subset_union_left.trans hKV), (subset_union_right.trans hKV),
    hdis.mono_left subset_closure, hg⟩,
    ComplexStructurePath.isNearlySymmetricPathFor_smul_I (subset_union_left.trans hKV) g⟩⟩, hdis⟩

end FloerAnalysis
