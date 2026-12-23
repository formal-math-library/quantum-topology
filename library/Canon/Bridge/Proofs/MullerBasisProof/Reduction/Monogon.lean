/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.MullerBasisProof.HalfDisc.Arc
import Canon.Bridge.Proofs.MullerBasisProof.Reduction.Straighten
import Canon.Lemmas.Skein.MonogonSpan
import Mathlib.Analysis.Convex.Contractible

/-!
# Müller's basis of the monogon

The stated skein algebra of the half-plane, a disc with one boundary puncture, is free on `1`.
The half-plane has no corner arc, so the reduced algebra is the same, and its only Müller diagram
is the empty one, as every arc is homotopic into the boundary line and every loop is contractible.

## Main statements

* `Skein.ReducedStatedSkein.mullerBasis_basis_halfPlane`: Müller's basis theorem for the monogon.
-/

open scoped Manifold ContDiff Topology TensorProduct
open Set

noncomputable section

namespace Skein

namespace ReducedStatedSkein

open PuncturedHalfPlane (pt)

variable {R : Type*} [CommRing R] (r : Rˣ)

/-- The half-plane has no bad arc, so the quotient map onto its reduced algebra is injective. -/
theorem ofStatedSkein_injective_halfPlane :
    Function.Injective (ofStatedSkein halfPlaneOrientation R r) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  rw [ofStatedSkein_eq_zero_iff] at hx
  have hle : StatedSkein.badArcIdeal halfPlaneOrientation R r ≤ ⊥ := by
    refine TwoSidedIdeal.span_le.2 ?_
    rintro _ ⟨T, ⟨T₀, ⟨ψ, f, hψ, -⟩, -⟩, -⟩
    exact absurd hψ (not_isOrientedCorner_halfPlane ψ)
  exact (TwoSidedIdeal.mem_bot _).1 (hle hx)

/-- The half-plane has no simple diagram other than the empty one. -/
theorem eq_empty_of_isSimpleDiagram_halfPlane {D : Set (EuclideanHalfSpace 2)}
    (hD : IsSimpleDiagram (𝓡∂ 2) D) : D = ∅ := by
  have : T2Space (EuclideanHalfSpace 2) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  have : SecondCountableTopology (EuclideanHalfSpace 2) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  have : ContractibleSpace (EuclideanHalfSpace 2) :=
    (EuclideanHalfSpace.convex (n := 2)).contractibleSpace ⟨0, by simp⟩
  obtain ⟨⟨n, m, c, γ, hc, hγ, -, hdis, -, hDeq, -⟩, htriv⟩ := hD
  have hloop : ∀ i : Fin n, False := by
    intro i
    obtain ⟨⟨g, hg, hgr⟩, hbound, -⟩ := hc i
    exact hbound (Surface.IsContractibleCurve.boundsDisk_halfSpace
      ⟨⟨g, hg.continuous⟩, hg, hgr, by
          simpa using (id_nullhomotopic (EuclideanHalfSpace 2)).comp_left ⟨g, hg.continuous⟩⟩)
  have : IsEmpty (Fin n) := ⟨hloop⟩
  rw [iUnion_of_empty, empty_union] at hDeq
  have harc : ∀ j : Fin m, False := by
    intro j
    obtain ⟨hemb, hb⟩ := hγ j
    let γp : Path (γ j 0) (γ j 1) := ⟨⟨γ j, hemb.continuous⟩, rfl, rfl⟩
    let β : ℝ → EuclideanHalfSpace 2 := fun t => pt 0 t le_rfl
    have hval : ∀ t, β t ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) := fun t =>
      (Surface.HalfSpace.mem_boundary_iff _).2 rfl
    have hβc : Continuous β := by
      refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp
        (continuous_pi fun i => ?_)) _
      fin_cases i <;> simp <;> fun_prop
    have hβ : Topology.IsEmbedding β :=
      Function.LeftInverse.isEmbedding (f := fun x : EuclideanHalfSpace 2 => x.1 1)
        (fun t => rfl) ((PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val) hβc
    have hend : ∀ t, t = 0 ∨ t = 1 → γ j t = β ((γ j t).1 1) := by
      intro t ht
      have h0 := (Surface.HalfSpace.mem_boundary_iff _).1 ((hb t).2 ht)
      refine Subtype.ext (PiLp.ext fun i => ?_)
      fin_cases i
      · exact h0
      · rfl
    let ρ : Path (γ j 0) (γ j 1) :=
      { toFun := fun t => β ((1 - (t : ℝ)) * (γ j 0).1 1 + (t : ℝ) * (γ j 1).1 1)
        continuous_toFun := hβc.comp (by fun_prop)
        source' := by simpa using (hend 0 (Or.inl rfl)).symm
        target' := by simpa using (hend 1 (Or.inr rfl)).symm }
    have htrivial : IsTrivialArc (𝓡∂ 2) (range (γ j)) :=
      isTrivialArc_of_homotopic_boundary (γ := γp) (ρ := ρ) hemb.injective hb hβ hval
        (range_subset_iff.2 fun t => mem_range_self _)
        (SimplyConnectedSpace.paths_homotopic γp ρ)
    refine htriv (γ j 0) ?_
    convert htrivial
    refine Subset.antisymm ?_ ((isPreconnected_range hemb.continuous).subset_connectedComponentIn
      (mem_range_self 0) (hDeq ▸ subset_iUnion (fun k => range (γ k)) j))
    have hcl : ∀ k, IsClosed (range (γ k)) := fun k =>
      (isCompact_range (hγ k).1.continuous).isClosed
    have hsub : connectedComponentIn D (γ j 0) ⊆
        range (γ j) ∪ ⋃ k : {k // k ≠ j}, range (γ k.1) := by
      intro x hx
      have hxD := connectedComponentIn_subset D _ hx
      rw [hDeq] at hxD
      obtain ⟨k, hk⟩ := mem_iUnion.1 hxD
      by_cases e : k = j
      · exact Or.inl (e ▸ hk)
      · exact Or.inr (mem_iUnion.2 ⟨⟨k, e⟩, hk⟩)
    have hint : connectedComponentIn D (γ j 0) ∩
        (range (γ j) ∩ ⋃ k : {k // k ≠ j}, range (γ k.1)) = ∅ := by
      refine eq_empty_of_forall_notMem fun x ⟨_, hxj, hxk⟩ => ?_
      obtain ⟨k, hk⟩ := mem_iUnion.1 hxk
      exact disjoint_left.1 (hdis k.2) hk hxj
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_connectedComponentIn _ _
      (hcl j) (isClosed_iUnion_of_finite fun k : {k // k ≠ j} => hcl k.1) hsub hint with h | h
    · exact h
    · exfalso
      have hmem : γ j 0 ∈ connectedComponentIn D (γ j 0) :=
        mem_connectedComponentIn (hDeq ▸ mem_iUnion.2 ⟨j, mem_range_self 0⟩)
      obtain ⟨k, hk⟩ := mem_iUnion.1 (h hmem)
      exact disjoint_left.1 (hdis k.2) hk (mem_range_self 0)
  have : IsEmpty (Fin m) := ⟨harc⟩
  rwa [iUnion_of_empty] at hDeq

/-- The only element of Müller's basis of the half-plane is `1`. -/
theorem mullerBasis_halfPlane : mullerBasis halfPlaneOrientation R r = {1} := by
  ext x
  constructor
  · rintro ⟨T, hT, rfl⟩
    have hbands : T.1.1 = ∅ := image_eq_empty.1 (eq_empty_of_isSimpleDiagram_halfPlane hT.1)
    have e : T = StatedTangle.empty (𝓡∂ 2) ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) ℤˣ := by
      obtain ⟨n, m, c, a, σ, hc, hB, he⟩ := T.2
      refine Subtype.ext (Prod.ext hbands
          (funext fun l => eq_empty_of_forall_notMem fun p hp => ?_))
      rw [he] at hp
      obtain ⟨e, -, s, hs, rfl⟩ := mem_bandEnds_iff.1 hp
      have hmem : a e.1 (endParam e.2, s) ∈ T.1.1 := by
        rw [hB]
        exact Or.inr (mem_iUnion.2 ⟨e.1, _, endParam_mem_bandRect e.2 hs, rfl⟩)
      rw [hbands] at hmem
      exact hmem
    rw [e, ← StatedSkein.one_def, map_one]
    exact mem_singleton _
  · rintro rfl
    refine ⟨StatedTangle.empty _ _ ℤˣ, ?_, by rw [← StatedSkein.one_def, map_one]⟩
    have h0 : (Prod.fst '' (StatedTangle.empty (𝓡∂ 2)
        ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) ℤˣ).1.1) = ∅ := image_empty _
    have hcomp : ∀ y : EuclideanHalfSpace 2, connectedComponentIn (∅ : Set _) y = ∅ := fun y =>
      connectedComponentIn_eq_empty (notMem_empty y)
    refine ⟨⟨?_, fun y hy => ?_⟩, fun z => ordConnected_empty, fun p hp => hp.elim,
      fun y _ l p hp => hp.elim, fun ψ _ => ⟨1, fun y _ l p hp => hp.elim⟩⟩
    · rw [h0, empty_inter]
      exact ⟨0, 0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
        fun i => i.elim0, fun i => i.elim0, by simp, by simp⟩
    · rw [h0, hcomp] at hy
      exact not_nonempty_empty hy.nonempty

/-- **Müller's basis theorem for the monogon.** -/
theorem mullerBasis_basis_halfPlane :
    LinearIndependent R (fun x : mullerBasis halfPlaneOrientation R r =>
        (x : ReducedStatedSkein halfPlaneOrientation R r)) ∧
      Submodule.span R (mullerBasis halfPlaneOrientation R r) = ⊤ := by
  rw [mullerBasis_halfPlane]
  refine ⟨linearIndependent_iff'.2 fun s g hg i hi => ?_, ?_⟩
  · obtain rfl : s = {i} :=
      Finset.eq_singleton_iff_unique_mem.2 ⟨hi, fun j _ => Subsingleton.elim j i⟩
    rw [Finset.sum_singleton, i.2, ← map_one (ofStatedSkein halfPlaneOrientation R r),
      ← map_smul] at hg
    have h := ofStatedSkein_injective_halfPlane r (hg.trans (map_zero _).symm)
    exact (StatedSkein.existsUnique_smul_one_eq_halfPlane R r 0).unique h (zero_smul R _)
  · rw [eq_top_iff]
    rintro y -
    obtain ⟨x, rfl⟩ := ofStatedSkein_surjective y
    obtain ⟨c, hc, -⟩ := StatedSkein.existsUnique_smul_one_eq_halfPlane R r x
    exact Submodule.mem_span_singleton.2 ⟨c, by rw [← hc, map_smul, map_one]⟩

end ReducedStatedSkein

end Skein
