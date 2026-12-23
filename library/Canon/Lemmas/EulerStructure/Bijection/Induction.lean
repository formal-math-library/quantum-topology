/-
Nonvanishing regular vector fields whose trace bounds are homologous.
-/
import Canon.Lemmas.EulerStructure.Bijection.BallChange
import Canon.Lemmas.EulerStructure.Bijection.Between
import Canon.Lemmas.EulerStructure.Bijection.MayerVietoris
import Canon.Lemmas.EulerStructure.Bijection.Realise

/-!
# Linked vector fields are homologous

Two regular vector fields without zeros which agree off a compact part of finitely many chart balls
are homologous when the trace between them bounds in the union of the balls.  One ball after the
other is taken off by the Mayer–Vietoris argument: between the two fields there is a third one
without zeros, which agrees with the first one off the ball and with the second one off the union of
the others, and whose trace to the second one bounds there.

## Main results

* `VectorFieldTrace.homologous_of_linked`
-/

universe u

open Set Filter Bundle AlgebraicTopology SmoothEulerStructure Module
open scoped Manifold Topology ContDiff

noncomputable section

namespace VectorFieldTrace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [IsManifold I ∞ M]
  {w₀ u u' : ∀ x : M, TangentSpace I x} {C : Set M}

/-- A regular field without zeros which points outwards along the boundary, as the given field does
there, is a relative field. -/
theorem isRelativeVectorField_of_mem_regularOff (hCi : C ⊆ I.interior M)
    (hw₀ : ∀ x ∈ I.boundary M, IsOutward I x (w₀ x)) (hu : u ∈ regularOff w₀ C)
    (h0 : ∀ x, u x ≠ 0) : IsRelativeVectorField I u := by
  refine ⟨hu.1.contMDiff.continuous, h0, fun x hx => ?_⟩
  rw [hu.2 x fun h => (I.isBoundaryPoint_iff_not_isInteriorPoint x).1 hx (hCi h)]
  exact hw₀ x hx

variable [FiniteDimensional ℝ E] [CompactSpace M] [T2Space M]

/-- **Linked fields are homologous.**  Two regular fields without zeros which agree off a compact
part of the union of finitely many chart balls are homologous when they are linked by the boundaries
in this union. -/
theorem homologous_of_linked (hE : 1 < finrank ℝ E) (hC : IsCompact C) (hCi : C ⊆ I.interior M)
    (hw₀ : ∀ x ∈ I.boundary M, IsOutward I x (w₀ x)) {ι : Type*} (s : Finset ι) {V : ι → Set M}
    (hV : ∀ i ∈ s, IsChartBall I (V i)) (hVC : ∀ i ∈ s, V i ⊆ C) (hu : u ∈ regularOff w₀ C)
    (hu' : u' ∈ regularOff w₀ C) (h0 : ∀ x, u x ≠ 0) (h0' : ∀ x, u' x ≠ 0) {K : Set M}
    (hK : IsCompact K) (hKV : K ⊆ ⋃ i ∈ s, V i) (h : ∀ x ∉ K, u x = u' x)
    (hL : Linked w₀ C (carriedBoundaries (⋃ i ∈ s, V i)) u u') : Homologous I u u' := by
  classical
  have hrel : ∀ {v : ∀ x : M, TangentSpace I x}, v ∈ regularOff w₀ C → (∀ x, v x ≠ 0) →
      IsRelativeVectorField I v := fun hv hv0 =>
    isRelativeVectorField_of_mem_regularOff hCi hw₀ hv hv0
  induction s using Finset.induction_on generalizing u u' K with
  | empty =>
    obtain rfl : u = u' := funext fun x => h x fun hx => by simpa using hKV hx
    exact .of_isRelativeVectorField (hrel hu h0)
  | insert i s hi ih =>
    set A : Set M := ⋃ j ∈ s, V j with hA
    have hAo : IsOpen A := isOpen_biUnion fun j hj => (hV j (Finset.mem_insert_of_mem hj)).isOpen
    have hVi := hV i (Finset.mem_insert_self i s)
    have hVAC : V i ∪ A ⊆ C := union_subset (hVC i (Finset.mem_insert_self i s))
      (iUnion₂_subset fun j hj => hVC j (Finset.mem_insert_of_mem hj))
    rw [Finset.set_biUnion_insert] at hKV hL
    -- a regular field between the two, and its traces
    obtain ⟨g, hg, K₁, hK₁V, K₂, hK₂A, hK₁, hK₂, hug, hgu'⟩ :=
      exists_regularOff_between hCi hu hu' h0 h0' hK hVi.isOpen hAo hKV hVAC h
    obtain ⟨a, ha, ha'⟩ := exists_hasTrace hCi hu hg hK₁ hVi.isOpen hK₁V
      (subset_union_left.trans hVAC) hug
    obtain ⟨b, hb, hb'⟩ := exists_hasTrace hCi hg hu' hK₂ hAo hK₂A
      (subset_union_right.trans hVAC) hgu'
    have hab : a + b ∈ carriedBoundaries (V i ∪ A) := by
      have := ((ha'.mono (carriedBoundaries_mono subset_union_left) subset_rfl).trans
        (hb'.mono (carriedBoundaries_mono subset_union_right) subset_rfl)).sub_mem hC hCi
          (linked_iff_hasTrace.1 hL)
      rwa [sub_zero] at this
    obtain ⟨t, ht, hat, hbt⟩ := exists_mem_carriedChains_inter hVi.isOpen hAo ha hb hab
    -- the zeros are removed
    obtain ⟨v, hv, hv0, ⟨K₃, hK₃VA, hK₃, hvg⟩, hvt⟩ := exists_regularOff_hasTrace hE hC hCi hg
      (hVi.isOpen.inter hAo) ((inter_subset_left.trans subset_union_left).trans hVAC) ht (by
        have h1 := d_eq_zero_of_mem_carriedBoundaries hat
        have h2 := ha'.d_eq hC hCi
        have h3 : zeroChain I u = 0 := by
          rw [zeroChain, finsum_eq_zero_of_forall_eq_zero fun x => by
            rw [index_eq_zero (h0 x), zero_zsmul]]
        rw [map_sub, sub_eq_zero] at h1
        rw [← h1, h2, h3, sub_zero])
    refine (hVi.homologous (hrel hu h0) (hrel hv hv0) (K := K₁ ∪ K₃)
      (union_subset hK₁V (hK₃VA.trans inter_subset_left)) (hK₁.union hK₃) fun x hx =>
        (hug x fun h => hx (.inl h)).trans (hvg x fun h => hx (.inr h)).symm).trans
      (ih (fun j hj => hV j (Finset.mem_insert_of_mem hj))
        (fun j hj => hVC j (Finset.mem_insert_of_mem hj)) hv hu' hv0 h0' (K := K₃ ∪ K₂)
        (hK₃.union hK₂) (union_subset (hK₃VA.trans inter_subset_right) hK₂A)
        (fun x hx => (hvg x fun h => hx (.inl h)).trans (hgu' x fun h => hx (.inr h))) ?_)
    refine linked_iff_hasTrace.2 (((hvt.mono (carriedBoundaries_mono inter_subset_right)
      subset_rfl).trans hb').congr ?_)
    rwa [sub_zero, add_comm]

end VectorFieldTrace
