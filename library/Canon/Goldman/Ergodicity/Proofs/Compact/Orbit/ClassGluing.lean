/-
A set of classes that is locally null or conull along tuples of values is null or conull.
-/
import Canon.Goldman.Ergodicity.Proofs.Compact.Orbit.CrossGluing
import Canon.Goldman.LiouvilleMeasure
import Canon.Lemmas.Goldman.Symplectic.HomChart

/-!
# Gluing classes over values of tuples

A map `m` on representations, such as the tuple of lifted commutators, need not be defined on
classes.  So representations are measured through their classes, by the pull-back of the measure
as an outer measure, and glued over the values of `m`: where `m` is open with preconnected fibres,
a set of classes that is locally null or conull is null or conull as soon as near each value of a
preconnected set, which contains the values densely, one of the two kinds is absent.

## Main results

* `Goldman.CompactErgodicity.Orbit.null_or_conull_of_tuples`: the gluing.
-/

open MeasureTheory Set Filter
open CharacterVariety (HomConj)
open scoped Topology

noncomputable section

namespace Goldman.CompactErgodicity.Orbit

variable {π : Type*} [Group π] {g : ℕ} {G : Type*} [Group G] [TopologicalSpace G]
  {L : Type*} [TopologicalSpace L] {m : (π →* G) → L}
  {ν : letI := homConjTopology π G; @Measure (HomConj π G) (borel (HomConj π G))}
  {W : Set (π →* G)} {A : Set (HomConj π G)}
  (hW : IsOpen[homTopology π G] W)
  (hpos : letI := homTopology π G
    ∀ N : Set (π →* G), IsOpen N → N ⊆ W → N.Nonempty → ν (HomConj.mk '' N) ≠ 0)

include hW hpos in
/-- **Gluing over values of tuples.**  Let `m` be open on `W` with preconnected fibres there, let
`A` be null or conull near the class of each point of `W`, and let `V` be a preconnected set,
dense among the values, near each point of which one kind is absent.  Then `A` is null or conull
on every set `C` of classes that the classes of `W` fill up to a null set. -/
theorem null_or_conull_of_tuples [IsTopologicalGroup G] [SecondCountableTopology G]
    (e : π ≃* SurfaceGroup g)
    (hopen : letI := homTopology π G; ∀ N, IsOpen N → N ⊆ W → IsOpen (m '' N))
    (hfib : letI := homTopology π G; ∀ M ∈ m '' W, IsPreconnected (W ∩ m ⁻¹' {M}))
    (hloc : letI := homConjTopology π G
      ∀ φ ∈ W, ∃ O, IsOpen O ∧ HomConj.mk φ ∈ O ∧ (ν (O ∩ A) = 0 ∨ ν (O \ A) = 0))
    {V : Set L} (hV : IsPreconnected V) (hVW : V ⊆ closure (m '' W)) (hWV : m '' W ⊆ closure V)
    (hone : ∀ P Q : Set L, IsOpen P → IsOpen Q → P ∪ Q = m '' W →
      ν (HomConj.mk '' (W ∩ m ⁻¹' P) \ A) = 0 → ν (HomConj.mk '' (W ∩ m ⁻¹' Q) ∩ A) = 0 →
      ∀ M ∈ V, ∃ U ∈ 𝓝 M, U ∩ P = ∅ ∨ U ∩ Q = ∅)
    {C : Set (HomConj π G)} (hC : ν (C \ HomConj.mk '' W) = 0) :
    ν (C ∩ A) = 0 ∨ ν (C \ A) = 0 := by
  let _ := homTopology π G
  let _ := homConjTopology π G
  let _ : MeasurableSpace (HomConj π G) := borel _
  have : SecondCountableTopology (π →* G) := (isInducing_genValues e).secondCountableTopology
  let μ : OuterMeasure (π →* G) := OuterMeasure.comap HomConj.mk ν.toOuterMeasure
  obtain ⟨P, Q, hP, hQ, -, hPQ, hPA, hQA⟩ := exists_isOpen_ae_mem_iff_of_crosses (ν := μ)
    (A := HomConj.mk ⁻¹' A) hW hopen (fun S hS hSW hne => hpos S hS hSW hne) hfib fun φ hφ => by
    obtain ⟨O, hO, hφO, h⟩ := hloc φ hφ
    refine ⟨HomConj.mk ⁻¹' O, (hO.preimage continuous_coinduced_rng).mem_nhds hφO, h.imp ?_ ?_⟩ <;>
      intro h0 <;> show ν (HomConj.mk '' _) = 0 <;> refine measure_mono_null ?_ h0 <;>
      rintro _ ⟨ψ, ⟨hψO, hψA⟩, rfl⟩ <;> exact ⟨hψO, hψA⟩
  have hPA' : ν (HomConj.mk '' (W ∩ m ⁻¹' P) \ A) = 0 := by
    simpa [μ, image_sdiff_preimage] using hPA
  have hQA' : ν (HomConj.mk '' (W ∩ m ⁻¹' Q) ∩ A) = 0 := by
    simpa [μ, image_inter_preimage] using hQA
  have hempty : ∀ {S : Set L}, IsOpen S → S ⊆ m '' W → (∀ M ∈ V, M ∉ S) → S = ∅ :=
    fun hS hSW h => eq_empty_of_forall_notMem fun M hM => by
      obtain ⟨M', hM', hM'V⟩ := mem_closure_iff.1 (hWV (hSW hM)) _ hS hM
      exact h M' hM'V hM'
  rcases subset_or_subset_of_locally_one_kind hV (hPQ.symm ▸ hVW)
      (hone P Q hP hQ hPQ hPA' hQA') with h | h
  · have hP0 : P = ∅ := hempty hP (hPQ ▸ subset_union_left) h
    refine Or.inl (measure_mono_null ?_ (measure_union_null hC hQA'))
    rintro y ⟨hyC, hyA⟩
    by_cases hy : y ∈ HomConj.mk '' W
    · obtain ⟨ψ, hψ, rfl⟩ := hy
      refine Or.inr ⟨⟨ψ, ⟨hψ, ?_⟩, rfl⟩, hyA⟩
      simpa [hP0] using hPQ.symm.subset (mem_image_of_mem m hψ)
    · exact Or.inl ⟨hyC, hy⟩
  · have hQ0 : Q = ∅ := hempty hQ (hPQ ▸ subset_union_right) h
    refine Or.inr (measure_mono_null ?_ (measure_union_null hC hPA'))
    rintro y ⟨hyC, hyA⟩
    by_cases hy : y ∈ HomConj.mk '' W
    · obtain ⟨ψ, hψ, rfl⟩ := hy
      refine Or.inr ⟨⟨ψ, ⟨hψ, ?_⟩, rfl⟩, hyA⟩
      simpa [hQ0] using hPQ.symm.subset (mem_image_of_mem m hψ)
    · exact Or.inl ⟨hyC, hy⟩

end Goldman.CompactErgodicity.Orbit
