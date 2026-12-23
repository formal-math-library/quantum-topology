/-
Compactness of the total space of a locally trivial map with compact fibres over a compact base.
-/
import Canon.Lemmas.Surface.DiscType
import Canon.Lemmas.Surface.TypeCompact
import Canon.Surface.ChiMinus
import Mathlib.Topology.FiberBundle.Trivialization

/-!
# Compact fibres over a compact base

The total space of a locally trivial map is compact as soon as the base and the fibres are.  The
fibres considered for maps of 3-manifolds to the circle are compact surfaces
(`Surface.HasChiMinus`), which are compact spaces.

## Main results

* `Surface.hasChiMinus_zero_of_isEmpty`, `Surface.IsOfType.hasChiMinus`: the empty space and
  the connected surfaces of finite type have a complexity `χ₋`.
* `Surface.HasChiMinus.compactSpace`: a space with a complexity `χ₋` is compact.
* `Bundle.Trivialization.isCompact_preimage`: over a compact subset of the base set of a local
  trivialisation with compact fibre, the total space is compact.
* `Bundle.Trivialization.compactSpace_of_forall_exists_mem_baseSet`: a locally trivial map with
  compact fibres over a compact, locally compact base has a compact total space.
-/

open Set Bundle

namespace Surface

/-- The empty space is a compact surface, without pieces, of complexity `0`. -/
theorem hasChiMinus_zero_of_isEmpty (S : Type*) [TopologicalSpace S] [IsEmpty S] :
    HasChiMinus S 0 := by
  refine ⟨0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0,
    fun i => i.elim0, ?_, fun j => j.elim0, ?_⟩
  · exact Set.ext fun x => isEmptyElim x
  · simp

/-- A connected surface of genus `g` with `n` boundary circles is a compact surface with one
piece, of complexity `max (2 g + n - 2) 0`. -/
theorem IsOfType.hasChiMinus {S : Type*} [TopologicalSpace S] {g n : ℕ}
    (h : IsOfType S g n 0) : HasChiMinus S (chiMinusOfType g n) := by
  refine ⟨1, fun _ => Set.univ, fun _ => g, fun _ => n, fun _ => isOpen_univ, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    exact absurd (Subsingleton.elim i j) hij
  · exact Set.iUnion_const _
  · intro j
    exact h.of_homeomorph (Homeomorph.Set.univ S).symm
  · simp

/-- A compact orientable surface in the sense of `Surface.HasChiMinus`, a finite union of pieces
of finite type without punctures, is a compact space. -/
theorem HasChiMinus.compactSpace {S : Type*} [TopologicalSpace S] {c : ℕ}
    (h : HasChiMinus S c) : CompactSpace S := by
  obtain ⟨k, C, g, n, -, -, hcover, htype, -⟩ := h
  refine ⟨?_⟩
  rw [← hcover]
  exact isCompact_iUnion fun j =>
    isCompact_iff_compactSpace.2 (htype j).compactSpace

end Surface

namespace Bundle.Trivialization

variable {B F Z : Type*} [TopologicalSpace B] [TopologicalSpace F] [TopologicalSpace Z]
  {proj : Z → B}

/-- Over a compact subset of the base set of a local trivialisation with compact fibre, the
total space is compact: it is the image of the product of the subset and the fibre. -/
theorem isCompact_preimage [CompactSpace F] (e : Trivialization F proj) {K : Set B}
    (hK : IsCompact K) (hKe : K ⊆ e.baseSet) : IsCompact (proj ⁻¹' K) := by
  have himage : proj ⁻¹' K = e.toOpenPartialHomeomorph.symm '' (K ×ˢ (univ : Set F)) := by
    ext x
    constructor
    · intro hx
      have hxs : x ∈ e.source := e.mem_source.2 (hKe hx)
      refine ⟨e x, ⟨?_, mem_univ _⟩, e.toOpenPartialHomeomorph.left_inv hxs⟩
      rw [e.coe_fst hxs]
      exact hx
    · rintro ⟨p, ⟨hp, -⟩, rfl⟩
      have hpt : p ∈ e.target := e.mem_target.2 (hKe hp)
      rw [mem_preimage, e.proj_symm_apply hpt]
      exact hp
  rw [himage]
  refine (hK.prod isCompact_univ).image_of_continuousOn
    (e.toOpenPartialHomeomorph.symm.continuousOn.mono fun p hp => ?_)
  exact e.mem_target.2 (hKe hp.1)

/-- A locally trivial map with compact fibres over a compact, locally compact base has a compact
total space. -/
theorem compactSpace_of_forall_exists_mem_baseSet [CompactSpace B] [LocallyCompactSpace B]
    (h : ∀ b : B, ∃ e : Trivialization (proj ⁻¹' {b}) proj, b ∈ e.baseSet)
    (hc : ∀ b : B, CompactSpace (proj ⁻¹' {b})) : CompactSpace Z := by
  choose e he using h
  have hK : ∀ b : B, ∃ K : Set B, IsCompact K ∧ b ∈ interior K ∧ K ⊆ (e b).baseSet := fun b =>
    exists_compact_subset (e b).open_baseSet (he b)
  choose K hKc hKb hKe using hK
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover (fun b => interior (K b))
    fun b _ => isOpen_interior.mem_nhds (hKb b)
  refine ⟨?_⟩
  have hcover : (univ : Set Z) = ⋃ b ∈ t, proj ⁻¹' K b := by
    refine (eq_univ_of_forall fun x => ?_).symm
    obtain ⟨b, hb, hx⟩ := mem_iUnion₂.1 (ht (mem_univ (proj x)))
    exact mem_iUnion₂.2 ⟨b, hb, (interior_subset hx : proj x ∈ K b)⟩
  rw [hcover]
  exact t.isCompact_biUnion fun b _ =>
    have := hc b
    (e b).isCompact_preimage (hKc b) (hKe b)

end Bundle.Trivialization
