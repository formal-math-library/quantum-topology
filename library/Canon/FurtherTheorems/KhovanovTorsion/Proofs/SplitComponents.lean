/-
The split components of alternating links.
-/
import Canon.Bridge.Proofs.Knot.Menasco.AlternatingColourings
import Canon.Lemmas.Knot.EquivalentColourings
import Canon.Lemmas.Knot.Menasco.SplitColourings
import Canon.Lemmas.Knot.Split
import Canon.StandardForms.KhovanovTorsion.Proofs
import Canon.StandardForms.SplitComponent

/-!
# Split components of alternating links

An alternating link is the disjoint union of split components that are alternating: these are the
sublinks with connected alternating diagrams.  A disjoint union of unknots and Hopf chains has no
other split components.

* `FurtherTheorems.KhovanovTorsion.exists_isSplitComponent`: the decomposition;
* `FurtherTheorems.KhovanovTorsion.isUnknot_or_isHopfChain_of_isSplitComponent`: the split components
  of a disjoint union of unknots and Hopf chains.
-/

open scoped Manifold
open Set Diagram StandardForms StandardForms.KhovanovTorsion

namespace FurtherTheorems.KhovanovTorsion

-- The statements are elaborated with this charted space on the model space; imports add another.
attribute [local instance high] chartedSpaceSelf

variable {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- A link with a connected alternating diagram is not split: modulo some prime the diagram has
only the constant Fox colourings, and a split link has more. -/
theorem not_isSplitLink_of_isConnected {P : PD} {o : P.Orientation} (hP : P.IsDiagramOf o L)
    (hc : P.IsConnected) (ha : P.IsAlternating) : ¬L.IsSplitLink := by
  intro hs
  obtain ⟨Q, oQ, hQ, hcol⟩ := hs.exists_sq_le_numFoxColourings
  obtain ⟨p, hp, hPp⟩ := Knot.exists_prime_numFoxColourings_eq_of_isAlternating
    (two_pos.trans_le hs.two_le) hP ha hc
  have h := hcol p hp.ne_zero
  rw [← (Knot.Link.Equivalent.refl L).numFoxColourings_eq hP hQ p, hPp] at h
  nlinarith [hp.two_le]

/-- Being split along a map depends only on its classes. -/
theorem isSplitAlong_of_iff {ι κ : Type*} {c : Fin n → ι} {c' : Fin n → κ}
    (hc : IsSplitAlong L c) (h : ∀ i j, c' i = c' j ↔ c i = c j) : IsSplitAlong L c' := by
  classical
  obtain ⟨L', p, r, hiso, hdisj, hball⟩ := hc
  have hex : ∀ i, c (show ∃ j, c' j = c' i from ⟨i, rfl⟩).choose = c i := fun i =>
    (h _ _).1 (show ∃ j, c' j = c' i from ⟨i, rfl⟩).choose_spec
  refine ⟨L', fun b => if hb : ∃ j, c' j = b then p (c hb.choose) else 0,
    fun b => if hb : ∃ j, c' j = b then r (c hb.choose) else 0, hiso, ?_, fun i t => ?_⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
    simp only [dif_pos (show ∃ k, c' k = c' i from ⟨i, rfl⟩),
      dif_pos (show ∃ k, c' k = c' j from ⟨j, rfl⟩), hex]
    exact hdisj ⟨i, rfl⟩ ⟨j, rfl⟩ fun e => hij ((h i j).2 e)
  · simp only [dif_pos (show ∃ k, c' k = c' i from ⟨i, rfl⟩), hex]
    exact hball i t

/-- **Pieces of alternating links.**  An alternating link is the disjoint union of split
components, each of them alternating. -/
theorem exists_isSplitComponent (hA : L.IsAlternating) :
    ∃ (m : ℕ) (c : Fin n → Fin m), IsSplitAlong L c ∧
      ∀ k, ∃ (r : ℕ) (f : Fin r ↪ Fin n), range f = c ⁻¹' {k} ∧
        IsSplitComponent L f ∧ (L.sublink f).IsAlternating := by
  classical
  obtain ⟨P, o, hP, ha⟩ := hA
  obtain ⟨c, hc, h⟩ := exists_connected_pieces hP ha
  let e := Fintype.equivFin (range c)
  have he : ∀ i k, e ⟨c i, i, rfl⟩ = k ↔ c i = e.symm k := fun i k => by
    rw [← Equiv.eq_symm_apply, Subtype.ext_iff]
  refine ⟨_, fun i => e ⟨c i, i, rfl⟩, isSplitAlong_of_iff hc fun i j => by
    rw [he, Equiv.symm_apply_apply], fun k => ?_⟩
  obtain ⟨m, f, Q, oQ, hf, hQ, hQc, hQa, -⟩ := h _ (e.symm k).2
  obtain ⟨i, hi⟩ := (e.symm k).2
  obtain ⟨x, -⟩ : i ∈ range f := hf ▸ hi
  exact ⟨m, f, hf.trans (ext fun i => (he i k).symm), ⟨x.pos,
    not_isSplitLink_of_isConnected hQ hQc hQa, c, _, hc, hf⟩, Q, oQ, hQ, hQa⟩

/-- A split component of a disjoint union of unknots and Hopf chains is an unknot or a Hopf
chain. -/
theorem isUnknot_or_isHopfChain_of_isSplitComponent {ι : Type*} {c : Fin n → ι}
    (hc : IsSplitAlong L c)
    (h : ∀ i, (∃ j, c ⁻¹' {c i} = {j} ∧ (L.component j).IsUnknot) ∨
      ∃ (r : ℕ) (f : Fin r ↪ Fin n), range f = c ⁻¹' {c i} ∧ (L.sublink f).IsHopfChain)
    {m : ℕ} {f : Fin m ↪ Fin n} (hf : IsSplitComponent L f) :
    (∃ i, range f = {i} ∧ (L.component i).IsUnknot) ∨ (L.sublink f).IsHopfChain := by
  obtain ⟨hm, hs, c', a, hc', ha⟩ := hf
  let x₀ : Fin m := ⟨0, hm⟩
  have hsub : range f ⊆ c ⁻¹' {c (f x₀)} := by
    rintro _ ⟨x, rfl⟩
    exact eq_colour_of_not_isSplitLink hc hs x x₀
  rcases h (f x₀) with ⟨i, hi, hU⟩ | ⟨r, g, hg, hH⟩
  · rw [hi] at hsub
    exact Or.inl ⟨i, Subset.antisymm hsub (singleton_subset_iff.2 ⟨x₀, hsub ⟨x₀, rfl⟩⟩), hU⟩
  · refine Or.inr (isHopfChain_sublink_of_range_eq (Subset.antisymm (hg ▸ hsub) ?_) hH)
    rintro _ ⟨y, rfl⟩
    obtain ⟨y₀, hy₀⟩ : f x₀ ∈ range g := hg ▸ rfl
    rw [ha, mem_preimage, eq_colour_of_isHopfChain hc' hH y y₀, hy₀, ← mem_preimage, ← ha]
    exact ⟨x₀, rfl⟩

end FurtherTheorems.KhovanovTorsion
