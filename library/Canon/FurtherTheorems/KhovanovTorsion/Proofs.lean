/-
Shumakovitch's theorem on 2-torsion for split alternating links: proof.
-/
import Canon.FurtherTheorems.KhovanovTorsion.Proofs.SplitComponents
import Canon.FurtherTheorems.KhovanovTorsion.Statements

/-!
# Proof of the theorem on 2-torsion for split alternating links

The decomposition comes from the pieces of an alternating diagram, and the element of order two
from the theorem for all alternating links.
-/

open scoped Manifold
open StandardForms

namespace FurtherTheorems.KhovanovTorsion

-- The statement is elaborated with this charted space on the model space; imports add another.
attribute [local instance high] chartedSpaceSelf

/-- **Split alternating links have 2-torsion in Khovanov homology, the disjoint unions of unknots
and Hopf chains excepted.**

Route: departs from Shumakovitch, who asserts the corollary for all alternating links from his
theorem on thin links.  The curves of an alternating diagram fall into classes of meeting curves;
each has a connected alternating diagram, so it is not split by its determinant, and these are the
split components (`FurtherTheorems.KhovanovTorsion.exists_isSplitComponent`).  Two splittings into
non-split links have the same classes, so the split components decide whether the link is a
disjoint union of unknots and Hopf chains
(`FurtherTheorems.KhovanovTorsion.isUnknot_or_isHopfChain_of_isSplitComponent`).  The element of order
two is that of the theorem for all alternating links
(`StandardForms.KhovanovTorsion.exists_addOrderOf_eq_two_of_isAlternating_standard_proved`). -/
theorem exists_addOrderOf_eq_two_of_isSplitLink_proved {n : ℕ}
    (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (hS : L.IsSplitLink)
    (hA : L.IsAlternating) :
    (∃ (m : ℕ) (c : Fin n → Fin m), 2 ≤ m ∧ IsSplitAlong L c ∧
      ∀ k, ∃ (r : ℕ) (f : Fin r ↪ Fin n), Set.range f = c ⁻¹' {k} ∧
        IsSplitComponent L f ∧ (L.sublink f).IsAlternating) ∧
    ((¬∃ (m : ℕ) (c : Fin n → Fin m), IsSplitAlong L c ∧
        ∀ k, (∃ i, c ⁻¹' {k} = {i} ∧ (L.component i).IsUnknot) ∨
          ∃ (r : ℕ) (f : Fin r ↪ Fin n), Set.range f = c ⁻¹' {k} ∧ (L.sublink f).IsHopfChain) ↔
      ∃ (r : ℕ) (f : Fin r ↪ Fin n), IsSplitComponent L f ∧
        (∀ i, Set.range f = {i} → ¬(L.component i).IsUnknot) ∧ ¬(L.sublink f).IsHopfChain) ∧
    ((¬∃ (m : ℕ) (c : Fin n → Fin m), IsSplitAlong L c ∧
        ∀ k, (∃ i, c ⁻¹' {k} = {i} ∧ (L.component i).IsUnknot) ∨
          ∃ (r : ℕ) (f : Fin r ↪ Fin n), Set.range f = c ⁻¹' {k} ∧ (L.sublink f).IsHopfChain) →
      ∃ i j : ℤ, ∃ x : L.khovanovCohomology i j, addOrderOf x = 2) := by
  obtain ⟨m, c, hc, h⟩ := exists_isSplitComponent hA
  have hiff : (¬∃ (m : ℕ) (c : Fin n → Fin m), IsSplitAlong L c ∧
        ∀ k, (∃ i, c ⁻¹' {k} = {i} ∧ (L.component i).IsUnknot) ∨
          ∃ (r : ℕ) (f : Fin r ↪ Fin n), Set.range f = c ⁻¹' {k} ∧ (L.sublink f).IsHopfChain) ↔
      ∃ (r : ℕ) (f : Fin r ↪ Fin n), IsSplitComponent L f ∧
        (∀ i, Set.range f = {i} → ¬(L.component i).IsUnknot) ∧ ¬(L.sublink f).IsHopfChain := by
    constructor
    · intro hn
      by_contra hall
      push Not at hall
      refine hn ⟨m, c, hc, fun k => ?_⟩
      obtain ⟨r, f, hf, hfc, -⟩ := h k
      by_cases hU : ∃ i, c ⁻¹' {k} = {i} ∧ (L.component i).IsUnknot
      · exact Or.inl hU
      · exact Or.inr ⟨r, f, hf, hall r f hfc fun i hi hu => hU ⟨i, hf ▸ hi, hu⟩⟩
    · rintro ⟨r, f, hf, hU, hH⟩ ⟨m', c', hc', h'⟩
      rcases isUnknot_or_isHopfChain_of_isSplitComponent hc' (fun i => h' (c' i)) hf with
        ⟨i, hi, hu⟩ | hh
      exacts [hU i hi hu, hH hh]
  refine ⟨⟨m, c, ?_, hc, h⟩, hiff, fun hn => ?_⟩
  · -- a single class would be the whole link
    by_contra hm
    obtain ⟨L', p, r, S, hiso, ⟨i, hi⟩, ⟨j, hj⟩, h₁, h₂⟩ := hS
    have : Subsingleton (Fin m) := Fin.subsingleton_iff_le_one.2 (by omega)
    obtain ⟨s, f, hf, ⟨-, hs, -⟩, -⟩ := h (c i)
    have hall : ∀ y, y ∈ Set.range f := fun y => hf ▸ Subsingleton.elim (c y) (c i)
    obtain ⟨x, rfl⟩ := hall i
    obtain ⟨y, rfl⟩ := hall j
    exact hs ⟨L'.sublink f, p, r, f ⁻¹' S, hiso.sublink f, ⟨x, hi⟩, ⟨y, hj⟩, fun k hk => h₁ _ hk,
      fun k hk => h₂ _ hk⟩
  · obtain ⟨r, f, hf, hU, hH⟩ := hiff.1 hn
    exact (StandardForms.KhovanovTorsion.exists_addOrderOf_eq_two_of_isAlternating_standard_proved
      L hA).2 ⟨hS, r, f, hf, hH, hU⟩

end FurtherTheorems.KhovanovTorsion
