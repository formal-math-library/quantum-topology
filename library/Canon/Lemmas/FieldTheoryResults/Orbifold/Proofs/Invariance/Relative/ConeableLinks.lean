/-
Coneable links along a common subdivision.
-/
import Canon.Lemmas.DefectTQFT.PL.LinkChains
import Canon.Lemmas.DefectTQFT.PL.RelativeChains

/-!
# Coneable links along a common subdivision

If two complexes with one boundary have a common subdivision relative to it and the links at the
boundary vertices of one are coneable, so are those of the other: by induction on the number of
vertices the links are joined relative to the boundary.

## Main results

* `FieldTheoryResults.Orbifold.isConeable_link_of_haveCommonSubdivision`: the transfer.
-/

open Finset Pachner DefectTQFT

namespace FieldTheoryResults.Orbifold

variable {V : Type*} [DecidableEq V] [Infinite V] {P : Finset V} {K K' : Set (Finset V)}

/-- **Coneable links pass along common subdivisions.**  The links at the boundary vertices of a
complex are coneable if those of one with the same boundary and a common subdivision are. -/
theorem isConeable_link_of_haveCommonSubdivision (h : HaveCommonSubdivision P K K')
    (hK : IsFiniteComplex K) (hK' : IsFiniteComplex K')
    (hB : boundaryPart P K = boundaryPart P K')
    (hlink' : ∀ u ∈ P, {u} ∈ K' → IsConeable P (Pachner.link K' {u})) :
    ∀ u ∈ P, {u} ∈ K → IsConeable P (Pachner.link K {u}) := by
  obtain ⟨n, hn⟩ : ∃ n, (vertexSet K).ncard = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing K K' with
  | _ n ih =>
  subst hn
  intro u hu huK
  have huP : {u} ⊆ P := singleton_subset_iff.2 hu
  have huK' : {u} ∈ K' :=
    ((Set.ext_iff.1 hB {u}).1 ⟨huK, huP⟩).1
  have hlk : HaveCommonSubdivision P (Pachner.link K {u}) (Pachner.link K' {u}) :=
    h.link hK hK' huK huP
  have hBlk : boundaryPart P (Pachner.link K {u}) = boundaryPart P (Pachner.link K' {u}) := by
    ext t
    simp only [mem_boundaryPart, Pachner.mem_link]
    refine ⟨fun ⟨⟨hd, hm⟩, ht⟩ => ⟨⟨hd, ?_⟩, ht⟩, fun ⟨⟨hd, hm⟩, ht⟩ => ⟨⟨hd, ?_⟩, ht⟩⟩
    · exact ((Set.ext_iff.1 hB _).1 ⟨hm, union_subset huP ht⟩).1
    · exact ((Set.ext_iff.1 hB _).2 ⟨hm, union_subset huP ht⟩).1
  -- a coneable link has coneable links
  have hlink₂ : ∀ w ∈ P, {w} ∈ Pachner.link K' {u} →
      IsConeable P (Pachner.link (Pachner.link K' {u}) {w}) := by
    obtain ⟨d, hd, hc⟩ := hlink' u hu huK'
    exact hc.isConeable_link fun w hw _ => isConeable_link_coneOn (fun t ht => ht.2) hd hw
  have hlt : (vertexSet (Pachner.link K {u})).ncard < (vertexSet K).ncard := by
    refine Set.ncard_lt_ncard
      ⟨fun x hx => hK.mem_of_subset hx.2 subset_union_right, fun hs => ?_⟩ hK.finite_vertexSet
    exact disjoint_singleton_left.1 (hs huK).1 (mem_singleton_self u)
  have hlink₁ := ih _ hlt hlk (hK.link huK) (hK'.link huK') hBlk hlink₂ rfl
  exact IsConeable.of_relChain (hlink' u hu huK')
    (hlk.relChain_of_isConeable (hK.link huK) (hK'.link huK') hBlk hlink₁ hlink₂).symm

end FieldTheoryResults.Orbifold
