/-
Relative chains pass to the links of boundary vertices.
-/
import Canon.Lemmas.DefectTQFT.PL.Contraction
import Canon.Lemmas.SimplicialComplex.Pachner.Sphere

/-!
# Relative chains and links

A chain of exchanges and renamings relative to `P` gives one between the links of a vertex in
`P`, so the property of having coneable links at the vertices in `P` passes along such chains.

* `DefectTQFT.RelChain.link`: the chain between the links.
* `DefectTQFT.RelChain.isConeable_link`: coneable links along chains.
-/

open Finset Pachner

namespace DefectTQFT

variable {V : Type*} [DecidableEq V] {P : Finset V} {K L : Set (Finset V)} {u : V}

/-- One step gives none or one step between the links. -/
theorem RelStep.relChain_link (h : RelStep P K L) (hu : u ∈ P) (huK : {u} ∈ K) :
    RelChain P (Pachner.link K {u}) (Pachner.link L {u}) := by
  have huP : ({u} : Finset V) ⊆ P := singleton_subset_iff.2 hu
  obtain ⟨hK, ⟨A, Q, hAQ, hA, hQ, rfl⟩ | ⟨π, hπ, rfl⟩⟩ := h
  · have hAu : ¬A ⊆ {u} := fun hs => hA (hs.trans huP)
    have hQu : ¬Q ⊆ {u} := fun hs => hQ (hs.trans huP)
    have hout : ∀ {S : Finset V}, ¬S ⊆ P → ¬S \ {u} ⊆ P := fun {S} hS hs => hS fun x hx => by
      by_cases hxu : x = u
      · exact hxu ▸ hu
      · exact hs (mem_sdiff.2 ⟨hx, by simpa using hxu⟩)
    by_cases hm : {u} ∪ A ∈ K
    · rw [link_exchange hAQ hK hQu]
      exact RelChain.of_exchange (hK.link huK) (hAQ.link hAu hQu hm hK) (hout hA) (hout hQ)
    · rw [link_exchange_of_not_mem hAQ hK hQu hm]
      exact RelChain.refl _ _
  · have e : Pachner.link (Pachner.rename π K) {u} = Pachner.rename π (Pachner.link K {u}) := by
      rw [← Pachner.link_rename, image_singleton, hπ u hu]
    rw [e]
    exact RelChain.of_rename (hK.link huK) hπ

/-- A chain gives a chain between the links of a vertex in `P`. -/
theorem RelChain.link (h : RelChain P K L) (hu : u ∈ P) (huK : {u} ∈ K) :
    RelChain P (Pachner.link K {u}) (Pachner.link L {u}) := by
  induction h with
  | refl => exact RelChain.refl _ _
  | tail hKM hstep ih =>
    exact ih.trans (hstep.relChain_link hu
      ((RelChain.mem_iff_of_subset hKM (singleton_subset_iff.2 hu)).2 huK))

/-- A complex joined to a coneable one is coneable. -/
theorem IsConeable.of_relChain {D D' : Set (Finset V)} (h : IsConeable P D)
    (h' : RelChain P D D') : IsConeable P D' := by
  obtain ⟨d, hd, hc⟩ := h
  exact ⟨d, hd, h'.boundaryPart_eq.symm ▸ hc.trans h'⟩

/-- Coneable links at the vertices in `P` pass along chains. -/
theorem RelChain.isConeable_link (h : RelChain P K L)
    (hK : ∀ u ∈ P, {u} ∈ K → IsConeable P (Pachner.link K {u})) :
    ∀ u ∈ P, {u} ∈ L → IsConeable P (Pachner.link L {u}) := fun u hu huL =>
  have huK : {u} ∈ K := (h.mem_iff_of_subset (singleton_subset_iff.2 hu)).1 huL
  (hK u hu huK).of_relChain (h.link hu huK)

end DefectTQFT
