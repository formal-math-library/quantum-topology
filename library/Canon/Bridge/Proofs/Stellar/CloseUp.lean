/-
Carried complexes with a cone over their boundary.
-/
import Canon.Bridge.Proofs.Stellar.Linked
import Mathlib.Data.Finset.Option

/-!
# Closing up a carried complex

When the boundary of the base is a subcomplex `B`, a carried complex is closed up by a cone over the
members with carriers in `B`.  This is compatible with starring edges and with renaming vertices.

## Main definitions

* `Canon.Stellar.closeUp`: the complex with the cone, whose apex is `none`.

## Main results

* `Canon.Stellar.closeUp_starEdge`, `Canon.Stellar.closeUp_image`.
-/

open Set

namespace Canon.Stellar

variable {U V : Type*} [DecidableEq V] {car : U → Finset V} {B : Set (Finset V)}
  {A : Set (Finset U)}

variable (car B A) in
/-- The family `A` with a cone over those members whose carriers have their union in `B`. -/
def closeUp : Set (Finset (Option U)) :=
  {s | s.eraseNone ∈ A ∧ (none ∈ s → s.eraseNone.biUnion car ∈ B)}

theorem IsComplex.closeUp (hA : IsComplex A) (hB : IsLowerSet B) (h₀ : ∅ ∈ B) :
    IsComplex (closeUp car B A) where
  finite := by
    classical
    refine ((hA.finite.image (Finset.image some)).union
      (hA.finite.image Finset.insertNone)).subset fun s hs => ?_
    by_cases h : none ∈ s
    · exact .inr ⟨_, hs.1, by rw [Finset.insertNone_eraseNone, Finset.insert_eq_of_mem h]⟩
    · exact .inl ⟨_, hs.1, by rw [Finset.image_some_eraseNone, Finset.erase_eq_of_notMem h]⟩
  empty_mem := ⟨by simpa using hA.empty_mem, fun _ => by simpa using h₀⟩
  mono hs hts := ⟨hA.mono hs.1 (Finset.eraseNone.monotone hts), fun h =>
    hB (Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.eraseNone.monotone hts))
      (hs.2 (hts h))⟩

/-- The vertices of the closed complex but the apex. -/
theorem mem_verts_of_some_mem {x : U} (h : some x ∈ verts (closeUp car B A)) : x ∈ verts A :=
  have ⟨_, hs, hx⟩ := h
  ⟨_, hs.1, Finset.mem_eraseNone.2 hx⟩

theorem injOn_map_verts_closeUp {W : Type*} {e : U → W} (he : InjOn e (verts A)) :
    InjOn (Option.map e) (verts (closeUp car B A)) := by
  rintro (_ | x) hx (_ | y) hy hxy
  · rfl
  · simp at hxy
  · simp at hxy
  · exact congrArg some (he (mem_verts_of_some_mem hx) (mem_verts_of_some_mem hy)
      (Option.some_injective _ hxy))

section Image

variable {W : Type*} [DecidableEq W] {e : U → W}

/-- Renaming the vertices of a carried complex renames those of the closed complex.  The complexes
may be carried by two bases. -/
theorem closeUp_image_of_iff {V' : Type*} [DecidableEq V'] {car' : W → Finset V'}
    {B' : Set (Finset V')} (h : ∀ s ∈ A, (s.image e).biUnion car' ∈ B' ↔ s.biUnion car ∈ B) :
    closeUp car' B' (Finset.image e '' A) = Finset.image (Option.map e) '' closeUp car B A := by
  classical
  have h₁ (s : Finset (Option U)) : (s.image (Option.map e)).eraseNone = s.eraseNone.image e := by
    ext x
    simp
  have h₂ (s : Finset (Option U)) : none ∈ s.image (Option.map e) ↔ none ∈ s := by simp
  ext s
  constructor
  · rintro ⟨⟨t, ht, hts⟩, hs⟩
    rw [← hts, h t ht] at hs
    by_cases hn : none ∈ s
    · refine ⟨t.insertNone, ⟨by rwa [Finset.eraseNone_insertNone], fun _ => ?_⟩, ?_⟩
      · rw [Finset.eraseNone_insertNone]
        exact hs hn
      · rw [← Finset.insert_eq_of_mem hn, ← Finset.insertNone_eraseNone, ← hts]
        ext x
        cases x <;> simp
    · refine ⟨t.image some, ⟨by rwa [Finset.eraseNone_image_some], fun h => by simp at h⟩, ?_⟩
      rw [← Finset.erase_eq_of_notMem hn, ← Finset.image_some_eraseNone, ← hts]
      ext x
      simp
  · rintro ⟨t, ⟨ht, hn⟩, rfl⟩
    exact ⟨⟨_, ht, (h₁ t).symm⟩, fun hn' => by rw [h₁, h _ ht]; exact hn ((h₂ t).1 hn')⟩

/-- Renaming the vertices without a change of their carriers. -/
theorem closeUp_image {car' : W → Finset V} (hcar : ∀ x ∈ verts A, car' (e x) = car x) :
    closeUp car' B (Finset.image e '' A) = Finset.image (Option.map e) '' closeUp car B A :=
  closeUp_image_of_iff fun s hs => by
    rw [Finset.image_biUnion, Finset.biUnion_congr rfl fun x hx => hcar x ⟨s, hs, hx⟩]

end Image

variable [DecidableEq U]

/-- Starring an edge of a carried complex stars it in the closed complex. -/
theorem closeUp_starEdge {u v w : U} (hcw : car w = car u ∪ car v) :
    closeUp car B (starEdge u v w A) = starEdge (some u) (some v) (some w) (closeUp car B A) := by
  ext s
  have h₁ : {u, v} ⊆ s.eraseNone ↔ {some u, some v} ⊆ s := by
    simp [Finset.insert_subset_iff]
  by_cases hw : some w ∈ s
  · have h₂ : (s.erase (some w) ∪ {some u, some v}).eraseNone = s.eraseNone.erase w ∪ {u, v} := by
      ext x
      simp
    have h₃ : (s.eraseNone.erase w ∪ {u, v}).biUnion car = s.eraseNone.biUnion car := by
      rw [← Finset.insert_erase (Finset.mem_eraseNone.2 hw), Finset.biUnion_insert, hcw]
      ext x
      simp
    simp only [closeUp, starEdge, mem_ofPred_eq, h₁, Finset.mem_eraseNone, hw, if_true, h₂, h₃]
    simp [and_assoc]
  · simp only [closeUp, starEdge, mem_ofPred_eq, h₁, Finset.mem_eraseNone, hw, if_false, and_assoc]

end Canon.Stellar
