/-
Triangulations of spaces that look like books, with bare points and bare lines.
-/
import Canon.Lemmas.DefectTQFT.Polyhedral.BarePoints
import Canon.Lemmas.DefectTQFT.Polyhedral.Proofs.Banding
import Canon.Lemmas.DefectTQFT.Polyhedral.Proofs.Books
import Canon.Lemmas.DefectTQFT.Polyhedral.Proofs.Coning

/-!
# Triangulating books with bare strata

A compact filtered space of dimension at most three that looks like a book near each point has a
triangulation with each open simplex in one stratum, which refines a given one of the ends.  Bare
points of surfaces first get segments, and bare lines in dimension three first get bands, so that
every stratum of codimension two bounds one of codimension one.

## Main result

* `Canon.exists_triangulation_of_all_books`
-/

open Set OrientedStratified CutOpen

namespace TriangulationB

variable {X σ τ : Type*} [TopologicalSpace X]

/-- Open simplices in strata lie in the strata of coarser steps. -/
theorem InStrata.of_isPreconnected {T : TriangulationB X} {S : σ → Set X} {S' : τ → Set X}
    (h : T.InStrata S) (hS : ∀ s : Set X, IsPreconnected s → ∀ i, s ⊆ S i → ∃ j, s ⊆ S' j) :
    T.InStrata S' := fun s hs =>
  let ⟨i, hi⟩ := h s hs
  hS _ (T.isPreconnected_openSimplex hs) i hi

end TriangulationB

namespace Canon

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]

/-- **Triangulating books.**  A compact filtered space of dimension at most three that is a book
near each point has a triangulation with open simplices in its strata, that refines a given one of
its ends. -/
theorem exists_triangulation_of_all_books {n : ℕ} (hn : n ≤ 3) {F : ℕ → Set X} (hm : Monotone F)
    (hF : ∀ k, IsClosed (F k)) {E : Set X} (hE : IsClosed E) (h : ∀ x, IsBookAt E F n x)
    (TE : TriangulationB E) (hTE : TE.InStrata fun j => (↑) ⁻¹' disjointed F j) :
    ∃ T : TriangulationB X, T.Refines Subtype.val TE ∧ T.InStrata (disjointed F) := by
  have hs (F : ℕ → Set X) : disjointed F = stratumOf F := funext disjointed_eq_stratumOf
  rcases Nat.lt_or_ge n 2 with hn' | hn'
  · exact exists_triangulation_of_books hn hm hF hE h (fun x i hi => by omega) TE hTE
  rw [hs] at hTE ⊢
  interval_cases n
  · obtain ⟨F', hF', hm', hB, hp, hFE, hF'F⟩ := exists_steps_of_bare_points hF hm h
    have hp' (x : X) : HasPagesAt 2 F' x := by
      intro i hi hx
      obtain rfl : i = 0 := by omega
      have h1 : F' 1 \ F' 0 ⊆ stratumOf F' 1 := fun y hy =>
        ⟨hy.1, fun j hj => Nat.lt_one_iff.1 hj ▸ hy.2⟩
      exact closure_mono h1 (hp hx)
    have hTE' : TE.InStrata fun j => (↑) ⁻¹' disjointed F' j := by
      rw [hs]
      have hmem (i : ℕ) (e : E) : (e : X) ∈ F' i ↔ (e : X) ∈ F i := by
        simpa using congrArg (fun s => (e : X) ∈ s) (hFE i)
      refine fun s hs => (hTE s hs).imp fun j hj e he => ⟨(hmem j e).2 (hj e he).1, fun i hi => ?_⟩
      exact (hmem i e).not.2 ((hj e he).2 i hi)
    obtain ⟨T, hT1, hT2⟩ := exists_triangulation_of_books hn hm' hF' hE hB hp' TE hTE'
    exact ⟨T, hT1, hT2.of_isPreconnected fun s h i hi => hF'F s h i (hs F' ▸ hi)⟩
  · obtain ⟨b, ε, hb, hB, TE', hT, hTE'⟩ := exists_isBanding hE hm hF h TE hTE
    have hK := (isClosed_bareLines h (hF 1)).isCompact
    obtain ⟨T, hT1, hT2⟩ := exists_triangulation_of_books hn (hm.sup monotone_bandSteps)
      (fun k => (hF k).union (hb.isClosed_bandSteps hK k)) hE hB (hb.hasPagesAt hm hK) TE'
      (by rwa [hs])
    exact ⟨T, hT1.trans hT Subtype.val_injective, hT2.of_isPreconnected fun s h' i hi =>
      hb.exists_subset_stratumOf hm hF h hK h' (hs _ ▸ hi)⟩

end Canon
