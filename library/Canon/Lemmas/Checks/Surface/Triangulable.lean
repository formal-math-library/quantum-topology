/-
Which surfaces of finite type have an ideal triangulation.
-/
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Surface.SelfFolded
import Canon.Lemmas.Surface.CurveGraph.Uniformization
import Canon.Lemmas.Surface.IdealTriangulationCount

/-!
# Triangulable surfaces

Frohman, Kania-Bartoszyńska and Lê (p. 16) state which surfaces of finite type have an ideal
triangulation: a puncture is needed, and in genus `0` three of them.  They add that a triangulable
surface has a triangulation without folded triangles, and that there are `-3 χ` edges.
`Surface.IdealTriangulation` has these properties.

## Main results

* `Checks.Triangulable.nonempty_idealTriangulation_iff`
* `Checks.Triangulable.exists_unfolded`
-/

open AlgebraicTopology

namespace Checks.Triangulable

open Surface

variable {S : Type*} [TopologicalSpace S] {g p : ℕ}

/-- **The triangulable surfaces of finite type** have a puncture, and in genus `0` at least three of
them. -/
theorem nonempty_idealTriangulation_iff (hS : IsOfType S g 0 p) :
    (∃ F E : Type, Nonempty (IdealTriangulation S F E)) ↔ 0 < p ∧ ¬ (g = 0 ∧ p ≤ 2) := by
  constructor
  · rintro ⟨F, E, ⟨T⟩⟩
    have := T.finite_faces
    obtain ⟨hp, h1, h2⟩ := T.card_data_of_isOfType hS
    have := hS.connectedSpace
    obtain ⟨s⟩ : Nonempty S := inferInstance
    obtain ⟨⟨f, x⟩, -⟩ := Quot.exists_rep (T.toHomeomorph.symm s)
    have : Nonempty F := ⟨f⟩
    have : Nonempty (Quot (CornerGlued T.side)) := ⟨Quot.mk _ (f, 0)⟩
    have hF : 0 < Nat.card F := Nat.card_pos
    have hV : 0 < Nat.card (Quot (CornerGlued T.side)) := Nat.card_pos
    omega
  · rintro ⟨hp, hg⟩
    obtain ⟨E, T, -⟩ := hS.exists_idealTriangulation_glued hp (by omega)
    exact ⟨_, E, ⟨T⟩⟩

/-- **A triangulable surface of finite type has a triangulation without folded triangles, with
`-3 χ` edges.** -/
theorem exists_unfolded (hS : IsOfType S g 0 p)
    (h : ∃ F E : Type, Nonempty (IdealTriangulation S F E)) :
    ∃ (F E : Type) (T : IdealTriangulation S F E), (∀ f, Function.Injective (T.faceMap f)) ∧
      (Nat.card E : ℤ) = -3 * eulerCharacteristic S := by
  obtain ⟨F, E, ⟨T⟩⟩ := h
  obtain ⟨T', hT'⟩ := GarsideBaxter.DonaldsonThomas.exists_injective_side T
    fun T' f k _ ⟨q, hq, huniq⟩ => T'.not_isBoundarySide_of_isOfType hS f (k + 2) fun r hr =>
      (huniq r hr).trans (huniq (f, k + 2) rfl).symm
  refine ⟨F, E, T', fun f => (T'.faceMap_injective_iff f).2 (hT' f), ?_⟩
  have := T'.card_edges_add_six_of_isOfType hS
  rw [hS.eulerCharacteristic_eq_of_punctured]
  omega

end Checks.Triangulable
