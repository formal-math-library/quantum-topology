/-
The relations of the Ptolemy groupoid in terms of the triangles of the surface.
-/
import Canon.Lemmas.FareySet.CommonFaces
import Canon.QuantumTeichmuller.PtolemyGroupoid

/-!
# The relations of the Ptolemy groupoid

Two flips commute in the Ptolemy groupoid by a defining relation exactly if their edges are in no
common triangle, and five flips are a transposition by a defining relation exactly if the edges are
the diagonals of a pentagon made of three triangles.

## Main result

* `FareySet.exists_surface_ptolemyRel_iff`
-/

open CategoryTheory

namespace FareySet

open IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*}

/-- The labels of the flips of a composite, the last one first, and `none` for a relabelling. -/
private def flipLabels {T : IdealTriangulation G p cusp ι} :
    {T' : IdealTriangulation G p cusp ι} → Quiver.Path T T' → List (Option ι)
  | _, .nil => []
  | _, .cons c e => Sum.elim (fun k => some k.1) (fun _ => none) e :: flipLabels c

variable [DecidableEq ι]

/-- The condition on the edges of a relation between two pairs of flips. -/
private theorem cornerCount_eq_zero_of_ptolemyRel {T T' : IdealTriangulation G p cusp ι}
    {a b : (Paths.of _).obj T ⟶ (Paths.of _).obj T'} (h : PtolemyRel a b) {k l : ι}
    (ha : flipLabels a = [some l, some k]) (hb : flipLabels b ≠ []) :
    T.cornerCount k l = 0 ∧ T.cornerCount l k = 0 := by
  cases h with
  | flip_flip => exact absurd rfl hb
  | flip_comm k' l' hkl hc hc' =>
    cases show [some l', some k'] = [some l, some k] from ha
    exact ⟨hc, hc'⟩
  | pentagon => exact absurd (show 5 = 2 from congrArg List.length ha) (by decide)
  | relabel_flip σ k' => cases show [none, some k'] = [some l, some k] from ha
  | relabel_comp => cases show [none, none] = [some l, some k] from ha
  | relabel_one => cases show [none] = [some l, some k] from ha

/-- The condition on the edges of a relation of five flips. -/
private theorem cornerCount_add_eq_one_of_ptolemyRel {T T' : IdealTriangulation G p cusp ι}
    {a b : (Paths.of _).obj T ⟶ (Paths.of _).obj T'} (h : PtolemyRel a b) {i j : ι}
    (ha : flipLabels a = [some i, some j, some i, some j, some i]) :
    ¬ T.IsFoldedEdge i ∧ ¬ T.IsFoldedEdge j ∧ T.cornerCount i j + T.cornerCount j i = 1 := by
  cases h with
  | pentagon i' j' hij hi hj hc =>
    cases show [some i', some j', some i', some j', some i'] = _ from ha
    exact ⟨hi, hj, hc⟩
  | flip_flip => exact absurd (show 2 = 5 from congrArg List.length ha) (by decide)
  | flip_comm => exact absurd (show 2 = 5 from congrArg List.length ha) (by decide)
  | relabel_flip => exact absurd (show 2 = 5 from congrArg List.length ha) (by decide)
  | relabel_comp => exact absurd (show 2 = 5 from congrArg List.length ha) (by decide)
  | relabel_one => exact absurd (show 1 = 5 from congrArg List.length ha) (by decide)

/-- **The relations of the Ptolemy groupoid on the surface.**  Every labelled ideal triangulation
`T` is the lift of an ideal triangulation `mu` of the surface such that

* two flips at `k` and `l` commute by a defining relation exactly if no triangle of the surface has
  both edges as sides;
* five flips at `i` and `j`, edges off the boundary, are the transposition of these labels by a
  defining relation exactly if the edges are the diagonals of a pentagon of three different
  triangles. -/
theorem exists_surface_ptolemyRel_iff (T : IdealTriangulation G p cusp ι) :
    ∃ (n : ℕ) (mu : Surface.IdealTriangulation S (Fin n) ι), T.IsGeometricLift mu ∧
      (∀ (k l : ι) (T₁ T₂ T₃ : IdealTriangulation G p cusp ι) (h₁ : T.IsFlip T₁ k)
        (h₁₃ : T₁.IsFlip T₃ l) (h₂ : T.IsFlip T₂ l) (h₂₃ : T₂.IsFlip T₃ k), k ≠ l →
        (PtolemyRel (flipPath k h₁ ≫ flipPath l h₁₃) (flipPath l h₂ ≫ flipPath k h₂₃) ↔
          ¬ ∃ f, (∃ s, mu.side f s = k) ∧ ∃ s, mu.side f s = l)) ∧
      ∀ (i j : ι) (T₁ T₂ T₃ T₄ : IdealTriangulation G p cusp ι) (h₁ : T.IsFlip T₁ i)
        (h₂ : T₁.IsFlip T₂ j) (h₃ : T₂.IsFlip T₃ i) (h₄ : T₃.IsFlip T₄ j)
        (h₅ : T₄.IsFlip (T.reindex (Equiv.swap i j).symm) i), i ≠ j → ¬ mu.IsBoundaryEdge i →
        ¬ mu.IsBoundaryEdge j →
        (PtolemyRel
          (flipPath i h₁ ≫ flipPath j h₂ ≫ flipPath i h₃ ≫ flipPath j h₄ ≫ flipPath i h₅)
          (relabelPath (Equiv.swap i j) rfl) ↔
          ∃ f₁ f₂ f₃, f₁ ≠ f₂ ∧ f₂ ≠ f₃ ∧ f₁ ≠ f₃ ∧
            ((∃ s, mu.side f₁ s = i) ∧ ∃ s, mu.side f₂ s = i) ∧
            (∃ s, mu.side f₂ s = j) ∧ ∃ s, mu.side f₃ s = j) := by
  obtain ⟨n, mu, hL, h⟩ := T.exists_surface_common_faces
  refine ⟨n, mu, hL, fun k l T₁ T₂ T₃ h₁ h₁₃ h₂ h₂₃ hkl => ?_,
    fun i j T₁ T₂ T₃ T₄ h₁ h₂ h₃ h₄ h₅ hij hi hj => ?_⟩
  · rw [← (h k l hkl).1]
    exact ⟨fun hr => cornerCount_eq_zero_of_ptolemyRel hr rfl (List.cons_ne_nil _ _),
      fun hc => .flip_comm k l hkl hc.1 hc.2 h₁ h₁₃ h₂ h₂₃⟩
  · rw [← (h i j hij).2 hi hj]
    exact ⟨fun hr => cornerCount_add_eq_one_of_ptolemyRel hr rfl,
      fun hc => .pentagon i j hij hc.1 hc.2.1 hc.2.2 h₁ h₂ h₃ h₄ h₅⟩

end FareySet
