/-
Lemmas only: one line at the top level gives an infinite cyclic top group.
-/
import Canon.Lemmas.Grid.TileSurface.Exists
import Canon.Lemmas.Grid.TileSurface.SupportedHomology
import Canon.Lemmas.Grid.TileSurface.TildeTop

/-!
# An infinite cyclic top group from one diagram

For a diagram of a knot the complex of the decorations in Alexander grading the genus computes the
top group of every diagram, as nothing lies above.  So if, on one diagram, the integral homology at
the top level of that complex is infinite cyclic and the group of the knot at the genus does not
vanish, the top group of every diagram is infinite cyclic
(`FarFloer.Signs.nonempty_top_addEquiv_int_of_topLevel`).
-/

open Finsupp Grid Grid.Diagram
open scoped DirectSum Manifold

namespace FarFloer.Signs

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- From the genus on, the complex of the decorations of any diagram computes the group of every
diagram. -/
theorem nonempty_avoidingHomology_markCells_addEquiv {l : ℕ} (H : Diagram l) (hH : H.Presents K)
    (S₁ : SignAssignment l) {m : ℕ} (G : Diagram m) (hG : G.Presents K) (S : SignAssignment m)
    (i : Fin m) {s : ℤ} (hs : (Knot.genus K : ℤ) ≤ s) (d : ℤ) :
    Nonempty (H.avoidingHomology ℤ S₁.sign H.markCells {x | H.alexander x = fun _ => (s : ℚ)} d ≃+
      G.gridHomology ℤ S.sign {i} d fun _ => (s : ℚ)) := by
  classical
  have hcomp : ∀ {j : ℕ} (D : Diagram j), D.Presents K → ∀ a b, D.comp a = D.comp b :=
    fun D hD a b => by
      have : Subsingleton D.Component :=
        Fintype.card_le_one_iff_subsingleton.1 hD.card_eq.le
      exact Subsingleton.elim _ _
  obtain ⟨start, -⟩ := presents_iff_exists_presentsAt.mp hH
  have hS := S₁.isSignFunction ℤ
  obtain ⟨e₁⟩ := H.nonempty_avoidingHomology_markCells_equiv hS d fun _ => (s : ℚ)
  obtain ⟨e₂⟩ := H.nonempty_gridHomology_univ_equiv_singleton (hcomp H hH) hS (start 0) d s
    fun j hj => by
      by_contra hne
      have := H.le_genus_of_nontrivial K hH S₁ (start 0) (s := s + j)
        ((DirectSum.nontrivial_iff_exists _).2 ⟨d + j, not_subsingleton_iff_nontrivial.1 hne⟩)
      omega
  obtain ⟨e₃⟩ := nonempty_hatHomology_addEquiv_gridHomology_singleton (hcomp H hH) S₁ (start 0) d s
  obtain ⟨e₄⟩ := nonempty_hatHomology_addEquiv_gridHomology_singleton (hcomp G hG) S i d s
  obtain ⟨e₅⟩ := KnotFloer.nonempty_hatHomology_addEquiv_of_presents K H G hH hG S₁ S
    ⟨fun _ => start 0, fun c => by
      obtain ⟨j, rfl⟩ := H.comp_surjective c
      exact hcomp H hH _ _⟩
    ⟨fun _ => i, fun c => by
      obtain ⟨j, rfl⟩ := G.comp_surjective c
      exact hcomp G hG _ _⟩ (d : ℚ) s
  exact ⟨(e₁.trans e₂).toAddEquiv.trans (e₃.symm.trans (e₅.trans e₄))⟩

/-- **One line at the top level gives an infinite cyclic top group.**  If, on one diagram of a
knot, the complex of the decorations has no homology over the integers above the level `a` and its
homology at `a` is infinite cyclic, then in every diagram of the knot with a non-zero group at
the genus this group is infinite cyclic. -/
theorem nonempty_top_addEquiv_int_of_topLevel {l : ℕ} (H : Diagram l) (hH : H.Presents K)
    (S₁ : SignAssignment l) {a : ℤ}
    (habove : ∀ b, a < b → ∀ d, Subsingleton (H.avoidingHomology ℤ S₁.sign H.markCells
      {x | H.alexander x = fun _ => (b : ℚ)} d))
    (htop : Nonempty ((⨁ d, H.avoidingHomology ℤ S₁.sign H.markCells
      {x | H.alexander x = fun _ => (a : ℚ)} d) ≃+ ℤ))
    {m : ℕ} (G : Diagram m) (hG : G.Presents K) (S : SignAssignment m) (i : Fin m)
    (hne : ∃ d, Nontrivial (G.gridHomology ℤ S.sign {i} d
      fun _ => ((Knot.genus K : ℤ) : ℚ))) :
    Nonempty
      ((⨁ d : ℤ, G.gridHomology ℤ S.sign {i} d fun _ => ((Knot.genus K : ℕ) : ℚ)) ≃+ ℤ) := by
  classical
  obtain ⟨e⟩ := htop
  have hga : (Knot.genus K : ℤ) ≤ a := by
    by_contra h
    obtain ⟨d, hd⟩ := hne
    obtain ⟨e'⟩ := nonempty_avoidingHomology_markCells_addEquiv H hH S₁ G hG S i le_rfl d
    exact not_subsingleton_iff_nontrivial.2 e'.toEquiv.nontrivial (habove _ (not_le.1 h) d)
  have key := nonempty_avoidingHomology_markCells_addEquiv H hH S₁ G hG S i hga
  have e' := (DFinsupp.mapRange.addEquiv fun d => (key d).some.symm).trans e
  obtain rfl : a = (Knot.genus K : ℤ) :=
    le_antisymm (G.le_genus_of_nontrivial K hG S i e'.toEquiv.nontrivial) hga
  rw [← Int.cast_natCast (R := ℚ)]
  exact ⟨e'⟩

end FarFloer.Signs
