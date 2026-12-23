/-
Diagrams without struts span the parts of their space.
-/
import Canon.FiniteTypeFoundations.JacobiCategory.Strutless

/-!
# The parts of the space of diagrams without struts

A diagram with `i` trivalent vertices and no struts has at most `3 * i` legs. So the part of
internal degree `i` has terms in finitely many degrees only, and is spanned by its diagrams.

## Main results

* `FiniteTypeFoundations.JacobiSeries.strutlessPart_eq_span`
-/

noncomputable section

namespace FiniteTypeFoundations.JacobiSeries

open Jacobi DiagramSpace

universe u

variable (k : Type u) [CommRing k] (C : Type) (i : ℕ)

/-- The series of a diagram lies in one degree. -/
theorem ofDiagram_eq_ofHomogeneous {k : Type u} [CommRing k] {C V L : Type} [Fintype V] [Fintype L]
    {d : ℕ} (G : Diagram V L) (col : L → C) (hd : 2 * d = Fintype.card V + Fintype.card L)
    (h : of k G col ∈ degreePart k C d) :
    ofDiagram k G col = GradedCompletion.ofHomogeneous (degreePart k C) d ⟨of k G col, h⟩ := by
  obtain rfl : (Fintype.card V + Fintype.card L) / 2 = d := by omega
  rfl

/-- **The diagrams with `i` trivalent vertices and without struts span their space.** -/
theorem strutlessPart_eq_span : strutlessPart k C i =
    Submodule.span k {x | ∃ (l : ℕ) (D : Diagram (Fin i) (Fin l)) (col : Fin l → C),
      IsSubstantial Set.univ D col ∧ x = ofDiagram k D col} := by
  classical
  set W := Submodule.span k {x | ∃ (l : ℕ) (D : Diagram (Fin i) (Fin l)) (col : Fin l → C),
    IsSubstantial Set.univ D col ∧ x = ofDiagram k D col}
  let f : DiagramSpace k C →ₗ[k] DiagramSpace k C :=
    keep k (isSubstantial_stable Set.univ) ∘ₗ keep k (vertexCount_stable i)
  have hf : ∀ {n : ℕ} {L : Type} [Fintype L] (G : Diagram (Fin n) L) (col : L → C),
      f (of k G col) = if n = i ∧ IsSubstantial Set.univ G col then of k G col else 0 :=
    fun {n L} _ G col => by
      rw [LinearMap.comp_apply, keep_of]
      by_cases h : n = i
      · rw [if_pos (by simpa using h), keep_of]
        simp [h]
      · rw [if_neg (by simpa using h), map_zero, if_neg fun h' => h h'.1]
  have hc : ∀ y d, GradedCompletion.component _ d ((yPart k C ∘ₗ iDegreePart k C i) y) =
      f (GradedCompletion.component _ d y) := fun y d => by
    rw [LinearMap.comp_apply, yPart, GradedCompletion.component_mapL, iDegreePart,
      GradedCompletion.component_mapL]
    rfl
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · rintro _ ⟨y, rfl⟩
    have h0 : ∀ d, 2 * i < d → f (GradedCompletion.component _ d y) = 0 := fun d hd =>
      degreePart_induction (P := fun z => f z = 0) (GradedCompletion.component_mem d y) (map_zero f)
        (fun n L _ _ G col hn => by
          rw [hf, if_neg]
          rintro ⟨rfl, hG⟩
          have hleg : ∀ l, ∃ v, G.pair (Sum.inr l) = Sum.inl v := fun l => by
            rcases e : G.pair (Sum.inr l) with v | l'
            · exact ⟨v, rfl⟩
            · exact absurd ⟨trivial, trivial⟩ (hG l l' e)
          choose v hv using hleg
          have := Fintype.card_le_of_injective v fun l l' e => Sum.inr_injective
            (G.pair_injective ((hv l).trans ((congrArg Sum.inl e).trans (hv l').symm)))
          simp at this
          omega)
        (fun u v hu hv => by rw [map_add, hu, hv, add_zero])
        fun r u hu => by rw [map_smul, hu, smul_zero]
    have hW : ∀ d, GradedCompletion.component _ d y ∈ ((W.comap (GradedCompletion.ofHomogeneous
        (degreePart k C) d)).map (degreePart k C d).subtype).comap f := fun d =>
      degreePart_induction (GradedCompletion.component_mem d y) (zero_mem _)
        (fun n L _ _ G col hn => by
          rw [Submodule.mem_comap, hf]
          split_ifs with h
          · obtain ⟨rfl, h⟩ := h
            let e := Fintype.equivFin L
            let G' := G.map (Equiv.sumCongr (Equiv.prodCongr (Equiv.refl _) (Equiv.refl (Fin 3))) e)
            have hG' : of k G' (col ∘ e.symm) = of k G col :=
              of_map G (Equiv.refl _) e col _ fun l => by simp
            have hd : of k G col ∈ degreePart k C d :=
              of_mem_degreePart G col (by simpa using hn)
            refine ⟨⟨_, hd⟩, Submodule.subset_span ⟨_, G', col ∘ e.symm, ?_, ?_⟩, rfl⟩
            · exact ((isSubstantial_stable Set.univ).map _ _ _ _ (Equiv.refl _) e G _).2
                (by simpa [Function.comp_def] using h)
            · rw [ofDiagram_eq_ofHomogeneous G' (d := d) _ (by simpa using hn.symm) (hG' ▸ hd)]
              congr 2
              exact hG'.symm
          · exact zero_mem _)
        (fun _ _ => add_mem) fun r _ => Submodule.smul_mem _ r
    choose a ha hay using hW
    have e : (yPart k C ∘ₗ iDegreePart k C i) y = ∑ d ∈ Finset.range (2 * i + 1),
        GradedCompletion.ofHomogeneous (degreePart k C) d (a d) := by
      refine GradedCompletion.ext fun e => ?_
      rw [hc, map_sum]
      simp only [GradedCompletion.component_ofHomogeneous]
      rw [Finset.sum_ite_eq]
      split_ifs with he
      · exact (hay e).symm
      · exact h0 e (by simpa using he)
    rw [e]
    exact sum_mem fun d _ => ha d
  · rintro _ ⟨l, D, col, h, rfl⟩
    refine ⟨ofDiagram k D col, GradedCompletion.ext fun d => ?_⟩
    rw [hc, ofDiagram, GradedCompletion.component_ofHomogeneous]
    split_ifs
    · exact (hf D col).trans (if_pos ⟨rfl, h⟩)
    · exact map_zero f

end FiniteTypeFoundations.JacobiSeries

end
