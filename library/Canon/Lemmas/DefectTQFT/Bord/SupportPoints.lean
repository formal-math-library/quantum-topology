/-
Points with a given support, and edges under isomorphisms.
-/
import Canon.Lemmas.DefectTQFT.Bord.SmallSpheres
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Order.IntermediateValue

/-!
# Points with a given support

Every simplex of a labelled complex is the support of a point.  Hence isomorphic complexes have the
same labels, and the two ends of an edge stay on one side of any separation of the target.
-/

noncomputable section

open Finset

universe u

namespace DefectTQFT

namespace StratifiedComplex

variable {n c : ℕ} {L : Fin (n + 1) → Type u} {P Q : StratifiedComplex L c}

/-- Every simplex is the support of a point. -/
theorem exists_support_eq {s : Finset ℕ} (hs : s ∈ P.faces) : ∃ w : P.Space, P.support w.1 = s := by
  have hne : (0 : ℝ) < s.card := Nat.cast_pos.2 (card_pos.2 (nonempty_of_mem_faces hs))
  let w : ℕ → ℝ := fun v => if v ∈ s then (s.card : ℝ)⁻¹ else 0
  have hw : w ∈ P.points := mem_points_of_mem_faces hs
    (fun v => by simp only [w]; split_ifs <;> positivity)
    (fun v hv => if_neg hv)
    (by rw [sum_congr rfl fun v hv => if_pos hv, sum_const, nsmul_eq_mul]; field_simp)
  refine ⟨⟨w, hw⟩, ?_⟩
  ext v
  simp only [support, mem_filter, w]
  refine ⟨fun h => by_contra fun hv => h.2 (if_neg hv), fun hv => ⟨subset_vertexFinset hs hv, ?_⟩⟩
  rw [if_pos hv]
  exact inv_ne_zero hne.ne'

/-- Isomorphic complexes have the same labels. -/
theorem Iso.exists_label_eq (e : Iso P Q) {s : Finset ℕ} {x : Σ i, L i}
    (hs : P.label s = some x) : ∃ t, Q.label t = some x := by
  obtain ⟨w, hw⟩ := exists_support_eq (P := P) (s := s) (by rw [mem_faces, hs]; rfl)
  refine ⟨Q.support (e.toHomeomorph w).1, ?_⟩
  have h := e.labelAt_eq w
  rw [labelAt, labelAt, hw, hs] at h
  exact h

/-- The point at a vertex. -/
theorem single_mem_points {v : ℕ} (hv : v ∈ P.vertices) : Pi.single v (1 : ℝ) ∈ P.points :=
  mem_points_of_mem_faces (s := {v}) hv
    (fun q => by by_cases h : q = v <;> simp [h])
    (fun q hq => by simp [notMem_singleton.1 hq]) (by simp)

/-- The two ends of an edge are carried to one side of a separation of the simplices of the
target. -/
theorem Iso.mem_iff_of_edge (e : Iso P Q) {A : Set ℕ}
    (hA : ∀ t ∈ Q.faces, (∀ p ∈ t, p ∈ A) ∨ ∀ p ∈ t, p ∉ A) {u v : ℕ} (huv : u ≠ v)
    (h : ({u, v} : Finset ℕ) ∈ P.faces) :
    (∀ p ∈ Q.support (e.toHomeomorph ⟨_, single_mem_points (P := P)
        (mem_vertices_of_mem h (mem_insert_self u {v}))⟩).1, p ∈ A) ↔
      ∀ p ∈ Q.support (e.toHomeomorph ⟨_, single_mem_points (P := P)
        (mem_vertices_of_mem h (mem_insert_of_mem (mem_singleton_self v)))⟩).1, p ∈ A := by
  classical
  let g : Q.Space → ℝ := fun x => ∑ p ∈ Q.vertexFinset.filter (· ∈ A), x.1 p
  have hg : Continuous g :=
    continuous_finsetSum _ fun p _ => (continuous_apply p).comp continuous_subtype_val
  have hval : ∀ x : Q.Space, ((∀ p ∈ Q.support x.1, p ∈ A) → g x = 1) ∧
      (¬ (∀ p ∈ Q.support x.1, p ∈ A) → g x = 0) := fun x => by
    refine ⟨fun hx => sum_eq_one Q x (filter_subset _ _) fun p hp =>
      mem_filter.2 ⟨(mem_filter.1 hp).1, hx p hp⟩, fun hx => sum_eq_zero fun p hp => ?_⟩
    by_contra hne
    exact ((hA _ x.2.2.2.1).resolve_left hx) p
      (mem_filter.2 ⟨(mem_filter.1 hp).1, hne⟩) (mem_filter.1 hp).2
  have hmem : ∀ t : unitInterval, (fun q => (1 - t.1) * (Pi.single u (1 : ℝ) : ℕ → ℝ) q +
      t.1 * (Pi.single v (1 : ℝ) : ℕ → ℝ) q) ∈ P.points := fun t => by
    refine mem_points_of_mem_faces h (fun q => ?_) (fun q hq => ?_) ?_
    · have := t.2.1; have := t.2.2
      by_cases hu : q = u <;> by_cases hv : q = v <;> simp [hu, hv, huv, huv.symm] <;> linarith
    · simp only [mem_insert, mem_singleton, not_or] at hq
      simp [hq.1, hq.2]
    · simp [sum_pair huv, huv, huv.symm]
  let γ : unitInterval → Q.Space := fun t => e.toHomeomorph ⟨_, hmem t⟩
  have hγ : Continuous (g ∘ γ) := hg.comp (e.toHomeomorph.continuous.comp
    (Continuous.subtype_mk (continuous_pi fun q => by fun_prop) _))
  have h0 : γ 0 = e.toHomeomorph ⟨_, single_mem_points (P := P)
      (mem_vertices_of_mem h (mem_insert_self u {v}))⟩ :=
    congrArg e.toHomeomorph (Subtype.ext (funext fun q => by simp))
  have h1 : γ 1 = e.toHomeomorph ⟨_, single_mem_points (P := P)
      (mem_vertices_of_mem h (mem_insert_of_mem (mem_singleton_self v)))⟩ :=
    congrArg e.toHomeomorph (Subtype.ext (funext fun q => by simp))
  rw [← h0, ← h1]
  have key : ∀ a b, g (γ a) = 0 → g (γ b) = 1 → False := fun a b ha hb => by
    obtain ⟨t, ht⟩ := intermediate_value_univ a b hγ
      (show (1 / 2 : ℝ) ∈ Set.Icc ((g ∘ γ) a) ((g ∘ γ) b) by
        simp only [Function.comp_apply, ha, hb, Set.mem_Icc]; norm_num)
    simp only [Function.comp_apply] at ht
    by_cases hx : ∀ p ∈ Q.support (γ t).1, p ∈ A
    · rw [(hval _).1 hx] at ht; norm_num at ht
    · rw [(hval _).2 hx] at ht; norm_num at ht
  exact ⟨fun hu => by_contra fun hv => key 1 0 ((hval _).2 hv) ((hval _).1 hu),
    fun hv => by_contra fun hu => key 0 1 ((hval _).2 hu) ((hval _).1 hv)⟩

end StratifiedComplex

end DefectTQFT

end
