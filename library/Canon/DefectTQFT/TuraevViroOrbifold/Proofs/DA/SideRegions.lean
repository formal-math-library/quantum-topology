/-
The weights of the regions and edges of a side of a move.
-/
import Canon.DefectTQFT.Orbifold.OrbifoldDatum
import Canon.DefectTQFT.TuraevViroOrbifold.Proofs.CMP.Regions

/-!
# The regions of a side of a move

In the dual of a side of a move, as a bordism from the empty object to the dual of the common
boundary, a simplex weighs one if it lies in that boundary and two otherwise.  So the insertions
in the regions give `φ` to twice the number of vertices, less those in the common boundary.

Everything here serves the proof that Turaev–Viro theory is an orbifold of the trivial
Reshetikhin–Turaev theory.

## Main results

* `DefectTQFT.regionWeight_side`: the factor of the insertions in the regions of a side.
* `DefectTQFT.simplexWeight_sideEdge`: the weight at the barycentre of an edge of a side.
-/

open Finset

noncomputable section

universe u

namespace DefectTQFT

open DualCells

variable {k : Type u} [Field k] {φ : kˣ} {A : OrbifoldLabels (trivialRTData k)}

/-- Simplices of the common boundary of two sides have at most three vertices. -/
theorem card_le_three_of_mem_seam {T s : Finset (Fin 5)}
    (hs : s ∈ (simplexBoundarySeam 3 T).faces) : s.card ≤ 3 := by
  obtain ⟨⟨-, i, hi, his⟩, -, j, hj, hjs⟩ := hs
  have hij : i ≠ j := fun h => mem_compl.1 hj (h ▸ hi)
  have h := card_le_card (show s ⊆ univ \ {i, j} from fun x hx => by
    simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton]
    rintro (rfl | rfl)
    exacts [his hx, hjs hx])
  rwa [card_sdiff_of_subset (subset_univ _), card_pair hij, card_univ, Fintype.card_fin] at h

open Classical in
/-- The simplex of a chain of a side weighs one if its greatest member lies in the common
boundary. -/
theorem simplexWeight_sideChain {T : Finset (Fin 5)} (ε : ℤˣ)
    {M : StratifiedComplex (trivialRTLabel k) 1} [IsEmpty M.faces] {fi fo : ℕ → ℕ}
    (hfo : Set.EqOn fo id (A.seamComplex T ε).vertices) {c : Finset (Finset (Fin 5))}
    (hc : c ∈ (barycentricSubdivision (simplexBoundaryBall 3 T)).faces) {m : Finset (Fin 5)}
    (hm : m ∈ c) (hmax : ∀ s ∈ c, s ⊆ m) :
    simplexWeight M (A.seamComplex T ε) fi fo (chainCell c) =
      if m ∈ (simplexBoundarySeam 3 T).faces then 1 else 2 := by
  have himage : ∀ u ∈ (A.seamComplex T ε).faces, u.image fo = u := fun u hu =>
    (image_congr fun v hv => hfo (StratifiedComplex.mem_vertices_of_mem hu hv)).trans image_id
  unfold simplexWeight
  refine if_congr ⟨?_, fun h => Or.inr ?_⟩ rfl rfl
  · rintro (⟨u, hu, -⟩ | ⟨u, hu, he⟩)
    · exact isEmptyElim (⟨u, hu⟩ : M.faces)
    · rw [show u = chainCell c from (himage u hu).symm.trans he] at hu
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hu
      change A.dualLabel 1 _ _ _ = some x at hx
      rw [OrbifoldLabels.dualLabel] at hx
      split_ifs at hx with h
      have hseam := h.1.2.2.1
      rw [chainOf_chainCell] at hseam
      exact hseam m hm
  · have hne : ∀ s ∈ c, s.Nonempty := fun s hs =>
      ((simplexBoundaryBall 3 T).isRelLowerSet_faces (hc.2.1 s hs)).1
    have hseam : ∀ s ∈ c, s ∈ (simplexBoundarySeam 3 T).faces := fun s hs =>
      ((simplexBoundarySeam 3 T).isRelLowerSet_faces h).2 (hmax s hs) (hne s hs)
    have hu : IsNumberedChain (simplexBoundarySeam 3 T) (chainCell c) ∧
        ∀ s ∈ chainOf 5 (chainCell c), s.card + 1 ≤ 3 + 1 := by
      refine ⟨⟨fun v hv => ?_, ?_⟩, ?_⟩
      · obtain ⟨s, -, rfl⟩ := mem_image.1 hv
        rw [vertexSetOf_barycentreNumber]
      · rw [chainOf_chainCell]
        exact ⟨hc.1, hseam, hc.2.2⟩
      · rw [chainOf_chainCell]
        exact fun s hs => Nat.add_le_add_right (card_le_three_of_mem_seam (hseam s hs)) 1
    have hface : chainCell c ∈ (A.seamComplex T ε).faces := by
      change (A.dualLabel 1 _ _ _).isSome
      rw [OrbifoldLabels.dualLabel, if_pos hu]
      rfl
    exact ⟨_, hface, himage _ hface⟩

open Classical in
/-- The factor of the insertions in the regions of a side of a move: `φ` to twice the number of
its vertices, less those in the common boundary. -/
theorem regionWeight_side {T : Finset (Fin 5)} (hT : T.Nonempty) (ε : ℤˣ)
    (hA : (A.label 2 : trivialRTLabel k 3) = ULift.up φ)
    {M : StratifiedComplex (trivialRTLabel k) 1} [IsEmpty M.faces] {fi fo : ℕ → ℕ}
    (hfo : Set.EqOn fo id (A.seamComplex T ε).vertices)
    (g : GraphChoices (A.ballComplex T ε)) :
    g.regionWeight M (A.seamComplex T ε) fi fo =
      ((φ ^ (2 * (((univ : Finset (Fin 5)).filter
          fun v => {v} ∈ (simplexBoundaryBall 3 T).faces).card : ℤ) -
        ((univ : Finset (Fin 5)).filter
          fun v => {v} ∈ (simplexBoundarySeam 3 T).faces).card) : kˣ) : k) := by
  refine (regionWeight_dualComplex _ hA (fun s hs => ?_)
    (fun m => if m ∈ (simplexBoundarySeam 3 T).faces then 1 else 2)
    (fun c hc m hm hmax => simplexWeight_sideChain ε hfo hc hm hmax) g).trans ?_
  · obtain ⟨-, i, -, his⟩ := hs
    exact Nat.le_of_lt_succ ((card_lt_card ((ssubset_univ_iff).2
      fun h => his (eq_univ_iff_forall.1 h i))).trans_eq (Fintype.card_fin 5))
  have key : ∀ T : Finset (Fin 5), T ≠ ∅ →
      ∑ v : Fin 5, ∑ s : Finset (Fin 5) with (s.Nonempty ∧ ∃ i ∈ T, i ∉ s) ∧ v ∈ s,
        (-1 : ℤ) ^ s.card *
          (if (s.Nonempty ∧ ∃ i ∈ T, i ∉ s) ∧ (s.Nonempty ∧ ∃ i ∈ Tᶜ, i ∉ s) then 1 else 2) =
      2 * (#{v : Fin 5 | ({v} : Finset _).Nonempty ∧ ∃ i ∈ T, i ∉ ({v} : Finset _)} : ℤ) -
        #{v : Fin 5 | (({v} : Finset _).Nonempty ∧ ∃ i ∈ T, i ∉ ({v} : Finset _)) ∧
          (({v} : Finset _).Nonempty ∧ ∃ i ∈ Tᶜ, i ∉ ({v} : Finset _))} := by
    decide +kernel
  congr 2
  convert key T hT.ne_empty using 7 <;> exact Iff.rfl

open Classical in
/-- The weight at the barycentre of an edge of a side of a move. -/
theorem simplexWeight_sideEdge {T : Finset (Fin 5)} (ε : ℤˣ)
    {M : StratifiedComplex (trivialRTLabel k) 1} [IsEmpty M.faces] {fi fo : ℕ → ℕ}
    (hfo : Set.EqOn fo id (A.seamComplex T ε).vertices)
    (e : (simplexBoundaryBall 3 T).OrdEdge) :
    simplexWeight M (A.seamComplex T ε) fi fo {barycentreNumber {e.1.1, e.1.2}} =
      if {e.1.1, e.1.2} ∈ (simplexBoundarySeam 3 T).faces then 1 else 2 := by
  have h := simplexWeight_sideChain (M := M) (fi := fi) ε hfo (c := {{e.1.1, e.1.2}})
    (mem_subdivision e.2.2 (singleton_nonempty _) (by simp)
      (by simp only [mem_singleton, forall_eq]; exact ⟨subset_rfl, insert_nonempty _ _⟩))
    (mem_singleton_self _) (by simp)
  rwa [chainCell, image_singleton] at h

end DefectTQFT
