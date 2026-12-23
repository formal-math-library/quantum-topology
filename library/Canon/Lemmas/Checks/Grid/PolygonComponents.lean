/-
The components of a grid diagram are the connected components of the link it draws in space.
-/
import Canon.Lemmas.Grid.Diagram
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# The components of a grid diagram as connected components

A planar grid diagram draws an oriented link: horizontal segments from the `O` to the `X` of each
row, vertical segments from the `X` to the `O` of each column, and the vertical segment is the
overpass wherever two of them meet. Here this link is built as a polygon in space
(`Checks.GridPolygon.polygon`): the vertical segments lie at height `1`, the horizontal ones at
height `0`, and upright segments join them at the decorations. Its connected components are the
components of the diagram, which are defined as cycles of columns
(`Checks.GridPolygon.exists_equiv_connectedComponents`).
-/

open Set Grid

namespace Checks.GridPolygon

variable {n : ℕ}

/-- The part of the polygon that starts at the `X` of column `i`, written with the coordinates
column, row and height: the vertical segment to the `O` of the column at height `1`, the way down
to height `0` at this `O`, the horizontal segment to the `X` of the row, and the way up at this
`X`. -/
def piece (G : Diagram n) (i : Fin n) : Set (ℝ × ℝ × ℝ) :=
  ({(i : ℝ) + 1 / 2} ×ˢ uIcc ((G.X i : ℕ) + 1 / 2 : ℝ) ((G.O i : ℕ) + 1 / 2) ×ˢ {1} ∪
    {(i : ℝ) + 1 / 2} ×ˢ {((G.O i : ℕ) + 1 / 2 : ℝ)} ×ˢ Icc 0 1) ∪
  (uIcc ((i : ℕ) + 1 / 2 : ℝ) ((G.next i : ℕ) + 1 / 2) ×ˢ {((G.O i : ℕ) + 1 / 2 : ℝ)} ×ˢ {0} ∪
    {((G.next i : ℕ) + 1 / 2 : ℝ)} ×ˢ {((G.O i : ℕ) + 1 / 2 : ℝ)} ×ˢ Icc 0 1)

/-- The link drawn by a grid diagram, as a polygon in space. -/
def polygon (G : Diagram n) : Set (ℝ × ℝ × ℝ) := ⋃ i, piece G i

/-- The `X` in the row of the `O` of column `i` is the `X` of the next column. -/
theorem X_next (G : Diagram n) (i : Fin n) : G.X (G.next i) = G.O i := by
  simp [Diagram.next_apply]

/-- Each part of the polygon is closed. -/
theorem isClosed_piece (G : Diagram n) (i : Fin n) : IsClosed (piece G i) := by
  have h : ∀ a b : ℝ, IsClosed (uIcc a b) := fun a b => isClosed_Icc
  exact ((isClosed_singleton.prod ((h _ _).prod isClosed_singleton)).union
    (isClosed_singleton.prod (isClosed_singleton.prod isClosed_Icc))).union
    (((h _ _).prod (isClosed_singleton.prod isClosed_singleton)).union
      (isClosed_singleton.prod (isClosed_singleton.prod isClosed_Icc)))

/-- Each part of the polygon is connected. -/
theorem isPreconnected_piece (G : Diagram n) (i : Fin n) : IsPreconnected (piece G i) := by
  have h : ∀ a b : ℝ, IsPreconnected (uIcc a b) := fun a b => isPreconnected_Icc
  have hs : ∀ a : ℝ, IsPreconnected ({a} : Set ℝ) := fun a => isPreconnected_singleton
  refine IsPreconnected.union (((i : ℝ) + 1 / 2, (G.O i : ℕ) + 1 / 2, 0) : ℝ × ℝ × ℝ)
    (Or.inr (by simp)) (Or.inl (by simp)) ?_ ?_
  · exact IsPreconnected.union (((i : ℝ) + 1 / 2, (G.O i : ℕ) + 1 / 2, 1) : ℝ × ℝ × ℝ)
      (by simp) (by simp) ((hs _).prod ((h _ _).prod (hs _)))
      ((hs _).prod ((hs _).prod isPreconnected_Icc))
  · exact IsPreconnected.union (((G.next i : ℕ) + 1 / 2, (G.O i : ℕ) + 1 / 2, 0) : ℝ × ℝ × ℝ)
      (by simp) (by simp) ((h _ _).prod ((hs _).prod (hs _)))
      ((hs _).prod ((hs _).prod isPreconnected_Icc))

/-- A point that lies on the parts of two columns belongs to one component of the diagram. -/
theorem comp_eq_of_mem_piece {G : Diagram n} {i j : Fin n} {p : ℝ × ℝ × ℝ}
    (hi : p ∈ piece G i) (hj : p ∈ piece G j) : G.comp i = G.comp j := by
  have hcol : ∀ {a : Fin n}, p ∈ piece G a → p.2.2 ≠ 0 →
      ∃ b : Fin n, p.1 = (b : ℝ) + 1 / 2 ∧ G.comp b = G.comp a := by
    rintro a ((⟨h, -⟩ | ⟨h, -⟩) | (⟨-, -, h⟩ | ⟨h, -⟩)) h0
    · exact ⟨a, h, rfl⟩
    · exact ⟨a, h, rfl⟩
    · exact absurd h h0
    · exact ⟨G.next a, h, G.comp_next a⟩
  have hrow : ∀ {a : Fin n}, p ∈ piece G a → p.2.2 = 0 → p.2.1 = (G.O a : ℕ) + 1 / 2 := by
    rintro a ((⟨-, -, h⟩ | ⟨-, h, -⟩) | (⟨-, h, -⟩ | ⟨-, h, -⟩)) h0
    · rw [mem_singleton_iff, h0] at h
      exact absurd h zero_ne_one
    all_goals exact h
  by_cases h0 : p.2.2 = 0
  · have h := (hrow hi h0).symm.trans (hrow hj h0)
    have h' : G.O i = G.O j := Fin.ext (by exact_mod_cast add_right_cancel h)
    rw [G.O.injective h']
  · obtain ⟨a, ha, hai⟩ := hcol hi h0
    obtain ⟨b, hb, hbj⟩ := hcol hj h0
    have h' : a = b := Fin.ext (by exact_mod_cast add_right_cancel (ha.symm.trans hb))
    rw [← hai, ← hbj, h']

/-- The parts of two consecutive columns meet. -/
theorem piece_inter_piece_next (G : Diagram n) (i : Fin n) :
    (piece G i ∩ piece G (G.next i)).Nonempty := by
  refine ⟨((G.next i : ℕ) + 1 / 2, (G.O i : ℕ) + 1 / 2, 1), Or.inr (Or.inr ?_),
    Or.inl (Or.inl ?_)⟩
  · simp
  · rw [X_next]
    simp

/-- The parts of the polygon that belong to one component of the diagram form a connected set. -/
theorem isPreconnected_biUnion (G : Diagram n) (c : G.Component) :
    IsPreconnected (⋃ i ∈ {i | G.comp i = c}, piece G i) := by
  refine IsPreconnected.biUnion_of_reflTransGen (fun i _ => isPreconnected_piece G i) ?_
  rintro i rfl j hj
  obtain ⟨m, rfl⟩ := (G.comp_eq_comp_iff.1 (Eq.symm hj)).exists_nat_pow_eq
  induction m with
  | zero => exact Relation.ReflTransGen.refl
  | succ m ih =>
    have hm : G.comp ((G.next ^ m) i) = G.comp i :=
      (G.comp_eq_comp_iff.2 ⟨m, by simp⟩).symm
    refine (ih hm).tail ⟨?_, hm⟩
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact piece_inter_piece_next G _

/-- **The components of a grid diagram are the connected components of the link it draws.** They
correspond one to one, in such a way that the component of the column `i` runs through the
decorations of this column and along the segments that start there. -/
theorem exists_equiv_connectedComponents (G : Diagram n) :
    ∃ e : G.Component ≃ ConnectedComponents (polygon G),
      ∀ (i : Fin n) (p : polygon G), (p : ℝ × ℝ × ℝ) ∈ piece G i → e (G.comp i) = p := by
  let _ : TopologicalSpace G.Component := ⊥
  have : DiscreteTopology G.Component := ⟨rfl⟩
  choose f hf using fun p : polygon G => mem_iUnion.1 p.2
  have hfib : ∀ c, (fun p => G.comp (f p)) ⁻¹' {c} =
      ((↑) : polygon G → ℝ × ℝ × ℝ) ⁻¹' ⋃ i ∈ {i | G.comp i = c}, piece G i := by
    intro c
    ext p
    simp only [mem_preimage, mem_singleton_iff, mem_iUnion, mem_ofPred_eq, exists_prop]
    exact ⟨fun h => ⟨f p, h, hf p⟩, fun ⟨i, hi, hp⟩ => (comp_eq_of_mem_piece (hf p) hp).trans hi⟩
  have hcont : Continuous fun p => G.comp (f p) := by
    refine continuous_iff_isClosed.2 fun s _ => ?_
    rw [← biUnion_of_singleton s, preimage_iUnion₂]
    refine (toFinite s).isClosed_biUnion fun c _ => ?_
    rw [hfib]
    exact ((toFinite _).isClosed_biUnion fun i _ => isClosed_piece G i).preimage
      continuous_subtype_val
  have hconn : ∀ c, IsPreconnected ((fun p => G.comp (f p)) ⁻¹' {c}) := by
    intro c
    rw [hfib, ← Topology.IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
      inter_eq_right.2]
    · exact isPreconnected_biUnion G c
    · exact iUnion₂_subset fun i _ => subset_iUnion (piece G) i
  have hbij : Function.Bijective hcont.connectedComponentsLift := by
    constructor
    · intro p q
      obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe p
      obtain ⟨q, rfl⟩ := ConnectedComponents.surjective_coe q
      intro h
      exact ConnectedComponents.coe_eq_coe'.2
        ((hconn (G.comp (f q))).subset_connectedComponent rfl h)
    · intro c
      obtain ⟨i, rfl⟩ := G.comp_surjective c
      have hp : (((i : ℝ) + 1 / 2, ((G.O i : ℕ) + 1 / 2 : ℝ), (1 : ℝ)) : ℝ × ℝ × ℝ) ∈
          piece G i := Or.inl (Or.inl (by simp))
      exact ⟨(⟨_, mem_iUnion.2 ⟨i, hp⟩⟩ : polygon G), comp_eq_of_mem_piece (hf ⟨_, _⟩) hp⟩
  refine ⟨(Equiv.ofBijective _ hbij).symm, fun i p hp => ?_⟩
  rw [Equiv.symm_apply_eq]
  exact comp_eq_of_mem_piece hp (hf p)

end Checks.GridPolygon
