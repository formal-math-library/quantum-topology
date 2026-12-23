/-
The Drinfeld–Kohno Lie algebra inside the horizontal chord diagrams.
-/
import Canon.Lemmas.ChordDiagram.DrinfeldKohno
import Canon.Lemmas.ChordDiagram.InfinitesimalBraidEnveloping
import Canon.Lemmas.ChordDiagram.Horizontal
import Canon.Lemmas.Algebra.Lie.FreeGraded

/-!
# The Drinfeld–Kohno Lie algebra inside the horizontal chord diagrams

The map `t_ij ↦ u_ij` from the Drinfeld–Kohno Lie algebra to the algebra of horizontal chord
diagrams respects the degrees, is injective in characteristic zero, and makes the algebra of
horizontal chord diagrams the universal enveloping algebra of the Drinfeld–Kohno Lie algebra.

## Main results

* `ChordDiagram.DrinfeldKohnoLieAlgebra.toChords`, `toChords_injective`.
* `ChordDiagram.DrinfeldKohnoLieAlgebra.mem_gradedPart_of_toChords_mem`.
* `ChordDiagram.DrinfeldKohnoLieAlgebra.bijective_lift_toChords`.
-/

attribute [local instance 100] LieRing.ofAssociativeRing

namespace ChordDiagram.DrinfeldKohnoLieAlgebra

variable (K : Type*) [CommRing K] (n : ℕ)

/-- The chord between two strands, `0` for a strand and itself. -/
noncomputable def chordFamily (i j : Fin n) : HorizontalAlgebra K n :=
  if h : i = j then 0 else HorizontalAlgebra.chord K i j h

/-- The chord family at two distinct strands. -/
theorem chordFamily_of_ne {i j : Fin n} (h : i ≠ j) :
    chordFamily K n i j = HorizontalAlgebra.chord K i j h :=
  dif_neg h

/-- The chords satisfy the infinitesimal pure braid relations for the commutator. -/
theorem exists_lieHom_chordFamily :
    ∃ φ : DrinfeldKohnoLieAlgebra K n →ₗ⁅K⁆ HorizontalAlgebra K n,
      ∀ (i j : Fin n) (h : i ≠ j), φ (gen K i j h) = chordFamily K n i j :=
  exists_lieHom K _
    (fun i j h => by
      rw [chordFamily_of_ne K n h, chordFamily_of_ne K n h.symm]
      exact HorizontalAlgebra.chord_comm K i j h)
    (fun i j l m hij hlm hil him hjl hjm => by
      rw [chordFamily_of_ne K n hij, chordFamily_of_ne K n hlm,
        LieRing.of_associative_ring_bracket, sub_eq_zero]
      exact HorizontalAlgebra.chord_mul_chord_of_disjoint i j l m hij hlm hil him hjl hjm)
    (fun i j l hij hil hjl => by
      rw [chordFamily_of_ne K n hij, chordFamily_of_ne K n hil, chordFamily_of_ne K n hjl,
        LieRing.of_associative_ring_bracket, sub_eq_zero]
      exact HorizontalAlgebra.chord_mul_add i j l hij hil hjl)

/-- The map `t_ij ↦ u_ij` to the horizontal chord diagrams. -/
noncomputable def toChords : DrinfeldKohnoLieAlgebra K n →ₗ⁅K⁆ HorizontalAlgebra K n :=
  (exists_lieHom_chordFamily K n).choose

variable {n}

/-- The map to chord diagrams takes a generator to its chord. -/
theorem toChords_gen (i j : Fin n) (h : i ≠ j) :
    toChords K n (gen K i j h) = HorizontalAlgebra.chord K i j h :=
  ((exists_lieHom_chordFamily K n).choose_spec i j h).trans (chordFamily_of_ne K n h)

/-- The horizontal chord diagrams are the universal enveloping algebra of the Drinfeld–Kohno Lie
algebra. -/
theorem bijective_lift_toChords :
    Function.Bijective (UniversalEnvelopingAlgebra.lift K (toChords K n)) :=
  HorizontalAlgebra.bijective_lift_of_infinitesimalBraid (genFamily K) (genFamily_comm K)
    (lie_genFamily_of_disjoint K) (lie_genFamily_add K) (lieSpan_genFamily K) _
    fun i j h => by rw [genFamily_of_ne K h, toChords_gen]

/-- The map to chord diagrams respects the degrees. -/
theorem toChords_mem_gradedPart {d : ℕ} {a : DrinfeldKohnoLieAlgebra K n}
    (ha : a ∈ gradedPart K n d) : toChords K n a ∈ HorizontalAlgebra.gradedPart K n d := by
  obtain ⟨x, hx, rfl⟩ := ha
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨m, rfl, rfl⟩ := hx
    change toChords K n (mk K (FreeLieAlgebra.monomial K (Chord n) m)) ∈ _
    induction m using FreeMagma.recOnMul with
    | ih1 c =>
      obtain ⟨i, j, h, rfl⟩ := c.exists_eq_mk
      change toChords K n (gen K i j h) ∈ HorizontalAlgebra.gradedPart K n 1
      rw [toChords_gen]
      exact HorizontalAlgebra.chord_mem_gradedPart_one i j h
    | ih2 a b iha ihb =>
      rw [FreeLieAlgebra.monomial_mul, LieHom.map_lie, LieHom.map_lie,
        LieRing.of_associative_ring_bracket]
      refine sub_mem (SetLike.mul_mem_graded iha ihb) ?_
      change _ ∈ HorizontalAlgebra.gradedPart K n (a.length + b.length)
      rw [add_comm]
      exact SetLike.mul_mem_graded ihb iha
  | zero => rw [map_zero, map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add, map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul, map_smul]; exact Submodule.smul_mem _ c hx

/-- The homogeneous parts span the Drinfeld–Kohno Lie algebra. -/
theorem iSup_gradedPart : ⨆ d, gradedPart K n d = ⊤ := by
  have h : Function.Surjective (mk K : FreeLieAlgebra K (Chord n) →ₗ⁅K⁆ _).toLinearMap :=
    fun a => by
      induction a using Submodule.Quotient.induction_on with | _ x => exact ⟨x, rfl⟩
  simp only [gradedPart]
  rw [← Submodule.map_iSup, FreeLieAlgebra.iSup_gradedPart, Submodule.map_top,
    LinearMap.range_eq_top.mpr h]

section CharZero

variable (F : Type*) [Field F] [CharZero F]

/-- In characteristic zero the Drinfeld–Kohno Lie algebra embeds into the horizontal chord
diagrams. -/
theorem toChords_injective : Function.Injective (toChords F n) :=
  HorizontalAlgebra.injective_of_infinitesimalBraid (genFamily F) (genFamily_comm F)
    (lie_genFamily_of_disjoint F) (lie_genFamily_add F) (lieSpan_genFamily F) _
    fun i j h => by rw [genFamily_of_ne F h, toChords_gen]

/-- An element whose chord diagram is homogeneous of degree `d` has degree `d`. -/
theorem mem_gradedPart_of_toChords_mem {d : ℕ} {a : DrinfeldKohnoLieAlgebra F n}
    (h : toChords F n a ∈ HorizontalAlgebra.gradedPart F n d) : a ∈ gradedPart F n d := by
  obtain ⟨s, hs, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ a).mp
    ((iSup_gradedPart F).symm ▸ Submodule.mem_top : a ∈ ⨆ e, gradedPart F n e)
  suffices e : (s.sum fun _ x => x) = s d by rw [e]; exact hs d
  apply toChords_injective F
  rw [← DirectSum.decompose_of_mem_same (HorizontalAlgebra.gradedPart F n) h, Finsupp.sum,
    map_sum, DirectSum.decompose_sum, DFinsupp.finsetSum_apply, AddSubmonoidClass.coe_finsetSum]
  rw [Finset.sum_eq_single d]
  · exact DirectSum.decompose_of_mem_same _ (toChords_mem_gradedPart F (hs d))
  · intro e _ he
    exact DirectSum.decompose_of_mem_ne _ (toChords_mem_gradedPart F (hs e)) he
  · intro hd
    rw [Finsupp.notMem_support_iff.mp hd, map_zero, DirectSum.decompose_zero]
    rfl

end CharZero

end ChordDiagram.DrinfeldKohnoLieAlgebra
