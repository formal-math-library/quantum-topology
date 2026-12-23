/-
The weight system of a structure tensor on pairs of a diagram on strands and its closure.
-/
import Canon.Aarhus.Proofs.FramingLiftPairs
import Canon.Lemmas.Jacobi.TensorColours.Basic

/-!
# The weight of a diagram on strands and of its closure

A chord diagram on strands and the chord diagram on circles with the same Gauss code have the
same weight, the traces of the products of the matrices met along every component.

## Main results

* `Aarhus.tensorWeight_eq_of_mem_closurePairs`
-/

noncomputable section

namespace Aarhus

open Jacobi

variable {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {f : ι → ι → ι → ℂ} (hf : IsStructureTensor f)
  {J : Fin m → Type*} [∀ s, Fintype (J s)] [∀ s, DecidableEq (J s)]
  {X : ∀ s, ι → Matrix (J s) (J s) ℂ}

/-- The weight on the strands is the weight on the circles of the closure. -/
theorem tensorWeight_eq_of_mem_closurePairs (hX : IsTensorFamily f X)
    {x : TangleSpace ℂ (fun _ : Fin m => SiteKind.interval)} {Y : ChordDiagram.Space ℂ m}
    (h : (x, Y) ∈ closurePairs m) :
    tensorWeight hf hX _ (fun _ => Or.inl rfl) x = tensorChordWeight hf hX Y := by
  classical
  refine closurePairs_induction (P := fun x Y =>
    tensorWeight hf hX _ (fun _ => Or.inl rfl) x = tensorChordWeight hf hX Y) ?_ ?_ ?_ ?_ h
  · rw [map_zero, map_zero]
  · intro x X' y Y' h₁ h₂
    rw [map_add, map_add, h₁, h₂]
  · intro a x X' h₁
    rw [map_smul, map_smul, h₁]
  intro D hV c hc
  set w : Fin m → List ℕ := fun i => (D.legs i).map c
  have hw : ChordDiagram.IsCode w := isCode_map_legs D hc
  have hmem : ∀ l, c l ∈ (ChordDiagram.flat w).toFinset := fun l => by
    rw [List.mem_toFinset, ChordDiagram.mem_flat]
    exact (D.legs_cover l).imp fun i hi => List.mem_map_of_mem hi
  let q : HalfEdge D.V D.L → (ChordDiagram.flat w).toFinset := fun y =>
    y.elim (fun v => isEmptyElim v.1) fun l => ⟨c l, hmem l⟩
  have hsurj : Function.Surjective q := by
    rintro ⟨a, ha⟩
    rw [List.mem_toFinset, ChordDiagram.mem_flat] at ha
    obtain ⟨i, hi⟩ := ha
    obtain ⟨l, -, hl⟩ := List.mem_map.1 hi
    exact ⟨Sum.inr l, Subtype.ext hl⟩
  have hiff : ∀ y z, q y = q z ↔ z = y ∨ z = D.graph.pair y := by
    rintro (v | l) z
    · exact isEmptyElim v.1
    rcases z with v | l'
    · exact isEmptyElim v.1
    constructor
    · intro hz
      rcases eq_or_ne l l' with rfl | hne
      · exact Or.inl rfl
      · exact Or.inr ((hc l l' hne).1 (congrArg Subtype.val hz)).symm
    · rintro (hz | hz)
      · rw [hz]
      · refine Subtype.ext ((hc l l' ?_).2 hz.symm)
        rintro rfl
        exact D.graph.pair_ne _ hz.symm
  rw [tensorWeight_of, ChordDiagram.Space.ofWords_of_isCode ℂ hw,
    tensorChordWeight_of hf hX hw rfl, TangleDiagram.tensorSum_eq_sum_comp f _ D q hsurj hiff]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [show Diagram.vertexProd f (σ ∘ q) = 1 from Finset.prod_of_isEmpty _, one_mul]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [tensorTrace, List.map_map, stateFamily, List.map_map]
  refine congrArg _ (congrArg List.prod (List.map_congr_left fun l _ => ?_))
  simp only [Function.comp_apply, dif_pos (hmem l)]
  rfl

end Aarhus

end
