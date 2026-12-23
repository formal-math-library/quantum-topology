/-
The faces and the gaps of a labelled disc system.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.BundleCount.Faces
import Canon.Knot.StateSurfaceGuts.Proofs.BundleCount.Walks
import Canon.Knot.StateSurfaceGuts.Proofs.Model.PrimeLabels
import Canon.Lemmas.FurtherTheory.UpperPolyhedron.Proofs.BigonChains

/-!
# Faces and gaps at the slots

The faces of a labelled disc system are met at its slots, and a gap of a disc is a step of the walk
round it.  So the gaps and the pairs of faces along the strips are counted by slots.

## Main results

* `FurtherTheory.ncard_range_slotFace_add_le`: the lower and the upper faces.
* `FurtherTheory.ncard_gapEdges`: the gaps.
* `FurtherTheory.ncard_stripFaces`: the pairs of faces along the strips.
-/

open Set Equiv Equiv.Perm AlgebraicTopology Manifold3
open SkeinStructure.Guts

noncomputable section

namespace FurtherTheory

section Labelled

variable {X : Type} [TopologicalSpace X] {A : Set X} {S V : Type*} {m : ℕ} {D : DiscSystem A m}
  {slot : (Σ i, Fin (D.sides i)) ≃ S} {down : Fin m → Bool} {lo : S → V} {σ τ : Perm S}
  {up : S → S → Prop}

/-- The lower and the upper faces at the slots of a labelled system are no more than the faces. -/
theorem ncard_range_slotFace_add_le [Finite S] (hX : IsPared A) (hP : IsIncompressiblePair A)
    (hm : 0 < m) (hsides : ∀ i, D.sides i ≠ 0) (hL : DiscSystem.IsLabelled D slot down lo σ τ up) :
    ((range (D.slotFace slot down)).ncard : ℤ) +
      (range (D.slotFace slot fun i => !down i)).ncard ≤ eulerCharacteristic ↥A + Nat.card S := by
  obtain ⟨hfin, hcard⟩ := DiscSystem.ncard_faces hX hP hm hsides
  have hsub : ∀ b, range (D.slotFace slot b) ⊆ D.face '' (A ∩ D.cut) := by
    rintro b _ ⟨x, rfl⟩
    exact mem_image_of_mem _ (DiscSystem.side_mem _ (DiscSystem.edgePoint_mem_edges D _ _))
  have hsum : (Nat.card S : ℤ) = ∑ i, (D.sides i : ℤ) := by
    rw [← Nat.card_congr slot, Nat.card_eq_fintype_card, Fintype.card_sigma]
    simp
  have hdisj : Disjoint (range (D.slotFace slot down)) (range (D.slotFace slot fun i => !down i)) :=
    disjoint_left.2 fun f ⟨x, hx⟩ ⟨y, hy⟩ => hL.slotFace_ne x y (hx.trans hy.symm)
  rw [hsum, ← hcard, ← Nat.cast_add, ← ncard_union_eq hdisj]
  exact_mod_cast ncard_le_ncard (union_subset (hsub _) (hsub _)) hfin

end Labelled

variable {X : Type*} [TopologicalSpace X] {A : Set X} {S V : Type*} {m : ℕ} {D : DiscSystem A m}
  {slot : (Σ i, Fin (D.sides i)) ≃ S} {down : Fin m → Bool} {lo : S → V} {next : Perm S}
  {across : S → S} {up : S → S → Prop}

/-- The gaps of the discs are the steps of the walk round them. -/
theorem exists_gapSlot (hL : DiscSystem.IsLabelled D slot down lo next across up) :
    ∃ f : (Σ i, Fin (D.sides i)) → S, Function.Surjective f ∧ ∀ s, (slot.symm (f s)).1 = s.1 ∧
      ∀ b, D.gapFaces s.1 (b s.1) s.2 =
        {D.slotFace slot b (f s), D.slotFace slot b (next (f s))} := by
  classical
  have hgap : ∀ (b : Bool) (i : Fin m) (j : Fin (D.sides i)),
      D.gapFaces i b j = {D.edgeFace i b j, D.edgeFace i b (finRotate _ j)} := fun b i j => by
    have h : (⟨((j : ℕ) + 1) % D.sides i, Nat.mod_lt _ j.pos⟩ : Fin (D.sides i)) = finRotate _ j :=
      Fin.ext (by
        have := j.neZero
        rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod])
    rw [← h]
    rfl
  have hface : ∀ b (i : Fin m) (j : Fin (D.sides i)), D.slotFace slot b (slot ⟨i, j⟩) =
      D.edgeFace i (b i) j := fun b i j => DiscSystem.IsLabelled.slotFace_slot b i j
  let p : Fin m → Prop := fun i => ∀ j, next (slot ⟨i, j⟩) = slot ⟨i, finRotate _ j⟩
  refine ⟨fun s => if p s.1 then slot s else slot ⟨s.1, finRotate _ s.2⟩, fun y => ?_, fun s => ?_⟩
  · obtain ⟨⟨i, j⟩, rfl⟩ := slot.surjective y
    by_cases h : p i
    · exact ⟨⟨i, j⟩, if_pos h⟩
    · exact ⟨⟨i, (finRotate _).symm j⟩, (if_neg h).trans (by rw [apply_symm_apply])⟩
  · obtain ⟨i, j⟩ := s
    dsimp only
    by_cases h : p i
    · rw [if_pos h]
      refine ⟨by rw [symm_apply_apply], fun b => ?_⟩
      rw [h j, hface, hface, hgap]
    · rw [if_neg h]
      refine ⟨by rw [symm_apply_apply], fun b => ?_⟩
      rw [(hL.next_slot i).resolve_left h j, hface, hface, hgap, pair_comm]

/-- Two slots of one disc with one face are equal in a prime system. -/
theorem eq_of_slotFace_eq (hD : D.IsPrime) {x y : S} (h : (slot.symm x).1 = (slot.symm y).1)
    {b : Fin m → Bool} (hf : D.slotFace slot b x = D.slotFace slot b y) : x = y := by
  obtain ⟨⟨i, j⟩, rfl⟩ := slot.surjective x
  obtain ⟨⟨i', j'⟩, rfl⟩ := slot.surjective y
  rw [symm_apply_apply, symm_apply_apply] at h
  obtain rfl : i = i' := h
  rw [DiscSystem.IsLabelled.slotFace_slot, DiscSystem.IsLabelled.slotFace_slot] at hf
  rw [hD.edgeFace_injective i (b i) hf]

/-- **The gaps of a prime system** are its edges up to bigons. -/
theorem ncard_gapEdges (hD : D.IsPrime) (hL : DiscSystem.IsLabelled D slot down lo next across up) :
    D.gapEdges.ncard = Nat.card (Quotient (SameCycle.setoid (bigonSwap next))) := by
  obtain ⟨f, hf, hf'⟩ := exists_gapSlot hL
  let F : Bool → S → Set X := fun b => D.slotFace slot fun _ => b
  have hstep : ∀ y, (slot.symm (next y)).1 = (slot.symm y).1 := hL.fst_slot_symm_next
  have hrange : D.gapEdges = range fun y => ((slot.symm y).1,
      ({F false y, F false (next y)} : Set (Set X)),
      ({F true y, F true (next y)} : Set (Set X))) := by
    rw [← hf.range_comp]
    refine congrArg range (funext fun s => ?_)
    rw [Function.comp_apply, (hf' s).1, ← (hf' s).2 fun _ => false, ← (hf' s).2 fun _ => true]
  rw [hrange, ← Nat.card_coe_set_eq]
  refine (Nat.card_congr ((Quotient.congrRight fun x y => ?_).trans
    (Setoid.quotientKerEquivRange _))).symm
  refine (sameCycle_iff_of_involutive bigonSwap_bigonSwap x y).trans ⟨?_, fun h => ?_⟩
  · rintro (rfl | rfl)
    · rfl
    · by_cases h : next (next x) = x
      · rw [bigonSwap_of_eq h]
        show ((_, _, _) : Fin m × Set (Set X) × Set (Set X)) = (_, _, _)
        rw [hstep, h, pair_comm, pair_comm (F true x)]
      · rw [bigonSwap_of_ne h]
  · obtain ⟨h₁, h₂⟩ :=
      Prod.ext_iff.1 (h : ((_, _, _) : Fin m × Set (Set X) × Set (Set X)) = (_, _, _))
    rcases pair_eq_pair_iff.1 (Prod.ext_iff.1 h₂).1 with ⟨e, -⟩ | ⟨e₁, e₂⟩
    · exact Or.inl (eq_of_slotFace_eq hD h₁ e).symm
    · have h₃ := eq_of_slotFace_eq hD (h₁.trans (hstep y).symm) e₁
      have h₄ := eq_of_slotFace_eq hD ((hstep x).trans h₁) e₂
      right
      rw [bigonSwap_of_eq (by rw [h₄, ← h₃]), h₄]

/-- **The pairs of faces along the strips** are those at the steps of the walk, below and above. -/
theorem ncard_stripFaces [Finite S] [T2Space X] (hX : IsPared A) (hD : D.IsPrime)
    (hL : DiscSystem.IsLabelled D slot down lo next across up) :
    (D.stripFaces '' (parabolic A ∩ D.cut)).ncard =
      (range fun y => s(D.slotFace slot down y, D.slotFace slot down (next y))).ncard +
        (range fun y => s(D.slotFace slot (fun i => !down i) y,
          D.slotFace slot (fun i => !down i) (next y))).ncard := by
  obtain ⟨f, hf, hf'⟩ := exists_gapSlot hL
  let F : (Fin m → Bool) → S → Set (Set X) := fun b y =>
    {D.slotFace slot b y, D.slotFace slot b (next y)}
  have hF : ∀ b, (range fun y => s(D.slotFace slot b y, D.slotFace slot b (next y))).ncard =
      (range (F b)).ncard := fun b => by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    refine Nat.card_congr ((Setoid.quotientKerEquivRange _).symm.trans
      ((Quotient.congrRight fun x y => ?_).trans (Setoid.quotientKerEquivRange _)))
    exact Sym2.eq_iff.trans pair_eq_pair_iff.symm
  rw [hF, hF, ← ncard_union_eq (disjoint_left.2 ?_) (toFinite _) (toFinite _)]
  · congr 1
    ext Q
    constructor
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨i, b, j, -, h⟩ := hD.exists_gap_stripFaces hX hu
      rw [h]
      by_cases hb : b = down i
      · subst hb
        exact Or.inl ⟨f ⟨i, j⟩, ((hf' ⟨i, j⟩).2 down).symm⟩
      · obtain rfl : b = !down i := by revert hb; cases b <;> cases down i <;> simp
        exact Or.inr ⟨f ⟨i, j⟩, ((hf' ⟨i, j⟩).2 fun i => !down i).symm⟩
    · have hsub : ∀ b, range (F b) ⊆ D.stripFaces '' (parabolic A ∩ D.cut) := by
        rintro b _ ⟨y, rfl⟩
        obtain ⟨⟨i, j⟩, rfl⟩ := hf y
        exact ⟨_, ⟨(DiscSystem.slab_gapArc_mem i j 0 _).1, DiscSystem.side_mem_cut i (b i) _⟩,
          (DiscSystem.stripFaces_side_gapArc hX hD i (b i) j 0).trans ((hf' ⟨i, j⟩).2 b)⟩
      rintro (h | h)
      exacts [hsub _ h, hsub _ h]
  · rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    have : D.slotFace slot down x ∈ F (fun i => !down i) y := hy ▸ Or.inl rfl
    rcases this with h | h
    exacts [hL.slotFace_ne _ _ h, hL.slotFace_ne _ _ h]

end FurtherTheory

end
