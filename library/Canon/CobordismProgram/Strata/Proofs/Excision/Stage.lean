import Canon.CobordismLow.Structured.Proofs.Stage.LocalInParameter
import Canon.CobordismProgram.Strata.Proofs.Excision.Side

/-!
# Stages with admissible cuts

Inside the families with a side condition a subdiagram hereditary from a direction on includes
locally in the families which have, near each parameter, a valid chain of admissible cuts in that
direction: inserting such cuts keeps the side condition.  So the stages with admissible cuts form
a tower, whose members are hereditary from their direction on, and the first one includes locally
in each, inside the families with the side condition.

## Main definitions

* `CobordismProgram.Excision.sidedMarking S Y i`: the valid chains of admissible cuts.
* `CobordismProgram.Excision.sideStage S Y i`, `sideTower S Y j`: the stages and the tower.

## Main results

* `CobordismProgram.Excision.isLocal_le_sideStage`, `isLocal_le_sideTower`.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat
open CobordismLow (Opens.fieldBord Stage.validMarking Stage.slabMarking Stage.fieldPullbacks
  Stage.insertionSystem Stage.insertFam Stage.isPiece_insertFam Cuts.CutChain)

noncomputable section

namespace CobordismProgram.Excision

open CobordismLow

variable {n : ℕ} {D : FieldType n} (S : Side D) (Y : Local.Sub (Opens.fieldBord D)) (i : Fin n)

/-- All cuts of a chain are admissible in a direction. -/
def HasAdmissibleCuts {m : ℕ} {k : Fin n → ℕ} {a : SimplexCategory}
    (σ : StructuredFamily (fieldStructure D) m k a) (T : Cuts.CutChain) : Prop :=
  ∀ q ∈ T.cuts, IsAdmissibleCut S σ i q

variable {S i} in
/-- Admissible cuts stay admissible on pieces. -/
theorem HasAdmissibleCuts.piece {m m' : ℕ} {k k' : Fin n → ℕ} {a b : SimplexCategory}
    {σ : StructuredFamily (fieldStructure D) m k a}
    {τ : StructuredFamily (fieldStructure D) m' k' b}
    {c : C(TopologicalSimplex b.len, TopologicalSimplex a.len)} {T : Cuts.CutChain}
    (h : HasAdmissibleCuts S i σ T) {j : ℕ} (hτ : Stage.IsPiece j σ τ c) :
    HasAdmissibleCuts S i τ T :=
  fun q hq ↦ (h q hq).piece hτ

/-- The valid chains of admissible cuts. -/
def sidedMarking : Local.StableMarking (Opens.fieldBord D) Cuts.CutChain where
  Holds σ T := (Stage.validMarking Y i).Holds σ T ∧
    HasAdmissibleCuts S i (σ : StructuredFamily (fieldStructure D) _ _ _) T
  pull f _ _ h := ⟨(Stage.validMarking Y i).pull f h.1, h.2.piece (Stage.isPiece_simplicial 0 f _)⟩
  map f _ _ _ h := ⟨(Stage.validMarking Y i).map f h.1, h.2.piece (Stage.isPiece_map 0 f _)⟩

/-- The families with a valid chain of admissible cuts near each parameter. -/
def sideStage : Local.Sub (Opens.fieldBord D) :=
  Local.locallyMarked (sidedMarking S Y i) (Stage.fieldPullbacks D)

/-- The valid chains of admissible cuts on the families with the side condition. -/
def sidedWithin : Local.StableMarking (Opens.fieldBord D) Cuts.CutChain where
  Holds σ T := (sidedMarking S Y i).Holds σ T ∧ (sideSub S).Mem σ
  pull f _ _ h := ⟨(sidedMarking S Y i).pull f h.1, (sideSub S).mem_map f h.2⟩
  map f _ _ _ h := ⟨(sidedMarking S Y i).map f h.1, (sideSub S).mem_app f h.2⟩

/-- The valid chains of admissible cuts whose neighbouring intervals span slabs, on the families
with the side condition. -/
def slabWithin : Local.Marking (Opens.fieldBord D) Cuts.CutChain where
  Holds σ T := (Stage.slabMarking Y i).Holds σ T ∧
    HasAdmissibleCuts S i (σ : StructuredFamily (fieldStructure D) _ _ _) T ∧ (sideSub S).Mem σ
  pull f _ _ h := ⟨(Stage.slabMarking Y i).pull f h.1,
    h.2.1.piece (Stage.isPiece_simplicial 0 f _), (sideSub S).mem_map f h.2.2⟩

variable {S Y i}

/-- Inserting admissible cuts keeps the side condition. -/
theorem mem_sideSub_insertFam {d : Local.Index n} {L : SimplexCategoryᵒᵖ}
    {σ : ((Opens.fieldBord D).obj d).obj L} {T : Cuts.CutChain}
    (h : (sidedWithin S Y i).Holds σ T) : (sideSub S).Mem (Stage.insertFam h.1.1) := by
  let σ' : StructuredFamily (fieldStructure D) _ _ _ := σ
  have hτ := Stage.isPiece_insertFam h.1.1
  refine ⟨fun p ↦ S.isPointProperty_everywhere.forall_piece hτ h.2.1 p, fun j x p hp ↦ ?_⟩
  let e := Cuts.insertEnum (σ'.family.intervals j) (Cuts.single i T j)
  change p.1.1.2 j ∈ Icc (Cuts.slotLo (e x) p.1.2) (Cuts.slotHi (e x) p.1.2) at hp
  refine ((S.isPointProperty_overCut j).congr (Tower.isAlikeAt_of_isPiece hτ p)).2 ?_
  rcases he : e x with y | q
  · rw [he] at hp
    exact h.2.2 j y _ hp
  · rw [he] at hp
    obtain ⟨rfl, hq⟩ := Cuts.mem_single.1 (Cuts.mem_insideCuts.1 q.2).1
    exact h.1.2 q.1 hq _ hp

variable (S Y i) in
/-- Insertion of valid chains of admissible cuts, inside the families with the side condition. -/
def sidedInsertion : Local.InsertionSystem (slabWithin S Y i) (sidedWithin S Y i) where
  holds h := ⟨⟨h.1.1, h.2.1⟩, h.2.2⟩
  idx h := (Stage.insertionSystem Y i).idx h.1.1
  fam h := Stage.insertFam h.1.1
  source h := ⟨(Stage.insertionSystem Y i).source h.1.1,
    h.1.2.piece (Stage.isPiece_insertFam h.1.1), mem_sideSub_insertFam h⟩
  delete h := (Stage.insertionSystem Y i).delete h.1.1
  map_delete h := (Stage.insertionSystem Y i).map_delete h.1.1
  hom u e h h' hS := (Stage.insertionSystem Y i).hom u e h.1.1 h'.1.1 hS
  map_hom u e h h' hS := (Stage.insertionSystem Y i).map_hom u e h.1.1 h'.1.1 hS
  hom_delete u e h h' hS := (Stage.insertionSystem Y i).hom_delete u e h.1.1 h'.1.1 hS
  hom_id e h := (Stage.insertionSystem Y i).hom_id e h.1.1
  hom_comp u e v e' e'' h h' h'' hS hS' :=
    (Stage.insertionSystem Y i).hom_comp u e v e' e'' h.1.1 h'.1.1 h''.1.1 hS hS'

/-- Chains of admissible cuts stay valid along maps of parameters. -/
theorem sidedMarking_pull {d : Local.Index n} {l l' : ℕ}
    (u : C(TopologicalSimplex l', TopologicalSimplex l))
    {σ : ((Opens.fieldBord D).obj d) _⦋l⦌} {T : Cuts.CutChain}
    (h : (sidedMarking S Y i).Holds σ T) :
    (sidedMarking S Y i).Holds ((Stage.fieldPullbacks D).pull u σ) T :=
  ⟨Stage.validMarking_pull u h.1, h.2.piece (Stage.isPiece_pullField 0 _ u)⟩

/-- The stage with admissible cuts is hereditary from the next direction on. -/
theorem isHereditary_sideStage : Stage.IsHereditary (sideStage S Y i) ((i : ℕ) + 1) := by
  intro d d' L L' σ τ c h hσ x
  obtain ⟨T, O, hO, hx, hT⟩ := hσ (c x)
  refine ⟨T, c ⁻¹' O, hO.preimage c.continuous, hx, fun {l} u hu ↦ ?_⟩
  have hcu : range (c.comp u) ⊆ O := by
    rintro _ ⟨y, rfl⟩
    exact hu ⟨y, rfl⟩
  exact ⟨Stage.IsValidChain.piece_succ (hT (c.comp u) hcu).1 (h.pullField u),
    (hT (c.comp u) hcu).2.piece (h.pullField u)⟩

/-- The families with the side condition having valid chains of admissible cuts near each
parameter are those of the stage which satisfy the side condition. -/
theorem locallyMarked_sidedWithin :
    Local.locallyMarked (sidedWithin S Y i) (Stage.fieldPullbacks D) =
      Local.Sub.inter (sideStage S Y i) (sideSub S) := by
  refine Local.Sub.ext fun {d L} σ ↦ ⟨fun h ↦ ⟨fun x ↦ ?_, ?_⟩, fun h x ↦ ?_⟩
  · obtain ⟨T, O, hO, hx, hT⟩ := h x
    exact ⟨T, O, hO, hx, fun u hu ↦ (hT u hu).1⟩
  · refine isLocalInParameter_sideSub S (l := L.unop.len) σ fun x ↦ ?_
    obtain ⟨T, O, hO, hx, hT⟩ := h x
    exact ⟨O, hO, hx, fun u hu ↦ (hT u hu).2⟩
  · obtain ⟨T, O, hO, hx, hT⟩ := h.1 x
    exact ⟨T, O, hO, hx, fun u hu ↦ ⟨hT u hu, mem_pull_sideSub S (l := L.unop.len) u h.2⟩⟩

variable (hY : Stage.IsHereditary Y i)

include hY in
/-- A member with the side condition has the chain without cuts. -/
theorem slabWithin_empty {d : Local.Index n} {L : SimplexCategoryᵒᵖ}
    {σ : ((Opens.fieldBord D).obj d).obj L} (h : (Local.Sub.inter Y (sideSub S)).Mem σ) :
    (slabWithin S Y i).Holds σ Cuts.CutChain.empty :=
  ⟨Stage.slabMarking_empty hY h.1, fun q hq ↦ absurd hq (Finset.notMem_empty q), h.2⟩

include hY in
/-- The stage contains `Y`. -/
theorem le_sideStage : Y ≤ sideStage S Y i := fun _ _ _ h ↦
  Local.le_locallyMarked (sidedMarking S Y i) (Stage.fieldPullbacks D) sidedMarking_pull
    (S := Cuts.CutChain.empty)
    ⟨(Stage.slabMarking_empty hY h).1, fun q hq ↦ absurd hq (Finset.notMem_empty q)⟩

include hY in
/-- **Stage locality.** Inside the families with the side condition a hereditary subdiagram
includes locally in the stage with admissible cuts. -/
theorem isLocal_le_sideStage
    (hle : Local.Sub.inter Y (sideSub S) ≤ Local.Sub.inter (sideStage S Y i) (sideSub S)) :
    Local.IsLocal (Local.Sub.homOfLE hle) := by
  revert hle
  rw [← locallyMarked_sidedWithin]
  intro hle
  refine Local.isLocal_le_locallyMarked (sidedInsertion S Y i) (Stage.fieldPullbacks D)
    (Local.Sub.inter Y (sideSub S)) Cuts.CutChain.empty (fun T ↦ Finset.empty_subset T.cuts)
    (slabWithin_empty hY) (fun L x ↦ ?_)
    (fun {d a b} u {_ T} h ↦ ⟨sidedMarking_pull u h.1, mem_pull_sideSub S u h.2⟩)
    fun {d a} σ T hT ↦ ?_
  · obtain ⟨⟨r, k⟩, σ, T, hσ⟩ := x
    exact Local.isLocal_of_unitIntervals (r := r) (k := k.unop) _ i
      (fun f g h₁ h₂ h₃ h₄ h ↦
        ⟨hY.isSpanMonotone σ f g h₁ h₂ h₃ h₄ h.1, (sideSub S).mem_app f hσ.2.2⟩)
      fun f hf ↦ ⟨Stage.mem_of_slabMarking hσ.1 f hf, (sideSub S).mem_app f hσ.2.2⟩
  · let σ' : StructuredFamily (fieldStructure D) _ _ ⦋a⦌ := σ
    let Reg : ℚ × ℚ → Prop := fun q ↦
      Cuts.IsRegularCut σ'.family i q ∧ IsAdmissibleCut S σ' i q
    have hiff : ∀ T' : Cuts.CutChain, (sidedWithin S Y i).Holds σ T' ↔
        Cuts.IsValid Reg (Stage.slabCondition Y i σ') (σ'.family.intervals i) T' := fun T' ↦
      ⟨fun h ↦ ⟨h.1.1.placed, fun q hq ↦ ⟨h.1.1.regular q hq, h.1.2 q hq⟩, h.1.1.fine⟩,
        fun h ↦ ⟨⟨⟨h.placed, fun q hq ↦ (h.regular q hq).1, h.fine⟩,
          fun q hq ↦ (h.regular q hq).2⟩, hT.2⟩⟩
    have key := Cuts.isContractible_nerve_valid (Reg := Reg) (I := σ'.family.intervals i)
      (fun _ hq _ _ hq₂ ↦ ⟨hq.1.mono le_rfl hq₂, hq.2.mono le_rfl hq₂⟩)
      (Stage.isSpanMonotone_slabCondition (Y := Y) (i₀ := i) σ') ⟨T, (hiff T).1 hT⟩
    have e : {T' | Cuts.IsValid Reg (Stage.slabCondition Y i σ') (σ'.family.intervals i) T'} =
        {T' | (sidedWithin S Y i).Holds σ T'} := Set.ext fun T' ↦ (hiff T').symm
    rw [e] at key
    exact key

variable (S Y) in
/-- The tower of stages with admissible cuts, constant from `n` on. -/
def sideTower (j : ℕ) : Local.Sub (Opens.fieldBord D) := match j with
  | 0 => Y
  | j + 1 => if h : j < n then sideStage S (sideTower j) ⟨j, h⟩ else sideTower j

/-- A member of the tower below `n` is followed by its stage. -/
theorem sideTower_succ {j : ℕ} (hj : j < n) :
    sideTower S Y (j + 1) = sideStage S (sideTower S Y j) ⟨j, hj⟩ :=
  dif_pos hj

/-- The members of the tower are hereditary from their direction on. -/
theorem isHereditary_sideTower (hY : Stage.IsHereditary Y 0) (j : ℕ) (hj : j ≤ n) :
    Stage.IsHereditary (sideTower S Y j) j := by
  cases j with
  | zero => exact hY
  | succ j =>
    rw [sideTower_succ hj]
    exact isHereditary_sideStage (i := ⟨j, hj⟩)

/-- The first member lies in the others. -/
theorem le_sideTower (hY : Stage.IsHereditary Y 0) (j : ℕ) (hj : j ≤ n) :
    Y ≤ sideTower S Y j := by
  induction j with
  | zero => exact fun _ _ _ h ↦ h
  | succ j ih =>
    rw [sideTower_succ hj]
    exact fun _ _ _ h ↦ le_sideStage (i := ⟨j, hj⟩) (isHereditary_sideTower hY j (by omega)) _
      (ih (by omega) _ h)

/-- Membership in the members of the tower is decided near each parameter. -/
theorem isLocalInParameter_sideTower (hY : Tower.IsLocalInParameter Y) :
    ∀ j, Tower.IsLocalInParameter (sideTower S Y j) := by
  intro j
  induction j with
  | zero => exact @hY
  | succ j ih =>
    rcases lt_or_ge j n with hj | hj
    · rw [sideTower_succ hj]
      exact fun _ h ↦ Local.IsLocallyMarked.of_locally h
    · rw [show sideTower S Y (j + 1) = sideTower S Y j from dif_neg (not_lt.2 hj)]
      exact @ih

/-- **The tower.** Inside the families with the side condition the first member includes locally
in the others. -/
theorem isLocal_le_sideTower (hY : Stage.IsHereditary Y 0) (j : ℕ) (hj : j ≤ n)
    (hle : Local.Sub.inter Y (sideSub S) ≤ Local.Sub.inter (sideTower S Y j) (sideSub S)) :
    Local.IsLocal (Local.Sub.homOfLE hle) := by
  induction j with
  | zero =>
    have : IsIso (Local.Sub.homOfLE hle) :=
      inferInstanceAs (IsIso (CategoryStruct.id (Local.Sub.inter Y (sideSub S)).toDiagram))
    exact Local.isLocal_of_isIso _
  | succ j ih =>
    revert hle
    rw [sideTower_succ hj]
    intro hle
    have hj' := Nat.le_of_succ_le hj
    have hs := isHereditary_sideTower (S := S) hY j hj'
    have hle₁ : Local.Sub.inter Y (sideSub S) ≤ Local.Sub.inter (sideTower S Y j) (sideSub S) :=
      fun _ _ _ h ↦ ⟨le_sideTower hY j hj' _ h.1, h.2⟩
    have hle₂ : Local.Sub.inter (sideTower S Y j) (sideSub S) ≤
        Local.Sub.inter (sideStage S (sideTower S Y j) ⟨j, hj⟩) (sideSub S) :=
      fun _ _ _ h ↦ ⟨le_sideStage (i := ⟨j, hj⟩) hs _ h.1, h.2⟩
    have h := (ih hj' hle₁).comp (isLocal_le_sideStage (i := ⟨j, hj⟩) hs hle₂)
    rw [Local.Sub.homOfLE_comp] at h
    exact h

end CobordismProgram.Excision
