import Canon.CobordismLow.Structured.Proofs.Cuts.Valid
import Canon.CobordismLow.Structured.Proofs.Opens.Fields
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.AgreeAt
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.TimePullback

/-!
# Bordisms with fields with cuts inserted

Placed cuts which are regular on a family of bordisms are made intervals of the family, in all
directions at once.  The same manifolds with the same fields form a family over the larger grid,
from which the first one is got back by deleting the cuts, naturally in labels, intervals and
parameters and in forgetting cuts.

## Main definitions

* `CobordismLow.Cuts.IsRegularCut`, `IsInsertable`.
* `CobordismLow.Cuts.insertBordism`, `insertField`.

## Main results

* `CobordismLow.Cuts.insertField_reindex_delete`, `insertField_reindex`.
-/

open CategoryTheory Set Canon Canon.Bordism

namespace CobordismLow.Cuts

variable {n m m' : ℕ} {k k' : Fin n → ℕ} {l : ℕ} {a b : SimplexCategory} {D : FieldType n}

/-- At the points over a cut the members submerse onto the times from the direction of the cut. -/
def IsRegularCut (σ : BordismFamily n m k l) (i : Fin n) (c : ℚ × ℚ) : Prop :=
  ∀ p ∈ σ.total, p.1.2 i ∈ Icc (c.1 : ℝ) c.2 →
    SurjectsOntoTimesFrom (verticalTangent σ.total p) i

/-- A cut inside a regular one is regular. -/
theorem IsRegularCut.mono {σ : BordismFamily n m k l} {i : Fin n} {c d : ℚ × ℚ}
    (h : IsRegularCut σ i c) (h₁ : c.1 ≤ d.1) (h₂ : d.2 ≤ c.2) : IsRegularCut σ i d :=
  fun p hp hd => h p hp ⟨(Rat.cast_le.2 h₁).trans hd.1, hd.2.trans (Rat.cast_le.2 h₂)⟩

/-- The chain without cuts. -/
def CutChain.empty : CutChain := ⟨∅, by simp, by simp⟩

/-- One chain in one direction and none in the others. -/
def single (i : Fin n) (S : CutChain) (j : Fin n) : CutChain :=
  if j = i then S else CutChain.empty

/-- The chain of the direction. -/
theorem single_self (i : Fin n) (S : CutChain) : single i S i = S := if_pos rfl

/-- A cut of one chain in one direction is a cut of the chain in that direction. -/
theorem mem_single {i j : Fin n} {S : CutChain} {c : ℚ × ℚ} :
    c ∈ (single i S j).cuts ↔ j = i ∧ c ∈ S.cuts := by
  unfold single
  split_ifs with h <;> simp [h, CutChain.empty]

/-- Forgetting cuts in one direction forgets cuts. -/
theorem single_subset {i : Fin n} {S S' : CutChain} (h : S'.cuts ⊆ S.cuts) (j : Fin n) :
    (single i S' j).cuts ⊆ (single i S j).cuts :=
  fun _ hc => mem_single.2 ⟨(mem_single.1 hc).1, h (mem_single.1 hc).2⟩

/-- Cuts which may be inserted: placed and regular. -/
structure IsInsertable (σ : BordismFamily n m k l) (S : Fin n → CutChain) : Prop where
  /-- The cuts are placed among the intervals of their direction. -/
  placed : ∀ i, IsPlacedChain (σ.intervals i) (S i)
  /-- The cuts are regular. -/
  regular : ∀ i, ∀ c ∈ (S i).cuts, IsRegularCut σ i c

variable {S S' : Fin n → CutChain}

/-- Cuts in one direction may be inserted when they are placed and regular. -/
theorem isInsertable_single {σ : BordismFamily n m k l} {i : Fin n} {T : CutChain}
    (hp : IsPlacedChain (σ.intervals i) T) (hr : ∀ c ∈ T.cuts, IsRegularCut σ i c) :
    IsInsertable σ (single i T) := by
  constructor <;> intro j c hj <;> obtain ⟨rfl, hc⟩ := mem_single.1 hj
  exacts [hp c hc, hr c hc]

/-- The level after insertion. -/
noncomputable abbrev insertLevel (σ : BordismFamily n m k l) (S : Fin n → CutChain) :
    Fin n → ℕ :=
  fun i => insertCount (σ.intervals i) (S i)

/-- Deleting the inserted cuts, direction by direction. -/
noncomputable def deleteMap (σ : BordismFamily n m k l) (S : Fin n → CutChain) (i : Fin n) :
    Fin (k i + 1) →o Fin (insertLevel σ S i + 1) :=
  insertDelete (σ.intervals i) (S i)

section Insert

variable (σ : BordismFamily n m k l) (h : IsInsertable σ S)

/-- The grid with the cuts inserted. -/
noncomputable def insertGrid : IntervalGrid (insertLevel σ S) l :=
  fun i => insertedFamily (h.placed i)

/-- Inserting cuts keeps the box. -/
theorem box_insertGrid : (insertGrid σ h).box = σ.intervals.box := by
  ext q
  refine forall_congr' fun i => ?_
  have h₀ := isPullback_insertDelete (h.placed i) 0 q.2
  have h₁ := isPullback_insertDelete (h.placed i) (Fin.last _) q.2
  rw [insertDelete_zero] at h₀
  rw [insertDelete_last] at h₁
  rw [h₀.1, h₁.2]
  rfl

/-- A family with cuts inserted. -/
noncomputable def insertBordism : BordismFamily n m (insertLevel σ S) l where
  intervals := insertGrid σ h
  part := σ.part
  isBordismFamily β :=
    { mem_box := fun p hp => box_insertGrid σ h ▸ (σ.isBordismFamily β).mem_box p hp
      exists_chart := (σ.isBordismFamily β).exists_chart
      isClosed := fun p hp hbox =>
        (σ.isBordismFamily β).isClosed p hp (box_insertGrid σ h ▸ hbox)
      proper := fun K hK hKI => (σ.isBordismFamily β).proper K hK (box_insertGrid σ h ▸ hKI)
      bounded := (σ.isBordismFamily β).bounded
      submersive := fun p hp i j hij => by
        rcases insertedFamily_cases (h.placed i) j with ⟨j', h₁, h₂⟩ | ⟨c, hc, hcs⟩
        · refine (σ.isBordismFamily β).submersive p hp i j' ?_
          simpa [insertGrid, h₁, h₂] using hij
        · rw [BordismFamily.verticalTangent_part (a := SimplexCategory.mk l) σ hp]
          refine h.regular i c (mem_insideCuts.1 hc).1 p (mem_iUnion.2 ⟨β, hp⟩) ?_
          simpa [insertGrid, (hcs p.2).1, (hcs p.2).2] using hij }
  disjoint := σ.disjoint

end Insert

/-- A family with fields with cuts inserted. -/
noncomputable def insertField (σ : StructuredFamily (fieldStructure D) m k a)
    (h : IsInsertable σ.family S) :
    StructuredFamily (fieldStructure D) m (insertLevel σ.family S) a :=
  ⟨insertBordism σ.family h, σ.str⟩

/-- The maps of indices between families with cuts inserted, direction by direction. -/
noncomputable def insertedMap {σ : BordismFamily n m k l} {l' : ℕ}
    {τ : BordismFamily n m' k' l'} {u : TopologicalSimplex l' → TopologicalSimplex l}
    {g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)}
    (hI : ∀ i, IsPullback (σ.intervals i) (τ.intervals i) u (g i)) (h : IsInsertable σ S)
    (hS : ∀ i, (S' i).cuts ⊆ (S i).cuts) (i : Fin n) :
    Fin (insertLevel τ S' i + 1) →o Fin (insertLevel σ S i + 1) :=
  insertMap (hI i) (h.placed i) (hS i)

/-- The intervals of a reindexed family are pulled back. -/
theorem isPullback_intervals_reindex (σ : BordismFamily n m k b.len)
    (φ : Fin m → Option (Fin m')) (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (f : a ⟶ b)
    (i : Fin n) :
    IsPullback (σ.intervals i) ((σ.reindex φ g f).intervals i) (TopologicalSimplex.map f) (g i) :=
  isPullback_reindex (σ.intervals i) (g i) f

/-- A family with inserted cuts gives back the family when they are deleted. -/
theorem insertField_reindex_delete (σ : StructuredFamily (fieldStructure D) m k a)
    (h : IsInsertable σ.family S) :
    (insertField σ h).reindex some (deleteMap σ.family S) (𝟙 a) = σ := by
  have hI : (insertBordism σ.family h).intervals.reindex (deleteMap σ.family S) (𝟙 a) =
      σ.family.intervals := by
    funext i
    have hd := isPullback_insertDelete (h.placed i)
    refine IntervalFamily.ext (funext fun j => funext fun s => ?_)
      (funext fun j => funext fun s => ?_)
    · change (insertedFamily (h.placed i)).lo (insertDelete _ _ j)
        (TopologicalSimplex.map (𝟙 a) s) = _
      simp only [TopologicalSimplex.map_id, ContinuousMap.id_apply]
      exact (hd j s).1.symm
    · change (insertedFamily (h.placed i)).hi (insertDelete _ _ j)
        (TopologicalSimplex.map (𝟙 a) s) = _
      simp only [TopologicalSimplex.map_id, ContinuousMap.id_apply]
      exact (hd j s).2.symm
  refine StructuredFamily.eq_of_agreeAt hI fun p hp => ?_
  have h₁ := StructuredFamily.agreeAt_reindex (insertField σ h) (deleteMap σ.family S) (𝟙 a)
    (p := p) hp
  have h₂ : (insertField σ h).AgreeAt (p.1, TopologicalSimplex.map (𝟙 a) p.2) σ
      (p.1, TopologicalSimplex.map (𝟙 a) p.2) := ⟨fun _ => Iff.rfl, fun _ _ => rfl⟩
  simpa using h₁.trans h₂

/-- Inserting cuts is natural in labels, intervals and parameters and in forgetting cuts. -/
theorem insertField_reindex (σ : StructuredFamily (fieldStructure D) m k b)
    (h : IsInsertable σ.family S) (φ : Fin m → Option (Fin m'))
    (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (f : a ⟶ b)
    (h' : IsInsertable (σ.reindex φ g f).family S') (hS : ∀ i, (S' i).cuts ⊆ (S i).cuts) :
    (insertField σ h).reindex φ
        (insertedMap (isPullback_intervals_reindex σ.family φ g f) h hS) f =
      insertField (σ.reindex φ g f) h' := by
  have hI : (insertBordism σ.family h).intervals.reindex
      (insertedMap (isPullback_intervals_reindex σ.family φ g f) h hS) f =
      (insertBordism (σ.reindex φ g f).family h').intervals := by
    funext i
    have hi := isPullback_insertMap (isPullback_intervals_reindex σ.family φ g f i) (h.placed i)
      (h'.placed i) (hS i)
    exact IntervalFamily.ext (funext fun j => funext fun s => (hi j s).1.symm)
      (funext fun j => funext fun s => (hi j s).2.symm)
  have hbox := (congrArg IntervalGrid.box hI).trans (box_insertGrid _ h')
  refine StructuredFamily.eq_of_value_eq
    (BordismFamily.ext hI (funext fun β => Set.ext fun p => ?_)) fun _ _ _ => rfl
  exact and_congr_left' (Iff.of_eq (congrArg (timeParam p ∈ ·) hbox))

/-- Deleting commutes with the maps between families with cuts inserted. -/
theorem insertedMap_comp_deleteMap {σ : BordismFamily n m k l} {l' : ℕ}
    {τ : BordismFamily n m' k' l'} {u : TopologicalSimplex l' → TopologicalSimplex l}
    {g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)}
    (hI : ∀ i, IsPullback (σ.intervals i) (τ.intervals i) u (g i)) (h : IsInsertable σ S)
    (hS : ∀ i, (S' i).cuts ⊆ (S i).cuts) (i : Fin n) :
    (insertedMap hI h hS i).comp (deleteMap τ S' i) = (deleteMap σ S i).comp (g i) :=
  insertMap_comp_insertDelete (hI i) (h.placed i) (hS i)

/-- In the inserted family the spans of neighbouring intervals satisfy the condition of a fine
chain. -/
theorem IsFine.neighbours {k l : ℕ} {I : IntervalFamily k l} {T : CutChain}
    {P : SpanCondition l} (hf : IsFine P I T) (h : IsPlacedChain I T)
    {i j : Fin (insertCount I T + 1)} (hij : i ≤ j) (hji : (j : ℕ) ≤ i + 1) :
    P ((Cuts.insertedFamily h).lo i) ((Cuts.insertedFamily h).hi j) := by
  refine hf _ _ (slotKey_insertEnum_le.2 hij) fun c hc => ?_
  obtain ⟨x, hx⟩ := (insertEnum I T).surjective (Sum.inr c)
  rw [← hx, lt_iff_not_ge, lt_iff_not_ge, slotKey_insertEnum_le, slotKey_insertEnum_le,
    Fin.le_def, Fin.le_def] at hc
  omega

end CobordismLow.Cuts
