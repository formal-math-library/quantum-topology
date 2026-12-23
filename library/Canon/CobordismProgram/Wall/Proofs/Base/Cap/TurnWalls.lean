import Canon.CobordismProgram.Wall.Proofs.Base.Cap.Turn
import Canon.CobordismProgram.Wall.Proofs.Halves.HalfTilt

/-!
# Turned bordisms with walls

Where the position `k` vanishes, suppose that the vector of the index `k` raises it and moves no
time.  Turned, the position is the coordinate of the wall, negated, and the vector, negated, the
last: so it crosses the wall transversally towards the positive side.  If moreover the last time at
the index `k` vanishes there, a half turns into the half of the sliced walls.

## Main definitions

* `CobordismProgram.Walls.IsRisingAt k e v`: a vector raising the position `k` where it vanishes.

## Main results

* `CobordismProgram.Walls.turnSliced_mem_slicedWallSub`: sliced bordisms turn into sliced walls.
* `CobordismProgram.Walls.turnSliced_mem`: sliced bordisms in a half turn into the half with walls.
* `CobordismProgram.Walls.turnTilted_mem_wallFrames`: framed ones turn into the frames with
  walls.
-/

open CategoryTheory Simplicial Opposite Set HigherCat Canon.Bordism
open CobordismLow (Local.Index)
open CobordismLow.Opens (fieldBord value)
open CobordismGeneral.Slices (slicedType)
open CobordismGeneral.Values (halfSub timeSign timeSign_self timeSign_of_ne)

noncomputable section

namespace CobordismProgram.Walls

variable {k n : ℕ}

/-- Where the position `k` of a place vanishes, the vector raises it and moves no time. -/
def IsRisingAt (k : ℕ) (e v : Ambient n) : Prop :=
  e.1 k = 0 → 0 < v.1 k ∧ v.2 = 0

/-- A turned point is on the wall where the position `k` vanished. -/
theorem wallCoord_symm_turn (e : Ambient n) :
    wallCoord e = -((turnPositions k).symm.place n e).1 k := by
  conv_lhs => rw [← (turnPositions k).place_symm_place e]
  exact turnPositions_place_zero _

/-- The turned vector, negated, points from the wall to the positive side. -/
theorem wallCoord_neg_turn (v : Ambient n) :
    wallCoord (-(turnPositions k).place n v) = v.1 k := by
  change -((turnPositions k).place n v).1 0 = _
  rw [turnPositions_place_zero, neg_neg]

/-- A family crossed at the wall by vectors which leave it and move no time is transverse. -/
theorem isTransverse_of_exists {m l : ℕ} {g : Fin n → ℕ} {σ : BordismFamily n m g l}
    (h : ∀ p ∈ σ.total, wallCoord p.1 = 0 →
      ∃ e ∈ verticalTangent σ.total p, wallCoord e ≠ 0 ∧ e.2 = 0) : IsTransverse σ :=
  fun p hp h0 ↦
    let ⟨e, he, hne, ht⟩ := h p hp h0
    ⟨⟨e, he, hne⟩, fun _ _ _ ↦ ⟨e, he, hne, fun _ _ ↦ congrFun ht _⟩⟩

/-- The exchanged index of the last is the height. -/
theorem heightSwap_last : heightSwap k (Fin.last (k + 1)) = heightIndex k :=
  Equiv.swap_apply_right _ _

/-- The last vector of a turned sliced value. -/
theorem turnedValue_fst_last (x : (slicedType (k + 1)).Value) :
    (turnedValue k x).1 (Fin.last (k + 1)) = -x.1 (heightIndex k) := by
  change timeSign (Fin.last (k + 1)) (Fin.last (k + 1)) • x.1 (heightSwap k _) = _
  rw [timeSign_self, neg_one_smul, heightSwap_last]

/-- The last time of a turned sliced value. -/
theorem turnedValue_snd_last (x : (slicedType (k + 1)).Value) :
    (turnedValue k x).2.1 (Fin.last (k + 1)) = -x.2.1 (heightIndex k) := by
  change timeSign (Fin.last (k + 1)) (Fin.last (k + 1)) * x.2.1 (heightSwap k _) = _
  rw [timeSign_self, neg_one_mul, heightSwap_last]

/-- The height of a turned sliced value. -/
theorem turnedValue_snd_height (x : (slicedType (k + 1)).Value) :
    (turnedValue k x).2.1 (heightIndex k) = x.2.1 (Fin.last (k + 1)) := by
  change timeSign (Fin.last (k + 1)) _ * x.2.1 (heightSwap k _) = _
  rw [timeSign_of_ne _ (Fin.castSucc_ne_last _), one_mul, heightSwap_heightIndex]

/-- The earlier times of a turned sliced value. -/
theorem turnedValue_snd_castSucc (x : (slicedType (k + 1)).Value) (a : Fin k) :
    (turnedValue k x).2.1 a.castSucc.castSucc = x.2.1 a.castSucc.castSucc := by
  change timeSign (Fin.last (k + 1)) _ * x.2.1 (heightSwap k _) = _
  rw [timeSign_of_ne _ (Fin.castSucc_ne_last _), one_mul, heightSwap,
    Equiv.swap_apply_of_ne_of_ne (fun e ↦ Fin.castSucc_ne_last a (Fin.castSucc_injective _ e))
      (Fin.castSucc_ne_last _)]

/-- A point on the wall comes from one where the position `k` vanishes. -/
theorem oldPoint_fst_eq_zero {D : FieldType n} {m : ℕ} {g : Fin n → ℕ} {a : SimplexCategory}
    {σ : StructuredFamily (fieldStructure D) m g a}
    (q : ((turnPositions k).movedStructured σ).family.total) (hq : wallCoord q.1.1 = 0) :
    ((turnPositions k).oldPoint q : σ.family.total).1.1.1 k = 0 := by
  rw [wallCoord_symm_turn (k := k), neg_eq_zero] at hq
  exact hq

/-- **Sliced bordisms turn into sliced walls**, where the vector of the index `k` rises. -/
theorem turnSliced_mem_slicedWallSub {d : Local.Index (k + 1)} {L : SimplexCategoryᵒᵖ}
    (σ : StructuredFamily (fieldStructure (slicedType (k + 1))) (Bridge.toCanonGamma.obj d.1).card
      (fun i ↦ (d.2.unop i).len) L.unop)
    (h : ∀ p : σ.family.total, IsRisingAt k p.1.1 ((value σ p).1 (heightIndex k))) :
    (slicedWallSub (k + 1)).Mem (((turnSliced k).app d).app L σ) := by
  let τ : StructuredFamily (fieldStructure (slicedType (k + 1))) _ (fun i ↦ (d.2.unop i).len)
    L.unop := ((turnSliced k).app d).app L σ
  have hwall : ∀ q : τ.family.total, wallCoord q.1.1 = 0 →
      0 < wallCoord ((value τ q).1 (Fin.last (k + 1))) ∧
        ((value τ q).1 (Fin.last (k + 1))).2 = 0 := fun q hq ↦ by
    obtain ⟨h₁, h₂⟩ := h _ (oldPoint_fst_eq_zero q hq)
    have e : (value τ q).1 (Fin.last (k + 1)) = -(turnPositions k).place (k + 1)
        ((value σ ((turnPositions k).oldPoint q)).1 (heightIndex k)) := turnedValue_fst_last _
    rw [e, wallCoord_neg_turn]
    refine ⟨h₁, ?_⟩
    change -((value σ ((turnPositions k).oldPoint q)).1 (heightIndex k)).2 = 0
    rw [h₂, neg_zero]
  refine ⟨isTransverse_of_exists fun p hp h0 ↦ ?_, fun q hq ↦ (hwall q hq).1, fun _ ↦ trivial⟩
  obtain ⟨h₁, h₂⟩ := hwall ⟨p, hp⟩ h0
  exact ⟨_, ((τ.str : TangentField (slicedType (k + 1)) τ.family.total).isAdmissible
    ⟨p, hp⟩).1.le (Submodule.subset_span (mem_range_self _)), h₁.ne', h₂⟩

/-- **A half turns into the half of sliced walls**, where the vector of the index `k` rises and
its last time vanishes where the position `k` does. -/
theorem turnSliced_mem {d : Local.Index (k + 1)} {L : SimplexCategoryᵒᵖ} {ε : ℝ}
    (σ : StructuredFamily (fieldStructure (slicedType (k + 1))) (Bridge.toCanonGamma.obj d.1).card
      (fun i ↦ (d.2.unop i).len) L.unop)
    (hhalf : ∀ p, (value σ p).2 ∈ CobordismGeneral.Values.halfTimes k ε)
    (h : ∀ p : σ.family.total, IsRisingAt k p.1.1 ((value σ p).1 (heightIndex k)))
    (hb : ∀ p : σ.family.total, p.1.1.1 k = 0 → (value σ p).2.1 (heightIndex k) = 0) :
    (slicedWallSubOn (InWallHalf ε)).Mem (((turnSliced k).app d).app L σ) := by
  obtain ⟨htr, hin, -⟩ := turnSliced_mem_slicedWallSub σ h
  refine ⟨htr, hin, fun q ↦ (inWallHalf_iff ε _ _).2 ?_⟩
  let τ : StructuredFamily (fieldStructure (slicedType (k + 1))) _ (fun i ↦ (d.2.unop i).len)
    L.unop := ((turnSliced k).app d).app L σ
  let y := value σ ((turnPositions k).oldPoint (q : τ.family.total))
  change 0 < ε * (turnedValue k _).2.1 _ ∨ (∃ a : Fin k, (turnedValue k _).2.1 _ ≠ 0) ∨
    (_ ∧ (turnedValue k _).2.1 _ ≠ 0)
  simp only [turnedValue_snd_height, turnedValue_snd_last, turnedValue_snd_castSucc, neg_ne_zero]
  rcases (hhalf ((turnPositions k).oldPoint q) : y.2 ∈ CobordismGeneral.Values.halfTimes k ε)
    with hlt | ⟨i, hi⟩
  · exact Or.inl hlt
  · induction i using Fin.lastCases with
    | last =>
      exact Or.inr (Or.inr
        ⟨fun hq ↦ hi (hb _ (oldPoint_fst_eq_zero (q : τ.family.total) hq)), hi⟩)
    | cast a => exact Or.inr (Or.inl ⟨a, hi⟩)

/-- **Framed bordisms turn into frames with walls**, where the last vector rises. -/
theorem turnTilted_mem_wallFrames {d : Local.Index (k + 1)} {L : SimplexCategoryᵒᵖ}
    (σ : StructuredFamily (fieldStructure (frameType (k + 1) (k + 1)))
      (Bridge.toCanonGamma.obj d.1).card (fun i ↦ (d.2.unop i).len) L.unop)
    (h : ∀ p : σ.family.total, IsRisingAt k p.1.1 (value σ p (Fin.last k))) :
    (wallFrames k).Mem (((turnTilted k).app d).app L σ) := by
  let τ : StructuredFamily (fieldStructure (frameType (k + 1) (k + 1))) _
    (fun i ↦ (d.2.unop i).len) L.unop := ((turnTilted k).app d).app L σ
  have hwall : ∀ q : τ.family.total, wallCoord q.1.1 = 0 →
      0 < wallCoord (value τ q (Fin.last k)) ∧ (value τ q (Fin.last k)).2 = 0 := fun q hq ↦ by
    rw [wallCoord_symm_turn (k := k), neg_eq_zero] at hq
    obtain ⟨h₁, h₂⟩ := h ((turnPositions k).oldPoint q) hq
    have e : value τ q (Fin.last k) =
        -(turnPositions k).place (k + 1)
          (value σ ((turnPositions k).oldPoint q) (Fin.last k)) := by
      change timeSign (Fin.last k) (Fin.last k) • (turnPositions k).place (k + 1)
        (value σ _ (Fin.last k)) = _
      rw [timeSign_self, neg_one_smul]
    rw [e, wallCoord_neg_turn]
    refine ⟨h₁, ?_⟩
    change -(value σ ((turnPositions k).oldPoint q) (Fin.last k)).2 = 0
    rw [h₂, neg_zero]
  refine ⟨isTransverse_of_exists fun p hp h0 ↦ ?_, fun q hq ↦ (hwall q hq).1⟩
  obtain ⟨h₁, h₂⟩ := hwall ⟨p, hp⟩ h0
  exact ⟨_, ((τ.str : TangentField (frameType (k + 1) (k + 1)) τ.family.total).isAdmissible
    ⟨p, hp⟩).2 _, h₁.ne', h₂⟩

end CobordismProgram.Walls
