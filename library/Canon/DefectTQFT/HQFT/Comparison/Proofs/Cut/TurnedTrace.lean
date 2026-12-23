/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.FirstFlips
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.OpenTrace
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.Transfer

/-!
# The cut sum of a layering between flips of its first stage

In a layering between disjoint flips of its first stage and the same flips undone, the steps in the
middle are those of the given layering, and each of the two outer runs weighs by the product of its
flips on the colours of its ends.  So the open runs of the whole layering are,
between the colours of the two ends, a product of a turn, the runs of the given layering and a
turn back.

## Main definitions

* `FieldTheoryResults.CutBook.firstFlip`, `FieldTheoryResults.CutBook.midFlip`, `FieldTheoryResults.CutBook.lastFlip`: the flips
  of the three segments.
* `FieldTheoryResults.CutBook.turnStep`, `FieldTheoryResults.CutBook.turnBackStep`: the two outer products.

## Main results

* `FieldTheoryResults.CutBook.stepAt_middle`: the middle steps are those of the given layering.
* `FieldTheoryResults.CutBook.sum_turnedRuns`: the open runs of the layering between the flips.
-/

open Function Set
open scoped Classical

universe w'

noncomputable section

namespace FieldTheoryResults.CutBook

open DefectTQFT DefectTQFT.TetraSystem DefectTQFT.SurgeryHQFT DefectTQFT.SurgeryHQFT.OpenBook
open FieldTheoryResults.RimSystem
open StateSum (TetWeights stepSum)

section Compare

variable {Y : Type} [TopologicalSpace Y] {U : Set Y} {μ₁ μ₂ : Y → Y} {L₁ : Layering Y U μ₁}
  {L₂ : Layering Y U μ₂} {k : Fin L₁.flips} {j : Fin L₂.flips}

/-- Flips with one order and the same colours at their triangles have the same colours. -/
theorem flipColours_eq {α : Type*} {σ₁ τ₁ : Fin L₁.size → α} {σ₂ τ₂ : Fin L₂.size → α}
    (ho : L₁.order k = L₂.order j)
    (h : ∀ b, σ₁ (L₁.pair k b) = σ₂ (L₂.pair j b) ∧ τ₁ (L₁.pair k b) = τ₂ (L₂.pair j b)) :
    L₁.flipColours k σ₁ τ₁ = L₂.flipColours j σ₂ τ₂ := funext fun l => by
  rcases eq_lowerFace_or_eq_upperFace (L₂.order j) l with ⟨b, rfl⟩ | ⟨b, rfl⟩
  · rw [L₂.flipColours_lowerFace, ← ho, L₁.flipColours_lowerFace, (h b).1]
  · rw [L₂.flipColours_upperFace, ← ho, L₁.flipColours_upperFace, (h b).2]

variable {K : Type*} [Field K] {I I₀ : Type*} (gp gn : TetWeights K I I₀) (dim : I → K)

/-- Flips of one sign and one order have the same weights. -/
theorem flipWeight_eq (hp : L₁.positive k = L₂.positive j) (ho : L₁.order k = L₂.order j)
    (C : Fin 4 → (Fin 3 → I) × I₀) :
    L₁.flipWeight gp gn dim k C = L₂.flipWeight gp gn dim j C := by
  simp only [Layering.flipWeight, hp, ho]

end Compare

variable {Y : Type} [MetricSpace Y] {U : Set Y} {μ : Y → Y} {L : Layering Y U μ} {m : ℕ}
  (F : L.FirstFlips m) (cover : ∀ p, ∃ i q, L.tri 0 i q = p) (e : Y ≃ₜ Y)
  (he : ∀ p, μ p = e p) (hU : ∀ p, e p ∈ U ↔ p ∈ U)

/-- A flip before the layering. -/
def firstFlip (g : Fin m) : Fin (F.layering cover e he hU).flips :=
  Fin.castAdd (L.flips + m) g

/-- A flip of the layering between. -/
def midFlip (j : Fin L.flips) : Fin (F.layering cover e he hU).flips :=
  Fin.natAdd m (Fin.castAdd m j)

/-- A flip undone after the layering. -/
def lastFlip (g : Fin m) : Fin (F.layering cover e he hU).flips :=
  Fin.natAdd m (Fin.natAdd L.flips g)

theorem pair_firstFlip (g : Fin m) (b : Bool) :
    (F.layering cover e he hU).pair (firstFlip F cover e he hU g) b = F.pair g b := by
  show F.flipPair (Fin.castAdd (L.flips + m) g) b = _
  simp [Layering.FirstFlips.flipPair]

theorem pair_midFlip (j : Fin L.flips) (b : Bool) :
    (F.layering cover e he hU).pair (midFlip F cover e he hU j) b = L.pair j b := by
  show F.flipPair (Fin.natAdd m (Fin.castAdd m j)) b = _
  simp [Layering.FirstFlips.flipPair]

theorem pair_lastFlip (g : Fin m) (b : Bool) :
    (F.layering cover e he hU).pair (lastFlip F cover e he hU g) b = L.closing.symm (F.pair g b)
      := by
  show F.flipPair (Fin.natAdd m (Fin.natAdd L.flips g)) b = _
  simp [Layering.FirstFlips.flipPair]

theorem order_midFlip (j : Fin L.flips) :
    (F.layering cover e he hU).order (midFlip F cover e he hU j) = L.order j := by
  show F.flipOrder (Fin.natAdd m (Fin.castAdd m j)) = _
  simp [Layering.FirstFlips.flipOrder]

theorem positive_midFlip (j : Fin L.flips) :
    (F.layering cover e he hU).positive (midFlip F cover e he hU j) = L.positive j := by
  show F.flipPositive (Fin.natAdd m (Fin.castAdd m j)) = _
  simp [Layering.FirstFlips.flipPositive]

variable {K : Type*} [Field K] {I I₀ : Type*} (gp gn : TetWeights K I I₀) (dim : I → K)

/-- **The middle steps** are those of the given layering. -/
theorem stepAt_middle {j : ℕ} (hj : j < L.flips) (σ σ' : Fin L.size → (Fin 3 → I) × I₀) :
    (F.layering cover e he hU).stepAt ((F.layering cover e he hU).flipWeight gp gn dim) (m + j) σ
      σ' =
      L.stepAt (L.flipWeight gp gn dim) j σ σ' := by
  have hk : m + j < (F.layering cover e he hU).flips := show m + j < m + (L.flips + m) by omega
  refine (dif_pos hk).trans (Eq.trans ?_ (dif_pos hj).symm)
  show (F.layering cover e he hU).transfer ((F.layering cover e he hU).flipWeight gp gn dim)
    (midFlip F cover e he hU ⟨j, hj⟩) σ σ' =
    L.transfer (L.flipWeight gp gn dim) ⟨j, hj⟩ σ σ'
  have hkeep : ∀ i, (F.layering cover e he hU).Keeps (midFlip F cover e he hU ⟨j, hj⟩) i ↔ L.Keeps
    ⟨j, hj⟩ i := fun i =>
    forall_congr' fun b => not_congr
      ⟨fun h => (pair_midFlip F cover e he hU ⟨j, hj⟩ b).symm.trans h,
        fun h => (pair_midFlip F cover e he hU ⟨j, hj⟩ b).trans h⟩
  by_cases hc : ∀ i, L.Keeps ⟨j, hj⟩ i → σ' i = σ i
  · refine (if_pos fun i hi => hc i ((hkeep i).1 hi)).trans (Eq.trans ?_ (if_pos hc).symm)
    refine (flipWeight_eq gp gn dim (positive_midFlip F cover e he hU _)
      (order_midFlip F cover e he hU _) _).trans (congrArg _ ?_)
    exact flipColours_eq (order_midFlip F cover e he hU _) fun b =>
      ⟨congrArg σ (pair_midFlip F cover e he hU _ b),
        congrArg σ' (pair_midFlip F cover e he hU _ b)⟩
  · exact (if_neg fun h => hc fun i hi => h i ((hkeep i).2 hi)).trans (if_neg hc).symm

/-- The product of the first flips on the colours before and after them. -/
def turnStep (σ x : Fin (F.layering cover e he hU).size → (Fin 3 → I) × I₀) : K :=
  if ∀ i, (∀ g b, F.pair g b ≠ i) → x i = σ i then
    ∏ g : Fin m, (F.layering cover e he hU).flipWeight gp gn dim (firstFlip F cover e he hU g)
      ((F.layering cover e he hU).flipColours (firstFlip F cover e he hU g) σ x)
  else 0

/-- The product of the flips undone at the end on the colours before and after them. -/
def turnBackStep (y τ : Fin (F.layering cover e he hU).size → (Fin 3 → I) × I₀) : K :=
  if ∀ i, (∀ g b, F.pair g b ≠ L.closing i) → τ i = y i then
    ∏ g : Fin m, (F.layering cover e he hU).flipWeight gp gn dim (lastFlip F cover e he hU g)
      ((F.layering cover e he hU).flipColours (lastFlip F cover e he hU g) y τ)
  else 0

theorem firstFlip_injective : Injective (firstFlip F cover e he hU) :=
  fun _ _ h => Fin.castAdd_injective _ _ h

theorem lastFlip_injective : Injective (lastFlip F cover e he hU) :=
  fun _ _ h => Fin.natAdd_injective _ _ (Fin.natAdd_injective _ _ h)

/-- The first segment of flips. -/
theorem flipsFrom_first : flipsFrom (F.layering cover e he hU) 0 m =
    Finset.univ.map ⟨firstFlip F cover e he hU, firstFlip_injective F cover e he hU⟩ := by
  ext k
  simp only [flipsFrom, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
    Embedding.coeFn_mk]
  refine ⟨fun h => ⟨⟨(k : ℕ), by omega⟩, Fin.ext rfl⟩, ?_⟩
  rintro ⟨g, rfl⟩
  refine ⟨Nat.zero_le _, ?_⟩
  show (g : ℕ) < 0 + m
  omega

/-- The last segment of flips. -/
theorem flipsFrom_last : flipsFrom (F.layering cover e he hU) (m + L.flips) m =
    Finset.univ.map ⟨lastFlip F cover e he hU, lastFlip_injective F cover e he hU⟩ := by
  ext k
  simp only [flipsFrom, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
    Embedding.coeFn_mk]
  refine ⟨fun h => ⟨⟨(k : ℕ) - (m + L.flips), by omega⟩, Fin.ext ?_⟩, ?_⟩
  · show m + (L.flips + ((k : ℕ) - (m + L.flips))) = k
    omega
  · rintro ⟨g, rfl⟩
    show m + L.flips ≤ m + (L.flips + g) ∧ m + (L.flips + g) < m + L.flips + m
    omega

/-- **The open runs of the layering between the flips**: turn, runs of the given layering and
turn back. -/
theorem sum_turnedRuns (A : ℕ → Fin (F.layering cover e he hU).size → Finset ((Fin 3 → I) × I₀))
    (hA : ∀ g : Fin (F.layering cover e he hU).flips, ∀ i, (F.layering cover e he hU).Keeps g i →
      A ((g : ℕ) + 1) i = A g i)
    (Φ : (Fin (F.layering cover e he hU).size → (Fin 3 → I) × I₀) → (Fin
      (F.layering cover e he hU).size → (Fin 3 → I) × I₀) → K) :
    ∑ C ∈ Fintype.piFinset fun k : Fin ((F.layering cover e he hU).flips + 1) => Fintype.piFinset
      (A k),
      Φ (C 0) (C (Fin.last _)) * ∏ k, (F.layering cover e he hU).transfer
        ((F.layering cover e he hU).flipWeight gp gn dim) k
        (C k.castSucc) (C k.succ) =
    ∑ σ ∈ Fintype.piFinset (A 0), ∑ τ ∈ Fintype.piFinset (A (m + L.flips + m)),
      Φ σ τ * ∑ x ∈ Fintype.piFinset (A m), ∑ y ∈ Fintype.piFinset (A (m + L.flips)),
        turnStep F cover e he hU gp gn dim σ x *
          stepSum (fun j => Fintype.piFinset (A (m + j))) (L.stepAt (L.flipWeight gp gn dim))
            0 L.flips x y *
          turnBackStep F cover e he hU gp gn dim y τ := by
  refine (sum_runs_eq_segments (L := (F.layering cover e he hU)) _ A (n := L.flips) (m' := m) rfl
    ?_ ?_ hA Φ).trans ?_
  · rw [flipsFrom_first F cover e he hU]
    intro g hg g' hg' b b' h
    obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 hg
    obtain ⟨a', -, rfl⟩ := Finset.mem_map.1 hg'
    have := F.pair_injective (a₁ := (a, b)) (a₂ := (a', b'))
      ((pair_firstFlip F cover e he hU a b).symm.trans
        (h.trans (pair_firstFlip F cover e he hU a' b')))
    rw [(Prod.mk.inj this).1]
  · rw [flipsFrom_last F cover e he hU]
    intro g hg g' hg' b b' h
    obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 hg
    obtain ⟨a', -, rfl⟩ := Finset.mem_map.1 hg'
    have := F.pair_injective (a₁ := (a, b)) (a₂ := (a', b')) (L.closing.symm.injective
      ((pair_lastFlip F cover e he hU a b).symm.trans
        (h.trans (pair_lastFlip F cover e he hU a' b'))))
    rw [(Prod.mk.inj this).1]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => congrArg _ ?_
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_
  · have hiff : ∀ i, (∀ k ∈ flipsFrom (F.layering cover e he hU) 0 m, (F.layering cover e he
      hU).Keeps k i) ↔ ∀ g b, F.pair g b ≠ i := fun i => by
      rw [flipsFrom_first F cover e he hU]
      simp only [Finset.mem_map, Finset.mem_univ, true_and, forall_exists_index,
        forall_apply_eq_imp_iff, Embedding.coeFn_mk]
      exact forall_congr' fun g => forall_congr' fun b => not_congr
        ⟨fun h => (pair_firstFlip F cover e he hU g b).symm.trans h,
          fun h => (pair_firstFlip F cover e he hU g b).trans h⟩
    by_cases hc : ∀ i, (∀ g b, F.pair g b ≠ i) → x i = σ i
    · refine (if_pos fun i hi => hc i ((hiff i).1 hi)).trans (Eq.trans ?_ (if_pos hc).symm)
      rw [flipsFrom_first F cover e he hU, Finset.prod_map]
      rfl
    · exact (if_neg fun h => hc fun i hi => h i ((hiff i).2 hi)).trans (if_neg hc).symm
  · exact StateSum.stepSum_congr _ _ (fun _ _ _ => rfl)
      (fun j _ hj => stepAt_middle F cover e he hU gp gn dim (by omega)) x y
  · have hiff : ∀ i, (∀ k ∈ flipsFrom (F.layering cover e he hU) (m + L.flips) m, (F.layering
      cover e he hU).Keeps k i) ↔
        ∀ g b, F.pair g b ≠ L.closing i := fun i => by
      rw [flipsFrom_last F cover e he hU]
      simp only [Finset.mem_map, Finset.mem_univ, true_and, forall_exists_index,
        forall_apply_eq_imp_iff, Embedding.coeFn_mk]
      exact forall_congr' fun g => forall_congr' fun b => not_congr
        ⟨fun h => L.closing.symm_apply_eq.1 ((pair_lastFlip F cover e he hU g b).symm.trans h),
          fun h => (pair_lastFlip F cover e he hU g b).trans (L.closing.symm_apply_eq.2 h)⟩
    by_cases hc : ∀ i, (∀ g b, F.pair g b ≠ L.closing i) → τ i = y i
    · refine (if_pos fun i hi => hc i ((hiff i).1 hi)).trans (Eq.trans ?_ (if_pos hc).symm)
      rw [flipsFrom_last F cover e he hU, Finset.prod_map]
      rfl
    · exact (if_neg fun h => hc fun i hi => h i ((hiff i).2 hi)).trans (if_neg hc).symm

section Cut

variable {M N : Type} [TopologicalSpace M] [TopologicalSpace N] [T2Space M] [T2Space N]
  {S : Set (Fin (F.layering cover e he hU).size)} {f : C(Y × Icc (0 : ℝ) 1, M)} {g :
    C(Y × Icc (0 : ℝ) 1, N)}
  (hf : IsBookMap U μ f) (hg : (F.layering cover e he hU).IsCutMap S f g)
  {G : Type w'} [Group G] (ρ : PathDegree N G) (col : G → Finset I)
  (st : I → I → I → Finset I₀) (c : K) {ζ : Type*}

/-- A kept triangle has the same colours at the next stage. -/
theorem cutColours_succ (ez : ζ → N) (β : ζ → I) (k : Fin (F.layering cover e he hU).flips)
    (i : Fin (F.layering cover e he hU).size) (hk : (F.layering cover e he hU).Keeps k i) :
    cutColours hf hg ρ col st ez β ((k : ℕ) + 1) i = cutColours hf hg ρ col st ez β k i :=
  congrArg (faceColours _ st) ((sideCentre_atSide hf hg k.isLt
    (AtSide.succ (Or.inl (atStage_sideFace (F.layering cover e he hU) k i)) hk)).symm)

variable [Nonempty I] [Nonempty I₀] [Fintype ζ]

end Cut

end FieldTheoryResults.CutBook

end
