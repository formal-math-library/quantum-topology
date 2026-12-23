import Canon.CobordismLow.DimensionOne.Proofs.Circles.Basic
import Canon.CobordismLow.DimensionOne.Proofs.Circles.Insert
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.TimePullback

/-!
# Families with a valid cut set inserted

When a cut set is valid on a family, its cuts inside the box are made intervals of the family.
The same bordisms form a family over the larger grid, from which the first one is got back by
deleting them.

## Main definitions

* `CobordismLow.DimensionOne.insertBordism`: a family with the cuts inserted.
-/

open CategoryTheory Set Canon Canon.Bordism

namespace CobordismLow.DimensionOne

variable {m m' : ℕ} {k k' : Fin 1 → ℕ} {l : ℕ}

/-- A valid cut set is apart from the intervals of the family. -/
theorem IsValid.isApart {S : CutSet} {σ : BordismFamily 1 m k l} (h : IsValid S σ) :
    IsApart (σ.intervals 0) S.cuts where
  lt := S.lt
  disjoint := S.disjoint
  apart J hJ j s := (h.eq_or_disjoint J hJ s j).symm.imp_right fun e ↦
    ⟨(congrArg Prod.fst e).symm, (congrArg Prod.snd e).symm⟩

/-- A cut inside the box at one parameter is inside at all of them. -/
theorem IsApart.isInside_of {k l : ℕ} {I : IntervalFamily k l} {S : Finset (ℝ × ℝ)}
    (h : IsApart I S) {J : ℝ × ℝ} (hJ : J ∈ S) {s₀ : TopologicalSimplex l}
    (h₁ : I.lo 0 s₀ ≤ J.1) (h₂ : J.2 ≤ I.hi (Fin.last k) s₀) : IsInside I J := by
  refine fun s ↦ ⟨?_, ?_⟩
  · rcases h.compare hJ 0 with hc | hc | hc
    · exact (hc s).1.le
    · linarith [hc s, I.lo_lt_hi 0 s]
    · linarith [hc s₀, h.lt J hJ]
  · rcases h.compare hJ (Fin.last k) with hc | hc | hc
    · exact (hc s).2.ge
    · linarith [hc s₀, h.lt J hJ]
    · linarith [hc s, I.lo_lt_hi (Fin.last k) s]

/-- In one direction the box of a grid is determined by its first left and last right end
points. -/
theorem box_congr {I : IntervalGrid k l} {J : IntervalGrid k' l}
    (hlo : (J 0).lo 0 = (I 0).lo 0)
    (hhi : (J 0).hi (Fin.last (k' 0)) = (I 0).hi (Fin.last (k 0))) : J.box = I.box := by
  ext q
  simp only [IntervalGrid.box, mem_ofPred_eq, Fin.forall_fin_one, hlo, hhi]

variable {S : CutSet} (σ : BordismFamily 1 m k l) (h : IsValid S σ)

/-- The grid with the cuts of a valid cut set inserted. -/
noncomputable def insertGrid :
    IntervalGrid (fun _ : Fin 1 ↦ insertCount (σ.intervals 0) S.cuts) l :=
  fun _ ↦ insertedFamily h.isApart

/-- Inserting cuts keeps the box. -/
theorem box_insertGrid : (insertGrid σ h).box = σ.intervals.box :=
  box_congr (insertedFamily_lo_zero h.isApart) (insertedFamily_hi_last h.isApart)

/-- A family with a valid cut set inserted. -/
noncomputable def insertBordism :
    BordismFamily 1 m (fun _ ↦ insertCount (σ.intervals 0) S.cuts) l where
  intervals := insertGrid σ h
  part := σ.part
  isBordismFamily β :=
    { mem_box := fun p hp ↦ box_insertGrid σ h ▸ (σ.isBordismFamily β).mem_box p hp
      exists_chart := (σ.isBordismFamily β).exists_chart
      isClosed := fun p hp hbox ↦
        (σ.isBordismFamily β).isClosed p hp (box_insertGrid σ h ▸ hbox)
      proper := fun K hK hKI ↦ (σ.isBordismFamily β).proper K hK (box_insertGrid σ h ▸ hKI)
      bounded := (σ.isBordismFamily β).bounded
      submersive := fun p hp i j hij ↦ by
        obtain rfl : i = 0 := Subsingleton.elim i 0
        rcases insertedFamily_cases h.isApart j with ⟨j', h₁, h₂⟩ | ⟨J, hJ, hJs⟩
        · refine (σ.isBordismFamily β).submersive p hp 0 j' ?_
          simpa [insertGrid, h₁, h₂] using hij
        · rw [BordismFamily.verticalTangent_part (a := SimplexCategory.mk l) σ hp]
          refine h.regular J hJ p.2 (p.1.2 0) ?_ p.1 (mem_iUnion.2 ⟨β, hp⟩) rfl
          simpa [insertGrid, (hJs p.2).1, (hJs p.2).2] using hij }
  disjoint := σ.disjoint

/-- The cut set stays valid after insertion. -/
theorem isValid_insertBordism : IsValid S (insertBordism σ h) where
  eq_or_disjoint J hJ s j := by
    change J = ((insertedFamily h.isApart).lo j s, (insertedFamily h.isApart).hi j s) ∨
      Disjoint _ (Icc ((insertedFamily h.isApart).lo j s) ((insertedFamily h.isApart).hi j s))
    rcases insertedFamily_cases h.isApart j with ⟨j', h₁, h₂⟩ | ⟨J', hJ', hJs⟩
    · rw [h₁, h₂]
      exact h.eq_or_disjoint J hJ s j'
    · rw [(hJs s).1, (hJs s).2]
      exact (eq_or_ne J J').imp id fun hne ↦ S.disjoint hJ hJ' hne
  regular := h.regular
  meets := h.meets

/-- Deleting the inserted cuts, direction by direction. -/
noncomputable def deleteMap :
    ∀ i : Fin 1, Fin (k i + 1) →o Fin (insertCount (σ.intervals 0) S.cuts + 1)
  | 0 => insertDelete h.isApart

variable {σ} {φ : Fin m → Option (Fin m')} {g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)}

/-- The maps of indices between families with cuts inserted, direction by direction. -/
noncomputable def insertedMap {S' : CutSet} {τ : BordismFamily 1 m' k' l}
    (h' : IsValid S' τ) (hI : IsPullback (σ.intervals 0) (τ.intervals 0) (g 0))
    (hS : S'.cuts ⊆ S.cuts) : Fin 1 →
      (Fin (insertCount (τ.intervals 0) S'.cuts + 1) →o
        Fin (insertCount (σ.intervals 0) S.cuts + 1)) :=
  fun _ ↦ insertMap h.isApart h'.isApart hI hS

end CobordismLow.DimensionOne

namespace CobordismLow.DimensionOne

variable {m m' : ℕ} {k k' : Fin 1 → ℕ} {a : SimplexCategory} {S S' : CutSet}

/-- The intervals of a family reindexed along labels and intervals are pulled back. -/
theorem isPullback_reindex (σ : BordismFamily 1 m k a.len) (φ : Fin m → Option (Fin m'))
    (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) :
    IsPullback (σ.intervals 0) ((σ.reindex φ g (𝟙 a)).intervals 0) (g 0) := fun j ↦ by
  constructor <;> simp [BordismFamily.reindex, IntervalGrid.reindex, IntervalFamily.reindex]

end CobordismLow.DimensionOne
