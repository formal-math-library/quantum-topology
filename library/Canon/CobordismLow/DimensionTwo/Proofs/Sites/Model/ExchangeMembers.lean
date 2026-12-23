import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.Edges
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Model.ExchangeStrands

/-!
# The members of the strands of a saddle passing a cusp

The labelled bordisms of the strands, with any labels, over a simplex of parameters along which
their lines or levels may move: the three columns, the strands on the side of the sign, the two
squares beside the cut and the whole member.

## Main definitions

* `CobordismLow.Sites.Exchange.leftMember`, `middleMember`, `rightMember`: the columns.
* `CobordismLow.Sites.Exchange.strandMember`, `lastMember`: the strands on the side of the sign.
* `CobordismLow.Sites.Exchange.leftSquare`, `rightSquare`, `totalMember`: the squares.

## Main results

* `CobordismLow.Sites.Exchange.strandGrid_map`: when strand grids are restrictions of one another.
* `CobordismLow.Sites.Exchange.centre_eq`: the centre of the level on the side of the sign.
-/

open CategoryTheory Simplicial Opposite Set Function HigherCat
open CobordismLow.DimensionTwo CobordismLow.DimensionTwo.DualPart

noncomputable section

namespace CobordismLow.Sites.Exchange

/-- A sign as a constant function on a simplex. -/
def sideSign (n : ℕ) (j : Fin 2) : C(Canon.TopologicalSimplex n, ℝ) :=
  ContinuousMap.const _ (endSign j)

/-- The constant function zero. -/
def atStart (n : ℕ) : C(Canon.TopologicalSimplex n, unitInterval) :=
  ContinuousMap.const _ 0

/-- The constant function one. -/
def atEnd (n : ℕ) : C(Canon.TopologicalSimplex n, unitInterval) :=
  ContinuousMap.const _ 1

/-- The function running from zero to one along the one-simplex. -/
def progress : C(Canon.TopologicalSimplex 1, unitInterval) :=
  ⟨fun x ↦ ⟨x.1 1, x.2.1 1, x.2.2 ▸ Finset.single_le_sum (fun i _ ↦ x.2.1 i)
      (Finset.mem_univ 1)⟩,
    ((continuous_apply 1).comp continuous_subtype_val).subtype_mk _⟩

/-- The level on the side of a sign. -/
def sideLevel : Fin 2 → Fin 2 := ![1, 0]

/-- The value of the sign. -/
theorem sideSign_eq {n : ℕ} (j : Fin 2) (x : Canon.TopologicalSimplex n) :
    sideSign n j x = 1 ∨ sideSign n j x = -1 :=
  endSign_eq j

/-- A sign is at most one. -/
theorem abs_sideSign_le {n : ℕ} (j : Fin 2) (x : Canon.TopologicalSimplex n) :
    |sideSign n j x| ≤ 1 :=
  abs_sign_le (sideSign_eq j) x

section Grid

variable {P : Type} [TopologicalSpace P] {s : C(P, ℝ)} {τ τ' υ υ' : C(P, unitInterval)}
  {k k' : Fin 2 → ℕ} {l l' : Fin (k 0 + 1) →o Fin 3} {e : Fin (k 1 + 1) →o Fin 2}
  {l₂ l₂' : Fin (k' 0 + 1) →o Fin 3} {e₂ : Fin (k' 1 + 1) →o Fin 2}

/-- A strand grid is a restriction of another one with the same lines, moving alike unless they
stand still, and the same centres of levels. -/
theorem strandGrid_map (σ : ∀ d, Fin (k' d + 1) →o Fin (k d + 1))
    (hl : ∀ i, l₂ i = l (σ 0 i) ∧ l₂' i = l' (σ 0 i)) (hτ : τ' = τ ∨ ∀ i, l (σ 0 i) = l' (σ 0 i))
    (hc : ∀ i p, centre s υ' (e₂ i) p = centre s υ (e (σ 1 i)) p) (d : Fin 2)
    (j : Fin (k' d + 1)) (p : P) :
    (strandGrid s τ' υ' l₂ l₂' e₂).lo d j p = (strandGrid s τ υ l l' e).lo d (σ d j) p ∧
      (strandGrid s τ' υ' l₂ l₂' e₂).hi d j p = (strandGrid s τ υ l l' e).hi d (σ d j) p := by
  fin_cases d
  · show between τ' (lineLo (l₂ j)) (ContinuousMap.const P (lineLo (l₂' j))) p =
        between τ (lineLo (l (σ 0 j))) (ContinuousMap.const P (lineLo (l' (σ 0 j)))) p ∧
      between τ' (lineHi (l₂ j)) (ContinuousMap.const P (lineHi (l₂' j))) p =
        between τ (lineHi (l (σ 0 j))) (ContinuousMap.const P (lineHi (l' (σ 0 j)))) p
    rw [(hl j).1, (hl j).2]
    rcases hτ with rfl | h
    · exact ⟨rfl, rfl⟩
    · rw [h j]
      simp only [between, ContinuousMap.coe_mk, ContinuousMap.const_apply]
      exact ⟨by ring, by ring⟩
  · show centre s υ' (e₂ j) p - 1 / 1600 = centre s υ (e (σ 1 j)) p - 1 / 1600 ∧
      centre s υ' (e₂ j) p + 1 / 1600 = centre s υ (e (σ 1 j)) p + 1 / 1600
    rw [hc]
    exact ⟨rfl, rfl⟩

/-- At the end of the way, and for the level on the side of a sign all the way, the centre is that
on the side of the sign. -/
theorem centre_eq {i : Fin 2} {p : P}
    (h : (υ p : ℝ) = 1 ∨ ∃ j, i = sideLevel j ∧ s p = endSign j) :
    centre s υ i p = 3 / 1600 * s p := by
  show (1 - (υ p : ℝ)) * (![-3 / 1600, 3 / 1600] : Fin 2 → ℝ) i +
    (υ p : ℝ) * ((3 / 1600 : ℝ) • s) p = _
  rcases h with h | ⟨j, rfl, hs⟩
  · rw [h]
    simp
  · fin_cases j <;> simp [sideLevel, hs, endSign] <;> ring

end Grid

variable {v : Fin 2 → Fin 2 → ℝ} (hv : LinearIndependent ℝ v) {n a b m : ℕ} [NeZero m]

/-- The sheets far to the left. -/
def leftMember (s : C(Canon.TopologicalSimplex n, ℝ)) (hs : ∀ x, |s x| ≤ 1)
    (υ : C(Canon.TopologicalSimplex n, unitInterval)) (e : Fin (b + 1) →o Fin 2)
    (f : Fin 3 → Option (Fin m)) :
    (Generation.saddleSub.toDiagram.obj (Local.Index.mk m (cellIndex 0 b))) _⦋n⦌ :=
  keptMember (isAdmissible_leftLines (r := ContinuousMap.const _ 1) (M := ContinuousMap.const _ v)
    (τ := atStart n) (υ := υ) (k := fun d ↦ (cellIndex 0 b d).len) (l := OrderHom.const _ 0)
    (l' := OrderHom.const _ 0) (e := e) (f := f) (fun _ ↦ rfl) (fun _ ↦ ⟨rfl, rfl⟩) hs
    fun _ ↦ hv) hs

/-- The sheets at the cut, for a sign. -/
def middleMember (j : Fin 2) (υ : C(Canon.TopologicalSimplex n, unitInterval))
    (e : Fin (b + 1) →o Fin 2) (f : Fin 3 → Option (Fin m)) :
    (Generation.saddleSub.toDiagram.obj (Local.Index.mk m (cellIndex 0 b))) _⦋n⦌ :=
  keptMember (isAdmissible_middleLines (r := ContinuousMap.const _ 1) (s := sideSign n j)
    (M := ContinuousMap.const _ v) (τ := atStart n) (υ := υ)
    (k := fun d ↦ (cellIndex 0 b d).len) (l := OrderHom.const _ 1) (l' := OrderHom.const _ 1)
    (e := e) (f := f) (fun _ ↦ rfl) (sideSign_eq j) (fun _ ↦ ⟨rfl, rfl⟩) fun _ ↦ hv)
    (abs_sideSign_le j)

/-- The sheet far to the right. -/
def rightMember (s : C(Canon.TopologicalSimplex n, ℝ)) (hs : ∀ x, |s x| ≤ 1)
    (υ : C(Canon.TopologicalSimplex n, unitInterval)) (e : Fin (b + 1) →o Fin 2)
    (f : Fin 3 → Option (Fin m)) :
    (Generation.saddleSub.toDiagram.obj (Local.Index.mk m (cellIndex 0 b))) _⦋n⦌ :=
  keptMember (isAdmissible_rightLines (r := ContinuousMap.const _ 1)
    (M := ContinuousMap.const _ v) (τ := atStart n) (υ := υ)
    (k := fun d ↦ (cellIndex 0 b d).len) (l := OrderHom.const _ 2) (l' := OrderHom.const _ 2)
    (e := e) (f := f) (fun _ ↦ rfl) (fun _ ↦ ⟨rfl, rfl⟩) hs fun _ ↦ hv) hs

/-- The strands on the side of the sign up to the cut. -/
def strandMember (j : Fin 2) (τ : C(Canon.TopologicalSimplex n, unitInterval))
    (l l' : Fin (a + 1) →o Fin 3) (hl : ∀ i, l i ≤ 1 ∧ l' i ≤ 1) (f : Fin 3 → Option (Fin m)) :
    (Generation.saddleSub.toDiagram.obj (Local.Index.mk m (cellIndex a 0))) _⦋n⦌ :=
  keptMember (isAdmissible_strand (r := ContinuousMap.const _ 1) (s := sideSign n j)
    (M := ContinuousMap.const _ v) (τ := τ) (υ := atEnd n)
    (k := fun d ↦ (cellIndex a 0 d).len) (l := l) (l' := l') (e := OrderHom.const _ 0) (f := f)
    (fun _ ↦ rfl) (sideSign_eq j) hl (fun _ ↦ rfl) fun _ ↦ hv) (abs_sideSign_le j)

/-- The last strand from the cut on, on the side of the sign. -/
def lastMember (j : Fin 2) (τ : C(Canon.TopologicalSimplex n, unitInterval))
    (l l' : Fin (a + 1) →o Fin 3) (hl : ∀ i, 1 ≤ l i ∧ 1 ≤ l' i) (f : Fin 3 → Option (Fin m))
    (hf : f 0 = none ∧ f 1 = none) :
    (Generation.saddleSub.toDiagram.obj (Local.Index.mk m (cellIndex a 0))) _⦋n⦌ :=
  keptMember (isAdmissible_lastStrand (r := ContinuousMap.const _ 1) (s := sideSign n j)
    (M := ContinuousMap.const _ v) (τ := τ) (υ := atEnd n)
    (k := fun d ↦ (cellIndex a 0 d).len) (l := l) (l' := l') (e := OrderHom.const _ 0) (f := f)
    (fun _ ↦ rfl) (sideSign_eq j) hl (fun _ ↦ hv) hf) (abs_sideSign_le j)

/-- The saddle and the further sheet left of the cut, for a sign, over some of the lines. -/
def leftSquare (j : Fin 2) (υ : C(Canon.TopologicalSimplex n, unitInterval))
    (l : Fin (a + 1) →o Fin 3) (hl : ∀ i, l i ≤ 1) (e : Fin (b + 1) →o Fin 2)
    (f : Fin 3 → Option (Fin m)) (hf : (∀ x, (υ x : ℝ) = 0) ∨ f 1 = none) :
    (Generation.saddleSub.toDiagram.obj (Local.Index.mk m (cellIndex a b))) _⦋n⦌ :=
  keptMember (isAdmissible_cutLeft (r := ContinuousMap.const _ 1) (s := sideSign n j)
    (M := ContinuousMap.const _ v) (τ := atStart n) (υ := υ)
    (k := fun d ↦ (cellIndex a b d).len) (l := l) (l' := l) (e := e) (f := f)
    (fun _ ↦ rfl) (sideSign_eq j) (fun i ↦ ⟨hl i, hl i⟩) (fun _ ↦ hv) rfl hf)
    (abs_sideSign_le j)

/-- The fold and the further sheet right of the cut, for a sign, over some of the lines. -/
def rightSquare (j : Fin 2) (υ : C(Canon.TopologicalSimplex n, unitInterval))
    (l : Fin (a + 1) →o Fin 3) (hl : ∀ i, 1 ≤ l i) (e : Fin (b + 1) →o Fin 2)
    (f : Fin 3 → Option (Fin m)) :
    (Generation.saddleSub.toDiagram.obj (Local.Index.mk m (cellIndex a b))) _⦋n⦌ :=
  keptMember (isAdmissible_cutRight (r := ContinuousMap.const _ 1) (s := sideSign n j)
    (M := ContinuousMap.const _ v) (τ := atStart n) (υ := υ)
    (k := fun d ↦ (cellIndex a b d).len) (l := l) (l' := l) (e := e) (f := f)
    (fun _ ↦ rfl) (sideSign_eq j) (fun i ↦ ⟨hl i, hl i⟩) (fun _ ↦ hv) rfl)
    (abs_sideSign_le j)

/-- The whole member over some of the lines, that of the cut only for signs. -/
def totalMember (s : C(Canon.TopologicalSimplex n, ℝ)) (hs : ∀ x, |s x| ≤ 1)
    (l : Fin (a + 1) →o Fin 3) (hl : ∀ x i, l i = 1 → s x = 1 ∨ s x = -1)
    (e : Fin (b + 1) →o Fin 2) (f : Fin 3 → Option (Fin m)) :
    (Generation.saddleSub.toDiagram.obj (Local.Index.mk m (cellIndex a b))) _⦋n⦌ :=
  keptMember (isAdmissible_total (r := ContinuousMap.const _ 1) (M := ContinuousMap.const _ v)
    (τ := atStart n) (υ := atStart n) (k := fun d ↦ (cellIndex a b d).len) (l := l) (l' := l)
    (e := e) (f := f) (fun _ ↦ rfl) hs (fun _ ↦ hv) rfl hl fun _ ↦ rfl) hs

end CobordismLow.Sites.Exchange
