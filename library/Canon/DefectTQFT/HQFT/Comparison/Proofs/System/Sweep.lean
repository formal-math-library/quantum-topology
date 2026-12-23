/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.AssignUnion
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.RimSum

/-!
# Sweeping the rim across a system

The faces of each tetrahedron of a system are lower or upper, and a glued upper face lies under a
tetrahedron of higher rank.  So the rim moves from the free lower faces across the tetrahedra in
the order of their ranks to the free upper faces.  When the weight of each tetrahedron has a right
inverse, from its lower faces to its upper ones, every function of the labels and states of the
first rim is the sum of a function on the last: the kernel of the system is onto.

## Main definitions

* `FieldTheoryResults.RimSystem.IsSolvableCell`: a tetrahedron has a right inverse.
* `FieldTheoryResults.RimSystem.IsSweep`: lower faces and ranks that move the rim across the system.

## Main results

* `FieldTheoryResults.RimSystem.IsSweep.exists_systemSumWith_eq`: every function on the first rim is the
  sum with frozen values there and a functional of the last.
-/

open Function Set StateSum
open scoped Classical

universe w'

noncomputable section

namespace FieldTheoryResults.RimSystem

open DefectTQFT DefectTQFT.TetraSystem DefectTQFT.SurgeryHQFT

/-- A sum over assignments to no points. -/
theorem assignSum_empty {W J M : Type*} [AddCommMonoid M] {col : W → Finset J} (b : W → J)
    (F : (W → J) → M) : assignSum col ∅ b F = F b := by
  simp [assignSum]

variable {W : Type} [TopologicalSpace W] {B : Set W} (T : TetraSystem W B)
  (L : Fin T.card → Finset (Fin 4))

/-- The middles of the edges of a face. -/
def faceEdges (a : Fin T.card × Fin 4) : Finset W :=
  Finset.univ.image fun m : Fin 3 =>
    T.edgeCentre a.1 (a.2.succAbove (m.succAbove 0)) (a.2.succAbove (m.succAbove 1))

/-- The middles of the edges of a tetrahedron. -/
def cellEdges (t : Fin T.card) : Finset W :=
  Finset.univ.biUnion fun j => faceEdges T (t, j)

/-- The middles of the edges of a tetrahedron on none of its lower faces. -/
def newEdges (t : Fin T.card) : Finset W :=
  cellEdges T t \ (L t).biUnion fun j => faceEdges T (t, j)

/-- The middles of the edges of a tetrahedron on none of its upper faces. -/
def removedEdges (t : Fin T.card) : Finset W :=
  cellEdges T t \ (L t)ᶜ.biUnion fun j => faceEdges T (t, j)

/-- The free lower faces. -/
def lowerRim : Finset (Fin T.card × Fin 4) :=
  Finset.univ.filter fun a => T.mate a = none ∧ a.2 ∈ L a.1

/-- The free upper faces. -/
def upperRim : Finset (Fin T.card × Fin 4) :=
  Finset.univ.filter fun a => T.mate a = none ∧ a.2 ∉ L a.1

/-- The middles of some faces. -/
def rimFaces (S : Finset (Fin T.card × Fin 4)) : Finset W :=
  S.image fun a => T.faceCentre a.1 a.2

/-- The middles of the edges of some faces. -/
def rimEdges (S : Finset (Fin T.card × Fin 4)) : Finset W :=
  S.biUnion (faceEdges T)

variable {T L}

theorem faceEdges_eq {a b : Fin T.card × Fin 4}
    (h : T.faceCentre a.1 a.2 = T.faceCentre b.1 b.2) : faceEdges T a = faceEdges T b :=
  Finset.image_congr fun _ _ => T.edgeCentre_eq_of_faceCentre_eq h _ _

theorem edgeCentre_mem_cellEdges (t : Fin T.card) {a b : Fin 4} (h : a < b) :
    T.edgeCentre t a b ∈ cellEdges T t := by
  have key : ∀ a b : Fin 4, a < b → ∃ (j : Fin 4) (m : Fin 3),
      j.succAbove (m.succAbove 0) = a ∧ j.succAbove (m.succAbove 1) = b := by decide
  obtain ⟨j, m, rfl, rfl⟩ := key a b h
  exact Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, Finset.mem_image.2 ⟨m, Finset.mem_univ _, rfl⟩⟩

variable {J I₀ : Type*} (st : J → J → J → Finset I₀)

/-- The states of a face see the labels of its edges only. -/
theorem stateSet_congr_face {χ χ' : W → J} (a : Fin T.card × Fin 4)
    (h : EqOn χ χ' ↑(faceEdges T a)) :
    stateSet T st χ (T.faceCentre a.1 a.2) = stateSet T st χ' (T.faceCentre a.1 a.2) := by
  have e : ∀ m, χ (T.edgeCentre a.1 (a.2.succAbove (Fin.succAbove m 0))
      (a.2.succAbove (Fin.succAbove m 1))) = χ' _ := fun m : Fin 3 =>
    h (Finset.mem_coe.2 (Finset.mem_image.2 ⟨m, Finset.mem_univ _, rfl⟩))
  have e₀ := e 0
  have e₁ := e 1
  have e₂ := e 2
  rw [stateSet_faceCentre, stateSet_faceCentre]
  exact congr (congrArg₂ st e₀ e₁) e₂

variable {G : Type w'} [Group G] (ρ : PathDegree W G) {k : Type*} [Field k]
  (gp gn : TetWeights k J I₀) (col : G → Finset J) (d : J → k)

omit [Field k] in
/-- The weight of a tetrahedron sees its edges and faces only. -/
theorem cellWeight_congr {t : Fin T.card} {χ χ' : W → J} {s s' : W → I₀}
    (he : EqOn χ χ' ↑(cellEdges T t)) (hf : ∀ j, s (T.faceCentre t j) = s' (T.faceCentre t j)) :
    cellWeight T gp gn t χ s = cellWeight T gp gn t χ' s' := by
  have e : ∀ a b : Fin 4, a < b → χ (T.edgeCentre t a b) = χ' (T.edgeCentre t a b) := fun a b h =>
    he (Finset.mem_coe.2 (edgeCentre_mem_cellEdges t h))
  simp only [cellWeight, hf, e 0 1 (by decide), e 0 2 (by decide), e 1 2 (by decide),
    e 2 3 (by decide), e 1 3 (by decide), e 0 3 (by decide)]

variable (T L)

/-- **A tetrahedron is solvable from its lower to its upper faces**: a kernel of the values on its
upper faces, of labels of the removed edges and of states of the lower faces inverts its weight
from the right. -/
def IsSolvableCell (t : Fin T.card) : Prop :=
  ∃ K : (W → J) → (W → I₀) → (W → J) → (W → I₀) → k,
    (∀ ⦃χ χ' s s' κ κ' τ τ'⦄, EqOn χ χ' ↑(rimEdges T (((L t)ᶜ).image (Prod.mk t))) →
      EqOn s s' ↑(rimFaces T (((L t)ᶜ).image (Prod.mk t))) →
      EqOn κ κ' ↑(removedEdges T L t) →
      EqOn τ τ' ↑(rimFaces T ((L t).image (Prod.mk t))) → K χ s κ τ = K χ' s' κ' τ') ∧
    ∀ (χ : W → J) (s : W → I₀) (κ : W → J) (τ : W → I₀),
      (∀ x ∈ rimEdges T ((L t).image (Prod.mk t)),
        χ x ∈ col (colourDeg ρ T x) ∧ κ x ∈ col (colourDeg ρ T x)) →
      (∀ y ∈ rimFaces T ((L t).image (Prod.mk t)),
        s y ∈ stateSet T st χ y ∧ τ y ∈ stateSet T st κ y) →
      (∀ x ∉ removedEdges T L t, κ x = χ x) →
      (assignSum (fun p => col (colourDeg ρ T p)) (newEdges T L t) χ fun χ' =>
        (∏ p ∈ newEdges T L t, d (χ' p)) *
          assignSum (stateSet T st χ') (rimFaces T (((L t)ᶜ).image (Prod.mk t))) s fun s' =>
            cellWeight T gp gn t χ' s' * K χ' s' κ τ) =
        if (∀ x ∈ removedEdges T L t, κ x = χ x) ∧
            ∀ y ∈ rimFaces T ((L t).image (Prod.mk t)), τ y = s y then 1 else 0

variable {T L st ρ gp gn col d}

theorem mem_rimFaces {S : Finset (Fin T.card × Fin 4)} {y : W} :
    y ∈ rimFaces T S ↔ ∃ a ∈ S, T.faceCentre a.1 a.2 = y :=
  Finset.mem_image

theorem mem_rimEdges {S : Finset (Fin T.card × Fin 4)} {x : W} :
    x ∈ rimEdges T S ↔ ∃ a ∈ S, x ∈ faceEdges T a :=
  Finset.mem_biUnion

theorem mem_lowerRim {a : Fin T.card × Fin 4} :
    a ∈ lowerRim T L ↔ T.mate a = none ∧ a.2 ∈ L a.1 := by
  simp [lowerRim]

theorem mem_upperRim {a : Fin T.card × Fin 4} :
    a ∈ upperRim T L ↔ T.mate a = none ∧ a.2 ∉ L a.1 := by
  simp [upperRim]

theorem mem_faceEdges {a : Fin T.card × Fin 4} {x : W} :
    x ∈ faceEdges T a ↔ ∃ m : Fin 3,
      T.edgeCentre a.1 (a.2.succAbove (m.succAbove 0)) (a.2.succAbove (m.succAbove 1)) = x := by
  simp [faceEdges]

theorem mem_cellEdges {t : Fin T.card} {x : W} :
    x ∈ cellEdges T t ↔ ∃ j, x ∈ faceEdges T (t, j) := by
  simp [cellEdges]

theorem mem_cellFaces {A : Finset (Fin 4)} {t : Fin T.card} {a : Fin T.card × Fin 4} :
    a ∈ A.image (Prod.mk t) ↔ a.1 = t ∧ a.2 ∈ A := by
  obtain ⟨u, j⟩ := a
  simp [eq_comm, and_comm]

theorem mem_newEdges {t : Fin T.card} {x : W} :
    x ∈ newEdges T L t ↔
      x ∈ cellEdges T t ∧ x ∉ rimEdges T ((L t).image (Prod.mk t)) := by
  simp [newEdges, rimEdges]

theorem mem_removedEdges {t : Fin T.card} {x : W} :
    x ∈ removedEdges T L t ↔
      x ∈ cellEdges T t ∧ x ∉ rimEdges T (((L t)ᶜ).image (Prod.mk t)) := by
  simp [removedEdges, rimEdges]

/-- An edge of a tetrahedron is on a lower or on an upper face. -/
theorem removedEdges_subset (t : Fin T.card) :
    removedEdges T L t ⊆ rimEdges T ((L t).image (Prod.mk t)) := by
  intro x hx
  obtain ⟨hx, hn⟩ := mem_removedEdges.1 hx
  obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.1 hx
  refine mem_rimEdges.2 ⟨(t, j), mem_cellFaces.2 ⟨rfl, ?_⟩, hj⟩
  by_contra h
  exact hn (mem_rimEdges.2 ⟨(t, j), mem_cellFaces.2 ⟨rfl, Finset.mem_compl.2 h⟩, hj⟩)

variable (T L) in
/-- **Lower faces and ranks move the rim across the system**: two glued faces are a lower and an
upper one, the upper one of the lower rank, and a new edge of a tetrahedron is neither on the
first rim nor in another tetrahedron of no higher rank. -/
structure IsSweep (rank : Fin T.card → ℕ) : Prop where
  mate_lower : ∀ a b, T.mate a = some b → (b.2 ∈ L b.1 ↔ a.2 ∉ L a.1)
  rank_lt : ∀ a b, T.mate a = some b → a.2 ∉ L a.1 → rank a.1 < rank b.1
  new_bottom : ∀ t, Disjoint (newEdges T L t) (rimEdges T (lowerRim T L))
  new_cell : ∀ t t', t' ≠ t → rank t' ≤ rank t → Disjoint (newEdges T L t) (cellEdges T t')

variable [Nonempty J] [Nonempty I₀]

/-- **One solvable tetrahedron moves a function across itself.** -/
theorem exists_step {t : Fin T.card} (hK : IsSolvableCell T L st ρ gp gn col d t)
    {E F : Finset W} (hLF : rimFaces T ((L t).image (Prod.mk t)) ⊆ F)
    (hLE : rimEdges T ((L t).image (Prod.mk t)) ⊆ E) (hNE : Disjoint (newEdges T L t) E)
    (hUF : Disjoint (rimFaces T (((L t)ᶜ).image (Prod.mk t))) F)
    {f : (W → J) → (W → I₀) → k}
    (hf : ∀ ⦃χ χ' s s'⦄, EqOn χ χ' ↑E → EqOn s s' ↑F → f χ s = f χ' s') :
    ∃ g : (W → J) → (W → I₀) → k,
      (∀ ⦃χ χ' s s'⦄,
        EqOn χ χ' (↑E \ ↑(removedEdges T L t) ∪ ↑(rimEdges T (((L t)ᶜ).image (Prod.mk t)))) →
        EqOn s s' (↑F \ ↑(rimFaces T ((L t).image (Prod.mk t))) ∪
          ↑(rimFaces T (((L t)ᶜ).image (Prod.mk t)))) → g χ s = g χ' s') ∧
      ∀ χ s, (∀ x ∈ E, χ x ∈ col (colourDeg ρ T x)) → (∀ y ∈ F, s y ∈ stateSet T st χ y) →
        (assignSum (fun p => col (colourDeg ρ T p)) (newEdges T L t) χ fun χ' =>
          (∏ p ∈ newEdges T L t, d (χ' p)) *
            assignSum (stateSet T st χ') (rimFaces T (((L t)ᶜ).image (Prod.mk t))) s fun s' =>
              cellWeight T gp gn t χ' s' * g χ' s') = f χ s := by
  obtain ⟨K, hKcongr, hKsolve⟩ := hK
  set N := newEdges T L t
  set R := removedEdges T L t
  set U := rimFaces T (((L t)ᶜ).image (Prod.mk t))
  set D := rimFaces T ((L t).image (Prod.mk t))
  have hRE : R ⊆ E := (removedEdges_subset t).trans hLE
  have hD : ∀ {χ χ' : W → J}, EqOn χ χ' ↑E → ∀ y ∈ D, stateSet T st χ y = stateSet T st χ' y := by
    intro χ χ' he y hy
    obtain ⟨a, ha, rfl⟩ := mem_rimFaces.1 hy
    exact stateSet_congr_face st a fun x hx =>
      he (Finset.mem_coe.2 (hLE (mem_rimEdges.2 ⟨a, ha, Finset.mem_coe.1 hx⟩)))
  let g : (W → J) → (W → I₀) → k := fun χ' s' =>
    assignSum (fun p => col (colourDeg ρ T p)) R (fun _ => Classical.arbitrary J) fun κ =>
      assignSum (stateSet T st (R.piecewise κ χ')) D (fun _ => Classical.arbitrary I₀) fun τ =>
        K χ' s' κ τ * f (R.piecewise κ χ') (D.piecewise τ s')
  refine ⟨g, fun χ χ' s s' hχ hs => ?_, fun χ s hχ hs => ?_⟩
  · refine assignSum_congr fun κ _ _ => ?_
    have hE : EqOn (R.piecewise κ χ) (R.piecewise κ χ') ↑E := fun x hx => by
      by_cases hxR : x ∈ R
      · rw [Finset.piecewise_eq_of_mem _ _ _ hxR, Finset.piecewise_eq_of_mem _ _ _ hxR]
      · rw [Finset.piecewise_eq_of_notMem _ _ _ hxR, Finset.piecewise_eq_of_notMem _ _ _ hxR]
        exact hχ (Or.inl ⟨hx, hxR⟩)
    rw [assignSum_congr_col (hD hE)]
    refine assignSum_congr fun τ _ _ => congrArg₂ (· * ·)
      (hKcongr (fun x hx => hχ (Or.inr hx)) (fun x hx => hs (Or.inr hx)) (fun x _ => rfl)
        fun x _ => rfl) (hf hE fun y hy => ?_)
    by_cases hyD : y ∈ D
    · rw [Finset.piecewise_eq_of_mem _ _ _ hyD, Finset.piecewise_eq_of_mem _ _ _ hyD]
    · rw [Finset.piecewise_eq_of_notMem _ _ _ hyD, Finset.piecewise_eq_of_notMem _ _ _ hyD]
      exact hs (Or.inl ⟨hy, hyD⟩)
  -- the substituted values do not change on the new edges and upper faces
  calc
    _ = assignSum (fun p => col (colourDeg ρ T p)) R (fun _ => Classical.arbitrary J) fun κ =>
        assignSum (stateSet T st (R.piecewise κ χ)) D (fun _ => Classical.arbitrary I₀) fun τ =>
          f (R.piecewise κ χ) (D.piecewise τ s) *
            assignSum (fun p => col (colourDeg ρ T p)) N χ fun χ' => (∏ p ∈ N, d (χ' p)) *
              assignSum (stateSet T st χ') U s fun s' => cellWeight T gp gn t χ' s' *
                K χ' s' κ τ := by
      have hin : ∀ χ', (∀ x ∉ N, χ' x = χ x) → ∀ κ, EqOn (R.piecewise κ χ') (R.piecewise κ χ) ↑E :=
        fun χ' h κ x hx => by
          by_cases hxR : x ∈ R
          · rw [Finset.piecewise_eq_of_mem _ _ _ hxR, Finset.piecewise_eq_of_mem _ _ _ hxR]
          · rw [Finset.piecewise_eq_of_notMem _ _ _ hxR, Finset.piecewise_eq_of_notMem _ _ _ hxR]
            exact h x (Finset.disjoint_right.1 hNE hx)
      have hswap : ∀ χ', (∀ x ∉ N, χ' x = χ x) → ∀ s', (∀ y ∉ U, s' y = s y) →
          g χ' s' = assignSum (fun p => col (colourDeg ρ T p)) R
              (fun _ => Classical.arbitrary J) fun κ =>
            assignSum (stateSet T st (R.piecewise κ χ)) D (fun _ => Classical.arbitrary I₀)
              fun τ => f (R.piecewise κ χ) (D.piecewise τ s) * K χ' s' κ τ := by
        intro χ' h s' h'
        refine assignSum_congr fun κ _ _ => ?_
        rw [assignSum_congr_col (hD (hin χ' h κ))]
        refine assignSum_congr fun τ _ _ => ?_
        rw [mul_comm, hf (hin χ' h κ) fun y hy => ?_]
        by_cases hyD : y ∈ D
        · rw [Finset.piecewise_eq_of_mem _ _ _ hyD, Finset.piecewise_eq_of_mem _ _ _ hyD]
        · rw [Finset.piecewise_eq_of_notMem _ _ _ hyD, Finset.piecewise_eq_of_notMem _ _ _ hyD]
          exact h' y (Finset.disjoint_right.1 hUF hy)
      refine (assignSum_congr (F' := fun χ' => assignSum (fun p => col (colourDeg ρ T p)) R
          (fun _ => Classical.arbitrary J) fun κ =>
          assignSum (stateSet T st (R.piecewise κ χ)) D (fun _ => Classical.arbitrary I₀) fun τ =>
            f (R.piecewise κ χ) (D.piecewise τ s) * ((∏ p ∈ N, d (χ' p)) *
              assignSum (stateSet T st χ') U s fun s' => cellWeight T gp gn t χ' s' *
                K χ' s' κ τ)) fun χ' _ h => ?_).trans ?_
      · rw [assignSum_congr (F' := fun s' => assignSum (fun p => col (colourDeg ρ T p)) R
            (fun _ => Classical.arbitrary J) fun κ =>
            assignSum (stateSet T st (R.piecewise κ χ)) D (fun _ => Classical.arbitrary I₀)
              fun τ => f (R.piecewise κ χ) (D.piecewise τ s) *
                (cellWeight T gp gn t χ' s' * K χ' s' κ τ)) fun s' _ h' => ?_]
        · rw [assignSum_comm, mul_assignSum]
          refine assignSum_congr fun κ _ _ => ?_
          rw [assignSum_comm, mul_assignSum]
          refine assignSum_congr fun τ _ _ => ?_
          rw [← mul_assignSum]
          ring
        · rw [hswap χ' h s' h', mul_assignSum]
          refine assignSum_congr fun κ _ _ => ?_
          rw [mul_assignSum]
          exact assignSum_congr fun τ _ _ => by ring
      rw [assignSum_comm]
      refine assignSum_congr fun κ _ _ => ?_
      rw [assignSum_comm]
      exact assignSum_congr fun τ _ _ => (mul_assignSum _ _).symm
    _ = assignSum (fun p => col (colourDeg ρ T p)) R (fun _ => Classical.arbitrary J) fun κ =>
        assignSum (stateSet T st (R.piecewise κ χ)) D (fun _ => Classical.arbitrary I₀) fun τ =>
          if ∀ x ∈ R, κ x = R.piecewise χ (fun _ => Classical.arbitrary J) x then
            if ∀ y ∈ D, τ y = D.piecewise s (fun _ => Classical.arbitrary I₀) y then
              f (R.piecewise κ χ) (D.piecewise τ s) else 0
          else 0 := by
      refine assignSum_congr fun κ hκ _ => assignSum_congr fun τ hτ _ => ?_
      have hsolve := hKsolve χ s (R.piecewise κ χ) τ
        (fun x hx => ⟨hχ x (hLE hx), by
          by_cases hxR : x ∈ R
          · rw [Finset.piecewise_eq_of_mem _ _ _ hxR]; exact hκ x hxR
          · rw [Finset.piecewise_eq_of_notMem _ _ _ hxR]; exact hχ x (hLE hx)⟩)
        (fun y hy => ⟨hs y (hLF hy), hτ y hy⟩)
        fun x hx => Finset.piecewise_eq_of_notMem _ _ _ hx
      rw [assignSum_congr (F' := fun χ' => (∏ p ∈ N, d (χ' p)) *
          assignSum (stateSet T st χ') U s fun s' => cellWeight T gp gn t χ' s' *
            K χ' s' (R.piecewise κ χ) τ) fun χ' _ _ => congrArg _ (assignSum_congr fun s' _ _ =>
          congrArg _ (hKcongr (fun x _ => rfl) (fun x _ => rfl)
            (fun x hx => (Finset.piecewise_eq_of_mem _ _ _ hx).symm) fun x _ => rfl)),
        hsolve]
      have h₁ : (∀ x ∈ R, R.piecewise κ χ x = χ x) ↔
          ∀ x ∈ R, κ x = R.piecewise χ (fun _ => Classical.arbitrary J) x :=
        forall₂_congr fun x hx => by
          rw [Finset.piecewise_eq_of_mem _ _ _ hx, Finset.piecewise_eq_of_mem _ _ _ hx]
      have h₂ : (∀ y ∈ D, τ y = s y) ↔
          ∀ y ∈ D, τ y = D.piecewise s (fun _ => Classical.arbitrary I₀) y :=
        forall₂_congr fun y hy => by rw [Finset.piecewise_eq_of_mem _ _ _ hy]
      rw [← ite_and]
      by_cases h : (∀ x ∈ R, R.piecewise κ χ x = χ x) ∧ ∀ y ∈ D, τ y = s y
      · rw [if_pos h, if_pos ⟨h₁.1 h.1, h₂.1 h.2⟩, mul_one]
      · rw [if_neg h, if_neg fun h' => h ⟨h₁.2 h'.1, h₂.2 h'.2⟩, mul_zero]
    _ = f χ s := by
      have hχR : R.piecewise (R.piecewise χ fun _ => Classical.arbitrary J) χ = χ := funext fun x =>
        by by_cases hx : x ∈ R <;> simp [hx]
      have hsD : D.piecewise (D.piecewise s fun _ => Classical.arbitrary I₀) s = s :=
        funext fun y =>
          by by_cases hy : y ∈ D <;> simp [hy]
      refine (assignSum_congr (F' := fun κ =>
          if ∀ x ∈ R, κ x = R.piecewise χ (fun _ => Classical.arbitrary J) x then
            assignSum (stateSet T st (R.piecewise κ χ)) D (fun _ => Classical.arbitrary I₀) fun τ =>
              if ∀ y ∈ D, τ y = D.piecewise s (fun _ => Classical.arbitrary I₀) y then
                f (R.piecewise κ χ) (D.piecewise τ s) else 0
          else 0) fun κ _ _ => ?_).trans ?_
      · by_cases h : ∀ x ∈ R, κ x = R.piecewise χ (fun _ => Classical.arbitrary J) x
        · simp only [if_pos h]
        · simp only [if_neg h]
          exact Finset.sum_eq_zero fun _ _ => rfl
      rw [assignSum_ite_eq_single _ (fun x hx => ?_) (fun x hx => ?_), hχR,
        assignSum_ite_eq_single _ (fun y hy => ?_) (fun y hy => ?_), hsD]
      · rw [Finset.piecewise_eq_of_mem _ _ _ hy]; exact hs y (hLF hy)
      · exact Finset.piecewise_eq_of_notMem _ _ _ hy
      · rw [Finset.piecewise_eq_of_mem _ _ _ hx]; exact hχ x (hRE hx)
      · exact Finset.piecewise_eq_of_notMem _ _ _ hx

/-! ### The faces between two steps -/

variable (T L) in
/-- The rim after the tetrahedra of `A`: the faces of the first rim and the upper ones of `A`
that are not lower ones of `A`. -/
def sweptRim (A : Finset (Fin T.card)) : Finset (Fin T.card × Fin 4) :=
  Finset.univ.filter fun a => (∃ b : Fin T.card × Fin 4,
      (T.mate b = none ∧ b.2 ∈ L b.1 ∨ b.1 ∈ A ∧ b.2 ∉ L b.1) ∧
      T.faceCentre b.1 b.2 = T.faceCentre a.1 a.2) ∧
    ¬∃ b : Fin T.card × Fin 4, b.1 ∈ A ∧ b.2 ∈ L b.1 ∧ T.faceCentre b.1 b.2 = T.faceCentre a.1 a.2

variable {rank : Fin T.card → ℕ} (h : IsSweep T L rank)

include h

omit [Nonempty J] [Nonempty I₀] in
/-- Faces of one kind are known by their middles. -/
theorem IsSweep.eq_of_faceCentre_eq {a b : Fin T.card × Fin 4}
    (e : T.faceCentre a.1 a.2 = T.faceCentre b.1 b.2) (hk : a.2 ∈ L a.1 ↔ b.2 ∈ L b.1) :
    a = b :=
  (T.eq_or_mate_of_faceCentre_eq e).resolve_right fun hm =>
    iff_not_self ((h.mate_lower a b hm).symm.trans hk.symm).symm

omit [Nonempty J] [Nonempty I₀] in
/-- An upper face at the place of a lower one has the lower rank. -/
theorem IsSweep.rank_lt_of_faceCentre_eq {a b : Fin T.card × Fin 4}
    (e : T.faceCentre a.1 a.2 = T.faceCentre b.1 b.2) (ha : a.2 ∉ L a.1) (hb : b.2 ∈ L b.1) :
    T.mate a = some b ∧ rank a.1 < rank b.1 := by
  rcases T.eq_or_mate_of_faceCentre_eq e with rfl | hm
  · exact absurd hb ha
  · exact ⟨hm, h.rank_lt a b hm ha⟩

omit [Nonempty J] [Nonempty I₀] in
/-- **Where the edges come from**: an edge of a swept tetrahedron is on the first rim or new. -/
theorem IsSweep.cellEdges_subset {A : Finset (Fin T.card)}
    (hA : ∀ t t', t ∈ A → rank t' < rank t → t' ∈ A) :
    ∀ t ∈ A, cellEdges T t ⊆ rimEdges T (lowerRim T L) ∪ A.biUnion (newEdges T L) := by
  intro t
  induction hr : rank t using Nat.strong_induction_on generalizing t with
  | _ r ih =>
    intro ht x hx
    by_cases hn : x ∈ newEdges T L t
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨t, ht, hn⟩)
    have hx' : x ∈ rimEdges T ((L t).image (Prod.mk t)) := by
      by_contra h'
      exact hn (mem_newEdges.2 ⟨hx, h'⟩)
    obtain ⟨⟨u, j⟩, ha, hxa⟩ := mem_rimEdges.1 hx'
    obtain ⟨rfl, hj⟩ := mem_cellFaces.1 ha
    rcases hm : T.mate (u, j) with _ | b
    · exact Finset.mem_union_left _ (mem_rimEdges.2
        ⟨(u, j), Finset.mem_filter.2 ⟨Finset.mem_univ _, hm, hj⟩, hxa⟩)
    · have hb : b.2 ∉ L b.1 := fun hb => ((h.mate_lower _ _ hm).1 hb) hj
      have hlt := h.rank_lt b (u, j) (T.mate_symm _ _ hm) hb
      have e : faceEdges T (u, j) = faceEdges T b :=
        faceEdges_eq (T.cell_face _ b hm stdSimplex.barycenter)
      exact ih _ (hr ▸ hlt) b.1 rfl (hA _ _ ht hlt)
        (Finset.mem_biUnion.2 ⟨b.2, Finset.mem_univ _, e ▸ hxa⟩)

omit [Nonempty J] [Nonempty I₀] in
/-- The edges of the rim are on the first rim or new. -/
theorem IsSweep.rimEdges_sweptRim_subset {A : Finset (Fin T.card)}
    (hA : ∀ t t', t ∈ A → rank t' < rank t → t' ∈ A) :
    rimEdges T (sweptRim T L A) ⊆ rimEdges T (lowerRim T L) ∪ A.biUnion (newEdges T L) := by
  intro x hx
  obtain ⟨a, ha, hxa⟩ := mem_rimEdges.1 hx
  obtain ⟨⟨b, hb, e⟩, -⟩ := (Finset.mem_filter.1 ha).2
  rw [← faceEdges_eq e] at hxa
  rcases hb with hb | hb
  · exact Finset.mem_union_left _ (mem_rimEdges.2
      ⟨b, Finset.mem_filter.2 ⟨Finset.mem_univ _, hb⟩, hxa⟩)
  · exact h.cellEdges_subset hA b.1 hb.1 (Finset.mem_biUnion.2 ⟨b.2, Finset.mem_univ _, hxa⟩)

variable (hsolve : ∀ t, IsSolvableCell T L st ρ gp gn col d t)
include hsolve

/-- **A function moves across the tetrahedra of a part closed downwards.** -/
theorem IsSweep.exists_swept : ∀ A : Finset (Fin T.card),
    (∀ t t', t ∈ A → rank t' < rank t → t' ∈ A) → ∀ f : (W → J) → (W → I₀) → k,
    (∀ ⦃χ χ' s s'⦄, EqOn χ χ' ↑(rimEdges T (lowerRim T L)) →
      EqOn s s' ↑(rimFaces T (lowerRim T L)) → f χ s = f χ' s') →
    ∃ g : (W → J) → (W → I₀) → k,
      (∀ ⦃χ χ' s s'⦄, EqOn χ χ' ↑(rimEdges T (sweptRim T L A)) →
        EqOn s s' ↑(rimFaces T (sweptRim T L A)) → g χ s = g χ' s') ∧
      ∀ χ s, (∀ x ∈ rimEdges T (lowerRim T L), χ x ∈ col (colourDeg ρ T x)) →
        (∀ y ∈ rimFaces T (lowerRim T L), s y ∈ stateSet T st χ y) →
        (assignSum (fun p => col (colourDeg ρ T p)) (A.biUnion (newEdges T L)) χ fun χ' =>
          (∏ p ∈ A.biUnion (newEdges T L), d (χ' p)) *
            assignSum (stateSet T st χ')
              (A.biUnion fun t => rimFaces T (((L t)ᶜ).image (Prod.mk t))) s fun s' =>
              (∏ t ∈ A, cellWeight T gp gn t χ' s') * g χ' s') = f χ s := by
  intro A
  induction A using Finset.induction_on_max_value (fun t => rank t) with
  | empty =>
    intro _ f hf
    have hsub : ∀ a ∈ lowerRim T L, a ∈ sweptRim T L ∅ := fun a ha =>
      Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨a, Or.inl (Finset.mem_filter.1 ha).2, rfl⟩,
        fun ⟨b, hb, _⟩ => absurd hb (Finset.notMem_empty _)⟩
    refine ⟨f, fun χ χ' s s' he hf' => hf
      (fun x hx => he (Finset.biUnion_subset_biUnion_of_subset_left _ hsub hx))
      (fun y hy => hf' (Finset.image_subset_image hsub hy)), fun χ s _ _ => ?_⟩
    simp [assignSum_empty]
  | insert t A htA hmax ih =>
    intro hdown f hf
    have hA : ∀ u u', u ∈ A → rank u' < rank u → u' ∈ A := fun u u' hu hlt =>
      (Finset.mem_insert.1 (hdown u u' (Finset.mem_insert_of_mem hu) hlt)).resolve_left
        fun e => absurd (hmax u hu) (not_le.2 (e ▸ hlt))
    obtain ⟨g₀, hg₀, hsum₀⟩ := ih hA f hf
    set N₀ := A.biUnion (newEdges T L)
    set U₀ := A.biUnion fun t => rimFaces T (((L t)ᶜ).image (Prod.mk t))
    set U := rimFaces T (((L t)ᶜ).image (Prod.mk t))
    set E₀ := rimEdges T (lowerRim T L)
    -- the lower faces of `t` are on the rim, the upper ones are not
    have hLR : (L t).image (Prod.mk t) ⊆ sweptRim T L A := by
      intro a ha
      obtain ⟨rfl, hj⟩ := mem_cellFaces.1 ha
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩
      · rcases hm : T.mate a with _ | b
        · exact ⟨a, Or.inl ⟨hm, hj⟩, rfl⟩
        · have hb : b.2 ∉ L b.1 := fun hb => ((h.mate_lower _ _ hm).1 hb) hj
          have hlt := h.rank_lt b a (T.mate_symm _ _ hm) hb
          refine ⟨b, Or.inr ⟨(Finset.mem_insert.1 (hdown a.1 b.1 (Finset.mem_insert_self _ _)
            hlt)).resolve_left fun e => lt_irrefl _ (e ▸ hlt), hb⟩, ?_⟩
          exact (T.cell_face b a (T.mate_symm _ _ hm) stdSimplex.barycenter)
      · rintro ⟨b, hb, hb', e⟩
        exact htA (h.eq_of_faceCentre_eq e (iff_of_true hb' hj) ▸ hb)
    have hUR : Disjoint U (rimFaces T (sweptRim T L A)) := by
      refine Finset.disjoint_left.2 fun y hy hy' => ?_
      obtain ⟨a, ha, rfl⟩ := mem_rimFaces.1 hy
      obtain ⟨rfl, hj⟩ := mem_cellFaces.1 ha
      rw [Finset.mem_compl] at hj
      obtain ⟨a', ha', e⟩ := mem_rimFaces.1 hy'
      obtain ⟨⟨b, hb, e'⟩, -⟩ := (Finset.mem_filter.1 ha').2
      rcases hb with ⟨hm, hb⟩ | ⟨hbA, hb⟩
      · obtain ⟨hm', -⟩ := h.rank_lt_of_faceCentre_eq (e'.trans e).symm hj hb
        exact absurd (T.mate_symm _ _ hm') (by simp [hm])
      · exact htA (h.eq_of_faceCentre_eq (e'.trans e) (iff_of_false hb hj) ▸ hbA)
    have hNA : ∀ {x}, x ∈ newEdges T L t → x ∉ E₀ ∪ N₀ := by
      intro x hx hx'
      rcases Finset.mem_union.1 hx' with hx' | hx'
      · exact Finset.disjoint_left.1 (h.new_bottom t) hx hx'
      · obtain ⟨u, hu, hxu⟩ := Finset.mem_biUnion.1 hx'
        exact Finset.disjoint_left.1 (h.new_cell t u (fun e => htA (e ▸ hu)) (hmax u hu)) hx
          (mem_newEdges.1 hxu).1
    have hNR : Disjoint (newEdges T L t) (rimEdges T (sweptRim T L A)) :=
      Finset.disjoint_left.2 fun x hx hx' => hNA hx (h.rimEdges_sweptRim_subset hA hx')
    obtain ⟨g, hg, hsum⟩ := exists_step (hsolve t) (Finset.image_subset_image hLR)
      (Finset.biUnion_subset_biUnion_of_subset_left _ hLR) hNR hUR hg₀
    refine ⟨g, fun χ χ' s s' he hs => hg ?_ ?_, fun χ s hχ hs => ?_⟩
    · -- what is seen is on the next rim
      intro x hx
      refine he (Finset.mem_coe.2 ?_)
      have hupper : ∀ j ∉ L t, (t, j) ∈ sweptRim T L (insert t A) := fun j hj =>
        Finset.mem_filter.2 ⟨Finset.mem_univ _,
          ⟨(t, j), Or.inr ⟨Finset.mem_insert_self _ _, hj⟩, rfl⟩, fun ⟨b, hb, hb', e⟩ => by
          obtain ⟨-, hlt⟩ := h.rank_lt_of_faceCentre_eq e.symm hj hb'
          rcases Finset.mem_insert.1 hb with rfl | hb
          exacts [lt_irrefl _ hlt, absurd (hmax _ hb) (not_le.2 hlt)]⟩
      rcases hx with ⟨hx, hxR⟩ | hx
      · obtain ⟨a, ha, hxa⟩ := mem_rimEdges.1 (Finset.mem_coe.1 hx)
        by_cases hlow : ∃ j ∈ L t, T.faceCentre t j = T.faceCentre a.1 a.2
        · obtain ⟨j, hj, e⟩ := hlow
          rw [← faceEdges_eq (a := (t, j)) e] at hxa
          by_contra hn
          refine hxR (Finset.mem_coe.2 (mem_removedEdges.2
            ⟨Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, hxa⟩, fun hx' => ?_⟩))
          obtain ⟨⟨u, i⟩, hi, hxi⟩ := mem_rimEdges.1 hx'
          obtain ⟨rfl, hi⟩ := mem_cellFaces.1 hi
          exact hn (mem_rimEdges.2 ⟨_, hupper i (Finset.mem_compl.1 hi), hxi⟩)
        · refine mem_rimEdges.2 ⟨a, ?_, hxa⟩
          obtain ⟨⟨b, hb, e⟩, hno⟩ := (Finset.mem_filter.1 ha).2
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨b, hb.imp_right fun hb =>
            ⟨Finset.mem_insert_of_mem hb.1, hb.2⟩, e⟩, fun ⟨b', hb', hl, e'⟩ => ?_⟩
          rcases Finset.mem_insert.1 hb' with rfl | hb'
          exacts [hlow ⟨_, hl, e'⟩, hno ⟨b', hb', hl, e'⟩]
      · obtain ⟨⟨u, i⟩, hi, hxi⟩ := mem_rimEdges.1 (Finset.mem_coe.1 hx)
        obtain ⟨rfl, hi⟩ := mem_cellFaces.1 hi
        exact mem_rimEdges.2 ⟨_, hupper i (Finset.mem_compl.1 hi), hxi⟩
    · intro y hy
      refine hs (Finset.mem_coe.2 ?_)
      rcases hy with ⟨hy, hyD⟩ | hy
      · obtain ⟨a, ha, rfl⟩ := mem_rimFaces.1 (Finset.mem_coe.1 hy)
        obtain ⟨⟨b, hb, e⟩, hno⟩ := (Finset.mem_filter.1 ha).2
        refine mem_rimFaces.2 ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨b, hb.imp_right fun hb =>
          ⟨Finset.mem_insert_of_mem hb.1, hb.2⟩, e⟩, fun ⟨b', hb', hl, e'⟩ => ?_⟩, rfl⟩
        rcases Finset.mem_insert.1 hb' with hb'' | hb''
        · exact hyD (Finset.mem_coe.2 (mem_rimFaces.2 ⟨b', mem_cellFaces.2 ⟨hb'', hb'' ▸ hl⟩, e'⟩))
        · exact hno ⟨b', hb'', hl, e'⟩
      · obtain ⟨a, ha, rfl⟩ := mem_rimFaces.1 (Finset.mem_coe.1 hy)
        obtain ⟨rfl, hj⟩ := mem_cellFaces.1 ha
        rw [Finset.mem_compl] at hj
        refine mem_rimFaces.2 ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _,
          ⟨a, Or.inr ⟨Finset.mem_insert_self _ _, hj⟩, rfl⟩, fun ⟨b, hb, hb', e⟩ => ?_⟩, rfl⟩
        obtain ⟨-, hlt⟩ := h.rank_lt_of_faceCentre_eq e.symm hj hb'
        rcases Finset.mem_insert.1 hb with hb | hb
        exacts [lt_irrefl _ (hb ▸ hlt), absurd (hmax _ hb) (not_le.2 hlt)]
    -- the sums in turn
    have hdN : Disjoint N₀ (newEdges T L t) :=
      Finset.disjoint_right.2 fun x hx hx' => hNA hx (Finset.mem_union_right _ hx')
    have hdU : Disjoint U₀ U := by
      refine Finset.disjoint_left.2 fun y hy hy' => ?_
      obtain ⟨u, hu, hyu⟩ := Finset.mem_biUnion.1 hy
      obtain ⟨a, ha, rfl⟩ := mem_rimFaces.1 hyu
      obtain ⟨rfl, hj⟩ := mem_cellFaces.1 ha
      obtain ⟨b, hb, e⟩ := mem_rimFaces.1 hy'
      obtain ⟨rfl, hi⟩ := mem_cellFaces.1 hb
      exact htA (h.eq_of_faceCentre_eq e
        (iff_of_false (Finset.mem_compl.1 hi) (Finset.mem_compl.1 hj)) ▸ hu)
    rw [Finset.biUnion_insert, Finset.biUnion_insert, Finset.union_comm (newEdges T L t),
      Finset.union_comm U, assignSum_union hdN, ← hsum₀ χ s hχ hs]
    refine assignSum_congr fun χ₁ hχ₁ hb₁ => ?_
    have hE₀ : EqOn χ₁ χ ↑E₀ := fun x hx => hb₁ x fun hx' => by
      obtain ⟨u, -, hxu⟩ := Finset.mem_biUnion.1 hx'
      exact Finset.disjoint_left.1 (h.new_bottom u) hxu hx
    have hcells : ∀ {χ₂ : W → J}, (∀ x ∉ newEdges T L t, χ₂ x = χ₁ x) → ∀ u ∈ A,
        EqOn χ₂ χ₁ ↑(cellEdges T u) := fun {χ₂} hb₂ u hu x hx => hb₂ x fun hx' =>
      hNA hx' (h.cellEdges_subset hA u hu hx)
    calc
      _ = assignSum (fun p => col (colourDeg ρ T p)) (newEdges T L t) χ₁ fun χ₂ =>
          assignSum (stateSet T st χ₁) U₀ s fun s₁ =>
            (∏ p ∈ N₀, d (χ₁ p)) * ((∏ u ∈ A, cellWeight T gp gn u χ₁ s₁) *
              ((∏ p ∈ newEdges T L t, d (χ₂ p)) * assignSum (stateSet T st χ₂) U s₁ fun s₂ =>
                cellWeight T gp gn t χ₂ s₂ * g χ₂ s₂)) := by
        refine assignSum_congr fun χ₂ _ hb₂ => ?_
        rw [assignSum_union hdU, assignSum_congr_col (col' := stateSet T st χ₁) fun y hy => ?_,
          mul_assignSum]
        · refine assignSum_congr fun s₁ _ _ => ?_
          rw [mul_assignSum, mul_assignSum, mul_assignSum, mul_assignSum]
          refine assignSum_congr fun s₂ _ hs₂ => ?_
          rw [Finset.prod_insert htA, Finset.prod_union hdN,
            Finset.prod_congr rfl fun p hp => congrArg d
              (hb₂ p (Finset.disjoint_left.1 hdN hp)),
            Finset.prod_congr rfl fun u hu => cellWeight_congr gp gn (hcells hb₂ u hu)
              (s' := s₁) fun j => hs₂ _ fun hy => ?_]
          · ring
          obtain ⟨a, ha, e⟩ := mem_rimFaces.1 hy
          obtain ⟨rfl, hi⟩ := mem_cellFaces.1 ha
          rw [Finset.mem_compl] at hi
          by_cases hj : j ∈ L u
          · exact absurd (hmax u hu)
              (not_le.2 (h.rank_lt_of_faceCentre_eq e hi (b := (u, j)) hj).2)
          · exact htA (h.eq_of_faceCentre_eq (a := (u, j)) e.symm (iff_of_false hj hi) ▸ hu)
        · obtain ⟨u, hu, hyu⟩ := Finset.mem_biUnion.1 hy
          obtain ⟨a, ha, rfl⟩ := mem_rimFaces.1 hyu
          obtain ⟨rfl, -⟩ := mem_cellFaces.1 ha
          exact stateSet_congr_face st a fun x hx => hcells hb₂ a.1 hu
            (Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨a.2, Finset.mem_univ _, hx⟩))
      _ = (∏ p ∈ N₀, d (χ₁ p)) * assignSum (stateSet T st χ₁) U₀ s fun s₁ =>
          (∏ u ∈ A, cellWeight T gp gn u χ₁ s₁) * g₀ χ₁ s₁ := by
        rw [assignSum_comm, mul_assignSum]
        refine assignSum_congr fun s₁ hs₁ hb₁' => ?_
        rw [← mul_assignSum, ← mul_assignSum, hsum χ₁ s₁ (fun x hx => ?_) fun y hy => ?_]
        · rcases Finset.mem_union.1 (h.rimEdges_sweptRim_subset hA hx) with hx | hx
          · by_cases hxN : x ∈ N₀
            · exact hχ₁ x hxN
            · rw [hb₁ x hxN]; exact hχ x hx
          · exact hχ₁ x hx
        · obtain ⟨a, ha, rfl⟩ := mem_rimFaces.1 hy
          obtain ⟨⟨b, hb, e⟩, -⟩ := (Finset.mem_filter.1 ha).2
          rw [← e]
          by_cases hyU : T.faceCentre b.1 b.2 ∈ U₀
          · exact hs₁ _ hyU
          rcases hb with hb | hb
          · have hbL : b ∈ lowerRim T L := Finset.mem_filter.2 ⟨Finset.mem_univ _, hb⟩
            rw [hb₁' _ hyU, stateSet_congr_face st b fun x hx =>
              hE₀ (Finset.mem_coe.2 (mem_rimEdges.2 ⟨b, hbL, hx⟩))]
            exact hs _ (mem_rimFaces.2 ⟨b, hbL, rfl⟩)
          · exact absurd (Finset.mem_biUnion.2 ⟨b.1, hb.1, mem_rimFaces.2
              ⟨b, mem_cellFaces.2 ⟨rfl, Finset.mem_compl.2 hb.2⟩, rfl⟩⟩) hyU

/-- **A sweep with solvable tetrahedra is onto**: every function of the labels and states on the
first rim is the sum with frozen values there and a functional of those on the last. -/
theorem IsSweep.exists_systemSumWith_eq (c : k) (hc : c ≠ 0) (hd : ∀ a, ∀ j ∈ col a, d j ≠ 0)
    (f : (W → J) → (W → I₀) → k)
    (hf : ∀ ⦃χ χ' s s'⦄, EqOn χ χ' ↑(rimEdges T (lowerRim T L)) →
      EqOn s s' ↑(rimFaces T (lowerRim T L)) → f χ s = f χ' s') :
    ∃ Φ : (W → J) → (W → I₀) → k,
      (∀ ⦃χ χ' s s'⦄, EqOn χ χ' ↑(rimEdges T (upperRim T L)) →
        EqOn s s' ↑(rimFaces T (upperRim T L)) → Φ χ s = Φ χ' s') ∧
      ∀ χ₀ s₀, (∀ x ∈ rimEdges T (lowerRim T L), χ₀ x ∈ col (colourDeg ρ T x)) →
        (∀ y ∈ rimFaces T (lowerRim T L), s₀ y ∈ stateSet T st χ₀ y) →
        systemSumWith ρ T gp gn col st d c (fun χ s =>
          frozenAt (rimEdges T (lowerRim T L)) (rimFaces T (lowerRim T L)) χ₀ s₀ χ s * Φ χ s) =
          f χ₀ s₀ := by
  set E := rimEdges T (lowerRim T L)
  set F := rimFaces T (lowerRim T L)
  set N := (Finset.univ : Finset (Fin T.card)).biUnion (newEdges T L)
  set U := (Finset.univ : Finset (Fin T.card)).biUnion fun t =>
    rimFaces T (((L t)ᶜ).image (Prod.mk t))
  have hdown : ∀ t t', t ∈ Finset.univ → rank t' < rank t → t' ∈ Finset.univ := fun _ t' _ _ =>
    Finset.mem_univ t'
  obtain ⟨g, hg, hsum⟩ := h.exists_swept hsolve Finset.univ hdown
    (fun χ s => c ^ T.vertexPoints.card * (∏ p ∈ E, d (χ p))⁻¹ * f χ s)
    (fun χ χ' s s' he hs => congrArg₂ (· * ·)
      (congrArg (_ * ·⁻¹) (Finset.prod_congr rfl fun p hp => by rw [he hp])) (hf he hs))
  have hswept : sweptRim T L Finset.univ ⊆ upperRim T L := fun a ha => by
    obtain ⟨⟨b, hb, e⟩, hno⟩ := (Finset.mem_filter.1 ha).2
    have ha' : a.2 ∉ L a.1 := fun ha' => hno ⟨a, Finset.mem_univ _, ha', rfl⟩
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ha'⟩
    rcases hm : T.mate a with _ | b'
    · rfl
    · exact absurd ⟨b', Finset.mem_univ _, (h.mate_lower _ _ hm).2 ha',
        (T.cell_face a b' hm stdSimplex.barycenter).symm⟩ hno
  refine ⟨g, fun χ χ' s s' he hs => hg
    (fun x hx => he (Finset.biUnion_subset_biUnion_of_subset_left _ hswept hx))
    (fun y hy => hs (Finset.image_subset_image hswept hy)), fun χ₀ s₀ hχ₀ hs₀ => ?_⟩
  have hEN : T.edgeCentres = E ∪ N := by
    refine Finset.Subset.antisymm (fun x hx => ?_) fun x hx => ?_
    · obtain ⟨t, a, b, hab, rfl⟩ := T.mem_edgeCentres.1 hx
      exact h.cellEdges_subset hdown t (Finset.mem_univ _) (edgeCentre_mem_cellEdges t hab)
    · obtain ⟨t, ht⟩ : ∃ t, x ∈ cellEdges T t := by
        rcases Finset.mem_union.1 hx with hx | hx
        · obtain ⟨a, -, hxa⟩ := mem_rimEdges.1 hx
          exact ⟨a.1, Finset.mem_biUnion.2 ⟨a.2, Finset.mem_univ _, hxa⟩⟩
        · obtain ⟨t, -, hxt⟩ := Finset.mem_biUnion.1 hx
          exact ⟨t, (mem_newEdges.1 hxt).1⟩
      obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.1 ht
      obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hj
      exact T.mem_edgeCentres.2 ⟨t, _, _, Fin.strictMono_succAbove j
        (Fin.strictMono_succAbove m Fin.zero_lt_one), rfl⟩
  have hFU : T.faceCentres = F ∪ U := by
    refine Finset.Subset.antisymm (fun y hy => ?_) fun y hy => ?_
    · obtain ⟨t, j, rfl⟩ := T.mem_faceCentres.1 hy
      by_cases hj : j ∈ L t
      · rcases hm : T.mate (t, j) with _ | b
        · exact Finset.mem_union_left _ (mem_rimFaces.2
            ⟨(t, j), Finset.mem_filter.2 ⟨Finset.mem_univ _, hm, hj⟩, rfl⟩)
        · exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨b.1, Finset.mem_univ _,
            mem_rimFaces.2 ⟨b, mem_cellFaces.2 ⟨rfl, Finset.mem_compl.2 fun hb =>
              ((h.mate_lower _ _ hm).1 hb) hj⟩, (T.cell_face _ b hm stdSimplex.barycenter).symm⟩⟩)
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨t, Finset.mem_univ _,
          mem_rimFaces.2 ⟨(t, j), mem_cellFaces.2 ⟨rfl, Finset.mem_compl.2 hj⟩, rfl⟩⟩)
    · rcases Finset.mem_union.1 hy with hy | hy
      · obtain ⟨a, -, rfl⟩ := mem_rimFaces.1 hy
        exact T.mem_faceCentres.2 ⟨_, _, rfl⟩
      · obtain ⟨t, -, hy⟩ := Finset.mem_biUnion.1 hy
        obtain ⟨a, -, rfl⟩ := mem_rimFaces.1 hy
        exact T.mem_faceCentres.2 ⟨_, _, rfl⟩
  have hdE : Disjoint E N := Finset.disjoint_right.2 fun x hx hx' => by
    obtain ⟨t, -, hxt⟩ := Finset.mem_biUnion.1 hx
    exact Finset.disjoint_left.1 (h.new_bottom t) hxt hx'
  have hdF : Disjoint F U := by
    refine Finset.disjoint_left.2 fun y hy hy' => ?_
    obtain ⟨t, -, hyt⟩ := Finset.mem_biUnion.1 hy'
    obtain ⟨a, ha, rfl⟩ := mem_rimFaces.1 hyt
    obtain ⟨rfl, hj⟩ := mem_cellFaces.1 ha
    obtain ⟨b, hb, e⟩ := mem_rimFaces.1 hy
    obtain ⟨hm, hb⟩ := (Finset.mem_filter.1 hb).2
    obtain ⟨hm', -⟩ := h.rank_lt_of_faceCentre_eq e.symm (Finset.mem_compl.1 hj) hb
    exact absurd (T.mate_symm _ _ hm') (by simp [hm])
  set bJ : W → J := fun _ => Classical.arbitrary J
  set bI : W → I₀ := fun _ => Classical.arbitrary I₀
  set χ₁ := E.piecewise χ₀ bJ
  set s₁ := F.piecewise s₀ bI
  have hχ₁ : EqOn χ₁ χ₀ ↑E := fun x hx => Finset.piecewise_eq_of_mem _ _ _ hx
  have hs₁ : EqOn s₁ s₀ ↑F := fun x hx => Finset.piecewise_eq_of_mem _ _ _ hx
  have hfaceE : ∀ {χ χ' : W → J}, EqOn χ χ' ↑E → ∀ y ∈ F,
      stateSet T st χ y = stateSet T st χ' y := fun {χ χ'} he y hy => by
    obtain ⟨a, ha, rfl⟩ := mem_rimFaces.1 hy
    exact stateSet_congr_face st a fun x hx => he (mem_rimEdges.2 ⟨a, ha, hx⟩)
  have key := hsum χ₁ s₁ (fun x hx => by rw [hχ₁ hx]; exact hχ₀ x hx)
    (fun y hy => by rw [hs₁ hy, hfaceE hχ₁ y hy]; exact hs₀ y hy)
  rw [hf hχ₁ hs₁, Finset.prod_congr rfl fun p hp => congrArg d (hχ₁ hp)] at key
  rw [systemSumWith, hEN, hFU, assignSum_union hdE,
    assignSum_congr (F' := fun κ => if ∀ x ∈ E, κ x = χ₁ x then
      assignSum (fun p => col (colourDeg ρ T p)) N κ fun χ =>
        (∏ p ∈ E ∪ N, d (χ p)) * assignSum (stateSet T st χ) F bI fun τ =>
          if ∀ y ∈ F, τ y = s₁ y then
            assignSum (stateSet T st χ) U τ fun s => g χ s * ∏ t, cellWeight T gp gn t χ s
          else 0
      else 0) fun κ _ _ => ?_,
    assignSum_ite_eq_single (κ := χ₁) _ (fun x hx => by rw [hχ₁ hx]; exact hχ₀ x hx)
      fun x hx => Finset.piecewise_eq_of_notMem _ _ _ hx]
  swap
  · by_cases hκE : ∀ x ∈ E, κ x = χ₁ x
    · rw [if_pos hκE]
      refine assignSum_congr fun χ _ hχ => congrArg _ ?_
      rw [assignSum_union hdF]
      refine assignSum_congr fun τ _ _ => ?_
      split_ifs with hτF
      · refine assignSum_congr fun s _ hs => ?_
        rw [frozenAt, if_pos ⟨fun x hx => by
          rw [hχ x (Finset.disjoint_left.1 hdE hx), hκE x hx, hχ₁ hx],
          fun y hy => by rw [hs y (Finset.disjoint_left.1 hdF hy), hτF y hy, hs₁ hy]⟩, one_mul]
      · refine Finset.sum_eq_zero fun v _ => ?_
        refine mul_eq_zero_of_left (mul_eq_zero_of_left (if_neg fun hh => hτF fun y hy => ?_) _) _
        rw [hs₁ hy, ← hh.2 y hy]
        simp [Finset.disjoint_left.1 hdF hy]
    · rw [if_neg hκE]
      refine Finset.sum_eq_zero fun v _ => mul_eq_zero_of_right _ (Finset.sum_eq_zero fun u _ =>
        mul_eq_zero_of_left (mul_eq_zero_of_left (if_neg fun hh => hκE fun x hx => ?_) _) _)
      rw [hχ₁ hx, ← hh.1 x hx]
      simp [Finset.disjoint_left.1 hdE hx]
  rw [assignSum_congr (F' := fun χ => (∏ p ∈ E, d (χ₀ p)) * ((∏ p ∈ N, d (χ p)) *
      assignSum (stateSet T st χ) U s₁ fun s => (∏ t, cellWeight T gp gn t χ s) * g χ s))
    fun χ _ hχ => ?_, ← mul_assignSum, key]
  · have hne : ∏ p ∈ E, d (χ₀ p) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun p hp => hd _ _ (hχ₀ p hp)
    field_simp
    rw [div_pow, one_pow, one_div, inv_mul_cancel₀ (pow_ne_zero _ hc), one_mul]
  · have hχE : EqOn χ χ₁ ↑E := fun x hx => hχ x (Finset.disjoint_left.1 hdE hx)
    rw [Finset.prod_union hdE,
      Finset.prod_congr rfl fun p hp => congrArg d ((hχE hp).trans (hχ₁ hp)),
      assignSum_ite_eq_single (κ := s₁) _ (fun y hy => by
        rw [hs₁ hy, hfaceE (hχE.trans hχ₁) y hy]; exact hs₀ y hy)
        fun y hy => Finset.piecewise_eq_of_notMem _ _ _ hy, mul_assoc]
    simp only [mul_comm (g χ _)]

end FieldTheoryResults.RimSystem

end
