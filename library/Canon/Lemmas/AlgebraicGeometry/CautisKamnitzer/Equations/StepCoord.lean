/-
The coordinates of a chain on a stack chart.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Correspondence
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.StackPoints

/-!
# Coordinates on stack charts

A chain framed by the stacks of a word `w` is built from `L 0 = 0` one step at a time, the step of
index `k` being given by one element of the ring, its coordinate.  The coordinates determine the
chain, may be prescribed freely, and commute with base change; so the universal chain over the
polynomial ring has the variables as coordinates.

## Main results

* `CautisKamnitzer.IsStepCoord`: the coordinate of a step.
* `CautisKamnitzer.Chain.exists_forall_isStepCoord`: chains with given coordinates.
* `CautisKamnitzer.Chain.eq_of_forall_isStepCoord`: coordinates determine the chain.
* `CautisKamnitzer.exists_isStackUniversal_coords`: the universal chain with coordinates `X i`.
-/

noncomputable section

namespace CautisKamnitzer

open Submodule Matrix

variable {A B : Type} [CommRing A] [CommRing B] {N n : ℕ}

/-- The base change of a submodule enlarged by one vector. -/
theorem coordMap_sup_span (f : A →+* B) (S : Submodule A (Fin 2 × Fin N → A))
    (v : Fin 2 × Fin N → A) :
    coordMap f (S ⊔ span A {v}) = coordMap f S ⊔ span B {f ∘ v} := by
  refine le_antisymm (span_le.2 ?_) (sup_le (coordMap_mono le_sup_left)
    ((span_singleton_le_iff_mem _ _).2
      (comp_mem_coordMap (mem_sup_right (mem_span_singleton_self _)))))
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨l, hl, x, hx, rfl⟩ := mem_sup.1 hu
  obtain ⟨r, rfl⟩ := mem_span_singleton.1 hx
  show f ∘ (l + r • v) ∈ _
  rw [comp_add, comp_smul]
  exact add_mem (mem_sup_left (comp_mem_coordMap hl))
    (mem_sup_right (smul_mem _ _ (mem_span_singleton_self _)))

/-- `t` is the **coordinate** of the step from `L k` to `L (k+1)` in the chart of the word `w`. -/
def IsStepCoord (w : ℕ → Fin 2) {k : ℕ} (hk : k < N) (L : Chain A N n) (t : A) : Prop :=
  ∃ M : Matrix (Fin 2 × Fin N) (Fin k) A, (L.member k).IsFrameMatrix (stack w hk.le) M ∧
    L.member (k + 1) = L.member k ⊔ span A {Chain.stepVector w hk M t}

/-- A step has one coordinate. -/
theorem IsStepCoord.unique {w : ℕ → Fin 2} {k : ℕ} {hk : k < N} {L : Chain A N n} {t t' : A}
    (h : IsStepCoord w hk L t) (h' : IsStepCoord w hk L t') : t = t' := by
  obtain ⟨M, hM, e⟩ := h
  obtain ⟨M', hM', e'⟩ := h'
  obtain rfl := hM.unique hM'
  exact Chain.stepVector_injective hM (e.symm.trans e')

/-- Coordinates commute with base change. -/
theorem IsStepCoord.map {w : ℕ → Fin 2} {k : ℕ} {hk : k < N} {L : Chain A N n} {t : A}
    (h : IsStepCoord w hk L t) (f : A →+* B) : IsStepCoord w hk (L.map f) (f t) := by
  obtain ⟨M, hM, e⟩ := h
  refine ⟨M.map f, hM.coordMap f, ?_⟩
  rw [Chain.member_map, Chain.member_map, e, coordMap_sup_span, comp_stepVector]

namespace Chain

/-- Every step inside a stack chart has a coordinate. -/
theorem exists_isStepCoord {w : ℕ → Fin 2} {hn : n ≤ N} {L : Chain A N n}
    (hL : L.IsFramedBy (stackFrame w hn)) {k : ℕ} (hk : k < n) :
    ∃ t : A, IsStepCoord w (hk.trans_le hn) L t := by
  have hkN : k < N := hk.trans_le hn
  let L' := L.take (Nat.succ_le_of_lt hk)
  have hL' : L'.IsFramedBy (stackFrame w (Nat.succ_le_of_lt hkN)) := fun i => hL _
  obtain ⟨h1, h2⟩ := (isFramedBy_stackFrame_succ w hkN L').1 hL'
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin 2 × Fin N) (Fin k) A,
      (L'.truncate.space (Fin.last k)).IsFrameMatrix (stack w hkN.le) M := h1 (Fin.last k)
  obtain ⟨t, ht⟩ := exists_space_last_eq (w := w) (hn := hkN) hM h2
  have e0 : L'.truncate.space (Fin.last k) = L.member k :=
    (L.member_eq_space (k := k) (by omega)).symm
  have e1 : L'.space (Fin.last (k + 1)) = L.member (k + 1) :=
    (L.member_eq_space (k := k + 1) (by omega)).symm
  exact ⟨t, M, e0 ▸ hM, by rw [← e0, ← e1]; exact ht⟩

/-- The coordinates determine the chain. -/
theorem eq_of_forall_isStepCoord {w : ℕ → Fin 2} (hn : n ≤ N) {L L' : Chain A N n} {t : Fin n → A}
    (h : ∀ i : Fin n, IsStepCoord w (i.2.trans_le hn) L (t i))
    (h' : ∀ i : Fin n, IsStepCoord w (i.2.trans_le hn) L' (t i)) : L = L' := by
  refine ext_member fun k hk => ?_
  induction k with
  | zero => rw [member_zero, member_zero]
  | succ k ih =>
    obtain ⟨M, hM, e⟩ := h ⟨k, hk⟩
    obtain ⟨M', hM', e'⟩ := h' ⟨k, hk⟩
    have hk' := ih (Nat.le_of_succ_le hk)
    obtain rfl := hM.unique (hk' ▸ hM')
    rw [e, e', hk']

/-- There is a chain with any given coordinates. -/
theorem exists_forall_isStepCoord (w : ℕ → Fin 2) (hn : n ≤ N) (t : Fin n → A) :
    ∃ L : Chain A N n, L.IsFramedBy (stackFrame w hn) ∧
      ∀ i : Fin n, IsStepCoord w (i.2.trans_le hn) L (t i) := by
  induction n with
  | zero =>
    have hfr (i : Fin 1) : (⊥ : Submodule A _).IsFrameMatrix (stackFrame w hn i) 0 := by
      obtain rfl := Fin.fin_one_eq_zero i
      refine ⟨Matrix.ext fun a => a.elim0, ?_⟩
      rw [Matrix.mulVecLin_zero, LinearMap.range_zero]
    refine ⟨{ space := fun _ => ⊥
              space_zero := rfl
              le_succ := fun i => i.elim0
              map_shift_le := fun i => i.elim0
              finite_quotient := fun i => IsFramed.finite_quotient ⟨_, hfr i⟩
              projective_quotient := fun i => IsFramed.projective_quotient ⟨_, hfr i⟩
              rankAtStalk_quotient := fun i q => by
                have := IsFramed.rankAtStalk_quotient ⟨_, hfr i⟩ q
                rwa [Fintype.card_fin, card_index] at this },
      fun i => ⟨_, hfr i⟩, fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨L, hL, ht⟩ := ih (Nat.le_of_succ_le hn) fun i => t i.castSucc
    obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin 2 × Fin N) (Fin n) A,
        (L.space (Fin.last n)).IsFrameMatrix (stack w (Nat.le_of_succ_le hn)) M := hL (Fin.last n)
    let L₁ := L.step (w := w) (hn := hn) hM (t (Fin.last n))
    have htr : L₁.truncate = L := truncate_step _ hM _
    have hlow {k : ℕ} (hk : k ≤ n) : L₁.member k = L.member k := by
      rw [← member_truncate L₁ hk, htr]
    have hlast : L.member n = L.space (Fin.last n) := L.member_eq_space n.lt_succ_self
    refine ⟨L₁, (isFramedBy_stackFrame_succ w hn L₁).2 ⟨htr.symm ▸ hL, ?_⟩,
      fun i => Fin.lastCases ?_ (fun j => ?_) i⟩
    · rw [step_space_last _ hM]
      exact ⟨_, isFrameMatrix_step (hn := hn) hM _⟩
    · refine ⟨M, ?_, ?_⟩
      · show (L₁.member n).IsFrameMatrix _ M
        rw [hlow le_rfl, hlast]
        exact hM
      · show L₁.member (n + 1) = L₁.member n ⊔ _
        rw [hlow le_rfl, hlast, L₁.member_eq_space (k := n + 1) (by omega)]
        exact step_space_last _ hM _
    · obtain ⟨M', hM', e⟩ := ht j
      refine ⟨M', ?_, ?_⟩
      · show (L₁.member j).IsFrameMatrix _ M'
        rw [hlow (le_of_lt j.2)]
        exact hM'
      · show L₁.member ((j : ℕ) + 1) = L₁.member j ⊔ _
        rw [hlow j.2, hlow (le_of_lt j.2)]
        exact e

end Chain

/-- The universal chain of a stack chart may be taken with the variables as coordinates. -/
theorem exists_isStackUniversal_coords (w : ℕ → Fin 2) (hn : n ≤ N) :
    ∃ L : Chain (MvPolynomial (Fin n) ℂ) N n, IsStackUniversal w hn L ∧
      ∀ i : Fin n, IsStepCoord w (i.2.trans_le hn) L (MvPolynomial.X i) := by
  obtain ⟨L, hL, hX⟩ := Chain.exists_forall_isStepCoord w hn fun i : Fin n =>
    (MvPolynomial.X i : MvPolynomial (Fin n) ℂ)
  refine ⟨L, ⟨hL, fun A _ _ L' hL' => ?_⟩, hX⟩
  choose t ht using fun i : Fin n => Chain.exists_isStepCoord hL' i.2
  refine ⟨MvPolynomial.aeval t, Chain.eq_of_forall_isStepCoord hn (w := w) (t := t)
    (fun i => ?_) ht, fun φ hφ => MvPolynomial.algHom_ext fun i => ?_⟩
  · have := (hX i).map (MvPolynomial.aeval t).toRingHom
    simpa using this
  · rw [MvPolynomial.aeval_X]
    exact IsStepCoord.unique (hφ ▸ (hX i).map φ.toRingHom) (ht i)

end CautisKamnitzer
