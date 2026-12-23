/-
Markov moves between braids whose strands are labelled by the components of the closure.
-/
import Canon.Braid.Closure
import Canon.Braid.Perm
import Canon.Lemmas.Braid.ExponentSum
import Canon.Lemmas.Braid.Geometric
import Canon.Lemmas.Braid.MarkovWord
import Canon.Lemmas.Braid.PureStabilisation

/-!
# Labelled Markov equivalence

A labelled braid is a braid `β` on `n` strands together with a label `lab k` for every slot
`k : Fin n`; the labelling is meant to be constant on the cycles of the permutation of the
braid, the label of a slot being the number of the component of the closed braid that passes
through the slot.  A Markov move comes with a correspondence between the slots of the two
braids, and a labelled Markov move is a Markov move under which corresponding slots have the
same label:

* conjugation `β ↦ α⁻¹ * β * α`: the slot `k` of the new braid is the slot `toPerm n α k` of
  the old one (for the words: the closed braid of `w₁ ++ w₂` is the closed braid of `w₂ ++ w₁`
  turned by the part `w₁`, and the strand that starts `w₁` in the slot `k` starts `w₂` in the
  slot `strandPerm w₁ k`);
* stabilisation `β ↦ inclSucc β * σ i ^ ±1`, `i` the last slot of `β`: the old slots keep
  their labels, and the new last slot gets the label of the slot `i`, with which it shares
  its component.

## Main definitions

* `Braid.LMarkovMove`, `Braid.LMarkovEquiv`: labelled Markov moves and the equivalence relation
  that they generate, on `(n : ℕ) × BraidGroup n × (Fin n → ι)`.
* `Braid.LConjEquiv`, `Braid.LStabEquiv`: conjugacy of labelled braids, and conjugacy to a
  single labelled stabilisation of a conjugate: what keeps track of the numbers of the moves.

## Main statements

* `Braid.LMarkovEquiv.markovEquiv`: forgetting the labels.
* `Braid.LMarkovEquiv.forall_toPerm_iff`: labelled Markov equivalence keeps the labellings that
  are constant on the cycles of the permutation of the braid.
* `Braid.LMarkovEquiv.inv`: inverting the braids keeps labelled Markov equivalence.
* `Braid.rel_of_lMarkovEquiv`: the labelled form of `Braid.rel_of_markovEquiv`, for the users
  who work with words.

The labelled form of the hard direction of Markov's theorem is
`Braid.lMarkovEquiv_of_isotopic_closedBraids` in `Canon.Lemmas.PLMarkov.Assembly`.
-/

open scoped Manifold

namespace Braid

variable {ι : Type*}

/-- `IsLabelledStabilisation x y` says that the labelled braid `y` is a stabilisation of the
labelled braid `x`: the braid of `y` is a stabilisation of the braid `γ` of `x`, one of the two
braids `γ * σ i` and `γ * (σ i)⁻¹` on one more strand, `i` being the last slot of `γ`; the slots
of `γ` keep their labels, and the new last slot has the label of the slot `i`. -/
def IsLabelledStabilisation (x y : (n : ℕ) × BraidGroup n × (Fin n → ι)) : Prop :=
  ∃ i : Fin x.1, i.val + 1 = x.1 ∧
    (y = ⟨x.1 + 1, BraidGroup.inclSucc x.1 x.2.1 * BraidGroup.σ (n := x.1 + 1) i,
        Fin.snoc (α := fun _ => ι) x.2.2 (x.2.2 i)⟩ ∨
      y = ⟨x.1 + 1, BraidGroup.inclSucc x.1 x.2.1 * (BraidGroup.σ (n := x.1 + 1) i)⁻¹,
        Fin.snoc (α := fun _ => ι) x.2.2 (x.2.2 i)⟩)

/-- `LMarkovMove x y` says that one labelled Markov move turns the labelled braid `x` into the
labelled braid `y`: a conjugation `γ ↦ α⁻¹ * γ * α`, under which the slot `k` gets the label
that the slot `toPerm n α k` had, a labelled stabilisation, or the inverse of a labelled
stabilisation. -/
def LMarkovMove (x y : (n : ℕ) × BraidGroup n × (Fin n → ι)) : Prop :=
  (∃ α : BraidGroup x.1, y = ⟨x.1, α⁻¹ * x.2.1 * α, x.2.2 ∘ BraidGroup.toPerm x.1 α⟩) ∨
    IsLabelledStabilisation x y ∨ IsLabelledStabilisation y x

/-- `LMarkovEquiv x y` says that the labelled braids `x` and `y` are joined by labelled Markov
moves: they are related by the equivalence relation that these moves generate. -/
def LMarkovEquiv (x y : (n : ℕ) × BraidGroup n × (Fin n → ι)) : Prop :=
  Relation.EqvGen LMarkovMove x y

/-- A labelled stabilisation is a stabilisation. -/
theorem IsLabelledStabilisation.isStabilisation {x y : (n : ℕ) × BraidGroup n × (Fin n → ι)}
    (h : IsLabelledStabilisation x y) : IsStabilisation ⟨x.1, x.2.1⟩ ⟨y.1, y.2.1⟩ := by
  obtain ⟨i, hi, rfl | rfl⟩ := h
  · exact ⟨i, hi, Or.inl rfl⟩
  · exact ⟨i, hi, Or.inr rfl⟩

/-- A labelled Markov move is a Markov move. -/
theorem LMarkovMove.markovMove {x y : (n : ℕ) × BraidGroup n × (Fin n → ι)}
    (h : LMarkovMove x y) : MarkovMove ⟨x.1, x.2.1⟩ ⟨y.1, y.2.1⟩ := by
  rcases h with ⟨α, rfl⟩ | h | h
  · exact Or.inl ⟨α, rfl⟩
  · exact Or.inr (Or.inl h.isStabilisation)
  · exact Or.inr (Or.inr h.isStabilisation)

/-- Forgetting the labels: labelled Markov equivalent braids are Markov equivalent. -/
theorem LMarkovEquiv.markovEquiv {x y : (n : ℕ) × BraidGroup n × (Fin n → ι)}
    (h : LMarkovEquiv x y) : MarkovEquiv ⟨x.1, x.2.1⟩ ⟨y.1, y.2.1⟩ := by
  induction h with
  | rel x y h => exact Relation.EqvGen.rel _ _ h.markovMove
  | refl x => exact Relation.EqvGen.refl _
  | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y z _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- A labelled braid is labelled Markov equivalent to itself. -/
theorem LMarkovEquiv.refl (x : (n : ℕ) × BraidGroup n × (Fin n → ι)) : LMarkovEquiv x x :=
  Relation.EqvGen.refl x

/-- Labelled Markov equivalence is symmetric. -/
theorem LMarkovEquiv.symm {x y : (n : ℕ) × BraidGroup n × (Fin n → ι)} (h : LMarkovEquiv x y) :
    LMarkovEquiv y x :=
  Relation.EqvGen.symm x y h

/-- Labelled Markov equivalence is transitive. -/
theorem LMarkovEquiv.trans {x y z : (n : ℕ) × BraidGroup n × (Fin n → ι)}
    (h₁ : LMarkovEquiv x y) (h₂ : LMarkovEquiv y z) : LMarkovEquiv x z :=
  Relation.EqvGen.trans x y z h₁ h₂

/-- A labelled Markov move gives labelled Markov equivalent braids. -/
theorem LMarkovEquiv.of_move {x y : (n : ℕ) × BraidGroup n × (Fin n → ι)}
    (h : LMarkovMove x y) : LMarkovEquiv x y :=
  Relation.EqvGen.rel x y h

/-- Conjugation, with the labels carried along the conjugating braid. -/
theorem LMarkovEquiv.conj {n : ℕ} (α γ : BraidGroup n) (lab : Fin n → ι) :
    LMarkovEquiv (⟨n, γ, lab⟩ : (n : ℕ) × BraidGroup n × (Fin n → ι))
      ⟨n, α⁻¹ * γ * α, lab ∘ BraidGroup.toPerm n α⟩ :=
  LMarkovEquiv.of_move (Or.inl ⟨α, rfl⟩)

/-- The positive stabilisation, the new slot with the label of the last old one. -/
theorem LMarkovEquiv.stab {n : ℕ} (γ : BraidGroup (n + 1)) (lab : Fin (n + 1) → ι) :
    LMarkovEquiv (⟨n + 1, γ, lab⟩ : (n : ℕ) × BraidGroup n × (Fin n → ι))
      ⟨n + 2, BraidGroup.inclSucc (n + 1) γ * BraidGroup.σ (n := n + 2) (Fin.last n),
        Fin.snoc (α := fun _ => ι) lab (lab (Fin.last n))⟩ :=
  LMarkovEquiv.of_move (Or.inr (Or.inl ⟨Fin.last n, rfl, Or.inl rfl⟩))

/-- The negative stabilisation, the new slot with the label of the last old one. -/
theorem LMarkovEquiv.stab_inv {n : ℕ} (γ : BraidGroup (n + 1)) (lab : Fin (n + 1) → ι) :
    LMarkovEquiv (⟨n + 1, γ, lab⟩ : (n : ℕ) × BraidGroup n × (Fin n → ι))
      ⟨n + 2, BraidGroup.inclSucc (n + 1) γ * (BraidGroup.σ (n := n + 2) (Fin.last n))⁻¹,
        Fin.snoc (α := fun _ => ι) lab (lab (Fin.last n))⟩ :=
  LMarkovEquiv.of_move (Or.inr (Or.inl ⟨Fin.last n, rfl, Or.inr rfl⟩))

/-! ### Labellings that are constant on the cycles -/

/-! ### Conjugacy and single stabilisations -/

/-- `LConjEquiv x y` says that the labelled braids `x` and `y` are joined by labelled
conjugations alone. -/
def LConjEquiv (x y : (n : ℕ) × BraidGroup n × (Fin n → ι)) : Prop :=
  Relation.EqvGen
    (fun x y => ∃ α : BraidGroup x.1,
      y = ⟨x.1, α⁻¹ * x.2.1 * α, x.2.2 ∘ BraidGroup.toPerm x.1 α⟩) x y

/-- A labelled braid is conjugate to itself. -/
theorem LConjEquiv.refl (x : (n : ℕ) × BraidGroup n × (Fin n → ι)) : LConjEquiv x x :=
  Relation.EqvGen.refl x

/-- Conjugacy of labelled braids is symmetric. -/
theorem LConjEquiv.symm {x y : (n : ℕ) × BraidGroup n × (Fin n → ι)} (h : LConjEquiv x y) :
    LConjEquiv y x :=
  Relation.EqvGen.symm x y h

/-- Conjugacy of labelled braids is transitive. -/
theorem LConjEquiv.trans {x y z : (n : ℕ) × BraidGroup n × (Fin n → ι)}
    (h₁ : LConjEquiv x y) (h₂ : LConjEquiv y z) : LConjEquiv x z :=
  Relation.EqvGen.trans x y z h₁ h₂

/-- One conjugation, with the labels carried along the conjugating braid. -/
theorem LConjEquiv.conj {n : ℕ} (α γ : BraidGroup n) (lab : Fin n → ι) :
    LConjEquiv (⟨n, γ, lab⟩ : (n : ℕ) × BraidGroup n × (Fin n → ι))
      ⟨n, α⁻¹ * γ * α, lab ∘ BraidGroup.toPerm n α⟩ :=
  Relation.EqvGen.rel _ _ ⟨α, rfl⟩

/-- Conjugate labelled braids are labelled Markov equivalent. -/
theorem LConjEquiv.lMarkovEquiv {x y : (n : ℕ) × BraidGroup n × (Fin n → ι)}
    (h : LConjEquiv x y) : LMarkovEquiv x y :=
  h.mono fun _ _ hxy => Or.inl hxy

/-- Conjugation keeps the exponent sum. -/
theorem LConjEquiv.exponentSum_eq {x y : (n : ℕ) × BraidGroup n × (Fin n → ι)}
    (h : LConjEquiv x y) :
    Multiplicative.toAdd (BraidGroup.exponentSum x.1 x.2.1) =
      Multiplicative.toAdd (BraidGroup.exponentSum y.1 y.2.1) := by
  induction h with
  | rel x y h =>
    obtain ⟨α, rfl⟩ := h
    rw [BraidGroup.toAdd_exponentSum_mul, BraidGroup.toAdd_exponentSum_mul,
      BraidGroup.toAdd_exponentSum_inv]
    ring
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- `LStabEquiv x y` says that the labelled braid `x` is conjugate to a labelled stabilisation
of a conjugate of `y`: exactly one stabilisation, of either sign, separates the two. -/
def LStabEquiv (x y : (n : ℕ) × BraidGroup n × (Fin n → ι)) : Prop :=
  ∃ x' y', LConjEquiv x x' ∧ IsLabelledStabilisation y' x' ∧ LConjEquiv y' y

/-- A single stabilisation gives labelled Markov equivalent braids. -/
theorem LStabEquiv.lMarkovEquiv {x y : (n : ℕ) × BraidGroup n × (Fin n → ι)}
    (h : LStabEquiv x y) : LMarkovEquiv x y := by
  obtain ⟨x', y', h₁, h₂, h₃⟩ := h
  exact (h₁.lMarkovEquiv.trans (LMarkovEquiv.of_move (Or.inr (Or.inr h₂)))).trans h₃.lMarkovEquiv

/-- A conjugate of the stabilised braid is as good as the braid itself. -/
theorem LConjEquiv.trans_lStabEquiv {x y z : (n : ℕ) × BraidGroup n × (Fin n → ι)}
    (h : LConjEquiv x y) (h' : LStabEquiv y z) : LStabEquiv x z := by
  obtain ⟨x', y', h₁, h₂, h₃⟩ := h'
  exact ⟨x', y', h.trans h₁, h₂, h₃⟩

/-- A conjugate of the braid that is stabilised is as good as the braid itself. -/
theorem LStabEquiv.trans_lConjEquiv {x y z : (n : ℕ) × BraidGroup n × (Fin n → ι)}
    (h : LStabEquiv x y) (h' : LConjEquiv y z) : LStabEquiv x z := by
  obtain ⟨x', y', h₁, h₂, h₃⟩ := h
  exact ⟨x', y', h₁, h₂, h₃.trans h'⟩

/-- A labelling is constant on the cycles of the permutation of the strands of a word if and
only if it is constant on the cycles of the permutation of the braid of the word. -/
theorem forall_strandPerm_iff {n : ℕ} (w : List (Fin (n - 1) × Bool)) (lab : Fin n → ι) :
    (∀ k, lab (strandPerm w k) = lab k) ↔
      ∀ k, lab (BraidGroup.toPerm n (BraidGroup.mk n (FreeGroup.mk w)) k) = lab k := by
  rw [strandPerm_eq_toPerm_inv]
  constructor
  · intro h k
    have := h (BraidGroup.toPerm n (BraidGroup.mk n (FreeGroup.mk w)) k)
    simpa using this.symm
  · intro h k
    have := h ((BraidGroup.toPerm n (BraidGroup.mk n (FreeGroup.mk w)))⁻¹ k)
    simpa using this.symm

/-- The permutation of a stabilisation. -/
theorem toPerm_inclSucc_mul_σ_apply {m : ℕ} (β : BraidGroup m) (i : Fin m) (hi : i.val + 1 = m)
    (ε : Bool) (k : Fin (m + 1)) :
    BraidGroup.toPerm (m + 1) (BraidGroup.inclSucc m β *
        (if ε then BraidGroup.σ (n := m + 1) i else (BraidGroup.σ (n := m + 1) i)⁻¹)) k =
      BraidGroup.toPerm (m + 1) (BraidGroup.inclSucc m β)
        (Equiv.swap i.castSucc (Fin.last m) k) := by
  have h : BraidGroup.adjSwap (m + 1) i = Equiv.swap i.castSucc (Fin.last m) := by
    unfold BraidGroup.adjSwap
    congr 1
    exact Fin.ext hi
  cases ε <;> simp [map_mul, BraidGroup.toPerm_σ, BraidGroup.toPerm_σ_inv, h]

/-- A labelled stabilisation keeps the labellings that are constant on the cycles of the
permutation of the braid, in both directions. -/
theorem IsLabelledStabilisation.forall_toPerm_iff
    {x y : (n : ℕ) × BraidGroup n × (Fin n → ι)} (h : IsLabelledStabilisation x y) :
    (∀ k, x.2.2 (BraidGroup.toPerm x.1 x.2.1 k) = x.2.2 k) ↔
      ∀ k, y.2.2 (BraidGroup.toPerm y.1 y.2.1 k) = y.2.2 k := by
  obtain ⟨m, β, lab⟩ := x
  obtain ⟨i, hi, hy⟩ := h
  have hy' : ∃ ε : Bool, y = ⟨m + 1, BraidGroup.inclSucc m β *
      (if ε then BraidGroup.σ (n := m + 1) i else (BraidGroup.σ (n := m + 1) i)⁻¹),
      Fin.snoc (α := fun _ => ι) lab (lab i)⟩ := by
    rcases hy with rfl | rfl
    · exact ⟨true, rfl⟩
    · exact ⟨false, rfl⟩
  obtain ⟨ε, rfl⟩ := hy'
  simp only
  have hi' : (i : Fin m).castSucc ≠ Fin.last m := (Fin.castSucc_lt_last i).ne
  constructor
  · intro hx k
    rw [toPerm_inclSucc_mul_σ_apply β i hi]
    induction k using Fin.lastCases with
    | last =>
      rw [Equiv.swap_apply_right, BraidGroup.toPerm_inclSucc_castSucc, Fin.snoc_castSucc,
        Fin.snoc_last, hx]
    | cast j =>
      by_cases hj : j = i
      · subst hj
        rw [Equiv.swap_apply_left, BraidGroup.toPerm_inclSucc_last, Fin.snoc_castSucc,
          Fin.snoc_last]
      · rw [Equiv.swap_apply_of_ne_of_ne (fun h => hj (Fin.castSucc_injective _ h))
          (Fin.castSucc_lt_last j).ne, BraidGroup.toPerm_inclSucc_castSucc, Fin.snoc_castSucc,
          Fin.snoc_castSucc, hx]
  · intro hyy j
    by_cases hj : j = i
    · subst hj
      have := hyy (Fin.last m)
      rw [toPerm_inclSucc_mul_σ_apply β j hi, Equiv.swap_apply_right,
        BraidGroup.toPerm_inclSucc_castSucc, Fin.snoc_castSucc, Fin.snoc_last] at this
      exact this
    · have := hyy j.castSucc
      rw [toPerm_inclSucc_mul_σ_apply β i hi,
        Equiv.swap_apply_of_ne_of_ne (fun h => hj (Fin.castSucc_injective _ h))
          (Fin.castSucc_lt_last j).ne, BraidGroup.toPerm_inclSucc_castSucc, Fin.snoc_castSucc,
        Fin.snoc_castSucc] at this
      exact this

/-- A labelled Markov move keeps the labellings that are constant on the cycles of the
permutation of the braid, in both directions. -/
theorem LMarkovMove.forall_toPerm_iff {x y : (n : ℕ) × BraidGroup n × (Fin n → ι)}
    (h : LMarkovMove x y) :
    (∀ k, x.2.2 (BraidGroup.toPerm x.1 x.2.1 k) = x.2.2 k) ↔
      ∀ k, y.2.2 (BraidGroup.toPerm y.1 y.2.1 k) = y.2.2 k := by
  rcases h with ⟨α, rfl⟩ | h | h
  · obtain ⟨m, β, lab⟩ := x
    simp only [map_mul, map_inv, Function.comp_apply, Equiv.Perm.mul_apply]
    constructor
    · intro hx k
      have := hx (BraidGroup.toPerm m α k)
      simpa using this
    · intro hy k
      have := hy ((BraidGroup.toPerm m α)⁻¹ k)
      simpa using this
  · exact h.forall_toPerm_iff
  · exact h.forall_toPerm_iff.symm

/-- Labelled Markov equivalence keeps the labellings that are constant on the cycles of the
permutation of the braid. -/
theorem LMarkovEquiv.forall_toPerm_iff {x y : (n : ℕ) × BraidGroup n × (Fin n → ι)}
    (h : LMarkovEquiv x y) :
    (∀ k, x.2.2 (BraidGroup.toPerm x.1 x.2.1 k) = x.2.2 k) ↔
      ∀ k, y.2.2 (BraidGroup.toPerm y.1 y.2.1 k) = y.2.2 k := by
  induction h with
  | rel x y h => exact h.forall_toPerm_iff
  | refl x => exact Iff.rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-! ### Inverses -/

/-- The labelling of a labelled stabilisation does not change when the last two slots are
exchanged. -/
theorem snoc_comp_adjSwap {m : ℕ} (L : Fin m → ι) (i : Fin m) (hi : i.val + 1 = m) :
    (Fin.snoc (α := fun _ => ι) L (L i) : Fin (m + 1) → ι) ∘ BraidGroup.adjSwap (m + 1) i =
      Fin.snoc (α := fun _ => ι) L (L i) := by
  have h1 : BraidGroup.adjSwap (m + 1) i = Equiv.swap i.castSucc (Fin.last m) := by
    unfold BraidGroup.adjSwap
    congr 1
    exact Fin.ext hi
  funext k
  rw [Function.comp_apply, h1]
  by_cases hk1 : k = i.castSucc
  · rw [hk1, Equiv.swap_apply_left, Fin.snoc_last, Fin.snoc_castSucc]
  · by_cases hk2 : k = Fin.last m
    · rw [hk2, Equiv.swap_apply_right, Fin.snoc_last, Fin.snoc_castSucc]
    · rw [Equiv.swap_apply_of_ne_of_ne hk1 hk2]

/-- The inverse of a labelled stabilisation of a braid is, up to conjugation, a labelled
stabilisation of the inverse of the braid. -/
theorem IsLabelledStabilisation.lStabEquiv_inv
    {x y : (n : ℕ) × BraidGroup n × (Fin n → ι)} (h : IsLabelledStabilisation x y) :
    LStabEquiv (⟨y.1, y.2.1⁻¹, y.2.2⟩ : (n : ℕ) × BraidGroup n × (Fin n → ι))
      ⟨x.1, x.2.1⁻¹, x.2.2⟩ := by
  obtain ⟨m, β, L⟩ := x
  obtain ⟨i, hi, hy⟩ := h
  replace hi : i.val + 1 = m := hi
  set L' : Fin (m + 1) → ι := Fin.snoc (α := fun _ => ι) L (L i) with hL'
  have hswap : L' ∘ BraidGroup.adjSwap (m + 1) i = L' := snoc_comp_adjSwap L i hi
  -- the stabilisations of the inverse braid, conjugated by the last generator
  have key : ∀ s : BraidGroup (m + 1), (s = BraidGroup.σ (n := m + 1) i ∨
      s = (BraidGroup.σ (n := m + 1) i)⁻¹) →
      LStabEquiv (⟨m + 1, (BraidGroup.inclSucc m β * s)⁻¹, L'⟩ :
          (n : ℕ) × BraidGroup n × (Fin n → ι)) ⟨m, β⁻¹, L⟩ := by
    intro s hs
    have h1 : IsLabelledStabilisation (⟨m, β⁻¹, L⟩ : (n : ℕ) × BraidGroup n × (Fin n → ι))
        ⟨m + 1, BraidGroup.inclSucc m β⁻¹ * s⁻¹, L'⟩ := by
      refine ⟨i, hi, ?_⟩
      rcases hs with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl (by rw [inv_inv])
    have h2 := LConjEquiv.conj s (BraidGroup.inclSucc m β⁻¹ * s⁻¹) L'
    have h3 : L' ∘ BraidGroup.toPerm (m + 1) s = L' := by
      rcases hs with rfl | rfl
      · rw [BraidGroup.toPerm_σ]
        exact hswap
      · rw [BraidGroup.toPerm_σ_inv]
        exact hswap
    have h4 : s⁻¹ * (BraidGroup.inclSucc m β⁻¹ * s⁻¹) * s = (BraidGroup.inclSucc m β * s)⁻¹ := by
      rw [map_inv]
      group
    rw [h3, h4] at h2
    exact ⟨_, _, h2.symm, h1, LConjEquiv.refl _⟩
  rcases hy with rfl | rfl
  · exact key _ (Or.inl rfl)
  · exact key _ (Or.inr rfl)

/-- **Inverting the braids keeps labelled Markov equivalence.** -/
theorem LMarkovEquiv.inv {x y : (n : ℕ) × BraidGroup n × (Fin n → ι)} (h : LMarkovEquiv x y) :
    LMarkovEquiv (⟨x.1, x.2.1⁻¹, x.2.2⟩ : (n : ℕ) × BraidGroup n × (Fin n → ι))
      ⟨y.1, y.2.1⁻¹, y.2.2⟩ := by
  induction h with
  | rel x y h =>
    rcases h with ⟨α, rfl⟩ | h | h
    · have h1 := LMarkovEquiv.conj α x.2.1⁻¹ x.2.2
      have h2 : α⁻¹ * x.2.1⁻¹ * α = (α⁻¹ * x.2.1 * α)⁻¹ := by group
      rw [h2] at h1
      exact h1
    · exact h.lStabEquiv_inv.lMarkovEquiv.symm
    · exact h.lStabEquiv_inv.lMarkovEquiv
  | refl x => exact LMarkovEquiv.refl _
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Inverting the braids keeps conjugacy of labelled braids. -/
theorem LConjEquiv.inv {x y : (n : ℕ) × BraidGroup n × (Fin n → ι)} (h : LConjEquiv x y) :
    LConjEquiv (⟨x.1, x.2.1⁻¹, x.2.2⟩ : (n : ℕ) × BraidGroup n × (Fin n → ι))
      ⟨y.1, y.2.1⁻¹, y.2.2⟩ := by
  induction h with
  | rel x y h =>
    obtain ⟨α, rfl⟩ := h
    have h1 := LConjEquiv.conj α x.2.1⁻¹ x.2.2
    have h2 : α⁻¹ * x.2.1⁻¹ * α = (α⁻¹ * x.2.1 * α)⁻¹ := by group
    rw [h2] at h1
    exact h1
  | refl x => exact LConjEquiv.refl _
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Inverting the braids keeps the property of being a single stabilisation up to conjugation. -/
theorem LStabEquiv.inv {x y : (n : ℕ) × BraidGroup n × (Fin n → ι)} (h : LStabEquiv x y) :
    LStabEquiv (⟨x.1, x.2.1⁻¹, x.2.2⟩ : (n : ℕ) × BraidGroup n × (Fin n → ι))
      ⟨y.1, y.2.1⁻¹, y.2.2⟩ := by
  obtain ⟨x', y', h₁, h₂, h₃⟩ := h
  exact (h₁.inv.trans_lStabEquiv h₂.lStabEquiv_inv).trans_lConjEquiv h₃.inv

/-! ### Words -/

/-- With a single label, Markov equivalent braids are labelled Markov equivalent, whatever their
labellings. -/
theorem LMarkovEquiv.of_markovEquiv [Unique ι] {x y : (n : ℕ) × BraidGroup n × (Fin n → ι)}
    (h : MarkovEquiv ⟨x.1, x.2.1⟩ ⟨y.1, y.2.1⟩) : LMarkovEquiv x y := by
  have key : ∀ a b : Σ n, BraidGroup n, MarkovEquiv a b →
      ∀ (la : Fin a.1 → ι) (lb : Fin b.1 → ι),
        LMarkovEquiv (⟨a.1, a.2, la⟩ : (n : ℕ) × BraidGroup n × (Fin n → ι)) ⟨b.1, b.2, lb⟩ := by
    intro a b hab
    induction hab with
    | rel a b hmove =>
      intro la lb
      refine LMarkovEquiv.of_move ?_
      rcases hmove with ⟨α, rfl⟩ | ⟨i, hi, rfl | rfl⟩ | ⟨i, hi, rfl | rfl⟩
      · exact Or.inl ⟨α, by rw [Subsingleton.elim lb (la ∘ BraidGroup.toPerm a.1 α)]⟩
      · exact Or.inr (Or.inl ⟨i, hi, Or.inl (by
          rw [Subsingleton.elim lb (Fin.snoc (α := fun _ => ι) la (la i))])⟩)
      · exact Or.inr (Or.inl ⟨i, hi, Or.inr (by
          rw [Subsingleton.elim lb (Fin.snoc (α := fun _ => ι) la (la i))])⟩)
      · exact Or.inr (Or.inr ⟨i, hi, Or.inl (by
          rw [Subsingleton.elim la (Fin.snoc (α := fun _ => ι) lb (lb i))])⟩)
      · exact Or.inr (Or.inr ⟨i, hi, Or.inr (by
          rw [Subsingleton.elim la (Fin.snoc (α := fun _ => ι) lb (lb i))])⟩)
    | refl a =>
      intro la lb
      rw [Subsingleton.elim la lb]
      exact LMarkovEquiv.refl _
    | symm a b _ ih => exact fun la lb => (ih lb la).symm
    | trans a b c _ _ ih₁ ih₂ =>
      exact fun la lc => (ih₁ la fun _ => default).trans (ih₂ (fun _ => default) lc)
  exact key ⟨x.1, x.2.1⟩ ⟨y.1, y.2.1⟩ h x.2.2 y.2.2

/-- **From labelled Markov equivalence to a relation on labelled words.**  An equivalence
relation on labelled braid words that relates two words of one braid with the same labels, the
products `w₁ w₂` and `w₂ w₁` with the labels carried along `w₁`, and, on at least one strand, a
word with the word on one more strand that puts the last generator or its inverse in front of
it, the new slot with the label of the last old one, relates any two labelled words whose
labelled braids are labelled Markov equivalent.  The labellings that occur are constant on the
cycles of the permutations of the words. -/
theorem rel_of_lMarkovEquiv
    (R : ((n : ℕ) × List (Fin (n - 1) × Bool) × (Fin n → ι)) →
      ((n : ℕ) × List (Fin (n - 1) × Bool) × (Fin n → ι)) → Prop)
    (hR : Equivalence R)
    (h_mk : ∀ (n : ℕ) (w w' : List (Fin (n - 1) × Bool)) (lab : Fin n → ι),
      (∀ k, lab (strandPerm w k) = lab k) →
      BraidGroup.mk n (FreeGroup.mk w) = BraidGroup.mk n (FreeGroup.mk w') →
      R ⟨n, w, lab⟩ ⟨n, w', lab⟩)
    (h_comm : ∀ (n : ℕ) (w₁ w₂ : List (Fin (n - 1) × Bool)) (lab lab' : Fin n → ι),
      (∀ k, lab (strandPerm (w₁ ++ w₂) k) = lab k) → (∀ k, lab' (strandPerm w₁ k) = lab k) →
      R ⟨n, w₁ ++ w₂, lab⟩ ⟨n, w₂ ++ w₁, lab'⟩)
    (h_stab : ∀ (n : ℕ) (hn : 0 < n) (w : List (Fin (n - 1) × Bool)) (e : Bool)
      (lab : Fin n → ι) (lab' : Fin (n + 1) → ι),
      (∀ k, lab (strandPerm w k) = lab k) → (∀ k : Fin n, lab' k.castSucc = lab k) →
      lab' (Fin.last n) = lab ⟨n - 1, by omega⟩ →
      R ⟨n + 1, ((⟨n - 1, by omega⟩ : Fin (n + 1 - 1)), e) ::
        w.map fun x => ((⟨x.1.val, by omega⟩ : Fin (n + 1 - 1)), x.2), lab'⟩ ⟨n, w, lab⟩)
    {n n' : ℕ} (w : List (Fin (n - 1) × Bool)) (w' : List (Fin (n' - 1) × Bool))
    (lab : Fin n → ι) (lab' : Fin n' → ι) (hlab : ∀ k, lab (strandPerm w k) = lab k)
    (h : LMarkovEquiv (⟨n, BraidGroup.mk n (FreeGroup.mk w), lab⟩ :
        (n : ℕ) × BraidGroup n × (Fin n → ι))
      ⟨n', BraidGroup.mk n' (FreeGroup.mk w'), lab'⟩) :
    R ⟨n, w, lab⟩ ⟨n', w', lab'⟩ := by
  -- every braid has a word
  have word : ∀ {m : ℕ} (β : BraidGroup m),
      ∃ u : List (Fin (m - 1) × Bool), BraidGroup.mk m (FreeGroup.mk u) = β := by
    intro m β
    obtain ⟨W, rfl⟩ := BraidGroup.mk_surjective m β
    obtain ⟨u, rfl⟩ := Quot.exists_rep W
    exact ⟨u, rfl⟩
  -- a labelling that is constant on the cycles of a braid is so for every word of the braid
  have inv : ∀ {m : ℕ} {β : BraidGroup m} {L : Fin m → ι}
      (_ : ∀ k, L (BraidGroup.toPerm m β k) = L k) (v : List (Fin (m - 1) × Bool)),
      BraidGroup.mk m (FreeGroup.mk v) = β → ∀ k, L (strandPerm v k) = L k := by
    intro m β L hL v hv
    rw [forall_strandPerm_iff, hv]
    exact hL
  -- the relation on labelled braids: any two words of the two braids are related
  have key : ∀ x y : (n : ℕ) × BraidGroup n × (Fin n → ι), LMarkovEquiv x y →
      (∀ k, x.2.2 (BraidGroup.toPerm x.1 x.2.1 k) = x.2.2 k) →
      ∀ (v : List (Fin (x.1 - 1) × Bool)) (v' : List (Fin (y.1 - 1) × Bool)),
        BraidGroup.mk x.1 (FreeGroup.mk v) = x.2.1 → BraidGroup.mk y.1 (FreeGroup.mk v') = y.2.1 →
          R ⟨x.1, v, x.2.2⟩ ⟨y.1, v', y.2.2⟩ := by
    -- a stabilisation
    have stab : ∀ x y : (n : ℕ) × BraidGroup n × (Fin n → ι), IsLabelledStabilisation x y →
        (∀ k, x.2.2 (BraidGroup.toPerm x.1 x.2.1 k) = x.2.2 k) →
        ∀ (v : List (Fin (x.1 - 1) × Bool)) (v' : List (Fin (y.1 - 1) × Bool)),
          BraidGroup.mk x.1 (FreeGroup.mk v) = x.2.1 →
            BraidGroup.mk y.1 (FreeGroup.mk v') = y.2.1 →
              R ⟨x.1, v, x.2.2⟩ ⟨y.1, v', y.2.2⟩ := by
      rintro ⟨m, β, L⟩ y hxy hx v v' hv hv'
      replace hx : ∀ k, L (BraidGroup.toPerm m β k) = L k := hx
      replace hv : BraidGroup.mk m (FreeGroup.mk v) = β := hv
      obtain ⟨i, hi, hy⟩ := hxy
      have hm : 0 < m := i.pos
      have hi₂ : i.val + 1 = m := hi
      have hi' : (⟨m - 1, by omega⟩ : Fin (m + 1 - 1)) = i := Fin.ext (by simp only; omega)
      have hi'' : (⟨m - 1, by omega⟩ : Fin m) = i := Fin.ext (by simp only; omega)
      set L' : Fin (m + 1) → ι := Fin.snoc (α := fun _ => ι) L (L i) with hL'
      set vm : List (Fin (m + 1 - 1) × Bool) :=
        v.map fun x => ((⟨x.1.val, by omega⟩ : Fin (m + 1 - 1)), x.2) with hvm
      have hLv : ∀ k, L (strandPerm v k) = L k := inv hx v hv
      -- the new labelling is constant along the last generator and along the old word
      have hswap : ∀ (e : Bool) (k : Fin (m + 1)),
          L' (strandPerm [((⟨m - 1, by omega⟩ : Fin (m + 1 - 1)), e)] k) = L' k := by
        intro e k
        rw [strandPerm_cons, strandPerm_nil, one_mul, hi']
        exact congrFun (snoc_comp_adjSwap L i hi₂) k
      have hvmk : ∀ k, L' (strandPerm vm k) = L' k := by
        rw [forall_strandPerm_iff, hvm, ← BraidGroup.inclSucc_mk_mk, hv]
        intro k
        induction k using Fin.lastCases with
        | last => rw [BraidGroup.toPerm_inclSucc_last]
        | cast j =>
          rw [BraidGroup.toPerm_inclSucc_castSucc, hL', Fin.snoc_castSucc, Fin.snoc_castSucc, hx]
      have a := fun e => h_stab m hm v e L L' hLv (fun k => by rw [hL', Fin.snoc_castSucc])
        (by rw [hL', Fin.snoc_last, hi''])
      have b := fun e => h_comm (m + 1) [((⟨m - 1, by omega⟩ : Fin (m + 1 - 1)), e)] vm L' L'
        (fun k => by
          rw [strandPerm_append, Equiv.Perm.mul_apply, hvmk, hswap]) (hswap e)
      have c : ∀ e, BraidGroup.mk (m + 1) (FreeGroup.mk
          (vm ++ [((⟨m - 1, by omega⟩ : Fin (m + 1 - 1)), e)])) =
          BraidGroup.inclSucc m β * BraidGroup.mk (m + 1)
            (FreeGroup.mk [((⟨m - 1, by omega⟩ : Fin (m + 1 - 1)), e)]) := by
        intro e
        rw [← FreeGroup.mul_mk, map_mul, hvm, ← BraidGroup.inclSucc_mk_mk]
        exact congrArg (fun t => BraidGroup.inclSucc m t * _) hv
      have d : ∀ e k, L' (strandPerm (vm ++ [((⟨m - 1, by omega⟩ : Fin (m + 1 - 1)), e)]) k) =
          L' k := by
        intro e k
        rw [strandPerm_append, Equiv.Perm.mul_apply, hswap, hvmk]
      rcases hy with rfl | rfl
      · refine hR.trans (hR.symm (a true)) (hR.trans (b true) (h_mk _ _ _ _ (d true) ?_))
        rw [c true, hv', hi']
        rfl
      · refine hR.trans (hR.symm (a false)) (hR.trans (b false) (h_mk _ _ _ _ (d false) ?_))
        rw [c false, hv', hi']
        rfl
    intro x y hxy
    induction hxy with
    | rel x y hxy =>
      have hiff := hxy.forall_toPerm_iff
      rcases hxy with ⟨α, rfl⟩ | hxy | hxy
      · obtain ⟨m, β, L⟩ := x
        intro hx v v' hv hv'
        have hy := hiff.1 hx
        obtain ⟨u, rfl⟩ := word α
        have e1 : BraidGroup.mk m (FreeGroup.mk v) =
            BraidGroup.mk m (FreeGroup.mk (u ++ (FreeGroup.invRev u ++ v))) := by
          rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk, ← FreeGroup.inv_mk, mul_inv_cancel_left]
        have e2 : BraidGroup.mk m (FreeGroup.mk (FreeGroup.invRev u ++ v ++ u)) =
            BraidGroup.mk m (FreeGroup.mk v') := by
          rw [hv', ← FreeGroup.mul_mk, ← FreeGroup.mul_mk, ← FreeGroup.inv_mk, map_mul, map_mul,
            map_inv, hv]
        refine hR.trans (h_mk m v (u ++ (FreeGroup.invRev u ++ v)) L (inv hx v hv) e1)
          (hR.trans (h_comm m u (FreeGroup.invRev u ++ v) L _ (inv hx _ (e1.symm.trans hv)) ?_)
            (h_mk m _ v' _ (inv hy _ (e2.trans hv')) e2))
        intro k
        rw [strandPerm_eq_toPerm_inv]
        simp
      · exact stab x y hxy
      · intro hy v v' hv hv'
        exact hR.symm (stab y x hxy (hiff.1 hy) v' v hv' hv)
    | refl x =>
      intro hx v v' hv hv'
      exact h_mk _ _ _ _ (inv hx v hv) (hv.trans hv'.symm)
    | symm x y hxy ih =>
      intro hy v v' hv hv'
      exact hR.symm (ih ((LMarkovEquiv.forall_toPerm_iff hxy).2 hy) v' v hv' hv)
    | trans x y z hxy _ ih₁ ih₂ =>
      intro hx v v' hv hv'
      obtain ⟨u, hu⟩ := word y.2.1
      exact hR.trans (ih₁ hx v u hv hu)
        (ih₂ ((LMarkovEquiv.forall_toPerm_iff hxy).1 hx) u v' hu hv')
  exact key _ _ h ((forall_strandPerm_iff w lab).1 hlab) w w' rfl rfl


end Braid
