/-
The closed intertwiner of a braid word, and the beads of the crossing reduction of `u_ζ(sl₂)`.
-/
import Canon.Bridge.Proofs.HenningsSmall.CrossingBeads
import Canon.Bridge.Proofs.HenningsSmall.State
import Canon.Other.Proofs.Lemmas.Braid.Word.Invariance

/-!
# Closed intertwiners of braid words

The letters of a braid word are intertwiners of adjacent strands. Their composite goes from the
strands in the order of the positions at the top to those in the order at the bottom, its image is
the tensor of beads of the word, and its matrix adds up over labels of the strands to the symmetric
sums over the crossings. Closed up by the permutation of the word it is a closed intertwiner, whose
value without framings is the bead value of the closed word.

## Main results

* `HenningsSmall.exists_wordIntertwiner`: the intertwiner of a braid word.
* `HenningsSmall.exists_closed_of_braidWord`: the closed intertwiner of a labelled braid word.
* `HenningsSmall.exists_closed_value_eq_closedWordValue`: its value is that of the closed word.
* `QuantumGroup.SmallSlTwo.isBraidReduction`: the crossing reduction of `u_ζ(sl₂)` gives the beads
  of braids.
-/

noncomputable section

open scoped TensorProduct
open Matrix Function Canon.BraidBeads Canon.BraidGroup Canon.BraidWord Canon.CableFormula

namespace HenningsSmall

/-- A position and the next one split a list of the positions, before and after their exchange. -/
theorem exists_ofFn_split {α : Type*} {n : ℕ} (f : Fin n → α) (i : Fin (n - 1)) :
    ∃ u w : List α, List.ofFn f = u ++ f (left i) :: f (right i) :: w ∧
      List.ofFn (f ∘ Equiv.swap (left i) (right i)) = u ++ f (right i) :: f (left i) :: w := by
  have hi : (i : ℕ) + 1 < n := by have := i.isLt; omega
  have split : ∀ g : Fin n → α, List.ofFn g = (List.ofFn g).take i ++
      g (left i) :: g (right i) :: (List.ofFn g).drop (i + 2) := fun g => by
    conv_lhs => rw [← List.take_append_drop i (List.ofFn g)]
    rw [List.drop_eq_getElem_cons (by simp; omega), List.drop_eq_getElem_cons (by simp; omega)]
    simp [left, right]
  refine ⟨(List.ofFn f).take i, (List.ofFn f).drop (i + 2), split f, ?_⟩
  conv_lhs => rw [split (f ∘ Equiv.swap (left i) (right i))]
  congr 1
  · refine List.ext_getElem (by simp) fun j h₁ h₂ => ?_
    simp only [List.length_take, List.length_ofFn] at h₁
    simp only [List.getElem_take, List.getElem_ofFn, Function.comp_apply]
    rw [Equiv.swap_apply_of_ne_of_ne] <;> simp [left, right, Fin.ext_iff] <;> omega
  · simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right, List.cons.injEq,
      true_and]
    refine List.ext_getElem (by simp) fun j h₁ h₂ => ?_
    simp only [List.getElem_drop, List.getElem_ofFn, Function.comp_apply]
    rw [Equiv.swap_apply_of_ne_of_ne] <;> simp [left, right, Fin.ext_iff] <;> omega

/-- The bilinear form of a crossing. -/
theorem dotProduct_crossMatrix_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι] (x y : ι → ℤ)
    (p t : ι) (s : ℤ) :
    x ⬝ᵥ crossMatrix p t s *ᵥ y = s * (x p * y t + x t * y p) := by
  simp only [crossMatrix, add_mulVec, dotProduct_add, Matrix.single_mulVec]
  rw [show Function.update (0 : ι → ℤ) p (s * y t) = Pi.single p _ from rfl,
    show Function.update (0 : ι → ℤ) t (s * y p) = Pi.single t _ from rfl,
    dotProduct_single, dotProduct_single]
  ring

variable {k A H : Type*} [Field k] [Ring A] [HopfAlgebra k A] [Ring H] [HopfAlgebra k H] {q : kˣ}
  {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜] {D : CartanGrading q 𝒜} {ℓ : ℕ} [NeZero ℓ]
  {r : CrossingReduction D H ℓ} {R : H ⊗[k] H} {v : H} {hv : Canon.IsRibbonElement R v}

/-- A braid word on named strands is an intertwiner, whose image is the tensor of beads and whose
bilinear form on labels is a symmetric sum over the crossings. -/
theorem exists_wordIntertwiner (hr : IsBraidReduction r hv) {n : ℕ} [NeZero n] {ι : Type}
    [Fintype ι] [DecidableEq ι] :
    ∀ (b : Canon.BraidWord n) (f : Fin n → ι), Injective f →
      ∃ W : Intertwiner D (List.ofFn f) (List.ofFn (f ∘ toPerm (ofWord b))),
        W.ev r.toCartanReduction = strandBeads hv (natLetters b) (f ∘ topName) ∧
        ∀ {κ : Type} (cmp : ι → κ) (x y : κ → ℤ),
          (x ∘ cmp) ⬝ᵥ W.X *ᵥ (y ∘ cmp) =
            crossingLabelSum (fun s t => x s * y t + x t * y s) b (cmp ∘ f)
  | [], f, _ => by
    rw [ofWord_nil, map_one, Equiv.Perm.coe_one, comp_id]
    exact ⟨Intertwiner.id D _, Intertwiner.ev_id _, fun {_} _ _ _ => by
      simp [Intertwiner.id, crossingLabelSum]⟩
  | (i, o) :: b, f, hf => by
    obtain ⟨W, hev, hX⟩ :=
      exists_wordIntertwiner hr b (f ∘ Equiv.swap (left i) (right i)) (hf.comp (Equiv.injective _))
    obtain ⟨u, w, h, h'⟩ := exists_ofFn_split f i
    have hne : f (left i) ≠ f (right i) := hf.ne (left_ne_right i)
    rw [toPerm_ofWord_cons, Equiv.Perm.coe_mul, ← comp_assoc]
    refine ⟨W.comp (r.letterIn o h h' (List.nodup_ofFn.2 hf)), ?_, fun {κ} cmp x y => ?_⟩
    · rw [Intertwiner.ev_comp, hev, r.ev_letterIn, hr.crossing_eq o hne]
      show _ = strandBeads hv ((((i : ℕ), o)) :: natLetters b) (f ∘ topName)
      rw [strandBeads]
      have hl : topName (n := n) (i : ℕ) = left i := topName_val (left i)
      have hr' : topName (n := n) ((i : ℕ) + 1) = right i := topName_val (right i)
      simp only [Function.comp_apply, hl, hr']
      refine congrArg (· * _) (strandBeads_congr hv _
        (fun _ => add_two_le_of_mem_natLetters (w := b)) fun p hp => ?_)
      have := topName_val (⟨p, hp⟩ : Fin n)
      simp only [Function.comp_apply]
      rw [this]
      congr 1
      rw [Equiv.swap_apply_def, Equiv.swap_apply_def]
      split_ifs <;> simp_all [Fin.ext_iff, left, right]
    · rw [Intertwiner.comp_X, add_mulVec, dotProduct_add, hX, crossingLabelSum]
      simp only [CrossingReduction.letterIn, dotProduct_crossMatrix_mulVec, sgn, smul_eq_mul,
        Function.comp_apply, labelBelow]
      exact add_comm _ _

/-- A labelled braid word closes up to a closed intertwiner with its linking matrix, whose values
are those of its beads. -/
theorem exists_closed_of_braidWord (hr : IsBraidReduction r hv) {n m : ℕ}
    (b : Canon.BraidWord (m + 1)) (l : Fin (m + 1) → Fin n) {B : Matrix (Fin n) (Fin n) ℤ}
    (hl : Surjective l) (hcyc : ∀ p q, l p = l q ↔ (toPerm (ofWord b)).SameCycle p q)
    (hB : B.IsSymm)
    (hsum : ∀ {κ : Type} {G : κ → κ → ℤ}, (∀ x y, G x y = G y x) → ∀ u : Fin n → κ,
      crossingLabelSum G b (u ∘ l) = ∑ i, ∑ j, B i j * G (u i) (u j)) :
    ∃ S : Closed D n (m + 1), S.B = B ∧ ∀ μ e, S.valueAt r hv μ e =
      cycleTrace μ (toPerm (ofWord b))⁻¹
        (closingBeads hv _ * frameBeads hv e * wordBeads hv b) := by
  obtain ⟨W, hev, hX⟩ := exists_wordIntertwiner (D := D) hr b id injective_id
  refine ⟨{
    top := List.ofFn id
    bot := List.ofFn (id ∘ toPerm (ofWord b))
    nodup_top := List.nodup_ofFn.2 injective_id
    mem_top := fun p => List.mem_ofFn.2 ⟨p, rfl⟩
    W := W
    perm := (toPerm (ofWord b))⁻¹
    map_bot := by
      rw [List.map_ofFn]
      exact congrArg List.ofFn (funext fun p => by simp)
    cmp := l
    surjective := hl
    cmp_eq_iff := fun p t => (hcyc p t).trans Equiv.Perm.sameCycle_inv.symm
    B := B
    isSymm := hB
    two_mul_B := fun c d => ?_ }, rfl, fun μ e => ?_⟩
  · let δ : Fin n → Fin n → ℤ := fun c a => if a = c then 1 else 0
    show (δ c ∘ l) ⬝ᵥ W.X *ᵥ (δ d ∘ l) = _
    rw [hX, comp_id]
    have := hsum (G := fun s t => δ c s * δ d t + δ c t * δ d s) (fun s t => add_comm _ _) id
    rw [id_comp] at this
    rw [this]
    simp only [δ, id_eq, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_ite_irrel, Finset.sum_const_zero,
      hB.apply c d]
    ring
  · rw [Closed.valueAt, hev]
    rfl

/-- The value without framings is the bead value of the closed word. -/
theorem exists_closed_value_eq_closedWordValue (hr : IsBraidReduction r hv) {n m : ℕ}
    (b : Canon.BraidWord (m + 1)) (l : Fin (m + 1) → Fin n) {B : Matrix (Fin n) (Fin n) ℤ}
    (hl : Surjective l) (hcyc : ∀ p q, l p = l q ↔ (toPerm (ofWord b)).SameCycle p q)
    (hB : B.IsSymm)
    (hsum : ∀ {κ : Type} {G : κ → κ → ℤ}, (∀ x y, G x y = G y x) → ∀ u : Fin n → κ,
      crossingLabelSum G b (u ∘ l) = ∑ i, ∑ j, B i j * G (u i) (u j)) :
    ∃ S : Closed D n (m + 1), S.B = B ∧
      ∀ μ, S.value r hv μ 0 = closedWordValue hv μ b := by
  obtain ⟨S, hS, hval⟩ := exists_closed_of_braidWord (D := D) hr b l hl hcyc hB hsum
  refine ⟨S, hS, fun μ => ?_⟩
  rw [Closed.value, hval, show S.weights 0 = 0 from funext fun p => by simp [Closed.weights],
    frameBeads_zero, mul_one]
  rfl

end HenningsSmall

namespace QuantumGroup.SmallSlTwo

open HenningsSmall

attribute [local instance] isSmallRoot

universe u

variable {k : Type u} [Field k] (ζ : kˣ) (ℓ : ℕ)
  [Fact (Odd ℓ)] [Fact (IsPrimitiveRoot (ζ : k) ℓ)] [NeZero ℓ] (hℓ : 2 ≤ ℓ)

/-- The crossing reduction of `u_ζ(sl₂)` gives the beads of braids. -/
theorem isBraidReduction :
    IsBraidReduction (A := UqSl2.TruncU ζ ℓ) (crossingReduction ζ ℓ hℓ)
      (isRibbonElement ζ ℓ).toOther :=
  ⟨fun o _ _ _ _ h => pairMap_crossing_eq_letterBeads ζ ℓ hℓ h o, curl_eq_curlBead ζ ℓ hℓ,
    balancedElement_eq_red ζ ℓ hℓ⟩

end QuantumGroup.SmallSlTwo

end
