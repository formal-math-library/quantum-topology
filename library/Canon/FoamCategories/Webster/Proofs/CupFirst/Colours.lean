import Canon.FoamCategories.Webster.Proofs.CapFrame
import Canon.FoamCategories.Webster.Proofs.RedKLR.ColourEmbedding
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.Associativity
import Mathlib.Algebra.BigOperators.Fin

/-!
# The colours of the box of a cup and of the strands beside it

In the algebra in which red strands have colours of their own the two ends of a cup at the place
`j` have the colours `j`, `j + 1` and the other red strands keep theirs, those from `j` on moved by
two. Diagrams of the box and of the other strands juxtapose to diagrams of the longer row, and the
triples of a box on the left of all other strands are the juxtaposed sequences.

## Main definitions

* `FloerLinks.Webster.CupFirst.boxColour`, `FloerLinks.Webster.CupFirst.restColour`: the
  colours.
* `FloerLinks.Webster.CupFirst.boxJoin`: juxtaposition into the algebra of the longer row.

## Main statements

* `FloerLinks.Webster.CupFirst.boxJoin_e`: triples go to the triple with the box in front.
-/

noncomputable section

namespace FloerLinks.Webster.CupFirst

universe u v

open Canon Canon.Stendhal FloerLinks.Webster.Stendhal
open FloerLinks.Webster.RedKLR
open FoamCat.Webster (gapSkip gapSkip_val)
open scoped TensorProduct Classical

attribute [local instance high] instBEqOfDecidableEq

variable {l : ℕ} (j : Fin (l + 1))

/-- The colours of the two red ends of the box; labels that the box does not have go beyond the
row. -/
def boxColour : ℕ ↪ ℕ :=
  ⟨fun c => if c < 2 then (j : ℕ) + c else l + 2 + c, fun a b h => by
    have := j.isLt
    simp only at h
    split_ifs at h <;> omega⟩

/-- The colours of the other red strands. -/
def restColour : ℕ ↪ ℕ :=
  ⟨fun c => if c < j then c else c + 2, fun a b h => by
    simp only at h
    split_ifs at h <;> omega⟩

variable {j} in
/-- The colours of the box keep the order of the labels. -/
theorem strictMono_boxColour : StrictMono (boxColour j) := fun a b h => by
  have := j.isLt
  show (if a < 2 then (j : ℕ) + a else l + 2 + a) < if b < 2 then (j : ℕ) + b else l + 2 + b
  split_ifs <;> omega

variable {j} in
/-- The colours of the other strands keep the order of the labels. -/
theorem strictMono_restColour : StrictMono (restColour j) := fun a b h => by
  show (if a < (j : ℕ) then a else a + 2) < if b < (j : ℕ) then b else b + 2
  split_ifs <;> omega

variable {I : Type u} (Lam : Fin (l + 2) → I → ℕ)

/-- The weights of the box are those of its colours. -/
theorem redValue_boxColour (c : ℕ) :
    redValue (boxLabels Lam j) c = redValue Lam (boxColour j c) := by
  funext i
  have := j.isLt
  rcases lt_or_ge c 2 with h | h
  · rw [show boxColour j c = (j : ℕ) + c from if_pos h]
    obtain rfl | rfl : c = 0 ∨ c = 1 := by omega
    · rw [redValue_fin (m := 0) (m' := (0 : Fin 2)) rfl, redValue_fin (m' := j.castSucc) (by simp)]
      rfl
    · rw [redValue_fin (m := 1) (m' := (1 : Fin 2)) rfl, redValue_fin (m' := j.succ) (by simp)]
      rfl
  · rw [show boxColour j c = l + 2 + c from if_neg (by omega), redValue, redValue,
      dif_neg (by omega), dif_neg (by omega)]

/-- The weights of the other strands are those of their colours. -/
theorem redValue_restColour (c : ℕ) :
    redValue (Lam ∘ gapSkip j) c = redValue Lam (restColour j c) := by
  funext i
  have hc : restColour j c = if c < j then c else c + 2 := rfl
  have := j.isLt
  rcases lt_or_ge c l with h | h
  · rw [redValue_fin (m' := ⟨c, h⟩) rfl,
      redValue_fin (m' := gapSkip j ⟨c, h⟩) (by rw [hc, gapSkip_val])]
    rfl
  · rw [hc, if_neg (by omega), redValue, redValue, dif_neg (by omega), dif_neg (by omega)]

variable {k : Type v} [Field k] {D : Canon.CartanDatum I} (P : Canon.KLRParameters D k)
  (μ g : I →₀ ℕ)

/-- The content of the box and that of the other strands. -/
theorem embedContent_add :
    embedContent (boxColour j) g 2 + embedContent (restColour j) μ l =
      redContent (μ + g) (l + 2) := by
  simp only [embedContent, redContent, Finsupp.mapDomain_add, Finsupp.mapDomain_finsetSum,
    Finset.sum_range, Finsupp.mapDomain_single, strandColour_inr,
    ← Finsupp.mapDomain_comp,
    show ∀ f : ℕ ↪ ℕ, (⇑(strandColour I f) ∘ Sum.inl) = (Sum.inl : I → I ⊕ ℕ) from fun _ => rfl]
  have hc : ∀ c : Fin l, restColour j c = (gapSkip j c : ℕ) := fun c => (gapSkip_val j c).symm
  have hb : boxColour j ((0 : Fin 2) : ℕ) = (j.castSucc : ℕ) ∧
      boxColour j ((1 : Fin 2) : ℕ) = (j.castSucc.succAbove j : ℕ) := by
    rw [Fin.succAbove_castSucc_self, Fin.val_castSucc, Fin.val_succ]
    exact ⟨rfl, rfl⟩
  rw [Fin.sum_univ_two, hb.1, hb.2, Fin.sum_univ_succAbove _ j.castSucc,
    Fin.sum_univ_succAbove (fun i => Finsupp.single (Sum.inr (j.castSucc.succAbove i : ℕ)) 1) j]
  simp only [hc, gapSkip, Function.comp_apply]
  abel

/-- Diagrams of the box and of the other strands side by side. -/
def boxJoin : RedAlgebra P (boxLabels Lam j) g ⊗[k] RedAlgebra P (Lam ∘ gapSkip j) μ →ₙₐ[k]
    RedAlgebra P Lam (μ + g) :=
  ((Canon.KLR.weightCast (extParams P Lam) (embedContent_add j μ g)).toAlgHom.toNonUnitalAlgHom.comp
    (Canon.KLR.juxtapose (extParams P Lam) _ _)).comp
      (Algebra.TensorProduct.map (embedIso P g (redValue_boxColour j Lam)).toAlgHom
        (embedIso P μ (redValue_restColour j Lam)).toAlgHom).toNonUnitalAlgHom

variable {P μ g}

/-- The value on two diagrams. -/
theorem boxJoin_tmul (a : RedAlgebra P (boxLabels Lam j) g)
    (b : RedAlgebra P (Lam ∘ gapSkip j) μ) :
    boxJoin j Lam P μ g (a ⊗ₜ b) = Canon.KLR.weightCast (extParams P Lam) (embedContent_add j μ g)
      (Canon.KLR.juxtapose (extParams P Lam) _ _
        (embedIso P g (redValue_boxColour j Lam) a ⊗ₜ
          embedIso P μ (redValue_restColour j Lam) b)) := rfl

/-- Products go to products. -/
theorem boxJoin_mul_tmul (a a' : RedAlgebra P (boxLabels Lam j) g)
    (b b' : RedAlgebra P (Lam ∘ gapSkip j) μ) :
    boxJoin j Lam P μ g ((a * a') ⊗ₜ (b * b')) =
      boxJoin j Lam P μ g (a ⊗ₜ b) * boxJoin j Lam P μ g (a' ⊗ₜ b') := by
  rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul]

variable {j}

/-- With the box in front of all strands the colours are those of the box and of the others. -/
theorem toSeq_insertBox (hj : (j : ℕ) = 0) (w : Triple μ l) (z : Triple g 2) :
    (insertBox w 0 z).toSeq.1 =
      (embedSeq (boxColour j) g z).1 ++ (embedSeq (restColour j) μ w).1 := by
  show colours 0 (insertBox w 0 z).1 = _
  rw [insertBox_val, List.take_zero, List.nil_append, List.drop_zero, colours_append,
    embedSeq_val, embedSeq_val]
  congr 1
  · exact colours_eq_map _ _ 0 0 fun c hc => by
      rw [z.redCount_eq] at hc
      show (if 0 + c < 2 then _ else _) = _
      rw [if_pos (by omega)]
      omega
  · rw [show 0 + redCount z.1 = 2 by rw [zero_add]; exact z.redCount_eq]
    exact colours_eq_map _ _ 0 2 fun c _ => by
      show (if 0 + c < (j : ℕ) then _ else _) = _
      rw [if_neg (by omega)]
      omega

/-- Triples go to the triple with the box in front. -/
theorem boxJoin_e (hj : (j : ℕ) = 0) (w : Triple μ l) (z : Triple g 2) :
    boxJoin j Lam P μ g (Canon.KLR.e _ z.toSeq ⊗ₜ Canon.KLR.e _ w.toSeq) =
      Canon.KLR.e (extParams P Lam) (insertBox w 0 z).toSeq := by
  rw [boxJoin_tmul, embedIso_e, embedIso_e, Canon.KLR.juxtapose_e, Canon.KLR.weightCast_e]
  exact congrArg _ (Canon.KLR.Seq.ext (toSeq_insertBox hj w z).symm)

end FloerLinks.Webster.CupFirst

end
