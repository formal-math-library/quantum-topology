import Canon.FoamCategories.Webster.Proofs.CupFirst.FrontPairFrame
import Canon.FoamCategories.Webster.Proofs.CupFirst.RightPart

/-!
# The right part of a cup above crossed red strands, at the box of the second pair

With the colours of the longer row the strands beside the cup at the first place are the second
pair and the strands beside it. Read in the row `L` of these strands, a diagram with the second
pair below gives an element of the part of the algebra of `L` that ends in the box in front of an
arrangement. These are the maps that the module of diagrams with a block in front asks for.

## Main definitions

* `FloerLinks.Webster.CupFirst.rightPairValue`: the map.

## Main statements

* `FloerLinks.Webster.CupFirst.rightPairValue_eq_zero_iff`: its kernel is what is killed in the
  right part.
* `FloerLinks.Webster.CupFirst.rightPairValue_mul_juxtapose`: the pair below acts through its
  class.
-/

noncomputable section

universe u v

namespace FloerLinks.Webster.CupFirst

open FoamCat.Webster KLR KLR.CupCap QuantumGroup MulOpposite
open KLR.StendhalTriple
open Canon.Stendhal (RedAlgebra redUnit Triple extParams redValue)
open FloerLinks.Webster.Stendhal (boxLabels)
open FloerLinks.Webster.RedKLR
open scoped TensorProduct Classical

attribute [local instance high] instBEqOfDecidableEq

section Colours

variable {I : Type u} {k : Type v} [Field k] {D : Canon.CartanDatum I}
  (P : Canon.KLRParameters D k)

/-- Rows that agree along `f` have the same polynomials at renamed colours. -/
theorem extParams_Q_rename {n N : ℕ} {L : Fin n → I → ℕ} {Lam : Fin N → I → ℕ} (f : ℕ ↪ ℕ)
    (hf : ∀ c, redValue L c = redValue Lam (f c)) (a b : I ⊕ ℕ) :
    (extParams P L).Q a b = (extParams P Lam).Q (strandColour I f a) (strandColour I f b) :=
  extParams_Q_comap P f hf a b

variable {m : ℕ} {j : Fin (m + 2 + 1)}

/-- The colours of the first two strands beside the first pair are those of the second pair. -/
theorem restColour_boxColour (hj : (j : ℕ) = 2) (c : ℕ) :
    restColour (0 : Fin (m + 2 + 1)) (boxColour (0 : Fin (m + 1)) c) = boxColour j c := by
  show (if boxColour (0 : Fin (m + 1)) c < ((0 : Fin (m + 2 + 1)) : ℕ) then
    boxColour (0 : Fin (m + 1)) c else boxColour (0 : Fin (m + 1)) c + 2) = _
  rw [if_neg (by simp)]
  show (if c < 2 then ((0 : Fin (m + 1)) : ℕ) + c else m + 2 + c) + 2 =
    if c < 2 then (j : ℕ) + c else m + 2 + 2 + c
  split_ifs
  · rw [hj, Fin.val_zero]
    omega
  · omega

/-- The contents of the second pair, with the colours of the longer row. -/
theorem mapDomain_embedContent_pair (hj : (j : ℕ) = 2) (g : I →₀ ℕ) :
    (embedContent (boxColour (0 : Fin (m + 1))) g 2).mapDomain
      (strandColour I (restColour (0 : Fin (m + 2 + 1)))) = embedContent (boxColour j) g 2 := by
  rw [embedContent, embedContent, ← Finsupp.mapDomain_comp]
  refine congrArg (Finsupp.mapDomain · _) (funext fun c => ?_)
  rcases c with i | c
  · rfl
  · exact congrArg Sum.inr (restColour_boxColour hj c)

variable {lam : Fin (m + 2 + 2) → I → ℕ} {L : Fin (m + 2) → I → ℕ}

/-- The weights of the row beside the first pair. -/
theorem redValue_restRow (hL : lam ∘ gapSkip (0 : Fin (m + 2 + 1)) = L) (c : ℕ) :
    redValue L c = redValue lam (restColour (0 : Fin (m + 2 + 1)) c) := by
  subst hL
  exact redValue_restColour 0 lam c

/-- The weights of its first box are those of the second pair. -/
theorem redValue_restPair (hL : lam ∘ gapSkip (0 : Fin (m + 2 + 1)) = L) (hj : (j : ℕ) = 2)
    (c : ℕ) :
    redValue (boxLabels L (0 : Fin (m + 1))) c = redValue lam (boxColour j c) := by
  rw [redValue_boxColour, redValue_restRow hL, restColour_boxColour hj]

variable {μr g₂ : I →₀ ℕ} {e : I ⊕ ℕ →₀ ℕ} (hL : lam ∘ gapSkip (0 : Fin (m + 2 + 1)) = L)
  (hj : (j : ℕ) = 2)
  (he : embedContent (boxColour j) g₂ 2 + e =
    embedContent (restColour (0 : Fin (m + 2 + 1))) (μr + g₂) (m + 2))

include hj he in
/-- The content beside the two pairs. -/
theorem mapDomain_embedContent_rest :
    (embedContent (restColour (0 : Fin (m + 1))) μr m).mapDomain
      (strandColour I (restColour (0 : Fin (m + 2 + 1)))) = e := by
  refine add_left_cancel (a := embedContent (boxColour j) g₂ 2) ?_
  rw [he, ← mapDomain_embedContent_pair hj g₂, ← Finsupp.mapDomain_add,
    embedContent_add (0 : Fin (m + 1)) μr g₂]

/-- **A box of the row beside the first pair, with the colours of the longer row.** -/
theorem embedIso_boxJoin_pair (a : RedAlgebra P (boxLabels L (0 : Fin (m + 1))) g₂)
    (b : RedAlgebra P (L ∘ gapSkip (0 : Fin (m + 1))) μr) :
    embedIso P (μr + g₂) (redValue_restRow hL) (boxJoin 0 L P μr g₂ (a ⊗ₜ b)) =
      Canon.KLR.weightCast (extParams P lam) he
        (Canon.KLR.juxtapose (extParams P lam) _ _
          (embedIso P g₂ (redValue_restPair hL hj) a ⊗ₜ
            colourIso (extParams_Q_rename P (restColour (0 : Fin (m + 2 + 1)))
              (redValue_restRow hL))
              (mapDomain_embedContent_rest hj he)
              (embedIso P μr (redValue_restColour 0 L) b))) := by
  have hbox := mapDomain_embedContent_pair (m := m) hj g₂
  have hsum :=
    (Finsupp.mapDomain_add (f := strandColour I (restColour (0 : Fin (m + 2 + 1))))).trans
    (congrArg₂ (· + ·) hbox (mapDomain_embedContent_rest hj he))
  rw [boxJoin_tmul]
  show colourIso (extParams_Q_rename P _ (redValue_restRow hL)) rfl _ = _
  rw [colourIso_weightCast _ (embedContent_add (0 : Fin (m + 1)) μr g₂) he hsum,
    colourIso_juxtapose _ hbox (mapDomain_embedContent_rest hj he) hsum,
    colourIso_embedIso_of_comp P _ (redValue_boxColour 0 L) (redValue_restPair hL hj) fun c => ?_]
  rcases c with i | c
  · rfl
  · exact congrArg Sum.inr (restColour_boxColour hj c)

/-- The box in front of a triple. -/
theorem embedIso_boxJoin_pair_e (a : RedAlgebra P (boxLabels L (0 : Fin (m + 1))) g₂)
    (z : Triple μr m) (s : Canon.KLR.Seq e)
    (hs : s.1 = ((embedSeq (restColour (0 : Fin (m + 1))) μr z).1).map
      (strandColour I (restColour (0 : Fin (m + 2 + 1))))) :
    embedIso P (μr + g₂) (redValue_restRow hL)
        (boxJoin 0 L P μr g₂ (a ⊗ₜ Canon.KLR.e _ z.toSeq)) =
      Canon.KLR.weightCast (extParams P lam) he
        (Canon.KLR.juxtapose (extParams P lam) _ _
          (embedIso P g₂ (redValue_restPair hL hj) a ⊗ₜ Canon.KLR.e _ s)) := by
  rw [embedIso_boxJoin_pair P hL hj he, embedIso_e, colourIso_e]
  exact congrArg (fun s' => Canon.KLR.weightCast (extParams P lam) he
    (Canon.KLR.juxtapose (extParams P lam) _ _
      (embedIso P g₂ (redValue_restPair hL hj) a ⊗ₜ Canon.KLR.e _ s')))
    (Canon.KLR.Seq.ext hs.symm)

end Colours

variable {I : Type u} [Fintype I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} [Fact (IsParameterPolynomials C Q)] {w : List I} {m : ℕ}
  {lam : Fin (m + 2 + 2) → I → ℕ} {L : Fin (m + 2) → I → ℕ} {νr : Multiset I} {μr g₂ : I →₀ ℕ}
  {j : Fin (m + 2 + 1)} {e : I ⊕ ℕ →₀ ℕ} (hQ : IsParameterPolynomials C Q)
  (hr : Finsupp.toMultiset μr = νr)
  (hg₂ : Finsupp.toMultiset g₂ = capContent C w L (0 : Fin (m + 1)))
  (hL : lam ∘ gapSkip (0 : Fin (m + 2 + 1)) = L) (hj : (j : ℕ) = 2)
  (he : embedContent (boxColour j) g₂ 2 + e =
    embedContent (restColour (0 : Fin (m + 2 + 1))) (μr + g₂) (m + 2))

variable (C Q w) in
/-- A diagram of the strands beside the first pair, in the part at the box of the second. -/
def rightPairValue (t : StendhalTriple (L ∘ gapSkip (0 : Fin (m + 1))) νr) :
    Canon.KLR.KLRAlgebra (extParams hQ.toOther lam) (embedContent (boxColour j) g₂ 2 + e) →ₗ[k]
      BoxRightPart C Q w t :=
  rightPartValue C Q w L hr hg₂ hQ t ∘ₗ
    ((embedIso hQ.toOther (μr + g₂) (redValue_restRow hL)).symm.toLinearMap ∘ₗ
      (Canon.KLR.weightCast (extParams hQ.toOther lam) he).toLinearMap)

omit [Fintype I] in
/-- It is onto. -/
theorem rightPairValue_surjective (t : StendhalTriple (L ∘ gapSkip (0 : Fin (m + 1))) νr) :
    Function.Surjective (rightPairValue C Q w hQ hr hg₂ hL he t) :=
  (rightPartValue_surjective hr hg₂ hQ t).comp
    ((embedIso hQ.toOther (μr + g₂) (redValue_restRow hL)).symm.surjective.comp
      (Canon.KLR.weightCast (extParams hQ.toOther lam) he).surjective)

omit [Fintype I] in
/-- **Its kernel is what is killed in the right part.** -/
theorem rightPairValue_eq_zero_iff (t : StendhalTriple (L ∘ gapSkip (0 : Fin (m + 1))) νr)
    (s : Canon.KLR.Seq e)
    (hs : s.1 = ((embedSeq (restColour (0 : Fin (m + 1))) μr (t.toTriple hr)).1).map
      (strandColour I (restColour (0 : Fin (m + 2 + 1)))))
    (z : Canon.KLR.KLRAlgebra (extParams hQ.toOther lam) (embedContent (boxColour j) g₂ 2 + e)) :
    rightPairValue C Q w hQ hr hg₂ hL he t z = 0 ↔
      z * (Canon.KLR.juxtapose (extParams hQ.toOther lam) _ _
          (embedIso hQ.toOther g₂ (redValue_restPair hL hj)
            (redUnit hQ.toOther (boxLabels L (0 : Fin (m + 1))) g₂) ⊗ₜ 1) *
        Canon.KLR.juxtapose (extParams hQ.toOther lam) _ _ (1 ⊗ₜ Canon.KLR.e _ s)) ∈
        frontPairKilled lam (μr + g₂) hQ he := by
  rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  refine (rightPartValue_eq_zero_iff hr hg₂ hQ t _).trans ?_
  subst hL
  set ρ := embedIso hQ.toOther (μr + g₂) (redValue_restColour (0 : Fin (m + 2 + 1)) lam)
  show _ ↔ ρ _ * Canon.KLR.weightCast _ he (z * _) ∈ Submodule.map ρ.toLinearMap _
  rw [map_mul (Canon.KLR.weightCast _ he), ← embedIso_boxJoin_pair_e hQ.toOther rfl hj he _
    (t.toTriple hr) s hs, ← ρ.apply_symm_apply (Canon.KLR.weightCast _ he z), ← map_mul, ← map_mul]
  exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨y, hy, hy'⟩ => ρ.injective hy' ▸ hy⟩

omit [Fintype I] in
/-- **A diagram of the pair below acts through its class.** -/
theorem rightPairValue_mul_juxtapose (t : StendhalTriple (L ∘ gapSkip (0 : Fin (m + 1))) νr)
    (z : Canon.KLR.KLRAlgebra (extParams hQ.toOther lam) (embedContent (boxColour j) g₂ 2 + e))
    {a : RedAlgebra hQ.toOther (boxLabels L (0 : Fin (m + 1))) g₂}
    (ha : redUnit hQ.toOther _ g₂ * a * redUnit hQ.toOther _ g₂ = a) :
    rightPairValue C Q w hQ hr hg₂ hL he t (z * Canon.KLR.juxtapose (extParams hQ.toOther lam) _ _
        (embedIso hQ.toOther g₂ (redValue_restPair hL hj) a ⊗ₜ 1)) =
      op (boxBlockClass C Q w L hg₂ hQ a) • rightPairValue C Q w hQ hr hg₂ hL he t z := by
  refine Eq.trans (congrArg (rightPartValue C Q w L hr hg₂ hQ t) ?_)
    (rightPartValue_mul_boxJoin hr hg₂ hQ t _ ha)
  refine (embedIso hQ.toOther (μr + g₂) (redValue_restRow hL)).symm_apply_eq.2 ?_
  show Canon.KLR.weightCast (extParams hQ.toOther lam) he _ =
    embedIso hQ.toOther (μr + g₂) (redValue_restRow hL)
      ((embedIso hQ.toOther (μr + g₂) (redValue_restRow hL)).symm
        (Canon.KLR.weightCast (extParams hQ.toOther lam) he z) * _)
  rw [map_mul, map_mul (embedIso hQ.toOther (μr + g₂) (redValue_restRow hL)),
    AlgEquiv.apply_symm_apply, embedIso_boxJoin_pair hQ.toOther hL hj he a 1, map_one, map_one]

end FloerLinks.Webster.CupFirst

end
