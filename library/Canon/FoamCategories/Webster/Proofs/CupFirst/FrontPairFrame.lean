import Canon.FoamCategories.Webster.Proofs.CupFirst.BoxBelow
import Canon.FoamCategories.Webster.Proofs.CupFirst.CrossedKernel
import Canon.FoamCategories.Webster.Proofs.CupFirst.FrameColours
import Canon.FoamCategories.Webster.Proofs.CupMiddle.Sides
import Canon.FoamCategories.Webster.Proofs.RedKLR.RotatedModule

/-!
# A cup at the first place with the box of another pair in front below

Let `τ` carry the red strands `j`, `j + 1` to the first two places. Below an arrangement with the
box of this pair in front, the product of a cup at the first place with the crossings of `τ` is
given by the diagrams of coloured strands with that block in front below and the two parts of the
cup above, modulo what is killed in them; a diagram of the block below is one of the box below.

## Main definitions

* `FloerLinks.Webster.CupFirst.frontPairClass`: the element of a diagram.
* `FloerLinks.Webster.CupFirst.frontPairValue`: a diagram of the block in the algebra of
  the box.

## Main statements

* `FloerLinks.Webster.CupFirst.frontPairClass_eq_zero_iff`: the kernel.
* `FloerLinks.Webster.CupFirst.exists_frontPairClass_eq`: the elements at an arrangement.
* `FloerLinks.Webster.CupFirst.frontPairClass_mul_frontLift`: the box below acts by the block.
-/

noncomputable section

universe u v

namespace FloerLinks.Webster.CupFirst

open FoamCat.Webster KLR KLR.CupCap QuantumGroup MulOpposite
open KLR.StendhalTriple
open Canon.Stendhal (RedAlgebra redUnit redContent Triple extParams)
open FloerLinks.Webster.Stendhal (boxLabels frame)
open FloerLinks.Webster.RedKLR
open FloerLinks.Webster.RedStrip (algebraValue colourValue blockMap)
open scoped TensorProduct Classical

attribute [local instance] IsIdempotentElem.Corner.instModule
  IsIdempotentElem.Corner.instAlgebra

attribute [local instance high] instBEqOfDecidableEq

attribute [local instance] instModuleCrossedCup

/-! ### Weights and colours -/

section Cast

variable {J K : Type u} {k : Type v} [Field k] {D : Canon.CartanDatum J}
  {E : Canon.CartanDatum K} {P : Canon.KLRParameters D k} {P' : Canon.KLRParameters E k}
  {f : K ↪ J} (hQ : ∀ a b, P'.Q a b = P.Q (f a) (f b))

/-- Renaming colours commutes with identifications of the weights. -/
theorem colourIso_weightCast {ν₀ ν : K →₀ ℕ} {ν₀' ν' : J →₀ ℕ} (e : ν₀ = ν) (e' : ν₀' = ν')
    (h₀ : ν₀.mapDomain f = ν₀') (h : ν.mapDomain f = ν') (z : Canon.KLR.KLRAlgebra P' ν₀) :
    colourIso hQ h (Canon.KLR.weightCast P' e z) =
      Canon.KLR.weightCast P e' (colourIso hQ h₀ z) := by
  subst e e'
  rfl

/-- Identifying the weight of the right part keeps what is killed in a part. -/
theorem weightCast_mem_juxtaposeKilled_iff {ν ν₁ ν₂ : J →₀ ℕ} (h : ν₁ = ν₂)
    (X : Submodule k (Canon.KLR.KLRAlgebra P ν)) (Y : Submodule k (Canon.KLR.KLRAlgebra P ν₂))
    (q : Canon.KLR.KLRAlgebra P (ν + ν₁)) :
    Canon.KLR.weightCast P (congrArg (ν + ·) h) q ∈ juxtaposeKilled X Y ↔
      q ∈ juxtaposeKilled X (Y.comap (Canon.KLR.weightCast P h).toLinearMap) := by
  subst h
  rfl

/-- Identifying the weight of the right part keeps the unit of juxtapositions. -/
theorem weightCast_concatUnit {ν ν₁ ν₂ : J →₀ ℕ} (h : ν₁ = ν₂) :
    Canon.KLR.weightCast P (congrArg (ν + ·) h) (Canon.KLR.concatUnit P ν ν₁) =
      Canon.KLR.concatUnit P ν ν₂ := by
  subst h
  rfl

/-- The column of a sequence with a diagram of the block in front is that diagram juxtaposed. -/
theorem weightCast_frontColumn_mul_frontLift {ν₀ ν₁ ν₂ e W : J →₀ ℕ}
    (v : Canon.KLR.Seq (ν₀ + e)) (hv : ν₂ = ν₀ + e) (s : Canon.KLR.Seq ν₂) (hs : s.1 = v.1)
    (h : ν₀ + (ν₁ + e) = W) (h' : ν₁ + ν₂ = W) (d : Canon.KLR.KLRAlgebra P ν₁) :
    Canon.KLR.weightCast P h (frontColumn P ν₁ v * frontLift P ν₀ ν₁ e d) =
      Canon.KLR.weightCast P h' (Canon.KLR.juxtapose P ν₁ ν₂ (d ⊗ₜ Canon.KLR.e P s)) := by
  subst hv
  obtain rfl : s = v := Canon.KLR.Seq.ext hs
  subst h'
  have hcol : frontColumn P ν₁ s = Canon.KLR.weightCast P (add_left_comm ν₁ ν₀ e)
      (Canon.KLR.juxtapose P ν₁ (ν₀ + e) (1 ⊗ₜ Canon.KLR.e P s)) := by
    rw [← Canon.KLR.sum_e (P := P) (ν := ν₁), TensorProduct.sum_tmul, map_sum, map_sum]
    exact Finset.sum_congr rfl fun t _ => by
      rw [Canon.KLR.juxtapose_e, Canon.KLR.weightCast_e]; rfl
  rw [show frontLift P ν₀ ν₁ e d = Canon.KLR.weightCast P (add_left_comm ν₁ ν₀ e)
      (Canon.KLR.juxtapose P ν₁ (ν₀ + e) (d ⊗ₜ 1)) from rfl, hcol, ← map_mul, ← map_mul,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, weightCast_trans]

end Cast

section Colours

variable {I : Type u} {l : ℕ} {j : Fin (l + 1)} {τ : Equiv.Perm (Fin (l + 2))}

/-- The colours of the pair in front are those of the pair. -/
theorem orderColour_boxColour_front (h₀ : τ⁻¹ 0 = j.castSucc) (h₁ : τ⁻¹ 1 = j.succ) (c : I ⊕ ℕ) :
    orderColour I τ (strandColour I (boxColour (0 : Fin (l + 1))) c) =
      strandColour I (boxColour j) c := by
  rcases c with i | c
  · rfl
  show Sum.inr (labelPerm τ (boxColour (0 : Fin (l + 1)) c)) = Sum.inr (boxColour j c)
  refine congrArg Sum.inr ?_
  rcases lt_or_ge c 2 with h | h
  · rw [show boxColour (0 : Fin (l + 1)) c = c from (if_pos h).trans (zero_add c),
      show boxColour j c = (j : ℕ) + c from if_pos h]
    obtain rfl | rfl : c = 0 ∨ c = 1 := by omega
    · exact (labelPerm_val τ 0).trans (by rw [h₀]; simp)
    · exact (labelPerm_val τ 1).trans (by rw [h₁]; simp)
  · rw [show boxColour (0 : Fin (l + 1)) c = l + 2 + c from if_neg (by omega),
      show boxColour j c = l + 2 + c from if_neg (by omega)]
    exact labelPerm_of_le τ (by omega)

/-- The other colours keep their order. -/
theorem orderColour_restColour_front (hr : ∀ m, τ⁻¹ (gapSkip (0 : Fin (l + 1)) m) = gapSkip j m)
    (c : I ⊕ ℕ) :
    orderColour I τ (strandColour I (restColour (0 : Fin (l + 1))) c) =
      strandColour I (restColour j) c := by
  rcases c with i | c
  · rfl
  show Sum.inr (labelPerm τ (restColour (0 : Fin (l + 1)) c)) = Sum.inr (restColour j c)
  refine congrArg Sum.inr ?_
  rcases lt_or_ge c l with h | h
  · rw [show restColour (0 : Fin (l + 1)) c = (gapSkip (0 : Fin (l + 1)) ⟨c, h⟩ : ℕ) from
      (show restColour (0 : Fin (l + 1)) c = if c < ((0 : Fin (l + 1)) : ℕ) then c else c + 2 from
        rfl).trans (gapSkip_val _ ⟨c, h⟩).symm, labelPerm_val, hr, gapSkip_val]
    rfl
  · have := j.isLt
    rw [show restColour (0 : Fin (l + 1)) c = c + 2 from (show restColour (0 : Fin (l + 1)) c =
        if c < ((0 : Fin (l + 1)) : ℕ) then c else c + 2 from rfl).trans (if_neg (by simp)),
      show restColour j c = c + 2 from (show restColour j c =
        if c < (j : ℕ) then c else c + 2 from rfl).trans (if_neg (by omega))]
    exact labelPerm_of_le τ (by omega)

/-- The labels of the pair in front. -/
theorem redValue_frontPair {lam : Fin (l + 2) → I → ℕ} (h₀ : τ⁻¹ 0 = j.castSucc)
    (h₁ : τ⁻¹ 1 = j.succ) (c : ℕ) :
    Canon.Stendhal.redValue (boxLabels (lam ∘ ⇑τ⁻¹) (0 : Fin (l + 1))) c =
      Canon.Stendhal.redValue lam (boxColour j c) := by
  rw [redValue_boxColour (0 : Fin (l + 1)) (lam ∘ ⇑τ⁻¹), ← redValue_labelPerm]
  exact congrArg _ (Sum.inr.inj (orderColour_boxColour_front (I := I) h₀ h₁ (Sum.inr c)))

variable {k : Type v} [Field k] {D : Canon.CartanDatum I} (P : Canon.KLRParameters D k)
  {lam : Fin (l + 2) → I → ℕ} {μ g : I →₀ ℕ}

/-- The labels of the strands beside the pair in front. -/
theorem redValue_frontRest (hr : ∀ m, τ⁻¹ (gapSkip (0 : Fin (l + 1)) m) = gapSkip j m) (c : ℕ) :
    Canon.Stendhal.redValue ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (l + 1))) c =
      Canon.Stendhal.redValue lam (restColour j c) := by
  rw [redValue_restColour (0 : Fin (l + 1)) (lam ∘ ⇑τ⁻¹), ← redValue_labelPerm]
  exact congrArg _ (Sum.inr.inj (orderColour_restColour_front (I := I) hr (Sum.inr c)))

/-- Renaming colours twice is renaming them once. -/
theorem colourIso_embedIso_of_comp {n N N' : ℕ} {lam' : Fin n → I → ℕ} {L : Fin N → I → ℕ}
    {L' : Fin N' → I → ℕ} {φ : I ⊕ ℕ ↪ I ⊕ ℕ} {f f' : ℕ ↪ ℕ}
    (hQo : ∀ a b, (extParams P L).Q a b = (extParams P L').Q (φ a) (φ b))
    (hf : ∀ c, Canon.Stendhal.redValue lam' c = Canon.Stendhal.redValue L (f c))
    (hf' : ∀ c, Canon.Stendhal.redValue lam' c = Canon.Stendhal.redValue L' (f' c))
    (hc : ∀ c : I ⊕ ℕ, φ (strandColour I f c) = strandColour I f' c)
    (h : (embedContent f g n).mapDomain φ = embedContent f' g n)
    (a : RedAlgebra P lam' g) :
    colourIso hQo h (embedIso P g hf a) = embedIso P g hf' a := by
  refine DFunLike.congr_fun (Canon.KLR.algHom_ext
    (f := (colourIso hQo h).toAlgHom.comp (embedIso P g hf).toAlgHom)
    (g := (embedIso P g hf').toAlgHom) (fun s => ?_) (fun p => ?_) fun p => ?_) a
  · refine (congrArg (colourIso hQo h) (embedIso_e P g hf s)).trans
      ((colourIso_e _ _ _).trans (Eq.trans (congrArg _ (Canon.KLR.Seq.ext ?_))
        (embedIso_e _ _ _ _).symm))
    simp only [Canon.KLR.seqEquiv_val, List.map_map]
    exact List.map_congr_left fun c _ => hc c
  · exact ((congrArg (colourIso hQo h) (embedIso_x P g hf p)).trans
      (colourIso_x _ _ p)).trans (embedIso_x _ _ _ p).symm
  · exact ((congrArg (colourIso hQo h) (embedIso_tau P g hf p)).trans
      (colourIso_tau _ _ p)).trans (embedIso_tau _ _ _ p).symm

/-- The box juxtaposed with the other strands, read in the order of `τ`. -/
theorem orderIso_boxJoin_front (h₀ : τ⁻¹ 0 = j.castSucc) (h₁ : τ⁻¹ 1 = j.succ)
    (hr : ∀ m, τ⁻¹ (gapSkip (0 : Fin (l + 1)) m) = gapSkip j m)
    (a : RedAlgebra P (boxLabels (lam ∘ ⇑τ⁻¹) (0 : Fin (l + 1))) g)
    (b : RedAlgebra P ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (l + 1))) μ) :
    orderIso P lam (μ + g) τ (boxJoin 0 (lam ∘ ⇑τ⁻¹) P μ g (a ⊗ₜ b)) =
      Canon.KLR.weightCast (extParams P lam) (embedContent_add j μ g)
        (Canon.KLR.juxtapose (extParams P lam) _ _
          (embedIso P g (redValue_frontPair h₀ h₁) a ⊗ₜ
            embedIso P μ (redValue_frontRest hr) b)) := by
  have hQo : ∀ a b, (extParams P (lam ∘ ⇑τ⁻¹)).Q a b =
      (extParams P lam).Q (orderColour I τ a) (orderColour I τ b) := extParams_Q_order P lam τ
  have hbox : (embedContent (boxColour (0 : Fin (l + 1))) g 2).mapDomain (orderColour I τ) =
      embedContent (boxColour j) g 2 := by
    rw [embedContent, embedContent, ← Finsupp.mapDomain_comp]
    exact congrArg (Finsupp.mapDomain · _) (funext (orderColour_boxColour_front h₀ h₁))
  have hrest : (embedContent (restColour (0 : Fin (l + 1))) μ l).mapDomain (orderColour I τ) =
      embedContent (restColour j) μ l := by
    rw [embedContent, embedContent, ← Finsupp.mapDomain_comp]
    exact congrArg (Finsupp.mapDomain · _) (funext (orderColour_restColour_front hr))
  have hsum := (Finsupp.mapDomain_add (f := orderColour I τ)).trans (congrArg₂ (· + ·) hbox hrest)
  rw [boxJoin_tmul]
  show colourIso hQo (mapDomain_redContent (μ + g) τ) _ = _
  rw [colourIso_weightCast hQo (embedContent_add (0 : Fin (l + 1)) μ g)
    (embedContent_add j μ g) hsum, colourIso_juxtapose _ hbox hrest hsum,
    colourIso_embedIso_of_comp P hQo _ (redValue_frontPair h₀ h₁) (orderColour_boxColour_front h₀ h₁),
    colourIso_embedIso_of_comp P hQo _ (redValue_frontRest hr) (orderColour_restColour_front hr)]

end Colours

variable {I : Type u} [Fintype I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [NeZero D] {w : List I} {l : ℕ}
  {lam : Fin (l + 2) → I → ℕ} {ν ν' : Multiset I} {μ g μ' g' : I →₀ ℕ} {j : Fin (l + 1)}
  {τ : Equiv.Perm (Fin (l + 2))} {e : I ⊕ ℕ →₀ ℕ}
  [Fact (IsParameterPolynomials C Q)] (hν : Finsupp.toMultiset μ = ν)
  (hg : Finsupp.toMultiset g = capContent C w lam (0 : Fin (l + 1)))
  (hQ : IsParameterPolynomials C Q)
  (hg' : Finsupp.toMultiset g' = capContent C w (lam ∘ ⇑τ⁻¹) (0 : Fin (l + 1)))
  (he : embedContent (boxColour j) g' 2 + e = embedContent (restColour (0 : Fin (l + 1))) μ l)

/-- Above, only the two parts of the cup matter. -/
theorem crossedClass_boxJoin_redUnit_mul (r : RedAlgebra hQ.toOther lam (μ + g)) :
    crossedClass (D := D) hν hg hQ τ (boxJoin 0 lam hQ.toOther μ g
        (redUnit hQ.toOther _ g ⊗ₜ redUnit hQ.toOther _ μ) * r) =
      crossedClass (D := D) hν hg hQ τ r := by
  set B := boxJoin 0 lam hQ.toOther μ g (redUnit hQ.toOther _ g ⊗ₜ redUnit hQ.toOther _ μ)
  have hB : redUnit hQ.toOther lam (μ + g) * B = B ∧ B * redUnit hQ.toOther lam (μ + g) = B :=
    redUnit_boxJoin_redUnit (j := (0 : Fin (l + 1))) rfl
  show prodTmul (cupBimodule C Q D w lam 0 ν)
      (braidingGradedBimodule C D Q lam τ (ν + capContent C w lam 0)) _
        (crossedDiagram hν hg hQ τ (B * r)) = _
  rw [crossedDiagram_mul hν hg hQ τ (by rw [hB.1, hB.2])]
  refine (prodTmul_frontClass_smul _ _).trans ?_
  refine congrArg (fun m => prodTmul (cupBimodule C Q D w lam 0 ν)
    (braidingGradedBimodule C D Q lam τ (ν + capContent C w lam 0)) m
      (crossedDiagram hν hg hQ τ r)) ?_
  have h := frontClass_boxJoin_redUnit_mul (D := D) hν hg hQ (redUnit hQ.toOther lam (μ + g))
  rw [hB.2, show belowValue C Q w lam hν hg hQ (redUnit hQ.toOther lam (μ + g)) = 1 by
    rw [belowValue, LinearMap.comp_apply, cornerValue_redUnit, AlgHom.toLinearMap_apply, map_one]]
    at h
  exact h

/-- Straight strands of a triple above the right part may be put in. -/
theorem crossedClass_weightCast_restTop_mul
    (y : Canon.KLR.KLRAlgebra (extParams hQ.toOther lam)
      (embedContent (boxColour (0 : Fin (l + 1))) g 2 +
        embedContent (restColour (0 : Fin (l + 1))) μ l)) :
    crossedClass (D := D) hν hg hQ τ (Canon.KLR.weightCast _
        (embedContent_add (0 : Fin (l + 1)) μ g) (restTop lam μ g hQ * y)) =
      crossedClass (D := D) hν hg hQ τ (Canon.KLR.weightCast _
        (embedContent_add (0 : Fin (l + 1)) μ g) y) := by
  rw [← crossedClass_boxJoin_redUnit_mul, ← crossedClass_boxJoin_redUnit_mul hν hg hQ
    (Canon.KLR.weightCast _ (embedContent_add (0 : Fin (l + 1)) μ g) y), boxJoin_tmul, ← map_mul,
    ← map_mul, ← mul_assoc, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← map_mul,
    (Canon.Stendhal.isIdempotentElem_redUnit _ _ μ).eq]

variable (lam μ) in
/-- What is killed in the right part of the cup, with the pair in front. -/
def frontPairKilled : Submodule k (Canon.KLR.KLRAlgebra (extParams hQ.toOther lam)
    (embedContent (boxColour j) g' 2 + e)) :=
  ((restKilled hQ.toOther lam 0 μ).map
      (embedIso hQ.toOther μ (redValue_restColour 0 lam)).toLinearMap).comap
    (LinearMap.mulLeft k (embedIso hQ.toOther μ (redValue_restColour 0 lam)
      (redUnit hQ.toOther _ μ)) ∘ₗ (Canon.KLR.weightCast _ he).toLinearMap)

include hν hg he in
/-- A diagram with the pair in front below as an element of the product. -/
def frontPairClass : Canon.KLR.KLRAlgebra (extParams hQ.toOther lam)
    (embedContent (boxColour (0 : Fin (l + 1))) g 2 + (embedContent (boxColour j) g' 2 + e)) →ₗ[k]
      (crossedCup C Q D w lam ν τ).carrier :=
  crossedClass hν hg hQ τ ∘ₗ (Canon.KLR.weightCast _
    ((congrArg (_ + ·) he).trans (embedContent_add (0 : Fin (l + 1)) μ g))).toLinearMap

variable (hτb : τ⁻¹ 0 = j.castSucc) (hτb' : τ⁻¹ 1 = j.succ)

variable (lam τ j g') in
/-- The units of the pair in front. -/
def frontPairUnit : Canon.KLR.KLRAlgebra (extParams hQ.toOther lam)
    (embedContent (boxColour j) g' 2) :=
  embedIso hQ.toOther g' (redValue_frontPair hτb hτb')
    (redUnit hQ.toOther (boxLabels (lam ∘ ⇑τ⁻¹) (0 : Fin (l + 1))) g')

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] in
/-- The units of the pair are idempotent. -/
theorem frontPairUnit_mul_self :
    frontPairUnit lam g' j τ hQ hτb hτb' * frontPairUnit lam g' j τ hQ hτb hτb' =
      frontPairUnit lam g' j τ hQ hτb hτb' := by
  rw [frontPairUnit, ← map_mul, (Canon.Stendhal.isIdempotentElem_redUnit _ _ g').eq]

variable (C Q w lam τ j) in
/-- A diagram of the pair as an element of the algebra of the box below. -/
def frontPairValue : Canon.KLR.KLRAlgebra (extParams hQ.toOther lam)
    (embedContent (boxColour j) g' 2)
    →ₗ[k] TensorProductAlgebra Q (capPair (lam ∘ ⇑τ⁻¹) (0 : Fin (l + 1)))
      (capContent C w (lam ∘ ⇑τ⁻¹) 0) :=
  (((TensorProductAlgebra.otherEquiv hQ _ hg').symm.toAlgHom.comp
    (Canon.TensorProductAlgebra.ofStendhal _ _ _)).toLinearMap ∘ₗ
      cornerValue hQ.toOther (boxLabels (lam ∘ ⇑τ⁻¹) (0 : Fin (l + 1))) g') ∘ₗ
    (embedIso hQ.toOther g' (redValue_frontPair hτb hτb')).symm.toLinearMap

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] in
/-- Every element of the box is the value of a diagram between the units of the pair. -/
theorem exists_frontPairValue_eq
    (x : TensorProductAlgebra Q (capPair (lam ∘ ⇑τ⁻¹) (0 : Fin (l + 1)))
      (capContent C w (lam ∘ ⇑τ⁻¹) 0)) :
    ∃ d, frontPairUnit lam g' j τ hQ hτb hτb' * d * frontPairUnit lam g' j τ hQ hτb hτb' = d ∧
      frontPairValue C Q w lam j τ hQ hg' hτb hτb' d = x := by
  obtain ⟨y, rfl⟩ := (TensorProductAlgebra.otherEquiv hQ _ hg').symm.surjective x
  obtain ⟨y, rfl⟩ := Canon.TensorProductAlgebra.ofStendhal_surjective _ _ y
  obtain ⟨a, rfl⟩ := cornerValue_surjective y
  set U := redUnit hQ.toOther (boxLabels (lam ∘ ⇑τ⁻¹) (0 : Fin (l + 1))) g'
  have hUU : U * U = U := (Canon.Stendhal.isIdempotentElem_redUnit _ _ _).eq
  refine ⟨embedIso hQ.toOther g' (redValue_frontPair hτb hτb') (U * a * U), ?_, ?_⟩
  · rw [frontPairUnit, ← map_mul, ← map_mul]
    refine congrArg _ ?_
    show U * (U * a * U) * U = U * a * U
    rw [mul_assoc, mul_assoc (U * a), hUU, ← mul_assoc, ← mul_assoc, hUU]
  · show (TensorProductAlgebra.otherEquiv hQ _ hg').symm (Canon.TensorProductAlgebra.ofStendhal
      _ _ _ (cornerValue _ _ _ ((embedIso hQ.toOther g' _).symm _))) = _
    rw [AlgEquiv.symm_apply_apply, cornerValue_redUnit_mul_mul]

omit [Fintype I] [NeZero D] in
/-- Sequences of the box of the cup that begin with a colour of the pair begin with a black. -/
theorem mul_e_mem_boxKilledColours_of_head
    (u : Canon.KLR.Seq (embedContent (boxColour (0 : Fin (l + 1))) g 2)) (i : I ⊕ ℕ)
    (hj : 2 ≤ (j : ℕ))
    (hi : (embedContent (boxColour j) g' 2 : I ⊕ ℕ →₀ ℕ) i ≠ 0) (hu : u.1.head? = some i)
    (r : Canon.KLR.KLRAlgebra (extParams hQ.toOther lam) _) :
    r * Canon.KLR.e _ u ∈
      (boxKilledColours hQ.toOther lam 0 g (boxSubmodule C Q D w lam hg hQ)).map
        (embedIso hQ.toOther g (redValue_boxColour 0 lam)).toLinearMap := by
  obtain ⟨r, rfl⟩ := (embedIso hQ.toOther g (redValue_boxColour 0 lam)).surjective r
  obtain ⟨u, rfl⟩ := (Canon.KLR.seqEquiv (strandColour I (boxColour (0 : Fin (l + 1)))) rfl
    ).surjective u
  rw [← embedIso_e hQ.toOther g (redValue_boxColour 0 lam), ← map_mul]
  refine Submodule.mem_map_of_mem (f := (embedIso hQ.toOther g
    (redValue_boxColour 0 lam)).toLinearMap)
    (blackFirst_le_boxKilledColours (fun v hv => mem_boxSubmodule_of_ofStendhal_eq_zero hg hQ hv)
      ?_)
  rw [Canon.KLR.seqEquiv_val] at hu
  rcases hu' : u.1 with _ | ⟨c | n, L⟩
  · simp [hu'] at hu
  · exact e_mem_blackFirst hu' r
  · have hn : n < 2 := (mem_inr_iff u n).1 (by simp [hu'])
    simp only [hu', List.map_cons, List.head?_cons, Option.some.injEq] at hu
    refine absurd (Finsupp.mapDomain_of_notMem_range _ i ?_) hi
    rintro ⟨d | c, hd⟩
    · simp [← hu] at hd
    · rw [← hu, strandColour_inr, strandColour_inr, Sum.inr.injEq,
        show boxColour (0 : Fin (l + 1)) n = n from (if_pos hn).trans (zero_add n),
        show boxColour j c = if c < 2 then (j : ℕ) + c else l + 2 + c from rfl] at hd
      split_ifs at hd <;> omega

variable (hτr : ∀ c, τ⁻¹ (gapSkip (0 : Fin (l + 1)) c) = gapSkip j c)
  (v : Canon.KLR.Seq (embedContent (boxColour (0 : Fin (l + 1))) g 2 + e))
  (t : Triple μ' l) (hv : v.1 = (embedSeq (restColour j) μ' t).1)

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] in
include hτr hv in
/-- The cut column with a diagram of the pair, read in the order of `τ`. -/
theorem weightCast_blockColumn_mul_frontLift (hN' : μ' + g' = μ + g)
    (d : Canon.KLR.KLRAlgebra (extParams hQ.toOther lam) (embedContent (boxColour j) g' 2))
    (hd : frontPairUnit lam g' j τ hQ hτb hτb' * d * frontPairUnit lam g' j τ hQ hτb hτb' = d) :
    Canon.KLR.weightCast (extParams hQ.toOther lam)
        ((congrArg (_ + ·) he).trans (embedContent_add (0 : Fin (l + 1)) μ g))
        (blockColumn (extParams hQ.toOther lam) _ (embedContent (boxColour j) g' 2) v
          (frontPairUnit lam g' j τ hQ hτb hτb') * frontLift (extParams hQ.toOther lam) _ _ e d) =
      Canon.KLR.weightCast (extParams hQ.toOther lam) (congrArg (redContent · (l + 2)) hN')
        (orderIso hQ.toOther lam (μ' + g') τ (boxJoin 0 (lam ∘ ⇑τ⁻¹) hQ.toOther μ' g'
          ((redUnit hQ.toOther _ g' * (embedIso hQ.toOther g'
            (redValue_frontPair hτb hτb')).symm d * redUnit hQ.toOther _ g') ⊗ₜ
              Canon.KLR.e _ t.toSeq))) := by
  have hud : frontPairUnit lam g' j τ hQ hτb hτb' * d = d := by
    rw [← hd, ← mul_assoc, ← mul_assoc, frontPairUnit_mul_self]
  rw [blockColumn, mul_assoc, ← frontLift_mul, hud, orderIso_boxJoin_front hQ.toOther hτb hτb' hτr,
    show embedIso hQ.toOther μ' (redValue_frontRest hτr) (Canon.KLR.e _ t.toSeq) =
      Canon.KLR.e (extParams hQ.toOther lam) (embedSeq (restColour j) μ' t) from embedIso_e _ _ _ _,
    map_mul (embedIso hQ.toOther g' _), map_mul (embedIso hQ.toOther g' _),
    AlgEquiv.apply_symm_apply, show embedIso hQ.toOther g' (redValue_frontPair hτb hτb')
      (redUnit hQ.toOther _ g') = frontPairUnit lam g' j τ hQ hτb hτb' from rfl,
    hd, weightCast_trans]
  exact weightCast_frontColumn_mul_frontLift v
    (Function.LeftInverse.injective (g := Multiset.toFinsupp) Finsupp.toMultiset_toFinsupp
      ((embedSeq (restColour j) μ' t).2.symm.trans ((congrArg _ hv.symm).trans v.2)))
    (embedSeq (restColour j) μ' t) hv.symm _ _ d

omit [Fintype I] in
include hν hg hg' in
/-- The two weights below are one. -/
theorem contents_eq (hν' : Finsupp.toMultiset μ' = ν')
    (hN : ν' + capContent C w (lam ∘ ⇑τ⁻¹) (0 : Fin (l + 1)) = ν + capContent C w lam 0) :
    μ' + g' = μ + g :=
  Function.LeftInverse.injective (g := Multiset.toFinsupp) Finsupp.toMultiset_toFinsupp
    (by rw [map_add, map_add, hν, hg, hν', hg', hN])

variable (hN : ν' + capContent C w (lam ∘ ⇑τ⁻¹) (0 : Fin (l + 1)) = ν + capContent C w lam 0)
  (hν' : Finsupp.toMultiset μ' = ν')

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] in
include hν' hg' in
/-- The value of a diagram below, read in the order of `τ`. -/
theorem val_algebraValue_cast_toBelow {n : Multiset I}
    (h : ν' + capContent C w (lam ∘ ⇑τ⁻¹) (0 : Fin (l + 1)) = n) {N : I →₀ ℕ}
    (hN' : μ' + g' = N) (hn : Finsupp.toMultiset N = n)
    (r : RedAlgebra hQ.toOther (lam ∘ ⇑τ⁻¹) (μ' + g')) :
    (algebraValue hQ lam hn τ rfl (h ▸ toBelow C Q w (lam ∘ ⇑τ⁻¹) 0 hν' hg' hQ
        (cornerValue hQ.toOther (lam ∘ ⇑τ⁻¹) _ r) : TensorProductAlgebra Q (lam ∘ ⇑τ⁻¹) n)).val =
      colourValue hQ.toOther lam N (Canon.KLR.weightCast (extParams hQ.toOther lam)
        (congrArg (redContent · (l + 2)) hN') (orderIso hQ.toOther lam _ τ
          (redUnit hQ.toOther (lam ∘ ⇑τ⁻¹) (μ' + g') * r *
            redUnit hQ.toOther (lam ∘ ⇑τ⁻¹) (μ' + g')))) := by
  subst h hN'
  refine (CupMiddle.val_algebraValue_toBelow hQ hν' hg' _ _).trans (congrArg _ ?_)
  rw [orderEmbedding_apply]
  refine (congrArg (fun c => orderQuotientIso hQ.toOther lam _ τ (IsIdempotentElem.Corner.val c))
    ((Canon.Stendhal.redEquiv hQ.toOther (lam ∘ ⇑τ⁻¹) _).apply_symm_apply _)).trans ?_
  rw [Canon.Stendhal.val_cornerProj]
  rfl

omit [Fintype I] in
include hν hg he hτr hv hν' hN in
/-- The box in front of one arrangement has the value of the cut column. -/
theorem val_algebraValue_placedBox_front
    (d : Canon.KLR.KLRAlgebra (extParams hQ.toOther lam) (embedContent (boxColour j) g' 2))
    (hd : frontPairUnit lam g' j τ hQ hτb hτb' * d * frontPairUnit lam g' j τ hQ hτb hτb' = d) :
    (algebraValue hQ lam (toMultiset_add_capContent C w lam 0 hν hg) τ rfl
      (hN ▸ placedBox C Q w (lam ∘ ⇑τ⁻¹) ((tripleEquiv hν').symm t)
        (frontPairValue C Q w lam j τ hQ hg' hτb hτb' d) :
          TensorProductAlgebra Q (lam ∘ ⇑τ⁻¹) (ν + capContent C w lam 0))).val =
      colourValue hQ.toOther lam (μ + g) (Canon.KLR.weightCast (extParams hQ.toOther lam)
        ((congrArg (_ + ·) he).trans (embedContent_add (0 : Fin (l + 1)) μ g))
        (blockColumn (extParams hQ.toOther lam) _ (embedContent (boxColour j) g' 2) v
          (frontPairUnit lam g' j τ hQ hτb hτb') *
            frontLift (extParams hQ.toOther lam) _ _ e d)) := by
  have hN' := contents_eq hν hg hg' hν' hN
  rw [weightCast_blockColumn_mul_frontLift hQ he hτb hτb' hτr v t hv hN' d hd]
  obtain rfl : g' = Multiset.toFinsupp (capContent C w (lam ∘ ⇑τ⁻¹) (0 : Fin (l + 1))) := by
    rw [← hg', Finsupp.toMultiset_toFinsupp]
  obtain rfl : μ' = Multiset.toFinsupp ν' := by rw [← hν', Finsupp.toMultiset_toFinsupp]
  obtain ⟨t, rfl⟩ := (tripleEquiv (lam := (lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (l + 1))) hν'
    ).surjective t
  rw [Equiv.symm_apply_apply, tripleEquiv_apply]
  set a := (embedIso hQ.toOther _ (redValue_frontPair hτb hτb')).symm d with ha
  set U := redUnit hQ.toOther (boxLabels (lam ∘ ⇑τ⁻¹) (0 : Fin (l + 1)))
    (Multiset.toFinsupp (capContent C w (lam ∘ ⇑τ⁻¹) (0 : Fin (l + 1))))
  set r := boxJoin 0 (lam ∘ ⇑τ⁻¹) hQ.toOther (Multiset.toFinsupp ν') _
    ((U * a * U) ⊗ₜ Canon.KLR.e _ (t.toTriple hν').toSeq) with hr
  have hUU : U * U = U := (Canon.Stendhal.isIdempotentElem_redUnit _ _ _).eq
  have hUrU : redUnit hQ.toOther (lam ∘ ⇑τ⁻¹) _ * r * redUnit hQ.toOther (lam ∘ ⇑τ⁻¹) _ = r := by
    have hsplit : r = boxJoin 0 (lam ∘ ⇑τ⁻¹) hQ.toOther (Multiset.toFinsupp ν') _
          (U ⊗ₜ Canon.KLR.e _ (t.toTriple hν').toSeq) * r *
        boxJoin 0 (lam ∘ ⇑τ⁻¹) hQ.toOther (Multiset.toFinsupp ν') _
          (U ⊗ₜ Canon.KLR.e _ (t.toTriple hν').toSeq) := by
      rw [hr, ← boxJoin_mul_tmul, ← boxJoin_mul_tmul, Canon.KLR.e_mul_self, Canon.KLR.e_mul_self,
        ← mul_assoc, ← mul_assoc, hUU, mul_assoc (U * a), hUU]
    rw [hsplit, ← mul_assoc, ← mul_assoc, redUnit_mul_boxJoin_redUnit (j := (0 : Fin (l + 1))) rfl,
      mul_assoc _ _ (redUnit _ _ _), boxJoin_redUnit_mul_redUnit (j := (0 : Fin (l + 1))) rfl]
  have hval : placedBox C Q w (lam ∘ ⇑τ⁻¹) t (frontPairValue C Q w lam j τ hQ hg' hτb hτb' d) =
      toBelow C Q w (lam ∘ ⇑τ⁻¹) 0 hν' hg' hQ
        (cornerValue hQ.toOther (lam ∘ ⇑τ⁻¹) _ r) := by
    rw [hr, cornerValue_boxJoin (j := (0 : Fin (l + 1))) rfl]
    show (TensorProductAlgebra.otherEquiv (Fact.out : IsParameterPolynomials C Q)
      (lam ∘ ⇑τ⁻¹) _).symm
      (Canon.Stendhal.Placement.quotientHom (Fact.out : IsParameterPolynomials C Q).toOther _
        (hπ := isViolated_frame_place C w (lam ∘ ⇑τ⁻¹) t) (TensorProductAlgebra.otherEquiv
          (Fact.out : IsParameterPolynomials C Q) (capPair (lam ∘ ⇑τ⁻¹) (0 : Fin (l + 1)))
          (Multiset.toFinsupp_toMultiset _) ((TensorProductAlgebra.otherEquiv hQ _ hg').symm
            (Canon.TensorProductAlgebra.ofStendhal _ _ _ (cornerValue _ _ _ a))))) = _
    rw [AlgEquiv.apply_symm_apply, Canon.Stendhal.Placement.quotientHom_ofStendhal]
    rfl
  rw [hval]
  exact (val_algebraValue_cast_toBelow hQ hg' hν' hN hN' _ r).trans (by rw [hUrU])

include hν hg he hτr hv hν' hN in
/-- A diagram of the block below is the box in front of one arrangement. -/
theorem op_placedBox_smul_frontPairClass
    (q : Canon.KLR.KLRAlgebra (extParams hQ.toOther lam) _)
    (d : Canon.KLR.KLRAlgebra (extParams hQ.toOther lam) (embedContent (boxColour j) g' 2))
    (hd : frontPairUnit lam g' j τ hQ hτb hτb' * d * frontPairUnit lam g' j τ hQ hτb hτb' = d) :
    op (hN ▸ placedBox C Q w (lam ∘ ⇑τ⁻¹) ((tripleEquiv hν').symm t)
        (frontPairValue C Q w lam j τ hQ hg' hτb hτb' d) :
          TensorProductAlgebra Q (lam ∘ ⇑τ⁻¹) (ν + capContent C w lam 0)) •
        frontPairClass (D := D) (τ := τ) hν hg hQ he q =
      frontPairClass (D := D) (τ := τ) hν hg hQ he (q *
        (blockColumn (extParams hQ.toOther lam) _ (embedContent (boxColour j) g' 2) v
          (frontPairUnit lam g' j τ hQ hτb hτb') *
            frontLift (extParams hQ.toOther lam) _ _ e d)) := by
  refine (op_smul_crossedClass hν hg hQ _ _ _
    (val_algebraValue_placedBox_front hν hg hQ hg' he hτb hτb' hτr v t hv hN hν' d
      hd).symm).trans ?_
  rw [AlgEquiv.toLinearMap_apply, ← map_mul]
  rfl

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] in
/-- The value of the units of the pair is the unit. -/
theorem frontPairValue_frontPairUnit :
    frontPairValue C Q w lam j τ hQ hg' hτb hτb' (frontPairUnit lam g' j τ hQ hτb hτb') = 1 := by
  show (TensorProductAlgebra.otherEquiv hQ _ hg').symm (Canon.TensorProductAlgebra.ofStendhal
    _ _ _ (cornerValue _ _ _ ((embedIso hQ.toOther g' _).symm _))) = _
  rw [frontPairUnit, AlgEquiv.symm_apply_apply, cornerValue_redUnit, map_one, map_one]

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] in
/-- The cut column is fixed by the units of the pair. -/
theorem blockColumn_mul_frontLift_frontPairUnit :
    blockColumn (extParams hQ.toOther lam) _ (embedContent (boxColour j) g' 2) v
        (frontPairUnit lam g' j τ hQ hτb hτb') *
      frontLift (extParams hQ.toOther lam) _ _ e (frontPairUnit lam g' j τ hQ hτb hτb') =
    blockColumn (extParams hQ.toOther lam) _ (embedContent (boxColour j) g' 2) v
        (frontPairUnit lam g' j τ hQ hτb hτb') := by
  rw [blockColumn, mul_assoc, ← frontLift_mul, frontPairUnit_mul_self]

include hν hg hg' he hτr hv hν' hN in
/-- The arrangement below is that of the cut column. -/
theorem op_placedBox_one_smul_frontPairClass
    (q : Canon.KLR.KLRAlgebra (extParams hQ.toOther lam) _) :
    op (hN ▸ placedBox C Q w (lam ∘ ⇑τ⁻¹) ((tripleEquiv hν').symm t) 1 :
        TensorProductAlgebra Q (lam ∘ ⇑τ⁻¹) (ν + capContent C w lam 0)) •
        frontPairClass (D := D) (τ := τ) hν hg hQ he q =
      frontPairClass (D := D) (τ := τ) hν hg hQ he (q *
        blockColumn (extParams hQ.toOther lam) _ (embedContent (boxColour j) g' 2) v
          (frontPairUnit lam g' j τ hQ hτb hτb')) := by
  have h := op_placedBox_smul_frontPairClass (D := D) hν hg hQ hg' he hτb hτb' hτr v t hv hN hν' q
    (frontPairUnit lam g' j τ hQ hτb hτb') (by rw [frontPairUnit_mul_self, frontPairUnit_mul_self])
  rwa [frontPairValue_frontPairUnit, blockColumn_mul_frontLift_frontPairUnit] at h

include hν hg hν' hτr hv hN hg' in
/-- **A diagram goes to zero exactly when it is killed in one of the two parts.** -/
theorem frontPairClass_eq_zero_iff (hmod : HasCapModules C Q D w lam 0 ν)
    (hbox : τ 0 < τ 1) (hrest : StrictMono fun c => τ (gapSkip (0 : Fin (l + 1)) c))
    (r : Canon.KLR.KLRAlgebra (extParams hQ.toOther lam) _) :
    frontPairClass (D := D) (τ := τ) hν hg hQ he (Canon.KLR.concatUnit _ _ _ * r *
        blockColumn (extParams hQ.toOther lam) _ _ v (frontPairUnit lam g' j τ hQ hτb hτb')) = 0 ↔
      Canon.KLR.concatUnit _ _ _ * r *
          blockColumn (extParams hQ.toOther lam) _ _ v (frontPairUnit lam g' j τ hQ hτb hτb') ∈
        juxtaposeKilled
          ((boxKilledColours hQ.toOther lam 0 g (boxSubmodule C Q D w lam hg hQ)).map
            (embedIso hQ.toOther g (redValue_boxColour 0 lam)).toLinearMap)
          (frontPairKilled lam μ hQ he) := by
  set φ := Canon.KLR.weightCast (extParams hQ.toOther lam) (embedContent_add (0 : Fin (l + 1)) μ g)
  set ρ := embedIso hQ.toOther μ (redValue_restColour (0 : Fin (l + 1)) lam)
  set u' := redUnit hQ.toOther (lam ∘ gapSkip (0 : Fin (l + 1))) μ
  set E := blockColumn (extParams hQ.toOther lam) _ _ v
    (frontPairUnit lam g' j τ hQ hτb hτb') with hE
  set q := Canon.KLR.concatUnit (extParams hQ.toOther lam) _ _ * r * E
  set y := Canon.KLR.weightCast (extParams hQ.toOther lam) (congrArg
    (embedContent (boxColour (0 : Fin (l + 1))) g 2 + ·) he) q with hy
  set X := (boxKilledColours hQ.toOther lam 0 g (boxSubmodule C Q D w lam hg hQ)).map
    (embedIso hQ.toOther g (redValue_boxColour 0 lam)).toLinearMap
  set Y := (restKilled hQ.toOther lam 0 μ).map ρ.toLinearMap with hY
  have hN' := contents_eq hν hg hg' hν' hN
  have hφy : φ y = Canon.KLR.weightCast (extParams hQ.toOther lam)
      ((congrArg (_ + ·) he).trans (embedContent_add (0 : Fin (l + 1)) μ g)) q :=
    weightCast_trans _ _ _
  -- the column ends in sequences of the order
  have hsum : y = y * φ.symm (∑ z ∈ (Finset.univ : Finset (Triple (μ + g) (l + 2))),
      Canon.KLR.e (extParams hQ.toOther lam) (orderSeq (μ + g) τ z)) := by
    refine φ.injective ?_
    rw [map_mul φ, AlgEquiv.apply_symm_apply, hφy, map_mul, mul_assoc]
    refine congrArg _ ?_
    rw [hE, ← blockColumn_mul_frontLift_frontPairUnit hQ hτb hτb' v,
      weightCast_blockColumn_mul_frontLift hQ he hτb hτb' hτr v t hv hN' _
        (by rw [frontPairUnit_mul_self, frontPairUnit_mul_self])]
    generalize μ + g = N at hN'
    subst hN'
    show orderIso hQ.toOther lam _ τ _ = orderIso hQ.toOther lam _ τ _ * _
    have hU : ∑ z, Canon.KLR.e (extParams hQ.toOther lam) (orderSeq (μ' + g') τ z) =
        orderIso hQ.toOther lam (μ' + g') τ (redUnit hQ.toOther (lam ∘ ⇑τ⁻¹) _) := by
      rw [redUnit, map_sum]
      exact Finset.sum_congr rfl fun z _ => (orderIso_e _ _ _ _ z.toSeq).symm
    rw [hU, ← map_mul, frontPairUnit, AlgEquiv.symm_apply_apply,
      (Canon.Stendhal.isIdempotentElem_redUnit _ _ g').eq,
      (Canon.Stendhal.isIdempotentElem_redUnit _ _ g').eq,
      boxJoin_redUnit_mul_redUnit (j := (0 : Fin (l + 1))) rfl]
  have hC : Canon.KLR.concatUnit (extParams hQ.toOther lam) _ _ * y = y := by
    rw [hy, ← weightCast_concatUnit (P := extParams hQ.toOther lam) he, ← map_mul, ← mul_assoc,
      ← mul_assoc,
      ← Canon.KLR.juxtapose_one, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, one_mul,
      Canon.KLR.juxtapose_one]
  -- putting in the units on the right part
  have hmem : y ∈ juxtaposeKilled X (Y.comap (LinearMap.mulLeft k (ρ u'))) ↔
      restTop lam μ g hQ * y ∈ juxtaposeKilled X Y := by
    constructor
    · intro h
      clear_value y
      clear hy hφy hsum hC
      induction h using Submodule.span_induction with
      | mem y h =>
        obtain ⟨c, r', hc, rfl⟩ := h
        refine Submodule.subset_span ⟨(1 ⊗ₜ ρ u') * c, r', ?_, ?_⟩
        · have key : TensorProduct.map X.mkQ Y.mkQ ∘ₗ LinearMap.mulLeft k (1 ⊗ₜ ρ u') =
              TensorProduct.map LinearMap.id
                  (Submodule.mapQ _ Y (LinearMap.mulLeft k (ρ u')) le_rfl) ∘ₗ
                TensorProduct.map X.mkQ (Y.comap (LinearMap.mulLeft k (ρ u'))).mkQ :=
            TensorProduct.ext' fun a b => by simp [Algebra.TensorProduct.tmul_mul_tmul]
          exact (LinearMap.congr_fun key c).trans (by rw [LinearMap.comp_apply, hc, map_zero])
        · rw [map_mul, mul_assoc]
      | zero => simp
      | add a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb
      | smul a b _ hb => rw [mul_smul_comm]; exact Submodule.smul_mem _ a hb
    · intro h
      have hle : Y ≤ Y.comap (LinearMap.mulLeft k (ρ u')) := by
        rintro _ ⟨z, hz, rfl⟩
        exact ⟨u' * z, by simpa using mul_mul_mem_restKilled hz u' 1, map_mul ρ u' z⟩
      have hout : Canon.KLR.juxtapose (extParams hQ.toOther lam) _ _ (1 ⊗ₜ (1 - ρ u')) * y ∈
          juxtaposeKilled X (Y.comap (LinearMap.mulLeft k (ρ u'))) := by
        refine Submodule.subset_span ⟨_, y, ?_, rfl⟩
        rw [TensorProduct.map_tmul, Submodule.mkQ_apply _ (1 - ρ u'),
          (Submodule.Quotient.mk_eq_zero _).2 ?_, TensorProduct.tmul_zero]
        show ρ u' * (1 - ρ u') ∈ Y
        rw [mul_sub, mul_one, ← map_mul, (Canon.Stendhal.isIdempotentElem_redUnit _ _ μ).eq,
          sub_self]
        exact zero_mem _
      have := add_mem hout (juxtaposeKilled_mono le_rfl hle h)
      rwa [restTop, ← add_mul, ← map_add, ← TensorProduct.tmul_add, sub_add_cancel,
        Canon.KLR.juxtapose_one, hC] at this
  have hkill : q ∈ juxtaposeKilled X (frontPairKilled lam μ hQ he) ↔
      y ∈ juxtaposeKilled X (Y.comap (LinearMap.mulLeft k (ρ u'))) := by
    rw [hy, weightCast_mem_juxtaposeKilled_iff]
    rfl
  rw [hkill, hmem, ← crossedClass_eq_zero_iff hν hg hQ hmod hbox hrest y _ hsum,
    crossedClass_weightCast_restTop_mul, hφy]
  rfl

include hν hg he hτr hv hν' hN hg' in
/-- The elements at an arrangement. -/
theorem exists_frontPairClass_eq (hmod : HasCapModules C Q D w lam 0 ν)
    (m : (crossedCup C Q D w lam ν τ).carrier)
    (hm : op (hN ▸ placedBox C Q w (lam ∘ ⇑τ⁻¹) ((tripleEquiv hν').symm t) 1 :
      TensorProductAlgebra Q (lam ∘ ⇑τ⁻¹) (ν + capContent C w lam 0)) • m = m) :
    ∃ r, frontPairClass (D := D) (τ := τ) hν hg hQ he (Canon.KLR.concatUnit _ _ _ * r *
        blockColumn (extParams hQ.toOther lam) _ _ v
          (frontPairUnit lam g' j τ hQ hτb hτb')) = m := by
  obtain ⟨x, rfl⟩ := crossedClass_surjective (τ := τ) hν hg hQ hmod m
  set P := extParams hQ.toOther lam
  set φ' := Canon.KLR.weightCast P ((congrArg (embedContent (boxColour (0 : Fin (l + 1))) g 2 + ·)
    he).trans (embedContent_add (0 : Fin (l + 1)) μ g))
  set B := boxJoin 0 lam hQ.toOther μ g (redUnit hQ.toOther _ g ⊗ₜ redUnit hQ.toOther _ μ) with hB
  refine ⟨φ'.symm (B * x), ?_⟩
  rw [← op_placedBox_one_smul_frontPairClass hν hg hQ hg' he hτb hτb' hτr v t hv hN hν']
  refine Eq.trans ?_ hm
  refine congrArg _ ?_
  show crossedClass hν hg hQ τ (φ' _) = _
  rw [map_mul, AlgEquiv.apply_symm_apply, ← mul_assoc,
    ← crossedClass_boxJoin_redUnit_mul hν hg hQ x]
  refine congrArg (fun z => crossedClass hν hg hQ τ (z * x)) ?_
  rw [show φ' (Canon.KLR.concatUnit P _ _) = Canon.KLR.weightCast P
      (embedContent_add (0 : Fin (l + 1)) μ g) (Canon.KLR.concatUnit P _ _) by
    rw [← weightCast_concatUnit (P := P) he, weightCast_trans], hB, boxJoin_tmul, ← map_mul,
    Canon.KLR.concatUnit_mul_juxtapose]

include hν hg he hτr hv hν' hN in
/-- **A diagram of the block below is the box below.** -/
theorem frontPairClass_mul_frontLift (r : Canon.KLR.KLRAlgebra (extParams hQ.toOther lam) _)
    (d : Canon.KLR.KLRAlgebra (extParams hQ.toOther lam) (embedContent (boxColour j) g' 2))
    (hd : frontPairUnit lam g' j τ hQ hτb hτb' * d * frontPairUnit lam g' j τ hQ hτb hτb' = d) :
    frontPairClass (D := D) (τ := τ) hν hg hQ he (Canon.KLR.concatUnit _ _ _ * r *
        blockColumn (extParams hQ.toOther lam) _ _ v (frontPairUnit lam g' j τ hQ hτb hτb') *
        frontLift (extParams hQ.toOther lam) _ (embedContent (boxColour j) g' 2) e d) =
      op (hN ▸ boxBelow C Q w (lam ∘ ⇑τ⁻¹) ν' (frontPairValue C Q w lam j τ hQ hg' hτb hτb' d) :
        TensorProductAlgebra Q (lam ∘ ⇑τ⁻¹) (ν + capContent C w lam 0)) •
        frontPairClass (D := D) (τ := τ) hν hg hQ he (Canon.KLR.concatUnit _ _ _ * r *
          blockColumn (extParams hQ.toOther lam) _ _ v (frontPairUnit lam g' j τ hQ hτb hτb')) := by
  set x := frontPairValue C Q w lam j τ hQ hg' hτb hτb' d
  set t' := (tripleEquiv (lam := (lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (l + 1))) hν').symm t
  have hfix : placedBox C Q w (lam ∘ ⇑τ⁻¹) t' 1 * boxBelow C Q w (lam ∘ ⇑τ⁻¹) ν' x =
      placedBox C Q w (lam ∘ ⇑τ⁻¹) t' x := by
    rw [boxBelow_apply]
    refine (Finset.mul_sum _ _ _).trans ?_
    rw [Finset.sum_eq_single t']
    · rw [← map_mul, one_mul]
    · intro s _ hs
      rw [← one_mul x, map_mul, ← mul_assoc, placedBox_one_mul_placedBox_one hs.symm, zero_mul]
    · simp
  have hmul : ∀ {n n' : Multiset I} (h : n = n') (a b : TensorProductAlgebra Q (lam ∘ ⇑τ⁻¹) n),
      (h ▸ (a * b) : TensorProductAlgebra Q (lam ∘ ⇑τ⁻¹) n') = (h ▸ a) * (h ▸ b) := by
    intro n n' h a b
    subst h
    rfl
  rw [mul_assoc (Canon.KLR.concatUnit _ _ _ * r) _ (frontLift _ _ _ e d),
    ← op_placedBox_smul_frontPairClass hν hg hQ hg' he hτb hτb' hτr v t hv hN hν' _ d hd,
    ← op_placedBox_one_smul_frontPairClass hν hg hQ hg' he hτb hτb' hτr v t hv hN hν', smul_smul,
    ← op_mul, ← hmul, hfix]

end FloerLinks.Webster.CupFirst

end
