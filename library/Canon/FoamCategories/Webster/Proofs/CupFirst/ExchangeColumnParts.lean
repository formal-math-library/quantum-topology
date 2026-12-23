import Canon.FoamCategories.Webster.Proofs.CupFirst.BoxParts
import Canon.FoamCategories.Webster.Proofs.CupFirst.CrossedPartProjective
import Canon.FoamCategories.Webster.Proofs.CupFirst.ExchangeCoefficients
import Canon.FoamCategories.Webster.Proofs.CupFirst.ExchangeSides

/-!
# The two factors of a cap and a cup at one arrangement below an exchange

At an arrangement with the box of the pair in front and a shuffle of the colours beside it, the cap
has the columns of the diagrams of the box of the cup and the cup has the reflected diagrams of the
strands beside the cup that end in the box of the pair. Together, past the exchange, they are the
part of the cup above crossed red strands at that arrangement and shuffle.

## Main definitions

* `FloerLinks.Webster.CupFirst.exchangeColumn`: the factor in the cap.
* `FloerLinks.Webster.CupFirst.exchangeEnding`: the factor below the cup.

## Main statements

* `FloerLinks.Webster.CupFirst.exists_exchange_generators`: their value past the exchange.
* `FloerLinks.Webster.CupFirst.exists_exchangeEnding_eq`: all of the cup at an arrangement.
-/

noncomputable section

universe u v

namespace FloerLinks.Webster.CupFirst

open FoamCat.Webster KLR KLR.CupCap QuantumGroup MulOpposite
open KLR.StendhalTriple
open Canon.Stendhal (RedAlgebra redUnit redUnit_mul_toSeq toSeq_mul_redUnit redContent Triple
  extParams redValue)
open FloerLinks.Webster.Stendhal (boxLabels)
open FloerLinks.Webster.RedKLR
open scoped TensorProduct Classical

attribute [local instance high] instBEqOfDecidableEq
attribute [local instance] IsIdempotentElem.Corner.instModule IsIdempotentElem.Corner.instAlgebra
attribute [local instance] instModuleCrossedCup pairRightModule smulCommClass_pairRightPart
  smulCommClass_crossedCup smulCommClass_crossedCup'

variable {I : Type u} [Fintype I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [Fact (IsParameterPolynomials C Q)]
  {w : List I}

omit [Fintype I] in
/-- An elementary tensor at one index, mapped and turned round. -/
theorem comm_map_single {ι : Type*} [DecidableEq ι] {A B : Type*} [AddCommGroup A] [Module k A]
    [AddCommGroup B] [Module k B] {A' B' : ι → Type*} [∀ i, AddCommGroup (A' i)]
    [∀ i, Module k (A' i)] [∀ i, AddCommGroup (B' i)] [∀ i, Module k (B' i)]
    (p : ∀ i, A →ₗ[k] A' i) (q : ∀ i, B →ₗ[k] B' i) (i : ι) (a : A) (b : B) :
    (fun j => TensorProduct.comm k _ _ (TensorProduct.map (p j) (q j)
      ((Pi.single i (a ⊗ₜ[k] b) : ι → A ⊗[k] B) j))) = Pi.single i (q i b ⊗ₜ[k] p i a) := by
  funext j
  rcases eq_or_ne j i with rfl | hne
  · rw [Pi.single_eq_same, Pi.single_eq_same, TensorProduct.map_tmul, TensorProduct.comm_tmul]
  · rw [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hne, map_zero, map_zero]

section Box

variable {l : ℕ} {lamPlus : Fin (l + 2) → I → ℕ} {ν : Multiset I}

omit [Fintype I] in
/-- The box alone keeps the classes in front. -/
theorem frontClass_boxBelow_one_mul
    (z : TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus 0)) :
    frontClass C Q D w lamPlus ν
        (boxBelow C Q w lamPlus ν (1 : Block C Q w _ _) * z) =
      frontClass C Q D w lamPlus ν z := by
  rw [boxBelow_apply]
  simp only [placedBox_one]
  exact frontClass_sum_frontUnit_mul _ _ _ z

omit [Fintype I] in
/-- Scalars beside a cap are scalars below it. -/
theorem op_smul_one_smul_capFrontClass (c : k)
    (z : TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus 0)) :
    op (c • (1 : TensorProductAlgebra Q (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν)) •
        capFrontClass C Q D w lamPlus ν z =
      capFrontClass C Q D w lamPlus ν (c • z) := by
  rw [show c • (1 : TensorProductAlgebra Q (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν) =
      TensorProductAlgebra.mk Q _ (c • 1) by rw [map_smul, map_one], op_smul_capFrontClass,
    map_smul, map_smul, smul_mul_assoc]
  refine Subtype.ext ?_
  show frontClass C Q D w lamPlus ν (c • _) = frontClass C Q D w lamPlus ν (c • z)
  rw [map_smul, map_smul, restBelowHom_one, flip_boxBelow, TensorProductAlgebra.flip_apply Q _ 1,
    map_one, unop_one, frontClass_boxBelow_one_mul]

omit [Fintype I] in
/-- Scalars beside a cup are scalars below it. -/
theorem smul_one_smul_frontClass (c : k)
    (z : TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus 0)) :
    (c • (1 : TensorProductAlgebra Q (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν)) •
        (show (cupBimodule C Q D w lamPlus (0 : Fin (l + 1)) ν).carrier from
          frontClass C Q D w lamPlus ν z) =
      frontClass C Q D w lamPlus ν (c • z) := by
  rw [show c • (1 : TensorProductAlgebra Q (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν) =
      TensorProductAlgebra.mk Q _ (c • 1) by rw [map_smul, map_one]]
  refine (smul_frontClass _ z).trans ?_
  rw [map_smul, smul_mul_assoc, map_smul, map_smul, restBelowHom_one,
    frontClass_boxBelow_one_mul]

omit [Fintype I] in
/-- What is killed in the box is the same in two rows with the same ends, on the same colours. -/
theorem boxBlockClass_mem_killed_of_rows {n : ℕ} {l' : ℕ} {lam' : Fin (l' + 2) → I → ℕ}
    {Lam : Fin n → I → ℕ} {f : ℕ ↪ ℕ} {g : I →₀ ℕ} (hQ : IsParameterPolynomials C Q)
    (h₀ : lamPlus (0 : Fin (l + 1)).castSucc = lam' (0 : Fin (l' + 1)).castSucc)
    (h₁ : lamPlus (0 : Fin (l + 1)).succ = lam' (0 : Fin (l' + 1)).succ)
    (hg : Finsupp.toMultiset g = capContent C w lamPlus (0 : Fin (l + 1)))
    (hg' : Finsupp.toMultiset g = capContent C w lam' (0 : Fin (l' + 1)))
    (hf : ∀ c, redValue (boxLabels lamPlus (0 : Fin (l + 1))) c = redValue Lam (f c))
    (hf' : ∀ c, redValue (boxLabels lam' (0 : Fin (l' + 1))) c = redValue Lam (f c))
    {x : RedAlgebra hQ.toOther (boxLabels lamPlus (0 : Fin (l + 1))) g}
    {x' : RedAlgebra hQ.toOther (boxLabels lam' (0 : Fin (l' + 1))) g}
    (e : embedIso hQ.toOther g hf x = embedIso hQ.toOther g hf' x')
    (h : boxBlockClass C Q w lamPlus hg hQ x ∈
      Submodule.span (Block C Q w (lamPlus (0 : Fin (l + 1)).castSucc)
          (lamPlus (0 : Fin (l + 1)).succ))
        (killed C Q D w (lamPlus (0 : Fin (l + 1)).castSucc) (lamPlus (0 : Fin (l + 1)).succ) :
          Set (Block C Q w (lamPlus (0 : Fin (l + 1)).castSucc)
            (lamPlus (0 : Fin (l + 1)).succ)))) :
    boxBlockClass C Q w lam' hg' hQ x' ∈
      Submodule.span (Block C Q w (lam' (0 : Fin (l' + 1)).castSucc)
          (lam' (0 : Fin (l' + 1)).succ))
        (killed C Q D w (lam' (0 : Fin (l' + 1)).castSucc) (lam' (0 : Fin (l' + 1)).succ) :
          Set (Block C Q w (lam' (0 : Fin (l' + 1)).castSucc)
            (lam' (0 : Fin (l' + 1)).succ))) := by
  suffices aux : ∀ {a b a' b' : I → ℕ} (_ : a = a') (_ : b = b')
      (hg : Finsupp.toMultiset g = content C w a) (hg' : Finsupp.toMultiset g = content C w a')
      (hf : ∀ c, redValue ![a, b] c = redValue Lam (f c))
      (hf' : ∀ c, redValue ![a', b'] c = redValue Lam (f c))
      (x : RedAlgebra hQ.toOther ![a, b] g) (x' : RedAlgebra hQ.toOther ![a', b'] g),
      embedIso hQ.toOther g hf x = embedIso hQ.toOther g hf' x' →
      ((TensorProductAlgebra.otherEquiv hQ ![a, b] hg).symm
          (Canon.TensorProductAlgebra.ofStendhal _ _ _ (cornerValue hQ.toOther ![a, b] g x))) ∈
        Submodule.span (Block C Q w a b) (killed C Q D w a b : Set (Block C Q w a b)) →
      ((TensorProductAlgebra.otherEquiv hQ ![a', b'] hg').symm
          (Canon.TensorProductAlgebra.ofStendhal _ _ _ (cornerValue hQ.toOther ![a', b'] g x'))) ∈
        Submodule.span (Block C Q w a' b') (killed C Q D w a' b' : Set (Block C Q w a' b')) from
    aux h₀ h₁ hg hg' hf hf' x x' e h
  intro a b a' b' ha hb hg hg' hf hf' x x' e h
  subst ha hb
  obtain rfl : x = x' := (embedIso hQ.toOther g hf).injective e
  exact h

end Box

variable {m : ℕ} {lam : Fin (m + 2 + 2) → I → ℕ} {τ : Equiv.Perm (Fin (m + 2 + 2))}
  {ν' : Multiset I} {μr g g₂ : I →₀ ℕ} (hQ : IsParameterPolynomials C Q)
  (hgL : Finsupp.toMultiset g =
    capContent C w ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1)))
  (hgL₂ : Finsupp.toMultiset g₂ =
    capContent C w (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1)))
  (hg : Finsupp.toMultiset g = capContent C w lam (0 : Fin (m + 2 + 1)))
  (hg₂ : Finsupp.toMultiset g₂ = capContent C w (lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)))
  (hτb : τ⁻¹ 0 = (pairPlace m).castSucc) (hτb' : τ⁻¹ 1 = (pairPlace m).succ)
  (hτr : ∀ c, τ⁻¹ (gapSkip (0 : Fin (m + 2 + 1)) c) = gapSkip (pairPlace m) c)
  (tr : Triple (μr + g) (m + 2))
  (f : Canon.KLR.Shuffle (embedContent (boxColour (0 : Fin (m + 2 + 1))) g 2) (pairsRest m μr)
    (pairColumnSeq tr))

variable (D) in
/-- The columns of the cap at a shuffle below an arrangement. -/
def exchangeColumn :
    Canon.KLR.KLRAlgebra (extParams hQ.toOther lam)
        (embedContent (boxColour (0 : Fin (m + 2 + 1))) g 2) →+
      (capBimodule C Q D w ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1))
        (Finsupp.toMultiset μr)).carrier :=
  AddMonoidHom.mk' (fun a => columnClass D (μr := μr) rfl hgL hQ (redValue_frontRest hτr)
      (Canon.KLR.juxtapose (extParams hQ.toOther lam) _ _
          ((a * Canon.KLR.e _ f.leftSeq) ⊗ₜ Canon.KLR.e _ f.rightSeq) *
        (Canon.KLR.crossingWord (extParams hQ.toOther lam) _ (Canon.KLR.shuffleLetters 0 f.1) *
          Canon.KLR.e _ (pairColumnSeq tr))))
    fun a a' => by rw [add_mul, TensorProduct.add_tmul, map_add, add_mul, map_add]

/-- The diagrams below the cup that end in the box of the pair at a shuffle. -/
def exchangeEnding :
    Canon.KLR.KLRAlgebra (extParams hQ.toOther lam)
        (embedContent (boxColour (pairPlace m)) g₂ 2 + pairsRest m μr) →ₗ[k]
      TensorProductAlgebra Q (lam ∘ gapSkip (0 : Fin (m + 2 + 1)))
        (Finsupp.toMultiset μr +
          capContent C w (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1))) :=
  endingValue C Q w (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) rfl hgL₂ hQ
      (restArrangement (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) tr f) ∘ₗ
    ((embedIso hQ.toOther (μr + g₂) (redValue_restRow (lam := lam) rfl)).symm.toLinearMap ∘ₗ
      (Canon.KLR.weightCast (extParams hQ.toOther lam) (pairsRest_right μr g₂)).toLinearMap)

include hg in
omit [Fintype I] in
/-- A column killed in the box of the cup is zero. -/
theorem exchangeColumn_eq_zero
    (hmod₀ : HasCapModules C Q D w ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) 0
      (Finsupp.toMultiset μr))
    {a : Canon.KLR.KLRAlgebra (extParams hQ.toOther lam)
      (embedContent (boxColour (0 : Fin (m + 2 + 1))) g 2)}
    (ha : a * Canon.KLR.e _ f.leftSeq ∈ cupBoxKilled C Q D w hg hQ) :
    exchangeColumn D hQ hgL hτr tr f a = 0 :=
  columnClass_juxtapose_eq_zero rfl hgL hQ (redValue_frontRest hτr) hg hmod₀ ha _ f.rightSeq
    (val_rightSeq_restArrangement ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) tr f) _

include hg₂ hτb hτb' hτr in
omit [Fintype I] in
/-- What is zero in the right part at a shuffle is zero below the cup. -/
theorem exchangeEnding_eq_zero
    {z : Canon.KLR.KLRAlgebra (extParams hQ.toOther lam)
      (embedContent (boxColour (pairPlace m)) g₂ 2 + pairsRest m μr)}
    (hz : rightPairValue C Q w (L := (lam ∘ ⇑τ⁻¹) ∘ gapSkip (pairPlace m)) hQ rfl hg₂
      (restRow_eq hτb hτb' hτr) (pairsRest_right μr g₂)
      (restArrangement ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (pairPlace m)) tr f) z = 0) :
    exchangeEnding hQ hgL₂ tr f z = 0 := by
  have h := (rightPairValue_eq_zero_iff (L := (lam ∘ ⇑τ⁻¹) ∘ gapSkip (pairPlace m)) hQ rfl hg₂
    (restRow_eq hτb hτb' hτr) rfl (pairsRest_right μr g₂) _ f.rightSeq
    (val_rightSeq_restArrangement _ tr f) z).1 hz
  rw [embedIso_redUnit_congr hQ.toOther _ (redValue_restPair (lam := lam) (j := pairPlace m)
    (rfl : lam ∘ gapSkip (0 : Fin (m + 2 + 1)) = _) rfl)] at h
  exact congrArg unop (congrArg Subtype.val ((rightPairValue_eq_zero_iff
    (L := lam ∘ gapSkip (0 : Fin (m + 2 + 1))) hQ rfl hgL₂ rfl rfl (pairsRest_right μr g₂) _
    f.rightSeq (val_rightSeq_restArrangement _ tr f) z).2 h))

include hg₂ hτb hτb' in
omit [Fintype I] in
/-- Below the cup, what the box kills under the right part gives zero. -/
theorem frontClass_flip_exchangeEnding_eq_zero
    (z : Canon.KLR.KLRAlgebra (extParams hQ.toOther lam)
      (embedContent (boxColour (pairPlace m)) g₂ 2 + pairsRest m μr))
    {d : Canon.KLR.KLRAlgebra (extParams hQ.toOther lam)
      (embedContent (boxColour (pairPlace m)) g₂ 2)}
    (hd : frontPairUnit lam g₂ (pairPlace m) τ hQ hτb hτb' * d *
      frontPairUnit lam g₂ (pairPlace m) τ hQ hτb hτb' = d)
    (hkill : frontPairValue C Q w lam (pairPlace m) τ hQ hg₂ hτb hτb' d ∈
      Submodule.span (Block C Q w ((lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)).castSucc)
          ((lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)).succ))
        (killed C Q D w ((lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)).castSucc)
            ((lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)).succ) :
          Set (Block C Q w ((lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)).castSucc)
            ((lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)).succ)))) :
    frontClass C Q D w (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) (Finsupp.toMultiset μr)
      (TensorProductAlgebra.flip Q _ (exchangeEnding hQ hgL₂ tr f
        (z * Canon.KLR.juxtapose (extParams hQ.toOther lam) _ _ (d ⊗ₜ 1)))) = 0 := by
  have hu : embedIso hQ.toOther g₂ (redValue_restPair (lam := lam) (j := pairPlace m)
        (rfl : lam ∘ gapSkip (0 : Fin (m + 2 + 1)) = _) rfl)
      (redUnit hQ.toOther (boxLabels (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1))) g₂) =
        frontPairUnit lam g₂ (pairPlace m) τ hQ hτb hτb' :=
    embedIso_redUnit_congr hQ.toOther _ _
  obtain ⟨a, rfl⟩ := (embedIso hQ.toOther g₂ (redValue_restPair (lam := lam) (j := pairPlace m)
    (rfl : lam ∘ gapSkip (0 : Fin (m + 2 + 1)) = _) rfl)).surjective d
  have ha : redUnit hQ.toOther _ g₂ * a * redUnit hQ.toOther _ g₂ = a := by
    refine (embedIso hQ.toOther g₂ (redValue_restPair (lam := lam) (j := pairPlace m)
      (rfl : lam ∘ gapSkip (0 : Fin (m + 2 + 1)) = _) rfl)).injective ?_
    rw [map_mul, map_mul, hu]
    exact hd
  have hval : boxBlockClass C Q w (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) hgL₂ hQ a ∈
      Submodule.span (Block C Q w ((lam ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1)).castSucc)
          ((lam ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1)).succ))
        (killed C Q D w ((lam ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1)).castSucc)
            ((lam ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1)).succ) :
          Set (Block C Q w ((lam ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1)).castSucc)
            ((lam ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1)).succ))) := by
    refine boxBlockClass_mem_killed_of_rows (lamPlus := lam ∘ ⇑τ⁻¹) hQ ?_ ?_ hg₂ hgL₂
      (redValue_frontPair hτb hτb') _ ((AlgEquiv.apply_symm_apply _ _)) hkill
    · exact congrArg lam (hτb.trans (Fin.ext rfl))
    · exact congrArg lam (hτb'.trans (Fin.ext rfl))
  have hY : exchangeEnding hQ hgL₂ tr f (z * Canon.KLR.juxtapose (extParams hQ.toOther lam) _ _
      (embedIso hQ.toOther g₂ (redValue_restPair (lam := lam) (j := pairPlace m)
        (rfl : lam ∘ gapSkip (0 : Fin (m + 2 + 1)) = _) rfl) a ⊗ₜ 1)) =
      exchangeEnding hQ hgL₂ tr f z * placedBox C Q w (lam ∘ gapSkip (0 : Fin (m + 2 + 1)))
        (restArrangement (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) tr f)
        (boxBlockClass C Q w (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) hgL₂ hQ a) :=
    congrArg unop (congrArg Subtype.val (rightPairValue_mul_juxtapose
      (L := lam ∘ gapSkip (0 : Fin (m + 2 + 1))) hQ rfl hgL₂ rfl rfl (pairsRest_right μr g₂)
      (restArrangement (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) tr f) z ha))
  rw [hY, TensorProductAlgebra.flip_mul, flip_placedBox, ← mul_one (TensorProductAlgebra.flip Q _
    (boxBlockClass C Q w _ hgL₂ hQ a)), ← boxBelow_mul_placedBox, mul_assoc]
  refine frontClass_boxBelow_mul_eq_zero (b := op _) ?_ _
  change TensorProductAlgebra.flip Q _ (MulOpposite.unop (op _)) ∈ Submodule.span _ _
  rw [MulOpposite.unop_op, TensorProductAlgebra.flip_flip]
  exact hval

omit [Fintype I] in
/-- **All of the cup at the arrangement of a shuffle comes from below.** -/
theorem exists_exchangeEnding_eq
    (c : TensorProductAlgebra Q (lam ∘ gapSkip (0 : Fin (m + 2 + 1)))
      (Finsupp.toMultiset μr +
        capContent C w (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1)))) :
    ∃ z, TensorProductAlgebra.idem Q ((lam ∘ gapSkip (0 : Fin (m + 2 + 1))) ∘
          gapSkip (0 : Fin (m + 1)))
          (restArrangement (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) tr f) •
        (show (cupBimodule C Q D w (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1))
            (Finsupp.toMultiset μr)).carrier from
          frontClass C Q D w _ _ c) =
      frontClass C Q D w _ _ (TensorProductAlgebra.flip Q _ (exchangeEnding hQ hgL₂ tr f z)) := by
  set t := restArrangement (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) tr f
  have hU : frontUnit (rfl : Finsupp.toMultiset μr = _) hgL₂ hQ t *
      frontUnit (rfl : Finsupp.toMultiset μr = _) hgL₂ hQ t =
        frontUnit (rfl : Finsupp.toMultiset μr = _) hgL₂ hQ t := by
    rw [← placedBox_one_eq rfl hgL₂ hQ, ← map_mul, one_mul]
  obtain ⟨b, hb⟩ := exists_endingValue_eq (rfl : Finsupp.toMultiset μr = _) hgL₂ hQ t
    (y := TensorProductAlgebra.flip Q (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) c *
      frontUnit rfl hgL₂ hQ t) (by rw [mul_assoc, hU])
  refine ⟨(Canon.KLR.weightCast (extParams hQ.toOther lam) (pairsRest_right μr g₂)).symm
    (embedIso hQ.toOther (μr + g₂) (redValue_restRow (lam := lam) rfl) b), ?_⟩
  have hV : exchangeEnding hQ hgL₂ tr f
      ((Canon.KLR.weightCast (extParams hQ.toOther lam) (pairsRest_right μr g₂)).symm
        (embedIso hQ.toOther (μr + g₂) (redValue_restRow (lam := lam) rfl) b)) =
      TensorProductAlgebra.flip Q (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) c *
        frontUnit rfl hgL₂ hQ t := by
    refine Eq.trans ?_ hb
    show endingValue C Q w (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) rfl hgL₂ hQ t _ = _
    refine congrArg _ ?_
    simp
  rw [hV, TensorProductAlgebra.flip_mul, TensorProductAlgebra.flip_flip,
    (flip_frontUnit _ _ _ _ 0).1]
  have htop : topValue Q (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) (rfl : Finsupp.toMultiset μr = _) hQ
      (Canon.KLR.e _ (t.toTriple rfl).toSeq) = TensorProductAlgebra.idem Q _ t := by
    refine (topValue_eq_mk rfl hQ (a := StendhalAlgebra.idem Q _ t) ?_).trans
      (TensorProductAlgebra.mk_idem Q _ t)
    rw [cornerValue_e, StendhalAlgebra.toOther_idem]
  have hrest : restBelow C Q w (lam ∘ gapSkip (0 : Fin (m + 2 + 1)))
      (rfl : Finsupp.toMultiset μr = _) hgL₂ hQ
      (Canon.KLR.e _ (t.toTriple rfl).toSeq) = frontUnit rfl hgL₂ hQ t := by
    rw [restBelow_eq, redUnit_mul_toSeq, toSeq_mul_redUnit]
    exact congrArg (toBelow C Q w (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) 0 rfl hgL₂ hQ)
      (cornerValue_boxJoin_redUnit (j := (0 : Fin (m + 1))) rfl (t.toTriple rfl))
  rw [← htop, ← hrest]
  exact tmul_one_smul_frontClass (D := D) rfl hgL₂ hQ _ c

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] in
/-- Beside the cup, a diagram that ends at a shuffle, between the units, on coloured strands. -/
theorem weightCast_symm_ending (z : Canon.KLR.KLRAlgebra (extParams hQ.toOther lam)
    (embedContent (boxColour (pairPlace m)) g₂ 2 + pairsRest m μr)) :
    (Canon.KLR.weightCast (extParams hQ.toOther lam) (pairsRest_right μr g₂)).symm
        (embedIso hQ.toOther (μr + g₂) (redValue_restColour 0 lam)
          (redUnit hQ.toOther _ (μr + g₂) *
            ((embedIso hQ.toOther (μr + g₂) (redValue_restRow (lam := lam) rfl)).symm
                (Canon.KLR.weightCast (extParams hQ.toOther lam) (pairsRest_right μr g₂) z) *
              boxColumn (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) g₂
                (rfl : Finsupp.toMultiset μr = _) hQ
                (restArrangement (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) tr f)) *
            redUnit hQ.toOther _ (μr + g₂))) =
      (Canon.KLR.weightCast (extParams hQ.toOther lam) (pairsRest_right μr g₂)).symm
          (embedIso hQ.toOther (μr + g₂) (redValue_restColour 0 lam)
            (redUnit hQ.toOther _ (μr + g₂))) * z *
        Canon.KLR.juxtapose (extParams hQ.toOther lam) _ _
          (frontPairUnit lam g₂ (pairPlace m) τ hQ hτb hτb' ⊗ₜ Canon.KLR.e _ f.rightSeq) := by
  rw [mul_assoc (redUnit _ _ _), mul_assoc ((AlgEquiv.symm _) _), boxColumn,
    boxJoin_redUnit_mul_redUnit (j := (0 : Fin (m + 1))) rfl, map_mul, map_mul,
    map_mul, map_mul, mul_assoc]
  refine congrArg (_ * ·) (congrArg₂ (· * ·) ?_ ?_)
  · rw [AlgEquiv.symm_apply_eq]
    exact AlgEquiv.apply_symm_apply _ _
  rw [AlgEquiv.symm_apply_eq]
  refine (embedIso_boxJoin_pair_e hQ.toOther (L := lam ∘ gapSkip (0 : Fin (m + 2 + 1))) rfl rfl
    (pairsRest_right μr g₂) _ _ f.rightSeq (val_rightSeq_restArrangement _ tr f)).trans ?_
  rw [frontPairUnit, ← embedIso_redUnit_congr hQ.toOther (redValue_restPair (lam := lam)
    (j := pairPlace m) (rfl : lam ∘ gapSkip (0 : Fin (m + 2 + 1)) = _) rfl)
      (redValue_frontPair hτb hτb')]

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] in
/-- The units above a column at a shuffle pass into the box of the cup. -/
theorem leftColours_units_mul_column
    (a : Canon.KLR.KLRAlgebra (extParams hQ.toOther lam)
      (embedContent (boxColour (0 : Fin (m + 2 + 1))) g 2)) :
    leftColours hQ.toOther μr g (redValue_frontRest (lam := lam) hτr)
        (boxJoin 0 ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) hQ.toOther μr g
          (redUnit hQ.toOther _ g ⊗ₜ redUnit hQ.toOther _ μr)) *
      leftColours hQ.toOther μr g (redValue_frontRest hτr)
        (redUnit hQ.toOther _ (μr + g) *
          (leftColours hQ.toOther μr g (redValue_frontRest hτr)).symm
            (Canon.KLR.juxtapose (extParams hQ.toOther lam) _ _
                ((a * Canon.KLR.e _ f.leftSeq) ⊗ₜ Canon.KLR.e _ f.rightSeq) *
              (Canon.KLR.crossingWord (extParams hQ.toOther lam) _
                  (Canon.KLR.shuffleLetters 0 f.1) *
                Canon.KLR.e _ (pairColumnSeq tr))) *
          redUnit hQ.toOther _ (μr + g)) =
      Canon.KLR.juxtapose (extParams hQ.toOther lam) _ _
          ((embedIso hQ.toOther g
              (redValue_boxColour_zero (redValue_frontRest (lam := lam) hτr))
              (redUnit hQ.toOther _ g) * a * Canon.KLR.e _ f.leftSeq) ⊗ₜ
            Canon.KLR.e _ f.rightSeq) *
        (Canon.KLR.crossingWord (extParams hQ.toOther lam) _ (Canon.KLR.shuffleLetters 0 f.1) *
          Canon.KLR.e _ (pairColumnSeq tr)) := by
  have htail : tailColours hQ.toOther lam μr _ (redValue_tailColour (redValue_frontRest hτr))
        (redUnit hQ.toOther (((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) ∘
          gapSkip (0 : Fin (m + 1))) μr) *
      Canon.KLR.e _ f.rightSeq = Canon.KLR.e _ f.rightSeq := by
    rw [← tailColours_e hQ.toOther _ (redValue_tailColour (redValue_frontRest hτr)) _ f.rightSeq
      (val_rightSeq_restArrangement ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) tr f), ← map_mul,
      redUnit_mul_toSeq]
  have hend : Canon.KLR.e (extParams hQ.toOther lam) (pairColumnSeq tr) *
      leftColours hQ.toOther μr g (redValue_frontRest hτr) (redUnit hQ.toOther _ (μr + g)) =
        Canon.KLR.e _ (pairColumnSeq tr) := by
    rw [← leftColours_e hQ.toOther (redValue_frontRest (lam := lam) hτr) tr, ← map_mul,
      toSeq_mul_redUnit]
  rw [← map_mul, ← mul_assoc, ← mul_assoc,
    (redUnit_boxJoin_redUnit (j := (0 : Fin (m + 1))) rfl).2, map_mul, map_mul,
    AlgEquiv.apply_symm_apply, leftColours_boxJoin, ← mul_assoc, ← map_mul,
    Algebra.TensorProduct.tmul_mul_tmul, htail, mul_assoc, mul_assoc, hend, mul_assoc
      (embedIso hQ.toOther g _ _)]

omit [Fintype I] in
/-- The units beside the cup do not change the right part. -/
theorem rightPairValue_units_mul (t : StendhalTriple
      (((lam ∘ ⇑τ⁻¹) ∘ gapSkip (pairPlace m)) ∘ gapSkip (0 : Fin (m + 1)))
      (Finsupp.toMultiset μr))
    (s : Canon.KLR.Seq (pairsRest m μr))
    (hs : s.1 = ((embedSeq (restColour (0 : Fin (m + 1))) μr (t.toTriple rfl)).1).map
      (strandColour I (restColour (0 : Fin (m + 2 + 1)))))
    (z : Canon.KLR.KLRAlgebra (extParams hQ.toOther lam)
      (embedContent (boxColour (pairPlace m)) g₂ 2 + pairsRest m μr)) :
    rightPairValue C Q w (L := (lam ∘ ⇑τ⁻¹) ∘ gapSkip (pairPlace m)) hQ rfl hg₂
        (restRow_eq hτb hτb' hτr) (pairsRest_right μr g₂) t
        ((Canon.KLR.weightCast (extParams hQ.toOther lam) (pairsRest_right μr g₂)).symm
          (embedIso hQ.toOther (μr + g₂) (redValue_restColour 0 lam)
            (redUnit hQ.toOther _ (μr + g₂))) * z) =
      rightPairValue C Q w (L := (lam ∘ ⇑τ⁻¹) ∘ gapSkip (pairPlace m)) hQ rfl hg₂
        (restRow_eq hτb hτb' hτr) (pairsRest_right μr g₂) t z := by
  rw [← sub_eq_zero, ← map_sub]
  refine (rightPairValue_eq_zero_iff (L := (lam ∘ ⇑τ⁻¹) ∘ gapSkip (pairPlace m)) hQ rfl hg₂
    (restRow_eq hτb hτb' hτr) rfl (pairsRest_right μr g₂) _ s hs _).2 ⟨0, zero_mem _, ?_⟩
  rw [map_zero, LinearMap.comp_apply, LinearMap.mulLeft_apply, AlgEquiv.toLinearMap_apply,
    map_mul, map_sub, map_mul, AlgEquiv.apply_symm_apply, sub_mul, mul_sub]
  simp only [← mul_assoc]
  rw [← map_mul, (Canon.Stendhal.isIdempotentElem_redUnit _ _ _).eq, sub_self]

omit [Fintype I] in
/-- The units of the box do not change what is left of it. -/
theorem leftClass_units_mul
    (hg : Finsupp.toMultiset g = capContent C w lam (0 : Fin (m + 2 + 1))) [NeZero D]
    (a : Canon.KLR.KLRAlgebra (extParams hQ.toOther lam)
      (embedContent (boxColour (0 : Fin (m + 2 + 1))) g 2)) :
    ((cupBoxKilled C Q D w hg hQ).mkQ ∘ₗ LinearMap.mulRight k
        (Canon.KLR.e _ f.leftSeq)).rangeRestrict
        (embedIso hQ.toOther g (redValue_boxColour_zero (redValue_frontRest (lam := lam) hτr))
          (redUnit hQ.toOther _ g) * a) =
      ((cupBoxKilled C Q D w hg hQ).mkQ ∘ₗ LinearMap.mulRight k
        (Canon.KLR.e _ f.leftSeq)).rangeRestrict a := by
  refine Subtype.ext (Eq.symm ((Submodule.Quotient.eq _).2 ?_))
  show a * Canon.KLR.e _ f.leftSeq - _ * a * Canon.KLR.e _ f.leftSeq ∈ _
  rw [embedIso_redUnit_congr hQ.toOther _ (redValue_boxColour (0 : Fin (m + 2 + 1)) lam)]
  have h := mul_mem_map_boxKilledColours (D := D) hg hQ _ (one_sub_mem_cupBoxKilled (D := D) hQ hg)
    (a * Canon.KLR.e (extParams hQ.toOther lam) f.leftSeq)
  rwa [sub_mul, one_mul, ← mul_assoc] at h

variable [NeZero D] (hbox : τ 0 < τ 1)
  (hrest : StrictMono fun c => τ (gapSkip (0 : Fin (m + 2 + 1)) c))
  (hν₂ : Finsupp.toMultiset (μr + g₂) = Finsupp.toMultiset μr +
    capContent C w (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1)))
  (hν' : Finsupp.toMultiset (μr + g) = Finsupp.toMultiset μr +
    capContent C w ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1)))
  (hN : Finsupp.toMultiset μr +
        capContent C w ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1)) +
      capContent C w (lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)) =
    Finsupp.toMultiset μr + capContent C w (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1)) +
      capContent C w lam (0 : Fin (m + 2 + 1)))
  (φ : Block C Q w ((lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)).castSucc)
      ((lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)).succ) →ₙ+*
    TensorProductAlgebra Q (lam ∘ ⇑τ⁻¹) (Finsupp.toMultiset μr +
      capContent C w (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1)) +
        capContent C w lam (0 : Fin (m + 2 + 1))))
  (hφ : ∀ b, φ b = (hN ▸ placedBox C Q w (lam ∘ ⇑τ⁻¹)
      ((tripleEquiv (lam := (lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) hν').symm tr) b :
    TensorProductAlgebra Q (lam ∘ ⇑τ⁻¹) (Finsupp.toMultiset μr +
      capContent C w (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1)) +
        capContent C w lam (0 : Fin (m + 2 + 1)))))

include hg₂ hτb hτb' hτr in
/-- A diagram beside the cup and one below, past the exchange of the units. -/
theorem op_restBelow_smul_topValue_smul_exchange
    {b₂ : RedAlgebra hQ.toOther (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) (μr + g₂)}
    {Z : Canon.KLR.KLRAlgebra (extParams hQ.toOther lam)
      (embedContent (boxColour (pairPlace m)) g₂ 2 + pairsRest m μr)}
    (hZ : (Canon.KLR.weightCast (extParams hQ.toOther lam) (pairsRest_right μr g₂)).symm
        (embedIso hQ.toOther (μr + g₂) (redValue_restColour 0 lam)
          (redUnit hQ.toOther _ (μr + g₂) * b₂ * redUnit hQ.toOther _ (μr + g₂))) = Z)
    {b : RedAlgebra hQ.toOther ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) (μr + g)}
    {r₀ X : Canon.KLR.KLRAlgebra (extParams hQ.toOther lam)
      (embedContent (boxColour (0 : Fin (m + 2 + 1))) g 2 + pairsRest m μr)}
    (hX : r₀ * leftColours hQ.toOther μr g (redValue_frontRest (lam := lam) hτr)
      (redUnit hQ.toOther _ (μr + g) * b * redUnit hQ.toOther _ (μr + g)) = X) :
    op (hN ▸ restBelow C Q w (lam ∘ ⇑τ⁻¹) hν' hg₂ hQ b :
          TensorProductAlgebra Q (lam ∘ ⇑τ⁻¹) (Finsupp.toMultiset μr +
            capContent C w (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1)) +
              capContent C w lam (0 : Fin (m + 2 + 1)))) •
          topValue Q lam hν₂ hQ b₂ •
            frontPairClass (D := D) (τ := τ) hν₂ hg hQ (pairsRest_right μr g₂)
              (exchangeTail (extParams hQ.toOther lam) _ _ _ r₀ *
                frontLift (extParams hQ.toOther lam) _ _ _
                  (frontPairUnit lam g₂ (pairPlace m) τ hQ hτb hτb')) =
      frontPairClass (D := D) (τ := τ) hν₂ hg hQ (pairsRest_right μr g₂)
        (Canon.KLR.juxtapose (extParams hQ.toOther lam) _ _ (1 ⊗ₜ Z) *
            exchangeTail (extParams hQ.toOther lam) _ _ _ X *
          frontLift (extParams hQ.toOther lam) _ _ _
            (frontPairUnit lam g₂ (pairPlace m) τ hQ hτb hτb')) := by
  rw [← frontPairClass_rest_mul, hZ]
  refine (op_restBelow_smul_frontPairClass hν₂ hg hQ hg₂ (pairsRest_right μr g₂) hτb hτb' hτr hN
    hν' (pairsRest_left μr g).symm b _).trans (congrArg _ ?_)
  rw [mul_assoc]
  refine Eq.trans (congrArg (Canon.KLR.juxtapose (extParams hQ.toOther lam) _ _ (1 ⊗ₜ Z) * ·) ?_)
    (mul_assoc _ _ _).symm
  exact (exchangeTail_mul_frontLift_mul_juxtapose _ _ (frontPairUnit_mul_self hQ hτb hτb')).trans
    (congrArg₂ HMul.hMul (congrArg _ hX) rfl)

include hbox hrest hφ in
/-- **A column with a diagram below the cup is, past the exchange, their tensor in the part at the
arrangement and the shuffle.** -/
theorem exists_exchange_generators
    (hmod : HasCapModules C Q D w lam 0 (Finsupp.toMultiset μr +
      capContent C w (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1))))
    (Φ : (∀ f, PairRightPart C Q w lam τ tr f ⊗[k]
        leftQuotient (extParams hQ.toOther lam) (cupBoxKilled C Q D w hg hQ) f) ≃ₗ[
          (Block C Q w ((lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)).castSucc)
            ((lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)).succ))ᵐᵒᵖ]
        restrictedPart (NonUnitalRingHom.op φ) (crossedCup C Q D w lam (Finsupp.toMultiset μr +
          capContent C w (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1))) τ).carrier)
    (hΦ : ∀ c, Φ (fun f => TensorProduct.comm k _ _ (TensorProduct.map
          ((cupBoxKilled C Q D w hg hQ).mkQ ∘ₗ LinearMap.mulRight k
            (Canon.KLR.e _ f.leftSeq)).rangeRestrict
          (rightPairValue C Q w (L := (lam ∘ ⇑τ⁻¹) ∘ gapSkip (pairPlace m)) hQ rfl
            hg₂ (restRow_eq hτb hτb' hτr) (pairsRest_right μr g₂)
            (restArrangement ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (pairPlace m)) tr f)) (c f))) =
        crossedPartClass (D := D) (lam := lam) (τ := τ) hQ hν₂ hg φ
          (rotatedSum (pairColumnSeq tr) c * frontLift (extParams hQ.toOther lam) _ _ _
            (frontPairUnit lam g₂ (pairPlace m) τ hQ hτb hτb')))
    (a : Canon.KLR.KLRAlgebra (extParams hQ.toOther lam)
      (embedContent (boxColour (0 : Fin (m + 2 + 1))) g 2))
    (z : Canon.KLR.KLRAlgebra (extParams hQ.toOther lam)
      (embedContent (boxColour (pairPlace m)) g₂ 2 + pairsRest m μr)) :
    ∃ b b₂, exchangeColumn D hQ hgL hτr tr f a =
        TensorProductAlgebra.flip Q _ (topValue Q (lam ∘ ⇑τ⁻¹) hν' hQ b) •
          capFrontClass C Q D w ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1)))
            (Finsupp.toMultiset μr) 1 ∧
      exchangeEnding hQ hgL₂ tr f z = topValue Q lam hν₂ hQ b₂ ∧
      op (hN ▸ restBelow C Q w (lam ∘ ⇑τ⁻¹) hν' hg₂ hQ b :
          TensorProductAlgebra Q (lam ∘ ⇑τ⁻¹) (Finsupp.toMultiset μr +
            capContent C w (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1)) +
              capContent C w lam (0 : Fin (m + 2 + 1)))) •
          topValue Q lam hν₂ hQ b₂ •
            frontPairClass (D := D) (τ := τ) hν₂ hg hQ (pairsRest_right μr g₂)
              (exchangeTail (extParams hQ.toOther lam) _ _ _
                  (leftColours hQ.toOther μr g (redValue_frontRest hτr)
                    (boxJoin 0 ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) hQ.toOther μr g
                      (redUnit hQ.toOther _ g ⊗ₜ redUnit hQ.toOther _ μr))) *
                frontLift (extParams hQ.toOther lam) _ _ _
                  (frontPairUnit lam g₂ (pairPlace m) τ hQ hτb hτb')) =
        (Φ (Pi.single f (rightPairValue C Q w (L := (lam ∘ ⇑τ⁻¹) ∘ gapSkip (pairPlace m)) hQ rfl
              hg₂ (restRow_eq hτb hτb' hτr) (pairsRest_right μr g₂)
              (restArrangement ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (pairPlace m)) tr f) z ⊗ₜ
            ((cupBoxKilled C Q D w hg hQ).mkQ ∘ₗ LinearMap.mulRight k
              (Canon.KLR.e _ f.leftSeq)).rangeRestrict a))).1 := by
  refine ⟨(leftColours hQ.toOther μr g (redValue_frontRest (lam := lam) hτr)).symm
      (Canon.KLR.juxtapose (extParams hQ.toOther lam) _ _
          ((a * Canon.KLR.e _ f.leftSeq) ⊗ₜ Canon.KLR.e _ f.rightSeq) *
        (Canon.KLR.crossingWord (extParams hQ.toOther lam) _ (Canon.KLR.shuffleLetters 0 f.1) *
          Canon.KLR.e _ (pairColumnSeq tr))),
    (embedIso hQ.toOther (μr + g₂) (redValue_restRow (lam := lam) rfl)).symm
        (Canon.KLR.weightCast (extParams hQ.toOther lam) (pairsRest_right μr g₂) z) *
      boxColumn (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) g₂ (rfl : Finsupp.toMultiset μr = _) hQ
        (restArrangement (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) tr f), ?_, rfl, ?_⟩
  · refine Eq.trans ?_ (smul_capFrontClass _ _).symm
    rw [one_mul, TensorProductAlgebra.flip_flip]
    rfl
  have huu : frontPairUnit lam g₂ (pairPlace m) τ hQ hτb hτb' *
      frontPairUnit lam g₂ (pairPlace m) τ hQ hτb hτb' =
        frontPairUnit lam g₂ (pairPlace m) τ hQ hτb hτb' := frontPairUnit_mul_self hQ hτb hτb'
  refine (op_restBelow_smul_topValue_smul_exchange (D := D) hQ hg hg₂ hτb hτb' hτr hν₂ hν' hN
    (weightCast_symm_ending hQ hτb hτb' tr f z) (leftColours_units_mul_column hQ hτr tr f a)).trans
    ?_
  refine
      ((frontPairClass_juxtapose_mul_exchangeTail hQ hν₂ hg hg₂ hν' hτb hτb' hτr hbox hrest
        hmod hN tr φ hφ f
        (embedIso hQ.toOther g (redValue_boxColour_zero (redValue_frontRest (lam := lam) hτr))
          (redUnit hQ.toOther _ g) * a)
        ((Canon.KLR.weightCast (extParams hQ.toOther lam) (pairsRest_right μr g₂)).symm
          (embedIso hQ.toOther (μr + g₂) (redValue_restColour 0 lam)
            (redUnit hQ.toOther _ (μr + g₂))) * z)
        (frontPairUnit lam g₂ (pairPlace m) τ hQ hτb hτb') (by rw [huu, huu])).trans ?_)
  have h1 : frontPairValue C Q w lam (pairPlace m) τ hQ hg₂ hτb hτb'
      (frontPairUnit lam g₂ (pairPlace m) τ hQ hτb hτb') = 1 := by
    show (TensorProductAlgebra.otherEquiv hQ _ hg₂).symm (Canon.TensorProductAlgebra.ofStendhal
      _ _ _ (cornerValue _ _ _ ((embedIso hQ.toOther g₂ _).symm _))) = _
    rw [frontPairUnit, AlgEquiv.symm_apply_apply, cornerValue_redUnit, map_one, map_one]
  refine (congrArg Subtype.val ((congrArg (fun b => op b • _) h1).trans
    ((one_smul _ _).trans (hΦ _).symm))).trans ?_
  exact congrArg (fun y => (Φ y).1) ((comm_map_single _ _ f _ _).trans (congrArg (Pi.single f)
    (congrArg₂ (· ⊗ₜ[k] ·)
      (rightPairValue_units_mul hQ hg₂ hτb hτb' hτr _ _ (val_rightSeq_restArrangement _ tr f) z)
      (leftClass_units_mul hQ hτr tr f hg a))))

end FloerLinks.Webster.CupFirst

end
