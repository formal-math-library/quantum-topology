import Canon.FoamCategories.Webster.Proofs.CupMiddle.Sides

/-!
# Two frames of one box

When the two ends of a cup have the same labels and the same colours in two orders, the box kills
the same and has the same arrangements between its red ends in both. If a red strand follows the
box in one frame and precedes it in the other, its word takes the arrangements between the red
ends of the second frame to those of the first.

## Main statements

* `FloerLinks.Webster.CupMiddle.map_weightCast_pairKilled_eq`: what is killed in both frames.
* `FloerLinks.Webster.CupMiddle.val_capIdem_mul_slideWord`: the word between the frames.
-/

noncomputable section

attribute [local instance] IsIdempotentElem.Corner.instModule
  IsIdempotentElem.Corner.instAlgebra

universe u v

namespace FloerLinks.Webster.RedKLR

open Canon.Stendhal (RedAlgebra extParams redValue redContent)

variable {I : Type u} {k : Type v} [Field k] {D : Canon.CartanDatum I}
  {P : Canon.KLRParameters D k} {n m : ℕ} {lam : Fin n → I → ℕ} {Lam : Fin m → I → ℕ}
  {μ : I →₀ ℕ} {f f' : ℕ ↪ ℕ} {β : I ⊕ ℕ →₀ ℕ}

/-- Embeddings that agree on the labels of a row agree. -/
theorem weightCast_embedIso_congr (hf : ∀ c, redValue lam c = redValue Lam (f c))
    (hf' : ∀ c, redValue lam c = redValue Lam (f' c)) (hcol : ∀ c < n, f c = f' c)
    (h : embedContent f μ n = β) (h' : embedContent f' μ n = β) (r : RedAlgebra P lam μ) :
    Canon.KLR.weightCast (extParams P Lam) h (embedIso P μ hf r) =
      Canon.KLR.weightCast (extParams P Lam) h' (embedIso P μ hf' r) := by
  refine DFunLike.congr_fun (Canon.KLR.algHom_ext
    (f := (Canon.KLR.weightCast (extParams P Lam) h).toAlgHom.comp (embedIso P μ hf).toAlgHom)
    (g := (Canon.KLR.weightCast (extParams P Lam) h').toAlgHom.comp (embedIso P μ hf').toAlgHom)
    (fun s => ?_) (fun a => ?_) fun a => ?_) r
  · simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, embedIso_e, Canon.KLR.weightCast_e]
    refine congrArg _ (Canon.KLR.Seq.ext (List.map_congr_left fun c hc => ?_))
    rcases c with i | c
    · rfl
    · exact congrArg Sum.inr (hcol c ((CupFirst.mem_inr_iff s c).1 hc))
  · simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, embedIso_x, Canon.KLR.weightCast_x]
  · simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, embedIso_tau, Canon.KLR.weightCast_tau]

end FloerLinks.Webster.RedKLR

namespace FloerLinks.Webster.CupMiddle

open FoamCat.Webster KLR KLR.CupCap QuantumGroup
open Canon.Stendhal (extParams redContent RedAlgebra redValue)
open FloerLinks.Webster.Stendhal (boxLabels)
open Canon.KLR (weightCast juxtapose)
open FloerLinks.Webster.RedKLR FloerLinks.Webster.RedStrip
open scoped TensorProduct

variable {I : Type u} {l : ℕ} {lam lam' lam'' : Fin (l + 2) → I → ℕ}
  {π π' : Equiv.Perm (Fin (l + 2))} {j j' : Fin (l + 1)} {ν ν' : Multiset I} {g N : I →₀ ℕ}

section Placed

variable {k : Type v} [Field k] {D : Canon.CartanDatum I} {P : Canon.KLRParameters D k}
  {c : Multiset I} (x : CapPlace lam' j ν) (hg : Finsupp.toMultiset g = c)
  (hN : Finsupp.toMultiset N = ν + c) {β : I ⊕ ℕ →₀ ℕ}
  (hβ : embedContent (pairColour π j) g 2 = β) {rc : Fin (l + 2)}

/-- A placed diagram with the strand on the right, in the three parts of the slide. -/
theorem placedBox_eq_slideMap_right {ν₃ : I ⊕ ℕ →₀ ℕ}
    (hc : gapRight π x = Finsupp.single (Sum.inr (rc : ℕ)) 1 + ν₃)
    (hsplit : gapLeft π x + ((β + Finsupp.single (Sum.inr (rc : ℕ)) 1) + ν₃) =
      redContent N (l + 2))
    {S₃ : Canon.KLR.Seq ν₃} (hR : (rightColours π x).1 = Sum.inr (rc : ℕ) :: S₃.1)
    (a : Canon.KLR.KLRAlgebra (extParams P lam) (embedContent (pairColour π j) g 2)) :
    placedBox P lam π x hg hN a = slideMap P lam rc hsplit (juxtapose (extParams P lam) _ _
      (Canon.KLR.e _ (leftColours π x) ⊗ₜ juxtapose (extParams P lam) _ _
        (juxtapose (extParams P lam) β _ (weightCast (extParams P lam) hβ a ⊗ₜ 1) ⊗ₜ
          Canon.KLR.e _ S₃))) := by
  classical
  rw [placedBox_apply, gapMap_eq_slideMap x hg hN hsplit (split_gap_right x hβ hc)]
  generalize rightColours π x = R at hR ⊢
  generalize leftColours π x = S
  generalize (split_gap_right x hβ hc) = he
  generalize gapRight π x = ν' at R hR hc he ⊢
  subst hc
  subst hβ
  obtain rfl : R = (Canon.KLR.Seq.const (Sum.inr (rc : ℕ)) 1).append S₃ :=
    Canon.KLR.Seq.ext (by
      rw [hR, Canon.KLR.Seq.append_val, Canon.KLR.Seq.const_val]
      rfl)
  simp only [juxtapose_juxtapose_right, Canon.KLR.weightCast_rfl,
    ← Canon.KLR.juxtapose_e (extParams P lam) _ _ _ S₃, Canon.KLR.e_const]

/-- A placed diagram with the strand on the left, in the three parts of the slide. -/
theorem placedBox_eq_slideMap_left {ν₁ : I ⊕ ℕ →₀ ℕ}
    (hc : gapLeft π x = ν₁ + Finsupp.single (Sum.inr (rc : ℕ)) 1)
    (hsplit : ν₁ + ((β + Finsupp.single (Sum.inr (rc : ℕ)) 1) + gapRight π x) =
      redContent N (l + 2))
    {S₁ : Canon.KLR.Seq ν₁} (hL : (leftColours π x).1 = S₁.1 ++ [Sum.inr (rc : ℕ)])
    (a : Canon.KLR.KLRAlgebra (extParams P lam) (embedContent (pairColour π j) g 2)) :
    placedBox P lam π x hg hN a = slideMap P lam rc hsplit (juxtapose (extParams P lam) _ _
      (Canon.KLR.e _ S₁ ⊗ₜ juxtapose (extParams P lam) _ _
        (besideStrand _ (weightCast (extParams P lam) hβ a) ⊗ₜ
          Canon.KLR.e _ (rightColours π x)))) := by
  classical
  rw [placedBox_apply, gapMap_eq_slideMap x hg hN hsplit (split_gap_left x hβ hc)]
  generalize leftColours π x = S at hL ⊢
  generalize rightColours π x = R
  generalize (split_gap_left x hβ hc) = he
  generalize gapLeft π x = ν' at S hL hc he ⊢
  subst hc
  subst hβ
  obtain rfl : S = S₁.append (Canon.KLR.Seq.const (Sum.inr (rc : ℕ)) 1) :=
    Canon.KLR.Seq.ext (by
      rw [hL, Canon.KLR.Seq.append_val, Canon.KLR.Seq.const_val]
      rfl)
  simp only [juxtapose_besideStrand, Canon.KLR.weightCast_rfl,
    ← Canon.KLR.juxtapose_e (extParams P lam) _ _ S₁, Canon.KLR.e_const]

end Placed

variable [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} [Fact (IsParameterPolynomials C Q)] {D : ℕ} {w : List I}
  (hg : Finsupp.toMultiset g = capContent C w lam' j)
  (hg' : Finsupp.toMultiset g = capContent C w lam'' j')
  (hQ : IsParameterPolynomials C Q) (h : lam' = lam ∘ ⇑π⁻¹) (h' : lam'' = lam ∘ ⇑π'⁻¹)
  {β : I ⊕ ℕ →₀ ℕ} (hβ : embedContent (pairColour π j) g 2 = β)
  (hβ' : embedContent (pairColour π' j') g 2 = β)

omit [Fintype I] [DecidableEq I] in
/-- What is killed depends on the labels and the colours of the two ends only. -/
theorem pairKilled_eq_of_ends {a b : I → ℕ} (ha : lam' j.castSucc = a) (hb : lam' j.succ = b)
    (hg₀ : Finsupp.toMultiset g = capContent C w ![a, b] (0 : Fin (0 + 1)))
    (hf : ∀ c, redValue (boxLabels ![a, b] (0 : Fin (0 + 1))) c =
      redValue lam (pairColour π j c)) :
    pairKilled C Q D w lam π hg hQ h =
      (CupFirst.boxKilledColours hQ.toOther ![a, b] (0 : Fin (0 + 1)) g
        (CupFirst.boxSubmodule C Q D w ![a, b] hg₀ hQ)).map
          (embedIso hQ.toOther g hf).toLinearMap := by
  subst ha
  subst hb
  rfl

omit [Fintype I] [DecidableEq I] [Fact (IsParameterPolynomials C Q)] in
/-- The middle arrangements depend on the labels and the colours of the two ends only. -/
theorem pairEquiv_middleUnit_of_ends {a b : I → ℕ} (ha : lam' j.castSucc = a)
    (hb : lam' j.succ = b)
    (hg₀ : Finsupp.toMultiset g = capContent C w ![a, b] (0 : Fin (0 + 1)))
    (hf : ∀ c, redValue (boxLabels ![a, b] (0 : Fin (0 + 1))) c =
      redValue lam (pairColour π j c)) :
    pairEquiv π g hQ.toOther h (middleUnit C Q w lam' j hg hQ) =
      embedIso hQ.toOther g hf (middleUnit C Q w ![a, b] (0 : Fin (0 + 1)) hg₀ hQ) := by
  subst ha
  subst hb
  rfl

omit [Fintype I] [DecidableEq I] in
/-- **Two frames with the same ends kill the same.** -/
theorem map_weightCast_pairKilled_eq (hb : boxLabels lam' j = boxLabels lam'' j')
    (hcol : ∀ c < 2, pairColour π j c = pairColour π' j' c) :
    (pairKilled C Q D w lam π hg hQ h).map
        (weightCast (extParams hQ.toOther lam) hβ).toLinearMap =
      (pairKilled C Q D w lam π' hg' hQ h').map
        (weightCast (extParams hQ.toOther lam) hβ').toLinearMap := by
  have hv : ∀ c, redValue (boxLabels lam' j) c = redValue (boxLabels lam'' j') c := fun c => by
    rw [hb]
  rw [pairKilled_eq_of_ends hg hQ h (a := lam' j.castSucc) (b := lam' j.succ) rfl rfl hg
      (redValue_pairColour π h),
    pairKilled_eq_of_ends hg' hQ h' (a := lam' j.castSucc) (b := lam' j.succ)
      (congrFun hb 0).symm (congrFun hb 1).symm hg
      (fun c => (hv c).trans (redValue_pairColour π' h' c)),
    ← Submodule.map_comp, ← Submodule.map_comp]
  exact congrArg (Submodule.map · _) (LinearMap.ext fun r =>
    weightCast_embedIso_congr (redValue_pairColour π h)
      (fun c => (hv c).trans (redValue_pairColour π' h' c)) hcol hβ hβ' r)

omit [Fintype I] [DecidableEq I] [Fact (IsParameterPolynomials C Q)] in
/-- **Two frames with the same ends have the same middle arrangements.** -/
theorem weightCast_pairEquiv_middleUnit_eq (hb : boxLabels lam' j = boxLabels lam'' j')
    (hcol : ∀ c < 2, pairColour π j c = pairColour π' j' c) :
    weightCast (extParams hQ.toOther lam) hβ
        (pairEquiv π g hQ.toOther h (middleUnit C Q w lam' j hg hQ)) =
      weightCast (extParams hQ.toOther lam) hβ'
        (pairEquiv π' g hQ.toOther h' (middleUnit C Q w lam'' j' hg' hQ)) := by
  have hv : ∀ c, redValue (boxLabels lam' j) c = redValue (boxLabels lam'' j') c := fun c => by
    rw [hb]
  rw [pairEquiv_middleUnit_of_ends hg hQ h (a := lam' j.castSucc) (b := lam' j.succ) rfl rfl hg
      (redValue_pairColour π h),
    pairEquiv_middleUnit_of_ends hg' hQ h' (a := lam' j.castSucc) (b := lam' j.succ)
      (congrFun hb 0).symm (congrFun hb 1).symm hg
      (fun c => (hv c).trans (redValue_pairColour π' h' c))]
  exact weightCast_embedIso_congr _ _ hcol hβ hβ' _

variable (hN : Finsupp.toMultiset N = ν + capContent C w lam' j)
  (hN' : Finsupp.toMultiset N = ν' + capContent C w lam'' j')

omit [Fintype I] [DecidableEq I] [Fact (IsParameterPolynomials C Q)] in
include hg hg' hβ hβ' in
/-- **The word of the strand joins the middle arrangements of the two frames.** -/
theorem val_capIdem_mul_slideWord (hb : boxLabels lam' j = boxLabels lam'' j')
    (hcol : ∀ c < 2, pairColour π j c = pairColour π' j' c) (x : CapPlace lam' j ν)
    (x' : CapPlace lam'' j' ν') {rc : Fin (l + 2)}
    (hc : gapRight π x = Finsupp.single (Sum.inr (rc : ℕ)) 1 + gapRight π' x')
    (hc' : gapLeft π' x' = gapLeft π x + Finsupp.single (Sum.inr (rc : ℕ)) 1)
    (hsplit : gapLeft π x + ((β + Finsupp.single (Sum.inr (rc : ℕ)) 1) + gapRight π' x') =
      redContent N (l + 2))
    (hR : (rightColours π x).1 = Sum.inr (rc : ℕ) :: (rightColours π' x').1)
    (hL : (leftColours π' x').1 = (leftColours π x).1 ++ [Sum.inr (rc : ℕ)]) :
    (algebraValue hQ lam hN π h (capIdem C Q w x)).val * slideWord hQ.toOther lam rc hsplit =
      slideWord hQ.toOther lam rc hsplit *
        (algebraValue hQ lam hN' π' h' (capIdem C Q w x')).val := by
  rw [val_algebraValue_capIdem hg hN hQ h x, val_algebraValue_capIdem hg' hN' hQ h' x',
    placedBox_eq_slideMap_right x hg hN hβ hc hsplit hR,
    placedBox_eq_slideMap_left x' hg' hN' hβ' hc' hsplit hL,
    weightCast_pairEquiv_middleUnit_eq hg hg' hQ h h' hβ hβ' hb hcol]
  generalize weightCast (extParams hQ.toOther lam) hβ'
    (pairEquiv π' g hQ.toOther h' (middleUnit C Q w lam'' j' hg' hQ)) = u
  simp only [slideWord, inMiddle, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
    juxtapose_mul_passWord (apply_eq_zero_of_content rc hsplit)]

end FloerLinks.Webster.CupMiddle

end
