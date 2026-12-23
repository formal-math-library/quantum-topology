import Canon.FoamCategories.Webster.Proofs.CapModules
import Canon.FoamCategories.Webster.Proofs.CupFirst.BehindMod
import Canon.FoamCategories.Webster.Proofs.CupFirst.BesideCast
import Canon.FoamCategories.Webster.Proofs.CupFirst.BesideProjective
import Canon.FoamCategories.Webster.Proofs.CupFirst.CutBoxLead
import Canon.FoamCategories.Webster.Proofs.UpperResolutions
import Canon.Lemmas.FloerLinks.Webster.Moves.SlideZigzag
import Canon.Lemmas.FloerLinks.Webster.Moves.ZigzagComposite

/-!
# The zigzag at the left end of a row is straight

A cup of the first two red strands is its box with strands beside it, and below that box a cap of
the second and third is the module of the box behind the first strand with strands beside it.
Every element above is a diagram beside both boxes, and the box behind leaves one line on a cut
resolution of the box in front.  So the two derived tensor products compose to a shift.

## Main results

* `FloerLinks.Webster.hasStraightZigzags`.
-/

noncomputable section

universe u v

open CategoryTheory

namespace FloerLinks.Webster

namespace CupFirst

open FoamCat.Webster KLR KLR.CupCap QuantumGroup MulOpposite
open RightGradedModuleCat.GradedBimodule (tensorDeg)
open scoped Classical

attribute [local instance high] instBEqOfDecidableEq
attribute [local instance] tensorRightModule

variable {I : Type u} [Fintype I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} [Fact (IsParameterPolynomials C Q)] {D : ℕ} [NeZero D]
  {w : List I}

/-- The box of `b`, `c` behind the strand `a` leaves one line on a cut resolution of the box of
`a`, `b`, when each weight is the dual of the one before it. -/
theorem exists_behindResolution (hN : C.IsNormalized) (hC : C.IsFiniteType)
    (hw : C.IsLongestWord w) (hD : (D : ℤ) = C.index) {a b c : I → ℕ}
    (hb : b = dualWeight C w a) (hc : c = dualWeight C w b)
    (hcont : content C w b = content C w a) :
    ∃ R : RightCutResolution (asRightModule (boxModule C Q D w a b)) (twoRhoCheck C w a),
      IsTorAcyclic (TensorProductAlgebra Q ![a, b] (content C w a)) (R.term (twoRhoCheck C w a))
        (behindObj C Q D w a b c hcont).obj.carrier ∧
      R.IsExactBelow (behindObj C Q D w a b c hcont).obj.carrier ∧
      ∃ z₀ : BalancedTensorProduct (TensorProductAlgebra Q ![a, b] (content C w a))
          (R.term (twoRhoCheck C w a))
          (pointBimodule (behindObj C Q D w a b c hcont).obj).carrier,
        z₀ ∈ tensorDeg (pointBimodule (behindObj C Q D w a b c hcont).obj)
          (R.term (twoRhoCheck C w a)) ((D : ℤ) * twoRho C w a) ∧ z₀ ≠ 0 ∧
        ∀ y, y ∈ R.cycles (pointBimodule (behindObj C Q D w a b c hcont).obj).carrier
            (twoRhoCheck C w a) ↔ ∃ r : (ULift.{u} k)ᵐᵒᵖ, r • z₀ = y := by
  subst hb hc
  exact exists_boxBehindResolution C Q D w hN hC hw hD a

/-- **A zigzag through the box of a weight and its dual** with the box behind below it is a
shift. -/
theorem nonempty_zigzag_shift (hN : C.IsNormalized) (hC : C.IsFiniteType)
    (hw : C.IsLongestWord w) (hD : (D : ℤ) = C.index) {a b c : I → ℕ}
    (hb : b = dualWeight C w a) (hc : c = dualWeight C w b)
    (hcont : content C w b = content C w a) {n n' : ℕ} {ls : Fin n → I → ℕ}
    {ls' : Fin n' → I → ℕ} {ν ν' : Multiset I}
    {ι : Block C Q w a b →ₙₐ[k] TensorProductAlgebra Q ls' ν'}
    [Module.Projective (Block C Q w a b) (BesideStrip ι)]
    {X : RightGradedModuleCat.GradedBimodule (grading C Q D ls ν) (grading C Q D ls' ν') ℤ}
    {Y : RightGradedModuleCat.GradedBimodule (grading C Q D ls' ν') (grading C Q D ls ν) ℤ}
    (hX : BoxBeside ι (asRightModule (boxModule C Q D w a b)) X)
    (hY : CrossBeside ι (unitBox k (TensorProductAlgebra Q ls ν))
      (pointBimodule (boxBehind C Q D w a b c hcont)) Y)
    (hι : ∀ i, ∀ p ∈ grading C Q D ![a, b] (content C w a) i, ι p ∈ grading C Q D ls' ν' i)
    (hrest : ∀ x : TensorProductAlgebra Q ls ν, ∃ z, (∀ p, z * ι p = ι p * z) ∧
      (∀ m, x • hX.pr m = op z • hX.pr m) ∧ ∀ m, z • hY.κ m = op x • hY.κ m)
    {KX : ScaledDerivedCategory C Q D ls ν ⥤ ScaledDerivedCategory C Q D ls' ν'}
    {KY : ScaledDerivedCategory C Q D ls' ν' ⥤ ScaledDerivedCategory C Q D ls ν}
    (hKX : IsDerivedTensor X KX) (hKY : IsDerivedTensor Y KY) :
    Nonempty (KX ⋙ KY ≅ shift C Q D ls ν (-(D * twoRho C w a : ℤ)) (twoRhoCheck C w a)) := by
  obtain ⟨Q₀, hTor, hex, z₀, hdeg, hz₀, hcyc⟩ :=
    exists_behindResolution (Q := Q) hN hC hw hD hb hc hcont
  exact BoxBeside.nonempty_zigzag_comp_shift_iso hX hY hι hrest Q₀ hTor hex z₀ hz₀ _
    (by rw [neg_neg]; exact hdeg) hcyc (hasUpperResolutions_of_isFiniteType hC _ _)
    (hasUpperResolutions_of_isFiniteType hC _ _) hKX hKY

section Cut

variable {l : ℕ} {lamPlus : Fin (l + 2) → I → ℕ} {ν ν₁ : Multiset I} {μ g : I →₀ ℕ}
  (hν : Finsupp.toMultiset μ = ν)
  (hg : Finsupp.toMultiset g = capContent C w lamPlus (0 : Fin (l + 1)))
  (hQ : IsParameterPolynomials C Q) (h : ν + capContent C w lamPlus (0 : Fin (l + 1)) = ν₁)
  {ι₁ : Block C Q w (lamPlus (0 : Fin (l + 1)).castSucc) (lamPlus (0 : Fin (l + 1)).succ) →ₙₐ[k]
    TensorProductAlgebra Q lamPlus ν₁}
  {d : Canon.Stendhal.RedAlgebra hQ.toOther (lamPlus ∘ gapSkip (0 : Fin (l + 1))) μ}

variable (C Q w lamPlus d) in
/-- A diagram beside the box of a cup at the first place, cut by another and renamed below. -/
abbrev cutRest (b : Canon.Stendhal.RedAlgebra hQ.toOther
      (lamPlus ∘ gapSkip (0 : Fin (l + 1))) μ) : TensorProductAlgebra Q lamPlus ν₁ :=
  relabelEquiv Q rfl h (restBelow C Q w lamPlus hν hg hQ d *
    restBelow C Q w lamPlus hν hg hQ b * restBelow C Q w lamPlus hν hg hQ d)

include hν hg in
-- unfolding compares blocks whose contents agree only propositionally
set_option maxHeartbeats 400000 in
/-- The cup at the first place is a box cut by a diagram that acts above as the unit, with
strands beside it, and a diagram beside the box acts above as itself cut. -/
theorem exists_cut_boxBeside (hw : C.IsLongestWord w)
    (hd : lamPlus (0 : Fin (l + 1)).succ = dualWeight C w (lamPlus (0 : Fin (l + 1)).castSucc))
    (htop : topValue Q lamPlus hν hQ d = 1)
    (hι : ∀ a, ι₁ a = relabelEquiv Q rfl h
      (restBelow C Q w lamPlus hν hg hQ d * boxBelow C Q w lamPlus ν a)) :
    ∃ hX : BoxBeside ι₁
        (asRightModule (boxModule C Q D w (lamPlus (0 : Fin (l + 1)).castSucc)
          (lamPlus (0 : Fin (l + 1)).succ)))
        (castBimodule rfl rfl rfl h (cupBimodule C Q D w lamPlus (0 : Fin (l + 1)) ν)),
      Module.Projective (Block C Q w (lamPlus (0 : Fin (l + 1)).castSucc)
          (lamPlus (0 : Fin (l + 1)).succ)) (BesideStrip ι₁) ∧
      ∀ b, (∀ p, cutRest C Q w lamPlus hν hg hQ h d b * ι₁ p =
            ι₁ p * cutRest C Q w lamPlus hν hg hQ h d b) ∧
        ∀ m, topValue Q lamPlus hν hQ b • hX.pr m =
          op (cutRest C Q w lamPlus hν hg hQ h d b) • hX.pr m := by
  obtain ⟨hX₀, hrest⟩ := exists_boxBeside (Q := Q) (D := D) hw lamPlus hd ν
  have := projective_besideStrip_boxBelow C Q w lamPlus ν
  have hpr : ∀ m, op (restBelow C Q w lamPlus hν hg hQ d) • hX₀.pr m = hX₀.pr m := fun m => by
    rw [← hrest hQ μ g hν hg, htop, one_smul]
  obtain ⟨hX, hproj, hrestX⟩ := exists_boxBeside_cast h (restBelow C Q w lamPlus hν hg hQ d) hι
    (restBelow_mul_boxBelow hν hg hQ d) hX₀ hpr
  exact ⟨hX, hproj, fun b => hrestX _ _ (restBelow_mul_boxBelow hν hg hQ b)
    (hrest hQ μ g hν hg b)⟩

end Cut

variable {l : ℕ} {lam : Fin (l + 3) → I → ℕ} {ν : Multiset I}

variable {μ g : I →₀ ℕ} (hν : Finsupp.toMultiset μ = ν)
  (hg : Finsupp.toMultiset g = capContent C w lam (0 : Fin (l + 1)).succ)
  (hQ : IsParameterPolynomials C Q)
  (hc : capContent C w lam (0 : Fin (l + 2)) = capContent C w lam (0 : Fin (l + 1)).succ)

omit [Fintype I] in
-- unfolding compares blocks whose contents agree only propositionally
set_option maxHeartbeats 400000 in
/-- A diagram that passes both boxes, cut, acts on the box behind as the element above. -/
theorem cutRest_smul_behindKappa
    (he : lam ∘ gapSkip (0 : Fin (l + 2)) = lam ∘ gapSkip (0 : Fin (l + 1)).succ)
    {b} {x : TensorProductAlgebra Q (lam ∘ gapSkip (0 : Fin (l + 2))) ν}
    (hpass : ∀ r, secondClass C Q D w succ_zero_val (secondHom C Q w lam hν hg hQ r *
          frontSecond C Q w lam hν hg hQ * TensorProductAlgebra.flip Q lam
            (toSecond Q w hc (restBelow C Q w lam hν (hg.trans hc.symm) hQ b))) =
        (TensorProductAlgebra.flip Q _ (relabelEquiv Q he rfl x) ⊗ₜ[k]
          (1 : TensorProductAlgebra Q lam (ν + capContent C w lam (0 : Fin (l + 1)).succ))) •
          secondClass C Q D w succ_zero_val
            (secondHom C Q w lam hν hg hQ r * frontSecond C Q w lam hν hg hQ))
    (m : (pointBimodule (behindBox C Q D w lam hc.symm)).carrier) :
    cutRest C Q w lam hν (hg.trans hc.symm) hQ (congrArg (ν + ·) hc) (leadSum lam μ hQ) b •
        behindKappa C Q D w lam hν hg hQ hc.symm m =
      op (relabelEquiv Q he rfl x) • behindKappa C Q D w lam hν hg hQ hc.symm m := by
  obtain ⟨r, -, hr⟩ := exists_reflectedClass hν hg hQ hc.symm m
  have hF : TensorProductAlgebra.flip Q lam (relabelEquiv Q (rfl : lam = lam)
      (congrArg (ν + ·) hc) (restBelow C Q w lam hν (hg.trans hc.symm) hQ (leadSum lam μ hQ))) =
      frontSecond C Q w lam hν hg hQ :=
    (congrArg (TensorProductAlgebra.flip Q lam) (toSecond_leadRest hν hg hQ hc)).trans
      (flip_frontSecond hν hg hQ)
  set z := secondHom C Q w lam hν hg hQ r * frontSecond C Q w lam hν hg hQ with hz
  have hzF : z * frontSecond C Q w lam hν hg hQ = z := by
    rw [hz, mul_assoc, frontSecond_mul_self]
  have hval : capVal C Q D w lam ν (capClass C Q D w lam ν (z * TensorProductAlgebra.flip Q lam
        (toSecond Q w hc (restBelow C Q w lam hν (hg.trans hc.symm) hQ b)))) =
      capVal C Q D w lam ν (op (relabelEquiv Q he rfl x) • capClass C Q D w lam ν z) := by
    rw [capVal_op_smul, capVal_capClass, capVal_capClass]
    exact hpass r
  rw [hr, cutRest, map_mul, map_mul, smul_capClass, TensorProductAlgebra.flip_mul,
    TensorProductAlgebra.flip_mul, hF, ← mul_assoc, ← mul_assoc, hzF, ← flip_frontSecond hν hg hQ,
    ← smul_capClass, capVal_injective hval, smul_comm, smul_capClass, flip_frontSecond, hzF]

include hν hg in
-- unfolding compares blocks whose contents agree only propositionally
set_option maxHeartbeats 1000000 in
/-- **The zigzag at the left end** is a shift, with the cup read below the cap. -/
theorem nonempty_zigzag_iso (hN : C.IsNormalized) (hC : C.IsFiniteType) (hw : C.IsLongestWord w)
    (hD : (D : ℤ) = C.index)
    (hd₀ : lam (0 : Fin (l + 2)).succ = dualWeight C w (lam (0 : Fin (l + 2)).castSucc))
    (hd₁ : lam (0 : Fin (l + 1)).succ.succ = dualWeight C w (lam (0 : Fin (l + 1)).succ.castSucc))
    (he : lam ∘ gapSkip (0 : Fin (l + 2)) = lam ∘ gapSkip (0 : Fin (l + 1)).succ)
    {KG : ScaledDerivedCategory C Q D (lam ∘ gapSkip (0 : Fin (l + 2))) ν ⥤
      ScaledDerivedCategory C Q D lam (ν + capContent C w lam (0 : Fin (l + 1)).succ)}
    {KH : ScaledDerivedCategory C Q D lam (ν + capContent C w lam (0 : Fin (l + 1)).succ) ⥤
      ScaledDerivedCategory C Q D (lam ∘ gapSkip (0 : Fin (l + 2))) ν}
    (hKG : IsDerivedTensor (castBimodule rfl rfl rfl (congrArg (ν + ·) hc)
      (cupBimodule C Q D w lam (0 : Fin (l + 2)) ν)) KG)
    (hKH : IsDerivedTensor (castBimodule rfl rfl he.symm rfl
      (capBimodule C Q D w lam (0 : Fin (l + 1)).succ ν)) KH) :
    Nonempty (KG ⋙ KH ≅ shift C Q D (lam ∘ gapSkip (0 : Fin (l + 2))) ν
      (-(D * twoRho C w (lam (0 : Fin (l + 2)).castSucc) : ℤ))
      (twoRhoCheck C w (lam (0 : Fin (l + 2)).castSucc))) := by
  have hQ : IsParameterPolynomials C Q := Fact.out
  refine (exists_cut_boxBeside (D := D) (ι₁ := cutBox C Q w lam hν hc) hν
    (hg.trans hc.symm) hQ (congrArg (ν + ·) hc) hw hd₀ (topValue_leadSum hν hQ)
    (fun a => (toSecond_leadRest_mul_boxBelow hν hg hQ hc a).symm)).elim fun hX h => ?_
  have hproj := h.1
  set hY₀ := cutBeside C Q D w lam hν hg hQ hc
    (hasCapModules_of_isLongestWord C Q D w lam _ hw hd₁ ν) with hY₀'
  obtain ⟨hY, hcast⟩ := exists_crossBeside_cast he.symm hY₀
  have hrest : ∀ x : TensorProductAlgebra Q (lam ∘ gapSkip (0 : Fin (l + 2))) ν,
      ∃ c, (∀ p, c * cutBox C Q w lam hν hc p = cutBox C Q w lam hν hc p * c) ∧
        (∀ m, x • hX.pr m = op c • hX.pr m) ∧ ∀ m, c • hY.κ m = op x • hY.κ m := by
    intro x
    refine (exists_restBelow_pass (D := D) hν hg hQ hc he x).elim fun b hb => ?_
    refine ⟨cutRest C Q w lam hν (hg.trans hc.symm) hQ (congrArg (ν + ·) hc) (leadSum lam μ hQ) b,
      (h.2 b).1, fun m => by
        have hm := (h.2 b).2 m
        with_reducible exact (congrArg (fun y => y • hX.pr m) hb.1).symm.trans hm,
      fun m => ?_⟩
    have hx := hcast _ _ (fun m => cutRest_smul_behindKappa hν hg hQ hc he hb.2 m) m
    rwa [relabelEquiv_symm_relabelEquiv] at hx
  exact nonempty_zigzag_shift hN hC hw hD hd₀ hd₁ hc.symm hX hY (cutBox_mem_grading hν hc) hrest
    hKG hKH

end CupFirst

open FoamCat.Webster KLR KLR.CupCap QuantumGroup

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} [Fact (IsParameterPolynomials C Q)] {D : ℕ} [NeZero D]
  {w : List I}

/-- **Zigzags at the left end of a row are straight** in finite type. -/
theorem hasStraightZigzags (hN : C.IsNormalized) (hC : C.IsFiniteType) (hw : C.IsLongestWord w)
    (hD : (D : ℤ) = C.index) : HasStraightZigzags C Q w D := by
  obtain rfl : ‹DecidableEq I› = Classical.decEq I := Subsingleton.elim _ _
  intro l lam j j' hj hj' hd hd' e hμ ν KG KH hKG hKH
  classical
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by have := j'.isLt; omega⟩
  obtain rfl : j = (0 : Fin (m + 2)) := Fin.ext hj
  obtain rfl : j' = (0 : Fin (m + 1)).succ := Fin.ext (by simpa using hj')
  suffices key : ∀ ν' (h₁ : ν + capContent C w lam (0 : Fin (m + 2)) = ν')
      (h₂ : ν + capContent C w lam (0 : Fin (m + 1)).succ = ν')
      (KG : ScaledDerivedCategory C Q D (lam ∘ gapSkip (0 : Fin (m + 2))) ν ⥤
        ScaledDerivedCategory C Q D lam ν')
      (KH : ScaledDerivedCategory C Q D lam ν' ⥤
        ScaledDerivedCategory C Q D (lam ∘ gapSkip (0 : Fin (m + 2))) ν),
      IsDerivedTensor (castBimodule rfl rfl rfl h₁
        (cupBimodule C Q D w lam (0 : Fin (m + 2)) ν)) KG →
      IsDerivedTensor (castBimodule rfl h₂ e.symm rfl
        (capBimodule C Q D w lam (0 : Fin (m + 1)).succ ν)) KH →
      Nonempty (KG ⋙ KH ≅ shift C Q D (lam ∘ gapSkip (0 : Fin (m + 2))) ν
        (-(D * twoRho C w (lam (0 : Fin (m + 2)).castSucc) : ℤ))
        (twoRhoCheck C w (lam (0 : Fin (m + 2)).castSucc))) from
    key _ rfl (congrArg (ν + ·) hμ.symm) KG KH hKG hKH
  intro ν' h₁ h₂
  subst h₂
  intro KG KH hKG hKH
  exact CupFirst.nonempty_zigzag_iso (Multiset.toFinsupp_toMultiset ν)
    (Multiset.toFinsupp_toMultiset _) (add_left_cancel h₁) hN hC hw hD hd hd' e hKG hKH

end FloerLinks.Webster

end
