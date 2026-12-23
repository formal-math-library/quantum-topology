import Canon.AlgebraicTopology.TQFT.FiniteGauge.Twisted.LoopAction.SumTwoBimodule
import Canon.Models.BoolComponents
import Canon.Models.CircleTorusLoops

noncomputable section

namespace HomotopyGaugeTheory.SumTwoBimoduleSanity

open HomotopyGaugeTheory GroupoidRing BoolComponents CircleTorusLoops

/-- The pairs of path components into which `swapPair` maps its two apex components:
`(true, false)` and `(false, true)`; in particular not the pair `(true, true)`.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem apexPair_swapPair :
    apexPair swapPair ⟦true⟧ = ((⟦true⟧ : ZerothHomotopy Bool), (⟦false⟧ : ZerothHomotopy Bool)) ∧
    apexPair swapPair ⟦false⟧ = ((⟦false⟧ : ZerothHomotopy Bool), (⟦true⟧ : ZerothHomotopy Bool)) ∧
    apexPair swapPair ⟦true⟧ ≠
      ((⟦true⟧ : ZerothHomotopy Bool), (⟦true⟧ : ZerothHomotopy Bool)) := by
  have hb : ∀ b : Bool, apexPair swapPair ⟦b⟧ =
      ((⟦b⟧ : ZerothHomotopy Bool), (⟦!b⟧ : ZerothHomotopy Bool)) := fun b => by
    change ((⟦(swapPair (basepoint (⟦b⟧ : ZerothHomotopy Bool))).1⟧ : ZerothHomotopy Bool),
      (⟦(swapPair (basepoint (⟦b⟧ : ZerothHomotopy Bool))).2⟧ : ZerothHomotopy Bool)) = _
    rw [basepoint_mk]
    rfl
  have ht := hb true
  have hf := hb false
  refine ⟨ht, hf, fun h => mk_true_ne_mk_false ?_⟩
  exact (congrArg Prod.snd (ht.symm.trans h)).symm

/-- The chosen point of the fibre over the apex component of `true` has apex coordinate `true`.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem apexFibrePoint_swapPair :
    ((apexFibrePoint swapPair ⟦true⟧).1.2.1 : Bool) = true ∧
      ((apexFibrePoint swapPair ⟦false⟧).1.2.1 : Bool) = false :=
  ⟨basepoint_mk true, basepoint_mk false⟩

/-- The fibres of `swapPair` restricted to its apex components: over the apex component of `true`,
the fibre at the pair `(true, false)` is non-empty and the fibre at `(true, true)` is empty; over
the apex component of `false`, the fibre at `(true, false)` is empty.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem fibres_swapPair :
    Nonempty (hofib (swapPair.comp (apexIncl ⟦true⟧))
      (basepoint (⟦true⟧ : ZerothHomotopy Bool), basepoint (⟦false⟧ : ZerothHomotopy Bool))) ∧
    IsEmpty (hofib (swapPair.comp (apexIncl ⟦true⟧))
      (basepoint (⟦true⟧ : ZerothHomotopy Bool), basepoint (⟦true⟧ : ZerothHomotopy Bool))) ∧
    IsEmpty (hofib (swapPair.comp (apexIncl ⟦false⟧))
      (basepoint (⟦true⟧ : ZerothHomotopy Bool), basepoint (⟦false⟧ : ZerothHomotopy Bool))) := by
  refine ⟨(nonempty_hofib_apexIncl_iff swapPair (⟦true⟧, ⟦false⟧) ⟦true⟧).mpr
    apexPair_swapPair.1.symm, not_nonempty_iff.mp fun h => apexPair_swapPair.2.2 ?_,
    not_nonempty_iff.mp fun h => mk_true_ne_mk_false ?_⟩
  · exact ((nonempty_hofib_apexIncl_iff swapPair (⟦true⟧, ⟦true⟧) ⟦true⟧).mp h).symm
  · have e := (nonempty_hofib_apexIncl_iff swapPair (⟦true⟧, ⟦false⟧) ⟦false⟧).mp h
    exact congrArg Prod.fst (e.trans apexPair_swapPair.2.1)

/-- No path component of any restricted fibre of `swapPair` lies over the pair `(true, true)`,
and the component of the chosen point over the apex component of `true` lies over
`(true, false)`.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem hofibPairsSigma_swapPair :
    (∀ s, (hofibPairsSigma swapPair s).1 ≠
      ((⟦true⟧ : ZerothHomotopy Bool), (⟦true⟧ : ZerothHomotopy Bool))) ∧
    (hofibPairsSigma swapPair ⟨⟦true⟧, ⟦apexFibrePoint swapPair ⟦true⟧⟧⟩).1 =
      ((⟦true⟧ : ZerothHomotopy Bool), (⟦false⟧ : ZerothHomotopy Bool)) := by
  refine ⟨fun ⟨i, z⟩ h => ?_, apexPair_swapPair.1⟩
  change apexPair swapPair i = _ at h
  induction i using Quotient.inductionOn with
  | h b =>
    change ((⟦(swapPair (basepoint (⟦b⟧ : ZerothHomotopy Bool))).1⟧ : ZerothHomotopy Bool),
      (⟦(swapPair (basepoint (⟦b⟧ : ZerothHomotopy Bool))).2⟧ : ZerothHomotopy Bool)) = _ at h
    rw [basepoint_mk] at h
    have h1 : b = true := eq_of_joined (Quotient.exact (congrArg Prod.fst h))
    have h2 : (!b) = true := eq_of_joined (Quotient.exact (congrArg Prod.snd h))
    rw [h1] at h2
    exact Bool.noConfusion h2

/-- `Sum_2` of `swapPair` has no part over the pair `(true, true)`: its summand there is zero,
since `swapPair` meets neither `(true, true)` nor its path component.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33, with footnote 21, pdf p. 32.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem sumTwo_swapPair_diagonal (v : SumTwoAssembly ℤ swapPair) :
    v ((⟦true⟧ : ZerothHomotopy Bool), (⟦true⟧ : ZerothHomotopy Bool)) = 0 := by
  have hF : IsEmpty (hofib swapPair
      (basepoint (⟦true⟧ : ZerothHomotopy Bool), basepoint (⟦true⟧ : ZerothHomotopy Bool))) := by
    refine ⟨fun F => ?_⟩
    have hj : Joined (swapPair F.1.2.1)
        (basepoint (⟦true⟧ : ZerothHomotopy Bool), basepoint (⟦true⟧ : ZerothHomotopy Bool)) :=
      ⟨hofibPath _ _ F⟩
    have e1 : F.1.2.1 = true := (eq_of_joined (hj.map continuous_fst)).trans (basepoint_mk true)
    have e2 : (!F.1.2.1) = true := (eq_of_joined (hj.map continuous_snd)).trans (basepoint_mk true)
    rw [e1] at e2
    exact Bool.noConfusion e2
  have hZ : IsEmpty (ZerothHomotopy (hofib swapPair
      (basepoint (⟦true⟧ : ZerothHomotopy Bool), basepoint (⟦true⟧ : ZerothHomotopy Bool)))) :=
    ⟨fun z => hF.elim z.out⟩
  exact (MonoidAlgebra.coeffLinearEquiv ℤ).injective (Subsingleton.elim _ _)

open scoped Classical in
/-- The bimodule `Sum_2(swapPair)` on the basis element `v` of the component of the chosen point
over the apex component of `true`, in the summand of the pair `(true, false)`: `v ≠ 0`; the factor
of `R_1(X)` at the path component of `true` fixes `v` and the factor at `false` kills it; on the
right, the factor of `R_1(Y)` at `false` fixes `v` and the factor at `true` kills it.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem actions_swapPair :
    DFinsupp.single (apexPair swapPair ⟦true⟧) (MonoidAlgebra.single (hofibComponentsSigma
        swapPair _ ⟨⟦true⟧, ⟦apexFibrePoint swapPair ⟦true⟧⟧⟩) (1 : ℤ)) ≠
      (0 : SumTwoAssembly ℤ swapPair) ∧
    sumTwoLeft ℤ swapPair (Pi.single (apexPair swapPair ⟦true⟧).1 1)
        (DFinsupp.single (apexPair swapPair ⟦true⟧) (MonoidAlgebra.single (hofibComponentsSigma
          swapPair _ ⟨⟦true⟧, ⟦apexFibrePoint swapPair ⟦true⟧⟧⟩) 1)) =
      DFinsupp.single (apexPair swapPair ⟦true⟧) (MonoidAlgebra.single (hofibComponentsSigma
        swapPair _ ⟨⟦true⟧, ⟦apexFibrePoint swapPair ⟦true⟧⟧⟩) 1) ∧
    sumTwoLeft ℤ swapPair (Pi.single (apexPair swapPair ⟦false⟧).1 1)
        (DFinsupp.single (apexPair swapPair ⟦true⟧) (MonoidAlgebra.single (hofibComponentsSigma
          swapPair _ ⟨⟦true⟧, ⟦apexFibrePoint swapPair ⟦true⟧⟧⟩) 1)) = 0 ∧
    (sumTwoRight ℤ swapPair (Pi.single (apexPair swapPair ⟦true⟧).2 1)).unop
        (DFinsupp.single (apexPair swapPair ⟦true⟧) (MonoidAlgebra.single (hofibComponentsSigma
          swapPair _ ⟨⟦true⟧, ⟦apexFibrePoint swapPair ⟦true⟧⟧⟩) 1)) =
      DFinsupp.single (apexPair swapPair ⟦true⟧) (MonoidAlgebra.single (hofibComponentsSigma
        swapPair _ ⟨⟦true⟧, ⟦apexFibrePoint swapPair ⟦true⟧⟧⟩) 1) ∧
    (sumTwoRight ℤ swapPair (Pi.single (apexPair swapPair ⟦false⟧).2 1)).unop
        (DFinsupp.single (apexPair swapPair ⟦true⟧) (MonoidAlgebra.single (hofibComponentsSigma
          swapPair _ ⟨⟦true⟧, ⟦apexFibrePoint swapPair ⟦true⟧⟧⟩) 1)) = 0 := by
  have hL := sumTwoLeft_single ℤ swapPair
  have hR := sumTwoRight_single ℤ swapPair
  obtain ⟨ht, hf, -⟩ := apexPair_swapPair
  have h1 : (apexPair swapPair ⟦true⟧).1 ≠ (apexPair swapPair ⟦false⟧).1 := by
    rw [ht, hf]
    exact mk_true_ne_mk_false
  have h2 : (apexPair swapPair ⟦true⟧).2 ≠ (apexPair swapPair ⟦false⟧).2 := by
    rw [ht, hf]
    exact mk_true_ne_mk_false.symm
  refine ⟨DFinsupp.single_ne_zero.mpr (MonoidAlgebra.single_ne_zero.mpr one_ne_zero), ?_, ?_, ?_,
    ?_⟩
  · rw [hL, Pi.single_eq_same, map_one, Module.End.one_apply]
  · rw [hL, Pi.single_eq_of_ne h1, map_zero, LinearMap.zero_apply, DFinsupp.single_zero]
  · rw [hR, Pi.single_eq_same, map_one, MulOpposite.unop_one, Module.End.one_apply]
  · rw [hR, Pi.single_eq_of_ne h2, map_zero, MulOpposite.unop_zero, LinearMap.zero_apply,
      DFinsupp.single_zero]

open scoped Classical in
/-- On every element of `Sum_2(swapPair)`, the summand of `(true, false)` is killed by the factor
of `R_1(X)` at the component of `false` and by the factor of `R_1(Y)` at the component of `true`:
each summand sees only the factors of its own pair.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem apply_swapPair (v : SumTwoAssembly ℤ swapPair) :
    sumTwoLeft ℤ swapPair (Pi.single (apexPair swapPair ⟦false⟧).1 1) v
        (apexPair swapPair ⟦true⟧) = 0 ∧
    (sumTwoRight ℤ swapPair (Pi.single (apexPair swapPair ⟦false⟧).2 1)).unop v
        (apexPair swapPair ⟦true⟧) = 0 := by
  obtain ⟨ht, hf, -⟩ := apexPair_swapPair
  have h1 : (apexPair swapPair ⟦true⟧).1 ≠ (apexPair swapPair ⟦false⟧).1 := by
    rw [ht, hf]
    exact mk_true_ne_mk_false
  have h2 : (apexPair swapPair ⟦true⟧).2 ≠ (apexPair swapPair ⟦false⟧).2 := by
    rw [ht, hf]
    exact mk_true_ne_mk_false.symm
  refine ⟨?_, ?_⟩
  · rw [sumTwoLeft_apply, Pi.single_eq_of_ne h1, map_zero, LinearMap.zero_apply]
  · rw [sumTwoRight_apply, Pi.single_eq_of_ne h2, map_zero, MulOpposite.unop_zero,
      LinearMap.zero_apply]

open scoped Classical in
/-- The two actions on `Sum_2(swapPair)` commute, for the factor of `R_1(X)` at the component of
`true` and the factor of `R_1(Y)` at the component of `false`, both of which act without being
zero on the summand of `(true, false)` (`actions_swapPair`).
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem commute_swapPair :
    Commute (sumTwoLeft ℤ swapPair (Pi.single (apexPair swapPair ⟦true⟧).1 1))
      (sumTwoRight ℤ swapPair (Pi.single (apexPair swapPair ⟦true⟧).2 1)).unop :=
  sumTwoLeft_commute ℤ swapPair _ _

/-- At the diagonal `S¹ → S¹ × S¹`, the left and right actions of the generator `g` of `π₁ S¹`,
carried to the chosen base point of the (one) path component of `S¹` along a path, commute; the
loop classes are not trivial.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem commute_diag :
    (∀ cc : ZerothHomotopy Circle, FundamentalGroup.fundamentalGroupMulEquivOfPath
      (PathConnectedSpace.somePath 1 (basepoint cc)) gen ≠ 1) ∧
    Commute (sumTwoLeft ℤ diag fun cc => MonoidAlgebra.of ℤ _
        (FundamentalGroup.fundamentalGroupMulEquivOfPath
          (PathConnectedSpace.somePath 1 (basepoint cc)) gen))
      (sumTwoRight ℤ diag fun cc => MonoidAlgebra.of ℤ _
        (FundamentalGroup.fundamentalGroupMulEquivOfPath
          (PathConnectedSpace.somePath 1 (basepoint cc)) gen)).unop :=
  ⟨fun _ h => gen_ne_one ((MulEquiv.map_eq_one_iff _).mp h), sumTwoLeft_commute ℤ diag _ _⟩

open scoped Classical in
/-- The summand of `swapPair` at the pair `(true, false)` goes to the summand of the apex
component of `true` (which `swapPair` maps into that pair), not to that of `false`.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33, with footnote 21, pdf p. 32.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem apexEquiv_swapPair :
    sumTwoApexEquiv ℤ swapPair (DFinsupp.single (apexPair swapPair ⟦true⟧)
        (MonoidAlgebra.single (hofibComponentsSigma swapPair _
          ⟨⟦true⟧, ⟦apexFibrePoint swapPair ⟦true⟧⟧⟩) 1)) ⟦true⟧ =
      MonoidAlgebra.single ⟦apexFibrePoint swapPair ⟦true⟧⟧ 1 ∧
    sumTwoApexEquiv ℤ swapPair (DFinsupp.single (apexPair swapPair ⟦true⟧)
        (MonoidAlgebra.single (hofibComponentsSigma swapPair _
          ⟨⟦true⟧, ⟦apexFibrePoint swapPair ⟦true⟧⟧⟩) 1)) ⟦false⟧ = 0 := by
  have h := sumTwoApexEquiv_single ℤ swapPair ⟦true⟧ ⟦apexFibrePoint swapPair ⟦true⟧⟧ (1 : ℤ)
  rw [h]
  exact ⟨DFinsupp.single_eq_same, DFinsupp.single_eq_of_ne mk_true_ne_mk_false.symm⟩

open scoped Classical in
/-- The printed presentation at `swapPair`: the basis element of the summand of `(true, false)`
goes, in the summand of the apex component of `true`, to the class of `1 ⊗ 1` in the balanced
product `R_1(X) ⊗_{R_1(C_true)} R_1(Y)`.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33, with footnote 21, pdf p. 32.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem balancedEquiv_swapPair :
    sumTwoBalancedEquiv ℤ swapPair (DFinsupp.single (apexPair swapPair ⟦true⟧)
        (MonoidAlgebra.single (hofibComponentsSigma swapPair _
          ⟨⟦true⟧, ⟦apexFibrePoint swapPair ⟦true⟧⟧⟩) 1)) ⟦true⟧ =
      balancedMk ℤ (swapPair.comp (apexIncl ⟦true⟧)) _ _
        (hofibPath _ _ (apexFibrePoint swapPair ⟦true⟧)) (MonoidAlgebra.single 1 1)
        (MonoidAlgebra.single 1 1) ∧
    sumTwoBalancedEquiv ℤ swapPair (DFinsupp.single (apexPair swapPair ⟦true⟧)
        (MonoidAlgebra.single (hofibComponentsSigma swapPair _
          ⟨⟦true⟧, ⟦apexFibrePoint swapPair ⟦true⟧⟧⟩) 1)) ⟦false⟧ = 0 := by
  obtain ⟨h1, h2⟩ := apexEquiv_swapPair
  have key : ∀ (v : SumTwoAssembly ℤ swapPair) (i : ZerothHomotopy Bool),
      sumTwoBalancedEquiv ℤ swapPair v i =
        (sumTwoPieceEquiv ℤ swapPair _ i (apexFibrePoint swapPair i)).symm
          (sumTwoApexEquiv ℤ swapPair v i) := fun _ _ => rfl
  rw [key _ (⟦true⟧ : ZerothHomotopy Bool), key _ (⟦false⟧ : ZerothHomotopy Bool), h1, h2,
    map_zero]
  refine ⟨(LinearEquiv.symm_apply_eq _).mpr ?_, rfl⟩
  have h :=sumTwoPieceEquiv_mk ℤ swapPair _ ⟦true⟧ (apexFibrePoint swapPair ⟦true⟧) 1 1
  rw [h]
  have e1 : (fundamentalGroupProdEquiv
      (basepoint (apexPair swapPair ⟦true⟧).1, basepoint (apexPair swapPair ⟦true⟧).2)).symm
      ((1 : FundamentalGroup Bool _), (1 : FundamentalGroup Bool _)⁻¹) = 1 := by
    rw [MulEquiv.symm_apply_eq, inv_one, map_one]
    rfl
  rw [e1]
  let _ := hofibComponentAction (swapPair.comp (apexIncl ⟦true⟧))
    (basepoint (apexPair swapPair ⟦true⟧).1, basepoint (apexPair swapPair ⟦true⟧).2)
  exact congrArg (fun z => MonoidAlgebra.single z (1 : ℤ)) (one_smul _
    (show ZerothHomotopy (hofib (swapPair.comp (apexIncl ⟦true⟧))
      (basepoint (apexPair swapPair ⟦true⟧).1, basepoint (apexPair swapPair ⟦true⟧).2)) from
      ⟦apexFibrePoint swapPair ⟦true⟧⟧)).symm

open scoped Classical in
/-- Both apex components of the constant map `Bool → S¹ × S¹` go to the one pair of path
components of `S¹ × S¹`, and `sumTwoSigmaEquiv` keeps them apart: the basis element of the
component over `true` has coefficient `1` at `(true, z)` and `0` at `(false, z')`.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem sigmaEquiv_const :
    sumTwoSigmaEquiv ℤ (ContinuousMap.const Bool base)
        (DFinsupp.single (apexPair (ContinuousMap.const Bool base) ⟦true⟧)
          (MonoidAlgebra.single (hofibComponentsSigma _ _
            ⟨⟦true⟧, ⟦apexFibrePoint (ContinuousMap.const Bool base) ⟦true⟧⟧⟩) 1))
        (apexPair (ContinuousMap.const Bool base) ⟦true⟧)
        ⟨⟦true⟧, ⟦apexFibrePoint (ContinuousMap.const Bool base) ⟦true⟧⟧⟩ = 1 ∧
    sumTwoSigmaEquiv ℤ (ContinuousMap.const Bool base)
        (DFinsupp.single (apexPair (ContinuousMap.const Bool base) ⟦true⟧)
          (MonoidAlgebra.single (hofibComponentsSigma _ _
            ⟨⟦true⟧, ⟦apexFibrePoint (ContinuousMap.const Bool base) ⟦true⟧⟧⟩) 1))
        (apexPair (ContinuousMap.const Bool base) ⟦true⟧)
        ⟨⟦false⟧, ⟦apexFibrePoint (ContinuousMap.const Bool base) ⟦false⟧⟧⟩ = 0 := by
  rw [sumTwoSigmaEquiv, DFinsupp.mapRange.linearEquiv_apply, DFinsupp.mapRange_single,
    DFinsupp.single_eq_same, hofibFinsuppSigma_single]
  refine ⟨Finsupp.single_eq_same, Finsupp.single_eq_of_ne fun h => ?_⟩
  exact mk_true_ne_mk_false (congrArg Sigma.fst h).symm

/-- The piece of the apex component of `true` of the constant map `Bool → S¹ × S¹`, at the point
`(refl, true, *)`: the balanced product is not collapsed, the classes of `g ⊗ 1` and `1 ⊗ 1`
(`g` the generator of `π₁ S¹`) going to different components of the fibre.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem pieceEquiv_const :
    sumTwoPieceEquiv ℤ (ContinuousMap.const Bool base) base ⟦true⟧
        (hofibMk _ base ⟨basepoint ⟦true⟧, mem_pathComponent_self _⟩ (Path.refl base))
        (balancedMk ℤ _ base _ _ (MonoidAlgebra.single gen 1) (MonoidAlgebra.single 1 1)) ≠
      sumTwoPieceEquiv ℤ (ContinuousMap.const Bool base) base ⟦true⟧
        (hofibMk _ base ⟨basepoint ⟦true⟧, mem_pathComponent_self _⟩ (Path.refl base))
        (balancedMk ℤ _ base _ _ (MonoidAlgebra.single 1 1) (MonoidAlgebra.single 1 1)) := by
  rw [sumTwoPieceEquiv_mk ℤ (ContinuousMap.const Bool base) base ⟦true⟧ _ gen 1,
    sumTwoPieceEquiv_mk ℤ (ContinuousMap.const Bool base) base ⟦true⟧ _ 1 1]
  intro h
  have h' := MonoidAlgebra.single_left_injective one_ne_zero h
  have eL : (fundamentalGroupProdEquiv base).symm (gen, (1 : FundamentalGroup Circle 1)⁻¹) =
      loopL gen := by
    rw [MulEquiv.symm_apply_eq, inv_one]
    exact (fundamentalGroupProdEquiv_inl base gen).symm
  have e1 : (fundamentalGroupProdEquiv base).symm ((1 : FundamentalGroup Circle 1),
      (1 : FundamentalGroup Circle 1)⁻¹) = 1 := by
    rw [MulEquiv.symm_apply_eq, inv_one, map_one]
    rfl
  rw [eL, e1] at h'
  let c' := (ContinuousMap.const Bool base).comp (apexIncl (⟦true⟧ : ZerothHomotopy Bool))
  let y : ApexComponent (⟦true⟧ : ZerothHomotopy Bool) :=
    ⟨basepoint ⟦true⟧, mem_pathComponent_self _⟩
  let _ := hofibComponentAction c' base
  have hfix : (hofibComponentAction c' base).smul (loopL gen) ⟦hofibMk c' base y (Path.refl base)⟧ =
      ⟦hofibMk c' base y (Path.refl base)⟧ := h'.trans (one_smul _ _)
  have hmem := (smul_hofibMk_eq_iff c' base y (Path.refl base) _).mp hfix
  obtain ⟨ℓ, hℓ⟩ := Quotient.exists_rep (FundamentalGroup.toPath gen)
  have hg : gen = FundamentalGroup.fromPath ⟦ℓ⟧ := by rw [hℓ]
  rw [hg] at hmem
  obtain ⟨δ, hδ⟩ := (mem_hofibComponentStabilizer_iff c' base y (Path.refl base)
    (ℓ.map (f := incl) incl.continuous)).mp hmem
  have h2 : (ℓ.map (f := incl) incl.continuous).Homotopic (δ.map (f := c') c'.continuous) :=
    (Path.Homotopic.symm ⟨Path.Homotopy.reflTrans _⟩).trans
      (hδ.trans ⟨Path.Homotopy.transRefl _⟩)
  have h3 : ℓ.Homotopic (Path.refl (1 : Circle)) :=
    h2.map (ContinuousMap.fst : C(Circle × Circle, Circle))
  apply gen_ne_one
  rw [hg]
  exact Quotient.sound h3

/-- The splitting over apex components respects the loop action at the constant map
`Bool → S¹ × S¹`: the class `(g, 1)` (`g` the generator, which moves the component by
`pieceEquiv_const`) acts on the part of `true` and on `π₀ F` alike.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem componentsSigma_smul_const :
    hofibComponentsSigma (ContinuousMap.const Bool base) base
        ⟨⟦true⟧, (hofibComponentAction _ base).smul (loopL gen)
          ⟦hofibMk ((ContinuousMap.const Bool base).comp (apexIncl ⟦true⟧)) base
            ⟨basepoint ⟦true⟧, mem_pathComponent_self _⟩ (Path.refl base)⟧⟩ =
      (hofibComponentAction (ContinuousMap.const Bool base) base).smul (loopL gen)
        (hofibComponentsSigma (ContinuousMap.const Bool base) base
          ⟨⟦true⟧, ⟦hofibMk ((ContinuousMap.const Bool base).comp (apexIncl ⟦true⟧)) base
            ⟨basepoint ⟦true⟧, mem_pathComponent_self _⟩ (Path.refl base)⟧⟩) :=
  hofibComponentsSigma_smul _ base ⟦true⟧ (loopL gen) _

open scoped Classical in
/-- The presentation over apex components carries the actions at the constant map
`Bool → S¹ × S¹`, with `R_1(S¹)` acting through the generator `g` carried to the chosen base point
(not trivial, `commute_diag`): under `sumTwoApexEquiv`, the left action of `g` on the summand of
the pair goes to the action on the part of the apex component `true`.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem apexEquiv_actions_const :
    sumTwoApexEquiv ℤ (ContinuousMap.const Bool base)
        (sumTwoLeft ℤ (ContinuousMap.const Bool base) (fun cc => MonoidAlgebra.of ℤ _
          (FundamentalGroup.fundamentalGroupMulEquivOfPath
            (PathConnectedSpace.somePath 1 (basepoint cc)) gen))
          (DFinsupp.single (apexPair (ContinuousMap.const Bool base) ⟦true⟧)
            (MonoidAlgebra.single (hofibComponentsSigma _ _
              ⟨⟦true⟧, ⟦apexFibrePoint (ContinuousMap.const Bool base) ⟦true⟧⟧⟩) 1))) =
      @DFinsupp.single (ZerothHomotopy Bool) _ _ _ ⟦true⟧ (hofibFinsuppLeft ℤ
        ((ContinuousMap.const Bool base).comp (apexIncl ⟦true⟧)) _ (MonoidAlgebra.of ℤ _
          (FundamentalGroup.fundamentalGroupMulEquivOfPath
            (PathConnectedSpace.somePath 1 (basepoint (⟦1⟧ : ZerothHomotopy Circle))) gen))
        (MonoidAlgebra.single ⟦apexFibrePoint (ContinuousMap.const Bool base) ⟦true⟧⟧ 1)) ∧
    sumTwoApexEquiv ℤ (ContinuousMap.const Bool base)
        ((sumTwoRight ℤ (ContinuousMap.const Bool base) (fun cc => MonoidAlgebra.of ℤ _
          (FundamentalGroup.fundamentalGroupMulEquivOfPath
            (PathConnectedSpace.somePath 1 (basepoint cc)) gen))).unop
          (DFinsupp.single (apexPair (ContinuousMap.const Bool base) ⟦true⟧)
            (MonoidAlgebra.single (hofibComponentsSigma _ _
              ⟨⟦true⟧, ⟦apexFibrePoint (ContinuousMap.const Bool base) ⟦true⟧⟧⟩) 1))) =
      @DFinsupp.single (ZerothHomotopy Bool) _ _ _ ⟦true⟧ ((hofibFinsuppRight ℤ
        ((ContinuousMap.const Bool base).comp (apexIncl ⟦true⟧)) _ (MonoidAlgebra.of ℤ _
          (FundamentalGroup.fundamentalGroupMulEquivOfPath
            (PathConnectedSpace.somePath 1 (basepoint (⟦1⟧ : ZerothHomotopy Circle))) gen))).unop
        (MonoidAlgebra.single ⟦apexFibrePoint (ContinuousMap.const Bool base) ⟦true⟧⟧ 1)) :=
  ⟨sumTwoApexEquiv_left ℤ _ ⟦true⟧ _ _, sumTwoApexEquiv_right ℤ _ ⟦true⟧ _ _⟩

open scoped Classical in
/-- At the constant map `Bool → S¹ × S¹`, with `R_1(S¹)` acting through the generator `g` carried
to the chosen base point (not trivial, `commute_diag`): on the summand of the one pair of
components, both actions are the connected actions of `g`, on basis vectors and on all elements.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem summand_actions_const (v : SumTwoAssembly ℤ (ContinuousMap.const Bool base))
    (m : MonoidAlgebra ℤ (ZerothHomotopy (hofib (ContinuousMap.const Bool base)
      (basepoint (apexPair (ContinuousMap.const Bool base) ⟦true⟧).1,
        basepoint (apexPair (ContinuousMap.const Bool base) ⟦true⟧).2)))) :
    sumTwoLeft ℤ (ContinuousMap.const Bool base) (fun cc => MonoidAlgebra.of ℤ _
        (FundamentalGroup.fundamentalGroupMulEquivOfPath
          (PathConnectedSpace.somePath 1 (basepoint cc)) gen))
        (DFinsupp.single (apexPair (ContinuousMap.const Bool base) ⟦true⟧) m) =
      DFinsupp.single (apexPair (ContinuousMap.const Bool base) ⟦true⟧)
        (hofibFinsuppLeft ℤ (ContinuousMap.const Bool base) _ (MonoidAlgebra.of ℤ _
          (FundamentalGroup.fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath 1
            (basepoint (apexPair (ContinuousMap.const Bool base) ⟦true⟧).1)) gen)) m) ∧
    (sumTwoRight ℤ (ContinuousMap.const Bool base) (fun cc => MonoidAlgebra.of ℤ _
        (FundamentalGroup.fundamentalGroupMulEquivOfPath
          (PathConnectedSpace.somePath 1 (basepoint cc)) gen))).unop
        (DFinsupp.single (apexPair (ContinuousMap.const Bool base) ⟦true⟧) m) =
      DFinsupp.single (apexPair (ContinuousMap.const Bool base) ⟦true⟧)
        ((hofibFinsuppRight ℤ (ContinuousMap.const Bool base) _ (MonoidAlgebra.of ℤ _
          (FundamentalGroup.fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath 1
            (basepoint (apexPair (ContinuousMap.const Bool base) ⟦true⟧).2)) gen))).unop m) ∧
    sumTwoLeft ℤ (ContinuousMap.const Bool base) (fun cc => MonoidAlgebra.of ℤ _
        (FundamentalGroup.fundamentalGroupMulEquivOfPath
          (PathConnectedSpace.somePath 1 (basepoint cc)) gen)) v
        (apexPair (ContinuousMap.const Bool base) ⟦true⟧) =
      hofibFinsuppLeft ℤ (ContinuousMap.const Bool base) _ (MonoidAlgebra.of ℤ _
          (FundamentalGroup.fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath 1
            (basepoint (apexPair (ContinuousMap.const Bool base) ⟦true⟧).1)) gen))
        (v (apexPair (ContinuousMap.const Bool base) ⟦true⟧)) ∧
    (sumTwoRight ℤ (ContinuousMap.const Bool base) (fun cc => MonoidAlgebra.of ℤ _
        (FundamentalGroup.fundamentalGroupMulEquivOfPath
          (PathConnectedSpace.somePath 1 (basepoint cc)) gen))).unop v
        (apexPair (ContinuousMap.const Bool base) ⟦true⟧) =
      (hofibFinsuppRight ℤ (ContinuousMap.const Bool base) _ (MonoidAlgebra.of ℤ _
          (FundamentalGroup.fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath 1
            (basepoint (apexPair (ContinuousMap.const Bool base) ⟦true⟧).2)) gen))).unop
        (v (apexPair (ContinuousMap.const Bool base) ⟦true⟧)) :=
  ⟨sumTwoLeft_single ℤ _ _ _ m, sumTwoRight_single ℤ _ _ _ m, sumTwoLeft_apply ℤ _ _ v _,
    sumTwoRight_apply ℤ _ _ v _⟩

open scoped Classical in
/-- At the constant map `Bool → S¹ × S¹`, with `R_1(S¹)` acting through the generator `g` carried
to the chosen base point, on every element: the presentation over apex components carries both
actions to the actions on the part of `true`, and the balanced presentation carries them to left
and right multiplication by `g` in `R_1(S¹) ⊗_{R_1(C_true)} R_1(S¹)`.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem presentation_actions_const (v : SumTwoAssembly ℤ (ContinuousMap.const Bool base)) :
    sumTwoApexEquiv ℤ (ContinuousMap.const Bool base)
        (sumTwoLeft ℤ (ContinuousMap.const Bool base) (fun cc => MonoidAlgebra.of ℤ _
          (FundamentalGroup.fundamentalGroupMulEquivOfPath
            (PathConnectedSpace.somePath 1 (basepoint cc)) gen)) v) ⟦true⟧ =
      hofibFinsuppLeft ℤ ((ContinuousMap.const Bool base).comp (apexIncl ⟦true⟧)) _
        (MonoidAlgebra.of ℤ _ (FundamentalGroup.fundamentalGroupMulEquivOfPath
          (PathConnectedSpace.somePath 1
            (basepoint (apexPair (ContinuousMap.const Bool base) ⟦true⟧).1)) gen))
        (sumTwoApexEquiv ℤ (ContinuousMap.const Bool base) v ⟦true⟧) ∧
    sumTwoApexEquiv ℤ (ContinuousMap.const Bool base)
        ((sumTwoRight ℤ (ContinuousMap.const Bool base) (fun cc => MonoidAlgebra.of ℤ _
          (FundamentalGroup.fundamentalGroupMulEquivOfPath
            (PathConnectedSpace.somePath 1 (basepoint cc)) gen))).unop v) ⟦true⟧ =
      (hofibFinsuppRight ℤ ((ContinuousMap.const Bool base).comp (apexIncl ⟦true⟧)) _
        (MonoidAlgebra.of ℤ _ (FundamentalGroup.fundamentalGroupMulEquivOfPath
          (PathConnectedSpace.somePath 1
            (basepoint (apexPair (ContinuousMap.const Bool base) ⟦true⟧).2)) gen))).unop
        (sumTwoApexEquiv ℤ (ContinuousMap.const Bool base) v ⟦true⟧) ∧
    sumTwoBalancedEquiv ℤ (ContinuousMap.const Bool base)
        (sumTwoLeft ℤ (ContinuousMap.const Bool base) (fun cc => MonoidAlgebra.of ℤ _
          (FundamentalGroup.fundamentalGroupMulEquivOfPath
            (PathConnectedSpace.somePath 1 (basepoint cc)) gen)) v) ⟦true⟧ =
      balancedLeft ℤ ((ContinuousMap.const Bool base).comp (apexIncl ⟦true⟧)) _ _
        (hofibPath _ _ (apexFibrePoint (ContinuousMap.const Bool base) ⟦true⟧))
        (MonoidAlgebra.single (FundamentalGroup.fundamentalGroupMulEquivOfPath
          (PathConnectedSpace.somePath 1
            (basepoint (apexPair (ContinuousMap.const Bool base) ⟦true⟧).1)) gen) 1)
        (sumTwoBalancedEquiv ℤ (ContinuousMap.const Bool base) v ⟦true⟧) ∧
    sumTwoBalancedEquiv ℤ (ContinuousMap.const Bool base)
        ((sumTwoRight ℤ (ContinuousMap.const Bool base) (fun cc => MonoidAlgebra.of ℤ _
          (FundamentalGroup.fundamentalGroupMulEquivOfPath
            (PathConnectedSpace.somePath 1 (basepoint cc)) gen))).unop v) ⟦true⟧ =
      balancedRight ℤ ((ContinuousMap.const Bool base).comp (apexIncl ⟦true⟧)) _ _
        (hofibPath _ _ (apexFibrePoint (ContinuousMap.const Bool base) ⟦true⟧))
        (MonoidAlgebra.single (FundamentalGroup.fundamentalGroupMulEquivOfPath
          (PathConnectedSpace.somePath 1
            (basepoint (apexPair (ContinuousMap.const Bool base) ⟦true⟧).2)) gen) 1)
        (sumTwoBalancedEquiv ℤ (ContinuousMap.const Bool base) v ⟦true⟧) :=
  ⟨sumTwoApexEquiv_left_apply ℤ _ _ v ⟦true⟧, sumTwoApexEquiv_right_apply ℤ _ _ v ⟦true⟧,
    sumTwoBalancedEquiv_left ℤ _ _ v ⟦true⟧, sumTwoBalancedEquiv_right ℤ _ _ v ⟦true⟧⟩

/-- At the diagonal `S¹ → S¹ × S¹` (fibre at `(refl, 1, *)`), the actions on the balanced product
`ℤ[π₁ S¹] ⊗_{ℤ[π₁ S¹]} ℤ[π₁ S¹]` are additive and `ℤ`-linear in the acting element `g + 1`, `2g`
(`g` the generator), and `balancedComponentsEquiv` carries the action of `g + 1`, which is not a
loop class, to the action on `ℤ[π₀ F]`.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem balancedActions_diag (v : BalancedTensor ℤ diag base 1 basePath) :
    balancedLeft ℤ diag base 1 basePath (MonoidAlgebra.single gen 1 + MonoidAlgebra.single 1 1) =
      balancedLeft ℤ diag base 1 basePath (MonoidAlgebra.single gen 1) +
        balancedLeft ℤ diag base 1 basePath (MonoidAlgebra.single 1 1) ∧
    balancedRight ℤ diag base 1 basePath (MonoidAlgebra.single gen 1 + MonoidAlgebra.single 1 1) =
      balancedRight ℤ diag base 1 basePath (MonoidAlgebra.single gen 1) +
        balancedRight ℤ diag base 1 basePath (MonoidAlgebra.single 1 1) ∧
    balancedLeft ℤ diag base 1 basePath ((2 : ℤ) • MonoidAlgebra.single gen 1) =
      (2 : ℤ) • balancedLeft ℤ diag base 1 basePath (MonoidAlgebra.single gen 1) ∧
    balancedRight ℤ diag base 1 basePath ((2 : ℤ) • MonoidAlgebra.single gen 1) =
      (2 : ℤ) • balancedRight ℤ diag base 1 basePath (MonoidAlgebra.single gen 1) ∧
    balancedComponentsEquiv ℤ diag base 1 basePath (balancedLeft ℤ diag base 1 basePath
        (MonoidAlgebra.single gen 1 + MonoidAlgebra.single 1 1) v) =
      hofibFinsuppLeft ℤ diag base (MonoidAlgebra.single gen 1 + MonoidAlgebra.single 1 1)
        (balancedComponentsEquiv ℤ diag base 1 basePath v) ∧
    balancedComponentsEquiv ℤ diag base 1 basePath (balancedRight ℤ diag base 1 basePath
        (MonoidAlgebra.single gen 1 + MonoidAlgebra.single 1 1) v) =
      (hofibFinsuppRight ℤ diag base (MonoidAlgebra.single gen 1 + MonoidAlgebra.single 1 1)).unop
        (balancedComponentsEquiv ℤ diag base 1 basePath v) :=
  ⟨balancedLeft_add ℤ _ _ _ _ _ _, balancedRight_add ℤ _ _ _ _ _ _,
    balancedLeft_smul ℤ _ _ _ _ _ _, balancedRight_smul ℤ _ _ _ _ _ _,
    balancedComponentsEquiv_left_all ℤ _ _ _ _ _ v, balancedComponentsEquiv_right_all ℤ _ _ _ _ _ v⟩

end HomotopyGaugeTheory.SumTwoBimoduleSanity
