/-
Stacked straight presentations present composites.
-/
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Composite.ClaspStraight
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Composite.Respeed
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Composite.StackedFilling
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.CircleLinkingExists
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.StackPresents
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Stacking.StackedDiagram
import Canon.Lemmas.FiniteTypeFoundations.Topology.LagrangianTangle
import Canon.Lemmas.FiniteTypeFoundations.Topology.Stack.StackedTubes

/-!
# Stacks present composites

The stack of a straight presentation of a tangle of `N`, a row of clasps and one of a tangle of
`M` presents a tangle of `N ∘ M`: the clasps with the lower cube fill a tangle dug evidently to a
composite which is `M`, as their exterior is a product, and the upper cube fills on top of it.

## Main results

* `FiniteTypeFoundations.stackPresents_of_inputs`: `StackPresents` from the product exterior of
  the clasps.
-/

open Set

noncomputable section

namespace FiniteTypeFoundations

/-- Reparametrising the top of the upper cobordism reparametrises that of a composite. -/
theorem Cobordism.IsComposite.reparametrise {g h f : ℕ} {M : Cobordism g h} {N : Cobordism h f}
    {P : Cobordism g f} (hP : IsComposite M N P) {H : standardSurface g ≃ₜ standardSurface g}
    (hH : ∀ x : standardSurface g, max |(x : Space) 0| |(x : Space) 1| = 1 → H x = x) :
    IsComposite (M.reparametrise H hH) N (P.reparametrise H hH) := by
  obtain ⟨i, j, hi, hj, hc, hm, ht, hb, hu, hd⟩ := hP
  refine ⟨i, j, hi, hj, hc, fun a b => ?_, fun x => ?_, fun x => ?_, fun p q e0 e1 e2 => ?_,
    fun p q e0 e1 e2 => ?_⟩
  · refine (hm a b).trans (exists_congr fun x => ?_)
    rw [M.reparametrise_bottom]
    exact Iff.rfl
  · rw [P.reparametrise_top, M.reparametrise_top]; exact ht (H x)
  · rw [P.reparametrise_bottom]; exact hb x
  · rw [P.reparametrise_side, M.reparametrise_side]; exact hu p q e0 e1 e2
  · rw [P.reparametrise_side]; exact hd p q e0 e1 e2

/-- **Stacks present composites**, given that the exterior of a row of clasps is a product with
the bottom read after an exchange of the based loops. -/
theorem stackPresents_of_inputs
    (hprod : ∀ g : ℕ, ∃ (H : standardSurface g ≃ₜ standardSurface g)
      (hH : ∀ x : standardSurface g, max |(x : Space) 0| |(x : Space) 1| = 1 → H x = x),
      (∀ (f : ℕ) (T : BottomTopTangle g f) (M : Cobordism g f) (j : C(M.carrier, T.carrier)),
        T.IsEvidentDig M j → T.Presents (M.reparametrise H hH)) ∧
      ∀ (C : Cobordism g g) (j : C(C.carrier, (claspBottomTop g).carrier)),
        (claspBottomTop g).IsEvidentDig C j →
          ∃ Φ : (Cobordism.identity g).carrier ≃ₜ C.carrier,
            (∀ x, Φ ((Cobordism.identity g).top x) = C.top x) ∧
            (∀ x, Φ ((Cobordism.identity g).bottom x) = C.bottom (H x)) ∧
            ∀ p, Φ ((Cobordism.identity g).side p) = C.side p) :
    StackPresents := by
  intro g f h k l M N TM TN SM SN LkM LkN DM DN DT x hTM hSM _ hDM hTN hSN _ hDN _ hrow
    hDMx hDNx
  obtain ⟨hDTt, hDTb, hDTp⟩ := hrow.presents
  obtain ⟨SC₀, hSC₀, hclasp⟩ := exists_isClaspTangle g
  obtain ⟨SM', hMiso, hMh, hSM'⟩ :=
    hSM.exists_respeed (H := 2) (α := 1) (β := 1) two_pos one_pos one_pos
  obtain ⟨SN', hNiso, hNh, hSN'⟩ :=
    hSN.exists_respeed (H := 4) (α := 1) (β := 1) four_pos one_pos one_pos
  obtain ⟨SC, hCiso, hCh, hSC⟩ := (isStraightPresentation_claspBottomTop hSC₀ hclasp).exists_respeed
    (H := 2) (α := 5 / 6) (β := 5 / 12) two_pos (by norm_num) (by norm_num)
  obtain ⟨hwM, hcM, KM, JM, δM, hδM, hTKM, hKM, hfM, hFM⟩ := hSM'
  obtain ⟨hwN, hcN, KN, JN, δN, hδN, hTKN, hKN, hfN, hFN⟩ := hSN'
  obtain ⟨hwC, hcC, KC, JC, δC, hδC, hTKC, hKC, hfC, hFC⟩ := hSC
  -- the evident cobordisms
  obtain ⟨H, hH, hpres, hprodC⟩ := hprod g
  obtain ⟨Hh, hHh, hpresh, -⟩ := hprod h
  obtain ⟨M', jM, hjM⟩ := TM.exists_isEvidentDig
  obtain ⟨N', jN, hjN⟩ := TN.exists_isEvidentDig
  obtain ⟨C, jC, hjC⟩ := (claspBottomTop g).exists_isEvidentDig
  have hMe : M.Equivalent (M'.reparametrise H hH) :=
    hTM.cobordism_equivalent (hpres f TM M' jM hjM)
  have hNe : N.Equivalent (N'.reparametrise Hh hHh) :=
    hTN.cobordism_equivalent (hpresh g TN N' jN hjN)
  -- the clasps over the lower cube
  obtain ⟨U, hU⟩ := Cobordism.exists_isComposite C M'
  obtain ⟨Φ, hΦt, hΦb, hΦs⟩ := hprodC C jC hjC
  have hUM : U.Equivalent M :=
    (hU.identity_of_product hH Φ hΦt hΦb hΦs).equivalent_of_identity_left.trans hMe.symm
  obtain ⟨n₁, e₁, SU, KU, JU, δU, hprod₁, hwU, hhU, hδU, hTKU, hKU, hfU, hst₁⟩ :=
    exists_stackedTubes SC SM' KC JC KM JM _ _ δC δM hwC hwM (hCh.trans hMh.symm) hδC hδM hcC
      hcM (fun j => by norm_num [ArcIndex.isTop]) hTKC hTKM hKC hKM hfC hfM
  obtain ⟨TU, jU, hjU, hFU⟩ := hst₁.exists_filling hTKC hTKM hFC hFM hjC hjM hU
  -- the upper cube over them
  obtain ⟨P, hP⟩ := Cobordism.exists_isComposite N' U
  obtain ⟨n, e₂, S, K, J, δ, hprod₂, -, -, -, hTK, -, -, hst₂⟩ :=
    exists_stackedTubes SN' SU KN JN KU JU _ _ δN δU hwN hwU
      (by rw [hNh, hhU, hCh]; norm_num) hδN hδU hcN
      (fun a => by rcases a with a | a <;> simp [ArcIndex.isTop])
      (fun j => by simp [ArcIndex.isTop]; norm_num) hTKN hTKU hKN hKU hfN hfU
  obtain ⟨TP, jP, hjP, hFP⟩ := hst₂.exists_filling hTKN hTKU hFN hFU hjN hjU hP
  have hTP : TP.Presents (P.reparametrise Hh hHh) := hpresh f TP P jP hjP
  have hcomp := hP.reparametrise hHh
  obtain ⟨Lk, hLk⟩ := exists_isCircleLinkingMatrix S
  have hS : IsSurgeryOn S TP := ⟨K, J, hTK, hFP⟩
  obtain ⟨D, m, D₂, c, c₂, e, hD, hs, hs₂, hpieces⟩ := exists_stackedDiagram hDN
    hSN.isSurgeryPresentation.hasStandardEnds (hDTp SC₀ hclasp) hclasp.hasStandardEnds hDM
    hSM.isSurgeryPresentation.hasStandardEnds (hDNx.trans hDTt.symm) (hDTb.trans hDMx.symm)
    hNiso hCiso hMiso hprod₁ hprod₂ hS.hasStandardEnds
  refine ⟨P.reparametrise Hh hHh, TP, n, S, Lk, D, m, D₂, c, c₂, e, ?_, fun hM hN =>
    hTP.isHomologyCube ((hN.of_equivalent hNe).of_isComposite hcomp (hM.of_equivalent hUM.symm)),
    hTP, hS, hLk, hD, hs, hs₂, hpieces⟩
  exact (CobordismClass.comp_mk hcomp).symm.trans
    (congrArg₂ CobordismClass.comp (Quot.sound hNe.symm) (Quot.sound hUM))

end FiniteTypeFoundations

end
