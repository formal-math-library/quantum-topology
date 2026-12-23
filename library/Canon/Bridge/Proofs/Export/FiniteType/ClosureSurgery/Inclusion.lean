import Canon.Bridge.Proofs.Export.FiniteType.ClosureSurgery.Basic
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Universal.ClosureClassMoves

/-!
# A split unit-framed strand keeps the presented manifolds

The new strand closes to a round circle inside the rest of the closure. Framed `±1` it is a blow-up,
and blow-ups are Kirby moves.

## Main results

* `Export.ClosureSurgery.presented_inclusion`
-/

noncomputable section

open Canon Canon.BraidGroup Function Set Metric
open scoped Manifold ContDiff

open private isIsotopic_of_isIsotopicMatching innerCircle innerDisc innerDisc_apply
  range_innerCircle curve_ne_innerDisc exists_splitClosure
  from Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Universal.ClosureClassMoves

namespace Export.ClosureSurgery

variable {n : ℕ}

/-- A split strand with the number `±1` presents the same manifolds. -/
theorem presented_inclusion (β : Canon.BraidGroup n) (φ : Fin n → ℤ) {ε : ℤ}
    (hε : ε = 1 ∨ ε = -1) :
    presented (Canon.BraidGroup.inclusion n.le_succ β) (Fin.snoc φ ε) = presented β φ := by
  obtain ⟨v, rfl⟩ := ofWord_surjective β
  obtain ⟨u, hc, hu, hm⟩ := exists_splitClosure v
  rw [← hu]
  set x : Fin (n + 1) → Fin (v.closedLink.snoc hc).numComponents :=
    Fin.lastCases (Fin.last v.closedLink.numComponents) fun p => (v.componentAt p).castSucc
  have hxl : x (Fin.last n) = Fin.last v.closedLink.numComponents := Fin.lastCases_last
  have hxp : ∀ p, x (Fin.castSucc p) = (v.componentAt p).castSucc := fun p =>
    Fin.lastCases_castSucc p
  have hx : Surjective x := fun i => by
    induction i using Fin.lastCases with
    | last => exact ⟨Fin.last n, hxl⟩
    | cast i =>
      obtain ⟨p, rfl⟩ := v.componentAt_surjective i
      exact ⟨p.castSucc, hxp p⟩
  -- two framed closures related by a blow-up, for numbers given on the components
  have key : ∀ a : Fin v.closedLink.numComponents → ℤ, (∀ p, a (v.componentAt p) = φ p) →
      presented (ofWord u) (Fin.snoc φ ε) = presented (ofWord v) φ := by
    intro a ha
    obtain ⟨ξ, hξ, hn⟩ := SpatialFramedLink.exists_framingNumber_eq_apply (v.closedLink.snoc hc)
      (Fin.snoc (α := fun _ => ℤ) a ε)
    have hcur : ∀ k, (v.closedLink.snoc hc).curve k.castSucc = v.closedLink.curve k := fun k =>
      Fin.snoc_castSucc (α := fun _ => ℝ → EuclideanSpace ℝ (Fin 3)) ..
    have hξ' : ∀ k, IsFraming (v.closedLink.curve k) (ξ k.castSucc) := fun k =>
      hcur k ▸ hξ k.castSucc
    set B : SpatialFramedLink := ⟨v.closedLink.snoc hc, ξ, hξ⟩
    set A : SpatialFramedLink := ⟨v.closedLink, fun k => ξ k.castSucc, hξ'⟩
    have hAn : ∀ k, A.framingNumber k = a k := fun k => by
      refine SpatialFramedLink.framingNumber_eq_of_hasPushOffLinking A k ?_
      have := SpatialFramedLink.hasPushOffLinking_framingNumber B k.castSucc
      rwa [hcur, show B.framingNumber k.castSucc = a k from (hn _).trans (Fin.snoc_castSucc ..)]
        at this
    have hblow : A.IsBlowUp B := by
      refine SpatialFramedLink.isBlowUp_of_disc finSuccEquivLast.symm (fun k => ?_)
        (innerDisc n).contDiff (fun z _ => ?_) ?_ ?_
        (fun z hz k t => curve_ne_innerDisc v k t hz) ?_
      · erw [finSuccEquivLast_symm_some]
        exact ⟨hcur k, rfl⟩
      · rw [(innerDisc n).fderiv]
        intro a b h
        simp [innerDisc_apply, Real.exp_ne_zero] at h
        exact Complex.ext h.1 h.2
      · intro a _ b _ h
        simp [innerDisc_apply, Real.exp_ne_zero] at h
        exact Complex.ext h.1 h.2
      · erw [finSuccEquivLast_symm_none,
          show B.curve (Fin.last _) = innerCircle n from
            Fin.snoc_last (α := fun _ => ℝ → EuclideanSpace ℝ (Fin 3)) ..]
        exact range_innerCircle
      · erw [finSuccEquivLast_symm_none,
          show B.framingNumber (Fin.last _) = ε from (hn _).trans (Fin.snoc_last ..)]
        exact hε
    obtain ⟨hg, hl⟩ := v.exists_isLabelledClosure_closedLink
    obtain ⟨hg', hl'⟩ := u.exists_isLabelledClosure_closedLink
    obtain ⟨e, -, -, -, he⟩ := id hm
    obtain ⟨w, hw, hwn⟩ := SpatialFramedLink.exists_framingNumber_eq_apply u.closedLink fun j =>
      Fin.snoc (α := fun _ => ℤ) a ε (e.symm j)
    have hwφ : ∀ p, SpatialFramedLink.framingNumber ⟨u.closedLink, w, hw⟩ (u.componentAt p) =
        Fin.snoc (α := fun _ => ℤ) φ ε p := fun p => by
      rw [hwn, ← he, e.symm_apply_apply]
      induction p using Fin.lastCases <;> simp [hxl, hxp, ha]
    have hB : B.IsIsotopic ⟨u.closedLink, w, hw⟩ :=
      isIsotopic_of_isIsotopicMatching hm hx fun p => by
        rw [hwφ]
        refine (hn _).trans ?_
        induction p using Fin.lastCases <;> simp [hxl, hxp, ha]
    refine (presented_eq_of_isKirbyEquivalent (L := u.closedLink) hl' hwφ (L' := v.closedLink) hl
      (v' := fun k => ξ k.castSucc) (hv' := hξ') (fun p => (hAn _).trans (ha p)) ?_)
    refine .trans _ B _ (.symm _ _ (.rel _ _ ?_)) (.symm _ _ (.rel _ _ ?_))
    · exact .inl hB.isIsotopicUnoriented
    · exact .inr (.inl hblow)
  by_cases hφ : ∀ p, φ (toPerm (ofWord v) p) = φ p
  · refine key (fun i => φ (surjInv v.componentAt_surjective i)) fun p => ?_
    have hsame := (v.componentAt_eq_iff _ _).1
      (surjInv_eq v.componentAt_surjective (v.componentAt p))
    obtain ⟨i, -, hi⟩ := hsame.exists_pow_eq'
    have hfix : ∀ (j : ℕ) q, φ ((toPerm (ofWord v) ^ j) q) = φ q := fun j => by
      induction j with
      | zero => simp
      | succ j ih => intro q; rw [pow_succ', Equiv.Perm.mul_apply, hφ, ih]
    exact (hfix i _).symm.trans (congrArg φ hi)
  · push Not at hφ
    obtain ⟨p, hp⟩ := hφ
    rw [presented_eq_empty hp, presented_eq_empty (p := p.castSucc) (by
      rw [hu, toPerm_inclusion_castSucc]
      simpa using hp)]

end Export.ClosureSurgery

end
