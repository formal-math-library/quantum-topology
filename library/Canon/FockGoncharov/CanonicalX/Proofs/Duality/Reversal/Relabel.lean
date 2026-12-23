import Canon.FockGoncharov.CanonicalX.Proofs.Duality.IXFlip.CurveValue

/-!
# Points with the same curves on two graphs

A bijection between the pieces of the leaves of two points that preserves the edges, commutes
with following and with reversing the leaves and preserves the diagonal pieces and the corners
preserves the function of the curves.

## Main statements

* `ConjectureProofs.FGDuality.Reversal.curveValue_of_equiv`.
-/

namespace ConjectureProofs.FGDuality.Reversal

open FockGoncharov FockGoncharov.TrivalentRibbonGraph FockGoncharov.XTropicalPoint Function
open IXFlip (prod_image_pair_congr mem_closed_iff mem_initial_iff)

variable {E : Type*} [DecidableEq E] [Fintype E]

omit [DecidableEq E] [Fintype E] in
/-- The classes of two closed paths renamed edge end by edge end are equal only when the classes
of the paths are. -/
theorem routeClass_map_eq_iff (τ : Equiv.Perm (E × Bool))
    (hτ : ∀ d, τ (otherEnd d) = otherEnd (τ d)) (r s : List (E × Bool)) :
    routeClass (r.map τ) = routeClass (s.map τ) ↔ routeClass r = routeClass s := by
  have rot : ∀ r s : List (E × Bool), r.map τ ~r s.map τ ↔ r ~r s := fun r s =>
    ⟨fun h => by simpa [List.map_map, Function.comp_def] using h.map τ.symm, fun h => h.map τ⟩
  have hm : ∀ r : List (E × Bool),
      (r.map τ).reverse.map otherEnd = (r.reverse.map otherEnd).map τ := fun r => by
    simp [List.map_reverse, List.map_map, Function.comp_def, hτ]
  unfold routeClass
  simp only [Cycle.reverse_coe, Cycle.map_coe, Sym2.eq_iff, Cycle.coe_eq_coe, hm, rot]

variable {Γ Γ' : TrivalentRibbonGraph E} (l : XTropicalPoint Γ) (l' : XTropicalPoint Γ')

/-- **Points with the same curves.** A bijection of pieces that preserves the edges, commutes
with following and with reversing the leaves and preserves diagonal pieces and corners preserves
the function of the curves. -/
theorem curveValue_of_equiv {K : Type*} [Field K] (a : E → K)
    (Φ : (E × Bool) × ℤ ≃ (E × Bool) × ℤ) (τ : Equiv.Perm (E × Bool))
    (hfst : ∀ v, (Φ v).1 = τ v.1) (hτ : ∀ d, τ (otherEnd d) = otherEnd (τ d))
    (hedge : ∀ d, (τ d).1 = d.1) (hnext : ∀ v, l'.next (Φ v) = Φ (l.next v))
    (hrev : ∀ v, l'.rev (Φ v) = Φ (l.rev v))
    (hsw : ∀ v, l'.IsSwitch (Φ v) ↔ l.IsSwitch v)
    (hterm : ∀ v, cornerTerm Γ' a (Φ v) = cornerTerm Γ a v) :
    l'.curveValue a = l.curveValue a := by
  classical
  have hit : ∀ n v, l'.next^[n] (Φ v) = Φ (l.next^[n] v) := fun n v =>
    ((show Semiconj Φ l.next l'.next from fun v => (hnext v).symm).iterate_right n v).symm
  have hper : ∀ v, Φ v ∈ periodicPts l'.next ↔ v ∈ periodicPts l.next := fun v => by
    simp only [periodicPts, Set.mem_ofPred_eq, IsPeriodicPt, IsFixedPt, hit,
      Φ.injective.eq_iff]
  have hmin : ∀ v, minimalPeriod l'.next (Φ v) = minimalPeriod l.next v := fun v =>
    minimalPeriod_eq_minimalPeriod_iff.2 fun n => by
      simp only [IsPeriodicPt, IsFixedPt, hit, Φ.injective.eq_iff]
  have hroute : ∀ v, l'.route (Φ v) = (l.route v).map τ := fun v => by
    simp [XTropicalPoint.route, hmin, hit, hfst, List.map_map, Function.comp_def]
  have hclosed : l'.closed = l.closed.image Φ := by
    ext v
    obtain ⟨v, rfl⟩ := Φ.surjective v
    simp [mem_closed_iff, hsw, hper]
  have hmult : ∀ v, l'.mult (Φ v) = l.mult v := fun v => by
    unfold XTropicalPoint.mult
    rw [hclosed, Finset.filter_image, Finset.card_image_of_injective _ Φ.injective]
    congr 1
    refine Finset.filter_congr fun t _ => ?_
    rw [hroute, hroute, (List.map_injective_iff.2 τ.injective).eq_iff]
  have hcross : ∀ v, aCross a (Φ v).1.1 = aCross a v.1.1 := fun v => by
    simp only [aCross, hfst, hedge]
  have hstep : ∀ v, l'.stepMatrix a (Φ v) = l.stepMatrix a v := fun v => by
    simp only [stepMatrix, hsw, hcross, hterm]
  have htr : ∀ n v, l'.transport a (Φ v) n = l.transport a v n := fun n v => by
    simp only [XTropicalPoint.transport, hit, hstep]
  have hinit : l'.initial = l.initial.image Φ := by
    ext v
    obtain ⟨v, rfl⟩ := Φ.surjective v
    simp [mem_initial_iff, hsw, hrev, hit]
  have hlast : ∀ v, l'.lastTime (Φ v) = l.lastTime v := fun v => by
    simp only [XTropicalPoint.lastTime, hit, hsw]
  have hswl : ∀ v, l'.lastSwitch (Φ v) = Φ (l.lastSwitch v) := fun v => by
    simp only [XTropicalPoint.lastSwitch, hlast, hit]
  unfold XTropicalPoint.curveValue
  congr 1
  · refine prod_image_pair_congr (fun b b' => Φ b = b') ?_ ?_ ?_ ?_
    · exact fun b hb => ⟨Φ b, hclosed ▸ Finset.mem_image_of_mem Φ hb, rfl⟩
    · intro b' hb'
      rw [hclosed] at hb'
      exact Finset.mem_image.1 hb'
    · rintro b - c - _ - _ - rfl rfl
      rw [hroute, hroute, routeClass_map_eq_iff τ hτ]
    · rintro b - _ - rfl
      rw [hmin, htr, hmult]
  · refine prod_image_pair_congr (fun b b' => Φ b = b') ?_ ?_ ?_ ?_
    · exact fun b hb => ⟨Φ b, hinit ▸ Finset.mem_image_of_mem Φ hb, rfl⟩
    · intro b' hb'
      rw [hinit] at hb'
      exact Finset.mem_image.1 hb'
    · rintro b - c - _ - _ - rfl rfl
      simp only [hswl, hrev, Sym2.eq_iff, Φ.injective.eq_iff]
    · rintro b - _ - rfl
      rw [hlast, hswl, htr, hcross]

end ConjectureProofs.FGDuality.Reversal
