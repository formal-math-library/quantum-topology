/-
Diagrams whose signed complexes are free of a given rank, carried along moves.
-/
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.Dispatch
import Canon.Lemmas.FloerAnalysis.Diag.AnalyticDataExists
import Canon.Lemmas.FloerAnalysis.Grid.GridComparison

/-!
# Free groups of the levels

At generic paths every system and every level function of a marked diagram have free groups of
the levels of total rank `r`.  A diagram without blocked classes has this property with `r` the
number of its generators, and it passes along the relation of having the same groups of levels.

## Main results

* `FarFloer.LensSpace.HasFreeLevels.of_hasSameLineGroups`: the property is carried.
* `FarFloer.LensSpace.hasFreeLevels_of_forall_not_isBlockedClass`: diagrams without classes.
-/

open Set HeegaardFloer FloerAnalysis FloerAnalysis.BP FarFloer.Signs
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.LensSpace

/-- At generic paths every system and level function have free groups of the levels of total
rank `r`. -/
def HasFreeLevels (P : MarkedDiagram) (r : ℕ) : Prop :=
  ∀ A : AnalyticData P.1, A.HoldsForGenericPath fun J =>
    ∀ (o : CoherentOrientation {K | A.IsPath K} (torus (range ∘ P.1.lower))
        (torus (range ∘ P.1.upper))) (L : P.1.Generator → ℤ), P.1.IsLevel P.2 L →
      ∃ m : ℤ →₀ ℕ, (m.sum fun _ n => n) = r ∧
        ∀ b, Nonempty (lineGroup P.1 P.2 o J L b ≃+ (Fin (m b) → ℤ))

/-- **Free levels pass to a diagram whose systems have counterparts.** -/
theorem HasFreeLevels.of_hasSameLineGroups {P Q : MarkedDiagram} {r : ℕ}
    (hP : HasFreeLevels P r) (h : HasSameLineGroups P Q) : HasFreeLevels Q r := fun A' => by
  obtain ⟨A⟩ := Diag.nonempty_analyticData P.1
  obtain ⟨Good, Good', hG, ⟨t, ht, hd, hGood'⟩, hiso⟩ := h A A'
  obtain ⟨J, hJ, hfree⟩ :=
    Grid.exists_and_of_holdsForGenericPath A.toNearlySymmetricData hG (hP A)
  refine ⟨t, ht, hd, fun J' hJ' o' L' hL' => ?_⟩
  obtain ⟨o, L, κ, hL, hgroup⟩ := hiso J J'.1 hJ (hGood' J' hJ') o' L' hL'
  obtain ⟨m, hm, hmb⟩ := hfree o L hL
  refine ⟨Finsupp.equivMapDomain (Equiv.subRight κ) m, ?_, fun b => ?_⟩
  · rw [Finsupp.sum_equivMapDomain]
    exact hm
  · rw [Finsupp.equivMapDomain_apply, Equiv.subRight_symm_apply]
    exact ⟨(hgroup b).some.symm.trans (hmb (b + κ)).some⟩

/-- **A diagram without blocked classes has free levels**, as many as generators. -/
theorem hasFreeLevels_of_forall_not_isBlockedClass {D : PointedDiagram} {z : Finset D.Surface}
    {r : ℕ} (h : ∀ (x y : D.Generator) (φ : WhitneyClass (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) (x : SymmetricProductSpace D.Surface D.d) y),
        ¬ IsBlockedClass D z x y φ) (hr : Nat.card D.Generator = r) :
    HasFreeLevels ⟨D, z⟩ r := fun A => by
  classical
  have : Finite D.Generator := D.finite_generator
  have := Fintype.ofFinite D.Generator
  obtain ⟨t, ht, hd, -⟩ := A.holdsForGenericPath_forall
    (P := fun _ : Empty => fun _ => True) (fun e => e.elim)
  refine ⟨t, ht, hd, fun J _ o L _ => ⟨∑ x, Finsupp.single (L x) 1, ?_, fun b => ?_⟩⟩
  · rw [← Finsupp.sum_finsetSum_index (fun _ => rfl) fun _ _ _ => rfl]
    simp [← hr, Nat.card_eq_fintype_card]
  have hzero : o.signedDifferential J.1 (IsBlockedClass D z) {x | L x = b} = 0 := by
    refine Finsupp.lhom_ext fun x n => ?_
    simp [CoherentOrientation.signedDifferential, CoherentOrientation.signedCount, h]
  have hbot : (LinearMap.range (o.signedDifferential J.1 (IsBlockedClass D z)
      {x | L x = b})).submoduleOf
        (LinearMap.ker (o.signedDifferential J.1 (IsBlockedClass D z) {x | L x = b})) = ⊥ := by
    simp [hzero, Submodule.submoduleOf]
  have hcard : Fintype.card {x | L x = b} = (∑ x, Finsupp.single (L x) (1 : ℕ)) b := by
    simp [Finsupp.finsetSum_apply, Finsupp.single_apply, Fintype.card_subtype]
  exact ⟨((Submodule.quotEquivOfEqBot _ hbot).trans
    ((LinearEquiv.ofEq _ _ (LinearMap.ker_eq_top.2 hzero)).trans (Submodule.topEquiv.trans
      ((Finsupp.linearEquivFunOnFinite ℤ ℤ _).trans
        (LinearEquiv.funCongrLeft ℤ ℤ ((Fintype.equivFinOfCardEq hcard).symm)))))).toAddEquiv⟩

end FarFloer.LensSpace

end
