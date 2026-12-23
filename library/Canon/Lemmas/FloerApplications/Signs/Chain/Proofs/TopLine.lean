/-
Lemmas only: the signed complexes of the greatest level, from one generator there to the torus
diagram of the knot.
-/
import Canon.Lemmas.FloerApplications.Signs.Chain.Proofs.BlockedClass
import Canon.Lemmas.FloerApplications.Signs.FreeTop.Proofs.Chain
import Canon.Lemmas.FloerAnalysis.HS.QuadrupleChoice

/-!
# A line at the greatest level

The complex of a level of a marked diagram counts the rigid discs of the blocked classes.  Where
one generator has the greatest level the complexes above it are zero and its own has homology `ℤ`,
whatever the system.  If moves keep this property, so has the torus diagram of every presentation
of a knot with such a doubly pointed diagram, and with it come the levels and signs of one path.

## Main results

* `FarFloer.Signs.hasTopLine_of_hasSingleTop`: one generator of greatest level has it.
* `FarFloer.Signs.hasTopLine_torusDiagram`: the torus diagram has it, if moves keep it.
-/

open Set Function HeegaardFloer FloerAnalysis FloerAnalysis.BP FloerAnalysis.Orientation
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.Signs

/-- **One generator of greatest level**: nothing lives above it and it spans the homology of its
own level, for every system of orientations. -/
theorem hasTopLine_of_hasSingleTop (P : MarkedDiagram) (hR : IsRigid P.1 P.2)
    (htop : HasSingleTop P.1 P.2) : HasTopLine P := by
  obtain ⟨D, z⟩ := P
  obtain ⟨L, hL, x, hx⟩ := htop
  intro A
  obtain ⟨o⟩ := nonempty_pointedOrientation A
  refine FloerAnalysis.HS.holdsForGenericPath_of_forall A fun J =>
    ⟨o, L, L x, hL, fun b hb => ?_, ?_⟩
  · have : IsEmpty ↥{y | L y = b} := ⟨fun y => by
      have hy : L y.1 = b := y.2
      rcases eq_or_ne y.1 x with h | h
      · rw [h] at hy; omega
      · have := hx _ h; omega⟩
    exact Submodule.Quotient.subsingleton_iff.2 (Subsingleton.elim _ _)
  let : Unique ↥{y | L y = L x} :=
    { default := ⟨x, rfl⟩
      uniq := fun y => Subtype.ext (by_contra fun h =>
        (hx _ h).ne (show L y.1 = L x from y.2)) }
  set δ := o.signedDifferential J (IsBlockedClass D z) {y | L y = L x} with hδ
  have h0 : δ = 0 := Finsupp.lhom_ext fun y c => by
    obtain rfl := Unique.eq_default y
    have hc : o.signedCount J x x (IsBlockedClass D z x x) = 0 :=
      finsum_eq_zero_of_forall_eq_zero fun φ => if_neg (not_isBlockedClass_self hR x φ)
    rw [LinearMap.zero_apply, hδ]
    unfold CoherentOrientation.signedDifferential
    rw [Finsupp.linearCombination_single, finsum_unique]
    show c • Finsupp.single _ (o.signedCount J x x (IsBlockedClass D z x x)) = 0
    rw [hc, Finsupp.single_zero, smul_zero]
  have hbot : (LinearMap.range δ).submoduleOf (LinearMap.ker δ) = ⊥ := by
    rw [h0, LinearMap.range_zero, Submodule.submoduleOf, Submodule.comap_bot,
      Submodule.ker_subtype]
  exact ⟨((Submodule.quotEquivOfEqBot _ hbot).trans ((LinearEquiv.ofEq _ _
    (by rw [h0, LinearMap.ker_zero])).trans (Submodule.topEquiv.trans
      (Finsupp.uniqueLinearEquiv ℤ ℤ (default : ↥{y | L y = L x}))))).toAddEquiv⟩

/-- **The torus diagram.**  If moves keep a line at the greatest level and some doubly pointed
diagram of the knot has one generator of greatest level, the torus diagram of the transpose of
every presentation has a line at the greatest level. -/
theorem hasTopLine_torusDiagram (hmove : IsKeptByRigidMoves fun P _ => HasTopLine P)
    (K : Knot.Link (𝓡 3) ThreeSphere 1) (D' : PointedDiagram) (z' : Fin D'.k → D'.Surface)
    (hk' : D'.k = 1) (hK' : D'.IsKnotDiagramOf (Manifold.sphereOrientation 3) z' K)
    (hD' : D'.IsAdmissible) (htop : HasSingleTop D' (Set.finite_range z').toFinset) {m : ℕ}
    {G₀ : _root_.Grid.Diagram (m + 1)} (hG : G₀.Presents K) :
    HasTopLine ⟨Grid.torusDiagram G₀.transpose (Nat.succ_ne_zero m),
      Grid.blackPoints G₀.transpose⟩ :=
  holds_torusDiagram_of_hasSingleTop hmove (fun P hR _ h => hasTopLine_of_hasSingleTop P hR h)
    K D' z' hk' hK' hD' htop hG

end FarFloer.Signs

end
