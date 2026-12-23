/-
The classes of admissible pulled tight curves have the expected homology.
-/
import Canon.Bridge.Proofs.BorderedFloer.CurveFloer.FiniteClass
import Canon.Bridge.Proofs.BorderedFloer.CurveFloer.ImmersedAnnulus
import Canon.Bridge.Proofs.BorderedFloer.CurveFloer.PeriodicClass
import Canon.Lemmas.BorderedFloer.CurvePairing.Independence

/-!
# Classes of admissible curves

The lifts of pulled tight curves are embedded lines.  If two such curves cross transversely and
bound no immersed annulus, a class without common period has the homology of the linked ends and a
class with one has a crossing and twice the kernel of its transport.

## Main statements

* `BorderedFloer.CurveFloer.hasClassHomology_of_isPulledTight`: both kinds of classes.
* `BorderedFloer.CurveFloer.nonempty_floerHomology_equiv_of_isImage`: independence of the position.
-/

noncomputable section

namespace BorderedFloer.CurveFloer

open CurvePosition PuncturedTorus CurvePairing

/-- The lifts of pulled tight curves are embedded. -/
theorem injective_lifts_of_isPulledTight {c c' : DecoratedCurve} (hc : c.IsPulledTight)
    (hc' : c'.IsPulledTight) (L : LiftedPair c.curve c'.curve) :
    Function.Injective L.lift₁ ∧ Function.Injective L.lift₂ := by
  obtain ⟨q, hq⟩ := L.exists_proj_lift₁
  obtain ⟨q', hq'⟩ := L.exists_proj_lift₂
  exact ⟨injective_lift_of_minimal hc L.isEquivariantCurve_lift₁ hq,
    injective_lift_of_minimal hc' L.isEquivariantCurve_lift₂ hq'⟩

/-- The classes of two pulled tight curves in admissible position have the expected homology. -/
theorem hasClassHomology_of_isPulledTight (c c' : DecoratedCurve)
    [Fintype (intersectionParameters c.curve c'.curve)] (hc : c.IsPulledTight)
    (hc' : c'.IsPulledTight) (htr : IsTransverse c.curve c'.curve)
    (hann : ¬ BoundsImmersedAnnulus c.curve c'.curve) (L : LiftedPair c.curve c'.curve) :
    HasClassHomology L := by
  classical
  obtain ⟨h₁, h₂⟩ := injective_lifts_of_isPulledTight hc hc' L
  refine ⟨fun g hg => ?_, fun g a hg ha₁ ha₂ => ?_⟩
  · rw [L.finrank_homology_classMatrix_eq_linkedEnds htr h₁ h₂ hg]
    split_ifs <;> simp
  · have hp₁ := LiftedPair.period_ne_one (L := L) hc.1
    have hp₂ := LiftedPair.period₂_ne_one (L := L) hc'.1
    have hne : (L.liftCrossings g).Nonempty :=
      L.nonempty_liftCrossings_of_fixer c.isImmersed.2.1 c'.isImmersed.2.1 c.isImmersed.2.2
        c'.isImmersed.2.2 h₁ h₂ hp₁ hp₂ hann (n := a) (hg ▸ AddSubgroup.mem_zmultiples a)
        fun e => ha₂ (by simp [e])
    exact L.finrank_homology_classMatrix_of_fixer_eq_zmultiples htr h₁ h₂ ha₁ ha₂ hg hne

/-- The intersection Floer homology of pulled tight collections in admissible position does not
depend on the position. -/
theorem nonempty_floerHomology_equiv_of_isImage {r r' : ℕ} {C D E : Fin r → DecoratedCurve}
    {C' D' E' : Fin r' → DecoratedCurve} (hD : ∀ c, (C c).IsImage id (D c))
    (hD' : ∀ c, (C' c).IsImage id (D' c)) (hE : ∀ c, (C c).IsImage id (E c))
    (hE' : ∀ c, (C' c).IsImage id (E' c)) (h : IsAdmissiblePair D D') (h' : IsAdmissiblePair E E') :
    Nonempty (bigonHomology D D' h ≃ₗ[ZMod 2] bigonHomology E E' h') :=
  CurvePairing.nonempty_floerHomology_equiv
    (fun c c' _ hc hc' htr hann L => hasClassHomology_of_isPulledTight c c' hc hc' htr hann L)
    hD hD' hE hE' h h'

/-- The intersection Floer homology of pulled tight collections in admissible position is the
homology of the morphisms from a type D structure of the contragredient of the first to one of the
second. -/
theorem finrank_floerHomology_eq_morphisms {r r' : ℕ} {D : Fin r → DecoratedCurve}
    {D' : Fin r' → DecoratedCurve} (hD : ∀ c, (D c).IsPulledTight)
    (hD' : ∀ c, (D' c).IsPulledTight) (h : IsAdmissiblePair D D') {G G' : Type*} [Fintype G]
    [DecidableEq G] [Fintype G'] [DecidableEq G'] {N : TypeD G} {N' : TypeD G'}
    (hN : IsTypeDOfCurves N (fun a => contragredient (D a)) (Homeomorph.refl (ℝ × ℝ)))
    (hN' : IsTypeDOfCurves N' D' (Homeomorph.refl (ℝ × ℝ))) :
    Module.finrank (ZMod 2) (bigonHomology D D' h) =
      Module.finrank (ZMod 2) (homology (morphismDiff N N')) :=
  CurvePairing.finrank_floerHomology_eq_of_isPulledTight
    (fun c c' _ hc hc' htr hann L => hasClassHomology_of_isPulledTight c c' hc hc' htr hann L)
    hD hD' h hN hN'

end BorderedFloer.CurveFloer
