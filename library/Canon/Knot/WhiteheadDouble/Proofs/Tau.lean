/-
The invariant τ of the twice twisted positive Whitehead double of the trefoil: proof.
-/
import Canon.Grid.HatTau.Proofs
import Canon.Knot.WhiteheadDouble.Proofs.GridTau
import Canon.Knot.WhiteheadDouble.Statements
import Canon.KnotFloer.Tau.Proofs.GridAgreement
import Canon.Lemmas.Knot.TorusKnotTubeOrientation

/-!
# The invariant `τ` of the twice twisted positive double of the trefoil

The invariant `τ` of the knot filtration of the Heegaard Floer complex is the one of grid
diagrams, and the grid diagrams of such a double give `τ = 0`.

* `MixedLemmas.Knot.isTau_iff_isGridTau`: the two forms of `τ` agree on every knot.
* `Knot.isHatTau_whiteheadDouble_trefoil_proved`.
-/

open scoped Manifold

/-- **The Floer form and the grid form of `τ` agree**: for every oriented knot of the
three-sphere, the integers that are the invariant `τ` of the knot filtration of its Heegaard Floer
complex are those that every grid diagram of the knot gives. -/
theorem MixedLemmas.Knot.isTau_iff_isGridTau
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (m : ℤ) :
    KnotFloer.IsTau K m ↔ KnotFloer.IsGridTau K m :=
  KnotFloer.isTau_iff_isGridTau_of_agreement Grid.Diagram.exists_isHatTau_and_isTau_iff_proved m

namespace Knot

/-- **Hedden and Ording: `τ` vanishes on the 2-twisted positive Whitehead double of the trefoil.**

Route: Hedden and Ording compute the knot Floer homology of the 6-twisted double from a genus one
diagram by the method of Goda, Matsuda and Morifuji, take that of the untwisted double from
Eftekhary and that of the Hopf link from Ozsváth and Szabó, and pass to the 2-twisted double by the
skein exact sequences and the inequality for `τ` of crossing changes. Departure: none of this is
used; by the theorem of Manolescu, Ozsváth and Sarkar the invariant is that of grid diagrams
(`Grid.Diagram.exists_isHatTau_and_isTau_iff_proved`), which also gives its value on torus knots
(`KnotFloer.isTau_torusKnot_of_agreement`); every double, with either orientation, is presented by a
grid diagram of size eleven (`Knot.TrefoilDouble.codeGrid_presents`,
`Knot.TrefoilDouble.codeGridSwap_presents`), a certified cycle and cocycle show that the least level
of a class of its hat complex is `0` (`Knot.TrefoilDouble.hasHatCycle_codeGrid`), and by Cromwell's
theorem every diagram of the knot has classes in the same levels
(`Grid.Diagram.hasHatCycle_iff_of_presents`). -/
theorem isHatTau_whiteheadDouble_trefoil_proved (h : Int.gcd 2 3 = 1) :
    (∀ (p q : ℤ) (hpq : Int.gcd p q = 1), 0 < p → 0 < q →
      ∀ n : ℤ, KnotFloer.IsTau (torusKnot p q hpq) n ↔ 2 * n = (p - 1) * (q - 1)) ∧
    (∃ D : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      IsWhiteheadDouble (Manifold.sphereOrientation 3) (torusKnot 2 3 h) 2 true D) ∧
    ∀ D : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      IsWhiteheadDouble (Manifold.sphereOrientation 3) (torusKnot 2 3 h) 2 true D ∨
        IsWhiteheadDouble (Manifold.sphereOrientation 3) (torusKnot 2 3 h) 2 true D.reverse →
      (∀ n : ℤ, KnotFloer.IsTau D n ↔ n = 0) ∧ KnotFloer.IsGridTau D 0 := by
  have hagree {n : ℕ} := @Grid.Diagram.exists_isHatTau_and_isTau_iff_proved n
  refine ⟨fun p q hpq hp hq n => ?_, ?_, fun D hD => ?_⟩
  · obtain ⟨⟨m, hm, -⟩, hv⟩ := KnotFloer.isTau_torusKnot_of_agreement hagree p q hp hq hpq
    refine ⟨hv n, fun hn => ?_⟩
    rwa [show n = m by linarith [hv m hm]]
  · obtain ⟨T, hT, ho⟩ := TorusKnotTube.exists_isZeroFramed_preservesOrientation 2 3 h
    exact exists_tube_isWhiteheadDouble T hT ho
  · have h0 := MixedLemmas.Knot.isGridTau_zero_of_isWhiteheadDouble_trefoil h hD
    have h0' := (MixedLemmas.Knot.isTau_iff_isGridTau D 0).2 h0
    exact ⟨fun n => ⟨fun hn => (KnotFloer.existsUnique_isTau_of_agreement hagree).unique hn h0',
      fun hn => hn ▸ h0'⟩, h0⟩

end Knot
