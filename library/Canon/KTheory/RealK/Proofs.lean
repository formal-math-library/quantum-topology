import Canon.KTheory.RealK.Statements
import Canon.Lemmas.FreeFermion.MomentumGroups

/-!
# Proof of periodicity of the groups of momentum space

The groups of momentum space are the phases of a point in the class of degree `q - d`.
-/

noncomputable section

namespace KTheory

open FreeFermion

/-- Bott periodicity of the table of topological phases.

Route: Kitaev combines Karoubi's isomorphism, in which the degree counts modulo `8`, with the (1,1)
periodicity of Real K-theory.  Departure: instead of these, the groups are groups of phases of
gapped Hamiltonians.  A coordinate of the ball is removed by the suspension isomorphism, proved with
the spectral localizer (`FreeFermion.suspEquiv`), and changes the degree of the class by one, modulo
`8` for real and modulo `2` for complex classes (`FreeFermion.realStep`, `FreeFermion.complexStep`).
So the groups are the phases of a point in the class of degree `q - d`
(`FreeFermion.nonempty_momentumKR`, `FreeFermion.nonempty_momentumK`).
-/
theorem momentum_periodicity_proved (q d q' d' : ℕ) :
    (((q : ℤ) - d ≡ (q' : ℤ) - d' [ZMOD 8]) →
      Nonempty (momentumKR q d ≃+ momentumKR q' d')) ∧
    (((q : ℤ) - d ≡ (q' : ℤ) - d' [ZMOD 2]) →
      Nonempty (momentumK q d ≃+ momentumK q' d')) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have e : ((q : ZMod 8) - d) = (q' : ZMod 8) - d' := by
      simpa using (ZMod.intCast_eq_intCast_iff _ _ 8).2 h
    obtain ⟨f⟩ := nonempty_momentumKR q d
    obtain ⟨g⟩ := nonempty_momentumKR q' d'
    exact ⟨f.trans ((congrPoint (congrArg realClass e)).trans g.symm)⟩
  · have e : ((q : ZMod 2) - d) = (q' : ZMod 2) - d' := by
      simpa using (ZMod.intCast_eq_intCast_iff _ _ 2).2 h
    obtain ⟨f⟩ := nonempty_momentumK q d
    obtain ⟨g⟩ := nonempty_momentumK q' d'
    exact ⟨f.trans ((congrPoint (congrArg complexClass e)).trans g.symm)⟩

end KTheory

end
