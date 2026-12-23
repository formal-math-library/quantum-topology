/-
Rigidity over windows, from that over layered Morse windows.
-/
import Canon.FoamCategories.Ball.Proofs.HeldIsotopy

/-!
# Rigidity over windows

An isotopy window has no critical point, so the degree that is passed is zero and the inside at
the first time is rigid with that at the last where descending slices are.  What is left is the
layered Morse windows.

## Main definitions

* `FloerLinks.LocalMaps.HasLayeredRigidity`: rigidity over layered Morse windows.

## Main results

* `FloerLinks.LocalMaps.hasHeldRigidity`: **rigidity over isotopy and layered Morse windows.**
-/

noncomputable section

open CategoryTheory FoamCat Set Canon.LinkCobordism

namespace FloerLinks.LocalMaps

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

/-- Over a layered Morse window, the inside at the first time and that at the last, the ends on the
rim following the surface, are rigid in the degree that is passed. -/
def HasLayeredRigidity (N : ℕ) : Prop :=
  ∀ {L₀ L₁ : Canon.Link} {G : Canon.LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r a b : ℝ} {d e : ℤ},
    G.IsFine → G.IsGenericOver a univ → G.IsGenericOver b univ → G.IsLayeredWindow c r a b →
    (∀ p ∈ G.columnPiece c r a b, G.IsCriticalPoint p →
      d = 1 ∧ (IsLocalMinOn (fun q : Canon.SpaceTime => q.2) G.carrier p ∨
          IsLocalMaxOn (fun q : Canon.SpaceTime => q.2) G.carrier p) ∨
        d = -1 ∧ ¬ IsLocalMinOn (fun q : Canon.SpaceTime => q.2) G.carrier p ∧
          ¬ IsLocalMaxOn (fun q : Canon.SpaceTime => q.2) G.carrier p) →
    G.HasLocalDegree d c r a b e →
    ∀ {U V : Canon.DrawnDiagram}, G.IsSliceAt a U.link → G.IsSliceAt b V.link →
    ∀ {A₀ : Drawn U.link} {A : Drawn V.link} {E : GlFoam.DrawnDiagram} {o : ℝ × ℝ} {ρ : ℝ}
      {m₀ m : ℕ}, 0 < ρ → A₀.chart '' Canon.roundDisc o ρ = Canon.roundDisc c r →
      A.chart '' Canon.roundDisc o ρ = Canon.roundDisc c r →
      RimFollows G c r a b A₀ A →
      FitsDisc A₀.diagram (Canon.roundDisc o ρ) m₀ →
      (∀ x : Fin A₀.diagram.numCrossings, m₀ ≤ (x : ℕ) →
        FoamCat.corners A₀.diagram x ⊆ interior (Canon.roundDisc o ρ)) →
      TouchesRimAtEnds A₀.diagram (Canon.roundDisc o ρ) →
      TouchesRimAtEnds E (Canon.roundDisc o ρ) →
      TouchesRimAtEnds A.diagram (Canon.roundDisc o ρ) →
      AgreeOutside E A.diagram (Canon.roundDisc o ρ) m →
      SameInside A₀.diagram E (Canon.roundDisc o ρ) m₀ m →
        TangleMaps.IsRigidAt N E A.diagram (Canon.roundDisc o ρ) m ((1 - (N : ℤ)) * e)

variable {N : ℕ}

/-- **Rigidity over windows**, where descending slices are rigid, isotopy windows have spliced
columns and layered Morse windows are rigid. -/
theorem hasHeldRigidity (hC : HasComparisons N) (hL : HasLocalComparisons N)
    (hA : HasAdaptedDrawings) (hT : HasTangleAlgebra N) (hR : HasMissedRigidity N)
    (hM : HasMoveEquivs N) (hS : HasSplicedWindows)
    (hdesc : ∀ {W : Canon.DrawnDiagram} {c : ℝ × ℝ} {r : ℝ} {n : ℕ},
      W.link.DescendingArcs c r n → IsRigidSlice N W c r)
    (hlayer : HasLayeredRigidity N) : HasHeldRigidity N := by
  intro L₀ L₁ G c r a b d e hG hga hgb hkind hd he U V hU hV A₀ A E o ρ m₀ m hρ hdisc₀ hdisc
    hfollow hfit hplain hrim₀ hrimE hrim hag hin
  rcases hkind with hwin | hwin
  · obtain rfl : e = 0 := by
      rcases he with ⟨-, h⟩ | ⟨⟨p, hp, hpc⟩, -⟩
      exacts [h, absurd hpc (hwin.regular p hp)]
    exact isRigidAt_of_isIsotopyWindow hC hL hA hT hR hM hS hdesc hG hga hgb hwin hU hV hρ hdisc₀
      hdisc hfollow hfit hplain hrim₀ hrimE hrim hag hin
  · exact hlayer hG hga hgb hwin hd he hU hV hρ hdisc₀ hdisc hfollow hfit hplain hrim₀ hrimE hrim
      hag hin

end FloerLinks.LocalMaps

end
