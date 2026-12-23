/-
Disjoint unions of two connected spin surfaces are decomposed for the spin values.
-/
import Canon.Bridge.Proofs.Bordism.EmptyEnds
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Assembly.Value
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Tube.Decomposed
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Tube.LevelCut
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Tube.SphereRelation
import Canon.Other.Proofs.TQFT.BHMV.UniversalConstruction.Proofs

/-!
# Decomposition of disjoint unions for the spin values

The plain relation between two balls and the neck holds for the values of `θ_p`.  With the forward
formula it gives the relation of spin vectors, and spin linked bordisms are cut at connected
levels, so a disjoint union of two connected spin surfaces is decomposed into connected ones.

## Main results

* `Canon.LinkedBordism.eta_mul_thetaValue_neck_comp`
* `BordismB.ExtendedSpinSurface.isDecomposed_tau`
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon.LinkedBordism

open SpinTQFT (neck balls)

/-- A closed linked bordism read with empty ends, when its surfaces are the empty one. -/
theorem apply_withEmptyEnds {θ : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty → ℂ}
    (hθ : ∀ {W W' : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty},
      W.IsEquivalent W' → θ W = θ W')
    {E : ExtendedSurface} [IsEmpty E.surface.carrier] (hE : E = ExtendedSurface.empty)
    {W : LinkedBordism E E} {W' : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty}
    (h : HEq W W') : θ W.withEmptySource.withEmptyTarget = θ W' := by
  subst hE
  obtain rfl := eq_of_heq h
  exact hθ ((withEmptyTarget_isEquivalent _).trans (withEmptySource_isEquivalent _))

/-- **Against every test two balls have `η` times the value of the neck**, for the values of
`θ_p` on bordisms with ends without points. -/
theorem eta_mul_thetaValue_neck_comp {p : ℕ} (hp : 3 ≤ p) {a : ℂˣ}
    (ha : IsPrimitiveRoot (a : ℂ) (2 * p))
    {θ : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty → ℂ}
    (hval : ∀ W, LinkedBordism.IsThetaValue p a W (θ W))
    (t : LinkedBordism SpinTQFT.sphereEnds.toOther
      BordismB.ExtendedSpinSurface.empty.toExtendedSurface.toOther) :
    LinkDiagram.so3Eta p a * θ (neck.comp t).withEmptySource.withEmptyTarget =
      θ (balls.comp t).withEmptySource.withEmptyTarget := by
  have hθ : ∀ {W W' : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty},
      W.IsEquivalent W' → θ W = θ W' := fun {W W'} h =>
    ((exists_bhmv_tqft_proved p hp a ha).1 W').unique ((hval W).of_isEquivalent h) (hval W')
  refine SpinTQFT.thetaValue_sphereRelation hp ha hval
    (fun A hA => (A.exists_pairFunctional hp ha).imp fun _ h => h.1)
    (fun S H x hH hx hS => bhmvSpace.vector_mem_linkSpan_of_reflTransGen
      (fun H H' n f g ψ h _ L hL =>
        WeightedBordism.vector_mem_linkSpan_of_isSurgeryAlong hp ha hval h L hL)
      H x (Bordism.reflTransGen_isSurgeryAlong _ _) hθ
      fun k => ⟨_, fun W => ((exists_bhmv_tqft_proved p hp a ha).1 _).unique (hval _)
        ((hval W).add_weight (LinkDiagram.bhmvKappa_ne_zero ha hp) k)⟩)
    (fun V => θ V.withEmptySource.withEmptyTarget) (fun W W' h => ?_) t
  exact apply_withEmptyEnds hθ BordismB.ExtendedSurface.toOther_empty h

end Canon.LinkedBordism

namespace BordismB.ExtendedSpinSurface

open Canon (SpinLinkedBordism LinkedBordism)
open Canon.SpinTQFT
open _root_.Canon.SpinModular (IsSpinRoot fermionColour)

/-- **The disjoint union of two connected spin surfaces is decomposed into connected ones for the
spin values**, if closed linked bordisms have the forward formula for the values of `θ_p`. -/
theorem isDecomposed_tau {r : ℕ} {a : ℂˣ} (ha : IsSpinRoot r a)
    {θ : LinkedBordism Canon.ExtendedSurface.empty Canon.ExtendedSurface.empty → ℂ}
    (hθ : ∀ W, LinkedBordism.IsThetaValue (2 * r) a W (θ W))
    (hF : ∀ W : LinkedBordism ExtendedSpinSurface.empty.toExtendedSurface.toOther
        ExtendedSpinSurface.empty.toExtendedSurface.toOther,
      W.HasForwardFormula (Z := fun M => tau r a (homMk M))
        (fun _ _ h => congrArg (tau r a) (homMk_eq_iff.2 h))
        (fun V => θ V.withEmptySource.withEmptyTarget) (fermionColour r))
    (P Q : ExtendedSpinSurface) (hP : ConnectedSpace P.toExtendedSurface.surface.carrier)
    (hQ : ConnectedSpace Q.toExtendedSurface.surface.carrier) :
    IsDecomposed (tau r a) (fun T => ConnectedSpace T.toExtendedSurface.surface.carrier)
      (P ⊗ Q) := by
  refine isDecomposed_pair (fun X hl f hf hin hout hreg hconn => ?_) (fun σ B hB => ?_) P Q hP hQ
  · obtain ⟨U, hU, n, m, -, -, h⟩ := X.exists_levelCut hl hf hin hout hreg hconn
    exact ⟨U, n, m, hU, h⟩
  · exact exists_vector_balls _ (tau r a) (fun _ => rfl)
      (fun V => θ V.withEmptySource.withEmptyTarget) (fermionColour r)
      (LinkedBordism.eta_mul_thetaValue_neck_comp
        (by have := Nat.le_of_dvd ha.pos ha.four_dvd; omega)
        (by rw [← mul_assoc]; exact ha.primitive) hθ) hF B hB

end BordismB.ExtendedSpinSurface

end
