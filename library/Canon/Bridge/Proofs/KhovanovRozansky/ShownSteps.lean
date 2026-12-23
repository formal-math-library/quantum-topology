import Canon.Bridge.Proofs.BarNatan.BigonSides
import Canon.Bridge.Proofs.KhovanovRozansky.ReidemeisterDisc
import Canon.Bridge.Proofs.KhovanovRozansky.CircleClass
import Canon.Bridge.Proofs.KhovanovRozansky.IsotopyClass
import Canon.Bridge.Proofs.KhovanovRozansky.ReidemeisterMadeBy
import Canon.Bridge.Proofs.KhovanovRozansky.StepMaps

/-!
# The morphisms of steps shown by frames

Between the isomorphisms of the two homologies, the morphism of a Reidemeister step between frames
is its map.

## Main results

* `Knot.IsReidemeisterStep.isStepMap`: Reidemeister steps.
* `KhovanovRozansky.isStepMap_of_isShownBy`: shown steps, given the morphisms of saddles.
-/

noncomputable section

open CategoryTheory
open Canon.Bridge.KhovanovRozansky (homologyIso isMadeBy_discMatching_reidemeister
  isMadeBy_dress_inverse_reidemeister)
open scoped Manifold

namespace Knot

open _root_.KhovanovRozansky (IsStepMap frameClass isStepMap_of_dressed)

variable {X Y : Σ P : Diagram.PD, P.Orientation} {F : Frame X} {G : Frame Y} {n : ℕ} (hn : 0 < n)
  {E : LinkCobordism F.link G.link} {s : MovieStep X Y}

/-- The morphism of a Reidemeister step is its map. -/
theorem IsReidemeisterStep.isStepMap (hk : s.kind = .reidemeister)
    (hs : IsReidemeisterStep F G E s)
    (hshown : ∃ F G E, ((Movie.nil X).snoc s).Represents F [] G E) :
    IsStepMap n s ((homologyIso n X).inv ≫ frameClass hn F G E ≫ (homologyIso n Y).hom) := by
  obtain ⟨μ, V, V', h₀, h₁, hw, hμ⟩ := hs.exists_dressedStep hk
  exact isStepMap_of_dressed hn μ hshown hμ.1
    (fun hL _ _ _ _ _ _ _ _ _ _ h => isMadeBy_discMatching_reidemeister hμ hk
      (μ.hasOuterPoints_of_isSweptOut hw) hL h)
    (fun hL₀ _ _ _ _ _ _ _ _ _ _ h _ _ _ _ _ _ _ _ _ _ hL' hdisc =>
      isMadeBy_dress_inverse_reidemeister hμ.1 hk hL₀ h
        (isMadeBy_discMatching_reidemeister hμ hk (μ.hasOuterPoints_of_isSweptOut hw) hL₀ h) hL'
        (hdisc hk))
    fun ρ₀ χ ρ₁ hρ₀ hχ hρ₁ =>
      Canon.LinkHomology.KhovanovRozansky.cobordismClass_eq_of_matched_sweptOut hn
      (.refl _) h₀ h₁ hw hχ hρ₀ hρ₁

end Knot

namespace KhovanovRozansky

open Canon.Bridge.KhovanovRozansky (homologyIso)

/-- The morphism of a shown step is its map, when that of every saddle is the class of a dressed
saddle that underlies it. -/
theorem isStepMap_of_isShownBy {n : ℕ} (hn : 0 < n)
    (hsaddle : ∀ {X Y : Σ P : Diagram.PD, P.Orientation} (s : Knot.MovieStep X Y)
      (F : Knot.Frame X) (G : Knot.Frame Y) (E : Knot.LinkCobordism F.link G.link),
      s.kind = .saddle → Knot.IsSaddleStep F G E s → IsDressedClass s (frameClass hn F G E))
    {X Y : Σ P : Diagram.PD, P.Orientation} (s : Knot.MovieStep X Y) (F : Knot.Frame X)
    (G : Knot.Frame Y) (E : Knot.LinkCobordism F.link G.link) (h : s.IsShownBy F G E) :
    IsStepMap n s ((homologyIso n X).inv ≫ frameClass hn F G E ≫ (homologyIso n Y).hom) := by
  have hs : ∃ F G E, ((Knot.Movie.nil X).snoc s).Represents F [] G E :=
    ⟨F, G, E, (Knot.Movie.represents_single s F [] G E).2 ⟨rfl, h⟩⟩
  obtain ⟨F', G', E', h', he⟩ := exists_frameClass_eq_of_isShownBy hn h
  rw [he]
  unfold Knot.MovieStep.IsRealizedBy at h'
  cases hk : s.kind <;> rw [hk] at h'
  case reidemeister => exact Knot.IsReidemeisterStep.isStepMap hn hk h' hs
  all_goals refine isStepMap_of_isDressedClass hn hs ?_ (by rw [hk]; decide)
  · exact Knot.IsIsotopyStep.isDressedClass hn hk h'
  · exact Knot.IsBirthStep.isDressedClass hn hk h'
  · exact Knot.IsDeathStep.isDressedClass hn hk h'
  · exact hsaddle s F' G' E' hk h'

end KhovanovRozansky

end
