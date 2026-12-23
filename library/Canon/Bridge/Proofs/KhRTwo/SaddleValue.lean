/-
The value of a saddle on labelled states.
-/
import Canon.Bridge.Proofs.BarNatan.DrawnColour
import Canon.Bridge.Proofs.BarNatan.TwistEntries
import Canon.Bridge.Proofs.KhRTwo.SaddlePlaces
import Canon.Bridge.Proofs.KhRTwo.SaddledDiagram
import Canon.Bridge.Proofs.LevineZemke.SaddlePlaces
import Canon.Knot.BallSurface.Proofs.Khovanov.Steps

/-!
# The value of a saddle

The last link of a saddle step is the first after a saddle, and the value of the cobordism in
Bar-Natan's theory is the map of the saddle.

## Main results

* `KhRTwo.exists_value_of_isSaddleStep`.
-/

noncomputable section

open CategoryTheory Knot Set
open Canon.BarNatan (toKobUpToSign)
open Canon.LinkCobordism (drawnBracket)
open Canon.LinkHomology

namespace KhRTwo

variable {X Y : Σ P : Diagram.PD, P.Orientation} {F : Frame X} {G : Frame Y}
  {E : Knot.LinkCobordism F.link G.link} {s : Knot.MovieStep X Y}

/-- **Saddles on labelled states.**  The last link of a saddle step is the first after a saddle, and
in Bar-Natan's theory the cobordism has the map of the saddle as value. -/
theorem exists_value_of_isSaddleStep (hk : s.kind = .saddle) (h : IsSaddleStep F G E s) :
    ∃ (C : Canon.LinkDiagram) (b : C.SaddleBand) (L L' : Canon.Link) (_ : C.Drawing L)
      (_ : (C.saddle b).Drawing L') (pre : F.drawnDiagram.diagram.Relabelling C)
      (post : (C.saddle b).Relabelling G.drawnDiagram.diagram), IsSaddled pre post ∧
      ∃ ψ : drawnBracket F.drawnDiagram ⟶ drawnBracket G.drawnDiagram,
        E.toSlab.IsFormalValue F.toDrawing G.toDrawing ((toKobUpToSign ℤ).map ψ) ∧
          formalChains ℤ ψ = saddleMap pre post := by
  obtain ⟨A, T, a, c, C, b, L, L', V, V', pre, post,
    ⟨-, ha, hac, hc, hL, hL', hw₁, hw₂, hw₃⟩, hund, hA, hag, hFG, hoff, hF, hG, -⟩ :=
    h.exists_movie_places hk
  obtain ⟨ψ, hv, hψ⟩ :=
    TopologicalFour.BallSurfaces.exists_isFormalValue_and_formalChains ℤ hk h hund
  refine ⟨C, b, L, L', V, V', pre, post, ⟨hFG, fun y q p' hq hp' =>
    samePlace_or_of_isSaddleStep h hund hA hag hFG hoff hF hG hq hp', fun y q p' hq hp' => ?_⟩,
    ψ, hv, hψ⟩
  have k₁ : ∀ p, windingColour ⟨L, C, V⟩ (pre.point p) = windingColour F.drawnDiagram p :=
    hw₁.compat_windingColour ha (Icc_subset_Icc le_rfl (hac.trans hc).le) T.slice_zero hL
  obtain ⟨k₂, hends, hnew⟩ := hw₂.compat_windingColour hac (Icc_subset_Icc ha.le hc.le) hL hL'
  have k₃ : ∀ p, windingColour G.drawnDiagram (post.point p) =
      windingColour ⟨L', C.saddle b, V'⟩ p :=
    hw₃.compat_windingColour hc (Icc_subset_Icc (ha.trans hac).le le_rfl) hL' T.slice_one
  refine (k₃ p').trans (Eq.trans ?_ (k₁ q))
  rcases samePlace_or_of_isSaddleStep h hund hA hag hFG hoff hF hG hq hp' with hs | ⟨he, hs⟩
  · exact (windingColour_eq_of_samePlace (Z := ⟨L', C.saddle b, V'⟩) hs).symm.trans (k₂ _)
  · have hfirst := (congrArg (windingColour ⟨L', C.saddle b, V'⟩)
      (newEnds_eq_point (b := b))).trans (k₂ b.ends.1)
    have he' : windingColour ⟨L, C, V⟩ b.ends.1 = windingColour ⟨L, C, V⟩ (pre.point q) :=
      ((b.isEndPlace_iff _).1 he).elim
        (fun h => windingColour_eq_of_samePlace (Z := ⟨L, C, V⟩) h)
        fun h => hends.trans (windingColour_eq_of_samePlace (Z := ⟨L, C, V⟩) h)
    refine Eq.trans (((b.isSidePlace_iff _).1 hs).elim (fun h => ?_) fun h => ?_) he'
    · exact (windingColour_eq_of_samePlace (Z := ⟨L', C.saddle b, V'⟩) h).symm.trans hfirst
    · exact (windingColour_eq_of_samePlace (Z := ⟨L', C.saddle b, V'⟩) h).symm.trans
        (hnew.symm.trans hfirst)

end KhRTwo

end
