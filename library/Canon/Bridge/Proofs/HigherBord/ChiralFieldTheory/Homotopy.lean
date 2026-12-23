import Canon.Bridge.Proofs.HigherCat.Completion.Extension

/-!
# Natural homotopies of maps of functors on Segal's category

## Main results

* `HigherCat.Bridge.exists_naturalHomotopy`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory
open Canon (mapSpace)

namespace HigherCat.Bridge

variable {n : ℕ}

/-- Maps to a fibrant functor in one component of the mapping space are joined by a natural
homotopy. -/
theorem exists_naturalHomotopy {R T : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} {f g : R ⟶ T}
    (hT : Canon.IsInjectivelyFibrant (toGammaSpace T))
    (h : SSet.π₀.mk (mapSpace.ofHom (toGammaSpaceMap f)) =
      SSet.π₀.mk (mapSpace.ofHom (toGammaSpaceMap g))) :
    ∃ H : R ⋙ (Functor.whiskeringRight _ _ _).obj (tensorRight (Δ[1] : SSet.{u})) ⟶ T,
      ∀ m K, SSet.ι₀ ≫ (H.app m).app K = (f.app m).app K ∧
        SSet.ι₁ ≫ (H.app m).app K = (g.app m).app K := by
  obtain ⟨H₀, h₀, h₁⟩ := mapSpace.exists_homotopy_of_π₀_eq hT h
  let ε : toGammaSpace (R ⋙ (Functor.whiskeringRight _ _ _).obj (tensorRight (Δ[1] : SSet.{u}))) ≅
      toGammaSpace R ⋙ tensorRight (Δ[1] : SSet.{u}) :=
    NatIso.ofComponents (fun _ => Iso.refl _) fun φ =>
      (Category.comp_id _).trans (Eq.trans (comp_whiskerRight _ _ _).symm (Category.id_comp _).symm)
  obtain ⟨H, hH⟩ := exists_toGammaSpaceMap_eq (ε.hom ≫ H₀)
  have e : ∀ (m : SegalGamma) K, (H.app m).app K = H₀.app (Canon.SegalGamma.mk m, K) :=
    fun m K => (congrArg (fun t => t.app (Canon.SegalGamma.mk m, K)) hH).trans (Category.id_comp _)
  exact ⟨H, fun m K => ⟨(congrArg (SSet.ι₀ ≫ ·) (e m K)).trans (h₀ (Canon.SegalGamma.mk m, K)),
    (congrArg (SSet.ι₁ ≫ ·) (e m K)).trans (h₁ (Canon.SegalGamma.mk m, K))⟩⟩

end HigherCat.Bridge
