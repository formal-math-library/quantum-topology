/-
The core fact about maps of movies from the elementary steps and a column theory.
-/
import Canon.FoamCategories.Ball.Proofs.MovieUnique
import Canon.Lemmas.FloerLinks.Picture.Proofs.DrawnSlices
import Canon.Lemmas.FloerLinks.PlanarStep.Proofs.Step

/-!
# One map for every cobordism between drawn links

Links in general position can be drawn and isotopy steps are planar events, so every cobordism
between drawn links has exactly one map of a movie once two drawings of one link are joined by a
map, the other elementary steps have maps, and some column theory with the local statements gives
the events their values.

## Main results

* `FloerLinks.MovieCoreAssembly.hasMovieMaps`: existence.
* `FloerLinks.MovieCoreAssembly.hasOneMovieMap`: the core fact.
-/

noncomputable section

open CategoryTheory FoamCat Knot

namespace FloerLinks.MovieCoreAssembly

variable {N : ℕ} {k : Type} [CommRing k]

/-- Every cobordism between drawn links has a map, from same-link maps, moves and Morse pieces. -/
theorem hasMovieMaps (hcyl : MovieExist.HasSameLinkMaps N k)
    (hstep : ∀ K, K ≠ .isotopy → MovieExist.HasStepMaps N k K) :
    MovieExist.HasMovieMaps N k := by
  refine MovieExist.hasMovieMaps_of_steps Picture.hasDrawnSlices hcyl fun K => ?_
  by_cases h : K = .isotopy
  · exact h ▸ PlanarStep.hasStepMaps_isotopy N k fun _ _ _ hP =>
      Picture.exists_drawnLink_of_isProjectionOf hP
  · exact hstep K h

variable {Θ : Canon.LinkCobordism.ColumnTheory (FoamKom N)}
  {read : ∀ X : DrawnLink, Θ.obj (MovieUnique.placed X) ≅ (⟨X.diagram⟩ : FoamKom N)}

/-- Exactly one map for each cobordism, given also the local statements and values of events. -/
theorem hasOneMovieMap (hcyl : MovieExist.HasSameLinkMaps N k)
    (hstep : ∀ K, K ≠ .isotopy → MovieExist.HasStepMaps N k K) (hΘ : Θ.IsLawful)
    (hsmall : ∀ ⦃X Y : Canon.DrawnDiagram⦄ (G : Canon.LinkCobordism X.link Y.link),
      G.IsFine → Θ.HasSmallValues G)
    (habsorb : ∀ ⦃X Y : Canon.DrawnDiagram⦄ (G : Canon.LinkCobordism X.link Y.link),
      G.IsFine → Θ.ColumnsAbsorb G)
    (hwindow : ∀ ⦃X Y : Canon.DrawnDiagram⦄ (G G' : Canon.LinkCobordism X.link Y.link), G.IsFine →
      G'.IsFine → Canon.LinkCobordism.WindowStep G G' →
        ∀ φ φ', Θ.HasValue G 0 X 1 Y φ → Θ.HasValue G' 0 X 1 Y φ' → φ = φ')
    (hev : MovieUnique.HasEventValues k Θ read) : Ball.HasOneMovieMap N k := fun X Y S =>
  let ⟨f, hf⟩ := hasMovieMaps hcyl hstep X Y S
  ⟨f, hf, fun _ hg => MovieUnique.movieMap_eq hΘ hsmall habsorb hwindow hev
    (LinkCobordism.SameFrames.refl S).isotopicB hg hf⟩

end FloerLinks.MovieCoreAssembly

end
