/-
Functoriality on linked balls from one map for each movie and the facts about coordinates.
-/
import Canon.FoamCategories.Ball.Cobordism
import Canon.FoamCategories.Ball.Coordinates
import Canon.Lemmas.AdditionalLemmas.LinkedBalls.Proofs.Composites
import Canon.Lemmas.FloerLinks.Ball.Assembly
import Canon.Lemmas.FloerLinks.Ball.ChartLoop.Independence
import Canon.Lemmas.FloerLinks.Ball.CompositeExists
import Canon.Lemmas.FloerLinks.Ball.CoordChange.Agree
import Canon.Lemmas.FloerLinks.MovieDegree.Movie
import Canon.Lemmas.FloerLinks.Picture.Existence

/-!
# The functor on linked balls, assembled

Given one map for each movie, blindness of the maps to the point at infinity and to full turns,
coordinates, independence from coordinates and composites, the functor on linked balls and its
charts exist.

## Main results

* `FloerLinks.BallAssembly.exists_functor_ballCat_of_inputs`.
-/

open FoamCat Knot CategoryTheory
open scoped Manifold ContDiff DirectSum

noncomputable section

namespace FloerLinks.BallAssembly

variable {N : ℕ} {k : Type} [CommRing k]

/-- Every link has a picture, and a movie has its degree, so one map for each movie gives maps of
link cobordisms. -/
theorem hasLinkMaps (hM : Ball.HasOneMovieMap N k) : Ball.HasLinkMaps N k :=
  Ball.hasLinkMaps (fun _ L => Picture.nonempty_linkPicture L) hM (Ball.hasMovieDegree N k)

/-- The whole statement from the facts that remain. -/
theorem exists_functor_ballCat_of_inputs {N : ℕ} (k : Type) [Field k] [CharZero k]
    (hM : Ball.HasOneMovieMap N k)
    (hS : ∀ n, Lasagna.SphereBlind (Ball.linkFunctor (hasLinkMaps hM) n))
    (hT : ∀ n, Lasagna.ForgetsTurns (Ball.linkFunctor (hasLinkMaps hM) n))
    (hK : Ball.HasCoordinates) (hF : Ball.IsCoordinateFree N k)
    (hC : Ball.RespectsComposites N k) :
    (∀ (X Y Z : BallLink) (f : BallCobordism X Y) (g : BallCobordism Y Z),
      ∃ h : BallCobordism X Z, BallCobordism.IsComposite h f g) ∧
    (∀ (X Y Z : BallLink) (f f' : BallCobordism X Y) (g g' : BallCobordism Y Z)
      (h h' : BallCobordism X Z), f.Equivalent f' → g.Equivalent g' →
        BallCobordism.IsComposite h f g → BallCobordism.IsComposite h' f' g' → h.Equivalent h') ∧
    (∃ d : ℤ, ∀ (a b : ℕ) (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) a)
      (M : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) b),
      (Nonempty (LinkPicture L) ∧
        ∀ P : LinkPicture L, Function.Bijective (LinkKhR.eval (N := N) (k := k) P)) ∧
      (∃ (X : BallLink) (φ : _) (l : LinkChart X) (h : a = X.numComponents),
        l.IsStandard φ ∧ ∀ i t, l.link (Fin.cast h i) t = L i t) ∧
      ∀ S : Knot.LinkCobordism L M, (∃ g, ∀ g', IsKhRMap N k S g' ↔ g' = g) ∧
        ∀ g, IsKhRMap N k S g →
          (∀ p, ∀ x ∈ LinkKhR.part L p, g x ∈ LinkKhR.part M
            (p + (0, d * AlgebraicTopology.eulerCharacteristic S.surface))) ∧
          (∀ S', S.IsotopicB S' → IsKhRMap N k S' g) ∧
          ∀ c P (T : Knot.LinkCobordism M P) (U : Knot.LinkCobordism L P) h,
            @CategoryStruct.comp Knot.LinkCob _ ⟨a, L⟩ ⟨b, M⟩ ⟨c, P⟩ (Quot.mk _ S) (Quot.mk _ T) =
              Quot.mk _ U →
            IsKhRMap N k T h → IsKhRMap N k U (h.comp g)) ∧
    ∃ (F : BallCat ⥤ BigradedModule k)
      (Ψ : ∀ (X : BallLink) (c : LinkChart X),
        (⨁ d, (F.obj ⟨X⟩).part d) ≃ₗ[k] LinkKhR N k c.link),
      (∀ (X : BallLink) (p : X.space) (ψ : EuclideanSpace ℝ (Fin 3) → X.space),
        X.IsChart p ψ → ∃ c : LinkChart X, c.point = p ∧ c.toFun = ψ) ∧
      (∀ (X : BallLink) (c : LinkChart X) (d : ℤ × ℤ) (m : (F.obj ⟨X⟩).part d),
        Ψ X c (DirectSum.lof k _ (fun d => (F.obj ⟨X⟩).part d) d m) ∈ LinkKhR.part c.link d) ∧
      (∀ (X : BallLink) (c c' : LinkChart X),
        (∃ q χ, BallLink.IsChartPath c c' q χ) ∧
        ∀ q χ, BallLink.IsChartPath c c' q χ →
          (∃ φ : Knot.Link.Isotopy c.link c'.link, ∀ t, X.IsLinkInChart (χ t) (φ.toFun t)) ∧
          ∀ φ : Knot.Link.Isotopy c.link c'.link, (∀ t, X.IsLinkInChart (χ t) (φ.toFun t)) →
            (∃ S : Knot.LinkCobordism c.link c'.link, S.IsTrackOf φ) ∧
            ∀ S : Knot.LinkCobordism c.link c'.link, S.IsTrackOf φ →
              IsKhRMap N k S ((Ψ X c').toLinearMap.comp (Ψ X c).symm.toLinearMap)) ∧
      (∀ (X Y : BallLink) (f : BallCobordism X Y),
        Exists f.IsAnnulusChart ∧ (∀ q, Exists (IsSphereChart q)) ∧
        ∀ Θ, f.IsAnnulusChart Θ →
          (∃ j, (∀ p, f.embedding (j p) = Θ (p, 0)) ∧
            (Manifold.sphereOrientation 3).IsBoundary j X.orientation) ∧
          (∃ q, ∀ t ∈ Set.Icc (0 : ℝ) 1, Θ (q, t) ∉ f.surface.carrier) ∧
          ∀ q τ, IsSphereChart q τ → (∀ t ∈ Set.Icc (0 : ℝ) 1, Θ (q, t) ∉ f.surface.carrier) →
            ∃ (c : LinkChart X) (c' : LinkChart Y),
              f.embedding c.point = Θ (q, 0) ∧ (∀ x, f.embedding (c.toFun x) = Θ (τ x, 0)) ∧
              c'.point = Θ (q, 1) ∧ (∀ x, c'.toFun x = Θ (τ x, 1)) ∧
              (∃ S : Knot.LinkCobordism c.link c'.link, f.IsCobordismInCoordinates Θ τ S) ∧
              ∀ S : Knot.LinkCobordism c.link c'.link, f.IsCobordismInCoordinates Θ τ S →
                IsKhRMap N k S ((Ψ Y c').toLinearMap.comp
                  ((F.map (BallCat.homMk f)).toLinearMap.comp (Ψ X c).symm.toLinearMap))) ∧
      ∀ (X Y : BallLink) (c : LinkChart X) (c' : LinkChart Y) (φ φ'),
        c.IsStandard φ → c'.IsStandard φ' → ∀ S : Knot.LinkCobordism c.link c'.link,
          (∃ f : BallCobordism X Y, f.IsStandard φ φ' S) ∧
          ∀ f : BallCobordism X Y, f.IsStandard φ φ' S →
            IsKhRMap N k S ((Ψ Y c').toLinearMap.comp
              ((F.map (BallCat.homMk f)).toLinearMap.comp (Ψ X c).symm.toLinearMap)) :=
  ⟨fun _ _ _ f g => LinkedBall.exists_isComposite f g,
    fun _ _ _ _ _ _ _ _ _ => AdditionalLemmas.LinkedBalls.equivalent_of_isComposite,
    Ball.exists_unique_maps (fun _ L => Picture.nonempty_linkPicture L) hM
      (Ball.hasMovieDegree N k),
    Ball.exists_functor_and_charts (fun _ L => Picture.nonempty_linkPicture L) hM
      (Ball.hasMovieDegree N k) (Ball.isPathIndependent_of_blind _ hS hT) hK
      (Ball.respectsEquivalence_of_isCoordinateFree hF) hC⟩

end FloerLinks.BallAssembly

end
