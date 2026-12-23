/-
Khovanov–Rozansky homology as a functor on links in boundaries of 4-balls: proof.
-/
import Canon.FoamCategories.Ball.Statements
import Canon.FoamCategories.Ball.Proofs.BallInputs
import Canon.FoamCategories.Ball.Proofs.MovieMaps

/-!
# Khovanov–Rozansky homology is functorial on linked balls

Comparisons in discs, the splitting of flat events and the staged loops of closed braids are
proved, so the functor on linked balls exists.

## Main results

* `FoamCat.exists_functor_ballCat_proved`: the theorem.
-/

open scoped Manifold ContDiff DirectSum
open CategoryTheory FloerLinks

noncomputable section

namespace FoamCat

attribute [local instance 10] TopCat.of.chartedSpace

/-- Khovanov–Rozansky homology is functorial on links in boundaries of 4-balls.

Route: as in the source, charts of a sphere minus a point are joined by paths
(`FloerLinks.Ball.hasChartPaths`), coordinates on the annulus exist
(`FloerLinks.Ball.hasCoordinates`) and the map does not depend on them
(`FloerLinks.Ball.isCoordinateFree`), by the blindness of link maps to loops of the point at
infinity round a component, which is the sweep-around property
(`FloerLinks.SphereLoops.sphereBlind_of_turnedArcs`), and to full turns
(`FloerLinks.Ball.forgetsTurns_linkFunctor`).  That property is read as in the source from sweeps
of closed braids that keep the degree at every standing crossing
(`FloerLinks.Sweep.hasStagedLoops`, `FloerLinks.Sweep.map_eq_id_of_isCarriedIsotopy`).
Functoriality in `ℝ³`, which the source cites from Ehrig–Tubbenhauer–Wedrich, is proved here as one
map for every movie (`FloerLinks.TwoColours.hasOneMovieMap`) by rigidity of tangle maps in discs.
Departures: the source takes flat sections over all charts, and here the value of the functor at a
linked ball is the homology in one chosen chart (`FloerLinks.Ball.homologyModule`), carried to
every other chart by the maps of chart paths, which agree
(`FloerLinks.Ball.isPathIndependent_of_blind`); evaluation at the chosen chart identifies the
two.  The source shows that a diffeomorphism fixed near both ends carries a cobordism to an isotopic
one, and here the change between two coordinates is joined to a map that moves only points away from
the surface (`FloerLinks.Ball.ShellFrame.agree_id`). -/
theorem exists_functor_ballCat_proved {N : ℕ} (hN : 2 ≤ N) (k : Type) [Field k] [CharZero k] :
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
  have hM : Ball.HasOneMovieMap N k := TwoColours.hasOneMovieMap hN
  have h := TopInputs.exists_ball_inputs hN hM fun n =>
    TwoColours.hasTurnedArcs hN (BallAssembly.hasLinkMaps hM) n
  BallAssembly.exists_functor_ballCat_of_inputs k hM h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

end FoamCat

end
