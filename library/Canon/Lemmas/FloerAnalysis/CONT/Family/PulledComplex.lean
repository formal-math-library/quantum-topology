/-
The hat differential of the image of a diagram for a path that a diffeomorphism intertwines.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Family.Matching
import Canon.Lemmas.HeegaardFloer.GradingTransport

/-!
# The differential of an image diagram

Let `h` be an orientation preserving diffeomorphism of the surface and `Φ` a diffeomorphism of
the symmetric products that is entrywise `h` on the two tori and carries every Whitney disc to
one homotopic to its entrywise image.  Then `Φ` matches the classes as `h` does, so with the
indices and multiplicities, and a path and the path it is carried to have the same differential.

## Main results

* `FloerAnalysis.PointedDiagram.matchesDisks_pushforward_of_intertwines`: the discs are matched.
* `FloerAnalysis.PointedDiagram.hatDifferential_pushforward_of_intertwines`: the conjugacy.
-/

open scoped Manifold ContDiff Topology
open Set Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis.SymFamily

noncomputable section

namespace FloerAnalysis.PointedDiagram

variable (D : PointedDiagram) {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T]
  [RiemannSurface T] [Nonempty T] (h : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T)
  (hh : IsOrientationPreservingOn h univ)
  {Φ : SymmetricProductSpace D.Surface D.d ≃ₘ^∞⟮𝓘(ℝ, Fin D.d → ℂ), 𝓘(ℝ, Fin D.d → ℂ)⟯
    SymmetricProductSpace T D.d}

/-- **The discs are matched.**  A diffeomorphism of the symmetric products that is entrywise `h`
on the tori and homotopic to it on Whitney discs matches the classes as `h` does, with their
indices and their numbers of discs of a path and of the path it is carried to. -/
theorem matchesDisks_pushforward_of_intertwines
    (hA : ∀ s ∈ torus (range ∘ D.lower), Φ s = symmetricHomeomorph h s)
    (hB : ∀ s ∈ torus (range ∘ D.upper), Φ s = symmetricHomeomorph h s)
    (hΦ : ∀ (x y : D.Generator)
      (u : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)),
      IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
          (x : SymmetricProductSpace D.Surface D.d) y u →
        ((Φ.toHomeomorph : C(_, _)).comp u).HomotopicWith
          ((symmetricMap h).comp u)
          (IsWhitneyDisk (torus (range ∘ (D.pushforward h hh).lower))
            (torus (range ∘ (D.pushforward h hh).upper))
            (symmetricHomeomorph h x.1) (symmetricHomeomorph h y.1)))
    {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    {J' : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace T D.d)}
    (hJ : ModuliTransport.Intertwines Φ J J') :
    ComplexTransport.MatchesDisks (q := SymmetricProductSpace.mk) (q' := SymmetricProductSpace.mk)
      (a := range ∘ D.lower) (b := range ∘ D.upper) (a' := range ∘ (D.pushforward h hh).lower)
      (b' := range ∘ (D.pushforward h hh).upper) (J := J) (J' := J')
      (g := D.pushGenerator h hh) (E := fun x y => D.pushClass h hh x.1 y.1) := by
  have hgo : ∀ (c : Fin D.d → Circle → D.Surface),
      (∀ s ∈ torus (range ∘ c), Φ s = symmetricHomeomorph h s) →
      MapsTo Φ.toHomeomorph (torus (range ∘ c)) (torus (range ∘ fun i => h ∘ c i)) ∧
        MapsTo Φ.toHomeomorph.symm (torus (range ∘ fun i => h ∘ c i)) (torus (range ∘ c)) := by
    refine fun c hc => ⟨fun s hs => ?_, fun s hs => ?_⟩
    · show Φ s ∈ _
      rw [hc s hs]
      exact D.mapsTo_push h c hs
    · show Φ.symm s ∈ _
      have h1 := D.mapsTo_push_symm h c hs
      have h2 : Φ.symm s = (symmetricHomeomorph h).symm s := Φ.toEquiv.symm_apply_eq.2
        (((hc _ h1).trans ((symmetricHomeomorph h).apply_symm_apply s)).symm)
      rwa [h2]
  have hmatch : ∀ (x y : D.Generator) φ,
      (PlaneModel.whitneyClassEquiv Φ.toHomeomorph (hgo _ hA).1 (hgo _ hB).1
        (hgo _ hA).2 (hgo _ hB).2 (hA _ x.2.1) (hA _ y.2.1)) φ = D.pushClass h hh x.1 y.1 φ := by
    rintro x y ⟨u⟩
    exact Quot.sound (hΦ x y u.1 u.2)
  refine fun x y φ => ⟨fun μ => D.isMaslovIndex_pushClass_iff h hh x y φ μ, ?_⟩
  refine (congrArg (fun ψ => (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J'
    (torus (range ∘ (D.pushforward h hh).lower)) (torus (range ∘ (D.pushforward h hh).upper))
    (symmetricHomeomorph h x.1) (symmetricHomeomorph h y.1) ψ).ncard) (hmatch x y φ).symm).trans ?_
  exact PlaneModel.ncard_unparametrizedModuli_whitneyClassEquiv Φ
    (hgo _ hA).1 (hgo _ hB).1 (hgo _ hA).2 (hgo _ hB).2 hJ (hA _ x.2.1) (hA _ y.2.1) φ

/-- **The differentials are conjugate.**  A diffeomorphism of the symmetric products that is
entrywise `h` on the tori and homotopic to it on Whitney discs carries the differential of a path
to that of the path it is carried to. -/
theorem hatDifferential_pushforward_of_intertwines
    (hA : ∀ s ∈ torus (range ∘ D.lower), Φ s = symmetricHomeomorph h s)
    (hB : ∀ s ∈ torus (range ∘ D.upper), Φ s = symmetricHomeomorph h s)
    (hΦ : ∀ (x y : D.Generator)
      (u : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)),
      IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
          (x : SymmetricProductSpace D.Surface D.d) y u →
        ((Φ.toHomeomorph : C(_, _)).comp u).HomotopicWith
          ((symmetricMap h).comp u)
          (IsWhitneyDisk (torus (range ∘ (D.pushforward h hh).lower))
            (torus (range ∘ (D.pushforward h hh).upper))
            (symmetricHomeomorph h x.1) (symmetricHomeomorph h y.1)))
    {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    {J' : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace T D.d)}
    (hJ : ModuliTransport.Intertwines Φ J J') (v : D.Generator →₀ ZMod 2) :
    (D.pushforward h hh).hatDifferential J'
        (Finsupp.domLCongr (R := ZMod 2) (D.pushGenerator h hh) v) =
      Finsupp.domLCongr (R := ZMod 2) (D.pushGenerator h hh) (D.hatDifferential J v) := by
  have hmult : ∀ i, ComplexTransport.MatchesMultiplicity (q := SymmetricProductSpace.mk)
      (q' := SymmetricProductSpace.mk) (a := range ∘ D.lower) (b := range ∘ D.upper)
      (a' := range ∘ (D.pushforward h hh).lower) (b' := range ∘ (D.pushforward h hh).upper)
      (g := D.pushGenerator h hh)
      (fun x y => D.pushClass h hh x.1 y.1) (D.w i) ((D.pushforward h hh).w i) := fun i x y φ n =>
    D.isClassMultiplicity_pushClass_iff h hh x.1 y.1 φ (D.w i) n
  exact ComplexTransport.hatFloerDifferential_domLCongr_of_matchesDisks
    (q := SymmetricProductSpace.mk) (q' := SymmetricProductSpace.mk) (a := range ∘ D.lower)
    (b := range ∘ D.upper) (a' := range ∘ (D.pushforward h hh).lower)
    (b' := range ∘ (D.pushforward h hh).upper) (g := D.pushGenerator h hh)
    (E := fun x y => D.pushClass h hh x.1 y.1)
    (D.matchesDisks_pushforward_of_intertwines h hh hA hB hΦ hJ) hmult hmult v

end FloerAnalysis.PointedDiagram
