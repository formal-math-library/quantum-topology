/-
The minus complex of the image of a doubly pointed diagram under a diffeomorphism of surfaces.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Family.PulledComplex
import Canon.Lemmas.FloerAnalysis.MINUS.Transport
import Canon.Lemmas.FloerAnalysis.MINUS.RelativeEquivalence

/-!
# The minus complex of an image diagram

An orientation preserving diffeomorphism of the surface takes a doubly pointed diagram to another
one, with the same relative gradings.  A path that a diffeomorphism of the symmetric products
carries to a path of the image, entrywise on the tori and up to homotopy on discs, has the same
minus differential.  So an equivalence up to shifts with the first complex is one with the image.

## Main definitions

* `FloerAnalysis.DoublyPointed.pushforward`: the image diagram.

## Main results

* `FloerAnalysis.DoublyPointed.differential_pushforward_of_intertwines`: the conjugacy.
* `FloerAnalysis.DoublyPointed.areRelativelyEquivalent_pushforward`: the equivalence.
-/

open scoped Manifold ContDiff Topology
open Set Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis.SymFamily

noncomputable section

namespace FloerAnalysis.DoublyPointed

variable (P : DoublyPointed) {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T]
  [RiemannSurface T] [Nonempty T] (h : P.D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T)
  (hh : IsOrientationPreservingOn h univ)

/-- The image of a doubly pointed diagram. -/
abbrev pushforward : DoublyPointed :=
  ⟨P.D.pushforward h hh, P.m, P.k_eq_one, h P.z⟩

/-- The diffeomorphism is a move onto the image. -/
theorem isMove_pushforward : P.IsMove (P.pushforward h hh) :=
  Or.inl ⟨h, P.D.isPointedDiffeomorphism_pushforward h hh, image_singleton⟩

/-- **The minus differentials are conjugate.**  A diffeomorphism of the symmetric products that is
entrywise `h` on the tori and homotopic to it on Whitney discs carries the differential of a path
to that of the path it is carried to. -/
theorem differential_pushforward_of_intertwines
    {Φ : SymmetricProductSpace P.D.Surface P.D.d ≃ₘ^∞⟮𝓘(ℝ, Fin P.D.d → ℂ),
      𝓘(ℝ, Fin P.D.d → ℂ)⟯ SymmetricProductSpace T P.D.d}
    (hA : ∀ s ∈ torus (range ∘ P.D.lower), Φ s = symmetricHomeomorph h s)
    (hB : ∀ s ∈ torus (range ∘ P.D.upper), Φ s = symmetricHomeomorph h s)
    (hΦ : ∀ (x y : P.D.Generator)
      (u : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace P.D.Surface P.D.d)),
      IsWhitneyDisk (torus (range ∘ P.D.lower)) (torus (range ∘ P.D.upper))
          (x : SymmetricProductSpace P.D.Surface P.D.d) y u →
        ((Φ.toHomeomorph : C(_, _)).comp u).HomotopicWith
          ((symmetricMap h).comp u)
          (IsWhitneyDisk (torus (range ∘ (P.D.pushforward h hh).lower))
            (torus (range ∘ (P.D.pushforward h hh).upper))
            (symmetricHomeomorph h x.1) (symmetricHomeomorph h y.1)))
    {J : EndomorphismPath 𝓘(ℝ, Fin P.D.d → ℂ) (SymmetricProductSpace P.D.Surface P.D.d)}
    {J' : EndomorphismPath 𝓘(ℝ, Fin P.D.d → ℂ) (SymmetricProductSpace T P.D.d)}
    (hJ : ModuliTransport.Intertwines Φ J J')
    (v : P.D.Generator →₀ MvPolynomial (Fin 1) (ZMod 2)) :
    (P.pushforward h hh).differential J'
        (Finsupp.domLCongr (R := MvPolynomial (Fin 1) (ZMod 2)) (P.D.pushGenerator h hh) v) =
      Finsupp.domLCongr (R := MvPolynomial (Fin 1) (ZMod 2)) (P.D.pushGenerator h hh)
        (P.differential J v) :=
  ComplexTransport.minusDifferential_model_domLCongr_of_matchesDisks
    (q := SymmetricProductSpace.mk) (q' := SymmetricProductSpace.mk) (a := range ∘ P.D.lower)
    (b := range ∘ P.D.upper) (a' := range ∘ (P.D.pushforward h hh).lower)
    (b' := range ∘ (P.D.pushforward h hh).upper) (g := P.D.pushGenerator h hh)
    (E := fun x y => P.D.pushClass h hh x.1 y.1)
    (P.D.matchesDisks_pushforward_of_intertwines h hh hA hB hΦ hJ)
    (fun _ x y φ n => P.D.isClassMultiplicity_pushClass_iff h hh x.1 y.1 φ (P.D.w P.m) n) v

/-- Relative gradings of the image are relative gradings of the diagram. -/
theorem isRelativeGrading_comp_pushGenerator {M : (P.pushforward h hh).D.Generator → ℤ}
    {A : (P.pushforward h hh).D.Generator → Fin 1 → ℚ}
    (hg : (P.pushforward h hh).IsRelativeGrading M A) :
    P.IsRelativeGrading (M ∘ P.D.pushGenerator h hh) (A ∘ P.D.pushGenerator h hh) := by
  constructor
  · intro x y φ μ nw hμ hn
    let ψ : WhitneyClass (torus (range ∘ (P.pushforward h hh).D.lower))
        (torus (range ∘ (P.pushforward h hh).D.upper)) (P.D.pushGenerator h hh x).1
        (P.D.pushGenerator h hh y).1 := P.D.pushClass h hh x.1 y.1 φ
    exact hg.1 _ _ ψ μ nw
      ((P.D.isMaslovIndex_pushClass_iff h hh x y φ μ).2 hμ)
      fun i => (P.D.isClassMultiplicity_pushClass_iff h hh x.1 y.1 φ (P.D.w P.m) _).2 (hn i)
  · intro x y φ j nw nz hw hz
    let ψ : WhitneyClass (torus (range ∘ (P.pushforward h hh).D.lower))
        (torus (range ∘ (P.pushforward h hh).D.upper)) (P.D.pushGenerator h hh x).1
        (P.D.pushGenerator h hh y).1 := P.D.pushClass h hh x.1 y.1 φ
    exact hg.2 _ _ ψ j nw nz
      (fun i hi => (P.D.isClassMultiplicity_pushClass_iff h hh x.1 y.1 φ (P.D.w P.m) _).2 (hw i hi))
      fun i hi => (P.D.isClassMultiplicity_pushClass_iff h hh x.1 y.1 φ P.z _).2 (hz i hi)

/-- **Equivalence with the image.**  When the differential of `J'` is that of `J` on the image
generators, a complex equivalent up to shifts to that of `J` is so to that of `J'`. -/
theorem areRelativelyEquivalent_pushforward {J : P.Path} {J' : (P.pushforward h hh).Path}
    (hd : ∀ v, (P.pushforward h hh).differential J'
        (Finsupp.domLCongr (R := MvPolynomial (Fin 1) (ZMod 2)) (P.D.pushGenerator h hh) v) =
      Finsupp.domLCongr (R := MvPolynomial (Fin 1) (ZMod 2)) (P.D.pushGenerator h hh)
        (P.differential J v))
    {Q : DoublyPointed} {K : Q.Path} (hQ : Q.AreRelativelyEquivalent K P J) :
    Q.AreRelativelyEquivalent K (P.pushforward h hh) J' := by
  intro M₀ A₀ h₀ M A hM
  obtain ⟨a, b, e⟩ := hQ M₀ A₀ h₀ _ _ (P.isRelativeGrading_comp_pushGenerator h hh hM)
  have := P.D.finite_generator
  have := Q.D.finite_generator
  have : Finite (P.pushforward h hh).D.Generator := (P.pushforward h hh).D.finite_generator
  refine ⟨a, b, e.trans (FilteredHomotopyEquivalent.of_generatorEquiv e.2.1
    (Transport.isFilteredComplex_of_equiv (comp := (id : Fin 1 → Fin 1))
      (P.D.pushGenerator h hh) e.2.1 hd) (P.D.pushGenerator h hh) (fun _ => rfl)
    (fun _ => rfl) fun x => ?_)⟩
  rw [← Finsupp.domLCongr_single (R := MvPolynomial (Fin 1) (ZMod 2)) (P.D.pushGenerator h hh) x 1]
  refine Eq.trans ?_ (hd _).symm
  simp [Finsupp.domLCongr_apply, Finsupp.domCongr_apply, Finsupp.equivMapDomain_eq_mapDomain]

end FloerAnalysis.DoublyPointed

end
