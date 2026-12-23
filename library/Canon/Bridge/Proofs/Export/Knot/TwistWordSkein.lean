import Canon.Bridge.Proofs.Knot.SmallTwistKnots
import Canon.Bridge.Proofs.Knot.SphereLink
import Canon.Bridge.Proofs.KnotPolynomial.RationalTangle
import Canon.Bridge.Proofs.Skein.LocalizedSkein
import Canon.Lemmas.Diagram.Descending
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.Skein.MeridianOperator.Existence
import Canon.Lemmas.Skein.MeridianOperator.Transport
import Canon.Lemmas.WRT.TracePresentation
import Canon.Other.Proofs.Lemmas.Knot.TwoBridge.RationalPlat
import Canon.Other.Proofs.Lemmas.Knot.TwoBridge.RationalSkeinFinite

/-!
# Skein modules of knots drawn by closed rational tangles

A knot of the sphere isotopic to one whose code, in period one, is the denominator closure of a
rational tangle with a crossing is carried by an orientation preserving diffeomorphism onto a knot
on the plat of the twist word. So if the denominator of the word does not vanish, the skein module
of its complement is finitely generated over the polynomials in the meridian, for either
orientation of the complement.
-/

open Set Metric
open scoped Manifold ContDiff

noncomputable section

namespace Export.Knot

open Canon.UnorientedVirtualTangleDiagram (rationalTangle denominatorClosure)

/-- An orientation preserving diffeomorphism of the sphere carries a knot drawn by the denominator
closure of a rational tangle with a crossing onto a knot on the plat of its twist word. -/
theorem exists_diffeomorph_plat
    {K : _root_.Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {K₀ : _root_.Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {l : List ℤ}
    (hK : K.IsotopicB K₀.toSphere)
    (hrep : (denominatorClosure (rationalTangle l)).Represents K₀.toPeriodOne)
    (hc : 0 < (denominatorClosure (rationalTangle l)).numCrossings) :
    ∃ (g : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
        (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (K' : Canon.Knot),
      (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g ∧
        g '' K.carrier = K'.1.sphereImage ∧
        K'.1.image = Canon.PlatModel.platSet (Canon.PlatModel.twistWord true l) := by
  obtain ⟨K', hiso, himg⟩ :=
    Canon.PlatModel.exists_knot_image_platSet_twistWord (K := K₀.toPeriodOneKnot) hrep hc
  obtain ⟨e, he⟩ := _root_.Knot.Link.exists_isotopicB_ofPeriodOne hiso
  have hKK : K.IsotopicB (_root_.Knot.Link.ofPeriodOne K'.1 e).toSphere :=
    hK.trans (_root_.Knot.Link.isotopic_toSphere_iff.2 he)
  obtain ⟨ψ, hψ, hψ0, hψ1⟩ := hKK.exists_diffeomorph_family_sphere
  refine ⟨ψ 1, K', Skein.OtherBridge.preserves_sphereOrientation_of_family ψ hψ hψ0 1, ?_, himg⟩
  rw [_root_.Knot.Link.sphereImage_eq_carrier_toSphere K'.1 e, ← _root_.Knot.Link.carrier_mapDiffeo,
    show K.mapDiffeo (ψ 1) = (_root_.Knot.Link.ofPeriodOne K'.1 e).toSphere from
      _root_.Knot.Link.ext hψ1]

/-- The skein module of the complement of a knot drawn by the denominator closure of a rational
tangle with a crossing and a finite value is finitely generated over the meridian. -/
theorem finite_aeval_meridian_of_represents
    {K : _root_.Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {K₀ : _root_.Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {l : List ℤ}
    (hK : K.IsotopicB K₀.toSphere)
    (hrep : (denominatorClosure (rationalTangle l)).Represents K₀.toPeriodOne)
    (hc : 0 < (denominatorClosure (rationalTangle l)).numCrossings)
    (hd : (Canon.continuedFractionPair l).2 ≠ 0) {R : Type} [CommRing R] {A : Rˣ}
    {o : Manifold.Orientation (𝓡 3) K.complement}
    {μ : Module.End R (Skein.SkeinModule o R A)} (hμ : Skein.IsMeridianOperator K o A μ) :
    Module.Finite (Polynomial R) (Module.AEval' μ) := by
  obtain ⟨g, K', hgo, hg, himg⟩ := exists_diffeomorph_plat hK hrep hc
  refine Skein.finite_aeval_meridian_of_orientation
    ((Manifold.sphereOrientation 3).restrictOpens _) (fun A μ hμ => ?_) hμ
  obtain ⟨μ₀, X, Ψ, hμ₀, hX, hΨ⟩ := Skein.OtherBridge.exists_meridianOperators g hgo hg A
  have := Canon.PlatModel.finite_aeval_meridian_twistWord himg hd R A X hX
  obtain rfl : μ = μ₀ :=
    (Skein.isMeridianOperator_iff.1 hμ).trans (Skein.isMeridianOperator_iff.1 hμ₀).symm
  exact Module.AEval'.finite_of_linearEquiv Ψ hΨ

/-- The code with one kink is the closure of the rational tangle of the list `[0, 1]`. -/
theorem isIso_kinkCode_zero :
    (Diagram.kinkCode 0).toUnoriented.IsIso (denominatorClosure (rationalTangle [0, 1])) :=
  ⟨rfl, Equiv.refl (Fin 1), ![false], by decide +kernel⟩

/-- The skein module of the complement of a trivial knot is finitely generated over the
meridian. -/
theorem finite_aeval_meridian_of_isotopic_unknot
    {K : _root_.Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : K.IsotopicB _root_.Knot.unknot.toSphere) {R : Type} [CommRing R] {A : Rˣ}
    {o : Manifold.Orientation (𝓡 3) K.complement}
    {μ : Module.End R (Skein.SkeinModule o R A)} (hμ : Skein.IsMeridianOperator K o A μ) :
    Module.Finite (Polynomial R) (Module.AEval' μ) := by
  obtain ⟨L, hL, hd⟩ := Diagram.isDiagramOfSphere_kinkCode_zero
  rw [_root_.Knot.SphereTube.greatCircle_eq_unknot_toSphere] at hL
  exact finite_aeval_meridian_of_represents (hK.trans hL)
    (hd.represents_toUnoriented isIso_kinkCode_zero) (by decide +kernel) (by decide +kernel) hμ

/-- The skein module of the complement of a knot drawn by the diagram of the continued fraction
`0 :: a` is finitely generated over the meridian when that fraction has a finite value. -/
theorem finite_aeval_meridian_twoBridge
    {K : _root_.Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {a : List ℤ}
    (hd : (Canon.continuedFractionPair (0 :: a)).2 ≠ 0) {τ : (Diagram.twoBridge a).Orientation}
    (h : (Diagram.twoBridge a).IsDiagramOfSphere τ K)
    {R : Type} [CommRing R] {A : Rˣ} {o : Manifold.Orientation (𝓡 3) K.complement}
    {μ : Module.End R (Skein.SkeinModule o R A)} (hμ : Skein.IsMeridianOperator K o A μ) :
    Module.Finite (Polynomial R) (Module.AEval' μ) := by
  obtain ⟨L, hKL, hL⟩ := h
  have hiso : (Diagram.twoBridge a).toUnoriented.IsIso
      (denominatorClosure (rationalTangle (0 :: a))) :=
    (Diagram.isIso_denominatorClosure_rationalTangle _).symm
  rcases Nat.eq_zero_or_pos
    (denominatorClosure (rationalTangle (0 :: a))).numCrossings with h0 | hc
  · obtain ⟨-, φ, -⟩ := id hiso
    have hn : (Diagram.twoBridge a).numCrossings = 0 := (Fin.equiv_iff_eq.1 ⟨φ⟩).trans h0
    obtain ⟨D, ⟨comp, par, hM⟩, hD⟩ := hL
    have hD0 : D.crossingNumber = 0 := by
      rw [Diagram.PlaneDiagram.crossingNumber, ← hM.2.2.2.2.1.image_eq,
        Set.ncard_eq_zero (Set.toFinite _), Set.image_eq_empty, Set.univ_eq_empty_iff]
      exact ⟨fun c => (hn ▸ c : Fin 0).elim0⟩
    exact finite_aeval_meridian_of_isotopic_unknot
      (hKL.trans (_root_.Knot.Link.isotopic_toSphere_iff.2
        (hD.isotopic_unknot_of_crossingNumber_le_two (by omega)))) hμ
  · exact finite_aeval_meridian_of_represents hKL (hL.represents_toUnoriented hiso) hc hd hμ

end Export.Knot

end
