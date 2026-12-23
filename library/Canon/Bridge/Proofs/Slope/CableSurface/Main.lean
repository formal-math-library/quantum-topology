/-
Jones surfaces and boundary slopes of cables.
-/
import Canon.Bridge.Proofs.Slope.CableSurface.Continue
import Canon.Bridge.Proofs.Slope.CableSurface.Input
import Canon.Bridge.Proofs.Slope.CableSurface.Output
import Canon.Bridge.Proofs.Slope.Realized.InjectiveTorus
import Canon.Other.Proofs.Knot.Sphere.IteratedTorusKnot
import Canon.Other.Proofs.Lemmas.Knot.CableSurface.TubeFrame
import Canon.Other.Proofs.Lemmas.Knot.SphereThree

/-!
# Jones surfaces of cables

Let `C` be a `(p, q)`-cable, `q ≥ 2`, of a knot `K` that is not an unknot.  A Jones surface of
slope `s ≠ p / q` and ratio `x` of `K` gives one of slope `q ^ 2 s` and ratio
`q x - (q - 1) |p - q s|` of `C`, and a boundary slope other than `p / q` gives a surface of `q ^ 2`
times that slope.

## Main results

* `Canon.Knot.IsCable.hasJonesSurface`
* `Canon.Knot.IsCable.exists_hasJonesSurface_of_isBoundarySlope`
-/

noncomputable section

open Set Topology
open scoped Manifold

namespace Canon

open CableSurface

variable {K C : _root_.Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {k c : Knot} {p : ℤ} {q : ℕ}

/-- A cable of a knot of the sphere in adapted form: a tube about it with injective boundary torus
and a homeomorphism of the sphere that takes the core of the cable tube to the cable. -/
theorem Knot.IsCable.exists_adaptedTube (hc : Knot.IsCable p q k c) (hq : 2 ≤ q)
    (hK : AreAmbientIsotopic k.1.sphereImage K.carrier)
    (hC : AreAmbientIsotopic c.1.sphereImage C.carrier) (hk : ¬ k.1.IsUnknot) :
    ∃ (σ : SolidTorus → SphereThree) (hσ : IsTube σ), IsOrientationPreservingTube σ ∧
      IsSeifertFramed σ ∧ tubeCore σ = K.carrier ∧
      IsPi1Injective (range (hσ.isTubeFamily.boundaryTorus ())) ∧
      IsOrientationPreservingTube (cableTube σ p q (one_le_two.trans hq)) ∧
      IsSeifertFramed (cableTube σ p q (one_le_two.trans hq)) ∧
      ∃ g : SphereThree ≃ₜ SphereThree,
        IsOrientationPreservingEmbedding (fun x : (Set.univ : Set SphereThree) => g x) ∧
        g '' tubeCore (cableTube σ p q (one_le_two.trans hq)) = C.carrier := by
  obtain ⟨hco, τ, L, ho, hn, -, hcore, hL, hiso⟩ := hc
  obtain ⟨g, hg, hgK⟩ := hK
  have hτ := ho.isTube
  have hgo := hg.isOrientationPreservingEmbedding
  have hT : IsPi1Injective (range (hτ.isTubeFamily.boundaryTorus ())) :=
    Knot.isPi1Injective_boundaryTorus hk hτ hcore
  refine ⟨g ∘ τ, hτ.homeomorph_comp g, ho.homeomorph_comp hgo, hn.homeomorph_comp g,
    (tubeCore_homeomorph_comp τ g).trans ((congrArg _ hcore).trans hgK), ?_,
    (isOrientationPreservingTube_cableTube (one_le_two.trans hq) ho hco).homeomorph_comp hgo,
    (isSeifertFramed_cableTube (one_le_two.trans hq) k ho hn hcore hco).homeomorph_comp g, ?_⟩
  · have he : range ((hτ.homeomorph_comp g).isTubeFamily.boundaryTorus ()) =
        knotExteriorHomeomorph g τ '' range (hτ.isTubeFamily.boundaryTorus ()) := by
      rw [← range_comp]
      exact congrArg range (funext fun t => Subtype.ext rfl)
    exact he ▸ hT.image (knotExteriorHomeomorph g τ)
  · have hcab : tubeCore (cableTube (g ∘ τ) p q (one_le_two.trans hq)) = g '' L.1.sphereImage := by
      rw [tubeCore_cableTube, image_comp, hL]
    obtain ⟨h, hh, hhC⟩ :=
      AreAmbientIsotopic.trans (AreAmbientIsotopic.trans
        (AreAmbientIsotopic.symm ⟨g, hg, hcab.symm⟩)
        (Link.IsIsotopicUnoriented.areAmbientIsotopic_sphereImage hiso.symm)) hC
    exact ⟨h, hh.isOrientationPreservingEmbedding, hhC⟩

/-- A two-sided injective surface of slope `s ≠ p / q` of the companion gives a Jones surface of
slope `q ^ 2 s` of the cable. -/
theorem Knot.IsCable.hasJonesSurface_of_twoSided (hc : Knot.IsCable p q k c) (hq : 2 ≤ q)
    (hK : AreAmbientIsotopic k.1.sphereImage K.carrier)
    (hC : AreAmbientIsotopic c.1.sphereImage C.carrier) (hk : ¬ k.1.IsUnknot)
    {τ₀ : SolidTorus → SphereThree} (h₀ : IsTube τ₀) (ho₀ : IsOrientationPreservingTube τ₀)
    (hn₀ : IsSeifertFramed τ₀) (hcore₀ : tubeCore τ₀ = K.carrier)
    {S : Set (knotExterior τ₀)} {s : ℚ} (hS : IsProperlyEmbeddedSurface S) (h2 : IsTwoSided S)
    (hinj : IsPi1Injective S) (hb : IsBoundaryPi1Injective S)
    (hne : (h₀.isTubeFamily.boundaryTorus () ⁻¹' S).Nonempty)
    (hrep : ∀ x ∈ h₀.isTubeFamily.boundaryTorus () ⁻¹' S,
      (Slope.ofRat (s : OnePoint ℚ)).IsRepresentedBy
        (connectedComponentIn (h₀.isTubeFamily.boundaryTorus () ⁻¹' S) x))
    (hsph : ∀ y : S, IsEmpty
      (_root_.connectedComponent y ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    {χ : ℤ} (hχ : HasEulerChar S χ) (hs : (p : ℚ) ≠ q * s) :
    _root_.Knot.HasJonesSurface C ((q : ℚ) ^ 2 * s)
      (q * ((χ : ℚ) / ((numBoundaryCircles h₀ S : ℚ) * s.den)) -
        (q - 1) * |(p : ℚ) - q * s|) := by
  obtain ⟨σ, hσ, ho, hn, hcore, hT, hoc, hnc, g, hg, hgC⟩ := hc.exists_adaptedTube hq hK hC hk
  obtain ⟨f, hf, hfσ⟩ := id hσ
  obtain ⟨F, hF, hFi, hFb, hFflat, hFne, hFrep, hFsph, χ', hχ', hratio⟩ :=
    exists_cableSurface hf hfσ hq hc.1 h₀ hσ ho₀ ho hn₀ hn (hcore.trans hcore₀.symm) hT hS h2 hinj
      hb hne hrep hsph hχ hs
  rw [← hratio]
  exact hasJonesSurface_of_injective _ hoc hnc g hg hgC hF hFi hFb hFflat hFne hFrep hFsph hχ'

/-- **Jones surfaces of cables.**  A Jones surface of slope `s ≠ p / q` and ratio `x` of a knotted
companion gives one of slope `q ^ 2 s` and ratio `q x - (q - 1) |p - q s|` of the cable. -/
theorem Knot.IsCable.hasJonesSurface (hc : Knot.IsCable p q k c) (hq : 2 ≤ q)
    (hK : AreAmbientIsotopic k.1.sphereImage K.carrier)
    (hC : AreAmbientIsotopic c.1.sphereImage C.carrier) (hk : ¬ k.1.IsUnknot) {s x : ℚ}
    (h : _root_.Knot.HasJonesSurface K s x) (hs : (p : ℚ) ≠ q * s) :
    _root_.Knot.HasJonesSurface C ((q : ℚ) ^ 2 * s)
      (q * x - (q - 1) * |(p : ℚ) - q * s|) := by
  obtain ⟨T, S, -, -, ⟨hd, hco, hess, -, h0, hor, -, hcurves⟩, hsph, rfl⟩ := h
  obtain ⟨D, hD, h2, hi, hb, hne, hrep, hsphD, χ, hχ, hratio⟩ :=
    T.exists_twoSided_injective hess (Int.isCoprime_iff_gcd_eq_one.2 hco) hd.ne' hcurves
      (r := s) (by rw [Int.cast_natCast, Rat.num_div_den])
  obtain ⟨ho, hF, hcore⟩ := T.isPreferred_solidTorus h0 hor
  rw [← hratio]
  exact hc.hasJonesSurface_of_twoSided hq hK hC hk _ ho hF hcore hD h2 hi hb hne hrep (hsphD hsph)
    hχ hs

/-- A boundary slope other than `p / q` of a knotted companion gives a surface of `q ^ 2` times
that slope in the exterior of the cable. -/
theorem Knot.IsCable.exists_hasJonesSurface_of_isBoundarySlope (hc : Knot.IsCable p q k c)
    (hq : 2 ≤ q) (hK : AreAmbientIsotopic k.1.sphereImage K.carrier)
    (hC : AreAmbientIsotopic c.1.sphereImage C.carrier) (hk : ¬ k.1.IsUnknot) {a b : ℤ}
    (hb : b ≠ 0)
    (h : _root_.Knot.IsBoundarySlope (Manifold.sphereOrientation 3) K a b)
    (hs : (p : ℚ) ≠ q * (a / b)) :
    ∃ x, _root_.Knot.HasJonesSurface C ((q : ℚ) ^ 2 * (a / b)) x := by
  obtain ⟨τ, hτ, ho, hn, hcore, X, ⟨hXc, h2, hXb⟩, hX⟩ := h.mem_orientableBoundarySlopes hb
  have := hτ.compactSpace_knotExterior
  have hP := hX.isEssentialSurface.properlyEmbedded
  have : CompactSpace X := isCompact_iff_compactSpace.1 hP.isClosed.isCompact
  obtain ⟨χ, hχ, -⟩ := exists_hasEulerChar_of_two_sheeted (E := X × Fin 2) hP.isSurface
    (p := Prod.fst) (isLocalHomeomorph_iff_isCoveringMap.1
      (isLocalHomeomorph_iff_isOpenEmbedding_restrict.2 fun z => by
        have hU : IsOpen ((univ : Set X) ×ˢ ({z.2} : Set (Fin 2))) :=
          isOpen_univ.prod (isOpen_discrete _)
        exact ⟨_, hU.mem_nhds ⟨trivial, rfl⟩, .of_continuous_injective_isOpenMap
          (continuous_fst.comp continuous_subtype_val)
          (fun u v e => Subtype.ext (Prod.ext e (u.2.2.trans v.2.2.symm)))
          (isOpenMap_fst.comp hU.isOpenMap_subtype_val)⟩)) fun x => by
      rw [Nat.card_congr
        { toFun := fun z => z.1.2
          invFun := fun i => ⟨(x, i), rfl⟩
          left_inv := fun z => Subtype.ext (Prod.ext z.2.symm rfl)
          right_inv := fun _ => rfl }]
      simp
  have hsph : ∀ y : X, IsEmpty
      (_root_.connectedComponent y ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
    refine fun y => ⟨fun e => ?_⟩
    obtain ⟨t, ht⟩ := hX.meets_torus
    have : PreconnectedSpace X := Subtype.preconnectedSpace hXc.isPreconnected
    have e' : X ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
      (Homeomorph.Set.univ X).symm.trans
        ((Homeomorph.setCongr (PreconnectedSpace.connectedComponent_eq_univ y).symm).trans e)
    have hbd : hτ.isTubeFamily.boundaryTorus () t ∈ Subtype.val '' manifoldBoundary 2 X := by
      rw [hP.boundary_eq, hτ.manifoldBoundary_knotExterior manifoldInterior_sphereThree]
      exact ⟨ht, mem_range_self t⟩
    rw [manifoldBoundary_eq_empty_of_homeomorph_sphere e', image_empty] at hbd
    exact hbd
  exact ⟨_, hc.hasJonesSurface_of_twoSided hq hK hC hk hτ ho hn hcore hP h2
    hX.isEssentialSurface.isPi1Injective hXb hX.meets_torus hX.isRepresentedBy hsph hχ hs⟩

end Canon

end
