import Canon.Bridge.Proofs.KnotPolynomial.QDegree
import Canon.Knot.SphereMirror
import Canon.Lemmas.Knot.SphereMirrorReflected
import Canon.Lemmas.Diagram.ExistsCode
import Canon.Lemmas.Diagram.PresentsNatural
import Canon.Lemmas.LinkPoly.CableMirror
import Canon.Lemmas.SingularHomology.EulerOpenUnion
import Canon.Lemmas.Slope.MirrorSurface
import Canon.Lemmas.Surface.BoundaryHomeomorph
import Canon.Lemmas.Slope.JonesSurface

/-!
# Surfaces of the branches for mirror images

The reflection of the 3-sphere carries a surface realising a branch of the lowest degree of a knot
to one realising the corresponding branch of the highest degree of the mirror image.

## Main results

* `Knot.HasJonesSurface.reflected`: a surface of slope `s` goes to one of slope `-s`.
* `Knot.HasMinDegreeSurfaces.hasMaxDegreeSurfaces_sphereMirror`.
-/

noncomputable section

open scoped Manifold
open LinkPoly Diagram

namespace Knot

variable {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- The reflection of a surface has the opposite slope and the same ratio. -/
theorem HasJonesSurface.reflected {s x : ℚ} (h : HasJonesSurface K s x) :
    HasJonesSurface K.sphereMirror (-s) x := by
  obtain ⟨T, S, -, -, ⟨hpos, hgcd, hess, -, hbd⟩, hsph, hx⟩ := h
  rw [Link.sphereMirror_eq_reflected]
  obtain ⟨T', e, hT'⟩ := Tube.IsSlopeSurface.exists_mapDiffeo_of_reverses
    Braid.reflectDiffeomorph Braid.reflectDiffeomorph_reverses
    (show T.IsSlopeSurface (Manifold.sphereOrientation 3) S s.num s.den from ⟨hess, hbd⟩)
  have hsph' (y : ↥(e '' S)) : IsEmpty
      (↥(connectedComponent y) ≃ₜ ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) := by
    obtain ⟨z, rfl⟩ := (e.image S).surjective y
    refine ⟨fun g => (hsph z).false
      (((e.image S).image _).trans ((Homeomorph.setCongr ?_).trans g))⟩
    rw [← connectedComponentIn_univ, (e.image S).image_connectedComponentIn (Set.mem_univ _),
      Set.image_univ, (e.image S).surjective.range_eq, connectedComponentIn_univ]
  refine ⟨T', e '' S, hT'.2.1, hT'.2.2.1, ?_, hsph', ?_⟩
  · rw [Rat.num_neg_eq_neg_num, Rat.den_neg_eq_den]
    exact ⟨hpos, by rwa [Int.neg_gcd], hT'.1, hsph', hT'.2⟩
  · rw [Rat.den_neg_eq_den, ← hx, eulerSlopeRatio, eulerSlopeRatio,
      AlgebraicTopology.eulerCharacteristic_eq_of_homeomorph (e.image S),
      Surface.numBoundaryComponents_eq_of_homeomorph (e.image S)]

/-- The mirror code of a diagram of the mirror image is a diagram of the knot. -/
theorem isDiagramOfSphere_mirror_of_sphereMirror {D : PD} {o : D.Orientation}
    (hD : D.IsDiagramOfSphere o K.sphereMirror) :
    D.mirror.IsDiagramOfSphere ⟨o.out, o.out_edge, o.out_opp, o.loopDir⟩ K := by
  obtain ⟨L, hL, hLD⟩ := hD
  refine ⟨L.mirror, ?_, hLD.mirror⟩
  have h := hL.mapDiffeo Braid.reflectDiffeomorph
  rw [← Braid.mirror_toSphere_eq_mapDiffeo] at h
  convert h using 1
  rw [← Link.sphereMirror_eq_reflected]
  refine Link.ext fun i t => Subtype.ext ?_
  show (K i t : EuclideanSpace ℝ (Fin 4)) = sphereMirrorMap (sphereMirrorMap (K i t))
  rw [sphereMirrorMap_apply, sphereMirrorMap_apply]
  ext j
  fin_cases j <;> simp

/-- If every branch of the lowest degree of a knot is realised, then every branch of the highest
degree of its mirror image is realised. -/
theorem HasMinDegreeSurfaces.hasMaxDegreeSurfaces_sphereMirror (h : HasMinDegreeSurfaces K) :
    HasMaxDegreeSurfaces K.sphereMirror := by
  intro D o hD
  obtain ⟨P, hP, hS⟩ := h _ _ (isDiagramOfSphere_mirror_of_sphereMirror hD)
  obtain ⟨π, hπ, ha, hb, hc⟩ := P.exists_period
  refine ⟨⟨fun n => -P.a n, fun n => -P.b n, fun n => -P.c n, π, hπ,
    fun n => congrArg Neg.neg (ha n), fun n => congrArg Neg.neg (hb n),
    fun n => congrArg Neg.neg (hc n)⟩, hP.mono fun n hn => ?_, fun n => ?_⟩
  · have hm : coloredJones D.mirror ⟨o.out, o.out_edge, o.out_opp, o.loopDir⟩ n =
        LaurentPolynomial.invert (coloredJones D o n) :=
      coloredJonesSum_unit_T_mirror D o _ rfl n
    dsimp only at hn ⊢
    rw [hm, minQDegree_toRatFunc_eq] at hn
    rw [maxQDegree_toRatFunc_eq]
    simp only [Canon.maxQDegree, Canon.minQDegree, QuadraticQuasiPolynomial.eval] at hn ⊢
    linarith
  · have := (hS n).reflected
    simpa [mul_neg] using this

end Knot

end
