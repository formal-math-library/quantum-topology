/-
The values of the sphere on coloured cores of the tubes of a link.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.FramedTubes
import Canon.Other.Proofs.Knot.Framed.Sphere
import Canon.Other.Proofs.Lemmas.Manifold.OrientedSphereThree
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.ChartOrientation
import Canon.Other.Proofs.Lemmas.QuantumInvariant.PairValueThreading
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SphereValues
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PairUnique
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SpaceSpan

/-!
# The values of the sphere on coloured cores of the tubes of a link

A framed link in space has tubes in the three-sphere about its components.  A functional of the
pair values of the sphere takes on the cores of these tubes coloured by Chebyshev polynomials `η`
times the coloured bracket of a diagram of the link.

## Main results

* `Canon.apply_map_toSphereThree`: such a functional is `η` times the bracket in space;
* `Canon.SpatialFramedLink.exists_sphereTubes`: the tubes and the values.
-/

noncomputable section

open Set Function Polynomial
open scoped Manifold ContDiff

namespace Canon

variable {p : ℕ} {a : ℂˣ}

/-- A functional of the pair values of the sphere is on skeins of space `η` times the bracket. -/
theorem apply_map_toSphereThree (hp : 3 ≤ p) (ha : IsPrimitiveRoot (a : ℂ) (2 * p))
    {Φ : SkeinModule orientedSphereThree.orientation ℂ a →ₗ[ℂ] ℂ}
    (hΦ : ∀ (L : FramedLink (𝓡 3) orientedSphereThree.carrier) v,
      orientedSphereThree.IsPairValue p a L v →
        v = Φ (SkeinModule.mk orientedSphereThree.orientation ℂ a L))
    (x : SkeinModule (standardOrientation 3) ℂ a) :
    Φ (SkeinModule.map ℂ a (o' := orientedSphereThree.orientation) contMDiff_toSphereThree
        toSphereThree_injective preservesOrientationAt_toSphereThree x) =
      LinkDiagram.so3Eta p a * Skein.SpaceBracket.spaceBracket a x := by
  let β := Φ.comp (SkeinModule.map ℂ a (o' := orientedSphereThree.orientation)
    contMDiff_toSphereThree toSphereThree_injective preservesOrientationAt_toSphereThree)
  set e := SkeinModule.mk (standardOrientation 3) ℂ a
    (FramedLink.emptyLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) with he
  have hβ : β = β e • Skein.SpaceBracket.spaceBracket a := SkeinModule.hom_ext fun L => by
    obtain ⟨r, hr⟩ := BHMVPlanar.spanSpace ℂ a L
    rw [hr, LinearMap.smul_apply, map_smul, map_smul, ← he,
      Skein.SpaceBracket.spaceBracket_empty]
    simp only [smul_eq_mul, mul_one, mul_comm]
  have hη : β e = LinkDiagram.so3Eta p a := by
    obtain ⟨L₀, hL₀, hv⟩ := orientedSphereThree_isPairValue_empty hp ha
    rw [hΦ L₀ _ hv, he]
    show Φ (SkeinModule.map ℂ a _ _ _ _) = _
    refine congrArg Φ ((SkeinModule.map_mk ..).trans
      (SkeinModule.mk_eq_mk_of_isIsotopic (FramedLink.isIsotopic_of_support_eq ?_)))
    refine Eq.trans ?_ hL₀.symm
    exact (FramedLink.support_map ..).trans
      (image_eq_empty.2 (iUnion_eq_empty.2 fun i => Fin.elim0 i))
  show β x = _
  rw [hβ, LinearMap.smul_apply, hη, smul_eq_mul]

/-- **The values of the sphere on the tubes of a link.**  A framed link in space has tubes in the
sphere with its components as cores.  On their straight cores coloured by `S (c i)` a functional
of pair values of the sphere takes the value `η` times a coloured bracket of each diagram of the
link. -/
theorem SpatialFramedLink.exists_sphereTubes (F : SpatialFramedLink) :
    ∃ t : Fin F.numComponents → Circle × ℂ → orientedSphereThree.carrier,
      IsFramedLinkTubes orientedSphereThree.orientation t ∧
      (∀ j (u : ℝ), t j (Circle.exp (2 * Real.pi * u), 0) = toSphereThree (F.curve j u)) ∧
      ∀ (C : FramedLink (𝓡 3) orientedSphereThree.carrier)
        (e : Fin F.numComponents ≃ Fin C.numComponents),
        (∀ j s, C.band (e j) s = tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (t j ∘ Link.tubeCover)
          ⟨(s, 0), ((0 : ℝ), (1 : ℂ))⟩) →
        ∀ D : LinkDiagram, D.RepresentsFramed F → ∀ (p : ℕ) (a : ℂˣ), 3 ≤ p →
          IsPrimitiveRoot (a : ℂ) (2 * p) → ∃ κ : D.Component ≃ Fin F.numComponents,
            ∀ Φ : SkeinModule orientedSphereThree.orientation ℂ a →ₗ[ℂ] ℂ,
              (∀ (L : FramedLink (𝓡 3) orientedSphereThree.carrier) v,
                orientedSphereThree.IsPairValue p a L v →
                  v = Φ (SkeinModule.mk orientedSphereThree.orientation ℂ a L)) →
              ∀ c : Fin F.numComponents → ℤ,
                Φ (SkeinModule.threadEach orientedSphereThree.orientation a C
                    fun i => Chebyshev.S ℂ (c (e.symm i))) =
                  LinkDiagram.so3Eta p a * bracketEval a (D.coloredBracket (c ∘ κ)) := by
  let K : FramedLink (𝓡 3) orientedSphereThree.carrier :=
    F.toFramedLink.map contMDiff_toSphereThree toSphereThree_injective
      mfderiv_toSphereThree_injective
  obtain ⟨t, δ, hδ, ht, hband⟩ := K.exists_isFramedLinkTubes_band orientedSphereThree.orientation
  refine ⟨t, ht, fun j u => ?_, fun C e hC D hD p a hp ha => ?_⟩
  · exact congrArg Bundle.TotalSpace.proj (hband j u)
  · obtain ⟨κ, -, hκ⟩ := hD.exists_evalAt_coloredBracket_eq a
    refine ⟨κ, fun Φ hΦ c => ?_⟩
    have hthread := FramedLink.threadEach_eq_of_band_eq_smul (A := a)
      (o := orientedSphereThree.orientation) (K := K) (C := C) e hδ
      (fun j s => (hC j s).trans (hband j s)) fun i => Chebyshev.S ℂ (c i)
    refine (congrArg Φ hthread).trans ?_
    refine (congrArg Φ (SkeinModule.threadEach_map F.toFramedLink
      (fun i => Chebyshev.S ℂ (c i)) contMDiff_toSphereThree toSphereThree_injective
      (o' := orientedSphereThree.orientation) preservesOrientationAt_toSphereThree)).trans ?_
    rw [apply_map_toSphereThree hp ha hΦ, Skein.SpaceBracket.spaceBracket_threadEach]
    exact congrArg _ (hκ c).symm

end Canon

end
