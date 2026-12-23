/-
The double of the exterior of a tube of a knot as an oriented manifold.
-/
import Canon.Bridge.Proofs.Knot.ExteriorAtlas
import Canon.Bridge.Proofs.TuraevViro.FigureEightDouble
import Canon.Bridge.Proofs.TuraevViro.DoubleCopies
import Canon.Lemmas.Knot.ExteriorRetraction
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.Containing.Node
import Canon.Other.Proofs.Lemmas.Manifold.Double.Existence
import Canon.Other.Proofs.Lemmas.Manifold.DoubleSwap
import Canon.Other.Proofs.Lemmas.Knot.LinkPoints.ComplementEuler

/-!
# The double of the exterior of a tube of a knot

## Main results

* `Knot.Tube.exists_orientedAtlas`: the exterior of a tube of a knot of the 3-sphere is an
  oriented smooth manifold whose boundary is the boundary torus of the tube.
* `Knot.Tube.eulerCharacteristic_exterior`: its Euler characteristic is zero.
-/

noncomputable section

open Set Topology Metric
open scoped Manifold ContDiff

namespace Knot.Tube

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- The exterior of a tube of a knot of the 3-sphere is an oriented smooth manifold whose boundary
is the boundary torus of the tube. -/
theorem exists_orientedAtlas (T : Tube K) :
    ∃ (_ : ChartedSpace (EuclideanHalfSpace 3) T.exterior)
      (_ : IsManifold (𝓡∂ 3) ∞ T.exterior)
      (_ : Canon.ManifoldOrientation (𝓡∂ 3) T.exterior),
      (𝓡∂ 3).boundary T.exterior = range T.exteriorPoint := by
  have hl := T.isLocalDiffeomorph_circleTube 0
  obtain ⟨H, hH, hreg, hzero, hpos⟩ := Canon.exists_tubeLevel (T.isOpenEmbedding_circleTube 0)
    hl.contMDiff fun p => ((hl p).mfderivToContinuousLinearEquiv (by simp)).injective
  have hset : {x | 0 ≤ H x} = T.exterior := by
    rw [← T.knotExterior_solidTorus]
    ext x
    rw [mem_ofPred_eq, hpos]
    simp only [Canon.knotExterior, Canon.tubeExterior, iUnion_const, mem_compl_iff]
    refine not_congr ⟨?_, ?_⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(p.1, ⟨p.2, mem_closedBall_zero_iff.2 (le_of_lt hp)⟩), hp, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(p.1, (p.2 : ℂ)), hp, rfl⟩
  have hside : Canon.Chartwise.IsCompactSide H :=
    ⟨hH, hreg, by rw [hset]; exact T.isCompact_exterior⟩
  have key : ∀ X : Set Canon.SphereThree, X = {x | 0 ≤ H x} →
      ∃ (_ : ChartedSpace (EuclideanHalfSpace 3) X) (_ : IsManifold (𝓡∂ 3) ∞ X)
        (_ : Canon.ManifoldOrientation (𝓡∂ 3) X),
        (𝓡∂ 3).boundary X = {x : X | H x = 0} := by
    rintro X rfl
    obtain ⟨cs, hM, hval, hbd, hinv⟩ := hside.exists_sideManifold
    obtain ⟨o⟩ := Canon.Chartwise.nonempty_orientation_side
      (Canon.ManifoldOrientation.sphere 3) hval hinv
    exact ⟨cs, hM, o,
      (Canon.manifoldBoundary_eq_boundary (M := {x // 0 ≤ H x})).symm.trans hbd⟩
  obtain ⟨cs, hM, o, hbd⟩ := key T.exterior hset.symm
  refine ⟨cs, hM, o, ?_⟩
  rw [hbd]
  ext x
  refine ⟨fun hx => ?_, ?_⟩
  · obtain ⟨⟨z, w⟩, hw, hx'⟩ := (hzero _).1 hx
    exact ⟨(z, ⟨w, mem_sphere_zero_iff_norm.2 hw⟩), Subtype.ext hx'⟩
  · rintro ⟨p, rfl⟩
    exact (hzero _).2 ⟨(p.1, (p.2 : ℂ)), Circle.norm_coe _, rfl⟩

open Canon (HasEulerChar) in
/-- The exterior of a tube of a knot of the 3-sphere has Euler characteristic zero. -/
theorem eulerCharacteristic_exterior (T : Tube K) :
    Canon.eulerCharacteristic T.exterior = 0 := by
  let f := T.circleTube 0
  have hf : IsOpenEmbedding f := T.isOpenEmbedding_circleTube 0
  have hcore : ∀ p, f p ∈ K.complement ↔ p.2 ≠ 0 := fun ⟨z, w⟩ => by
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    simp only [f, T.circleTube_exp]
    refine ⟨fun h h0 => (K.mem_complement _).1 h 0 t ?_, fun h => T.mem_complement 0 t h⟩
    rw [h0, T.core]
  have hcover : (K.complement : Set Canon.SphereThree) ∪ range f = univ :=
    eq_univ_of_forall fun x => by
      by_cases hx : x ∈ K.complement
      · exact Or.inl hx
      · simp only [K.mem_complement, not_forall, not_not] at hx
        obtain ⟨i, t, rfl⟩ := hx
        refine Or.inr ⟨(Circle.exp t, 0), ?_⟩
        obtain rfl : i = 0 := Subsingleton.elim _ _
        simp only [f, T.circleTube_exp, T.core]
  have hV : HasEulerChar (range f) 0 :=
    (Canon.hasEulerChar_circle.prod_contractible (Y := ℂ)).of_homeomorph
      hf.isEmbedding.toHomeomorph
  have hI : HasEulerChar ↥((K.complement : Set Canon.SphereThree) ∩ range f) 0 := by
    refine (Canon.hasEulerChar_circle_prod_punctured.of_homeomorph
      (hf.isEmbedding.comp IsEmbedding.subtypeVal).toHomeomorph).of_homeomorph
      (Homeomorph.setCongr ?_)
    ext x
    constructor
    · rintro ⟨⟨p, -, hp⟩, rfl⟩
      exact ⟨(hcore p).2 hp, mem_range_self _⟩
    · rintro ⟨hx, p, rfl⟩
      exact ⟨⟨p, trivial, (hcore p).1 hx⟩, rfl⟩
  obtain ⟨b, hb⟩ := HasEulerChar.exists_of_cover K.complement.isOpen hf.isOpen_range hcover
    Canon.hasEulerChar_sphereThree hI
  obtain rfl : b = 0 := by
    simpa using (hb.of_cover K.complement.isOpen hf.isOpen_range hcover hV hI).unique
      Canon.hasEulerChar_sphereThree
  exact (hb.of_homotopyEquiv T.exteriorHomotopyEquiv.symm).eulerCharacteristic_eq

end Knot.Tube

