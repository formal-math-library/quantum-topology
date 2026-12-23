/-
The diagrams with analytic data of the lens spaces `L(p, -1)`.
-/
import Canon.Lemmas.FurtherNotions.ReversedLens.Shift
import Canon.Models.FurtherTheory.LensDegree.LensGenerators

/-!
# The diagrams of the positive surgeries on the unknot

The lens space `L(p, 1)` with the opposite orientation is `L(p, -1)`.  On the torus of two angles
the circles `y = 0` and `y = p x + π / 2` are a diagram of it.  The `p` common points of the two
circles are its generators, and the triangles `FurtherNotions.ReversedLens.triangle` of the two-handle
cobordism of the unknot with framing `p` lead to each of them from the generator of the
three-sphere.

## Main definitions

* `FloerAnalysis.ReversedLens.diagram`: the diagram of `L(p, -1)`.
* `FloerAnalysis.ReversedLens.generator k`: its generators.

## Main results

* `FloerAnalysis.ReversedLens.hasSameLowerHalf`: the diagrams of the sphere and of `L(p, -1)` have
  one surface and one lower circle.
* `FloerAnalysis.ReversedLens.isRationalHomologySphere`: a lens space is a rational homology sphere.
-/

open scoped Manifold ContDiff Real
open Set HeegaardFloer Metric

noncomputable section

namespace FloerAnalysis.ReversedLens

open FramedUnknot LensDiagram Manifold3 FurtherNotions.ReversedLens

attribute [local instance] finrank_real_complexPlane_eq_three_add_one

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {p : ℕ}
  {f : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → M} {o : Manifold.Orientation (𝓡 3) M}

/-- **The diagram of the lens space** `L(p, -1)` of genus one with analytic data. -/
def diagram (h : IsLensSpaceProjection (𝓡 3) p (-1) f) (hp : 0 < p)
    (ho : (Manifold.sphereOrientation 3).Preserves o (f ∘ coordSphere.symm)) :
    AnalyticDiagram o :=
  (isPlaneCollar_lensMap (s := -1) h hp (by rfl) ho).straightDiagram isStraight_curveA
    (isStraight_curveC p) injective_curveA (injective_curveC p) (by simpa using hp.ne')
    (isHeegaardDiagram_of_unit h hp rfl (isPlaneCollar_lensMap h hp (by rfl) ho) (by simp))
    (z := point) (fun h => h.elim attaching_curveA.2.2.2 (attaching_curveC p).2.2.2)

/-- The last corners of the triangles are common points of the circles `y = 0` and
`y = p x + π / 2`. -/
theorem single_corner_mem (hp : 0 < p) (k : ℤ) : SineBigon.single (corner p k) ∈
    torus (range ∘ curveA) ∩ torus (range ∘ curveC p) := by
  have hT := FurtherNotions.ReversedLens.isStraightTriangle hp k
  rw [← hT.proj_top]
  exact ⟨SineBigon.single_mem_torus_iff.2 (by simpa using hT.second 1),
    SineBigon.single_mem_torus_iff.2 (by simpa using hT.third 1)⟩

/-- **The generators** of the diagram of the lens space. -/
def generator (h : IsLensSpaceProjection (𝓡 3) p (-1) f) (hp : 0 < p)
    (ho : (Manifold.sphereOrientation 3).Preserves o (f ∘ coordSphere.symm)) (k : ℤ) :
    (diagram h hp ho).Generator :=
  ⟨SineBigon.single (corner p k), single_corner_mem hp k⟩

/-- A lens space is a rational homology sphere. -/
theorem isRationalHomologySphere {q : ℤ} (h : IsLensSpaceProjection (𝓡 3) p q f) (hp : 0 < p) :
    IsRationalHomologySphere (𝓡 3) M := by
  have := h.compactSpace
  have := h.connectedSpace
  obtain ⟨x⟩ : Nonempty M := inferInstance
  obtain ⟨e⟩ := h.nonempty_fundamentalGroup_mulEquiv hp x
  have : NeZero p := ⟨hp.ne'⟩
  have : Finite (FundamentalGroup M x) := Finite.of_equiv _ e.symm.toEquiv
  have : Finite (Abelianization (FundamentalGroup M x)) :=
    Finite.of_surjective _ QuotientGroup.mk_surjective
  exact RationalHomologySphereSanity.isRationalHomologySphere_of_finite_abelianization (by simp) x

/-- The identity of the torus matches the lower halves of the diagrams of the sphere and of the lens
space. -/
theorem hasSameLowerHalf (h : IsLensSpaceProjection (𝓡 3) p (-1) f) (hp : 0 < p)
    (ho : (Manifold.sphereOrientation 3).Preserves o (f ∘ coordSphere.symm)) :
    HasSameLowerHalf sphereDiagram (diagram h hp ho)
      (Diffeomorph.refl 𝓘(ℝ, ℂ) AngleTorus ∞) := by
  have hd : ∀ x : AngleTorus, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)
      (Diffeomorph.refl 𝓘(ℝ, ℂ) AngleTorus ∞) x : ℂ →L[ℝ] ℂ).det := fun x => by
    rw [Diffeomorph.coe_refl, mfderiv_id]
    exact one_pos.trans_eq (LinearMap.det_id (A := ℝ) (M := ℂ)).symm
  exact ⟨hd, rfl, rfl⟩

end FloerAnalysis.ReversedLens

end
