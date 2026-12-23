/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Other.Proofs.Lemmas.Manifold.IdealFlip.TriangleBoundary
import Canon.Other.Proofs.Lemmas.Manifold.Surface.SmoothDiscParam
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.PlaneWindow
import Canon.Other.Proofs.Manifold.Surface.IdealTriangulation

/-!
# Smooth faces of ideal triangulations

A continuous triangle that is injective inside is made smooth inside by precomposing with a self-map
of the standard triangle fixed on the sides. Smooth edges and smooth positive faces with the cutting
conditions assemble into an ideal triangulation.

## Main results

* `Canon.exists_smooth_triangle_reparametrisation`
* `Canon.IdealTriangulation.ofSmoothFaces`
-/

noncomputable section

open Set Filter Metric Function
open scoped Manifold ContDiff Topology

namespace Canon

variable {S : MarkedSurface}

/-- A topological triangle becomes smooth inside after a self-map of the standard triangle which
fixes its sides and vertices. -/
theorem exists_smooth_triangle_reparametrisation {G : EuclideanPlane → S.carrier}
    (hG : ContinuousOn G stdTriangle) (hi : InjOn G stdTriangleInterior)
    (hint : MapsTo G stdTriangleInterior S.interior) :
    ∃ ρ : EuclideanPlane → EuclideanPlane, ContinuousOn ρ stdTriangle ∧
      EqOn ρ id (stdTriangle \ stdTriangleInterior) ∧ MapsTo ρ stdTriangle stdTriangle ∧
      BijOn ρ stdTriangleInterior stdTriangleInterior ∧
      ∀ z ∈ stdTriangleInterior,
        IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanPlane) (𝓡∂ 2) ∞ (G ∘ ρ) z := by
  obtain ⟨F, hFc, hFi, hFb, -, hFcl, hFs, hFd, -⟩ :=
    BoundaryCollar.exists_straightening (fun i : Empty => i.elim)
      isJordanDomain_complexTriangleInterior (fun i => i.elim)
  rw [closure_complexTriangleInterior] at hFcl
  set e := planeToComplex
  set P : ℂ → EuclideanPlane := fun w => e.symm (F w)
  have hPc : ContinuousOn P (closedBall 0 1) := e.symm.continuous.comp_continuousOn hFc
  have hPcl : P '' closedBall 0 1 = stdTriangle := by
    rw [show P = ⇑e.symm ∘ F from rfl, image_comp, hFcl, complexTriangle]
    exact e.toEquiv.symm_image_image stdTriangle
  have hPb : P '' ball 0 1 = stdTriangleInterior := by
    rw [show P = ⇑e.symm ∘ F from rfl, image_comp, hFb, complexTriangleInterior]
    exact e.toEquiv.symm_image_image stdTriangleInterior
  have hPi : InjOn P (closedBall 0 1) := e.symm.injective.comp_injOn hFi
  obtain ⟨τ, hτc, hτS, hτm, hτb, hτd⟩ := exists_disc_reparametrisation (M := S.carrier)
    (G := G ∘ P)
    ((hG.comp hPc (mapsTo_iff_image_subset.2 hPcl.le)).mono ball_subset_closedBall)
    (hi.comp (hPi.mono ball_subset_closedBall) (mapsTo_iff_image_subset.2 hPb.le))
    (hint.comp (mapsTo_iff_image_subset.2 hPb.le))
  set Q := invFunOn P (closedBall 0 1)
  have hQP : ∀ w ∈ closedBall (0 : ℂ) 1, Q (P w) = w := fun w hw => hPi.leftInvOn_invFunOn hw
  have hQb : Q '' stdTriangleInterior = ball 0 1 := by
    rw [← hPb, image_image]
    exact (image_congr fun w hw => hQP w (ball_subset_closedBall hw)).trans (image_id' _)
  have hQm : MapsTo Q stdTriangle (closedBall 0 1) := fun z hz => by
    obtain ⟨w, hw, rfl⟩ := hPcl.superset hz
    rwa [hQP w hw]
  have hQc : ContinuousOn Q stdTriangle := by
    have := continuousOn_invFunOn (isCompact_closedBall (0 : ℂ) 1) hPc hPi
    rwa [hPcl] at this
  have hPbij : BijOn P (ball 0 1) stdTriangleInterior :=
    hPb ▸ (hPi.mono ball_subset_closedBall).bijOn_image
  have hQbij : BijOn Q stdTriangleInterior (ball 0 1) := by
    refine ⟨mapsTo_iff_image_subset.2 hQb.le, fun a ha b hb hab => ?_, hQb.superset⟩
    obtain ⟨u, hu, rfl⟩ := hPb.superset ha
    obtain ⟨v, hv, rfl⟩ := hPb.superset hb
    rw [hQP u (ball_subset_closedBall hu), hQP v (ball_subset_closedBall hv)] at hab
    rw [hab]
  refine ⟨P ∘ τ ∘ Q, hPc.comp (hτc.comp hQc hQm) (hτm.comp hQm), fun z hz => ?_,
    (mapsTo_iff_image_subset.2 hPcl.le).comp (hτm.comp hQm), hPbij.comp (hτb.comp hQbij),
    fun z hz => ?_⟩
  · obtain ⟨w, hw, rfl⟩ := hPcl.superset hz.1
    simp only [comp_apply, id_eq]
    rw [hQP w hw, hτS w (mem_sphere_zero_iff_norm.2
      ((mem_closedBall_zero_iff.1 hw).eq_of_not_lt fun h =>
        hz.2 (hPb ▸ mem_image_of_mem P (mem_ball_zero_iff.2 h))))]
  · obtain ⟨w, hw, rfl⟩ := hPb.superset hz
    have hF : ∀ u ∈ ball (0 : ℂ) 1, IsRegularAt F u := fun u hu =>
      IsRegularAt.of_injective rfl (hFs.contDiffAt (isOpen_ball.mem_nhds hu))
        ((injective_iff_map_eq_zero _).2 fun v hv => by
          have hw := hFd u hu
          set A := fderiv ℝ F u
          have he : (v.re : ℝ) • A 1 + (v.im : ℝ) • A Complex.I = 0 := by
            rw [← map_smul, ← map_smul, ← map_add]
            convert hv using 2
            apply Complex.ext <;> simp
          have hre := congrArg Complex.re he
          have him := congrArg Complex.im he
          simp only [planeWedge, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.add_re,
            Complex.add_im, Complex.real_smul, Complex.ofReal_re, Complex.ofReal_im,
            Complex.mul_re, Complex.zero_re, Complex.zero_im] at hw hre him
          have h1 : v.re * ((A 1).re * (A Complex.I).im + -(A 1).im * (A Complex.I).re) = 0 := by
            linear_combination (A Complex.I).im * hre - (A Complex.I).re * him
          have h2 : v.im * ((A 1).re * (A Complex.I).im + -(A 1).im * (A Complex.I).re) = 0 := by
            linear_combination (A 1).re * him - (A 1).im * hre
          exact Complex.ext ((mul_eq_zero.1 h1).resolve_right hw.ne')
            ((mul_eq_zero.1 h2).resolve_right hw.ne'))
    have hP : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, EuclideanPlane) ∞ P w :=
      (isLocalDiffeomorphAt_of_isRegularAt isOpen_ball hF hw).comp (K := 𝓘(ℝ, EuclideanPlane))
        (P := EuclideanPlane)
        ⟨e.symm.toDiffeomorph.toPartialDiffeomorph, mem_univ _, fun _ _ => rfl⟩
    refine hP.of_comp_right ((hτd w hw).congr_of_eventuallyEq ?_)
    filter_upwards [isOpen_ball.mem_nhds hw] with u hu
    simp only [comp_apply]
    rw [hQP u (ball_subset_closedBall hu)]

/-- Smooth edges and smooth positive faces that cut the surface as an ideal triangulation does,
as an ideal triangulation. -/
def IdealTriangulation.ofSmoothFaces {m n : ℕ} (edge : Fin m → IdealArc S)
    (side : Fin n → Fin 3 → Fin m) (face : Fin n → EuclideanPlane → S.carrier)
    (hc : ∀ f, ContinuousOn (face f) stdTriangle)
    (hi : ∀ f, InjOn (face f) stdTriangleInterior)
    (hd : ∀ f, ∀ z ∈ stdTriangleInterior,
      IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanPlane) (𝓡∂ 2) ∞ (face f) z)
    (hpos : ∀ f, ∀ z ∈ stdTriangleInterior, MarkedSurface.IsPositiveFrame (face f z)
      (mfderiv 𝓘(ℝ, EuclideanPlane) (𝓡∂ 2) (face f) z (EuclideanSpace.single 0 (1 : ℝ)))
      (mfderiv 𝓘(ℝ, EuclideanPlane) (𝓡∂ 2) (face f) z (EuclideanSpace.single 1 (1 : ℝ))))
    (hside : ∀ f k, BijOn (face f) (stdTriangleSide k) (edge (side f k)).inner)
    (hm : ∀ f, ∀ z ∈ stdTriangleInterior, face f z ∉ S.marked)
    (hee : Pairwise fun i j => Disjoint (edge i).inner (edge j).inner)
    (hff : Pairwise fun f g =>
      Disjoint (face f '' stdTriangleInterior) (face g '' stdTriangleInterior))
    (hef : ∀ i f, Disjoint (edge i).inner (face f '' stdTriangleInterior))
    (hcov : ∀ x, x ∈ S.marked ∨ (∃ i, x ∈ (edge i).inner) ∨
      ∃ f, x ∈ face f '' stdTriangleInterior)
    (h1 : ∀ i, (edge i).IsBoundary → {p : Fin n × Fin 3 | side p.1 p.2 = i}.ncard = 1)
    (h2 : ∀ i, (edge i).IsInterior → {p : Fin n × Fin 3 | side p.1 p.2 = i}.ncard = 2) :
    IdealTriangulation S :=
  { numEdges := m
    numFaces := n
    edge := edge
    side := side
    face := face
    face_continuousOn := hc
    face_injOn := hi
    face_contMDiffOn := fun f z hz => (hd f z hz).contMDiffAt.contMDiffWithinAt
    face_positive := hpos
    face_side := hside
    notMem_marked := hm
    edge_disjoint := hee
    face_disjoint := hff
    edge_face_disjoint := hef
    cover := hcov
    ncard_boundary := h1
    ncard_interior := h2 }

end Canon
