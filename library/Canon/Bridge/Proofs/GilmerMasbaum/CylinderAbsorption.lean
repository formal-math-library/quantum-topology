/-
A filling glued with the cylinder over its surface with straight strands.
-/
import Canon.Bridge.Proofs.WRT.PointVectors
import Canon.Lemmas.Bordism.CylinderEnds
import Canon.Lemmas.Bordism.CylinderUnitProduct
import Canon.Lemmas.FurtherNotions.TransverseEnds.DirectedLinks
import Canon.Lemmas.WRT.PointStateSpace.Relabel

/-!
# The cylinder with straight strands is absorbed

A 3-manifold with a tangle, glued to the cylinder of weight `0` over its surface with the straight
strands, is diffeomorphic to itself with one weight: the Maslov index of the gluing vanishes, as
the cylinder carries the Lagrangian of the surface to itself.  So in every such gluing the union
is a tangle at the cables, and the vector is the one of the 3-manifold.

## Main results

* `WRT.BandedPoints.IsTangle.image_diffeomorph`: tangles move along diffeomorphisms.
* `WRT.BandedPoints.IsTangle.of_isGluing`: the union is a tangle in one gluing as in another.
* `WRT.PointFilling.isTangle_cylinder`: the union with the straight strands is a tangle.
* `WRT.PointFilling.mk_cylinder_eq`: the vector of the union is that of the 3-manifold.
-/

open scoped Manifold ContDiff
open BordismB Set

noncomputable section

namespace WRT

variable {S : ExtendedSurface} {P : BandedPoints S}

/-- A tangle goes to a tangle under a diffeomorphism which carries the one collar to the other
near the boundary. -/
theorem BandedPoints.IsTangle.image_diffeomorph {X X' : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] [IsManifold (𝓡∂ (2 + 1)) ∞ X]
    [TopologicalSpace X'] [T2Space X'] [ChartedSpace (EuclideanHalfSpace (2 + 1)) X']
    [IsManifold (𝓡∂ (2 + 1)) ∞ X'] {c : EuclideanHalfSpace 1 × S.surface.carrier → X}
    {c' : EuclideanHalfSpace 1 × S.surface.carrier → X'} {L : Set X} (h : P.IsTangle c L)
    (φ : X ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ X')
    (hc : ∃ ε : ℝ, 0 < ε ∧ ∀ q : EuclideanHalfSpace 1 × S.surface.carrier,
      Manifold.halfLineCoord q.1 < ε → φ (c q) = c' q) : P.IsTangle c' (φ '' L) := by
  obtain ⟨hL, δ, hδ, hLc⟩ := h
  obtain ⟨ε, hε, hc⟩ := hc
  refine ⟨hL.map_diffeomorph φ fun j t _ =>
    hc _ (by simpa [Manifold.halfLineMk, Manifold.halfLineCoord] using hε),
    min δ ε, lt_min hδ hε, fun q hq => ?_⟩
  rw [← hc q (hq.trans_le (min_le_right _ _))]
  exact φ.injective.mem_set_image.trans (hLc q (hq.trans_le (min_le_left _ _)))

/-- If the union of subsets of two bordisms is a tangle in one of their gluings, it is one in
every other. -/
theorem BandedPoints.IsTangle.of_isGluing {M N : ClosedOrientedManifold 2} {W : BordismB M N}
    {C : BordismB N S.surface} {X X' : BordismB M S.surface} {j₁ : W.carrier → X.carrier}
    {j₂ : C.carrier → X.carrier} {i₁ : W.carrier → X'.carrier} {i₂ : C.carrier → X'.carrier}
    {L : Set W.carrier} {K : Set C.carrier} (h : IsGluing W C X j₁ j₂)
    (h' : IsGluing W C X' i₁ i₂) (hT : P.IsTangle X.outCollar (j₁ '' L ∪ j₂ '' K)) :
    P.IsTangle X'.outCollar (i₁ '' L ∪ i₂ '' K) := by
  obtain ⟨ψ, hψ₁, hψ₂⟩ := h.exists_comparison h'
  obtain ⟨ε, hε, hc⟩ := h.exists_outCollar
  obtain ⟨ε', hε', hc'⟩ := h'.exists_outCollar
  have hT' := hT.image_diffeomorph (c' := X'.outCollar)
    ((h.isLocalDiffeomorph_comparison h' hψ₁ hψ₂).diffeomorphOfBijective
      (h.bijective_comparison h' hψ₁ hψ₂))
    ⟨min ε ε', lt_min hε hε', fun q hq => by
      show ψ (X.outCollar q) = X'.outCollar q
      rw [← hc q (hq.trans_le (min_le_left _ _)), hψ₂, hc' q (hq.trans_le (min_le_right _ _))]⟩
  have hu : ψ '' (j₁ '' L ∪ j₂ '' K) = i₁ '' L ∪ i₂ '' K := by
    rw [image_union, image_image, image_image]
    exact congrArg₂ (fun f g => f '' L ∪ g '' K) (funext hψ₁) (funext hψ₂)
  exact hu ▸ hT'

/-- A gluing with the cylinder which is the 3-manifold itself is one of extended bordisms: the
cylinder carries the Lagrangian of the surface to itself. -/
theorem PointFilling.isGluing_extendedCylinder {E : ExtendedSurface} (W : ExtendedBordismB E S)
    {j₁ : W.toBordismB.carrier → W.toBordismB.carrier}
    {j₂ : (BordismB.cylinder S.surface).carrier → W.toBordismB.carrier}
    (hg : BordismB.IsGluing W.toBordismB (BordismB.cylinder S.surface) W.toBordismB j₁ j₂) :
    W.IsGluing (ExtendedBordismB.cylinder S.surface S.isLagrangian S.isLagrangian) W j₁ j₂ := by
  obtain ⟨β, hβ, hS⟩ := S.isLagrangian
  refine ⟨hg, β, hβ, ?_⟩
  have hb : (BordismB.cylinder S.surface).pullLagrangian S.lagrangian = S.lagrangian := by
    refine (map_comap_map_outEnd_relabelIn_cylinder (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞)
      (Manifold.Orientation.Preserves.id _) S.lagrangian).trans ?_
    exact (congrArg (fun L => S.lagrangian.map L)
      (AlgebraicTopology.singularCohomologyB.map_id ℝ ℝ 1)).trans (Submodule.map_id _)
  show W.weight = W.weight + 0 - β.maslovIndexB
    (W.toBordismB.pushLagrangian E.lagrangian) S.lagrangian
    ((BordismB.cylinder S.surface).pullLagrangian S.lagrangian)
  have : FiniteDimensional ℝ (AlgebraicTopology.singularCohomologyB ℝ S.surface.carrier ℝ 1) :=
    AlgebraicTopology.singularCohomologyB.finite_one_of_compactSpace ℝ ℝ (𝓡 2) S.surface.carrier
  rw [hb, LinearMap.BilinForm.maslovIndexB_self_right_of_isotropic _ _ hS.1]
  simp

namespace PointFilling

/-- A 3-manifold with a tangle is a gluing of itself and the cylinder of weight `0`, its tangle
the union of the images of the tangle and of the straight strands. -/
theorem exists_isGluing_cylinder_self (F : PointFilling P) :
    ∃ (j₁ : F.2.1.toBordismB.carrier → F.2.1.toBordismB.carrier)
      (j₂ : (BordismB.cylinder S.surface).carrier → F.2.1.toBordismB.carrier),
      F.2.1.IsGluing (ExtendedBordismB.cylinder S.surface S.isLagrangian S.isLagrangian)
          F.2.1 j₁ j₂ ∧
        F.2.2.1 = j₁ '' F.2.2.1 ∪ j₂ '' P.strands := by
  obtain ⟨j₁, j₂, hg, hset⟩ := exists_isGluing_cylinder_of_product F.2.1.toBordismB F.2.2.2.2
  exact ⟨j₁, j₂, isGluing_extendedCylinder F.2.1 hg, hset.symm⟩

/-- **The straight strands continue a tangle**: in every gluing with the cylinder the union is a
tangle at the cables. -/
theorem isTangle_cylinder (F : PointFilling P) {WZ : ExtendedBordismB F.1.1 S}
    {j₁ : F.2.1.toBordismB.carrier → WZ.toBordismB.carrier}
    {j₂ : (BordismB.cylinder S.surface).carrier → WZ.toBordismB.carrier}
    (h : F.2.1.IsGluing (ExtendedBordismB.cylinder S.surface S.isLagrangian S.isLagrangian)
      WZ j₁ j₂) :
    P.IsTangle WZ.toBordismB.outCollar (j₁ '' F.2.2.1 ∪ j₂ '' P.strands) := by
  obtain ⟨i₁, i₂, hi, hset⟩ := F.exists_isGluing_cylinder_self
  exact BandedPoints.IsTangle.of_isGluing hi.1 h.1 (hset ▸ F.2.2.2)

/-- **The cylinder with straight strands is absorbed**: its gluing with a 3-manifold with a
tangle has the vector of that 3-manifold. -/
theorem mk_cylinder_eq {p : ℕ} {A : ℂˣ} (hp : 3 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
    (F : PointFilling P) {WZ : ExtendedBordismB F.1.1 S}
    {j₁ : F.2.1.toBordismB.carrier → WZ.toBordismB.carrier}
    {j₂ : (BordismB.cylinder S.surface).carrier → WZ.toBordismB.carrier}
    (h : F.2.1.IsGluing (ExtendedBordismB.cylinder S.surface S.isLagrangian S.isLagrangian)
      WZ j₁ j₂)
    {LX : Set WZ.toBordismB.carrier} (hLX : P.IsTangle WZ.toBordismB.outCollar LX)
    (hset : LX = j₁ '' F.2.2.1 ∪ j₂ '' P.strands) :
    PointStateSpace.mk p A (⟨F.1, WZ, LX, hLX⟩ : PointFilling P) = PointStateSpace.mk p A F := by
  obtain ⟨i₁, i₂, hi, hset'⟩ := F.exists_isGluing_cylinder_self
  exact PointStateSpace.mk_eq_mk_of_isGluing hp hA h hi hset hset'

end PointFilling

end WRT

end
