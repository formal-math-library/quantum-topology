/-
The exterior of a modelled filling as a test, and its links as links of space.
-/
import Canon.Bridge.Proofs.BHMV.DomainLinks
import Canon.Bridge.Proofs.BHMV.ExtendedValue
import Canon.Bridge.Proofs.GilmerMasbaum.HandlebodyModel.DomainFilling

/-!
# The exterior of a modelled filling

The exterior of the domain of a modelled filling, with a weight, is a test of the surface.  Its
links that miss the point at infinity are the links of space that miss the domain.

## Main definitions

* `Canon.InteriorModel.exteriorTest`: the test;
* `Canon.InteriorModel.outerMap`, `outerLink`: its points and links in space;
* `Canon.InteriorModel.farShift`: space in the sphere, the chosen point at the far pole.

## Main results

* `Canon.InteriorModel.exists_outerLink_support_eq`: links of space outside come from the test;
* `Canon.InteriorModel.connectedSpace_exterior`: the exterior is connected.
-/

noncomputable section

open Set Function Topology
open Canon.Manifold
open scoped Manifold ContDiff

namespace Canon.InteriorModel

/-- Space in the sphere, a chosen point at the far pole. -/
def farShift (v₀ v : EuclideanSpace ℝ (Fin 3)) : SphereThree :=
  Tie.farPoint (v - v₀)

theorem contMDiff_farShift (v₀ : EuclideanSpace ℝ (Fin 3)) :
    ContMDiff (𝓡 3) (𝓡 3) ∞ (farShift v₀) :=
  Tie.isLocalDiffeomorph_farPoint.contMDiff.comp (contDiff_id.sub contDiff_const).contMDiff

theorem injective_farShift (v₀ : EuclideanSpace ℝ (Fin 3)) : Injective (farShift v₀) := by
  refine Injective.comp (fun u w h => ?_) sub_left_injective
  have hr : ∀ u, GenusSum.reflectX (GenusSum.reflectX u) = u := fun u => by
    ext j; fin_cases j <;> simp [GenusSum.reflectX_apply]
  exact LeftInverse.injective hr
    (antiStereoChart.symm.injOn (mem_univ _) (mem_univ _) h)

theorem isOrientationPreserving_farShift (v₀ : EuclideanSpace ℝ (Fin 3)) :
    IsOrientationPreserving (standardOrientation 3) (ManifoldOrientation.sphere 3)
      (farShift v₀) := fun v =>
  PreservesOrientationAt.comp (g := Tie.farPoint) (f := fun p => p - v₀)
    (Tie.isOrientationPreserving_farPoint _)
    (EmbeddedDomain.preservesOrientationAt_sub_const v₀ v)
    (Tie.isLocalDiffeomorph_farPoint.mdifferentiable (by simp) _)
    ((contDiff_id.sub contDiff_const).contMDiff.mdifferentiableAt (n := ∞) (by simp))

variable {genera : List ℕ} {S : ExtendedSurface}
  {H : WeightedBordism ExtendedSurface.empty S} [Nonempty (standardHandlebodyUnion genera)]
  {j : standardHandlebodyUnion genera → H.bordism.carrier} (hj : IsModel H.bordism j)
  {p₀ : standardHandlebodyUnion genera} (hp₀ : p₀ ∉ range (collar j))

/-- The exterior of the domain with a weight, as a test of the surface. -/
def exteriorTest (w : ℤ) : WeightedBordism S ExtendedSurface.empty :=
  ⟨(exterior hj hp₀).cofilling (isOrientationPreserving_exterior hj hp₀), w⟩

/-- A point of the exterior in space. -/
def outerMap (z : (exterior hj hp₀).Space) : EuclideanSpace ℝ (Fin 3) :=
  Tie.inversion ((exterior hj hp₀).val z) + p₀

theorem injective_outerMap : Injective (outerMap hj hp₀) := fun z z' h => by
  refine (exterior hj hp₀).val_injective ?_
  rw [← Tie.inversion_inversion ((exterior hj hp₀).val z), add_right_cancel h,
    Tie.inversion_inversion]

theorem notMem_zero_exterior {z : (exterior hj hp₀).Space}
    (hz : z ∈ (collarModel 2).interior (exterior hj hp₀).Space) :
    z ∉ (exterior hj hp₀).collar '' {q | q.2 = 0} := by
  rw [← ModelWithCorners.compl_boundary, mem_compl_iff] at hz
  rwa [← (exterior hj hp₀).boundary_eq]

theorem isLocalDiffeomorphAt_outerMap {z : (exterior hj hp₀).Space}
    (hz : z ∈ (collarModel 2).interior (exterior hj hp₀).Space)
    (hz0 : (exterior hj hp₀).val z ≠ 0) :
    IsLocalDiffeomorphAt (collarModel 2) (𝓡 3) ∞ (outerMap hj hp₀) z :=
  (((exterior hj hp₀).isLocalDiffeomorphAt_val (notMem_zero_exterior hj hp₀ hz)).comp _ _
    (Tie.isLocalDiffeomorphAt_inversion hz0)).comp _ _
      (StandardPair.isLocalDiffeomorph_add_const _ _)

/-- An interior point of the exterior lies in space outside the domain. -/
theorem outerMap_notMem_lowerPart {z : (exterior hj hp₀).Space}
    (hz : z ∈ (collarModel 2).interior (exterior hj hp₀).Space)
    (hz0 : (exterior hj hp₀).val z ≠ 0) :
    outerMap hj hp₀ z ∉ IsBoundaryCollar.lowerPart (collar j) (StandardPair.height 0) := by
  rintro ⟨q, hq, hqz⟩
  set D := StandardPair.domain hj.isBoundaryCollar p₀
  set v := (exterior hj hp₀).val z with hv
  have hmem : Tie.inversion v ∈ D.carrier := ⟨q, hq, sub_eq_iff_eq_add.2 hqz⟩
  obtain ⟨⟨x, s⟩, hs, hxs⟩ : Tie.inversion v ∈ D.collarMap '' {p | p.2 = 0} := by
    by_contra hcon
    exact (((exterior hj hp₀).val_mem z).resolve_left hz0) ⟨hmem, hcon⟩
  obtain rfl : s = 0 := hs
  refine notMem_zero_exterior hj hp₀ hz ((exterior hj hp₀).val_mem_image_zero_iff.1
    ⟨(x, 0), rfl, ?_⟩)
  show Tie.inversion (D.collarMap (x, -0)) = v
  rw [neg_zero, hxs, Tie.inversion_inversion]

/-- A link of the interior of the exterior that misses the point at infinity, in space. -/
def outerLink (K : FramedLink (collarModel 2) (exterior hj hp₀).Space)
    (hK : ∀ i t, (K.band i t).proj ∈ (collarModel 2).interior (exterior hj hp₀).Space)
    (hK0 : ∀ i t, (exterior hj hp₀).val (K.band i t).proj ≠ 0) :
    FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
  K.mapAt (f := outerMap hj hp₀) (injective_outerMap hj hp₀)
    fun i t => isLocalDiffeomorphAt_outerMap hj hp₀ (hK i t) (hK0 i t)

theorem disjoint_outerLink_lowerPart (K : FramedLink (collarModel 2) (exterior hj hp₀).Space)
    {hK hK0} : Disjoint (outerLink hj hp₀ K hK hK0).image
      (IsBoundaryCollar.lowerPart (collar j) (StandardPair.height 0)) := by
  refine disjoint_left.2 fun x hx hx' => ?_
  obtain ⟨i, t, rfl⟩ := FramedLink.mem_image.1 hx
  exact outerMap_notMem_lowerPart hj hp₀ (hK i t) (hK0 i t) hx'

/-- A link outside the handlebodies is the link in space of a link of the exterior. -/
theorem exists_outerLink_support_eq (K : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
    (hK : Disjoint K.image (standardHandlebodyUnion genera : Set (EuclideanSpace ℝ (Fin 3)))) :
    ∃ (L : FramedLink (collarModel 2) (exterior hj hp₀).Space)
      (hL : ∀ i t, (L.band i t).proj ∈ (collarModel 2).interior (exterior hj hp₀).Space)
      (hL0 : ∀ i t, (exterior hj hp₀).val (L.band i t).proj ≠ 0),
      (outerLink hj hp₀ L hL hL0).support = K.support := by
  set Y := exterior hj hp₀ with hY
  set D := StandardPair.domain hj.isBoundaryCollar p₀
  let O : Set Y.Space := (collarModel 2).interior Y.Space ∩ {z | Y.val z ≠ 0}
  have hO : IsOpen O := ((collarModel 2).isOpen_interior (n := ∞) (by simp)).inter
    (isOpen_ne.preimage Y.continuous_val)
  have : Nonempty Y.Space := ⟨⟨0, zero_mem_exterior hj hp₀⟩⟩
  have hKO : K.image ⊆ outerMap hj hp₀ '' O := by
    intro v hv
    have hout : v ∉ standardHandlebodyUnion genera := fun h => disjoint_left.1 hK hv h
    have hv0 : v - p₀ ≠ 0 := fun h => hout (sub_eq_zero.1 h ▸ p₀.2)
    have hD : v - p₀ ∉ D.carrier := fun ⟨q, _, hq⟩ => hout (sub_left_injective hq ▸ q.2)
    let z : Y.Space := ⟨Tie.inversion (v - p₀),
      .inr fun h => hD (by rw [Tie.inversion_inversion] at h; exact h.1)⟩
    have hz0 : Y.val z ≠ 0 := Tie.inversion_ne_zero hv0
    refine ⟨z, ⟨?_, hz0⟩, show Tie.inversion (Tie.inversion (v - p₀)) + p₀ = v by
      rw [Tie.inversion_inversion, sub_add_cancel]⟩
    rw [← ModelWithCorners.compl_boundary, mem_compl_iff]
    intro h
    rw [Y.boundary_eq, ← Y.val_mem_image_zero_iff] at h
    obtain ⟨⟨x, s⟩, hs, hx⟩ := h
    obtain rfl : s = 0 := hs
    have hx' : Tie.inversion (D.collarMap (x, -0)) = Tie.inversion (v - p₀) := hx
    have e := congrArg Tie.inversion hx'
    rw [Tie.inversion_inversion, Tie.inversion_inversion, neg_zero] at e
    exact hD (e ▸ (D.mem_carrier_iff _).2 le_rfl)
  obtain ⟨L, hLO, hL⟩ := FramedLink.exists_lift_of_injective (I := collarModel 2) K
    (f := outerMap hj hp₀) (injective_outerMap hj hp₀) hO
    (fun z hz => isLocalDiffeomorphAt_outerMap hj hp₀ hz.1 hz.2) hKO
  exact ⟨L, fun i t => (hLO (L.proj_band_mem_image i t)).1,
    fun i t => (hLO (L.proj_band_mem_image i t)).2, (FramedLink.support_mapAt L _ _).trans hL⟩

/-- The exterior of the domain of a connected surface is connected. -/
theorem connectedSpace_exterior [ConnectedSpace S.surface.carrier] :
    ConnectedSpace (exterior hj hp₀).Space := by
  obtain ⟨Ψ, -, -⟩ := (exterior hj hp₀).exists_diffeomorph_sphere
    (isOrientationPreserving_exterior hj hp₀) (zero_mem_exterior hj hp₀)
    (zero_notMem_range_exterior hj hp₀)
  have : ConnectedSpace SphereThree := Subtype.connectedSpace
    (isConnected_sphere (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0
      zero_le_one)
  let G := (filling hj hp₀).gluing
    ((exterior hj hp₀).cofilling (isOrientationPreserving_exterior hj hp₀))
  have hc : ConnectedSpace G.Space := Ψ.symm.surjective.connectedSpace Ψ.symm.continuous
  exact G.connectedSpace_right

end Canon.InteriorModel

end
