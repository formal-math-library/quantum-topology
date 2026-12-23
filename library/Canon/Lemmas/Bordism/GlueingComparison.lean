/-
Comparison of two glueings of a marked surface.
-/
import Canon.Bordism.MarkedGlueing
import Canon.Lemmas.Manifold.LocalRightInverse
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.SingularCohomology.Basic

/-!
# Comparison of two glueings of a marked surface

Let `G₁` and `G₂` be glueing data which exhibit two marked surfaces as glueings of one marked
surface, at the same pair of points and by the same glueing map, and let `h` be a map of the
first glued surface to the second which matches the two collapses.  Off the seam the map `h` is
the second collapse inverted after the first, so it is smooth there, its differentials are
invertible and carry the orientation of the first glueing to that of the second, and they carry
the ray at each marked point to the ray at its image.  If `h` is continuous, it pulls the
Lagrangian subgroup of the second glueing back onto that of the first.

## Main results

* `BordismB.MarkedSurface.Glueing.mem_range_seam_iff`, `isClosed_range_seam`: the seam is the
  closed set of the points which the collapse sends to the first point.
* `BordismB.MarkedSurface.Glueing.contMDiffAt_of_collapse_eq`, `preservesAt_of_collapse_eq`:
  the map `h` is smooth and preserves the orientation off the seam.
* `BordismB.MarkedSurface.Glueing.exists_rayMap_eq_of_collapse_eq`: the differential of `h`
  carries the rays at the marked points to the rays at their images.
* `BordismB.MarkedSurface.Glueing.lagrangian_eq_map_of_collapse_eq`: a continuous `h` pulls the
  second Lagrangian subgroup back onto the first.
-/

open AlgebraicTopology
open scoped Manifold ContDiff Topology

namespace BordismB.MarkedSurface.Glueing

variable {S S' S₁ S₂ : MarkedSurface} {p q : S.points}
  {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}

/-- The points of the seam are the points which the collapse sends to the first point. -/
theorem mem_range_seam_iff (G : S.Glueing p q c S') (y : S'.surface.carrier) :
    y ∈ Set.range G.seam ↔ G.collapse y = p := by
  constructor
  · rintro ⟨u, rfl⟩
    exact G.collapse_seam u
  · intro h
    by_contra hy
    exact G.bijOn_collapse.mapsTo hy (by rw [h]; exact Set.mem_insert _ _)

/-- The collapse sends no point to the second point. -/
theorem collapse_ne_right (G : S.Glueing p q c S') (y : S'.surface.carrier) :
    G.collapse y ≠ q := fun h => by
  by_cases hy : y ∈ Set.range G.seam
  · exact G.isGlueingMap.1 (Subtype.ext (((G.mem_range_seam_iff y).1 hy).symm.trans h))
  · exact G.bijOn_collapse.mapsTo hy (by rw [h]; exact Set.mem_insert_of_mem _ rfl)

/-- The seam is a closed subset of the glued surface. -/
theorem isClosed_range_seam (G : S.Glueing p q c S') : IsClosed (Set.range G.seam) := by
  have hpt : IsClosed ({pinchMap (p : S.surface.carrier) q p} :
      Set (Pinch (p : S.surface.carrier) (q : S.surface.carrier))) := by
    have hquot : Topology.IsQuotientMap (pinchMap (p : S.surface.carrier) q) :=
      isQuotientMap_quotient_mk'
    rw [← hquot.isClosed_preimage]
    have h : (pinchMap (p : S.surface.carrier) q ⁻¹' {pinchMap (p : S.surface.carrier) q p} :
        Set S.surface.carrier) = {(p : S.surface.carrier), (q : S.surface.carrier)} := by
      ext x
      rw [Set.mem_preimage, Set.mem_singleton_iff, pinchMap_eq_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      constructor
      · rintro (h | ⟨h, -⟩ | ⟨h, -⟩)
        · exact Or.inl h
        · exact Or.inl h
        · exact Or.inr h
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inr ⟨h, rfl⟩)
    rw [h]
    exact (Set.toFinite _).isClosed
  have h : Set.range G.seam = (fun y => pinchMap (p : S.surface.carrier) q (G.collapse y)) ⁻¹'
      {pinchMap (p : S.surface.carrier) q p} := by
    ext y
    rw [G.mem_range_seam_iff, Set.mem_preimage, Set.mem_singleton_iff, pinchMap_eq_iff]
    constructor
    · exact fun h => Or.inl h
    · rintro (h | ⟨h, -⟩ | ⟨h, -⟩)
      · exact h
      · exact h
      · exact absurd h (G.collapse_ne_right y)
  rw [h]
  exact hpt.preimage G.continuous_pinch

/-- The collapse is smooth at each point off the seam. -/
theorem contMDiffAt_collapse (G : S.Glueing p q c S') {y : S'.surface.carrier}
    (hy : y ∉ Set.range G.seam) : ContMDiffAt (𝓡 2) (𝓡 2) ∞ G.collapse y :=
  (G.contMDiffOn_collapse y hy).contMDiffAt (G.isClosed_range_seam.isOpen_compl.mem_nhds hy)

/-- A map between two glueings which matches the collapses sends the points off the first seam
to points off the second seam. -/
theorem notMem_range_seam_of_collapse_eq (G₁ : S.Glueing p q c S₁) (G₂ : S.Glueing p q c S₂)
    {y : S₁.surface.carrier} {z : S₂.surface.carrier} (hc : G₂.collapse z = G₁.collapse y)
    (hy : y ∉ Set.range G₁.seam) : z ∉ Set.range G₂.seam := fun hz =>
  hy ((G₁.mem_range_seam_iff y).2 (hc.symm.trans ((G₂.mem_range_seam_iff z).1 hz)))

/-- Near a point off the seam, a map between two glueings which matches the collapses is the
first collapse followed by a local inverse of the second, which is smooth and preserves the
orientation. -/
theorem exists_eventuallyEq_comp_collapse (G₁ : S.Glueing p q c S₁) (G₂ : S.Glueing p q c S₂)
    {h : S₁.surface.carrier → S₂.surface.carrier} (hc : ∀ y, G₂.collapse (h y) = G₁.collapse y)
    {y : S₁.surface.carrier} (hy : y ∉ Set.range G₁.seam) :
    ∃ g : S.surface.carrier → S₂.surface.carrier,
      ContMDiffAt (𝓡 2) (𝓡 2) ∞ g (G₁.collapse y) ∧
        S.surface.orientation.PreservesAt S₂.surface.orientation g (G₁.collapse y) ∧
          h =ᶠ[𝓝 y] g ∘ G₁.collapse := by
  have hz : h y ∉ Set.range G₂.seam := G₁.notMem_range_seam_of_collapse_eq G₂ (hc y) hy
  have hd₂ : ContMDiffAt (𝓡 2) (𝓡 2) ∞ G₂.collapse (h y) := G₂.contMDiffAt_collapse hz
  have hd₁ : ContMDiffAt (𝓡 2) (𝓡 2) ∞ G₁.collapse y := G₁.contMDiffAt_collapse hy
  obtain ⟨A, hA, -⟩ := G₂.preservesAt_collapse (h y) hz
  have hbij : Function.Bijective (mfderiv (𝓡 2) (𝓡 2) G₂.collapse (h y)) := by
    have hfun : ⇑(mfderiv (𝓡 2) (𝓡 2) G₂.collapse (h y)) = ⇑A := funext fun v => (hA v).symm
    rw [hfun]
    exact A.bijective
  obtain ⟨g, hg1, hg2, hg3⟩ :=
    Manifold.exists_contMDiffAt_rightInverse (n := ∞) (by simp) hd₂ hbij
  have hleft : g ∘ G₂.collapse =ᶠ[𝓝 (h y)] id := by
    filter_upwards [hd₂.continuousAt.eventually hg3,
      G₂.isClosed_range_seam.isOpen_compl.mem_nhds hz] with z hz3 hzs
    exact G₂.bijOn_collapse.injOn (G₂.notMem_range_seam_of_collapse_eq G₂ hz3 hzs) hzs hz3
  have hgo : S.surface.orientation.PreservesAt S₂.surface.orientation g (G₂.collapse (h y)) :=
    Manifold.Orientation.PreservesAt.of_comp_right (G₂.preservesAt_collapse (h y) hz)
      ((Manifold.Orientation.preservesAt_id _ _).congr_of_eventuallyEq hleft.symm)
      (hg2.mdifferentiableAt (by simp)) (hd₂.mdifferentiableAt (by simp))
  rw [hc y] at hg2 hg3 hgo
  refine ⟨g, hg2, hgo, ?_⟩
  filter_upwards [hd₁.continuousAt.eventually hg3,
    G₁.isClosed_range_seam.isOpen_compl.mem_nhds hy] with y' hy3 hys
  exact G₂.bijOn_collapse.injOn (G₁.notMem_range_seam_of_collapse_eq G₂ (hc y') hys)
    (G₁.notMem_range_seam_of_collapse_eq G₂ hy3 hys) ((hc y').trans hy3.symm)

/-- A map between two glueings which matches the collapses is smooth off the seam. -/
theorem contMDiffAt_of_collapse_eq (G₁ : S.Glueing p q c S₁) (G₂ : S.Glueing p q c S₂)
    {h : S₁.surface.carrier → S₂.surface.carrier} (hc : ∀ y, G₂.collapse (h y) = G₁.collapse y)
    {y : S₁.surface.carrier} (hy : y ∉ Set.range G₁.seam) : ContMDiffAt (𝓡 2) (𝓡 2) ∞ h y := by
  obtain ⟨g, hg, -, hgh⟩ := G₁.exists_eventuallyEq_comp_collapse G₂ hc hy
  exact (hg.comp y (G₁.contMDiffAt_collapse hy)).congr_of_eventuallyEq hgh

/-- Off the seam, the differential of a map between two glueings which matches the collapses is
invertible and carries the orientation of the first glueing to that of the second. -/
theorem preservesAt_of_collapse_eq (G₁ : S.Glueing p q c S₁) (G₂ : S.Glueing p q c S₂)
    {h : S₁.surface.carrier → S₂.surface.carrier} (hc : ∀ y, G₂.collapse (h y) = G₁.collapse y)
    {y : S₁.surface.carrier} (hy : y ∉ Set.range G₁.seam) :
    S₁.surface.orientation.PreservesAt S₂.surface.orientation h y := by
  obtain ⟨g, hg, hgo, hgh⟩ := G₁.exists_eventuallyEq_comp_collapse G₂ hc hy
  exact (hgo.comp (G₁.preservesAt_collapse y hy) (hg.mdifferentiableAt (by simp))
    ((G₁.contMDiffAt_collapse hy).mdifferentiableAt (by simp))).congr_of_eventuallyEq hgh.symm

/-- The differential of a map between two glueings which matches the collapses carries the ray
of the first glueing at each marked point to the ray of the second at its image. -/
theorem exists_rayMap_eq_of_collapse_eq (G₁ : S.Glueing p q c S₁) (G₂ : S.Glueing p q c S₂)
    {h : S₁.surface.carrier → S₂.surface.carrier} (hc : ∀ y, G₂.collapse (h y) = G₁.collapse y)
    (y : S₁.points) (z : S₂.points) (hz : h y = z) :
    ∃ D : TangentSpace (𝓡 2) (y : S₁.surface.carrier) ≃ₗ[ℝ]
        TangentSpace (𝓡 2) (z : S₂.surface.carrier),
      (∀ v, D v = mfderiv (𝓡 2) (𝓡 2) h y v) ∧ Module.Ray.map D (S₁.ray y) = S₂.ray z := by
  obtain ⟨z, hzm⟩ := z
  dsimp only at hz
  subst hz
  have hy : (y : S₁.surface.carrier) ∉ Set.range G₁.seam := ((G₁.mem_points_iff y).1 y.2).1
  have hzs : h y ∉ Set.range G₂.seam := ((G₂.mem_points_iff (h y)).1 hzm).1
  obtain ⟨D₁, hD₁, hr₁⟩ := G₁.ray_eq y ⟨G₁.collapse y, ((G₁.mem_points_iff y).1 y.2).2⟩ rfl
  obtain ⟨D₂, hD₂, hr₂⟩ := G₂.ray_eq ⟨h y, hzm⟩ ⟨G₁.collapse y, ((G₁.mem_points_iff y).1 y.2).2⟩
    (hc y)
  have hcomp : G₁.collapse = G₂.collapse ∘ h := funext fun y => (hc y).symm
  have hchain : mfderiv (𝓡 2) (𝓡 2) G₁.collapse y =
      (mfderiv (𝓡 2) (𝓡 2) G₂.collapse (h y)).comp (mfderiv (𝓡 2) (𝓡 2) h y) := by
    rw [hcomp]
    exact mfderiv_comp (y : S₁.surface.carrier)
      ((G₂.contMDiffAt_collapse hzs).mdifferentiableAt (by simp))
      ((G₁.contMDiffAt_of_collapse_eq G₂ hc hy).mdifferentiableAt (by simp))
  refine ⟨D₁.trans D₂.symm, fun v => ?_, ?_⟩
  · refine D₂.injective ?_
    change D₂ (D₂.symm (D₁ v)) = D₂ (mfderiv (𝓡 2) (𝓡 2) h y v)
    rw [LinearEquiv.apply_symm_apply, hD₁, hD₂, hchain]
    rfl
  · have htrans : Module.Ray.map (D₁.trans D₂.symm) (S₁.ray y) =
        Module.Ray.map D₂.symm (Module.Ray.map D₁ (S₁.ray y)) := by
      induction S₁.ray y using Module.Ray.ind with
      | h v hv => rfl
    rw [htrans, hr₁, ← hr₂, ← Module.Ray.map_symm, Equiv.symm_apply_apply]

/-- A continuous map between two glueings which matches the collapses pulls the Lagrangian
subgroup of the second glueing back onto that of the first. -/
theorem lagrangian_eq_map_of_collapse_eq (G₁ : S.Glueing p q c S₁) (G₂ : S.Glueing p q c S₂)
    (h : C(S₁.surface.carrier, S₂.surface.carrier))
    (hc : ∀ y, G₂.collapse (h y) = G₁.collapse y) :
    S₁.lagrangian = S₂.lagrangian.map (singularCohomologyB.map ℤ ℤ 1 h) := by
  have hq : (⟨fun y => pinchMap (p : S.surface.carrier) q (G₁.collapse y), G₁.continuous_pinch⟩ :
        C(S₁.surface.carrier, Pinch (p : S.surface.carrier) q)) =
      (⟨fun y => pinchMap (p : S.surface.carrier) q (G₂.collapse y), G₂.continuous_pinch⟩ :
        C(S₂.surface.carrier, Pinch (p : S.surface.carrier) q)).comp h :=
    ContinuousMap.ext fun y => congrArg (pinchMap (p : S.surface.carrier) q) (hc y).symm
  rw [G₁.lagrangian_eq, G₂.lagrangian_eq, ← Submodule.map_comp, ← singularCohomologyB.map_comp,
    hq]

end BordismB.MarkedSurface.Glueing
