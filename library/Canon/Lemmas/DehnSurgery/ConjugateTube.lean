/-
Dehn surgery measured in a tube with the same exterior, boundary tori and slope curves.
-/
import Canon.Lemmas.Knot.OrientedLongitude
import Canon.Lemmas.Manifold3.DehnSurgery

/-!
# Dehn surgery and conjugated tubes

A Dehn surgery is measured in a tube through its exterior, its boundary tori and the curves of
the slopes on them.  The tube conjugated on some components keeps these for the slope `0/1`.

## Main results

* `Manifold3.IsDehnSurgeryVia.of_exterior_eq`: change of the tube.
* `Manifold3.IsDehnSurgery.conjOn`: surgery with coefficients `0/1` in the conjugated tube.
-/

open scoped Manifold ContDiff
open Metric Set

noncomputable section

namespace Knot.Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Link (𝓡 3) M n}

/-- The tube conjugated on some components has the same open tubular neighbourhood. -/
theorem openTube_conjOn (T : Tube L) (c : Fin n → Bool) :
    (T.conjOn c).openTube = T.openTube :=
  iUnion_congr fun i => T.conjOn_image c i fun w w' h hw => by
    rw [mem_ball_zero_iff] at hw ⊢
    rwa [← h]

/-- The tube conjugated on some components has the same exterior. -/
theorem exterior_conjOn (T : Tube L) (c : Fin n → Bool) :
    (T.conjOn c).exterior = T.exterior :=
  congrArg compl (T.openTube_conjOn c)

/-- The tube conjugated on some components has the same boundary tori. -/
theorem boundaryTorus_conjOn (T : Tube L) (c : Fin n → Bool) (i : Fin n) :
    (T.conjOn c).boundaryTorus i = T.boundaryTorus i :=
  T.conjOn_image c i fun w w' h hw => by
    rw [mem_sphere_zero_iff_norm] at hw ⊢
    rwa [← h]

end Knot.Tube

namespace Manifold3

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L L' : Knot.Link (𝓡 3) M n}

/-- Gluing maps of a Dehn surgery measured in a tube `T` are gluing maps of the Dehn surgery
measured in any tube `T'` with the same exterior, the same boundary tori and the same curves of
the given slopes on them. -/
theorem IsDehnSurgeryVia.of_exterior_eq {T : Knot.Tube L} {T' : Knot.Tube L'} {p q : Fin n → ℤ}
    {W : Type*} [TopologicalSpace W] {j : T.exterior → W}
    {g : Fin n → closedBall (0 : ℂ) 1 × Circle → W} (h : IsDehnSurgeryVia T p q j g)
    (hext : T'.exterior = T.exterior) (hbd : ∀ i, T'.boundaryTorus i = T.boundaryTorus i)
    (hcurve : ∀ i u, tubeCurve T' i (p i) (q i) u = tubeCurve T i (p i) (q i) u) :
    IsDehnSurgeryVia T' p q (fun x => j ⟨x.1, hext ▸ x.2⟩) g := by
  obtain ⟨c, hc, h1, h2, h3, h4, h5, h6, h7⟩ := h
  have hj : (fun x : T'.exterior => j ⟨x.1, hext ▸ x.2⟩) = j ∘ Homeomorph.setCongr hext := rfl
  have himg : ∀ i, (Homeomorph.setCongr hext) '' (Subtype.val ⁻¹' T'.boundaryTorus i) =
      Subtype.val ⁻¹' T.boundaryTorus i := by
    intro i
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hy' : (y : M) ∈ T.boundaryTorus i := hbd i ▸ hy
      exact hy'
    · intro hx
      refine ⟨(Homeomorph.setCongr hext).symm x, ?_, by simp⟩
      have hx' : (x : M) ∈ T'.boundaryTorus i := (hbd i).symm ▸ hx
      exact hx'
  refine ⟨fun i u => (Homeomorph.setCongr hext).symm (c i u),
    fun i u => (hc i u).trans (hcurve i u).symm, ?_⟩
  rw [hj]
  refine ⟨h1.comp (Homeomorph.setCongr hext).isClosedEmbedding, h2, h3, ?_, fun i => ?_,
    fun i => ?_, fun i u => ?_⟩
  · rw [(Homeomorph.setCongr hext).surjective.range_comp]
    exact h4
  · rw [(Homeomorph.setCongr hext).surjective.range_comp, image_comp, himg]
    exact h5 i
  · rw [image_comp, himg]
    exact h6 i
  · rw [h7 i u]
    simp

/-- A Dehn surgery with coefficients `0/1` measured in a tube is a Dehn surgery with
coefficients `0/1` measured in the tube conjugated on some components: the exterior and the
parallels are the same. -/
theorem IsDehnSurgery.conjOn {T : Knot.Tube L} {W : Type*} [TopologicalSpace W]
    (h : IsDehnSurgery T (fun _ => 0) (fun _ => 1) W) (c : Fin n → Bool) :
    IsDehnSurgery (T.conjOn c) (fun _ => 0) (fun _ => 1) W := by
  obtain ⟨j, g, hv⟩ := h.exists_via
  have hN : TopManifold.IsTopologicalManifold 3 (T.conjOn c).exterior := by
    rw [T.exterior_conjOn c]
    exact h.isTopologicalManifold_exterior
  refine IsDehnSurgeryVia.isDehnSurgery_of_isTopologicalManifold (hv.of_exterior_eq
    (T.exterior_conjOn c) (T.boundaryTorus_conjOn c) fun i u => ?_) hN
  show (T.conjOn c) i (((1 : ℤ) : ℝ) * Complex.arg (u : ℂ), ((u ^ (0 : ℤ) : Circle) : ℂ)) =
    T i (((1 : ℤ) : ℝ) * Complex.arg (u : ℂ), ((u ^ (0 : ℤ) : Circle) : ℂ))
  rw [zpow_zero, Circle.coe_one, Knot.Tube.conjOn_apply_one]

end Manifold3
