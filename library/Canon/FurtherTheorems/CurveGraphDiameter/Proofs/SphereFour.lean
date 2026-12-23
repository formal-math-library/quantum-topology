/-
Slopes of the curves on a sphere with four punctures.
-/
import Canon.FurtherTheorems.CurveGraphDiameter.Proofs.SphereOrbit
import Canon.FurtherTheorems.CurveGraphDiameter.Proofs.SphereSlopes

/-!
# Slopes on the four-punctured sphere

The slopes of the loops of the torus over the curves of the sphere are slopes of the curve classes.
Every essential curve lies below a loop of slope not zero, because it is the image of a curve below
a straight loop under a homeomorphism that keeps the marked points, and this lifts to the torus.

## Main result

* `FurtherTheorems.CurveGraphDiameter.hasSlopes_sphereFour`
-/

open Function Set Surface Topology
open Surface.BirmanHilden
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.CurveGraphDiameter

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]

/-- The curves of a sphere with four punctures have slopes, and curves of slopes `v` and `w` meet at
least in `2 |det v w|` points. -/
theorem hasSlopes_sphereFour (o : Manifold.Orientation (𝓡 2) M) (hM : IsOfType M 0 0 0)
    {P : Finset M} (hP : P.card = 4) {E : M ≃ₜ OnePoint ℂ} (hE : E '' P = branchSet 3) :
    HasSlopes ↥(P : Set M)ᶜ 2 := by
  obtain ⟨q, hq, hqf⟩ := exists_torus_cover
  let e : ↥(P : Set M)ᶜ ≃ₜ Compl 3 := E.subtype fun x => by
    rw [mem_compl_iff, mem_compl_iff, ← hE, E.injective.mem_set_image]
  let R : EssentialCurveClass ↥(P : Set M)ᶜ → ℤ × ℤ → Prop := fun a v =>
    ∃ C ∈ a, ∃ γ, LiesOver q γ (e '' C) ∧ slope γ = v
  have hall : ∀ a v, R a v → ∀ C ∈ a, ∃ γ, LiesOver q γ (e '' C) ∧ slope γ = v := by
    rintro a v ⟨C, hC, γ, hγ, rfl⟩ D hD
    exact hγ.exists_of_isotopicB hq ((EssentialCurveClass.isotopicB_of_mem hC hD).image e)
  have hsurj : ∀ v : ℤ × ℤ, IsCoprime v.1 v.2 → ∃ a, R a v := fun v hv => by
    obtain ⟨C, γ, hγ, rfl⟩ := exists_liesOver hq hqf hv
    have hC := hγ.isEssentialCurve hq hqf fun h => not_isCoprime_zero_zero (h ▸ hv)
    exact ⟨_, e.symm '' C, ⟨hC.image e.symm, rfl⟩, γ, by
      rwa [← image_comp, e.self_comp_symm, image_id], rfl⟩
  refine ⟨R, fun a => ?_, hsurj, fun a v w hv hw => ?_, fun a b v w ha hb C hC D hD =>
    le_geometricIntersection fun C' D' h h' => ?_⟩
  · obtain ⟨a₀, C, hC, γ, hγ, hv⟩ := hsurj (1, 0) isCoprime_one_left
    obtain ⟨f, rfl⟩ := exists_map_off_eq o hM hP a₀ a
    have hfE : ∀ x, E ((f : M ≃ₜ M) (E.symm (E x))) = E ((f : M ≃ₜ M) x) := fun x => by
      rw [E.symm_apply_apply]
    obtain ⟨δ, hδ, hδ0⟩ := hγ.exists_image hq (by simp [hv]) (g := (E.symm.trans f).trans E)
      (by
        rw [← hE, image_image]
        exact (image_congr fun x _ => hfE x).trans ((image_image E (f : M ≃ₜ M) P).symm.trans
          (congrArg (E '' ·) f.2.2)))
      (show _ = Subtype.val '' (e '' (off o P f '' C)) by
        rw [image_image, image_image, image_image, image_image]
        exact image_congr fun x _ => hfE x)
    exact ⟨_, hδ0, _, EssentialCurveClass.mem_map hC, δ, hδ, rfl⟩
  · obtain ⟨C, hC, γ, hγ, rfl⟩ := hv
    obtain ⟨δ, hδ, rfl⟩ := hall a w hw C hC
    exact hγ.det_slope_eq_zero hq hqf hδ
  · have hmove : ∀ {a v C C'}, R a v → C ∈ a → IsotopicWithCompactSupport C C' →
        ∃ γ, LiesOver q γ (e '' C') ∧ slope γ = v := fun ha hC h => by
      obtain ⟨γ, hγ, rfl⟩ := hall _ _ ha _ hC
      exact hγ.exists_of_isotopicB hq ((IsotopicB.of_ambientIsotopic h.ambientIsotopic).image e)
    obtain ⟨γ, hγ, rfl⟩ := hmove ha hC h
    obtain ⟨δ, hδ, rfl⟩ := hmove hb hD h'
    have := two_mul_natAbs_det_le hq hqf hγ hδ
    rwa [← image_inter e.injective, e.injective.encard_image] at this

end FurtherTheorems.CurveGraphDiameter
