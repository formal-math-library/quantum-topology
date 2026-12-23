/-
The genus of a component of a surface in the cylinder.
-/
import Canon.Lemmas.BarNatan.Underlying.Truncation
import Canon.Lemmas.FloerApplications.Contact.BandedDisc.Type
import Canon.Lemmas.Manifold.SublevelOfLevelSet
import Canon.Lemmas.Surface.TypeEuler

/-!
# The genus of a surface in the cylinder

The Euler characteristic of a connected surface in the cylinder is `2 - 2 * g - n` for a natural
number `g`, where `n` is the number of its boundary circles.

## Main results

* `BarNatan.Underlying.exists_genus`
-/

open Set Metric Topology Function FurtherNotions AlgebraicTopology Module
open scoped ContDiff Manifold

noncomputable section

namespace BarNatan.Underlying

open CylinderCobordism

/-- The number of components of a set. -/
theorem card_connectedComponents_eq {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]
    {F : Set E} (e : X ≃ₜ F) : Nat.card (ConnectedComponents X) = (pieces F).ncard := by
  have h : ∀ x : X, connectedComponentIn F (e x) =
      Subtype.val ∘ e '' connectedComponent x := fun x => by
    have h1 := e.image_connectedComponentIn (mem_univ x)
    rw [image_univ, e.surjective.range_eq, connectedComponentIn_univ,
      connectedComponentIn_univ] at h1
    rw [connectedComponentIn_eq_image (e x).2, image_comp, h1]
  have key : ∀ x y, ConnectedComponents.mk x = ConnectedComponents.mk y ↔
      connectedComponentIn F (e x) = connectedComponentIn F (e y) := fun x y => by
    rw [ConnectedComponents.coe_eq_coe, h, h,
      (Subtype.val_injective.comp e.injective).image_injective.eq_iff]
  rw [← Nat.card_coe_set_eq]
  refine Nat.card_congr (Equiv.ofBijective (Quotient.lift (fun x : X =>
    (⟨connectedComponentIn F (e x), e x, (e x).2, rfl⟩ : pieces F))
      fun x y h => Subtype.ext ((key x y).1 (Quotient.sound h))) ⟨?_, ?_⟩)
  · rintro ⟨x⟩ ⟨y⟩ h
    exact (key x y).2 (congrArg Subtype.val h)
  · rintro ⟨_, x, hx, rfl⟩
    exact ⟨ConnectedComponents.mk (e.symm ⟨x, hx⟩), Subtype.ext (by simp [ConnectedComponents.mk])⟩

/-- **The ellipsoid is transverse** to the continued surfaces. -/
theorem surjective_fderiv_depth {P : Set (ℂ × ℝ)} {G : ℂ × ℝ → ℝ}
    (hG : Manifold.IsSubmersiveLevelSet (shrinkSpace ⁻¹' P) G) {x : ℂ × ℝ} (hx : G x = 0)
    (hd : depth x = 0) : Surjective (fderiv ℝ (fun y => (G y, depth y)) x) := by
  have dG : HasFDerivAt G (fderiv ℝ G x) x := (hG.contDiff.differentiable (by simp) x).hasFDerivAt
  have dD : HasFDerivAt depth (fderiv ℝ depth x) x :=
    (contDiff_depth.differentiable (by simp) x).hasFDerivAt
  obtain ⟨v, c, hc, hv⟩ := exists_ray (or_of_depth_eq_zero hd)
  have hray : HasDerivWithinAt (fun s : ℝ => x + s • v) v (Ici 0) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x).hasDerivWithinAt
  have hxP := (hG.mem_iff x).2 hx
  have h1 : fderiv ℝ G x v = 0 := by
    refine (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _
      (HasFDerivAt.comp_hasDerivWithinAt (0 : ℝ) (by simpa using dG) hray)
      ((hasDerivWithinAt_const (0 : ℝ) (Ici 0) (0 : ℝ)).congr (fun s hs => ?_) (by simpa using hx))
    exact (hG.mem_iff _).1 (mem_preimage.2 ((hv s hs).1 ▸ hxP))
  have h2 : fderiv ℝ depth x v = -(2 * c) := by
    have h : HasDerivWithinAt (fun s : ℝ => depth x - ((1 + s) ^ 2 - 1) * c) (-(2 * c)) (Ici 0)
        0 := by
      have h := ((((((hasDerivAt_id (0 : ℝ)).const_add 1).pow 2).sub_const 1).mul_const c).const_sub
        (depth x)).hasDerivWithinAt (s := Ici 0)
      simpa using h
    exact (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _
      (HasFDerivAt.comp_hasDerivWithinAt (l := depth) (0 : ℝ) (by simpa using dD) hray)
      (h.congr (fun s hs => (hv s hs).2) (by simp))
  obtain ⟨u, hu⟩ := hG.surjective_fderiv x hxP 1
  rw [(dG.prodMk dD).fderiv]
  rintro ⟨a, d⟩
  refine ⟨a • u + ((d - a * fderiv ℝ depth x u) / fderiv ℝ depth x v) • v, ?_⟩
  have h3 : fderiv ℝ depth x v ≠ 0 := by rw [h2]; linarith
  refine Prod.ext ?_ ?_
  · simp [hu, h1]
  · show fderiv ℝ depth x (a • u + _ • v) = d
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, div_mul_cancel₀ _ h3]
    ring

/-- **The genus of a connected surface in the cylinder.** -/
theorem exists_genus {P : Set (ℂ × ℝ)} (hP : IsNeatSurface P) (hc : IsCompact P)
    (hn : IsConnected P) (hb : P ⊆ solidCylinder) :
    ∃ g : ℕ, eulerCharacteristic P = 2 - 2 * g - (pieces (border P)).ncard := by
  have hcl := hc.isClosed.preimage contDiff_shrinkSpace.continuous
  obtain ⟨G, hG⟩ := (isHypersurface_preimage_shrinkSpace hP).exists_isSubmersiveLevelSet hcl
  set K := shrinkSpace ⁻¹' P ∩ {p | 0 ≤ depth p} with hK
  set B := shrinkSpace ⁻¹' P ∩ {p | depth p = 0} with hB
  have hKc : IsCompact K := isCompact_depth.inter_left hcl
  have := isCompact_iff_compactSpace.1 hKc
  obtain ⟨_, _, j, hj, -, -, -, hjb, o, -⟩ := Manifold.exists_manifold_sublevel (m := 1) (K := K)
    (S := B) hG.contDiff (fun x hx => hG.surjective_fderiv x ((hG.mem_iff x).2 hx)) contDiff_depth
    (fun x => and_congr (hG.mem_iff x) Iff.rfl) (fun x => surjective_fderiv_depth hG) (by simp)
    (fun x => and_congr (hG.mem_iff x) Iff.rfl) (by simp)
  have hr : P ⊆ range shrinkSpace := range_shrinkSpace ▸ hb
  have hKn : K.Nonempty := by
    obtain ⟨_, hp⟩ := hn.nonempty
    obtain ⟨x, rfl⟩ := hr hp
    obtain ⟨p, hp', h⟩ := isCollapse_shrinkSpace.exists_eq x
    exact ⟨p, mem_preimage.2 (h ▸ hp), prod_subset_depth hp'⟩
  have : ConnectedSpace K := isConnected_iff_connectedSpace.1 ⟨hKn,
    isCollapse_shrinkSpace.isPreconnected_preimage_inter convex_depth prod_subset_depth hr
      hn.isPreconnected⟩
  obtain ⟨e, -⟩ :=
    isCollapse_shrinkSpace.exists_homotopyEquiv_inter convex_depth prod_subset_depth hr
  obtain ⟨g, hg⟩ := FarFloer.Contact.exists_isOfType_of_orientation o
  obtain ⟨f⟩ := nonempty_homeomorph_border hc.isClosed hb
  have hje : IsEmbedding j := .of_comp j.continuous continuous_subtype_val
    ((funext hj : Subtype.val ∘ j = Subtype.val) ▸ .subtypeVal)
  refine ⟨g, ?_⟩
  rw [← eulerCharacteristic_eq_of_homotopyEquiv e, hg.eulerCharacteristic_eq_of_compact.2,
    card_connectedComponents_eq
      ((Homeomorph.setCongr hjb.symm).trans (hje.toHomeomorph.symm.trans f))]

end BarNatan.Underlying

end
