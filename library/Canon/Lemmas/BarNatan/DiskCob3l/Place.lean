/-
Local relations in a part of the cylinder.
-/
import Canon.BarNatan.Bracket.DiskCob3l

/-!
# Local relations in a part of the cylinder

The cylinder is placed in a part of itself by a homeomorphism, and a set `R` around it is added to
every surface.  This carries the local relations to local relations.

## Main results

* `BarNatan.DiskCob3.LocalRelation.map`
-/

open Set Metric Topology CategoryTheory

noncomputable section

namespace BarNatan.DiskCob3

open CylinderCobordism (solidCylinder)

variable {B B' : Set ℂ}

/-- Two cobordisms with the same edges are the same at the boundary of the cylinder. -/
theorem IsCobordism.mem_iff_of_notMem_interior {S S' : DiskCob3 B} {C C' : Set (ℂ × ℝ)}
    (hC : IsCobordism S S' C) (hC' : IsCobordism S S' C') {p : ℂ × ℝ}
    (hp : p ∉ interior solidCylinder) : p ∈ C ↔ p ∈ C' := by
  by_cases hps : p ∈ solidCylinder
  swap
  · exact iff_of_false (fun h => hps (hC.subset_solidCylinder h))
      fun h => hps (hC'.subset_solidCylinder h)
  obtain ⟨z, t⟩ := p
  have hz : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.1 hps.1
  have ht : t ∈ Icc (0 : ℝ) 1 := hps.2
  rcases hz.lt_or_eq with hz1 | hz1
  · rcases ht.1.lt_or_eq with h0 | rfl
    · rcases ht.2.lt_or_eq with h1 | rfl
      · exact absurd (mem_interior_solidCylinder.2 ⟨hz1, h0, h1⟩) hp
      · exact (hC.top.self_of_nhdsWithin self_mem_Iic z).trans
          (hC'.top.self_of_nhdsWithin self_mem_Iic z).symm
    · exact (hC.bottom.self_of_nhdsWithin self_mem_Ici z).trans
        (hC'.bottom.self_of_nhdsWithin self_mem_Ici z).symm
  · have h1 := hC.wall.self_of_nhdsWithin self_mem_Iic z (mem_sphere_zero_iff_norm.2 hz1) t ht
    have h2 := hC'.wall.self_of_nhdsWithin self_mem_Iic z (mem_sphere_zero_iff_norm.2 hz1) t ht
    rw [one_smul] at h1 h2
    exact h1.trans h2.symm

variable {g : (ℂ × ℝ) ≃ₜ (ℂ × ℝ)} {R : Set (ℂ × ℝ)}

/-- A part of the surface in a ball is replaced before or after the cylinder is placed in a part of
itself. -/
theorem preimage_replaceInBall_union (hR : ∀ p ∈ R, g p ∉ interior solidCylinder)
    {e : ℂ × ℝ → ℂ × ℝ} (he : e '' closedBall 0 4 ⊆ interior solidCylinder) (W C : Set (ℂ × ℝ)) :
    g ⁻¹' replaceInBall e W C ∪ R = replaceInBall (g.symm ∘ e) W (g ⁻¹' C ∪ R) := by
  have h1 : R \ g ⁻¹' (e '' closedBall 0 4) = R :=
    sdiff_eq_left.2 (disjoint_left.2 fun p hp hp' => hR p hp (he hp'))
  rw [replaceInBall, replaceInBall, image_comp, image_comp, g.image_symm, preimage_union,
    preimage_sdiff, union_sdiff_distrib, h1, union_right_comm]

/-- A map of formal combinations that places every cobordism in a part of the cylinder, with the set
`R` around it, carries the local relations to local relations. -/
theorem LocalRelation.map (hg : ∀ p, g p ∈ interior solidCylinder → p ∈ interior solidCylinder)
    (hR : ∀ p ∈ R, g p ∉ interior solidCylinder) {S S' : DiskCob3 B} {T T' : DiskCob3 B'}
    (F : (freeOf S ⟶ freeOf S') →+ (freeOf T ⟶ freeOf T'))
    (hF : ∀ (C : Set (ℂ × ℝ)) (hC : IsCobordism S S' C),
      ∃ h : IsCobordism T T' (g ⁻¹' C ∪ R), F (freeMk C hC) = freeMk (g ⁻¹' C ∪ R) h)
    {x : freeOf S ⟶ freeOf S'} (hx : LocalRelation B x) : LocalRelation B' (F x) := by
  have hF' : ∀ (C : Set (ℂ × ℝ)) (hC : IsCobordism S S' C) (D : Set (ℂ × ℝ)), g ⁻¹' C ∪ R = D →
      ∃ h : IsCobordism T T' D, F (freeMk C hC) = freeMk D h := by
    rintro C hC _ rfl
    exact hF C hC
  have hdiff : ∀ {C C' : Set (ℂ × ℝ)}, IsCobordism S S' C → IsCobordism S S' C' →
      (g ⁻¹' C ∪ R) \ (g ⁻¹' C' ∪ R) = g ⁻¹' (C \ C') := by
    intro C C' hC hC'
    ext p
    constructor
    · rintro ⟨hp | hp, hp'⟩
      · exact ⟨hp, fun h => hp' (Or.inl h)⟩
      · exact absurd (Or.inr hp) hp'
    · rintro ⟨hp, hp'⟩
      refine ⟨Or.inl hp, fun h => h.elim hp' fun h => hp' ?_⟩
      exact (hC.mem_iff_of_notMem_interior hC' (hR p h)).1 hp
  have hpre : ∀ K : Set (ℂ × ℝ), g ⁻¹' K ≃ₜ K := fun K =>
    (g.image _).trans (Homeomorph.setCongr (g.image_preimage K))
  have hcongr : ∀ {x y : freeOf T ⟶ freeOf T'}, x = y → LocalRelation B' y → LocalRelation B' x :=
    fun h hy => h ▸ hy
  obtain ⟨C, C', hC, hC', h, ⟨f⟩, rfl⟩ | ⟨C, C', hC, hC', h, ⟨f⟩, rfl⟩ |
    ⟨C, e, hC, he, hball, hdiscs, h₁₂, h₃₄, h₁₃, h₂₄, rfl⟩ :
      IsSphereRelation (S := S) (S' := S') x ∨ IsTorusRelation (S := S) (S' := S') x ∨
        IsFourTubeRelation (S := S) (S' := S') x := hx
  · obtain ⟨h1, e1⟩ := hF _ hC
    obtain ⟨h2, -⟩ := hF _ hC'
    exact hcongr e1 (.sphere h1 h2
      (union_subset_union_left _ (preimage_mono h))
      ((Homeomorph.setCongr (hdiff hC hC')).trans ((hpre _).trans f)))
  · obtain ⟨h1, e1⟩ := hF _ hC
    obtain ⟨h2, e2⟩ := hF _ hC'
    rw [map_sub, map_nsmul]
    exact hcongr (congrArg₂ (· - 2 • ·) e1 e2) (.torus h1 h2
      (union_subset_union_left _ (preimage_mono h))
      ((Homeomorph.setCongr (hdiff hC hC')).trans ((hpre _).trans f)))
  · obtain ⟨h0, -⟩ := hF _ hC
    obtain ⟨h1, e1⟩ := hF' _ h₁₂ _ (preimage_replaceInBall_union hR hball _ _)
    obtain ⟨h2, e2⟩ := hF' _ h₃₄ _ (preimage_replaceInBall_union hR hball _ _)
    obtain ⟨h3, e3⟩ := hF' _ h₁₃ _ (preimage_replaceInBall_union hR hball _ _)
    obtain ⟨h4, e4⟩ := hF' _ h₂₄ _ (preimage_replaceInBall_union hR hball _ _)
    rw [map_sub, map_add, map_add]
    refine hcongr (congrArg₂ (· - ·) (congrArg₂ (· + ·) e1 e2) (congrArg₂ (· + ·) e3 e4))
      (.fourTube h0 (g.symm.isOpenEmbedding.comp he) ?_ ?_ h1 h2 h3 h4)
    · rw [image_comp, g.image_symm]
      exact fun p hp => hg p (hball hp)
    · rw [image_comp, image_comp, g.image_symm, ← hdiscs, union_inter_distrib_right,
        preimage_inter]
      refine union_eq_left.2 fun p hp => ?_
      exact absurd (hball hp.2) (hR p hp.1)

end BarNatan.DiskCob3
