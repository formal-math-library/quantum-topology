/-
Births and deaths of circles in the category of smoothings and embedded cobordisms.
-/
import Canon.Lemmas.BarNatan.DiskCob3.Lid
import Canon.Lemmas.BarNatan.DiskCob3.Reverse
import Canon.Lemmas.BarNatan.DiskCob3.PlaneMap

/-!
# Births and deaths of circles

A smoothing `T` arises from a smoothing `S` by adding the circle that bounds a disc `D` off `S`.
The circle is born and dies in a flat disc at the middle level of the cylinder.

## Main definitions

* `BarNatan.DiskCob3.AddsDisc S T D`: the smoothing `T` is `S` with the boundary of the disc `D`.
* `BarNatan.DiskCob3.AddsDisc.birth`, `BarNatan.DiskCob3.AddsDisc.death`: the birth and the death of
  this circle.
-/

open Set Metric Topology CategoryTheory
open TopManifold (HasFlatChartAt lid hasFlatChartAt_lid)

noncomputable section

namespace BarNatan.DiskCob3

open CylinderCobordism (solidCylinder)
open EmbeddedCob3 (stack curtain mem_solidCylinder)

variable {B : Set ℂ} {S T : DiskCob3 B} {D : Set ℂ}

/-- The smoothing `T` is the smoothing `S` together with the boundary of the disc `D`, which does
not meet `S`. -/
structure AddsDisc (S T : DiskCob3 B) (D : Set ℂ) : Prop where
  isDisc : ∃ g : ℂ ≃ₜ ℂ, g '' closedBall 0 1 = D
  subset : D ⊆ ball 0 1
  disjoint : Disjoint S.curve D
  curve_eq : T.curve = S.curve ∪ frontier D

/-- The curtain over the curve `S`, and the wall over the boundary of the disc `D` in the lower half
of the cylinder, closed by the disc at the middle level. -/
def birthSurface (S D : Set ℂ) : Set (ℂ × ℝ) :=
  curtain S ∪ (frontier D ×ˢ Icc 0 (1 / 2) ∪ D ×ˢ {1 / 2})

/-- The curtain over the curve `S`, and the wall over the boundary of the disc `D` in the upper half
of the cylinder, closed by the disc at the middle level. -/
def deathSurface (S D : Set ℂ) : Set (ℂ × ℝ) :=
  curtain S ∪ (frontier D ×ˢ Icc (1 / 2) 1 ∪ D ×ˢ {1 / 2})

theorem preimage_birthSurface (S D : Set ℂ) : flip ⁻¹' birthSurface S D = deathSurface S D := by
  have h1 : ∀ t : ℝ, 1 - t ∈ Icc (0 : ℝ) 1 ↔ t ∈ Icc (0 : ℝ) 1 := fun t => by
    constructor <;> rintro ⟨h0, h1⟩ <;> constructor <;> linarith
  have h2 : ∀ t : ℝ, 1 - t ∈ Icc (0 : ℝ) (1 / 2) ↔ t ∈ Icc (1 / 2 : ℝ) 1 := fun t => by
    constructor <;> rintro ⟨h0, h1⟩ <;> constructor <;> linarith
  have h3 : ∀ t : ℝ, 1 - t ∈ ({1 / 2} : Set ℝ) ↔ t ∈ ({1 / 2} : Set ℝ) := fun t => by
    rw [mem_singleton_iff, mem_singleton_iff]
    constructor <;> intro h <;> linarith
  ext ⟨z, t⟩
  exact or_congr (and_congr_right' (h1 t)) (or_congr (and_congr_right' (h2 t))
    (and_congr_right' (h3 t)))

section Image

variable (g : ℂ ≃ₜ ℂ)

theorem image_prodCongr_refl (E : Set ℂ) (J : Set ℝ) :
    g.prodCongr (Homeomorph.refl ℝ) '' E ×ˢ J = (g '' E) ×ˢ J :=
  (prodMap_image_prod g id E J).trans (by rw [image_id])

theorem image_birthSurface (S D : Set ℂ) :
    g.prodCongr (Homeomorph.refl ℝ) '' birthSurface S D = birthSurface (g '' S) (g '' D) := by
  simp only [birthSurface, curtain, image_union, image_prodCongr_refl, g.image_frontier]

theorem image_deathSurface (S D : Set ℂ) :
    g.prodCongr (Homeomorph.refl ℝ) '' deathSurface S D = deathSurface (g '' S) (g '' D) := by
  simp only [deathSurface, curtain, image_union, image_prodCongr_refl, g.image_frontier]

end Image

namespace AddsDisc

variable (h : AddsDisc S T D)

include h

theorem isClosed : IsClosed D := by
  obtain ⟨g, rfl⟩ := h.isDisc
  exact g.isClosedMap _ isClosed_closedBall

theorem frontier_subset : frontier D ⊆ D :=
  h.isClosed.frontier_subset

/-- The wall over the boundary of a disc, closed by the disc at one level, is locally flat. -/
theorem hasFlatChartAt_lid (p : ℂ × ℝ) :
    HasFlatChartAt 3 2 (frontier D ×ˢ Iic (1 / 2) ∪ D ×ˢ {1 / 2}) p := by
  obtain ⟨g, hg⟩ := h.isDisc
  let G := g.prodCongr (Homeomorph.addRight (1 / 2 : ℝ))
  have hG := (TopManifold.hasFlatChartAt_lid (G.symm p)).image_homeomorph G
  rw [G.apply_symm_apply] at hG
  convert hG
  ext ⟨w, s⟩
  have h1 : w ∈ D ↔ ‖g.symm w‖ ≤ 1 := by
    rw [← hg, g.image_eq_preimage_symm, mem_preimage, mem_closedBall_zero_iff]
  have h2 : w ∈ frontier D ↔ ‖g.symm w‖ = 1 := by
    rw [← hg, ← g.image_frontier, frontier_closedBall _ one_ne_zero, g.image_eq_preimage_symm,
      mem_preimage, mem_sphere_zero_iff_norm]
  rw [G.image_eq_preimage_symm]
  have h3 : G.symm (w, s) = (g.symm w, s - 1 / 2) := rfl
  rw [mem_preimage, h3]
  refine or_congr (and_congr h2 ?_) (and_congr h1 ?_)
  · exact (sub_nonpos (a := s) (b := 1 / 2)).symm
  · exact (sub_eq_zero (a := s) (b := 1 / 2)).symm

theorem isCobordism_birth : IsCobordism S T (birthSurface S.curve D) := by
  have hS := isCobordism_curtain S
  refine .of_radial ?_ ?_ ⟨1 / 2, by norm_num, fun z t ht ht' => ?_⟩
    ⟨1 / 2, by norm_num, fun z t ht ht' => ?_⟩ ?_ ?_
  · exact hS.isCompact.isClosed.union
      ((isClosed_frontier.prod isClosed_Icc).union (h.isClosed.prod isClosed_singleton))
  · have hD : D ⊆ closedBall 0 1 := h.subset.trans ball_subset_closedBall
    refine union_subset hS.subset_solidCylinder (union_subset
      (prod_mono (h.frontier_subset.trans hD) ?_) (prod_mono hD ?_))
    · exact Icc_subset_Icc_right (by norm_num)
    · exact singleton_subset_iff.2 ⟨by norm_num, by norm_num⟩
  · refine ⟨?_, fun hz => Or.inl ⟨hz, by linarith, ht'⟩⟩
    rintro (hz | hz | hz)
    · exact hz.1
    · exact absurd hz.2.2 (by linarith)
    · exact absurd hz.2 (by rw [mem_singleton_iff]; linarith)
  · rw [h.curve_eq]
    constructor
    · rintro (hz | hz | hz)
      · exact Or.inl hz.1
      · exact Or.inr hz.1
      · exact absurd hz.2 (by rw [mem_singleton_iff]; linarith)
    · rintro (hz | hz)
      · exact Or.inl ⟨hz, ht, by linarith⟩
      · exact Or.inr (Or.inl ⟨hz, ht, ht'.le⟩)
  · obtain ⟨r, hr, hr'⟩ := hS.exists_radial
    obtain ⟨r', hr'1, hD⟩ := exists_lt_subset_ball h.isClosed h.subset
    refine ⟨max r r', max_lt hr hr'1, fun z t hz hz' ht ht' => ?_⟩
    rw [max_lt_iff] at hz
    have hzD : z ∉ D := fun hzD => by linarith [mem_ball_zero_iff.1 (hD hzD)]
    rw [← hr' z t hz.1 hz' ht ht']
    refine or_iff_left ?_
    rintro (hz | hz)
    exacts [hzD (h.frontier_subset hz.1), hzD hz.1]
  · rintro ⟨z, t⟩ hp hp'
    by_cases hz : z ∈ D
    · refine (h.hasFlatChartAt_lid (z, t)).of_inter_eq (W := S.curveᶜ ×ˢ Ioi 0)
        (S.isCompact.isClosed.isOpen_compl.prod isOpen_Ioi)
        ⟨fun hz' => disjoint_left.1 h.disjoint hz' hz, (mem_openCylinder.1 hp').2.1⟩ ?_
      ext ⟨w, s⟩
      refine and_congr_left fun hw => ?_
      have hw' : (w, s) ∉ curtain S.curve := fun hw' => hw.1 hw'.1
      refine Iff.trans ?_ (or_iff_right hw').symm
      exact or_congr_left (and_congr_right' (and_iff_right (le_of_lt hw.2)).symm)
    · have hp1 : (z, t) ∈ curtain S.curve := by
        rcases hp with hp | hp | hp
        exacts [hp, absurd (h.frontier_subset hp.1) hz, absurd hp.1 hz]
      refine (hS.isFlat _ hp1 hp').of_inter_eq (W := Dᶜ ×ˢ univ)
        (h.isClosed.isOpen_compl.prod isOpen_univ) ⟨hz, trivial⟩ ?_
      ext ⟨w, s⟩
      refine and_congr_left fun hw => (or_iff_left ?_).symm
      rintro (hw' | hw')
      exacts [hw.1 (h.frontier_subset hw'.1), hw.1 hw'.1]

theorem isCobordism_death : IsCobordism T S (deathSurface S.curve D) := by
  rw [← preimage_birthSurface]
  exact h.isCobordism_birth.reverse

/-- The birth of the circle that bounds the disc `D`. -/
def birth : S ⟶ T := homMk _ h.isCobordism_birth

/-- The death of the circle that bounds the disc `D`. -/
def death : T ⟶ S := homMk _ h.isCobordism_death

theorem reverse_birth : reverse h.birth = h.death := by
  simp only [birth, death, reverse_homMk, preimage_birthSurface]

theorem reverse_death : reverse h.death = h.birth := by
  rw [← h.reverse_birth, reverse_reverse]

variable {g : ℂ ≃ₜ ℂ} {S' T' : DiskCob3 B}

/-- A homeomorphism of the disc carries an added circle to an added circle. -/
theorem image (hS : Carries g S S') (hT : Carries g T T') : AddsDisc S' T' (g '' D) where
  isDisc := by
    obtain ⟨f, rfl⟩ := h.isDisc
    exact ⟨f.trans g, image_comp g f _⟩
  subset := by
    rintro _ ⟨z, hz, rfl⟩
    exact mem_ball_zero_iff.2 (hS.isInner.norm_lt_one (mem_ball_zero_iff.1 (h.subset hz)))
  disjoint := by
    rw [← hS.image_eq]
    exact (disjoint_image_iff g.injective).2 h.disjoint
  curve_eq := by
    rw [← hT.image_eq, ← hS.image_eq, h.curve_eq, image_union, g.image_frontier]

/-- A homeomorphism of the disc carries the birth of a circle to the birth of a circle. -/
theorem move_birth (hS : Carries g S S') (hT : Carries g T T') :
    move hS hT h.birth = (h.image hS hT).birth := by
  rw [birth, hS.isInner.isTrack_prod.move_homMk]
  simp only [birth, image_birthSurface, hS.image_eq]

/-- A homeomorphism of the disc carries the death of a circle to the death of a circle. -/
theorem move_death (hS : Carries g S S') (hT : Carries g T T') :
    move hT hS h.death = (h.image hS hT).death := by
  rw [death, hS.isInner.isTrack_prod.move_homMk]
  simp only [death, image_deathSurface, hS.image_eq]

end AddsDisc

end BarNatan.DiskCob3
