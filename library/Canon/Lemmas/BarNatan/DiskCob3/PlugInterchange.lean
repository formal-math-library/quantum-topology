/-
Plugged cobordisms and added circles commute with cobordisms over the rest of the disc.
-/
import Canon.Lemmas.BarNatan.DiskCob3.Interchange
import Canon.Lemmas.BarNatan.DiskCob3.Plug

/-!
# The interchange of plugged cobordisms

A cobordism that is plugged into a part of the disc commutes with the cobordisms that are vertical
over this part, and so does the birth or the death of a circle.

## Main results

* `BarNatan.DiskCob3.plug_comp_homMk`: plugged cobordisms.
* `BarNatan.DiskCob3.AddsDisc.exists_square`: births and deaths of circles.
-/

open Set Metric CategoryTheory

namespace BarNatan.DiskCob3

open EmbeddedCob3 (curtain)

variable {B B₀ : Set ℂ} {g : ℂ ≃ₜ ℂ} {R R' W E : Set ℂ} {S₀ T₀ : DiskCob3 B₀}
  {S S' T T' : DiskCob3 B} {C D K : Set (ℂ × ℝ)}

/-- A plugged cobordism is vertical off the place where it is plugged. -/
theorem isVerticalOff_plugSurface (hK : IsCobordism S₀ T₀ K) :
    IsVerticalOff (g '' closedBall 0 1) (plugSurface g R K) := by
  rintro z hz s hs t ht (h | h)
  · exact absurd ⟨g.symm z, (hK.subset_solidCylinder h).1, g.apply_symm_apply z⟩ hz
  · exact Or.inr ⟨h.1, ht⟩

/-- **A plugged cobordism commutes** with the cobordisms that are vertical over the place where it
is plugged: the cobordisms `C` and `D` are vertical off `W` and agree over `W`. -/
theorem plug_comp_homMk (hS : Plugs g R S₀ S) (hT : Plugs g R T₀ T) (hS' : Plugs g R' S₀ S')
    (hT' : Plugs g R' T₀ T') (hW : IsClosed W) (hd : Disjoint (g '' closedBall 0 1) W)
    (hC : IsCobordism S S' C) (hD : IsCobordism T T' D) (vC : IsVerticalOff W C)
    (vD : IsVerticalOff W D) (hCD : ∀ z ∈ W, ∀ t, (z, t) ∈ C ↔ (z, t) ∈ D) (f : S₀ ⟶ T₀) :
    plug hS hT f ≫ homMk D hD = homMk C hC ≫ plug hS' hT' f := by
  obtain ⟨K, hK, rfl⟩ := exists_eq_homMk f
  refine homMk_comp_homMk_comm (g.isClosedMap _ isClosed_closedBall) hW hd (hS.isCobordism hT hK) hD
    hC (hS'.isCobordism hT' hK) (isVerticalOff_plugSurface hK) (isVerticalOff_plugSurface hK) vD vC
    ?_ fun z hz t => (hCD z hz t).symm
  rintro _ ⟨w, hw, rfl⟩ t
  rw [mem_plugSurface, mem_plugSurface, g.symm_apply_apply]
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · rw [and_iff_left ht, and_iff_left ht]
    rcases (mem_closedBall_zero_iff.1 hw).lt_or_eq with h | h
    · have h1 := mem_image_of_mem g (mem_ball_zero_iff.2 h)
      rw [or_iff_left fun h2 => disjoint_left.1 hS.disjoint h2 h1,
        or_iff_left fun h2 => disjoint_left.1 hS'.disjoint h2 h1]
    · obtain ⟨r, hr, h2⟩ := hK.exists_ring
      have h3 := hC.mem_curve_iff_of_isVerticalOff vC (disjoint_left.1 hd (mem_image_of_mem g hw))
      rw [hS.mem_iff, hS'.mem_iff, g.symm_apply_apply] at h3
      rwa [h2 w (by linarith) t ht]
  · exact or_congr_right (iff_of_false (fun h => ht h.2) fun h => ht h.2)

namespace AddsDisc

/-- The birth of a circle is vertical off the disc. -/
theorem isVerticalOff_birth (h : AddsDisc S T E) : IsVerticalOff E (birthSurface S.curve E) := by
  rintro z hz s hs t ht (h' | h' | h')
  · exact Or.inl ⟨h'.1, ht⟩
  · exact absurd (h.frontier_subset h'.1) hz
  · exact absurd h'.1 hz

/-- The death of a circle is vertical off the disc. -/
theorem isVerticalOff_death (h : AddsDisc S T E) : IsVerticalOff E (deathSurface S.curve E) := by
  rintro z hz s hs t ht (h' | h' | h')
  · exact Or.inl ⟨h'.1, ht⟩
  · exact absurd (h.frontier_subset h'.1) hz
  · exact absurd h'.1 hz

/-- **A circle may be added before or after a cobordism** that is vertical over the disc: there is
a cobordism `D` between the smoothings with the circle which agrees with the cobordism `C` over the
rest of the disc, and the birth and the death of the circle commute with them. -/
theorem exists_square (h : AddsDisc S T E) (hC : IsCobordism S S' C) (hW : IsClosed W)
    (vC : IsVerticalOff W C) (hE : Disjoint W E) :
    ∃ (T' : DiskCob3 B) (h' : AddsDisc S' T' E) (D : Set (ℂ × ℝ)) (hD : IsCobordism T T' D),
      IsVerticalOff W D ∧ (∀ z ∈ W, ∀ t, (z, t) ∈ C ↔ (z, t) ∈ D) ∧
        h.death ≫ homMk C hC = homMk D hD ≫ h'.death ∧
          h.birth ≫ homMk D hD = homMk C hC ≫ h'.birth := by
  obtain ⟨T', D, -, h1, h2, hD, -, vD, -, hCD, -⟩ := hC.exists_square hW h.isClosed hE
    h.isCobordism_birth vC h.isVerticalOff_birth
  have hSE : ∀ z ∈ E, z ∉ S.curve ∧ z ∉ S'.curve := fun z hz => by
    rw [← hC.mem_curve_iff_of_isVerticalOff vC (disjoint_right.1 hE hz), and_self]
    exact disjoint_right.1 h.disjoint hz
  have h' : AddsDisc S' T' E := by
    refine ⟨h.isDisc, h.subset, disjoint_right.2 fun z hz => (hSE z hz).2, ?_⟩
    ext z
    by_cases hz : z ∈ E
    · rw [h2 z (disjoint_right.1 hE hz), h.curve_eq, mem_union, mem_union,
        iff_false_intro (hSE z hz).1, iff_false_intro (hSE z hz).2]
    · rw [h1 z hz, mem_union, or_iff_left fun hz' => hz (h.frontier_subset hz')]
  have h3 : ∀ z ∈ E, ∀ t, (z, t) ∈ curtain S.curve ↔ (z, t) ∈ curtain S'.curve := fun z hz t =>
    iff_of_false (fun h => (hSE z hz).1 h.1) fun h => (hSE z hz).2 h.1
  refine ⟨T', h', D, hD, vD, hCD, ?_, ?_⟩
  · exact homMk_comp_homMk_comm h.isClosed hW hE.symm h.isCobordism_death hC hD
      h'.isCobordism_death h.isVerticalOff_death h'.isVerticalOff_death vC vD
      (fun z hz t => or_congr_left (h3 z hz t)) hCD
  · exact homMk_comp_homMk_comm h.isClosed hW hE.symm h.isCobordism_birth hD hC
      h'.isCobordism_birth h.isVerticalOff_birth h'.isVerticalOff_birth vD vC
      (fun z hz t => or_congr_left (h3 z hz t)) fun z hz t => (hCD z hz t).symm

end AddsDisc

end BarNatan.DiskCob3
