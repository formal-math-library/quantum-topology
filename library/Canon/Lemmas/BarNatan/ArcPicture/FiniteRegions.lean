/-
The arcs of a picture of a planar arc diagram cut the disc into finitely many regions.
-/
import Canon.Lemmas.BarNatan.ArcPicture.ClosedArcs
import Canon.Lemmas.BarNatan.ArcPicture.ClosedSides
import Canon.Lemmas.BarNatan.ArcPicture.Collar
import Canon.Lemmas.BarNatan.ArcPicture.Sides

/-!
# The regions of a picture are finite in number and connected through its arcs

The disc with the open holes removed is connected, so one gets from every region of a picture to
every other one by crossing arcs.  At most two regions touch an arc.

## Main results

* `BarNatan.ArcPicture.eq_of_forall_arcs`: a function of the regions that does not change across
  the arcs is constant.
* `BarNatan.ArcPicture.finite_regions`: a picture has finitely many regions.
-/

open Set Filter Topology

namespace BarNatan

namespace ArcPicture

variable {ι : Type} {ks : ι → ℕ} {k : ℕ} (P : ArcPicture ι ks k)

theorem isClosed_sUnion_of_subset {S : Set (Set ℂ)} (hS : S ⊆ P.arcs) : IsClosed (⋃₀ S) := by
  rw [sUnion_eq_biUnion]
  exact (P.finite_arcs.subset hS).isClosed_biUnion fun A hA =>
    (isCompact_of_mem_arcs (hS hA)).isClosed

/-- The points of the surface near a point off the arcs lie in its region. -/
theorem eventually_connectedComponentIn_eq [Finite ι] {z : ℂ} (hz : z ∈ P.surface \ ⋃₀ P.arcs) :
    ∀ᶠ p in 𝓝[P.surface] z, p ∉ ⋃₀ P.arcs ∧ connectedComponentIn (P.surface \ ⋃₀ P.arcs) p =
      connectedComponentIn (P.surface \ ⋃₀ P.arcs) z := by
  cases nonempty_fintype ι
  obtain ⟨S, hS, hSc, hSn⟩ := HoledDisc.exists_isPreconnected_nhds (H := P.toHoledDisc) hz.1
    ((P.isClosed_sUnion_of_subset subset_rfl).isOpen_compl.mem_nhds hz.2)
  filter_upwards [hSn] with p hp
  have hSs : S ⊆ P.surface \ ⋃₀ P.arcs := fun q hq => ⟨(hS hq).1, (hS hq).2⟩
  exact ⟨(hS hp).2, (connectedComponentIn_eq (hSc.subset_connectedComponentIn
    (mem_of_mem_nhdsWithin hz.1 hSn) hSs hp)).symm⟩

/-- A function of the regions of a picture which takes a single value on the regions that touch an
arc, for every arc, is constant. -/
theorem eq_of_forall_arcs [Finite ι] {Y : Type*} (F : Set ℂ → Y)
    (hF : ∀ A ∈ P.arcs, ∃ w : Y, ∀ z ∈ A, ∀ᶠ p in 𝓝[P.surface \ ⋃₀ P.arcs] z,
      F (connectedComponentIn (P.surface \ ⋃₀ P.arcs) p) = w) :
    ∀ R ∈ P.regions, ∀ R' ∈ P.regions, F R = F R' := by
  classical
  cases nonempty_fintype ι
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  have : Nonempty Y := ⟨F ∅⟩
  choose! w hw using hF
  have hA : ∀ z ∈ ⋃₀ P.arcs, ∃ A ∈ P.arcs, z ∈ A := fun z hz => hz
  choose! a ha haz using hA
  have haA : ∀ A ∈ P.arcs, ∀ z ∈ A, a z = A := fun A hA z hz =>
    P.disjoint_arcs.elim_set (ha z ⟨A, hA, hz⟩) hA z (haz z ⟨A, hA, hz⟩) hz
  let G : ℂ → Y := fun z => if z ∈ ⋃₀ P.arcs then w (a z) else
    F (connectedComponentIn (P.surface \ ⋃₀ P.arcs) z)
  have hG : ∀ z ∈ P.surface, ∀ᶠ p in 𝓝[P.surface] z, G p = G z := by
    intro z hz
    by_cases hzA : z ∈ ⋃₀ P.arcs
    · obtain ⟨A, hA, hzA'⟩ := id hzA
      have h1 := eventually_nhdsWithin_iff.1 (hw A hA z hzA')
      have h2 : z ∉ ⋃₀ (P.arcs \ {A}) := by
        rintro ⟨B, hB, hzB⟩
        exact hB.2 (P.disjoint_arcs.elim_set hB.1 hA z hzB hzA')
      have h3 := (P.isClosed_sUnion_of_subset
        (sdiff_subset (s := P.arcs) (t := {A}))).isOpen_compl.mem_nhds h2
      filter_upwards [mem_nhdsWithin_of_mem_nhds h1, mem_nhdsWithin_of_mem_nhds h3,
        self_mem_nhdsWithin] with p hp1 hp2 hp3
      simp only [G, if_pos hzA, haA A hA z hzA']
      split_ifs with hp
      · obtain ⟨B, hB, hpB⟩ := hp
        by_cases hBA : B = A
        · rw [haA B hB p hpB, hBA]
        · exact absurd ⟨B, ⟨hB, hBA⟩, hpB⟩ hp2
      · exact hp1 ⟨hp3, hp⟩
    · filter_upwards [P.eventually_connectedComponentIn_eq ⟨hz, hzA⟩] with p hp
      simp only [G, if_neg hzA, if_neg hp.1, hp.2]
  have : PreconnectedSpace P.surface :=
    isPreconnected_iff_preconnectedSpace.1 P.toHoledDisc.isPreconnected_surface
  have hc : IsLocallyConstant fun z : P.surface => G z := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun z => ?_
    have h := hG z z.2
    rw [nhdsWithin_eq_map_subtype_coe z.2] at h
    exact h
  have h := hc.apply_eq_of_preconnectedSpace ⟨x, hx.1⟩ ⟨y, hy.1⟩
  simpa only [G, if_neg hx.2, if_neg hy.2] using h

/-- At most two regions touch an arc. -/
theorem exists_two_regions [Finite ι] {A : Set ℂ} (hA : A ∈ P.arcs) :
    ∃ C C' : Set ℂ, ∀ z ∈ A, ∀ᶠ p in 𝓝[P.surface \ ⋃₀ P.arcs] z,
      connectedComponentIn (P.surface \ ⋃₀ P.arcs) p = C ∨
        connectedComponentIn (P.surface \ ⋃₀ P.arcs) p = C' := by
  have hU := (P.isClosed_sUnion_of_subset (sdiff_subset (s := P.arcs) (t := {A}))).isOpen_compl
  have hAU : A ⊆ (⋃₀ (P.arcs \ {A}))ᶜ := by
    rintro z hz ⟨B, hB, hzB⟩
    exact hB.2 (P.disjoint_arcs.elim_set hB.1 hA z hzB hz)
  have hsub : (P.surface ∩ (⋃₀ (P.arcs \ {A}))ᶜ) \ A ⊆ P.surface \ ⋃₀ P.arcs := by
    rintro z ⟨⟨hz, hzU⟩, hzA⟩
    refine ⟨hz, ?_⟩
    rintro ⟨B, hB, hzB⟩
    by_cases hBA : B = A
    · exact hzA (hBA ▸ hzB)
    · exact hzU ⟨B, ⟨hB, hBA⟩, hzB⟩
  have hone : ∀ R : Set ℂ, IsPreconnected R → R ⊆ P.surface \ ⋃₀ P.arcs →
      ∃ C, ∀ p ∈ R, connectedComponentIn (P.surface \ ⋃₀ P.arcs) p = C := by
    intro R hR hRs
    rcases R.eq_empty_or_nonempty with rfl | ⟨r, hr⟩
    · exact ⟨∅, fun p hp => hp.elim⟩
    · exact ⟨_, fun p hp => connectedComponentIn_eq (hR.subset_connectedComponentIn hp hRs hr)⟩
  obtain ⟨R, R', hR, hR', hRs, hRs', h⟩ : ∃ R R' : Set ℂ, IsPreconnected R ∧ IsPreconnected R' ∧
      R ⊆ P.surface \ ⋃₀ P.arcs ∧ R' ⊆ P.surface \ ⋃₀ P.arcs ∧
      ∀ z ∈ A, ∀ᶠ p in 𝓝 z, p ∈ P.surface → p ∈ A ∪ R ∪ R' := by
    rcases P.closed_or_ends A hA with ⟨hJ, hin⟩ | ⟨x, y, hxy, hin⟩
    · obtain ⟨R, R', hR, hR', hRs, hRs', h⟩ :=
        HoledDisc.exists_closed_sides P.toHoledDisc hJ hin hU hAU
      exact ⟨R, R', hR, hR', fun z hz => hsub ⟨⟨P.toHoledDisc.inner_subset_surface (hRs hz).1.1,
          (hRs hz).1.2⟩, fun hzA => (hRs hz).2.1 hzA⟩,
        fun z hz => hsub ⟨⟨P.toHoledDisc.inner_subset_surface (hRs' hz).1.1, (hRs' hz).1.2⟩,
          fun hzA => (hRs' hz).2.1 hzA⟩,
        fun z hz => (h z hz).mono fun p hp _ => hp⟩
    · obtain ⟨R, R', hR, hR', hRs, -, h⟩ := HoledDisc.exists_sides P.toHoledDisc hxy hin hU hAU
      exact ⟨R, R', hR, hR', (subset_union_left.trans hRs).trans hsub,
        (subset_union_right.trans hRs).trans hsub, h⟩
  obtain ⟨C, hC⟩ := hone R hR hRs
  obtain ⟨C', hC'⟩ := hone R' hR' hRs'
  refine ⟨C, C', fun z hz => ?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (h z hz), self_mem_nhdsWithin] with p hp hpX
  rcases hp hpX.1 with (hpA | hpR) | hpR
  · exact absurd ⟨A, hA, hpA⟩ hpX.2
  · exact Or.inl (hC p hpR)
  · exact Or.inr (hC' p hpR)

/-- The arcs of a picture cut the disc with the holes removed into finitely many regions. -/
theorem finite_regions [Finite ι] : P.regions.Finite := by
  have h2 : ∀ A ∈ P.arcs, ∃ C C' : Set ℂ, ∀ z ∈ A, ∀ᶠ p in 𝓝[P.surface \ ⋃₀ P.arcs] z,
      connectedComponentIn (P.surface \ ⋃₀ P.arcs) p = C ∨
        connectedComponentIn (P.surface \ ⋃₀ P.arcs) p = C' := fun A hA => P.exists_two_regions hA
  choose! C C' hC using h2
  let T : Set (Set ℂ) := C '' P.arcs ∪ C' '' P.arcs
  have hT : T.Finite := (P.finite_arcs.image C).union (P.finite_arcs.image C')
  have hmem : ∀ A ∈ P.arcs, ∀ z ∈ A, ∀ᶠ p in 𝓝[P.surface \ ⋃₀ P.arcs] z,
      connectedComponentIn (P.surface \ ⋃₀ P.arcs) p ∈ T := fun A hA z hz =>
    (hC A hA z hz).mono fun p hp => hp.elim (fun h => Or.inl ⟨A, hA, h.symm⟩)
      fun h => Or.inr ⟨A, hA, h.symm⟩
  by_cases hR : ∃ R ∈ P.regions, R ∈ T
  · obtain ⟨R, hR, hRT⟩ := hR
    refine hT.subset fun R' hR' => ?_
    have h := P.eq_of_forall_arcs (· ∈ T) (fun A hA => ⟨True, fun z hz =>
      (hmem A hA z hz).mono fun p hp => eq_true hp⟩) R hR R' hR'
    exact h.mp hRT
  · refine Set.Subsingleton.finite fun R hR₁ R' hR₁' => P.eq_of_forall_arcs id
      (fun A hA => ⟨∅, fun z hz => ?_⟩) R hR₁ R' hR₁'
    filter_upwards [hmem A hA z hz, self_mem_nhdsWithin] with p hp hpX
    exact absurd ⟨_, ⟨p, hpX, rfl⟩, hp⟩ hR

end ArcPicture

end BarNatan
