/-
Stratified complexes cut open along a subcomplex.
-/
import Canon.DefectTQFT.Bord.Complex
import Canon.Lemmas.PL.CutOpen.Basic
import Canon.Lemmas.Topology.CutOpen

/-!
# Stratified complexes cut open

Let `R` be a set of simplices of a complex, for instance those in the regions.  The complex cut open
along the other simplices collapses onto the closure of the union `U` of the open simplices of `R`.

## Main definitions

* `DefectTQFT.StratifiedComplex.uncut`: the collapse onto the realisation of the complex.

## Main results

* `DefectTQFT.StratifiedComplex.isCutOpen_uncut`: it cuts the realisation open along the simplices
  outside `R`.
-/

open Set Topology PL

noncomputable section

namespace DefectTQFT.StratifiedComplex

universe u

variable {n c : ℕ} {L : Fin (n + 1) → Type u} {P : StratifiedComplex L c} {R : Set (Finset ℕ)}
  [Fintype (Side R)]

/-- Each point of the complex cut open lies over a point of the realisation. -/
theorem collapse_mem_points (hR : R ⊆ P.faces) {y : Side R → ℝ} (hy : y ∈ cutSpace R) :
    collapse R y ∈ P.points := by
  obtain ⟨a, ha⟩ := exists_isTop hy
  obtain ⟨t, ht⟩ := a.side_nonempty
  obtain ⟨htR, hat⟩ := Side.mem_and_subset ht
  have haP : a.face ∈ P.faces := P.isSome_of_subset (hR htR) hat a.face_nonempty
  have hv : ∀ v, collapse R y v ≠ 0 ↔ v ∈ a.face := collapse_ne_zero_iff hy ha
  refine ⟨collapse_nonneg hy, fun v hvP => not_not.1 fun h => hvP
    (subset_vertexFinset haP ((hv v).1 h)), ?_, sum_collapse hy fun b hb =>
      (ha.2 b hb).1.trans (subset_vertexFinset haP)⟩
  convert haP
  ext v
  rw [support, Finset.mem_filter, hv]
  exact and_iff_right_of_imp fun h => subset_vertexFinset haP h

/-- The collapse of the complex cut open onto the closure of the union of the open simplices of
`R`. -/
def uncut (hR : R ⊆ P.faces) (y : cutSpace R) : P.Space :=
  ⟨collapse R y, collapse_mem_points hR y.2⟩

/-- The support of a point is the face on a side of which the point lies. -/
theorem support_uncut (hR : R ⊆ P.faces) {y : cutSpace R} {a : Side R} (ha : PL.IsTop y.1 a) :
    P.support (uncut hR y).1 = a.face := by
  ext v
  rw [support, Finset.mem_filter]
  refine ⟨fun h => (collapse_ne_zero_iff y.2 ha v).1 h.2, fun h => ?_⟩
  have h0 := (collapse_ne_zero_iff y.2 ha v).2 h
  exact ⟨not_not.1 fun h' => h0 ((uncut hR y).2.2.1 v h'), h0⟩

/-- A point over an open simplex of `R`. -/
theorem mem_regionPart_iff (hR : R ⊆ P.faces) (y : cutSpace R) :
    y.1 ∈ regionPart R ↔ P.support (uncut hR y).1 ∈ R := by
  constructor
  · rintro ⟨-, a, ha, haR⟩
    rwa [support_uncut hR ha]
  · intro h
    obtain ⟨a, ha⟩ := exists_isTop y.2
    exact ⟨y.2, a, ha, support_uncut hR ha ▸ h⟩

/-- The collapse cuts the realisation open along the simplices outside `R`. -/
theorem isCutOpen_uncut (hR : R ⊆ P.faces) :
    IsCutOpen {x | P.support x.1 ∈ R} (uncut hR : cutSpace R → P.Space) := by
  have hnhds (y : cutSpace R) {N : Set (cutSpace R)} (hN : N ∈ 𝓝 y) : ∃ U ∈ 𝓝 y, U ⊆ N ∧
      IsConnected (U ∩ uncut hR ⁻¹' {x | P.support x.1 ∈ R}) := by
    obtain ⟨U, hU, hUN⟩ := mem_nhds_subtype _ _ _ |>.1 hN
    obtain ⟨W, hW, hWU, hc⟩ := exists_nhds_isPathConnected y.2 hU
    refine ⟨Subtype.val ⁻¹' W, preimage_coe_mem_nhds_subtype.2 (mem_nhdsWithin_of_mem_nhds hW),
      fun z hz => hUN (hWU ⟨z.2, hz⟩), ?_⟩
    have himg : Subtype.val '' (Subtype.val ⁻¹' W ∩ uncut hR ⁻¹' {x | P.support x.1 ∈ R}) =
        regionPart R ∩ W := by
      ext z
      constructor
      · rintro ⟨z, ⟨hz, hzR⟩, rfl⟩
        exact ⟨(mem_regionPart_iff hR z).2 hzR, hz⟩
      · exact fun hz => ⟨⟨z, hz.1.1⟩, ⟨hz.2, (mem_regionPart_iff hR ⟨z, hz.1.1⟩).1 hz.1⟩, rfl⟩
    exact ⟨image_nonempty.1 (himg ▸ hc.nonempty),
      IsInducing.subtypeVal.isPreconnected_image.1 (himg ▸ hc.isConnected.2)⟩
  have hcont : Continuous (uncut hR : cutSpace R → P.Space) :=
    ((collapse R).continuous_of_finiteDimensional.comp continuous_subtype_val).subtype_mk _
  refine ⟨hcont.isProperMap, fun x => ?_, ⟨fun _ hy => hy, fun y hy z hz h => ?_, fun x hx => ?_⟩,
    fun y => mem_closure_iff_nhds.2 fun N hN => ?_, fun y N hN => ?_⟩
  · refine Finite.of_injOn (f := fun y : cutSpace R => (exists_isTop y.2).choose)
      (t := univ) (fun _ _ => mem_univ _) (fun y hy z hz h => ?_) finite_univ
    exact Subtype.ext (eq_of_collapse_eq y.2 z.2 (exists_isTop y.2).choose_spec
      (by convert (exists_isTop z.2).choose_spec using 1) (congrArg Subtype.val (hy.trans hz.symm)))
  · obtain ⟨a, ha⟩ := exists_isTop y.2
    obtain ⟨b, hb⟩ := exists_isTop z.2
    have hab : a.face = b.face := by rw [← support_uncut hR ha, ← support_uncut hR hb, h]
    have haR : a.face ∈ R := support_uncut hR ha ▸ hy
    exact Subtype.ext (eq_of_collapse_eq y.2 z.2 ha (Side.eq_of_mem haR hab ▸ hb)
      (congrArg Subtype.val h))
  · let a : Side R := Side.of (t := P.support x.1) hx subset_rfl (nonempty_of_mem_faces x.2.2.2.1)
    have hx' : ∀ v, x.1 v ≠ 0 ↔ v ∈ a.face := fun v => by
      show _ ↔ v ∈ P.support x.1
      rw [support, Finset.mem_filter]
      exact ⟨fun h => ⟨not_not.1 fun h' => h (x.2.2.1 v h'), h⟩, And.right⟩
    have h1 : ∑ v ∈ a.face, x.1 v = 1 := x.2.2.2.2 ▸ Finset.sum_subset (Finset.filter_subset _ _)
      fun v _ hv => not_not.1 fun h => hv ((hx' v).1 h)
    obtain ⟨y, hy, -, hyx⟩ := exists_collapse_eq x.2.1 h1 hx'
    have hyx' : uncut hR ⟨y, hy⟩ = x := Subtype.ext hyx
    exact ⟨⟨y, hy⟩, by rwa [mem_preimage, hyx'], hyx'⟩
  · obtain ⟨U, -, hUN, hU⟩ := hnhds y hN
    exact hU.nonempty.mono (inter_subset_inter_left _ hUN)
  · obtain ⟨U, hU, hUN, hc⟩ := hnhds y hN
    exact ⟨U, hU, hUN, hc.isPreconnected⟩

end DefectTQFT.StratifiedComplex
