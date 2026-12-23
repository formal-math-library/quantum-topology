/-
The regions inside a closed arc of a picture are read off its record.
-/
import Canon.Lemmas.BarNatan.ArcPicture.Marks

/-!
# The regions inside a closed arc of a picture

Two pictures with one record have the same regions inside each closed arc.  Indeed the regions on
the two sides of an arc lie on one side of every other closed arc, so a colouring that records
whether a region lies inside a closed arc in one picture but not in the other is constant, and the
region at the base point of the outer circle lies outside in both.

## Main results

* `BarNatan.ArcPicture.IsNumbering.exists_sides`
* `BarNatan.ArcPicture.IsNumbering.subset_inside_iff`
-/

open Set Metric Filter Topology Jordan

noncomputable section

namespace BarNatan.ArcPicture

/-- A closed curve is no arc. -/
theorem _root_.Jordan.IsJordanCurve.not_isArc {J : Set ℂ} (hJ : IsJordanCurve J) (p q : ℂ) :
    ¬IsArc J p q := fun h => by
  obtain ⟨z, hz⟩ := hJ.isConnected_inside.nonempty
  obtain ⟨w, hw⟩ := hJ.isConnected_outside.nonempty
  have h' := subset_inside_of_isPreconnected h.isPreconnected_compl disjoint_compl_left
    (inside_subset_compl hz) hz (outside_subset_compl hw)
  exact disjoint_left.1 (disjoint_inside_outside J) h' hw

section Arcs

variable {ι : Type} {ks : ι → ℕ} {k : ℕ} {P : ArcPicture ι ks k}

theorem subset_inner_of_isJordanCurve {J : Set ℂ} (hJ : J ∈ P.arcs) (hJc : IsJordanCurve J) :
    J ⊆ P.inner := by
  rcases P.closed_or_ends J hJ with h | ⟨x, y, h, -⟩
  exacts [h.2, absurd h (hJc.not_isArc _ _)]

theorem isOpen_inner [Finite ι] : IsOpen P.inner :=
  isOpen_ball.sdiff (isClosed_iUnion_of_finite fun _ => isClosed_closedBall)

theorem isCompact_of_mem_arcs {A : Set ℂ} (hA : A ∈ P.arcs) : IsCompact A := by
  rcases P.closed_or_ends A hA with h | ⟨x, y, h, -⟩
  exacts [h.1.isCompact, h.isCompact]

theorem isPreconnected_of_mem_arcs {A : Set ℂ} (hA : A ∈ P.arcs) : IsPreconnected A := by
  rcases P.closed_or_ends A hA with ⟨⟨γ, hγ, -, rfl⟩, -⟩ | ⟨x, y, h, -⟩
  exacts [isPreconnected_range hγ, h.isPreconnected]

theorem isPreconnected_of_mem_regions {S : Set ℂ} (hS : S ∈ P.regions) : IsPreconnected S := by
  obtain ⟨z, -, rfl⟩ := hS
  exact isPreconnected_connectedComponentIn

theorem nonempty_of_mem_regions {S : Set ℂ} (hS : S ∈ P.regions) : S.Nonempty := by
  obtain ⟨z, hz, rfl⟩ := hS
  exact ⟨z, mem_connectedComponentIn hz⟩

theorem disjoint_of_mem_regions {S A : Set ℂ} (hS : S ∈ P.regions) (hA : A ∈ P.arcs) :
    Disjoint S A := by
  obtain ⟨z, -, rfl⟩ := hS
  exact disjoint_left.2 fun w hw hwA => (connectedComponentIn_subset _ _ hw).2 ⟨A, hA, hwA⟩

/-- A region lies inside a closed arc if one of its limit points does. -/
theorem subset_inside_iff_mem {S J : Set ℂ} (hS : S ∈ P.regions) (hJ : J ∈ P.arcs)
    (hJc : IsJordanCurve J) {z : ℂ} (hz : z ∈ closure S) (hzJ : z ∉ J) :
    S ⊆ inside J ↔ z ∈ inside J := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hz' := closure_mono h hz
    rw [hJc.closure_inside] at hz'
    exact hz'.resolve_right hzJ
  · obtain ⟨w, hw, hwS⟩ := mem_closure_iff.1 hz _ hJc.isOpen_inside h
    exact subset_inside_of_isPreconnected (isPreconnected_of_mem_regions hS)
      (disjoint_of_mem_regions hS hJ) hwS hw

theorem mem_inside_iff_of_mem_arcs {A J : Set ℂ} (hA : A ∈ P.arcs) (hJ : J ∈ P.arcs) (hne : A ≠ J)
    {z w : ℂ} (hz : z ∈ A) (hw : w ∈ A) : z ∈ inside J ↔ w ∈ inside J := by
  have hd : Disjoint A J := P.disjoint_arcs hA hJ hne
  exact ⟨fun h => subset_inside_of_isPreconnected (isPreconnected_of_mem_arcs hA) hd hz h hw,
    fun h => subset_inside_of_isPreconnected (isPreconnected_of_mem_arcs hA) hd hw h hz⟩

end Arcs

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ} {k : ℕ} {P P' : ArcPicture ι ks k}
  {c : PlanarArcCode ι ks k} {L L' : Fin c.toArcDiagram.loops → Set ℂ}
  {R R' : Fin c.regions → Set ℂ}

/-- A marked point is a limit point of its region. -/
theorem IsNumbering.mark_mem_closure (h : P.IsNumbering c L R) (x : ArcEnd ι ks k) :
    P.mark x ∈ closure (R (c.region x)) := by
  have hc : ∀ i, Continuous (P.point i) := P.continuous_point
  rcases x with q | y
  · exact mem_closure_of_tendsto (((hc none).tendsto _).mono_left nhdsWithin_le_nhds)
      (h.region_outer q)
  · exact mem_closure_of_tendsto (((hc (some y.1)).tendsto _).mono_left nhdsWithin_le_nhds)
      (h.region_hole y)

/-- A closed arc has a region at its sides on either side. -/
theorem IsNumbering.exists_mem_sides (h : P.IsNumbering c L R) (l : Fin c.toArcDiagram.loops)
    {V : Set ℂ} (hVJ : L l ⊆ closure V) (hd : Disjoint V (L l))
    (hsub : ∀ r, (R r ∩ V).Nonempty → R r ⊆ V) : ∃ r ∈ c.sides l, R r ⊆ V := by
  obtain ⟨hJ, hJc⟩ := h.closed_arcs.mapsTo (mem_univ l)
  obtain ⟨z, hz⟩ := hJc.nonempty
  -- near a point of the closed arc, `V` is filled with regions
  have hF : IsClosed (⋃₀ (P.arcs \ {L l})) := by
    rw [sUnion_eq_biUnion]
    exact (P.finite_arcs.subset sdiff_subset).isClosed_biUnion fun A hA =>
      (isCompact_of_mem_arcs hA.1).isClosed
  have hzF : z ∉ ⋃₀ (P.arcs \ {L l}) := fun ⟨A, hA, hzA⟩ =>
    disjoint_left.1 (P.disjoint_arcs hA.1 hJ hA.2) hzA hz
  have hU : P.inner \ ⋃₀ (P.arcs \ {L l}) ∈ 𝓝 z :=
    (isOpen_inner.sdiff hF).mem_nhds ⟨subset_inner_of_isJordanCurve hJ hJc hz, hzF⟩
  have hzcl : z ∈ closure (⋃ r ∈ {r | R r ⊆ V}, R r) := by
    refine mem_closure_iff_nhds.2 fun N hN => ?_
    obtain ⟨w, ⟨hwN, hwU, hwF⟩, hwV⟩ := mem_closure_iff_nhds.1 (hVJ hz) _ (Filter.inter_mem hN hU)
    have hw : w ∈ P.surface \ ⋃₀ P.arcs := ⟨P.inner_subset_surface hwU, fun ⟨A, hA, hwA⟩ =>
      hwF ⟨A, ⟨hA, fun e => disjoint_left.1 hd hwV (e ▸ hwA)⟩, hwA⟩⟩
    obtain ⟨r, -, hr⟩ := h.regions.surjOn ⟨w, hw, rfl⟩
    have hwr : w ∈ R r := hr ▸ mem_connectedComponentIn hw
    exact ⟨w, hwN, mem_iUnion₂.2 ⟨r, hsub r ⟨w, hwr, hwV⟩, hwr⟩⟩
  rw [(toFinite {r | R r ⊆ V}).closure_biUnion] at hzcl
  obtain ⟨r, hr, hzr⟩ := mem_iUnion₂.1 hzcl
  exact ⟨r, (h.sides l r).2 ⟨z, hz, hzr⟩, hr⟩

/-- Of the two regions at the sides of a closed arc, one lies inside it and the other does not. -/
theorem IsNumbering.exists_sides (h : P.IsNumbering c L R) (l : Fin c.toArcDiagram.loops) :
    ∃ r r', c.sides l = s(r, r') ∧ R r ⊆ inside (L l) ∧ ¬R r' ⊆ inside (L l) := by
  obtain ⟨hJ, hJc⟩ := h.closed_arcs.mapsTo (mem_univ l)
  have hR : ∀ r, R r ∈ P.regions := fun r => h.regions.mapsTo (mem_univ r)
  have hV : ∀ r, Disjoint (R r) (L l) := fun r => disjoint_of_mem_regions (hR r) hJ
  obtain ⟨r₁, hr₁, h₁⟩ := h.exists_mem_sides l (V := inside (L l))
    (by rw [hJc.closure_inside]; exact subset_union_right) (disjoint_inside _)
    fun r ⟨z, hz, hzV⟩ =>
      subset_inside_of_isPreconnected (isPreconnected_of_mem_regions (hR r)) (hV r) hz hzV
  obtain ⟨r₂, hr₂, h₂⟩ := h.exists_mem_sides l (V := outside (L l))
    (by rw [hJc.closure_outside]; exact subset_union_right) (disjoint_outside _)
    fun r ⟨z, hz, hzV⟩ =>
      subset_outside_of_isPreconnected (isPreconnected_of_mem_regions (hR r)) (hV r) hz hzV
  have h₂' : ¬R r₂ ⊆ inside (L l) := fun h' => by
    obtain ⟨z, hz⟩ := nonempty_of_mem_regions (hR r₂)
    exact disjoint_left.1 (disjoint_inside_outside _) (h' hz) (h₂ hz)
  have h12 : r₁ ≠ r₂ := fun e => h₂' (e ▸ h₁)
  exact ⟨r₁, r₂, (Sym2.mem_and_mem_iff h12).1 ⟨hr₁, hr₂⟩, h₁, h₂'⟩

/-- The region at the base point of the outer circle is outside of every closed arc. -/
theorem IsNumbering.not_subset_inside_base (h : P.IsNumbering c L R)
    (l : Fin c.toArcDiagram.loops) : ¬R (c.base none) ⊆ inside (L l) := by
  obtain ⟨hJ, hJc⟩ := h.closed_arcs.mapsTo (mem_univ l)
  intro hsub
  have h1 : P.point none 0 ∈ inside (L l) := hsub (h.base none)
  have h2 : P.point none 0 ∈ closure (closedBall (0 : ℂ) 1)ᶜ := by
    have h3 : P.point none 0 ∈ sphere (0 : ℂ) 1 := by
      rw [← P.range_circleMap_none, ← P.range_point]
      exact ⟨0, rfl⟩
    rw [closure_compl, interior_closedBall _ one_ne_zero]
    exact fun h4 => (mem_ball.1 h4).ne (mem_sphere.1 h3)
  obtain ⟨w, hw, hwb⟩ := mem_closure_iff.1 h2 _ hJc.isOpen_inside h1
  exact disjoint_left.1 (disjoint_inside_outside _) hw (compl_closedBall_subset_outside
    ((subset_inner_of_isJordanCurve hJ hJc).trans
      (sdiff_subset.trans ball_subset_closedBall)) hwb)

/-- Two pictures with one record have the same regions inside each closed arc. -/
theorem IsNumbering.subset_inside_iff (h : P.IsNumbering c L R) (h' : P'.IsNumbering c L' R')
    (l : Fin c.toArcDiagram.loops) (r : Fin c.regions) :
    R r ⊆ inside (L l) ↔ R' r ⊆ inside (L' l) := by
  classical
  -- the colouring by the inside of the closed arc
  have key : ∀ {P : ArcPicture ι ks k} {L R}, P.IsNumbering c L R →
      (∀ x, R (c.region (c.toArcDiagram.pair x)) ⊆ inside (L l) ↔ R (c.region x) ⊆ inside (L l)) ∧
        (∀ m ≠ l, ∀ r ∈ c.sides m, ∀ r' ∈ c.sides m, R r ⊆ inside (L l) ↔ R r' ⊆ inside (L l)) ∧
          ∀ r ∈ c.sides l, ∀ r' ∈ c.sides l, r ≠ r' →
            (R r ⊆ inside (L l) ↔ ¬R r' ⊆ inside (L l)) := by
    intro P L R h
    obtain ⟨hJ, hJc⟩ := h.closed_arcs.mapsTo (mem_univ l)
    have hR : ∀ r, R r ∈ P.regions := fun r => h.regions.mapsTo (mem_univ r)
    refine ⟨fun x => ?_, fun m hm r hr r' hr' => ?_, fun r hr r' hr' hne => ?_⟩
    · obtain ⟨A, hA, hAx⟩ := h.pair x
      have hAJ : A ≠ L l := fun e => hJc.not_isArc _ _ (e ▸ hAx)
      have hd : Disjoint A (L l) := P.disjoint_arcs hA hJ hAJ
      rw [subset_inside_iff_mem (hR _) hJ hJc (h.mark_mem_closure _)
          (disjoint_left.1 hd hAx.right_mem),
        subset_inside_iff_mem (hR _) hJ hJc (h.mark_mem_closure _)
          (disjoint_left.1 hd hAx.left_mem)]
      exact mem_inside_iff_of_mem_arcs hA hJ hAJ hAx.right_mem hAx.left_mem
    · obtain ⟨hA, hAc⟩ := h.closed_arcs.mapsTo (mem_univ m)
      have hAJ : L m ≠ L l := fun e => hm (h.closed_arcs.injOn (mem_univ _) (mem_univ _) e)
      have hd : Disjoint (L m) (L l) := P.disjoint_arcs hA hJ hAJ
      obtain ⟨z, hz, hzr⟩ := (h.sides m r).1 hr
      obtain ⟨w, hw, hwr⟩ := (h.sides m r').1 hr'
      rw [subset_inside_iff_mem (hR _) hJ hJc hzr (disjoint_left.1 hd hz),
        subset_inside_iff_mem (hR _) hJ hJc hwr (disjoint_left.1 hd hw)]
      exact mem_inside_iff_of_mem_arcs hA hJ hAJ hz hw
    · obtain ⟨r₁, r₂, hs, h₁, h₂⟩ := h.exists_sides l
      rw [hs, Sym2.mem_iff] at hr hr'
      rcases hr with rfl | rfl <;> rcases hr' with rfl | rfl
      exacts [absurd rfl hne, iff_of_true h₁ h₂, iff_of_false h₂ (not_not.2 h₁), absurd rfl hne]
  obtain ⟨h₁, h₂, h₃⟩ := key h
  obtain ⟨h₁', h₂', h₃'⟩ := key h'
  have hcol := c.isRegions.2.2.2.1
    (fun r => decide (R r ⊆ inside (L l) ↔ R' r ⊆ inside (L' l)))
    (fun x => by simp only [h₁, h₁']) (fun m => by
      obtain ⟨a, b, hab⟩ : ∃ a b, c.sides m = s(a, b) := ⟨_, _, (Quot.out_eq (c.sides m)).symm⟩
      have ha : a ∈ c.sides m := hab ▸ Sym2.mem_mk_left a b
      have hb : b ∈ c.sides m := hab ▸ Sym2.mem_mk_right a b
      rw [hab, Sym2.map_mk, Sym2.mk_isDiag_iff, decide_eq_decide]
      by_cases hm : m = l
      · subst hm
        by_cases e : a = b
        · rw [e]
        · rw [h₃ a ha b hb e, h₃' a ha b hb e, not_iff_not]
      · rw [h₂ m hm a ha b hb, h₂' m hm a ha b hb]) r (c.base none)
  have hb : (R (c.base none) ⊆ inside (L l) ↔ R' (c.base none) ⊆ inside (L' l)) :=
    iff_of_false (h.not_subset_inside_base l) (h'.not_subset_inside_base l)
  simpa [hb] using hcol

end BarNatan.ArcPicture
