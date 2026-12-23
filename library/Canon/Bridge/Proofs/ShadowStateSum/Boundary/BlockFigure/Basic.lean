/-
The figure of one block on the sphere of its halves.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Chain.Cut
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Chain.HalfBall
import Canon.Bridge.Proofs.ShadowStateSum.PlanarBlock.NodeRim

/-!
# The figure of a block

The plane of a planar block with its point at infinity is the common sphere of the two halves.
There the nodes of the used fingers and the rims of the used arcs form a figure, the same for both
halves, whose free part is the free part of the plane with the point at infinity.

## Main definitions

* `Canon.ShadowRow.fingerPlace`, `rimParam`: places in the plane and parameters of a rim;
* `Canon.ShadowRow.blockFigure`: the figure.

## Main results

* `Canon.ShadowRow.free_blockFigure`: its free part.
-/

open Set Metric

noncomputable section

namespace Canon.ShadowRow

open CraneYetter

/-- A point of the plane by its place relative to a finger. -/
def fingerPlace (k : Fin 5) (p : ℝ × ℝ) : ℝ × ℝ := (16 * ((k : ℕ) : ℝ) + p.1, p.2)

/-- The parameter of a rim at a point of the rectangle of a band. -/
def rimParam (x : ℝ × ℝ) : ℝ × ℝ := (-(23 / 16) + 31 / 8 * x.1, x.2)

theorem injective_fingerPlace (k : Fin 5) : Function.Injective (fingerPlace k) := fun p q e => by
  simp [fingerPlace] at e
  exact Prod.ext e.1 e.2

theorem fingerPlace_mem_blockNode_iff {B : BlockArcs} {J : Finset (Fin 10)} {k : Fin 5}
    {p : ℝ × ℝ} : fingerPlace k p ∈ blockNode B J k ↔ p ∈ nodePatch (usedSlots B J k) := by
  simp [fingerPlace, blockNode]

theorem blockNode_eq_image (B : BlockArcs) (J : Finset (Fin 10)) (k : Fin 5) :
    blockNode B J k =
      (fun z => fingerPlace k (nodeChart (usedSlots B J k) z)) '' closedBall 0 1 := by
  rw [← image_image (fingerPlace k), (bijOn_nodeChart _).image_eq]
  ext x
  refine ⟨fun h => ⟨_, h, by simp [fingerPlace]⟩, ?_⟩
  rintro ⟨p, hp, rfl⟩
  exact fingerPlace_mem_blockNode_iff.2 hp

theorem continuous_rimParam : Continuous rimParam := by unfold rimParam; fun_prop

theorem injective_rimParam : Function.Injective rimParam := fun x y e => by
  simp [rimParam] at e
  exact Prod.ext e.1 e.2

theorem bijOn_rimParam : BijOn rimParam bandDomain rimBox := by
  refine ⟨fun x hx => ?_, injective_rimParam.injOn, fun q hq => ?_⟩
  · obtain ⟨⟨h₁, h₂⟩, h⟩ := hx
    exact ⟨⟨by simp [rimParam]; linarith, by simp [rimParam]; linarith⟩, h⟩
  · obtain ⟨⟨h₁, h₂⟩, h⟩ := hq
    exact ⟨((q.1 + 23 / 16) * (8 / 31), q.2),
      ⟨⟨by simp only; linarith, by simp only; linarith⟩, h⟩,
      Prod.ext (by simp only [rimParam]; ring) rfl⟩

theorem rimParam_endTime (e : Bool) (a : ℝ) :
    rimParam (endTime e, a) = (cond e (39 / 16) (-(23 / 16)), a) := by
  cases e <;> simp [rimParam, endTime]; norm_num

variable {B : BlockArcs} {K : Finset (Fin 5)} {J : Finset (Fin 10)}

variable (hJK : ∀ j ∈ J, ∀ e, (B.endAt j e).1 ∈ K) (hinj : HasPlanarShadows B J)

/-- **The figure of a block**: on the sphere of either half, the nodes of the used fingers as discs
and the rims of the used arcs as rectangles, along an arc from its first end to its last. -/
def blockFigure : RibbonFigure TwoSphere {k // k ∈ K} {j // j ∈ J} where
  node k z := planeToSphere (fingerPlace k (nodeChart (usedSlots B J k) z))
  band j x := planeToSphere (rimPoint B j (rimParam x))
  ends j e := ⟨(B.endAt j e).1, hJK j j.2 e⟩
  continuousOn_node k := by
    have : Continuous (fingerPlace k) := by unfold fingerPlace; fun_prop
    exact (continuous_planeToSphere.comp (this.comp (continuous_nodeChart _))).continuousOn
  injOn_node k z hz w hw e :=
    (bijOn_nodeChart _).injOn hz hw (injective_fingerPlace _ (injective_planeToSphere e))
  continuousOn_band j := (continuous_planeToSphere.comp
    ((continuous_rimPoint B j).comp continuous_rimParam)).continuousOn
  injOn_band j x hx y hy e := bijOn_rimParam.injOn hx hy (rimPoint_inj hinj j.2 j.2
    (bijOn_rimParam.mapsTo hx) (bijOn_rimParam.mapsTo hy) (injective_planeToSphere e)).2
  disjoint_node k l hne := by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, e⟩
    have h := congrArg Prod.fst (injective_planeToSphere e)
    have h₁ := (mem_nodePatch_iff.1 ((bijOn_nodeChart (usedSlots B J k)).mapsTo hz)).1
    have h₂ := (mem_nodePatch_iff.1 ((bijOn_nodeChart (usedSlots B J l)).mapsTo hw)).1
    simp only [fingerPlace] at h
    refine hne (Subtype.ext (finger_unique
      (x := 16 * (((k : Fin 5) : ℕ) : ℝ) + (nodeChart (usedSlots B J k) z).1) ?_ ?_))
    · rw [add_sub_cancel_left]; linarith
    · rw [← h, add_sub_cancel_left]; linarith
  disjoint_band i j hne := by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, e⟩
    exact hne (Subtype.ext (rimPoint_inj hinj j.2 i.2 (bijOn_rimParam.mapsTo hy)
      (bijOn_rimParam.mapsTo hx) (injective_planeToSphere e)).1.symm)
  band_end j e a ha := by
    have hx : |(strandPlace (B.endAt j e).2).1 + (strandShift e (a : ℂ)).1| ≤ 3 / 80 :=
      (column_bounds _ (abs_endShift_le e (abs_le.2 ha))).1.trans (by norm_num)
    obtain ⟨z, hz, -, hz'⟩ := nodeChart_bottom (usedSlots B J (B.endAt j e).1) hx
    refine ⟨z, hz, ?_⟩
    simp only [rimParam_endTime, rimPoint_end j.2 e (abs_le.2 ha), hz', fingerPlace]
  band_node j k x hx := by
    rintro ⟨z, hz, e⟩
    have h := injective_planeToSphere e
    obtain ⟨b, hb, hk⟩ := rimPoint_mem_blockNode j.2 (bijOn_rimParam.mapsTo hx)
      (h ▸ fingerPlace_mem_blockNode_iff.2 ((bijOn_nodeChart _).mapsTo hz))
    refine ⟨b, ?_, Subtype.ext hk⟩
    cases b <;> simp only [rimParam, endTime, cond_false, cond_true] at hb ⊢ <;> linarith

theorem planeToSphere_mem_free_iff (x : ℝ × ℝ) :
    planeToSphere x ∈ (blockFigure hJK hinj).free ↔ x ∈ blockFree B K J := by
  rw [RibbonFigure.mem_free_iff, mem_blockFree_iff hJK hinj]
  simp only [blockFigure, injective_planeToSphere.ne_iff]
  refine and_congr ⟨fun h k hk => h ⟨k, hk⟩, fun h k => h k k.2⟩ ⟨fun h j hj q hq ha => ?_,
    fun h j p hp => h j j.2 _ (bijOn_rimParam.mapsTo (RibbonFigure.openBand_subset hp))
      (abs_lt.2 hp.2)⟩
  obtain ⟨p, hp, rfl⟩ := bijOn_rimParam.surjOn hq
  exact h ⟨j, hj⟩ p ⟨hp.1, abs_lt.1 ha⟩

theorem poleSphere_mem_free : poleSphere ∈ (blockFigure hJK hinj).free :=
  (RibbonFigure.mem_free_iff _).2 ⟨fun _ _ _ => planeToSphere_ne_poleSphere _,
    fun _ _ _ => planeToSphere_ne_poleSphere _⟩

/-- **The free part of the figure** is that of the plane and the point at infinity. -/
theorem free_blockFigure :
    (blockFigure hJK hinj).free = insert poleSphere (planeToSphere '' blockFree B K J) := by
  ext s
  rcases eq_poleSphere_or_exists s with rfl | ⟨x, rfl⟩
  · exact iff_of_true (poleSphere_mem_free hJK hinj) (mem_insert _ _)
  · rw [planeToSphere_mem_free_iff, mem_insert_iff, injective_planeToSphere.mem_set_image,
      or_iff_right (planeToSphere_ne_poleSphere x)]

theorem isClosed_blockFree {B : BlockArcs} {K : Finset (Fin 5)} {J : Finset (Fin 10)}
    (hJK : ∀ j ∈ J, ∀ e, (B.endAt j e).1 ∈ K) (hinj : HasPlanarShadows B J) :
    IsClosed (blockFree B K J) := by
  obtain ⟨g, hg⟩ := exists_usedEnds hJK hinj
  convert isClosed_eq (hg.continuous false) (hg.continuous true) using 1
  ext x
  exact (hg.free x).symm

theorem isClosed_free_blockFigure : IsClosed (blockFigure hJK hinj).free := by
  rw [← isOpen_compl_iff]
  have e : (blockFigure hJK hinj).freeᶜ =
      (fun z : ℂ => planeToSphere (z.re, z.im)) '' {z | (z.re, z.im) ∉ blockFree B K J} := by
    ext s
    rcases eq_poleSphere_or_exists s with rfl | ⟨x, rfl⟩
    · refine iff_of_false (fun h => h (poleSphere_mem_free hJK hinj)) ?_
      rintro ⟨z, -, h⟩
      exact planeToSphere_ne_poleSphere _ h
    · rw [mem_compl_iff, planeToSphere_mem_free_iff]
      refine ⟨fun h => ⟨⟨x.1, x.2⟩, h, rfl⟩, ?_⟩
      rintro ⟨z, hz, h⟩
      exact injective_planeToSphere h ▸ hz
  have hc : Continuous fun z : ℂ => (z.re, z.im) :=
    Complex.continuous_re.prodMk Complex.continuous_im
  rw [e]
  refine isOpen_image_of_planeCharts hasPlaneCharts_plane hasPlaneCharts_sphere
    ((isClosed_blockFree hJK hinj).isOpen_compl.preimage hc)
    (continuous_planeToSphere.comp hc).continuousOn fun z _ w _ h => ?_
  have h' := injective_planeToSphere h
  simp only [Prod.mk.injEq] at h'
  exact Complex.ext h'.1 h'.2

end Canon.ShadowRow

end
