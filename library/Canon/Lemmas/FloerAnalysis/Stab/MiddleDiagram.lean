/-
The diagram in the middle of the two handleslides that move the point of a connected sum.
-/
import Canon.Lemmas.FloerAnalysis.Stab.MiddleCircle
import Canon.Lemmas.FloerAnalysis.Stab.MiddleSet
import Canon.Lemmas.FloerAnalysis.Stab.MoveData

/-!
# The middle diagram

On the model at the neck of a straightened upper circle the circle is replaced by the middle
circle, its band sum with the upper coordinate circle of the torus.  This gives a pointed diagram:
a component off the upper circles is one of the straightened diagram, joined to the halves of the
torus on its sides of the circle.

## Main definitions

* `FloerAnalysis.Stab.MoveData.straightened`: the diagram with the straightened upper circles.
* `FloerAnalysis.Stab.MoveData.shifted`: the model with the circle pushed to one side.
* `FloerAnalysis.Stab.MoveData.middleDiagram`: the middle diagram.

## Main results

* `FloerAnalysis.Stab.MoveData.oldMap_mem_middleUpper_iff`: its upper circles in the old piece.
-/

open Set Metric Topology Function Filter
open HeegaardFloer
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace FloerAnalysis.Stab.MoveData

variable {D : PointedDiagram} {z : Set D.Surface} (M : MoveData D z)

/-- The straightening keeps the lower circles. -/
theorem straighten_lower (k : Fin D.d) : M.straighten '' range (D.lower k) = range (D.lower k) :=
  (EqOn.image_eq fun x hx =>
    M.straighten_eq_self x (Or.inl (mem_iUnion.2 ⟨k, hx⟩))).trans (image_id _)

/-- The straightening keeps the basepoints. -/
theorem straighten_w (m : Fin D.k) : M.straighten (D.w m) = D.w m :=
  M.straighten_eq_self _ (Or.inr (Or.inr (Or.inl ⟨m, rfl⟩)))

/-- The diagram with the straightened upper circles. -/
def straightened : PointedDiagram :=
  pushDiagram D M.straighten M.straighten_lower M.straighten_w

/-- The upper circles of the straightened diagram, as one set. -/
def upperSet : Set D.Surface := ⋃ l, range (M.straighten ∘ D.upper l)

/-- The straightened circles are the other upper circles and the circle of the neck. -/
theorem mem_upperSet_iff {x : D.Surface} :
    x ∈ M.upperSet ↔
      (∃ l, l ≠ M.index ∧ x ∈ range (D.upper l)) ∨ x ∈ M.neck.band '' sphere 0 1 := by
  have hg : ∀ l, l ≠ M.index → range (M.straighten ∘ D.upper l) = range (D.upper l) := fun l hl =>
    (range_comp _ _).trans ((EqOn.image_eq fun y hy =>
      M.straighten_eq_self y (Or.inr (Or.inl ⟨l, hl, hy⟩))).trans (image_id _))
  rw [M.band_image, upperSet, mem_iUnion]
  constructor
  · rintro ⟨l, hx⟩
    rcases eq_or_ne l M.index with rfl | hl
    · exact Or.inr (range_comp _ _ ▸ hx)
    · exact Or.inl ⟨l, hl, hg l hl ▸ hx⟩
  · rintro (⟨l, hl, hx⟩ | hx)
    · exact ⟨l, (hg l hl).symm ▸ hx⟩
    · exact ⟨M.index, (range_comp _ _).symm ▸ hx⟩

/-- The points of the lower circles, the other upper circles, the basepoints and the further
points lie in the old piece. -/
theorem mem_oldMap_source :
    (∀ k t, D.lower k t ∈ (oldMap M.neck.coords).source) ∧
    (∀ l, l ≠ M.index → ∀ t, D.upper l t ∈ (oldMap M.neck.coords).source) ∧
    (∀ m, D.w m ∈ (oldMap M.neck.coords).source) ∧
    ∀ x ∈ z, x ∈ (oldMap M.neck.coords).source := by
  obtain ⟨ha, hb, hw, hzs⟩ := M.notMem_coords_source
  have key : ∀ x, x ∉ (M.neck.coords.coord 0).source → x ∈ (oldMap M.neck.coords).source :=
    fun x hx => by rw [oldMap_source]; exact notMem_small_disc _ hx
  exact ⟨fun k t => key _ (ha k t), fun l hl t => key _ (hb l hl t), fun m => key _ (hw m),
    fun x hx => key _ (hzs x hx)⟩

variable {c : ℝ} (hc : c = Real.exp (1 / 2) ∨ c = Real.exp (-(1 / 2)))

/-- The diffeomorphism pushing the circle to the parallel of radius `c`. -/
def shift : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface := (M.exists_shift hc).choose

/-- What the pushing diffeomorphism does. -/
theorem shift_spec : IsOrientationPreservingOn (M.shift hc) univ ∧
    (∀ k, M.shift hc '' range (D.lower k) = range (D.lower k)) ∧
    (∀ m, M.shift hc (D.w m) = D.w m) ∧ (∀ x ∈ z, M.shift hc x = x) ∧
    (∀ l, l ≠ M.index → ∀ t, M.shift hc (D.upper l t) = D.upper l t) ∧
    M.shift hc '' range (D.upper M.index) = M.neck.band '' sphere 0 c ∧
    (∀ t, M.shift hc (D.upper M.index t) ∉ (M.neck.coords.coord 0).source) ∧
    ∃ W ∈ annulus, W.arg = 0 ∧ Real.log c * Real.log ‖W‖ < 0 ∧
      M.straighten ((M.shift hc).symm (M.neck.chart.symm 0)) = M.neck.band W :=
  (M.exists_shift hc).choose_spec

/-- The diagram with the pushed upper circles. -/
def pushed : PointedDiagram :=
  pushDiagram D (M.shift hc) (M.shift_spec hc).2.1 (M.shift_spec hc).2.2.1

/-- The pushed circles and the basepoints avoid the disc of the connected sum. -/
theorem disjoint_pushed : Disjoint (M.neck.coords.coord 0).source
    (Manifold3.circleSet (M.pushed hc).lower ∪ Manifold3.circleSet (M.pushed hc).upper ∪
      range (M.pushed hc).w) := by
  obtain ⟨ha, hb, hw, -⟩ := M.notMem_coords_source
  obtain ⟨-, -, -, -, hother, -, hj, -⟩ := M.shift_spec hc
  refine Set.disjoint_right.2 ?_
  rintro x ((h | h) | ⟨m, rfl⟩)
  · obtain ⟨k, t, rfl⟩ := mem_iUnion.1 h
    exact ha k t
  · obtain ⟨l, t, rfl⟩ := mem_iUnion.1 h
    rcases eq_or_ne l M.index with rfl | hl
    · exact hj t
    · show M.shift hc (D.upper l t) ∉ _
      rw [hother l hl t]; exact hb l hl t
  · exact hw m

/-- **The model with the circle pushed to one side.** -/
def shifted : PointedDiagram :=
  modelDiagram (M.pushed hc) M.neck.coords M.neck.coords_target (M.disjoint_pushed hc)

/-- The upper circles of the middle diagram. -/
def middleUpper : Fin (D.d + 1) → Circle → ModelSurface M.neck.coords :=
  update (modelCircles D M.neck.coords D.upper torusUpper) M.index.castSucc M.neck.middleCircle

/-- The circle replaced is the middle circle. -/
theorem middleUpper_index : M.middleUpper M.index.castSucc = M.neck.middleCircle :=
  update_self _ _ _

/-- The other old circles are unchanged. -/
theorem middleUpper_castSucc {l : Fin D.d} (hl : l ≠ M.index) :
    M.middleUpper l.castSucc = oldMap M.neck.coords ∘ D.upper l := by
  rw [middleUpper, update_of_ne fun h => hl (Fin.castSucc_injective _ h), modelCircles,
    Fin.snoc_castSucc]

/-- The last circle is the one of the torus. -/
theorem middleUpper_last :
    M.middleUpper (Fin.last _) = newMap M.neck.coords ∘ torusUpper := by
  rw [middleUpper, update_of_ne (Fin.castSucc_lt_last M.index).ne', modelCircles, Fin.snoc_last]

/-- The circles other than the middle one are those of the pushed model. -/
theorem middleUpper_eq_shifted {i : Fin (D.d + 1)} (hi : i ≠ M.index.castSucc) :
    M.middleUpper i = (M.shifted hc).upper i := by
  induction i using Fin.lastCases with
  | last =>
    show M.middleUpper _ = modelCircles (M.pushed hc) M.neck.coords _ torusUpper (Fin.last _)
    rw [middleUpper_last]; unfold modelCircles; rw [Fin.snoc_last]; rfl
  | cast l =>
    have hl : l ≠ M.index := fun h => hi (congrArg Fin.castSucc h)
    show M.middleUpper _ =
      modelCircles (M.pushed hc) M.neck.coords (M.pushed hc).upper torusUpper l.castSucc
    rw [M.middleUpper_castSucc hl]
    refine Eq.trans ?_ (Fin.snoc_castSucc (α := fun _ => Circle → ModelSurface M.neck.coords)
      _ (fun i => oldMap M.neck.coords ∘ (M.pushed hc).upper i) l).symm
    exact funext fun t => congrArg _ ((M.shift_spec hc).2.2.2.2.1 l hl t).symm

/-- The points of the upper circles of the middle diagram. -/
theorem mem_middleUpper_iff {p : ModelSurface M.neck.coords} :
    p ∈ ⋃ i, range (M.middleUpper i) ↔
      (∃ l, l ≠ M.index ∧ p ∈ oldMap M.neck.coords '' range (D.upper l)) ∨
        p ∈ M.neck.middleSet ∨ p ∈ range (newMap M.neck.coords ∘ torusUpper) := by
  rw [mem_iUnion, Fin.exists_fin_succ', M.middleUpper_last, ← M.neck.range_middleCircle]
  constructor
  · rintro (⟨l, h⟩ | h)
    · rcases eq_or_ne l M.index with rfl | hl
      · exact Or.inr (Or.inl (M.middleUpper_index ▸ h))
      · rw [M.middleUpper_castSucc hl, range_comp] at h
        exact Or.inl ⟨l, hl, h⟩
    · exact Or.inr (Or.inr h)
  · rintro (⟨l, hl, h⟩ | h | h)
    · exact Or.inl ⟨l, by rw [M.middleUpper_castSucc hl, range_comp]; exact h⟩
    · exact Or.inl ⟨M.index, M.middleUpper_index ▸ h⟩
    · exact Or.inr h

/-- A point of the old piece avoids the coordinate circles of the torus. -/
theorem oldMap_notMem_torus {x : D.Surface} (hx : x ∈ (oldMap M.neck.coords).source) :
    oldMap M.neck.coords x ∉ range (newMap M.neck.coords ∘ torusUpper) ∧
      oldMap M.neck.coords x ∉ range (newMap M.neck.coords ∘ torusLower) := by
  refine ⟨?_, ?_⟩ <;> rw [range_comp (newMap M.neck.coords)]
  exacts [oldMap_notMem_newMap_image _ hx disjoint_torusCoord_source.2 M.neck.coords_target,
    oldMap_notMem_newMap_image _ hx disjoint_torusCoord_source.1 M.neck.coords_target]

/-- **The upper circles of the middle diagram in the old piece** are the straightened ones. -/
theorem oldMap_mem_middleUpper_iff {x : D.Surface} (hx : x ∈ (oldMap M.neck.coords).source) :
    oldMap M.neck.coords x ∈ ⋃ i, range (M.middleUpper i) ↔ x ∈ M.upperSet := by
  rw [M.mem_middleUpper_iff, M.mem_upperSet_iff, M.neck.oldMap_mem_middleSet_iff hx]
  constructor
  · rintro (⟨l, hl, _, ⟨t, rfl⟩, he⟩ | h | h)
    · exact Or.inl ⟨l, hl, t, (oldMap M.neck.coords).injOn (M.mem_oldMap_source.2.1 l hl t) hx he⟩
    · exact Or.inr h
    · exact absurd h (M.oldMap_notMem_torus hx).1
  · rintro (⟨l, hl, hxl⟩ | h)
    · exact Or.inl ⟨l, hl, mem_image_of_mem _ hxl⟩
    · exact Or.inr (Or.inl h)

/-- The halves of the torus avoid the upper circles of the middle diagram. -/
theorem torusHalf_notMem_middleUpper {s : ℝ} (hs : s = 1 ∨ s = -1) {A : Set ℂ}
    {p : ModelSurface M.neck.coords} (hp : p ∈ M.neck.torusHalf s A) :
    p ∉ ⋃ i, range (M.middleUpper i) := by
  obtain ⟨h1, h2, -, h4, -⟩ := M.neck.torusHalf_notMem hs hp
  rw [M.mem_middleUpper_iff]
  rintro (⟨l, hl, _, ⟨t, rfl⟩, he⟩ | h | h)
  · obtain ⟨W, hW, hWt⟩ := h4 _ (M.mem_oldMap_source.2.1 l hl t) he
    exact (M.band_avoid W hW.1).1 l hl ⟨t, hWt.symm⟩
  · exact h1 h
  · exact h2 h

/-- The half bands lie off the straightened upper circles. -/
theorem bandHalf_subset (s : ℝ) : M.neck.bandHalf s ⊆ M.upperSetᶜ := by
  rintro _ ⟨W, ⟨hW, hlog⟩, rfl⟩ h
  rcases M.mem_upperSet_iff.1 h with ⟨l, hl, hl'⟩ | ⟨V, hV, he⟩
  · exact (M.band_avoid W hW).1 l hl hl'
  · rw [mem_sphere_zero_iff_norm] at hV
    rw [← M.neck.injOn_band (mem_annulus_of_norm_eq_one hV) hW he, hV, Real.log_one,
      mul_zero] at hlog
    exact lt_irrefl _ hlog

/-- The middle circle crosses the lower circles. -/
theorem transverse_middle (i : Fin D.d) (s t : Circle)
    (h : oldMap M.neck.coords (D.lower i s) = M.neck.middleCircle t) :
    (conj (velocity (oldMap M.neck.coords ∘ D.lower i) s) *
      velocity M.neck.middleCircle t).im ≠ 0 := by
  have hsrc := M.mem_oldMap_source.1
  have hmid : ∀ y ∈ (oldMap M.neck.coords).source, ∀ t',
      M.neck.middleCircle t' = oldMap M.neck.coords y →
        y ∈ range (M.straighten ∘ D.upper M.index) := fun y hy t' he => by
    rw [range_comp, ← M.band_image, ← M.neck.oldMap_mem_middleSet_iff hy, ← he,
      ← M.neck.range_middleCircle]
    exact mem_range_self t'
  obtain ⟨u, hu⟩ := hmid _ (hsrc i s) t h.symm
  have hF := M.straightened.isCurveFamily_upper
  have := SmoothEmbedding.isManifold_real (ModelSurface M.neck.coords)
  obtain ⟨hL, hLv⟩ := SmoothEmbedding.contMDiff_and_deriv_ne_zero_of_isSmoothEmbedding_comp
    (ι := (id : ModelSurface M.neck.coords → ModelSurface M.neck.coords))
    Topology.IsEmbedding.id contMDiff_id (fun x => by rw [mfderiv_id]; exact Function.injective_id)
    (α := M.neck.middleCircle) (fun _ => rfl) M.neck.isSmoothEmbedding_middleCircle
  have hcsm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1
      fun θ : ℝ => (M.straighten ∘ D.upper M.index) (Circle.exp θ) := hF.contMDiff M.index
  have hcv : ∀ s, velocity (M.straighten ∘ D.upper M.index) s ≠ 0 := hF.velocity_ne_zero M.index
  have hmem : (M.straighten ∘ D.upper M.index) u ∈ (oldMap M.neck.coords).source :=
    hu ▸ hsrc i s
  obtain ⟨r, hr⟩ := exists_velocity_eq_of_piece (Y := D.Surface) (oldMap M.neck.coords)
    (L := M.neck.middleCircle)
    (hL.of_le (WithTop.coe_le_coe.2 le_top)) (c := M.straighten ∘ D.upper M.index)
    hcsm (hF.injective M.index) hcv
    (oldMap M.neck.coords).open_source subset_rfl (s := u) (t := t) hmem
    (h.symm.trans (congrArg _ hu.symm)) (chartAt_oldMap _ hmem) fun t' y hy he => hmid y hy t' he
  have hr0 : r ≠ 0 := fun h0 => hLv t (by
    show velocity M.neck.middleCircle t = 0
    rw [hr, h0, Complex.ofReal_zero, zero_mul])
  rw [velocity_oldMap_comp _ (hsrc i), hr, mul_left_comm, Complex.im_ofReal_mul]
  exact mul_ne_zero hr0 (transverse_push D M.straighten M.straighten_lower i M.index s u hu.symm)

/-- The middle circle crosses the lower coordinate circle of the torus. -/
theorem transverse_middle_torus (s t : Circle)
    (h : newMap M.neck.coords (torusLower s) = M.neck.middleCircle t) :
    (conj (velocity (newMap M.neck.coords ∘ torusLower) s) *
      velocity M.neck.middleCircle t).im ≠ 0 := by
  set N := M.neck
  set O : Set AngleTorus :=
    (newMap N.coords).source \ (chartAt ℂ torusCenter).symm '' closedBall 0 3
  have hO : IsOpen O := (newMap N.coords).open_source.sdiff
    (((isCompact_closedBall (0 : ℂ) 3).image_of_continuousOn
      ((chartAt ℂ torusCenter).continuousOn_symm.mono closedBall_three_subset_target)).isClosed)
  have hsO : torusLower s ∈ O := by
    refine ⟨?_, (mk_notMem_disc s).1⟩
    rw [newMap_source _ N.coords_target]
    exact notMem_small_disc torusCoordinates (mk_notMem_torusCoord_source s).1
  have hmid : ∀ t', ∀ y ∈ O, N.middleCircle t' = newMap N.coords y →
      y ∈ range fun u => AngleTorus.mk (Circle.exp Real.pi) u := fun t' y hy he => by
    obtain ⟨u, hu⟩ := N.newMap_mem_middleSet hy.1 hy.2
      (by rw [← he, ← N.range_middleCircle]; exact mem_range_self t')
    exact ⟨u, hu.symm⟩
  obtain ⟨u, hu⟩ := hmid t _ hsO h.symm
  change AngleTorus.mk (Circle.exp Real.pi) u = torusLower s at hu
  have := SmoothEmbedding.isManifold_real (ModelSurface N.coords)
  obtain ⟨hL, hLv⟩ := SmoothEmbedding.contMDiff_and_deriv_ne_zero_of_isSmoothEmbedding_comp
    (ι := (id : ModelSurface N.coords → ModelSurface N.coords))
    Topology.IsEmbedding.id contMDiff_id (fun x => by rw [mfderiv_id]; exact Function.injective_id)
    (α := N.middleCircle) (fun _ => rfl) N.isSmoothEmbedding_middleCircle
  have hv : ∀ u, velocity (fun u => AngleTorus.mk (Circle.exp Real.pi) u) u = Complex.I :=
    fun u => AngleTorus.deriv_chartAt_snd _ u
  obtain ⟨r, hr⟩ := exists_velocity_eq_of_piece (newMap N.coords) (L := N.middleCircle)
    (hL.of_le (WithTop.coe_le_coe.2 le_top))
    (c := fun u => AngleTorus.mk (Circle.exp Real.pi) u)
    ((AngleTorus.contMDiff_snd _).of_le (WithTop.coe_le_coe.2 le_top))
    (fun a b hab => congrArg Prod.snd hab) (fun u => by rw [hv]; exact Complex.I_ne_zero)
    hO sdiff_subset (s := u) (t := t) (show AngleTorus.mk _ u ∈ O from hu ▸ hsO)
    (h.symm.trans (congrArg _ hu.symm))
    (by simp only [hu]; exact chartAt_newMap _ N.coords_target (mk_notMem_torusCoord_source s).1)
    hmid
  have hr0 : r ≠ 0 := fun h0 => hLv t (by
    show velocity N.middleCircle t = 0
    rw [hr, h0, Complex.ofReal_zero, zero_mul])
  rw [velocity_newMap_comp _ N.coords_target (a := torusLower)
    (fun t => (mk_notMem_torusCoord_source t).1), hr, hv,
    show velocity torusLower s = 1 from AngleTorus.deriv_chartAt_fst 1 s]
  simpa using hr0

/-- The middle circle is disjoint from the other upper circles. -/
theorem disjoint_middleUpper : Pairwise fun i j =>
    Disjoint (range (M.middleUpper i)) (range (M.middleUpper j)) := by
  have hmain : ∀ i, i ≠ M.index.castSucc →
      Disjoint (range (M.middleUpper i)) (range (M.middleUpper M.index.castSucc)) := by
    intro i hi
    rw [M.middleUpper_index, M.neck.range_middleCircle, Set.disjoint_left]
    rintro _ ⟨t, rfl⟩ hmid
    induction i using Fin.lastCases with
    | last =>
      rw [M.middleUpper_last, comp_apply] at hmid
      have hy : torusUpper t ∈ (newMap M.neck.coords).source := by
        rw [newMap_source _ M.neck.coords_target]
        exact notMem_small_disc torusCoordinates (mk_notMem_torusCoord_source t).2
      obtain ⟨u, hu⟩ := M.neck.newMap_mem_middleSet hy (mk_notMem_disc t).2 hmid
      obtain ⟨k, hk⟩ := Circle.exp_eq_one.1 (congrArg Prod.fst hu).symm
      have k1 : (0 : ℝ) < k := by nlinarith [Real.pi_pos]
      have k2 : (k : ℝ) < 1 := by nlinarith [Real.pi_pos]
      have k1' : (0 : ℤ) < k := by exact_mod_cast k1
      have k2' : k < 1 := by exact_mod_cast k2
      omega
    | cast l =>
      have hl : l ≠ M.index := fun h => hi (congrArg Fin.castSucc h)
      rw [M.middleUpper_castSucc hl, comp_apply,
        M.neck.oldMap_mem_middleSet_iff (M.mem_oldMap_source.2.1 l hl t)] at hmid
      obtain ⟨W, hW, he⟩ := hmid
      exact (M.band_avoid W (mem_annulus_of_norm_eq_one (mem_sphere_zero_iff_norm.1 hW))).1 l hl
        ⟨t, he.symm⟩
  intro i j hij
  rcases eq_or_ne i M.index.castSucc with rfl | hi
  · exact (hmain j hij.symm).symm
  · rcases eq_or_ne j M.index.castSucc with rfl | hj
    · exact hmain i hi
    · have hc : Real.exp (-(1 / 2)) = Real.exp (1 / 2) ∨
          Real.exp (-(1 / 2)) = Real.exp (-(1 / 2)) := Or.inr rfl
      show Disjoint (range (M.middleUpper i)) (range (M.middleUpper j))
      rw [M.middleUpper_eq_shifted hc hi, M.middleUpper_eq_shifted hc hj]
      exact (M.shifted hc).upper_disjoint hij

/-- **Components off the upper circles of the middle diagram.**  Each holds one basepoint. -/
theorem existsUnique_mem_middle_component {p : ModelSurface M.neck.coords}
    (hp : p ∉ ⋃ i, range (M.middleUpper i)) :
    ∃! m, oldMap M.neck.coords (D.w m) ∈
      connectedComponentIn (⋃ i, range (M.middleUpper i))ᶜ p := by
  classical
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  set e := oldMap M.neck.coords
  set U : Set (ModelSurface M.neck.coords) := (⋃ i, range (M.middleUpper i))ᶜ
  have hone : ∀ x ∉ M.upperSet, ∃! m, D.w m ∈ connectedComponentIn M.upperSetᶜ x :=
    M.straightened.upper_component
  have hAo : IsOpen M.upperSetᶜ :=
    (isClosed_iUnion_of_finite fun l => (M.straightened.isClosed_circles l).2).isOpen_compl
  have hmemU : ∀ x ∈ e.source, e x ∈ U ↔ x ∉ M.upperSet := fun x hx =>
    not_congr (M.oldMap_mem_middleUpper_iff hx)
  set C : ℝ → Set D.Surface :=
    fun s => connectedComponentIn M.upperSetᶜ (M.neck.sidePoint s) with hC
  have hCband : ∀ s : ℝ, s = 1 ∨ s = -1 → M.neck.bandHalf s ⊆ C s := fun s hs =>
    (M.neck.isPreconnected_bandHalf s).subset_connectedComponentIn (M.neck.sidePoint_spec hs).2.1
      (M.bandHalf_subset s)
  -- the component of the straightened diagram under a point of `U`
  set G : ModelSurface M.neck.coords → Set D.Surface := fun q =>
    if q ∈ e.target then connectedComponentIn M.upperSetᶜ (e.symm q)
    else if q ∈ M.neck.torusHalf 1 univ then C 1 else C (-1) with hG
  have hGhalf : ∀ s : ℝ, s = 1 ∨ s = -1 → ∀ q ∈ M.neck.torusHalf s univ, G q = C s := by
    intro s hs q hq
    obtain ⟨-, -, -, h4, h5⟩ := M.neck.torusHalf_notMem hs hq
    by_cases ho : q ∈ e.target
    · simp only [hG, if_pos ho]
      exact (connectedComponentIn_eq
        (hCband s hs (h4 _ (e.map_target ho) (e.right_inv ho)))).symm
    · simp only [hG, if_neg ho]
      split_ifs with h1
      · rw [h5 1 univ h1 (Or.inl rfl)]
      · rcases hs with rfl | rfl
        exacts [absurd hq h1, rfl]
  have hcover : ∀ q ∈ U, q ∉ e.target →
      ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ q ∈ M.neck.torusHalf s univ := by
    intro q hq ho
    obtain ⟨s, hs, h, -⟩ := M.neck.exists_torusHalf ((mem_oldMap_target_or _ q).resolve_left ho)
      (fun h => hq (M.mem_middleUpper_iff.2 (Or.inr (Or.inl h))))
      fun h => hq (M.mem_middleUpper_iff.2 (Or.inr (Or.inr h)))
    exact ⟨s, hs, h⟩
  have hloc : ∀ q ∈ U, ∀ᶠ q' in 𝓝 q, G q' = G q := by
    intro q hq
    by_cases ho : q ∈ e.target
    · have hxA : e.symm q ∈ M.upperSetᶜ :=
        (hmemU _ (e.map_target ho)).1 (by rwa [e.right_inv ho])
      filter_upwards [e.open_target.mem_nhds ho,
        (e.continuousAt_symm ho).preimage_mem_nhds
          (hAo.connectedComponentIn.mem_nhds (mem_connectedComponentIn hxA))] with q' hq' hmem
      simp only [hG, if_pos hq', if_pos ho]
      exact (connectedComponentIn_eq hmem).symm
    · obtain ⟨s, hs, hqs⟩ := hcover q hq ho
      filter_upwards [(M.neck.isOpen_torusHalf hs (Or.inl rfl)).1.mem_nhds hqs] with q' hq'
      rw [hGhalf s hs q hqs, hGhalf s hs q' hq']
  have hUo : IsOpen U := by
    refine (isClosed_iUnion_of_finite fun i => ?_).isOpen_compl
    rcases eq_or_ne i M.index.castSucc with rfl | hi
    · rw [M.middleUpper_index]
      exact (isCompact_range
        M.neck.isSmoothEmbedding_middleCircle.contMDiff.continuous).isClosed
    · have hc : Real.exp (-(1 / 2)) = Real.exp (1 / 2) ∨
          Real.exp (-(1 / 2)) = Real.exp (-(1 / 2)) := Or.inr rfl
      rw [M.middleUpper_eq_shifted hc hi]
      exact ((M.shifted hc).isClosed_circles i).2
  have hsame : connectedComponentIn U p ⊆ {q | G q = G p} := by
    have hop : ∀ P : Set D.Surface → Prop, IsOpen {q | q ∈ U ∧ P (G q)} := fun P => by
      refine isOpen_iff_mem_nhds.2 fun q hq => ?_
      filter_upwards [hUo.mem_nhds hq.1, hloc q hq.1] with q' hq' he
      exact ⟨hq', he ▸ hq.2⟩
    have h := (isPreconnected_connectedComponentIn (x := p) (F := U)).subset_left_of_subset_union
      (hop (· = G p)) (hop (· ≠ G p))
      (Set.disjoint_left.2 fun q h1 h2 => h2.2 h1.2)
      (fun q hq => by
        by_cases h : G q = G p
        exacts [Or.inl ⟨connectedComponentIn_subset _ _ hq, h⟩,
          Or.inr ⟨connectedComponentIn_subset _ _ hq, h⟩])
      ⟨p, mem_connectedComponentIn hp, hp, rfl⟩
    exact h.trans fun q hq => hq.2
  -- a component without the disc is connected
  have hold : ∀ x₀ ∉ M.upperSet, IsPreconnected (e '' (connectedComponentIn M.upperSetᶜ x₀ ∩
      e.source)) ∧ e '' (connectedComponentIn M.upperSetᶜ x₀ ∩ e.source) ⊆ U := by
    intro x₀ hx₀
    refine ⟨(M.neck.isPreconnected_inter_oldMap_source hAo.connectedComponentIn
      isPreconnected_connectedComponentIn ?_ ?_).image _ (e.continuousOn.mono inter_subset_right),
      ?_⟩
    · exact Set.disjoint_left.2 fun x hx hx' =>
        connectedComponentIn_subset _ _ hx (M.mem_upperSet_iff.2 (Or.inr hx'))
    · rintro s - ⟨x, hxC, hxb⟩
      rw [connectedComponentIn_eq hxC]
      exact (M.neck.isPreconnected_bandHalf s).subset_connectedComponentIn hxb (M.bandHalf_subset s)
    · rintro _ ⟨x, ⟨hx, hxs⟩, rfl⟩
      exact (hmemU x hxs).2 (connectedComponentIn_subset _ _ hx)
  obtain ⟨x₀, hx₀, hGx, hreach⟩ : ∃ x₀, x₀ ∉ M.upperSet ∧
      G p = connectedComponentIn M.upperSetᶜ x₀ ∧
      ∀ x ∈ G p, x ∈ e.source → e x ∈ connectedComponentIn U p := by
    by_cases ho : p ∈ e.target
    · have hxA : e.symm p ∉ M.upperSet :=
        (hmemU _ (e.map_target ho)).1 (by rwa [e.right_inv ho])
      have hGp : G p = connectedComponentIn M.upperSetᶜ (e.symm p) := by simp only [hG, if_pos ho]
      refine ⟨_, hxA, hGp, fun x hx hxs => ?_⟩
      obtain ⟨hPc, hPU⟩ := hold _ hxA
      exact hPc.subset_connectedComponentIn
        ⟨_, ⟨mem_connectedComponentIn hxA, e.map_target ho⟩, e.right_inv ho⟩ hPU
        (mem_image_of_mem e ⟨hGp ▸ hx, hxs⟩)
    · obtain ⟨s, hs, hps⟩ := hcover p hp ho
      obtain ⟨hsp, hspb, hspt⟩ := M.neck.sidePoint_spec hs
      have hspA : M.neck.sidePoint s ∉ M.upperSet := M.bandHalf_subset s hspb
      refine ⟨_, hspA, hGhalf s hs p hps, fun x hx hxs => ?_⟩
      obtain ⟨hPc, hPU⟩ := hold _ hspA
      have hQU : M.neck.torusHalf s univ ⊆ U := fun q hq => M.torusHalf_notMem_middleUpper hs hq
      have hcommon : e (M.neck.sidePoint s) ∈ M.neck.torusHalf s univ :=
        image_mono (inter_subset_inter_left _
          (inter_subset_inter_right _ (subset_univ _))) hspt
      exact (IsPreconnected.union (e (M.neck.sidePoint s)) hcommon
        (mem_image_of_mem e (show M.neck.sidePoint s ∈ connectedComponentIn M.upperSetᶜ
          (M.neck.sidePoint s) ∩ e.source from ⟨mem_connectedComponentIn hspA, hsp⟩))
        (M.neck.isOpen_torusHalf hs (Or.inl rfl)).2 hPc).subset_connectedComponentIn (Or.inl hps)
        (union_subset hQU hPU)
        (Or.inr (mem_image_of_mem e
          ⟨show x ∈ C s by rw [← hGhalf s hs p hps]; exact hx, hxs⟩))
  obtain ⟨m, hm, huniq⟩ := hone x₀ hx₀
  have hws := M.mem_oldMap_source.2.2.1
  refine ⟨m, hreach _ (hGx ▸ hm) (hws m), fun m' hm' => huniq m' ?_⟩
  have hG' : G (e (D.w m')) = connectedComponentIn M.upperSetᶜ x₀ := (hsame hm').trans hGx
  simp only [hG, if_pos (e.map_source (hws m')), e.left_inv (hws m')] at hG'
  rw [← hG']
  exact mem_connectedComponentIn
    ((hmemU _ (hws m')).1 (connectedComponentIn_subset _ _ hm'))

/-- **The middle diagram.** -/
def middleDiagram : PointedDiagram where
  genus := D.genus + 1
  k := D.k
  d := D.d + 1
  d_add_one := by have := D.d_add_one; omega
  d_pos := Nat.succ_pos _
  Surface := ModelSurface M.neck.coords
  topology := inferInstance
  chartedSpace := inferInstance
  riemannSurface := inferInstance
  nonemptySurface := inferInstance
  isOfType := isOfType_modelSurface _ D.isOfType
  lower := modelCircles D M.neck.coords D.lower torusLower
  upper := M.middleUpper
  w := oldMap M.neck.coords ∘ D.w
  lower_isSmoothEmbedding := (M.shifted (Or.inr rfl)).lower_isSmoothEmbedding
  upper_isSmoothEmbedding i := by
    rcases eq_or_ne i M.index.castSucc with rfl | hi
    · rw [M.middleUpper_index]; exact M.neck.isSmoothEmbedding_middleCircle
    · rw [M.middleUpper_eq_shifted (Or.inr rfl) hi]
      exact (M.shifted (Or.inr rfl)).upper_isSmoothEmbedding i
  lower_disjoint := (M.shifted (Or.inr rfl)).lower_disjoint
  upper_disjoint := M.disjoint_middleUpper
  transverse i j s t h := by
    rcases eq_or_ne j M.index.castSucc with rfl | hj
    · rw [M.middleUpper_index] at h ⊢
      induction i using Fin.lastCases with
      | last =>
        simp only [modelCircles, Fin.snoc_last, comp_apply] at h ⊢
        exact M.transverse_middle_torus s t h
      | cast i =>
        simp only [modelCircles, Fin.snoc_castSucc, comp_apply] at h ⊢
        exact M.transverse_middle i s t h
    · rw [M.middleUpper_eq_shifted (Or.inr rfl) hj] at h ⊢
      exact (M.shifted (Or.inr rfl)).transverse i j s t h
  w_injective := (M.shifted (Or.inr rfl)).w_injective
  w_notMem m := by
    rintro (h | h)
    · exact (M.shifted (Or.inr rfl)).w_notMem m (Or.inl h)
    · rw [comp_apply, M.oldMap_mem_middleUpper_iff (M.mem_oldMap_source.2.2.1 m)] at h
      exact M.straightened.w_notMem m (Or.inr h)
  lower_component := (M.shifted (Or.inr rfl)).lower_component
  upper_component p hp := M.existsUnique_mem_middle_component hp

end FloerAnalysis.Stab.MoveData

end
