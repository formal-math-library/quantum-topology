import Canon.CobordismGeneral.Sites.Proofs.ConvexExtension
import Canon.CobordismProgram.Wall.Proofs.Planar.CombinedHeights
import Canon.CobordismProgram.Wall.Proofs.Planar.RegularHeights

/-!
# Combining families of heights

Two regular families of heights over finitely many simplices with the centres of their intervals
in common and positive on the same parts of the levels are joined: both are joined to their
restrictions to intervals of one small radius about the centres, and those to each other by
convex combinations of the heights.

## Main results

* `CobordismProgram.Walls.Planar.IsSheetHeight.combined`: a convex combination of heights.
* `CobordismProgram.Walls.Planar.HeightFamily.eqvGen_joined_of_mid_eq`: families with common
  centres and positive level sets.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Filter Canon Canon.Bordism Topology

noncomputable section

namespace CobordismProgram.Walls.Planar

variable {q : (Fin 2 → SimplexCategory)ᵒᵖ}

section Combined

variable {l : ℕ} {I J K : IntervalGrid (fun i ↦ (q.unop i).len) l}
  {F G : (Fin 2 → ℝ) × TopologicalSimplex l → ℝ}

/-- The slopes of a combination with a weight depending on the parameter. -/
theorem timeSlope_combined {U V : Set ((Fin 2 → ℝ) × TopologicalSimplex l)}
    (hF : IsSmoothAlongFibres F U) (hG : IsSmoothAlongFibres G V)
    (u : TopologicalSimplex l → ℝ) (i : Fin 2) {z : (Fin 2 → ℝ) × TopologicalSimplex l}
    (hU : z ∈ U) (hV : z ∈ V) :
    timeSlope i (fun w ↦ combinedValue F G (w, u w.2)) z =
      (1 - u z.2) * timeSlope i F z + u z.2 * timeSlope i G z := by
  have hd : HasFDerivAt (fun t ↦ (1 - u z.2) * F (t, z.2) + u z.2 * G (t, z.2)) _ z.1 :=
    ((hF.hasFDerivAt hU).const_mul (1 - u z.2)).add ((hG.hasFDerivAt hV).const_mul (u z.2))
  rw [timeSlope, fibreDeriv, hd.fderiv]
  simp [timeSlope]

/-- **A combination of heights rising everywhere is a height** on intervals where it avoids the
cuts of the first time and its zeros on those of the last time move along them. -/
theorem IsSheetHeight.combined (h : IsSheetHeight I F) (h' : IsSheetHeight J G)
    (hF : ∀ z ∈ I.box, 0 < timeSlope 1 F z) (hG : ∀ z ∈ J.box, 0 < timeSlope 1 G z)
    (u : C(TopologicalSimplex l, unitInterval)) (hI : K.box ⊆ I.box) (hJ : K.box ⊆ J.box)
    (h₀ : ∀ z ∈ K.box, ∀ i, z.1 0 ∈ Icc ((K 0).lo i z.2) ((K 0).hi i z.2) →
      (1 - (u z.2 : ℝ)) * F z + u z.2 * G z ≠ 0)
    (h₁ : ∀ z ∈ K.box, ∀ j, z.1 1 ∈ Icc ((K 1).lo j z.2) ((K 1).hi j z.2) →
      (1 - (u z.2 : ℝ)) * F z + u z.2 * G z = 0 →
        (1 - (u z.2 : ℝ)) * timeSlope 0 F z + u z.2 * timeSlope 0 G z ≠ 0) :
    IsSheetHeight K fun w ↦ combinedValue F G (w, (u w.2 : ℝ)) where
  smooth := (CobordismGeneral.Sites.isSmoothAlongFibres_smul_param (h.smooth.mono hI)
      (c := fun s ↦ 1 - (u s : ℝ)) (by fun_prop)).add
    (CobordismGeneral.Sites.isSmoothAlongFibres_smul_param (h'.smooth.mono hJ)
      (c := fun s ↦ (u s : ℝ)) (by fun_prop))
  rises z hz _ := by
    rw [timeSlope_combined h.smooth h'.smooth (fun s ↦ (u s : ℝ)) 1 (hI hz) (hJ hz)]
    obtain ⟨hu, hu'⟩ := (u z.2).2
    rcases hu.eq_or_lt with e | e
    · simp [← e, hF z (hI hz)]
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hu') (hF z (hI hz)).le)
        (mul_pos e (hG z (hJ hz)))
  cut₀ := h₀
  cut₁ z hz j hj hz' := by
    rw [timeSlope_combined h.smooth h'.smooth (fun s ↦ (u s : ℝ)) 0 (hI hz) (hJ hz)]
    exact h₁ z hz j hj hz'

/-- A combination of bounded functions is bounded. -/
theorem isBounded_image_combined {A : Set ((Fin 2 → ℝ) × TopologicalSimplex l)}
    (u : C(TopologicalSimplex l, unitInterval)) (hF : Bornology.IsBounded (F '' A))
    (hG : Bornology.IsBounded (G '' A)) :
    Bornology.IsBounded ((fun w ↦ combinedValue F G (w, (u w.2 : ℝ))) '' A) := by
  obtain ⟨r, hr⟩ := isBounded_iff_forall_norm_le.1 (hF.union hG)
  refine isBounded_iff_forall_norm_le.2 ⟨r, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  exact mem_closedBall_zero_iff.1 (convex_closedBall (0 : ℝ) r
    (mem_closedBall_zero_iff.2 (hr _ (Or.inl (mem_image_of_mem F hw))))
    (mem_closedBall_zero_iff.2 (hr _ (Or.inr (mem_image_of_mem G hw))))
    (sub_nonneg.2 (u w.2).2.2) (u w.2).2.1 (sub_add_cancel _ _))

end Combined

/-- The slopes of a height pulled back along a map of simplices. -/
theorem timeSlope_pull {a b : SimplexCategory} (X : BoundedHeight q b) (f : a ⟶ b) (i : Fin 2)
    (z : (Fin 2 → ℝ) × TopologicalSimplex a.len) :
    timeSlope i (X.pull f).height z = timeSlope i X.height (z.1, TopologicalSimplex.map f z.2) :=
  rfl

/-- A radius within the intervals about their centres. -/
def BoundedHeight.HasRoom {a : SimplexCategory} (X : BoundedHeight q a) (r : ℝ) : Prop :=
  ∀ i j s, (X.grid i).lo j s ≤ (X.grid i).mid j s - r ∧
    (X.grid i).mid j s + r ≤ (X.grid i).hi j s

/-- All small radii are within the intervals. -/
theorem BoundedHeight.eventually_hasRoom {a : SimplexCategory} (X : BoundedHeight q a) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), X.HasRoom r := by
  refine eventually_all.2 fun i ↦ eventually_all.2 fun j ↦ ?_
  obtain ⟨s₀, -, hs₀⟩ := isCompact_univ.exists_isMinOn
    (univ_nonempty (α := TopologicalSimplex a.len))
    ((((X.grid i).continuous_hi j).sub ((X.grid i).continuous_lo j)).continuousOn)
  filter_upwards [Ioo_mem_nhdsGT (div_pos (sub_pos.2 ((X.grid i).lo_lt_hi j s₀)) two_pos)]
    with r hr s
  have := hs₀ (mem_univ s)
  simp only [mem_ofPred_eq, Pi.sub_apply] at this
  simp only [IntervalFamily.mid]
  constructor <;> linarith [hr.2]

namespace HeightFamily

variable {S : SSet.{0}} (D E : HeightFamily q S)

/-- The centres of a simplex are those of the simplex it is taken from. -/
theorem mid_map {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (z : S.obj L) (i : Fin 2)
    (j : Fin ((q.unop i).len + 1)) (s : TopologicalSimplex L'.unop.len) :
    ((D.value (S.map f z)).grid i).mid j s =
      ((D.value z).grid i).mid j (TopologicalSimplex.map f.unop s) :=
  (D.same_map f z).mid_eq i j s

/-- Places in the box over a simplex. -/
theorem mem_box_map {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (z : S.obj L) {x : Fin 2 → ℝ}
    {s : TopologicalSimplex L'.unop.len} :
    (x, s) ∈ (D.value (S.map f z)).grid.box ↔
      (x, TopologicalSimplex.map f.unop s) ∈ (D.value z).grid.box := by
  rw [← (D.same_map f z).grid_eq]
  rfl

/-- Heights over a simplex. -/
theorem height_map {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (z : S.obj L) {x : Fin 2 → ℝ}
    {s : TopologicalSimplex L'.unop.len} (hx : (x, s) ∈ (D.value (S.map f z)).grid.box) :
    (D.value (S.map f z)).height (x, s) =
      (D.value z).height (x, TopologicalSimplex.map f.unop s) :=
  ((D.same_map f z).eqOn ((D.same_map f z).grid_eq ▸ hx)).symm

/-- Slopes over a simplex. -/
theorem timeSlope_map {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (z : S.obj L) (i : Fin 2)
    {x : Fin 2 → ℝ} {s : TopologicalSimplex L'.unop.len}
    (hx : (x, s) ∈ (D.value (S.map f z)).grid.box) :
    timeSlope i (D.value (S.map f z)).height (x, s) =
      timeSlope i (D.value z).height (x, TopologicalSimplex.map f.unop s) :=
  (timeSlope_congr ((D.value z).pull f.unop).grid.isOpen_box (D.same_map f z).eqOn i
    ((D.same_map f z).grid_eq ▸ hx)).symm.trans (timeSlope_pull _ _ i _)

/-- The intervals of one radius about the centres of a simplex. -/
def centres {r : ℝ} (hr : 0 < r) {L : SimplexCategoryᵒᵖ} (z : S.obj L) :
    IntervalGrid (fun i ↦ (q.unop i).len) L.unop.len :=
  centredGrid (fun i j ↦ ((D.value z).grid i).mid j)
    (fun i j ↦ ((D.value z).grid i).continuous_mid j)
    (fun i s ↦ ((D.value z).grid i).monotone_mid s) hr

/-- The intervals about the centres are natural. -/
theorem centres_map {r : ℝ} (hr : 0 < r) {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (z : S.obj L) :
    (D.centres hr z).reindex (fun _ ↦ OrderHom.id) f.unop = D.centres hr (S.map f z) := by
  funext i
  ext j s <;> simp [centres, centredGrid, IntervalGrid.reindex, IntervalFamily.reindex, mid_map]

/-- Places in the intervals about the centres. -/
theorem mem_centres {r : ℝ} (hr : 0 < r) {L : SimplexCategoryᵒᵖ} (z : S.obj L) {x : Fin 2 → ℝ}
    {s : TopologicalSimplex L.unop.len} (hx : (x, s) ∈ (D.centres hr z).box) (i : Fin 2) :
    x i ∈ Icc (((D.value z).grid i).mid 0 s - r) (((D.value z).grid i).mid (Fin.last _) s + r) :=
  Ioo_subset_Icc_self (hx i)

/-- The intervals about the centres are in the box if there is room. -/
theorem centres_box_subset {r : ℝ} (hr : 0 < r) {L : SimplexCategoryᵒᵖ} {z : S.obj L}
    (h : (D.value z).HasRoom r) : (D.centres hr z).box ⊆ (D.value z).grid.box := fun w hw i ↦
  ⟨(h i 0 w.2).1.trans_lt (hw i).1, (hw i).2.trans_le (h i _ w.2).2⟩

/-- The family restricted to intervals of one radius about the centres. -/
def centred {r : ℝ} (hr : 0 < r)
    (h : ∀ (L : SimplexCategoryᵒᵖ) (z : S.obj L), (D.value z).HasRoom r) : HeightFamily q S where
  value {L} z :=
    { grid := D.centres hr z
      height := (D.value z).height
      isSheetHeight := (D.value z).isSheetHeight.mono (fun i j s ↦ (h L z i j s).1)
        fun i j s ↦ (h L z i j s).2
      isBounded := (D.value z).isBounded.subset (image_mono (D.centres_box_subset hr (h L z))) }
  same_map {L _} f z := ⟨D.centres_map hr f z, fun _ hw ↦ (D.same_map f z).eqOn fun i ↦
    D.centres_box_subset hr (h L z) ((D.centres hr z).mapsTo_box_reindex _ f.unop hw) i⟩

/-- The combination of two families over a simplex of the cylinder. -/
def interpolated {L : SimplexCategoryᵒᵖ} (x : (S ⊗ Δ[1] : SSet.{0}).obj L)
    (w : (Fin 2 → ℝ) × TopologicalSimplex L.unop.len) : ℝ :=
  combinedValue (D.value x.1).height (E.value x.1).height (w, (edgeParam x.2 w.2 : ℝ))

/-- The combinations are natural. -/
theorem interpolated_map {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L')
    (x : (S ⊗ Δ[1] : SSet.{0}).obj L) {w : Fin 2 → ℝ} {t : TopologicalSimplex L'.unop.len}
    (hD : (w, TopologicalSimplex.map f.unop t) ∈ (D.value x.1).grid.box)
    (hE : (w, TopologicalSimplex.map f.unop t) ∈ (E.value x.1).grid.box) :
    D.interpolated E ((S ⊗ Δ[1] : SSet.{0}).map f x) (w, t) =
      D.interpolated E x (w, TopologicalSimplex.map f.unop t) := by
  change combinedValue (D.value (S.map f x.1)).height (E.value (S.map f x.1)).height
    ((w, t), (edgeParam ((Δ[1] : SSet.{0}).map f x.2) t : ℝ)) = _
  simp only [interpolated, combinedValue, edgeParam_map, ContinuousMap.comp_apply]
  rw [D.height_map f x.1 ((D.mem_box_map f x.1).2 hD),
    E.height_map f x.1 ((E.mem_box_map f x.1).2 hE)]

variable {D E} (hD : D.IsRegular) (hE : E.IsRegular)
  (hmid : ∀ {L : SimplexCategoryᵒᵖ} (z : S.obj L) (i : Fin 2) (j : Fin ((q.unop i).len + 1))
    (s : TopologicalSimplex L.unop.len),
      ((E.value z).grid i).mid j s = ((D.value z).grid i).mid j s)
  (hpos : ∀ {L : SimplexCategoryᵒᵖ} (z : S.obj L) (s : TopologicalSimplex L.unop.len),
    ∀ t ∈ Icc (((D.value z).grid 0).mid 0 s) (((D.value z).grid 0).mid (Fin.last _) s), ∀ j,
      0 < levelValues (D.value z).grid (D.value z).height (t, s) j ↔
        0 < levelValues (E.value z).grid (E.value z).height (t, s) j)

include hmid hpos

/-- One small radius serves all simplices. -/
theorem eventually_combined_forall [S.Finite] :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ (L : SimplexCategoryᵒᵖ) (z : S.obj L),
      (D.value z).HasRoom r ∧ (E.value z).HasRoom r ∧
        ∀ s, ∀ v ∈ Icc (0 : ℝ) 1, ∀ x : Fin 2 → ℝ,
        (∀ i, x i ∈ Icc (((D.value z).grid i).mid 0 s - r)
          (((D.value z).grid i).mid (Fin.last _) s + r)) →
        (x, s) ∈ (D.value z).grid.box ∧ (x, s) ∈ (E.value z).grid.box ∧
        (∀ i, x 0 ∈ Icc (((D.value z).grid 0).mid i s - r) (((D.value z).grid 0).mid i s + r) →
          (1 - v) * (D.value z).height (x, s) + v * (E.value z).height (x, s) ≠ 0) ∧
        ∀ j, x 1 ∈ Icc (((D.value z).grid 1).mid j s - r) (((D.value z).grid 1).mid j s + r) →
          (1 - v) * (D.value z).height (x, s) + v * (E.value z).height (x, s) = 0 →
            (1 - v) * timeSlope 0 (D.value z).height (x, s) +
              v * timeSlope 0 (E.value z).height (x, s) ≠ 0 := by
  refine eventually_forall_simplices _ (fun f z r ⟨hrD, hrE, h⟩ ↦ ?_) fun z ↦ ?_
  · refine ⟨fun i j s ↦ ?_, fun i j s ↦ ?_, fun s v hv x hx ↦ ?_⟩
    · rw [mid_map, ← (D.same_map f z).grid_eq]
      exact hrD i j (TopologicalSimplex.map f.unop s)
    · rw [mid_map, ← (E.same_map f z).grid_eq]
      exact hrE i j (TopologicalSimplex.map f.unop s)
    · simp only [mid_map] at hx ⊢
      obtain ⟨hxD, hxE, h₀, h₁⟩ := h (TopologicalSimplex.map f.unop s) v hv x hx
      have hxD' := (D.mem_box_map f z).2 hxD
      have hxE' := (E.mem_box_map f z).2 hxE
      rw [D.height_map f z hxD', E.height_map f z hxE', D.timeSlope_map f z 0 hxD',
        E.timeSlope_map f z 0 hxE']
      exact ⟨hxD', hxE', h₀, h₁⟩
  · exact (D.value z).eventually_hasRoom.and ((E.value z).eventually_hasRoom.and
      ((D.value z).isSheetHeight.eventually_combined (E.value z).isSheetHeight (hmid z) (hpos z)))

include hD hE

/-- **Families with common centres and positive level sets are joined.** -/
theorem eqvGen_joined_of_mid_eq [S.Finite] : Relation.EqvGen Joined D E := by
  obtain ⟨r, hall, hr⟩ :=
    ((eventually_combined_forall hmid hpos).and eventually_mem_nhdsWithin).exists
  have hrD' : ∀ L z, (D.value (L := L) z).HasRoom r := fun L z ↦ (hall L z).1
  have hrE' : ∀ L z, (E.value (L := L) z).HasRoom r := fun L z ↦ (hall L z).2.1
  have hgrid : ∀ {L : SimplexCategoryᵒᵖ} (z : S.obj L), E.centres hr z = D.centres hr z :=
    fun z ↦ by
      funext i
      ext j s <;> simp [centres, centredGrid, hmid z]
  have hsub : ∀ {L : SimplexCategoryᵒᵖ} (z : S.obj L),
      (D.centres hr z).box ⊆ (E.value z).grid.box := fun z ↦
    hgrid z ▸ E.centres_box_subset hr (hrE' _ z)
  let H : HeightFamily q (S ⊗ Δ[1]) :=
    { value := fun {L} x ↦
        { grid := D.centres hr x.1
          height := D.interpolated E x
          isSheetHeight := (D.value x.1).isSheetHeight.combined (E.value x.1).isSheetHeight
            (hD x.1).timeSlope_pos (hE x.1).timeSlope_pos (edgeParam x.2)
            (D.centres_box_subset hr (hrD' _ x.1))
            (hsub x.1)
            (fun w hw i hi ↦ ((hall L x.1).2.2 w.2 _ (edgeParam x.2 w.2).2 w.1
              (D.mem_centres hr x.1 hw)).2.2.1 i hi)
            fun w hw j hj ↦ ((hall L x.1).2.2 w.2 _ (edgeParam x.2 w.2).2 w.1
              (D.mem_centres hr x.1 hw)).2.2.2 j hj
          isBounded := isBounded_image_combined _
            ((D.value x.1).isBounded.subset
              (image_mono (D.centres_box_subset hr (hrD' _ x.1))))
            ((E.value x.1).isBounded.subset (image_mono (hsub x.1))) }
      same_map := fun {L L'} f x ↦ ⟨D.centres_map hr f x.1, fun w hw ↦
        have hm := (D.centres hr x.1).mapsTo_box_reindex (fun _ ↦ OrderHom.id) f.unop hw
        (D.interpolated_map E f x (D.centres_box_subset hr (hrD' _ x.1) hm)
          (hsub x.1 hm)).symm⟩ }
  have h₀ : D.Joined (D.centred hr hrD') := joined_of_refines fun z ↦
    ⟨fun i j s ↦ (hrD' _ z i j s).1, fun i j s ↦ (hrD' _ z i j s).2, eqOn_refl _ _⟩
  have h₁ : E.Joined (E.centred hr hrE') := joined_of_refines fun z ↦
    ⟨fun i j s ↦ (hrE' _ z i j s).1, fun i j s ↦ (hrE' _ z i j s).2, eqOn_refl _ _⟩
  have h₂ : (D.centred hr hrD').Joined (E.centred hr hrE') := by
    refine ⟨H, fun z ↦ ⟨rfl, fun w _ ↦ ?_⟩, fun z ↦ ⟨(hgrid z).symm, fun w _ ↦ ?_⟩⟩
    · change combinedValue _ _ (w, (edgeParam ((SSet.ι₀ : S ⟶ _).app _ z).2 w.2 : ℝ)) = _
      rw [combinedValue, show (edgeParam ((SSet.ι₀ : S ⟶ _).app _ z).2 w.2 : ℝ) = 0 from
        edgeParam_ι₀ z w.2]
      simp only [sub_zero, one_mul, zero_mul, add_zero]
      rfl
    · change combinedValue _ _ (w, (edgeParam ((SSet.ι₁ : S ⟶ _).app _ z).2 w.2 : ℝ)) = _
      rw [combinedValue, show (edgeParam ((SSet.ι₁ : S ⟶ _).app _ z).2 w.2 : ℝ) = 1 from
        edgeParam_ι₁ z w.2]
      simp only [sub_self, one_mul, zero_mul, zero_add]
      rfl
  exact (Relation.EqvGen.rel _ _ h₀).trans _ _ _
    ((Relation.EqvGen.rel _ _ h₂).trans _ _ _ (Relation.EqvGen.rel _ _ h₁).symm)

end HeightFamily

end CobordismProgram.Walls.Planar

end
