import Canon.AlgebraicTopology.TQFT.Defect.GradedTuraevViro.StateSum
import Canon.Lemmas.Manifold.FlatTorusCentredChart

/-!
# A torus with two labelled circles realises a skeleton

Two circles on the flat torus, labelled by commuting elements `g` and `h` of a group, meet in one
point and cut the torus into a square. The resulting decorated surface realises the skeleton with
two lines, labelled `g` and `h`, one vertex and one face.
-/

open Set Topology Manifold Manifold.FlatTorus
open scoped Manifold ContDiff

noncomputable section

namespace GradedTuraevViro.SquareTorus

/-! ### The cells of the torus -/

open scoped Classical in
/-- The directions in which a point of the torus is off the origin. -/
def support (q : FlatTorus 2) : Finset (Fin 2) := {i | q i ≠ 0}

theorem mem_support {q : FlatTorus 2} {i : Fin 2} : i ∈ support q ↔ q i ≠ 0 := by
  simp [support]

/-- The cell of the points with a given support. -/
def cell (K : Finset (Fin 2)) : Set (FlatTorus 2) := {q | support q = K}

/-- The representatives of the points of a cell in the unit square. -/
def box (K : Finset (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {v | ∀ i, (i ∈ K → v i ∈ Ioo 0 1) ∧ (i ∉ K → v i = 0)}

theorem mem_support_proj {v : EuclideanSpace ℝ (Fin 2)} {i : Fin 2} (h : |v i| < 1) :
    i ∈ support (proj v) ↔ v i ≠ 0 := by
  have h1 := proj_apply_eq_iff (x := v) (y := 0) (i := i) (by simpa using h)
  rw [proj_zero] at h1
  exact mem_support.trans h1.not

theorem cell_eq_image (K : Finset (Fin 2)) : cell K = proj '' box K := by
  ext q
  constructor
  · rintro rfl
    have h (i : Fin 2) : lift q i ∈ Ico (0 : ℝ) 1 := by
      exact ⟨(AddCircle.equivIco (1 : ℝ) 0 (q i)).2.1,
        (AddCircle.equivIco (1 : ℝ) 0 (q i)).2.2.trans_eq (zero_add 1)⟩
    have h1 (i : Fin 2) : i ∈ support q ↔ lift q i ≠ 0 := by
      have h2 := mem_support_proj (v := lift q) (i := i)
        (abs_lt.mpr ⟨by linarith [(h i).1], (h i).2⟩)
      rwa [proj_lift] at h2
    exact ⟨lift q, fun i => ⟨fun hi => ⟨(h i).1.lt_of_ne' ((h1 i).mp hi), (h i).2⟩,
      fun hi => not_not.mp ((h1 i).not.mp hi)⟩, proj_lift q⟩
  · rintro ⟨v, hv, rfl⟩
    refine Finset.ext fun i => ?_
    by_cases hi : i ∈ K
    · have h := (hv i).1 hi
      exact iff_of_true ((mem_support_proj (abs_lt.mpr ⟨by linarith [h.1], h.2⟩)).mpr h.1.ne') hi
    · have h := (hv i).2 hi
      exact iff_of_false (fun h' => (mem_support_proj (by simp [h])).mp h' h) hi

theorem convex_box (K : Finset (Fin 2)) : Convex ℝ (box K) := by
  intro v hv w hw a b ha hb hab i
  refine ⟨fun hi => ?_, fun hi => ?_⟩
  · exact convex_Ioo (0 : ℝ) 1 ((hv i).1 hi) ((hw i).1 hi) ha hb hab
  · simp [(hv i).2 hi, (hw i).2 hi]

theorem isPreconnected_cell (K : Finset (Fin 2)) : IsPreconnected (cell K) := by
  rw [cell_eq_image]
  exact (convex_box K).isPreconnected.image _ continuous_proj.continuousOn

theorem nonempty_cell (K : Finset (Fin 2)) : (cell K).Nonempty := by
  classical
  rw [cell_eq_image]
  refine ⟨_, WithLp.toLp 2 fun i => if i ∈ K then 1 / 2 else 0,
    fun i => ⟨fun hi => ?_, fun hi => ?_⟩, rfl⟩
  · simp only [if_pos hi]; norm_num
  · simp only [if_neg hi]

theorem eventually_support_subset (q : FlatTorus 2) : ∀ᶠ q' in 𝓝 q, support q ⊆ support q' := by
  have h : ∀ i, ∀ᶠ q' : FlatTorus 2 in 𝓝 q, i ∈ support q → i ∈ support q' := fun i => by
    by_cases hi : i ∈ support q
    · have h1 : Continuous fun q : FlatTorus 2 => q i :=
        continuous_apply (A := fun _ => AddCircle (1 : ℝ)) i
      exact (h1.continuousAt.eventually_ne (mem_support.mp hi)).mono fun q' h _ => mem_support.mpr h
    · exact .of_forall fun _ h => absurd h hi
  filter_upwards [Filter.eventually_all.mpr h] with q' h i using h i

/-- The components of the points of one dimension are the cells. -/
theorem connectedComponentIn_eq (q : FlatTorus 2) :
    connectedComponentIn {q' | (support q').card = (support q).card} q = cell (support q) := by
  refine subset_antisymm (fun q' hq' => ?_) ((isPreconnected_cell _).subset_connectedComponentIn rfl
    fun q' h => congrArg Finset.card h)
  let _ : TopologicalSpace (Finset (Fin 2)) := ⊥
  have : DiscreteTopology (Finset (Fin 2)) := ⟨rfl⟩
  refine isPreconnected_connectedComponentIn.constant_of_mapsTo (T := univ) (f := support)
    (isDiscrete_univ_iff.mpr ‹_›) (fun x hx => ?_) (mapsTo_univ _ _) hq'
    (mem_connectedComponentIn rfl)
  have hx' := connectedComponentIn_subset _ _ hx
  refine (Filter.tendsto_pure.mpr ?_).mono_right (pure_le_nhds _)
  filter_upwards [(eventually_support_subset x).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
    with y hy hy'
  exact (Finset.eq_of_subset_of_card_le hy
    (((connectedComponentIn_subset _ _ hy').trans hx'.symm).le)).symm

/-! ### The decorated torus -/

variable {G : Type} [Group G]

/-- The label of the vertex: the word of the loop around it. -/
def vertexLabel {g h : G} (hgh : Commute g h) : (DefectData₃.ofGroup G).D1 :=
  ⟨([(g, -1), (h, -1), (g, 1), (h, 1)] : List (G × ℤˣ)), by
    refine ⟨fun h0 => Nat.succ_ne_zero 3 (congrArg Cycle.length h0), _, rfl, ?_⟩
    have h1 : g⁻¹ * (h⁻¹ * (g * h)) = 1 := by rw [hgh.eq]; group
    simpa using h1⟩

open scoped Classical in
/-- The torus with two circles through the origin, labelled `g` and `h`. -/
def strata {g h : G} (hgh : Commute g h) :
    OrientedStratification (fun j => (DefectData₃.ofGroup G).labels (j + 1))
      (EuclideanSpace ℝ (Fin 2)) (FlatTorus 2) where
  label q := if (support q).card = 0 then ⟨0, vertexLabel hgh⟩ else
    if (support q).card = 1 then ⟨1, if 0 ∈ support q then g else h⟩ else ⟨2, PUnit.unit⟩
  orient q := (if 0 ∈ support q then ExteriorAlgebra.ι ℝ (EuclideanSpace.single 0 1) else 1) *
    if 1 ∈ support q then ExteriorAlgebra.ι ℝ (EuclideanSpace.single 1 1) else 1

variable {g h : G} (hgh : Commute g h)

theorem label_fst (q : FlatTorus 2) : ((strata hgh).label q).1 = (support q).card := by
  have h1 : (support q).card ≤ 2 := (Finset.card_le_univ _).trans_eq (Fintype.card_fin 2)
  simp only [strata]
  split_ifs with h0 h2
  exacts [h0.symm, h2.symm, h2.symm, show 2 = _ by omega]

theorem stratum_eq (q : FlatTorus 2) : (strata hgh).stratum q = cell (support q) := by
  rw [← connectedComponentIn_eq, OrientedStratification.stratum]
  simp only [label_fst]

theorem strataOfDim_eq (j : ℕ) : (strata hgh).strataOfDim j = cell '' {K | K.card = j} := by
  ext T
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨support q, (label_fst hgh q).symm.trans hq, (stratum_eq hgh q).symm⟩
  · rintro ⟨K, hK, rfl⟩
    obtain ⟨q, rfl⟩ := nonempty_cell K
    exact ⟨q, (label_fst hgh q).trans hK, stratum_eq hgh q⟩

theorem cell_injective : Function.Injective cell := fun K K' hK => by
  obtain ⟨q, rfl⟩ := nonempty_cell K
  exact hK.le rfl

/-- The loop around the vertex, which crosses either line twice. -/
def loop : List (Fin 2 × Bool) := [(0, false), (1, false), (0, true), (1, true)]

/-- The skeleton of the torus: two lines, the first with the label `g` and the second with `h`. -/
def skeleton (g h : G) : SurfaceSkeleton G where
  Line := Fin 2
  Vertex := Unit
  faces := 1
  label := ![g, h]
  word _ := loop

/-! ### The star around the vertex -/

/-- The signs of the star: the rays of a line point along the line on one side of the vertex and
against it on the other. -/
def signs : Fin 6 → ℤˣ := ![1, 1, -1, -1, 1, 1]

/-- The directions of the rays of the star. -/
def direction : Fin 4 → Fin 2 → ℝ := ![![1, 0], ![0, 1], ![-1, 0], ![0, -1]]

theorem direction_eq (α : Fin 4) :
    ![Real.cos (2 * Real.pi * α / (4 : ℕ)), Real.sin (2 * Real.pi * α / (4 : ℕ))] =
      direction α := by
  have h1 : ∀ k : ℝ, 2 * Real.pi * k / 4 = k * (Real.pi / 2) := fun k => by ring
  have h0 : 2 * Real.pi / 4 = Real.pi / 2 := by ring
  have h3 : Real.cos (3 * (Real.pi / 2)) = 0 ∧ Real.sin (3 * (Real.pi / 2)) = -1 := by
    rw [show 3 * (Real.pi / 2) = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi, Real.sin_add_pi,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  have h2 : Real.cos (2 * (Real.pi / 2)) = -1 ∧ Real.sin (2 * (Real.pi / 2)) = 0 := by
    rw [show 2 * (Real.pi / 2) = Real.pi by ring]
    simp
  fin_cases α <;> simp [direction, h0, h1, h2, h3]

/-- The map of the plane that halves all lengths. -/
def half : (Fin 2 → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (2⁻¹ : ℝ) • (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toLinearMap

theorem half_apply (v : Fin 2 → ℝ) (i : Fin 2) : half v i = 2⁻¹ * v i := rfl

theorem mem_support_half {v : Fin 2 → ℝ} (hv : v 0 ^ 2 + v 1 ^ 2 < 1) {i : Fin 2} :
    i ∈ support (proj (half v)) ↔ v i ≠ 0 := by
  have h1 : v i ^ 2 < 1 := by
    fin_cases i
    · exact lt_of_le_of_lt (le_add_of_nonneg_right (sq_nonneg _)) hv
    · exact lt_of_le_of_lt (le_add_of_nonneg_left (sq_nonneg _)) hv
  have h2 := (sq_lt_one_iff_abs_lt_one _).mp h1
  rw [mem_support_proj (by rw [half_apply, abs_mul, abs_of_pos (by norm_num)]; linarith),
    half_apply]
  simp

/-- A point with one coordinate off zero lies on a ray of the star. -/
theorem exists_ray {v : Fin 2 → ℝ} {i j : Fin 2} (hij : i ≠ j) (hi : v i ≠ 0) (hj : v j = 0) :
    ∃ α : Fin 4, ∃ r : ℝ, 0 < r ∧ v = r • direction α := by
  have h1 : ∀ w : Fin 2 → ℝ, v i = w i → v j = w j → v = w := fun w hi hj => funext fun k => by
    obtain rfl | rfl : k = i ∨ k = j := by omega
    exacts [hi, hj]
  obtain hi | hi := lt_or_gt_of_ne hi
  · refine ⟨![2, 3] i, -v i, neg_pos.mpr hi, h1 _ ?_ (hj.trans ?_)⟩ <;>
      fin_cases i <;> fin_cases j <;> simp_all [direction]
  · refine ⟨![0, 1] i, v i, hi, h1 _ ?_ (hj.trans ?_)⟩ <;>
      fin_cases i <;> fin_cases j <;> simp_all [direction]

/-- The signs of the rays turn them in the directions of the coordinates. -/
theorem signs_smul {v : Fin 2 → ℝ} {α : Fin 4} {r : ℝ} (hv : v = r • direction α) :
    ∃ i : Fin 2, ((signs α.castSucc.castSucc : ℤ) : ℝ) • v = r • Pi.single i 1 := by
  subst hv
  refine ⟨![0, 1, 0, 1] α, ?_⟩
  fin_cases α <;> ext i <;> fin_cases i <;> simp [signs, direction]

open scoped Classical in
theorem star_label (v : Fin 2 → ℝ) : (starDisc 4 signs).strat.label v = if v = 0 then ⟨0, ⟨⟩⟩ else
    if ∃ α : Fin 4, ∃ r : ℝ, 0 < r ∧ v = r • direction α then ⟨1, ⟨⟩⟩ else ⟨2, ⟨⟩⟩ := by
  simp only [← direction_eq]
  rfl

theorem star_orient_zero : (starDisc 4 signs).strat.orient 0 = 1 := by
  have h : signs 4 = 1 := rfl
  simp [starDisc, h]

theorem star_orient_of_ray {v : Fin 2 → ℝ} (hv : v ≠ 0)
    (h : ∃ α : Fin 4, ∃ r : ℝ, 0 < r ∧ v = r • direction α) : ∃ i : Fin 2, (∀ j, v j ≠ 0 ↔ j = i) ∧
      ∃ r : ℝ, 0 < r ∧
        (starDisc 4 signs).strat.orient v = r • ExteriorAlgebra.ι ℝ (Pi.single i 1) := by
  simp only [← direction_eq] at h
  have h1 : (starDisc 4 signs).strat.orient v =
      ((signs h.choose.castSucc.castSucc : ℤ) : ℝ) • ExteriorAlgebra.ι ℝ v :=
    (if_neg hv).trans (dif_pos h)
  obtain ⟨r, hr, h2⟩ := h.choose_spec
  rw [direction_eq] at h2
  obtain ⟨i, hi⟩ := signs_smul h2
  refine ⟨i, fun j => ?_, r, hr, ?_⟩
  · have h3 : ((signs h.choose.castSucc.castSucc : ℤ) : ℝ) * v j =
        r * (Pi.single i 1 : Fin 2 → ℝ) j := congrFun hi j
    refine ⟨fun hj => by_contra fun hij => ?_, fun hij hj => ?_⟩
    · rw [Pi.single_eq_of_ne hij, mul_zero] at h3
      exact hj ((mul_eq_zero.mp h3).resolve_left (by simp))
    · rw [hij] at h3 hj
      rw [hj, mul_zero, Pi.single_eq_same, mul_one] at h3
      exact hr.ne h3
  · rw [h1, ← map_smul, hi, map_smul]

theorem star_orient_of_not_ray {v : Fin 2 → ℝ} (hv : v ≠ 0)
    (h : ¬ ∃ α : Fin 4, ∃ r : ℝ, 0 < r ∧ v = r • direction α) : (starDisc 4 signs).strat.orient v =
      ExteriorAlgebra.ι ℝ (Pi.single 0 1) * ExteriorAlgebra.ι ℝ (Pi.single 1 1) := by
  simp only [← direction_eq] at h
  refine ((if_neg hv).trans (dif_neg h)).trans ?_
  have h1 : signs (Fin.last 5) = 1 := rfl
  rw [h1]
  simp

theorem half_single (i : Fin 2) :
    half (Pi.single i 1) = (2⁻¹ : ℝ) • EuclideanSpace.single i 1 := rfl

theorem exists_orient_eq {v : Fin 2 → ℝ} (hv : v 0 ^ 2 + v 1 ^ 2 < 1) :
    ((strata hgh).label (proj (half v))).1 = ((starDisc 4 signs).strat.label v).1 ∧
    ∃ c : ℝ, 0 < c ∧ (strata hgh).orient (proj (half v)) =
      c • ExteriorAlgebra.map half ((starDisc 4 signs).strat.orient v) := by
  classical
  rw [label_fst, star_label]
  by_cases hv0 : v = 0
  · subst hv0
    have hK : support (proj (half 0)) = ∅ :=
      Finset.eq_empty_of_forall_notMem fun i hi => (mem_support_half hv).mp hi rfl
    rw [if_pos rfl, hK]
    refine ⟨rfl, 1, one_pos, ?_⟩
    rw [star_orient_zero, map_one, one_smul]
    simp only [strata, hK, Finset.notMem_empty, if_false, mul_one]
  · rw [if_neg hv0]
    by_cases h : ∃ α : Fin 4, ∃ r : ℝ, 0 < r ∧ v = r • direction α
    · obtain ⟨i, hi, r, hr, h2⟩ := star_orient_of_ray hv0 h
      have hK : support (proj (half v)) = {i} := Finset.ext fun j => by
        rw [mem_support_half hv, hi, Finset.mem_singleton]
      rw [if_pos h, hK, h2, map_smul, ExteriorAlgebra.map_apply_ι, half_single, map_smul, smul_smul]
      refine ⟨rfl, (r * 2⁻¹)⁻¹, by positivity, ?_⟩
      rw [smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
      simp only [strata, hK]
      fin_cases i <;> simp
    · have h3 : ∀ i, v i ≠ 0 := fun i hi => by
        obtain ⟨j, hj⟩ := Function.ne_iff.mp hv0
        exact h (exists_ray (fun hij => hj ((congrArg v hij).trans hi)) hj hi)
      have hK : support (proj (half v)) = Finset.univ := Finset.ext fun j =>
        iff_of_true ((mem_support_half hv).mpr (h3 j)) (Finset.mem_univ j)
      rw [if_neg h, hK, star_orient_of_not_ray hv0 h, map_mul, ExteriorAlgebra.map_apply_ι,
        ExteriorAlgebra.map_apply_ι, half_single, half_single, map_smul, map_smul,
        smul_mul_smul_comm]
      refine ⟨rfl, 4, by norm_num, ?_⟩
      rw [smul_smul, show (4 : ℝ) * (2⁻¹ * 2⁻¹) = 1 by norm_num, one_smul]
      simp [strata, hK]

/-! ### The neighbourhood of the line over the vertex -/

/-- The differential of the chart of the star. -/
def starDeriv : (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
  LinearMap.toContinuousLinearMap
    ((half ∘ₗ LinearMap.funLeft ℝ ℝ Fin.castSucc).prod (LinearMap.proj (Fin.last 2)))

theorem starDeriv_bijective : Function.Bijective starDeriv := by
  constructor
  · refine (injective_iff_map_eq_zero starDeriv).mpr fun y hy => ?_
    have h1 := fun i => congrArg (fun w : EuclideanSpace ℝ (Fin 2) × ℝ => w.1 i) hy
    have h2 := congrArg Prod.snd hy
    refine funext fun i => ?_
    induction i using Fin.lastCases with
    | last => exact h2
    | cast i => exact (mul_eq_zero.mp (h1 i)).resolve_left (by norm_num)
  · intro w
    refine ⟨Fin.snoc (fun i => 2 * w.1 i) w.2, Prod.ext (PiLp.ext fun i => ?_) ?_⟩
    · change 2⁻¹ * Fin.snoc (α := fun _ => ℝ) (fun i => 2 * w.1 i) w.2 (Fin.castSucc i) = w.1 i
      rw [Fin.snoc_castSucc, inv_mul_cancel_left₀ two_ne_zero]
    · change Fin.snoc (α := fun _ => ℝ) (fun i => 2 * w.1 i) w.2 (Fin.last 2) = w.2
      rw [Fin.snoc_last]

/-- The chart of the star: the disc at half its size around the vertex, times an interval. -/
def starMap (y : Fin 3 → ℝ) : FlatTorus 2 × ℝ := (proj (starDeriv y).1, (starDeriv y).2 - 1 / 2)

theorem hasMFDerivAt_starMap (y : Fin 3 → ℝ) :
    HasMFDerivAt 𝓘(ℝ, Fin 3 → ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) starMap y starDeriv := by
  have h1 := ((contMDiff_proj 1 (starDeriv y).1).mdifferentiableAt one_ne_zero).hasMFDerivAt
  rw [mfderiv_proj] at h1
  have h2 : HasMFDerivAt 𝓘(ℝ, Fin 3 → ℝ) (𝓡 2) (fun y => (starDeriv y).1) y
      (ContinuousLinearMap.fst ℝ _ _ ∘L starDeriv) :=
    (ContinuousLinearMap.fst ℝ _ _ ∘L starDeriv).hasFDerivAt.hasMFDerivAt
  have h3 : HasMFDerivAt 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, ℝ) (fun y => (starDeriv y).2 - 1 / 2) y
      (ContinuousLinearMap.snd ℝ _ _ ∘L starDeriv) :=
    ((ContinuousLinearMap.snd ℝ _ _ ∘L starDeriv).hasFDerivAt.sub_const _).hasMFDerivAt
  exact (h1.comp y h2).prodMk h3

theorem contMDiff_starMap : ContMDiff 𝓘(ℝ, Fin 3 → ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ starMap := by
  refine ((contMDiff_proj ∞).comp ?_).prodMk ?_
  · exact (ContinuousLinearMap.fst ℝ _ _ ∘L starDeriv).contDiff.contMDiff
  · exact ((ContinuousLinearMap.snd ℝ _ _ ∘L starDeriv).contDiff.sub contDiff_const).contMDiff

theorem isOpenMap_starMap : IsOpenMap starMap :=
  (isOpenMap_proj.prodMap (isOpenMap_sub_right (1 / 2 : ℝ))).comp
    (starDeriv.isOpenMap starDeriv_bijective.2)

/-- The neighbourhood of the line over the vertex in the product of the torus with the line. -/
abbrev starNbhd : StratifiedModel (fun _ => PUnit.{1}) 3 := starCylinder 4 signs (Ioo 0 1)

theorem isOpen_starNbhd : IsOpen starNbhd.carrier := by
  have h1 : IsOpen {y : Fin 3 → ℝ | y (Fin.castSucc 0) ^ 2 + y (Fin.castSucc 1) ^ 2 < 1} :=
    isOpen_lt (by fun_prop) continuous_const
  exact h1.inter (isOpen_Ioo.preimage (continuous_apply (Fin.last 2)))

theorem injOn_starMap : InjOn starMap starNbhd.carrier := fun y hy z hz h => by
  refine starDeriv_bijective.1
    (Prod.ext (PiLp.ext fun i => ?_) (sub_left_inj.mp (congrArg Prod.snd h)))
  have h1 : ∀ y ∈ starNbhd.carrier, |(starDeriv y).1 i| < 1 / 2 := fun y hy => by
    have h1 : y (Fin.castSucc i) ^ 2 < 1 := by
      refine lt_of_le_of_lt ?_ hy.1
      fin_cases i
      exacts [le_add_of_nonneg_right (sq_nonneg _), le_add_of_nonneg_left (sq_nonneg _)]
    have h2 := (sq_lt_one_iff_abs_lt_one _).mp h1
    change |2⁻¹ * y (Fin.castSucc i)| < 1 / 2
    rw [abs_mul, abs_of_pos (by norm_num)]
    linarith
  have h2 := (abs_sub _ _).trans_lt (add_lt_add (h1 y hy) (h1 z hz))
  rw [add_halves] at h2
  exact (proj_apply_eq_iff h2).mp (congrFun (congrArg Prod.fst h) i)

/-- The strata of the torus, in the star. -/
def starLabel (y : Fin 3 → ℝ) : Σ _ : ℕ, Set (FlatTorus 2) :=
  ⟨(starNbhd.strat.label y).1, cell (support (starMap y).1)⟩

theorem isStratumwiseModelledAt {q : FlatTorus 2} (hq : support q = ∅) :
    (OrientedStratification.prodReal (L := fun _ => Set (FlatTorus 2))
      (strata hgh).byStrata).IsStratumwiseModelledAt
        {⟨starNbhd.carrier, ⟨starLabel, starNbhd.strat.orient⟩⟩}
        ((𝓡 2).prod 𝓘(ℝ, ℝ)) univ (q, 0) := by
  refine ⟨_, rfl, starMap, mapsTo_univ _ _, injOn_starMap, ?_, ?_, fun y hy => ?_⟩
  · exact (IsOpenEmbedding.of_continuous_injective_isOpenMap
      (contMDiff_starMap.continuous.comp continuous_subtype_val) injOn_starMap.injective
      (isOpenMap_starMap.domRestrict isOpen_starNbhd)).isEmbedding
  · rw [nhdsWithin_univ]
    have h0 : Fin.init (Fin.snoc (α := fun _ => ℝ) (0 : Fin 2 → ℝ) (1 / 2)) = 0 := Fin.init_snoc _ _
    have h1 : Fin.snoc (α := fun _ => ℝ) (0 : Fin 2 → ℝ) (1 / 2) (Fin.last 2) = 1 / 2 :=
      Fin.snoc_last _ _
    refine (isOpenMap_starMap _ isOpen_starNbhd).mem_nhds ⟨Fin.snoc 0 (1 / 2), ⟨?_, ?_⟩, ?_⟩
    · rw [h0]
      simp [starDisc]
    · rw [h1]
      norm_num
    · refine Prod.ext ?_ (sub_eq_zero.mpr h1)
      change proj (half (Fin.init (Fin.snoc (α := fun _ => ℝ) (0 : Fin 2 → ℝ) (1 / 2)))) = q
      rw [h0, map_zero, proj_zero]
      refine (funext fun i => not_not.mp fun hi => ?_ : q = 0).symm
      exact Finset.notMem_empty i (hq ▸ mem_support.mpr hi)
  · obtain ⟨h1, c, hc, h2⟩ := exists_orient_eq hgh (v := Fin.init y) hy.1
    refine ⟨?_, starMap, Filter.EventuallyEq.rfl,
      contMDiff_starMap.contMDiffAt.contMDiffWithinAt, ?_, c, hc, ?_⟩
    · exact Sigma.ext (congrArg (· + 1) h1) (heq_of_eq (stratum_eq hgh _))
    · rw [mfderivWithin_of_isOpen isOpen_starNbhd hy, (hasMFDerivAt_starMap y).mfderiv]
      exact starDeriv_bijective.1
    · rw [mfderivWithin_of_isOpen isOpen_starNbhd hy, (hasMFDerivAt_starMap y).mfderiv]
      have h3 : starDeriv.toLinearMap ∘ₗ StratifiedModel.snocZero 2 =
          LinearMap.inl ℝ (EuclideanSpace ℝ (Fin 2)) ℝ ∘ₗ half := by
        refine LinearMap.ext fun v => Prod.ext (PiLp.ext fun i => congrArg (2⁻¹ * ·) ?_) ?_
        · change StratifiedModel.snocZero 2 v (Fin.castSucc i) = v i
          rw [StratifiedModel.snocZero, LinearMap.pi_apply,
            dif_pos (show (Fin.castSucc i : ℕ) < 2 from i.isLt)]
          rfl
        · change StratifiedModel.snocZero 2 v (Fin.last 2) = 0
          rw [StratifiedModel.snocZero, LinearMap.pi_apply,
            dif_neg (show ¬ (Fin.last 2 : ℕ) < 2 from lt_irrefl 2)]
          rfl
      have h4 : ExteriorAlgebra.map starDeriv.toLinearMap (starNbhd.strat.orient y) =
          ExteriorAlgebra.map (LinearMap.inl ℝ (EuclideanSpace ℝ (Fin 2)) ℝ)
            (ExteriorAlgebra.map half ((starDisc 4 signs).strat.orient (Fin.init y))) *
              ExteriorAlgebra.ι ℝ (0, 1) := by
        have h5 : starDeriv (Pi.single (Fin.last 2) 1) = (0, 1) := by
          refine Prod.ext (PiLp.ext fun i => ?_)
            (Pi.single_eq_same (M := fun _ => ℝ) (Fin.last 2) 1)
          change 2⁻¹ * (Pi.single (Fin.last 2) 1 : Fin 3 → ℝ) (Fin.castSucc i) = 0
          rw [Pi.single_eq_of_ne (Fin.castSucc_lt_last i).ne, mul_zero]
        rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, ← h3, ← ExteriorAlgebra.map_comp_map,
          ← h5]
        refine (map_mul _ _ _).trans (congrArg _ (ExteriorAlgebra.map_apply_ι _ _))
      refine Eq.trans ?_ (congrArg (c • ·) h4).symm
      change ExteriorAlgebra.map (LinearMap.inl ℝ (EuclideanSpace ℝ (Fin 2)) ℝ)
        ((strata hgh).orient (proj (half (Fin.init y)))) * ExteriorAlgebra.ι ℝ (0, 1) = _
      rw [h2, map_smul, smul_mul_assoc]

theorem starLabel_rayPoint (α : Fin 4) :
    starLabel (StratifiedModel.starRayPoint 4 α) = ⟨2, cell {![0, 1, 0, 1] α}⟩ := by
  classical
  have h1 : Fin.init (StratifiedModel.starRayPoint 4 α) = (1 / 2 : ℝ) • direction α := by
    rw [← direction_eq]
    ext i
    fin_cases i
    · exact (div_eq_inv_mul _ _).trans (by simp)
    · exact (div_eq_inv_mul _ _).trans (by simp)
  have h2 : ∀ i, ((1 / 2 : ℝ) • direction α) i ≠ 0 ↔ i = (![0, 1, 0, 1] α : Fin 2) := by
    intro i
    fin_cases α <;> fin_cases i <;> simp [direction]
  have h3 : ((1 / 2 : ℝ) • direction α) 0 ^ 2 + ((1 / 2 : ℝ) • direction α) 1 ^ 2 < 1 := by
    fin_cases α <;> norm_num [direction]
  have h4 : (1 / 2 : ℝ) • direction α ≠ 0 := fun h => (h2 _).mpr rfl (congrFun h _)
  refine Sigma.ext ?_ (heq_of_eq (congrArg cell (Finset.ext fun i => ?_)))
  · change ((starDisc 4 signs).strat.label (Fin.init (StratifiedModel.starRayPoint 4 α))).1 + 1 = 2
    rw [h1, star_label, if_neg h4, if_pos ⟨α, 1 / 2, one_half_pos, rfl⟩]
  · change i ∈ support (proj (half (Fin.init (StratifiedModel.starRayPoint 4 α)))) ↔ _
    rw [h1, mem_support_half h3, h2, Finset.mem_singleton]

/-- The word of the loop around the vertex. -/
theorem starFoldWord_eq : StratifiedModel.starFoldWord 4 signs starLabel =
    .inr (([((⟨2, cell {0}⟩ : Σ _ : ℕ, Set (FlatTorus 2)), (-1 : ℤˣ)), (⟨2, cell {1}⟩, -1),
      (⟨2, cell {0}⟩, 1), (⟨2, cell {1}⟩, 1)] : List _) : Cycle _) := by
  have h : (signs (Fin.last 4).castSucc * signs (Fin.last 5) : ℤˣ) = 1 := rfl
  rw [StratifiedModel.starFoldWord, if_neg four_ne_zero]
  refine congrArg Sum.inr ((if_pos h).trans ?_)
  simp only [starLabel_rayPoint]
  rfl

/-- The `1`-strata of the torus are the two circles without the vertex. -/
def lineEquiv : Fin 2 ≃ (strata hgh).strataOfDim 1 :=
  Equiv.ofBijective (fun i => ⟨cell {i}, by
    rw [strataOfDim_eq]
    exact ⟨{i}, Finset.card_singleton i, rfl⟩⟩) (by
    constructor
    · exact fun i j hij => Finset.singleton_injective (cell_injective (congrArg Subtype.val hij))
    · rintro ⟨T, hT⟩
      rw [strataOfDim_eq] at hT
      obtain ⟨K, hK, rfl⟩ := hT
      obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hK
      exact ⟨i, rfl⟩)

/-- The vertex is the only `0`-stratum of the torus. -/
def vertexEquiv : Unit ≃ (strata hgh).strataOfDim 0 :=
  Equiv.ofBijective (fun _ => ⟨cell ∅, by
    rw [strataOfDim_eq]
    exact ⟨∅, Finset.card_empty, rfl⟩⟩) (by
    constructor
    · exact fun _ _ _ => rfl
    · rintro ⟨T, hT⟩
      rw [strataOfDim_eq] at hT
      obtain ⟨K, hK, rfl⟩ := hT
      obtain rfl := Finset.card_eq_zero.mp hK
      exact ⟨(), rfl⟩)

theorem label_eq_of_support {q : FlatTorus 2} {i : Fin 2} (hq : support q = {i}) :
    (strata hgh).label q = ⟨1, (![g, h] : Fin 2 → G) i⟩ := by
  simp only [strata, hq, Finset.card_singleton, if_neg one_ne_zero]
  fin_cases i <;> rfl

omit [Group G] in
theorem face_eq (a b : Fin 2 × Bool) : (skeleton g h).face a = (skeleton g h).face b := by
  let f : Fin 2 × Bool → (skeleton g h).Face := (skeleton g h).face
  have h1 : ∀ i : Fin 4, f loop[i] = f (loop[finRotate 4 i].1, !loop[finRotate 4 i].2) := fun i =>
    Quot.sound ⟨⟨(), i⟩, rfl, by rw [Bool.not_not]; rfl⟩
  have h2 : f (0, false) = f (1, true) := h1 0
  have h3 : f (1, false) = f (0, false) := h1 1
  have h4 : f (0, true) = f (1, false) := h1 2
  have h5 : ∀ a, f a = f (0, false) := by
    rintro ⟨i, _ | _⟩ <;> fin_cases i
    exacts [rfl, h3, h4.trans h3, h2.symm]
  exact (h5 a).trans (h5 b).symm

omit [Group G] in
/-- The two circles cut the torus into a disc. -/
theorem isFine_skeleton (g h : G) : (skeleton g h).IsFine := by
  refine ⟨⟨?_, fun a => ?_⟩, ?_⟩
  · have h1 : ∀ i j : Fin 4, loop[i] = loop[j] → i = j := by decide
    rintro ⟨⟨⟩, i⟩ ⟨⟨⟩, j⟩ hij
    exact congrArg (Sigma.mk ()) (h1 i j hij)
  · have h1 : ∀ a : Fin 2 × Bool, ∃ i : Fin 4, loop[i] = a := by decide
    obtain ⟨i, hi⟩ := h1 a
    exact ⟨⟨(), i⟩, hi⟩
  · have : Subsingleton (skeleton g h).Face := ⟨fun x y => by
      obtain ⟨a, rfl⟩ := Quot.mk_surjective x
      obtain ⟨b, rfl⟩ := Quot.mk_surjective y
      exact face_eq a b⟩
    have : Nonempty (skeleton g h).Face := ⟨(skeleton g h).face ((0 : Fin 2), true)⟩
    exact Nat.card_unique.symm

/-- The torus with two circles labelled by commuting elements realises its skeleton. -/
def realisation : (skeleton g h).Realisation (strata hgh) where
  line := lineEquiv hgh
  vertex := vertexEquiv hgh
  faces_eq := by
    have h : {K : Finset (Fin 2) | K.card = 2} = {Finset.univ} := Set.ext fun K =>
      Finset.card_eq_iff_eq_univ K
    rw [strataOfDim_eq, h, image_singleton, Nat.card_unique]
    rfl
  label_eq _ _ hq := label_eq_of_support hgh hq
  word_isFolding _ q hq := by
    have hq : support q = ∅ := hq
    have h0 : ¬ ∃ c : ℝ, c < 0 ∧ (strata hgh).orient q = c • 1 := by
      rintro ⟨c, hc, h⟩
      have h1 : (strata hgh).orient q = 1 := by simp [strata, hq]
      rw [h1, ← Algebra.algebraMap_eq_smul_one, ← map_one (algebraMap ℝ _)] at h
      exact absurd (ExteriorAlgebra.algebraMap_leftInverse _ |>.injective h) (by linarith)
    rw [if_neg h0]
    refine ⟨?_, ?_⟩
    · exact congrArg (· + 1) ((label_fst hgh q).trans (by rw [hq]; rfl))
    · obtain ⟨X, rfl, h⟩ := isStratumwiseModelledAt hgh hq
      exact ⟨_, ⟨4, signs, Ioo 0 1, by simp [unitIntervals], starLabel, fun _ => rfl, rfl,
        starFoldWord_eq.symm⟩, h⟩

end GradedTuraevViro.SquareTorus
