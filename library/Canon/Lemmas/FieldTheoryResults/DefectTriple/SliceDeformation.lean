/-
Embeddings of unions of marked cubes are rectilinear embeddings of their slices up to homotopy.
-/
import Canon.Lemmas.FieldTheoryResults.DefectTriple.MarkedDeformation
import Mathlib.Topology.Homotopy.Equiv

/-!
# Marked embeddings of marked cubes against rectilinear embeddings of their slices

Extension by the identity in the normal coordinates is a homotopy equivalence from the space of
rectilinear embeddings of unions of `d`-cubes to the space of marked embeddings of the
corresponding unions of marked `n`-cubes.  Its inverse takes the boxes about the centres with the
small radii.  This is the part of the decomposition of disks with a marked subspace that says
that the marked pieces alone are the little `d`-cubes.

## Main results

* `FieldTheoryResults.DefectTriple.exists_homotopyEquiv_sliceEmbedding`: the homotopy equivalence.
-/

open CategoryTheory Topology Set Metric FactorizationHomology ChainFactorization
open ChainFactorization.SliceExtension FactorizationHomology.CubeDeformation
open scoped unitInterval

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {d n m : ℕ}

/-- A rectilinear embedding of unions of cubes from its targets and its maps on the cubes. -/
def rectEmb {a b : CubeObj m} (c' : Fin a.down → Fin b.down) (ρ : Fin a.down → RectMap m)
    (h : Function.Injective (rectMap c' ρ)) : a ⟶ b :=
  have hr : IsRectPair (rectMap c' ρ) (rectPath ρ) := isRectPair_iff.2 ⟨h, fun c =>
    ⟨c' c, ρ c, fun y => ⟨rectMap_apply c' ρ (c, y), fun t => rectPath_apply ρ ((c, y), t)⟩⟩⟩
  ⟨⟨(rectMap c' ρ, rectPath ρ), hr.isEmb1⟩, hr⟩

/-- Rectilinear embeddings given by locally constant targets and continuous maps on the cubes
depend continuously on the parameter. -/
theorem continuous_rectEmb {T : Type*} [TopologicalSpace T] {a b : CubeObj m}
    {c' : T → Fin a.down → Fin b.down} {ρ : T → Fin a.down → RectMap m}
    {h : ∀ t, Function.Injective (rectMap (c' t) (ρ t))}
    (hc : ∀ c, Continuous fun t => c' t c) (hρ : ∀ c, Continuous fun t => ρ t c) :
    Continuous fun t => rectEmb (c' t) (ρ t) (h t) := by
  refine Continuous.subtype_mk (Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _) _
  · refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    have h : Continuous fun p : (T × Cube m) × Fin a.down =>
        ((c' p.1.1 p.2, (ρ p.1.1 p.2).apply p.1.2) : Fin b.down × Cube m) :=
      continuous_prod_of_discrete_right.2 fun c => ((hc c).comp continuous_fst).prodMk
        (RectMap.continuous_apply_uncurry.comp
          (((hρ c).comp continuous_fst).prodMk continuous_snd))
    exact h.comp ((continuous_fst.prodMk (continuous_snd.comp continuous_snd)).prodMk
      (continuous_fst.comp continuous_snd))
  · refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    have h : Continuous fun p : (T × I) × Fin a.down => (ρ p.1.1 p.2).twist (p.1.2 : ℝ) :=
      continuous_prod_of_discrete_right.2 fun c => RectMap.continuous_twist.comp
        (((hρ c).comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))
    exact h.comp ((continuous_fst.prodMk (continuous_snd.comp continuous_snd)).prodMk
      (continuous_fst.comp (continuous_fst.comp continuous_snd)))

/-- The rectilinear map that scales the coordinates by factors in `(0, 1]`. -/
def scaleRect (w : Fin m → Ioc (0 : ℝ) 1) : RectMap m :=
  ⟨(fun i => w i, fun _ => 0), fun i => ⟨(w i).2.1, by simpa using (w i).2.2⟩⟩

/-- The scalings depend continuously on the factors. -/
theorem continuous_scaleRect : Continuous (scaleRect : (Fin m → Ioc (0 : ℝ) 1) → RectMap m) :=
  Continuous.subtype_mk (Continuous.prodMk
    (continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)) continuous_const) _

/-- Each cube of a union scaled about its centre by its own factors. -/
def dilation (a : CubeObj m) (w : Fin a.down → Fin m → Ioc (0 : ℝ) 1) : a ⟶ a :=
  rectEmb id (fun c => scaleRect (w c)) fun p q h => by
    rw [rectMap_apply, rectMap_apply] at h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    obtain ⟨c, y⟩ := p
    obtain ⟨c', y'⟩ := q
    obtain rfl : c = c' := h1
    exact Prod.ext rfl ((scaleRect (w c)).apply_injective h2)

/-- Dilations depend continuously on the factors. -/
theorem continuous_dilation (a : CubeObj m) :
    Continuous fun w : Fin a.down → Fin m → Ioc (0 : ℝ) 1 => dilation a w :=
  continuous_rectEmb (fun _ => continuous_const)
    fun c => continuous_scaleRect.comp (continuous_apply c)

/-- The dilation by the factors one is the identity. -/
theorem dilation_one (a : CubeObj m) : dilation a (fun _ _ => ⟨1, zero_lt_one, le_rfl⟩) = 𝟙 a :=
  Subtype.ext (Emb1.eq_of_isRect_of_map_eq (dilation a _).2 (𝟙 a : a ⟶ a).2
    (ContinuousMap.ext fun p => Prod.ext rfl (Subtype.ext (funext fun i => by
      change 1 * p.2.1 i + 0 = p.2.1 i
      ring))))

/-- A union of a given number of cubes. -/
def cubeUnion (m k : ℕ) : CubeObj m :=
  ⟨k⟩

/-- The radii of small embeddings depend continuously on them. -/
theorem continuous_small_radius {k l : ℕ} (c : Fin k) :
    Continuous fun q : Small n k l => q.1.2 c :=
  (continuous_apply c).comp (continuous_snd.comp continuous_subtype_val)

variable (h : d ≤ n)

/-- The union of marked cubes on a union of slices. -/
abbrev markedObj (a : CubeObj d) : MarkedCubes d n := (sliceEmbedding h).obj a

/-- A dilation of marked cubes respects the subspace. -/
theorem isMarkedEmbedding_dilation (a : CubeObj d)
    (w : Fin a.down → Fin n → Ioc (0 : ℝ) 1) :
    MarkedCubes.IsMarkedEmbedding (markedObj h a) (markedObj h a)
      (dilation (cubeUnion n a.down) w).1 := by
  refine ⟨fun p => and_congr Iff.rfl (forall₂_congr fun i _ => ?_), fun p _ t => ?_⟩
  · change (w p.1 i : ℝ) * p.2.1 i + 0 = 0 ↔ _
    simp [(w p.1 i).2.1.ne']
  · exact twist_mapsTo_axis _ _

/-- The factors that are one along the slice and `ν` in the normal coordinates. -/
def normalFactors {k : ℕ} (ν : Fin k → Ioc (0 : ℝ) 1) : Fin k → Fin n → Ioc (0 : ℝ) 1 :=
  fun c i => if (i : ℕ) < d then ⟨1, zero_lt_one, le_rfl⟩ else ν c

/-- The dilation in the normal coordinates. -/
def normalDilation (a : CubeObj d) (ν : Fin a.down → Ioc (0 : ℝ) 1) :
    markedObj (n := n) h a ⟶ markedObj h a :=
  ⟨(dilation (cubeUnion n a.down) (normalFactors (d := d) ν)).1,
    isMarkedEmbedding_dilation h a _⟩

/-- Normal dilations depend continuously on the factors. -/
theorem continuous_normalDilation (a : CubeObj d) :
    Continuous fun ν : Fin a.down → Ioc (0 : ℝ) 1 => normalDilation (n := n) h a ν := by
  refine (continuous_subtype_val.comp ((continuous_dilation (cubeUnion n a.down)).comp
    (continuous_pi fun c => continuous_pi fun i => ?_))).subtype_mk _
  unfold normalFactors
  split_ifs
  · exact continuous_const
  · exact continuous_apply c

variable {a b : CubeObj d}

/-- The underlying embedding depends continuously on a marked embedding. -/
theorem continuous_val_marked :
    Continuous fun e : markedObj (n := n) h a ⟶ markedObj h b => e.1 :=
  continuous_subtype_val

/-- The radius of a cube of a marked embedding, as a factor. -/
def radiusFactor (e : markedObj (n := n) h a ⟶ markedObj h b) (c : Fin a.down) :
    Ioc (0 : ℝ) 1 :=
  ⟨(small e).1.2 c, ((small e).2 c).1.1, ((small e).2 c).1.2.trans (by norm_num)⟩

/-- The radii depend continuously on the embedding. -/
theorem continuous_radiusFactor (c : Fin a.down) :
    Continuous fun e : markedObj (n := n) h a ⟶ markedObj h b => radiusFactor h e c :=
  ((continuous_small_radius c).comp continuous_small).subtype_mk _

/-- The centre of a marked cube of a marked embedding lies in the axis. -/
theorem centre_mem_axis (e : markedObj (n := n) h a ⟶ markedObj h b) (c : Fin a.down) :
    centre e.1 c ∈ axis d n :=
  ((centre_mem_submanifold_iff e c).2 rfl).2

/-- The radius is at most the reach. -/
theorem radius_le_reach (e : markedObj (n := n) h a ⟶ markedObj h b) (c : Fin a.down) :
    (small e).1.2 c ≤ reach (small e).1.1 (small e).1.2 c :=
  le_mul_of_one_le_right ((small e).2 c).1.1.le (by linarith [bound_nonneg (small e).1.1 c])

/-- The box of the cube `c` in the slices: about the centre, with the radius times the factors. -/
def sliceRect (e : markedObj (n := n) h a ⟶ markedObj h b) (w : Fin d → Ioc (0 : ℝ) 1)
    (c : Fin a.down) : RectMap d :=
  ⟨(fun i => (w i : ℝ) * (small e).1.2 c, fun i => centre e.1 c (Fin.castLE h i)), fun i => by
    refine ⟨mul_pos (w i).2.1 ((small e).2 c).1.1, ?_⟩
    have h1 := mul_le_of_le_one_left ((small e).2 c).1.1.le (w i).2.2
    have h2 : |centre e.1 c (Fin.castLE h i)| ≤ ‖centre e.1 c‖ :=
      (Real.norm_eq_abs _).symm.le.trans (norm_le_pi_norm _ _)
    have h3 : ‖centre e.1 c‖ + reach (small e).1.1 (small e).1.2 c ≤ 1 := ((small e).2 c).2.1
    have h4 := radius_le_reach h e c
    dsimp only
    linarith⟩

/-- A point of a box of the slices is at less than the radius from its centre. -/
theorem abs_sliceRect_sub_lt (e : markedObj (n := n) h a ⟶ markedObj h b)
    (w : Fin d → Ioc (0 : ℝ) 1) (c : Fin a.down) (y : Cube d) (i : Fin d) :
    |((sliceRect h e w c).apply y).1 i - centre e.1 c (Fin.castLE h i)| < (small e).1.2 c := by
  change |(w i : ℝ) * (small e).1.2 c * y.1 i + centre e.1 c (Fin.castLE h i) -
    centre e.1 c (Fin.castLE h i)| < _
  have hr := ((small e).2 c).1.1
  rw [add_sub_cancel_right, abs_mul, abs_of_pos (mul_pos (w i).2.1 hr)]
  calc (w i : ℝ) * (small e).1.2 c * |y.1 i|
      < (w i : ℝ) * (small e).1.2 c * 1 := mul_lt_mul_of_pos_left (y.2 i) (mul_pos (w i).2.1 hr)
    _ ≤ (small e).1.2 c := by
      rw [mul_one]
      exact mul_le_of_le_one_left hr.le (w i).2.2

/-- The boxes of the slices are disjoint. -/
theorem injective_sliceRect (e : markedObj (n := n) h a ⟶ markedObj h b)
    (w : Fin a.down → Fin d → Ioc (0 : ℝ) 1) :
    Function.Injective (rectMap (l := b.down) (target e.1) fun c => sliceRect h e (w c) c) := by
  rintro ⟨c, y⟩ ⟨c', y'⟩ hcy
  rw [rectMap_apply, rectMap_apply] at hcy
  obtain ⟨ht, hx⟩ := Prod.mk.inj hcy
  by_cases hcc : c = c'
  · subst hcc
    exact Prod.ext rfl ((sliceRect h e (w c) c).apply_injective hx)
  · exfalso
    have h1 : reach (small e).1.1 (small e).1.2 c + reach (small e).1.1 (small e).1.2 c' ≤
        dist (centre e.1 c) (centre e.1 c') := ((small e).2 c).2.2 c' (Ne.symm hcc) ht.symm
    rw [dist_eq_norm] at h1
    have h2 : ∀ i : Fin n, ‖(centre e.1 c - centre e.1 c') i‖ <
        reach (small e).1.1 (small e).1.2 c + reach (small e).1.1 (small e).1.2 c' := by
      intro i
      by_cases hi : (i : ℕ) < d
      · have k1 := abs_sliceRect_sub_lt h e (w c) c y ⟨i, hi⟩
        have k2 := abs_sliceRect_sub_lt h e (w c') c' y' ⟨i, hi⟩
        rw [hx] at k1
        have k3 := radius_le_reach h e c
        have k4 := radius_le_reach h e c'
        rw [Pi.sub_apply, Real.norm_eq_abs, abs_lt]
        simp only [abs_lt, Fin.castLE_mk, Fin.eta] at k1 k2
        constructor <;> linarith [k1.1, k1.2, k2.1, k2.2]
      · rw [Pi.sub_apply, centre_mem_axis h e c i (not_lt.1 hi),
          centre_mem_axis h e c' i (not_lt.1 hi), sub_zero, norm_zero]
        linarith [reach_pos (small e) c, reach_pos (small e) c']
    have h3 := (pi_norm_lt_iff
      (by linarith [reach_pos (small e) c, reach_pos (small e) c'] : (0 : ℝ) < _)).2 h2
    linarith

/-- The boxes of a marked embedding in the slices, with given factors. -/
def sliceBoxes (e : markedObj (n := n) h a ⟶ markedObj h b)
    (w : Fin a.down → Fin d → Ioc (0 : ℝ) 1) : a ⟶ b :=
  rectEmb (target e.1) (fun c => sliceRect h e (w c) c) (injective_sliceRect h e w)

/-- The boxes depend continuously on the embedding and the factors. -/
theorem continuous_sliceBoxes :
    Continuous fun q : (markedObj (n := n) h a ⟶ markedObj h b) ×
      (Fin a.down → Fin d → Ioc (0 : ℝ) 1) => sliceBoxes h q.1 q.2 := by
  refine continuous_rectEmb (fun c => (continuous_target c).comp
    ((continuous_val_marked h).comp continuous_fst)) fun c => Continuous.subtype_mk ?_ _
  have hr : Continuous fun q : (markedObj (n := n) h a ⟶ markedObj h b) ×
      (Fin a.down → Fin d → Ioc (0 : ℝ) 1) => (small q.1).1.2 c :=
    (continuous_subtype_val.comp ((continuous_radiusFactor h c).comp continuous_fst))
  exact (continuous_pi fun i => (continuous_subtype_val.comp ((continuous_apply i).comp
    ((continuous_apply c).comp continuous_snd))).mul hr).prodMk (continuous_pi fun i =>
      (continuous_apply _).comp ((continuous_centre c).comp
        ((continuous_val_marked h).comp continuous_fst)))

variable (a b)

/-- Extension by the identity in the normal coordinates, as a continuous map. -/
def sliceMap : C(a ⟶ b, markedObj (n := n) h a ⟶ markedObj h b) :=
  ⟨fun f => (sliceEmbedding h).map f, continuous_sliceEmbedding_map h a b⟩

/-- The homotopy inverse: the boxes with the small radii. -/
def sliceRetraction : C(markedObj (n := n) h a ⟶ markedObj h b, a ⟶ b) :=
  ⟨fun e => sliceBoxes h e fun _ _ => ⟨1, zero_lt_one, le_rfl⟩,
    (continuous_sliceBoxes h).comp (continuous_id.prodMk continuous_const)⟩

variable {a b}

/-- The linearisation at the centres is the extended box after a normal dilation. -/
theorem linearisedLast_eq (e : markedObj (n := n) h a ⟶ markedObj h b) :
    linearisedLast _ _ e = normalDilation h a (radiusFactor h e) ≫
      sliceMap h a b (sliceRetraction h a b e) := by
  have hrect : Emb1.IsRect ((extendEmb h (sliceRetraction h a b e)).comp
      (dilation (cubeUnion n a.down) (normalFactors (d := d) (radiusFactor h e))).1) :=
    IsRectPair.comp (dilation (cubeUnion n a.down) _).2
      (isRectPair_extend h (sliceRetraction h a b e).2)
  refine Subtype.ext (Emb1.eq_of_isRect_of_map_eq
    (isRect_linearised_of_eq_zero (small e) (p := lastStage) rfl) hrect
      (ContinuousMap.ext fun p => ?_))
  obtain ⟨c, y⟩ := p
  refine Prod.ext rfl (Subtype.ext (funext fun i => ?_))
  change linPoint (small e) lastStage c y.1 i = (cubeJoin
    ((sliceRect h e (fun _ => ⟨1, zero_lt_one, le_rfl⟩) c).apply
      (cubeRestrict h ((scaleRect (normalFactors (d := d) (radiusFactor h e) c)).apply y)))
    ((scaleRect (normalFactors (d := d) (radiusFactor h e) c)).apply y)).1 i
  rw [linPoint, slope_of_eq_zero _ _ (p := lastStage) rfl,
    show matrixAt (small e).1.1 c 0 lastStage.1.2 = 1 from matrixAt_zero _ _ _]
  change centre e.1 c i + (small e).1.2 c * y.1 i = pad (n := n) (fun j : Fin d =>
      1 * (small e).1.2 c * ((normalFactors (d := d) (radiusFactor h e) c (Fin.castLE h j) : ℝ) *
        y.1 (Fin.castLE h j) + 0) + centre e.1 c (Fin.castLE h j)) i +
    rest d n (fun j => (normalFactors (d := d) (radiusFactor h e) c j : ℝ) * y.1 j + 0) i
  by_cases hi : (i : ℕ) < d
  · simp [pad_apply, rest_apply, normalFactors, hi]
    ring
  · simp [pad_apply, rest_apply, normalFactors, hi, centre_mem_axis h e c i (not_lt.1 hi),
      radiusFactor]

/-- Extension after retraction is homotopic to the identity. -/
theorem homotopic_sliceMap_comp_retraction :
    ((sliceMap (n := n) h a b).comp (sliceRetraction h a b)).Homotopic
      (ContinuousMap.id _) := by
  obtain ⟨H⟩ := exists_homotopy_linearised (markedObj (n := n) h a) (markedObj h b)
  let ν : I × (markedObj (n := n) h a ⟶ markedObj h b) → Fin a.down → Ioc (0 : ℝ) 1 :=
    fun q c => ⟨(1 - (q.1 : ℝ)) + q.1 * (small q.2).1.2 c, by
      have h1 := ((small q.2).2 c).1
      refine ⟨?_, ?_⟩ <;> nlinarith [q.1.2.1, q.1.2.2]⟩
  have hν : Continuous ν := continuous_pi fun c => Continuous.subtype_mk
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).add
      ((continuous_subtype_val.comp continuous_fst).mul
        (continuous_subtype_val.comp ((continuous_radiusFactor h c).comp continuous_snd)))) _
  let K : ContinuousMap.Homotopy ((sliceMap (n := n) h a b).comp (sliceRetraction h a b))
      (linearisedLast _ _) :=
    { toFun := fun q => normalDilation h a (ν q) ≫ sliceMap h a b (sliceRetraction h a b q.2)
      continuous_toFun := (MarkedCubes.continuous_comp _ _ _).comp
        (((continuous_normalDilation h a).comp hν).prodMk
          ((map_continuous ((sliceMap h a b).comp (sliceRetraction h a b))).comp continuous_snd))
      map_zero_left := fun e => by
        have h0 : normalDilation (n := n) h a (ν (0, e)) = 𝟙 _ := Subtype.ext (by
          change (dilation (cubeUnion n a.down) _).1 = Emb1.id _
          have : normalFactors (d := d) (n := n) (ν (0, e)) =
              fun _ _ => ⟨1, zero_lt_one, le_rfl⟩ := by
            funext c i
            exact Subtype.ext (by
              unfold normalFactors
              split_ifs <;> simp [ν])
          exact (congrArg (fun w => (dilation (cubeUnion n a.down) w).1) this).trans
            (congrArg Subtype.val (dilation_one (cubeUnion n a.down))))
        rw [h0, Category.id_comp]
        rfl
      map_one_left := fun e => by
        rw [linearisedLast_eq h e]
        have : ν (1, e) = radiusFactor h e := funext fun c => Subtype.ext (by
          simp [ν, radiusFactor])
        rw [this] }
  exact ⟨K.trans H.symm⟩

/-- The factor of a rectilinear embedding on a cube and coordinate, read from its path. -/
def pathScale (f : a ⟶ b) (c : Fin a.down) (i : Fin d) : ℝ :=
  ((f.1.path ((c, origin), 1) : GLn d) : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) (Pi.single i 1) i

/-- A rectilinear embedding is on each cube the map with its centre and its factors. -/
theorem map_eq_pathScale (f : a ⟶ b) (c : Fin a.down) :
    (∀ i, pathScale f c i ∈ Ioc (0 : ℝ) 1) ∧ ∀ y : Cube d, (f.1.map (c, y)).1 = target f.1 c ∧
      ∀ i, (f.1.map (c, y)).2.1 i = pathScale f c i * y.1 i + centre f.1 c i := by
  obtain ⟨c', ρ, hρ⟩ := (isRectPair_iff.1 f.2).2 c
  have hs : ∀ i, pathScale f c i = ρ.scale i := fun i => by
    rw [pathScale, (hρ origin).2 1, Set.Icc.coe_one, RectMap.twist_apply_one]
    simp
  refine ⟨fun i => hs i ▸ ⟨ρ.scale_pos i,
    le_trans (le_add_of_nonneg_left (abs_nonneg _)) (ρ.2 i).2⟩, fun y => ⟨?_, fun i => ?_⟩⟩
  · rw [target, (hρ origin).1, (hρ y).1]
  · rw [hs, centre, (hρ origin).1, (hρ y).1, RectMap.apply_coe, RectMap.apply_coe]
    simp [origin]

/-- The factors of a rectilinear embedding are continuous. -/
theorem continuous_pathScale (c : Fin a.down) (i : Fin d) :
    Continuous fun f : a ⟶ b => pathScale f c i := by
  have h1 : Continuous fun f : a ⟶ b => f.1.path ((c, origin), 1) :=
    continuous_eval.comp (((Emb1.continuous_path _ _).comp continuous_subtype_val).prodMk
      continuous_const)
  exact (continuous_apply i).comp ((Units.continuous_val.comp h1).clm_apply continuous_const)

/-- Retraction after extension is homotopic to the identity. -/
theorem homotopic_retraction_comp_sliceMap :
    ((sliceRetraction (n := n) h a b).comp (sliceMap h a b)).Homotopic (ContinuousMap.id _) := by
  let w : I × (a ⟶ b) → Fin a.down → Fin d → Ioc (0 : ℝ) 1 := fun q c i =>
    ⟨(1 - (q.1 : ℝ)) + q.1 * pathScale q.2 c i, by
      have h1 := (map_eq_pathScale q.2 c).1 i
      refine ⟨?_, ?_⟩ <;> nlinarith [q.1.2.1, q.1.2.2, h1.1, h1.2]⟩
  let s : I × (a ⟶ b) → Fin a.down → Fin d → Ioc (0 : ℝ) 1 := fun q c _ =>
    ⟨(1 - (q.1 : ℝ)) + q.1 * (small (sliceMap (n := n) h a b q.2)).1.2 c, by
      have h1 := ((small (sliceMap (n := n) h a b q.2)).2 c).1
      refine ⟨?_, ?_⟩ <;> nlinarith [q.1.2.1, q.1.2.2]⟩
  let mid : C(a ⟶ b, a ⟶ b) :=
    { toFun := fun f => dilation a (s (1, f)) ≫ f
      continuous_toFun := by
        refine (CubeObj.continuous_comp _ _ _).comp (((continuous_dilation a).comp
          (continuous_pi fun c => continuous_pi fun _ => Continuous.subtype_mk ?_ _)).prodMk
            continuous_id)
        exact (continuous_const.sub continuous_const).add (continuous_const.mul
          (continuous_subtype_val.comp ((continuous_radiusFactor h c).comp
            (map_continuous (sliceMap (n := n) h a b))))) }
  let K₁ : ContinuousMap.Homotopy (ContinuousMap.id (a ⟶ b)) mid :=
    { toFun := fun q => dilation a (s q) ≫ q.2
      continuous_toFun := (CubeObj.continuous_comp _ _ _).comp
        (((continuous_dilation a).comp (continuous_pi fun c => continuous_pi fun _ =>
          Continuous.subtype_mk ((continuous_const.sub
            (continuous_subtype_val.comp continuous_fst)).add
              ((continuous_subtype_val.comp continuous_fst).mul
                (continuous_subtype_val.comp ((continuous_radiusFactor h c).comp
                  ((map_continuous (sliceMap (n := n) h a b)).comp continuous_snd))))) _)).prodMk
            continuous_snd)
      map_zero_left := fun f => by
        have : s (0, f) = fun _ _ => ⟨1, zero_lt_one, le_rfl⟩ := by
          funext c i
          exact Subtype.ext (by simp [s])
        rw [this, dilation_one, Category.id_comp]
        rfl
      map_one_left := fun _ => rfl }
  let K₂ : ContinuousMap.Homotopy ((sliceRetraction (n := n) h a b).comp (sliceMap h a b)) mid :=
    { toFun := fun q => sliceBoxes h (sliceMap (n := n) h a b q.2) (w q)
      continuous_toFun := (continuous_sliceBoxes h).comp
        (((map_continuous (sliceMap (n := n) h a b)).comp continuous_snd).prodMk
          (continuous_pi fun c => continuous_pi fun i => Continuous.subtype_mk
            ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).add
              ((continuous_subtype_val.comp continuous_fst).mul
                ((continuous_pathScale c i).comp continuous_snd))) _))
      map_zero_left := fun f => by
        have : w (0, f) = fun _ _ => ⟨1, zero_lt_one, le_rfl⟩ := by
          funext c i
          exact Subtype.ext (by simp [w])
        rw [this]
        rfl
      map_one_left := fun f => Subtype.ext (Emb1.eq_of_isRect_of_map_eq
        (sliceBoxes h _ _).2 (dilation a (s (1, f)) ≫ f).2 (ContinuousMap.ext fun p => by
          obtain ⟨c, y⟩ := p
          obtain ⟨-, hf⟩ := map_eq_pathScale f c
          have hz : cubeRestrict h (origin : Cube n) = origin := rfl
          refine Prod.ext ?_ (Subtype.ext (funext fun i => ?_))
          · exact ((hf _).1.trans (hf _).1.symm)
          · change (w (1, f) c i : ℝ) * (small (sliceMap (n := n) h a b f)).1.2 c * y.1 i +
              (cubeJoin (f.1.map (c, cubeRestrict h origin)).2 origin).1 (Fin.castLE h i) =
              (f.1.map (c, (scaleRect (s (1, f) c)).apply y)).2.1 i
            rw [(hf _).2, hz]
            change _ * _ * _ + ((pad (centre f.1 c) + rest d n (0 : Fin n → ℝ)) :
              Fin n → ℝ) (Fin.castLE h i) =
              pathScale f c i * ((s (1, f) c i : ℝ) * y.1 i + 0) + centre f.1 c i
            simp [pad_apply, w, s]
            ring)) }
  exact ⟨K₂.trans K₁.symm⟩

/-- **Marked pieces are little cubes.**  Extension by the identity in the normal coordinates is a
homotopy equivalence from rectilinear embeddings of unions of `d`-cubes to marked embeddings of
unions of marked cubes. -/
theorem exists_homotopyEquiv_sliceEmbedding :
    ∃ e : ContinuousMap.HomotopyEquiv (a ⟶ b) ((sliceEmbedding h).obj a ⟶ (sliceEmbedding h).obj b),
      ∀ f, e.toFun f = (sliceEmbedding h).map f :=
  ⟨⟨sliceMap h a b, sliceRetraction h a b, homotopic_retraction_comp_sliceMap h,
    homotopic_sliceMap_comp_retraction h⟩, fun _ => rfl⟩

end FieldTheoryResults.DefectTriple

end
