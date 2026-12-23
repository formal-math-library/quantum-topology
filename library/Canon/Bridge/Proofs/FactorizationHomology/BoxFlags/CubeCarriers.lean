import Canon.Bridge.Proofs.FactorizationHomology.BoxFlags.Deformation

/-!
# Assignments that carry the cubes model the space of flags

An assignment of maps that carries the tuple of cubes gives, in the frames of the roots, a flag
of shrunk cubes; a flag gives the assignment of the inclusions read in the parametrisations of
its boxes.  These are inverse homotopy equivalences.

## Main definitions

* `FactorizationHomology.BoxForest.carrierSpace`, with `BoxForest.carrierToSpace`.
* `FactorizationHomology.BoxForest.ofCarrier`: a carrier of the cubes with the half cubes.

## Main results

* `FactorizationHomology.BoxForest.exists_homotopyEquiv_carrierToSpace`
-/

open CategoryTheory Set Topology
open scoped unitInterval

noncomputable section

namespace FactorizationHomology

variable {n : ℕ} {ι : Type}

namespace BoxMap

theorem ofEndsMap_congr {l l' h h' : Fin n → ℝ} (hl : l = l') (hh : h = h')
    (p : ∀ i, l i < h i) (p' : ∀ i, l' i < h' i) : ofEndsMap l h p = ofEndsMap l' h' p' := by
  subst hl hh
  rfl

theorem lt_shrinkEnds {c : ℝ} (hc : 0 < c) {e : (Fin n → ℝ) × (Fin n → ℝ)} {i : Fin n}
    (h : e.1 i < e.2 i) : (shrinkEnds c e).1 i < (shrinkEnds c e).2 i := by
  have := mul_pos hc (half_pos (sub_pos.2 h))
  simp only [shrinkEnds]
  linarith

theorem shrinkEnds_le {c : ℝ} (hc : c ≤ 1) {e : (Fin n → ℝ) × (Fin n → ℝ)} {i : Fin n}
    (h : e.1 i ≤ e.2 i) : e.1 i ≤ (shrinkEnds c e).1 i ∧ (shrinkEnds c e).2 i ≤ e.2 i := by
  have := mul_le_mul_of_nonneg_right hc (div_nonneg (sub_nonneg.2 h) zero_le_two)
  rw [one_mul] at this
  simp only [shrinkEnds]
  constructor <;> linarith

end BoxMap

namespace BoxForest

variable (T : BoxForest ι)

/-- The tuple of cubes. -/
def cubes : Tuples n ι :=
  fun _ => BoxMap.cube n

variable (n) in
/-- The space of assignments that carry the cubes. -/
abbrev carrierSpace : TopCat.{0} :=
  TopCat.of (T.carriers (cubes (n := n) (ι := ι)))

/-- The inclusions of nested ends read in their parametrisations, with given values at roots. -/
def normalise (r : ι → BoxMap n) (e : ι → (Fin n → ℝ) × (Fin n → ℝ))
    (h : ∀ a i, (e a).1 i < (e a).2 i) (a : ι) : BoxMap n :=
  match T.parent a with
  | none => r a
  | some b => (BoxMap.ofEndsMap _ _ (h b))⁻¹ * BoxMap.ofEndsMap _ _ (h a)

theorem normalise_of_none (r : ι → BoxMap n) (e : ι → (Fin n → ℝ) × (Fin n → ℝ))
    (h : ∀ a i, (e a).1 i < (e a).2 i) {a : ι} (ha : T.parent a = none) :
    T.normalise r e h a = r a := by
  simp [normalise, ha]

theorem normalise_of_some (r : ι → BoxMap n) (e : ι → (Fin n → ℝ) × (Fin n → ℝ))
    (h : ∀ a i, (e a).1 i < (e a).2 i) {a b : ι} (hab : T.parent a = some b) :
    T.normalise r e h a =
      (BoxMap.ofEndsMap _ _ (h b))⁻¹ * BoxMap.ofEndsMap _ _ (h a) := by
  simp [normalise, hab]

/-- Nested ends with disjoint open boxes at siblings give an assignment that carries the
cubes. -/
theorem carries_normalise (r : ι → BoxMap n) (e : ι → (Fin n → ℝ) × (Fin n → ℝ))
    (h : ∀ a i, (e a).1 i < (e a).2 i)
    (hnest : ∀ a b, T.parent a = some b → ∀ i, (e b).1 i ≤ (e a).1 i ∧ (e a).2 i ≤ (e b).2 i)
    (hdisj : ∀ a a', T.Sibling a a' → a ≠ a' →
      Disjoint (RnBox.ofEnds _ _ (h a)).set (RnBox.ofEnds _ _ (h a')).set) :
    T.Carries cubes (T.normalise r e h) := by
  have key : ∀ {a b}, T.parent a = some b →
      (T.normalise r e h a).onBox (BoxMap.cube n) =
        (BoxMap.ofEndsMap _ _ (h b))⁻¹.onBox (RnBox.ofEnds _ _ (h a)) := fun {a b} hab => by
    rw [T.normalise_of_some r e h hab, BoxMap.onBox_mul, BoxMap.ofEndsMap_eq_ofBox _ _ (h a),
      BoxMap.onBox_cube]
  refine ⟨fun a b hab => ?_, fun a a' hs hne => ?_⟩
  · show (T.normalise r e h a).onBox (BoxMap.cube n) ≤ BoxMap.cube n
    have hb : (BoxMap.ofEndsMap _ _ (h b))⁻¹.onBox (RnBox.ofEnds _ _ (h b)) = BoxMap.cube n := by
      conv_lhs => arg 2; rw [← BoxMap.onBox_cube (RnBox.ofEnds _ _ (h b))]
      rw [← BoxMap.onBox_mul, BoxMap.ofEndsMap_eq_ofBox, inv_mul_cancel, BoxMap.onBox_one]
    refine (key hab).trans_le ((?_ : _ ≤ _).trans_eq hb)
    rw [BoxMap.onBox_le_iff, RnBox.le_iff]
    simpa using hnest a b hab
  · obtain ⟨b, hb, hb'⟩ := hs
    show Disjoint ((T.normalise r e h a).onBox (BoxMap.cube n)).set
      ((T.normalise r e h a').onBox (BoxMap.cube n)).set
    rw [key hb, key hb', BoxMap.disjoint_onBox_iff]
    exact hdisj a a' ⟨b, hb, hb'⟩ hne

theorem continuous_normalise {X : Type*} [TopologicalSpace X] {r : X → ι → BoxMap n}
    {e : X → ι → (Fin n → ℝ) × (Fin n → ℝ)} (h : ∀ x a i, (e x a).1 i < (e x a).2 i)
    (hr : Continuous r) (he : Continuous e) :
    Continuous fun x => T.normalise (r x) (e x) (h x) := by
  refine continuous_pi fun a => ?_
  have hmap : ∀ c, Continuous fun x => BoxMap.ofEndsMap _ _ (h x c) := fun c => by
    have hl : ∀ i, Continuous fun x => (e x c).1 i := fun i =>
      (continuous_apply i).comp (continuous_fst.comp ((continuous_apply c).comp he))
    have hh : ∀ i, Continuous fun x => (e x c).2 i := fun i =>
      (continuous_apply i).comp (continuous_snd.comp ((continuous_apply c).comp he))
    exact BoxMap.continuous_of_coeff
      (continuous_pi fun i => ((hh i).sub (hl i)).div_const 2)
      (continuous_pi fun i => ((hl i).add (hh i)).div_const 2)
  cases hp : T.parent a with
  | none =>
    simp only [T.normalise_of_none _ _ _ hp]
    exact (continuous_apply a).comp hr
  | some b =>
    simp only [T.normalise_of_some _ _ _ hp]
    exact BoxMap.continuous_mul.comp ((BoxMap.continuous_inv.comp (hmap b)).prodMk (hmap a))

theorem set_ofEnds_subset_closedSet {e : (Fin n → ℝ) × (Fin n → ℝ)} (h : ∀ i, e.1 i < e.2 i) :
    (RnBox.ofEnds _ _ h).set ⊆ RnBox.closedSet e := fun x hx => by
  have hx' := RnBox.mem_set.1 hx
  simp only [RnBox.lo_ofEnds, RnBox.hi_ofEnds] at hx'
  exact ⟨fun i => (hx' i).1.le, fun i => (hx' i).2.le⟩

/-- The inclusions of a flag in the space of flags read in the parametrisations. -/
def spaceToCarrier : C((T.freeShape n).top, T.carrierSpace n) :=
  ⟨fun e => ⟨T.normalise 1 e.1 e.2.1, T.carries_normalise 1 e.1 e.2.1 e.2.2.1
    fun a a' hs hne => (e.2.2.2.1 a a' hs hne).mono (set_ofEnds_subset_closedSet _)
      (set_ofEnds_subset_closedSet _)⟩,
    (T.continuous_normalise (fun e : (T.freeShape n).top => e.2.1) continuous_const
      continuous_subtype_val).subtype_mk _⟩

/-- A tuple shrunk by a factor less than one lies inside it. -/
theorem shrink_mem_inside {c : ℝ} (hc : 0 < c) (hc' : c < 1) (z : Tuples n ι) :
    (fun a => BoxMap.shrinkEnds c ((z a).lo, (z a).hi)) ∈ inside z := fun a i => by
  have := mul_lt_mul_of_pos_right hc' (half_pos (sub_pos.2 ((z a).lo_lt_hi i)))
  refine ⟨?_, BoxMap.lt_shrinkEnds hc ((z a).lo_lt_hi i), ?_⟩ <;>
    · simp only [BoxMap.shrinkEnds]
      linarith

/-- A carrier of the cubes with the cubes of half the size is a point of the space of cells. -/
def ofCarrier : C(T.carrierSpace n, T.cellSpace n) :=
  ⟨fun A => ⟨((A.1 : ι → BoxMap n), fun _ => BoxMap.shrinkEnds (1 / 2) (BoxMap.cubeEnds n)),
    cubes, A.2, shrink_mem_inside one_half_pos one_half_lt_one cubes⟩,
    (continuous_subtype_val.prodMk continuous_const).subtype_mk _⟩

theorem toFun_apply_lt {g : BoxMap n} {e : (Fin n → ℝ) × (Fin n → ℝ)} {i : Fin n}
    (h : e.1 i < e.2 i) : (g.onEnds e).1 i < (g.onEnds e).2 i :=
  (g.toFun_lt_iff i).2 h

/-- The cubes in the frames of the roots. -/
def rootCubes (A : ι → BoxMap n) (a : ι) : (Fin n → ℝ) × (Fin n → ℝ) :=
  (T.toRoot A a).onEnds (BoxMap.cubeEnds n)

theorem rootCubes_nested {A : ι → BoxMap n} (hA : T.Carries cubes A) (a b : ι)
    (hab : T.parent a = some b) :
    (T.rootCubes A b).1 ≤ (T.rootCubes A a).1 ∧ (T.rootCubes A a).2 ≤ (T.rootCubes A b).2 := by
  have h := (T.isFlag_toRoot hA).le a b hab
  rw [RnBox.le_iff] at h
  simp only [cubes, BoxMap.lo_onBox, BoxMap.hi_onBox] at h
  exact ⟨fun i => (h i).1, fun i => (h i).2⟩

theorem lt_rootCubes (A : ι → BoxMap n) (a : ι) (i : Fin n) :
    (T.rootCubes A a).1 i < (T.rootCubes A a).2 i :=
  toFun_apply_lt ((BoxMap.cube n).lo_lt_hi i)

/-- The gauge of a flag against the composites of its inclusions: constant along edges. -/
def gauge (e : (T.freeShape n).top) (a : ι) : BoxMap n :=
  BoxMap.ofEndsMap _ _ (e.2.1 a) * (T.toRoot (T.spaceToCarrier e).1 a)⁻¹

theorem gauge_parent (e : (T.freeShape n).top) {a b : ι} (hab : T.parent a = some b) :
    T.gauge e a = T.gauge e b := by
  unfold gauge
  rw [T.toRoot_eq_mul _ hab]
  show _ * (_ * T.normalise 1 e.1 e.2.1 a)⁻¹ = _
  rw [T.normalise_of_some _ _ _ hab]
  group

theorem continuous_gauge (a : ι) : Continuous fun e : (T.freeShape n).top => T.gauge e a := by
  have hl : Continuous fun e : (T.freeShape n).top => (e.1 a).1 :=
    continuous_fst.comp ((continuous_apply a).comp continuous_subtype_val)
  have hh : Continuous fun e : (T.freeShape n).top => (e.1 a).2 :=
    continuous_snd.comp ((continuous_apply a).comp continuous_subtype_val)
  exact BoxMap.continuous_mul.comp
    ((BoxMap.continuous_of_coeff
      (continuous_pi fun i => (((continuous_apply i).comp hh).sub
        ((continuous_apply i).comp hl)).div_const 2)
      (continuous_pi fun i => (((continuous_apply i).comp hl).add
        ((continuous_apply i).comp hh)).div_const 2)).prodMk
      (BoxMap.continuous_inv.comp ((T.continuous_toRoot a).comp
        (continuous_subtype_val.comp T.spaceToCarrier.continuous))))

/-- The motion of the frame of each index towards the identity. -/
def frame (s : I) (e : (T.freeShape n).top) (a : ι) : BoxMap n :=
  BoxMap.lerp 1 (T.gauge e a) s * (T.gauge e a)⁻¹

theorem frame_parent (s : I) (e : (T.freeShape n).top) {a b : ι} (hab : T.parent a = some b) :
    T.frame s e a = T.frame s e b := by
  simp only [frame, T.gauge_parent e hab]

variable [Fintype ι]

/-- Hulls of tuples inside nested ones lie inside these. -/
theorem hull_le_of_nested {q k : ι → (Fin n → ℝ) × (Fin n → ℝ)}
    (hk : ∀ a b, T.parent a = some b → (k b).1 ≤ (k a).1 ∧ (k a).2 ≤ (k b).2)
    (h : ∀ a, (k a).1 ≤ (q a).1 ∧ (q a).2 ≤ (k a).2) (b : ι) :
    (k b).1 ≤ (T.hull q b).1 ∧ (T.hull q b).2 ≤ (k b).2 := by
  have e := congrFun (T.hull_of_nested hk) b
  refine ⟨?_, ?_⟩
  · rw [← congrArg Prod.fst e]
    exact Finset.le_inf' (T.nonempty_below b) _ fun a ha =>
      (T.fst_hull_le k (T.mem_below.1 ha)).trans (h a).1
  · rw [← congrArg Prod.snd e]
    exact Finset.sup'_le (T.nonempty_below b) _ fun a ha =>
      (h a).2.trans (T.le_snd_hull k (T.mem_below.1 ha))

theorem hull_lt {q : ι → (Fin n → ℝ) × (Fin n → ℝ)} (h : ∀ a i, (q a).1 i < (q a).2 i) (a : ι)
    (i : Fin n) : (T.hull q a).1 i < (T.hull q a).2 i :=
  (T.fst_hull_le q .refl i).trans_lt ((h a i).trans_le (T.le_snd_hull q .refl i))

/-- The hull of the shrunk cubes in the frames of the roots. -/
def carrierToSpace : C(T.carrierSpace n, (T.freeShape n).top) :=
  T.toSpace.comp T.ofCarrier

/-- The factor by which cubes are shrunk on the way. -/
def factor (s : I) : ℝ :=
  (1 + (s : ℝ)) / 2

theorem factor_pos (s : I) : 0 < factor s := by
  unfold factor
  linarith [s.2.1]

theorem factor_le_one (s : I) : factor s ≤ 1 := by
  unfold factor
  linarith [s.2.2]

@[simp] theorem factor_zero : factor 0 = 1 / 2 := by simp [factor]

@[simp] theorem factor_one : factor 1 = 1 := by norm_num [factor]

theorem continuous_factor : Continuous factor :=
  (continuous_const.add continuous_subtype_val).div_const 2

theorem lt_shrunkRootCubes (s : I) (A : ι → BoxMap n) (a : ι) (i : Fin n) :
    (T.hull (fun b => BoxMap.shrinkEnds (factor s) (T.rootCubes A b)) a).1 i <
      (T.hull (fun b => BoxMap.shrinkEnds (factor s) (T.rootCubes A b)) a).2 i :=
  T.hull_lt (fun b i => BoxMap.lt_shrinkEnds (factor_pos s) (T.lt_rootCubes A b i)) a i

/-- The deformation of the carriers of the cubes. -/
def carrierDeform (x : I × T.carrierSpace n) : T.carrierSpace n :=
  ⟨T.normalise (mapsPath x.1 x.2.1)
      (T.hull fun b => BoxMap.shrinkEnds (factor x.1) (T.rootCubes x.2.1 b))
      (T.lt_shrunkRootCubes x.1 x.2.1), by
    refine T.carries_normalise _ _ _ (fun a b hab i =>
      ⟨(T.hull_nested _ hab).1 i, (T.hull_nested _ hab).2 i⟩) fun a a' hs hne => ?_
    have hsub : ∀ c, (RnBox.ofEnds _ _ (T.lt_shrunkRootCubes x.1 x.2.1 c)).set ⊆
        ((T.toRoot x.2.1 c).onBox (BoxMap.cube n)).set := fun c => RnBox.set_mono (by
      have h := T.hull_le_of_nested (T.rootCubes_nested x.2.2)
        (q := fun b => BoxMap.shrinkEnds (factor x.1) (T.rootCubes x.2.1 b))
        (fun b => ⟨fun i => (BoxMap.shrinkEnds_le (factor_le_one _) (T.lt_rootCubes _ b i).le).1,
          fun i => (BoxMap.shrinkEnds_le (factor_le_one _) (T.lt_rootCubes _ b i).le).2⟩) c
      intro i
      simp only [RnBox.lo_ofEnds, RnBox.hi_ofEnds, BoxMap.lo_onBox, BoxMap.hi_onBox]
      exact ⟨h.1 i, h.2 i⟩)
    exact ((T.isFlag_toRoot x.2.2).disjoint a a' hs hne).mono (hsub a) (hsub a')⟩

theorem continuous_shrunkRootCubes : Continuous fun x : I × T.carrierSpace n =>
    T.hull fun b => BoxMap.shrinkEnds (factor x.1) (T.rootCubes x.2.1 b) :=
  T.continuous_hull.comp (continuous_pi fun b => BoxMap.continuous_shrinkEnds.comp
    ((continuous_factor.comp continuous_fst).prodMk (BoxMap.continuous_onEnds.comp
      (((T.continuous_toRoot b).comp (continuous_subtype_val.comp continuous_snd)).prodMk
        continuous_const))))

theorem continuous_carrierDeform : Continuous (T.carrierDeform (n := n)) :=
  (T.continuous_normalise (fun x : I × T.carrierSpace n => T.lt_shrunkRootCubes x.1 x.2.1)
    (continuous_pi fun a => BoxMap.continuous_lerp.comp (continuous_fst.prodMk
      (continuous_const.prodMk ((continuous_apply a).comp
        (continuous_subtype_val.comp continuous_snd)))))
    T.continuous_shrunkRootCubes).subtype_mk _

theorem carrierDeform_zero (A : T.carrierSpace n) :
    T.carrierDeform (0, A) = T.spaceToCarrier (T.carrierToSpace A) := by
  have h : T.hull (fun b => BoxMap.shrinkEnds (factor 0) (T.rootCubes A.1 b)) =
      (T.carrierToSpace A).1 := by
    refine congrArg T.hull (funext fun b => ?_)
    simp [rootEnds, ofCarrier, rootCubes, BoxMap.onEnds_shrinkEnds]
  refine Subtype.ext (funext fun a => ?_)
  show T.normalise (mapsPath (0 : I) A.1) _ _ a = T.normalise 1 (T.carrierToSpace A).1 _ a
  cases hp : T.parent a with
  | none =>
    rw [T.normalise_of_none _ _ _ hp, T.normalise_of_none _ _ _ hp]
    exact BoxMap.lerp_zero _ _
  | some b =>
    rw [T.normalise_of_some _ _ _ hp, T.normalise_of_some _ _ _ hp]
    exact congrArg₂ (·⁻¹ * ·)
      (BoxMap.ofEndsMap_congr (congrArg Prod.fst (congrFun h b))
        (congrArg Prod.snd (congrFun h b)) _ _)
      (BoxMap.ofEndsMap_congr (congrArg Prod.fst (congrFun h a))
        (congrArg Prod.snd (congrFun h a)) _ _)

theorem carrierDeform_one (A : T.carrierSpace n) : T.carrierDeform (1, A) = A := by
  refine Subtype.ext (funext fun a => ?_)
  show T.normalise (mapsPath (1 : I) A.1) _ _ a = A.1 a
  have h : T.hull (fun b => BoxMap.shrinkEnds (factor 1) (T.rootCubes A.1 b)) =
      T.rootCubes A.1 := by
    simp only [factor_one, BoxMap.shrinkEnds_one]
    exact T.hull_of_nested (T.rootCubes_nested A.2)
  have hP : ∀ (c : ι) p, BoxMap.ofEndsMap
      (T.hull (fun b => BoxMap.shrinkEnds (factor 1) (T.rootCubes A.1 b)) c).1
      (T.hull (fun b => BoxMap.shrinkEnds (factor 1) (T.rootCubes A.1 b)) c).2 p =
        T.toRoot A.1 c := fun c p => by
    refine (BoxMap.ofEndsMap_congr (congrArg Prod.fst (congrFun h c))
      (congrArg Prod.snd (congrFun h c)) p (T.lt_rootCubes A.1 c)).trans ?_
    refine ((BoxMap.ofEndsMap_onEnds (T.toRoot A.1 c) _ _ (BoxMap.cube n).lo_lt_hi _).trans ?_)
    rw [show BoxMap.ofEndsMap _ _ (BoxMap.cube n).lo_lt_hi = (1 : BoxMap n) by
      ext i <;> simp [BoxMap.ofEndsMap, BoxMap.lo_cube, BoxMap.hi_cube], mul_one]
  cases hp : T.parent a with
  | none =>
    rw [T.normalise_of_none _ _ _ hp]
    exact BoxMap.lerp_one _ _
  | some b =>
    rw [T.normalise_of_some _ _ _ hp, hP, hP, T.toRoot_eq_mul _ hp]
    exact inv_mul_cancel_left _ _

/-- The deformation of the space of flags. -/
def spaceDeform (x : I × (T.freeShape n).top) : (T.freeShape n).top :=
  ⟨T.hull fun a => (T.frame x.1 x.2 a).onEnds (BoxMap.shrinkEnds (factor x.1) (x.2.1 a)), by
    obtain ⟨s, e⟩ := x
    have hk : ∀ a b, T.parent a = some b →
        ((T.frame s e b).onEnds (e.1 b)).1 ≤ ((T.frame s e a).onEnds (e.1 a)).1 ∧
          ((T.frame s e a).onEnds (e.1 a)).2 ≤ ((T.frame s e b).onEnds (e.1 b)).2 :=
      fun a b hab => by
        rw [T.frame_parent s e hab]
        exact ⟨fun i => ((T.frame s e b).toFun_le_iff i).2 (e.2.2.1 a b hab i).1,
          fun i => ((T.frame s e b).toFun_le_iff i).2 (e.2.2.1 a b hab i).2⟩
    have hle := T.hull_le_of_nested hk
      (q := fun a => (T.frame s e a).onEnds (BoxMap.shrinkEnds (factor s) (e.1 a)))
      fun a => ⟨fun i => ((T.frame s e a).toFun_le_iff i).2
          (BoxMap.shrinkEnds_le (factor_le_one s) (e.2.1 a i).le).1,
        fun i => ((T.frame s e a).toFun_le_iff i).2
          (BoxMap.shrinkEnds_le (factor_le_one s) (e.2.1 a i).le).2⟩
    refine ⟨T.hull_lt fun a i => toFun_apply_lt (BoxMap.lt_shrinkEnds (factor_pos s) (e.2.1 a i)),
      fun a b hab i => ⟨(T.hull_nested _ hab).1 i, (T.hull_nested _ hab).2 i⟩,
      fun a a' hs hne => ?_, fun _ => subset_univ _⟩
    obtain ⟨b, hb, hb'⟩ := hs
    have hd := BoxMap.disjoint_closedSet_onEnds (T.frame s e b)
      (e.2.2.2.1 a a' ⟨b, hb, hb'⟩ hne)
    refine hd.mono ?_ ?_
    · rw [← T.frame_parent s e hb]
      exact Icc_subset_Icc (hle a).1 (hle a).2
    · rw [← T.frame_parent s e hb']
      exact Icc_subset_Icc (hle a').1 (hle a').2⟩

theorem continuous_spaceDeform : Continuous (T.spaceDeform (n := n)) :=
  (T.continuous_hull.comp (continuous_pi fun a => BoxMap.continuous_onEnds.comp
    ((BoxMap.continuous_mul.comp
      ((BoxMap.continuous_lerp.comp (continuous_fst.prodMk
        (continuous_const.prodMk ((T.continuous_gauge a).comp continuous_snd)))).prodMk
        (BoxMap.continuous_inv.comp ((T.continuous_gauge a).comp continuous_snd)))).prodMk
      (BoxMap.continuous_shrinkEnds.comp ((continuous_factor.comp continuous_fst).prodMk
        ((continuous_apply a).comp (continuous_subtype_val.comp continuous_snd))))))).subtype_mk _

theorem spaceDeform_zero (e : (T.freeShape n).top) :
    T.spaceDeform (0, e) = T.carrierToSpace (T.spaceToCarrier e) := by
  refine Subtype.ext (congrArg T.hull (funext fun a => ?_))
  show (T.frame 0 e a).onEnds (BoxMap.shrinkEnds (factor 0) (e.1 a)) =
    (T.toRoot (T.spaceToCarrier e).1 a).onEnds (BoxMap.shrinkEnds (1 / 2) (BoxMap.cubeEnds n))
  have he : (BoxMap.ofEndsMap _ _ (e.2.1 a)).onEnds (BoxMap.cubeEnds n) = e.1 a :=
    BoxMap.ofEndsMap_onEnds_cubeEnds _ _ _
  conv_lhs => rw [← he]
  rw [factor_zero, ← BoxMap.onEnds_shrinkEnds, ← BoxMap.onEnds_mul, frame, gauge,
    BoxMap.lerp_zero]
  congr 1
  group

theorem spaceDeform_one (e : (T.freeShape n).top) : T.spaceDeform (1, e) = e := by
  refine Subtype.ext ?_
  show T.hull (fun a => (T.frame 1 e a).onEnds (BoxMap.shrinkEnds (factor 1) (e.1 a))) = e.1
  simp only [frame, BoxMap.lerp_one, mul_inv_cancel, BoxMap.onEnds_one, factor_one,
    BoxMap.shrinkEnds_one]
  exact T.hull_of_nested fun a b hab =>
    ⟨fun i => (e.2.2.1 a b hab i).1, fun i => (e.2.2.1 a b hab i).2⟩

variable (n) in
/-- The carriers of the cubes are homotopy equivalent to the space of flags. -/
theorem exists_homotopyEquiv_carrierToSpace :
    ∃ e : ContinuousMap.HomotopyEquiv (T.carrierSpace n) (T.freeShape n).top,
      e.toFun = T.carrierToSpace :=
  ⟨{ toFun := T.carrierToSpace
     invFun := T.spaceToCarrier
     left_inv := ⟨{ toFun := T.carrierDeform
                    continuous_toFun := T.continuous_carrierDeform
                    map_zero_left := T.carrierDeform_zero
                    map_one_left := T.carrierDeform_one }⟩
     right_inv := ⟨{ toFun := T.spaceDeform
                     continuous_toFun := T.continuous_spaceDeform
                     map_zero_left := T.spaceDeform_zero
                     map_one_left := T.spaceDeform_one }⟩ }, rfl⟩

end BoxForest

end FactorizationHomology
