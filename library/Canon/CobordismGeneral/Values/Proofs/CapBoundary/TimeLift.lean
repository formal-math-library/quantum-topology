import Canon.CobordismLow.Structured.Proofs.Opens.Fields
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.TangentCone
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.TotalTangent
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.Transport
import Canon.Other.Proofs.Lemmas.HigherCategory.Manifold.SmoothAlongFibres

/-!
# A multiple of the first position as one of the times

Where a family of bordisms has one time zero, a multiple of the first position may be written
there instead: the ambient space is sheared and the sheared family cut to the box of a grid, so
only transversality to the new intervals is asked.  The factor may move with the parameter, so
this also joins a family to its sheared one.

## Main definitions

* `CobordismGeneral.Values.liftTime r c`: the shear of the ambient space.
* `CobordismGeneral.Values.IsLiftable`: the conditions on a family and a grid.
* `CobordismGeneral.Values.liftFamily`, `liftStructured`: the sheared families.

## Main results

* `CobordismGeneral.Values.liftStructured_reindex`: reindexing.
* `CobordismGeneral.Values.mapValue_liftStructured`: change of values.
-/

open CategoryTheory Set Canon Canon.Bordism
open CobordismLow.Opens (value basePoint)
open scoped ContDiff Topology

noncomputable section

namespace CobordismGeneral.Values

variable {n m : ℕ} {k k' : Fin n → ℕ} {a : SimplexCategory} (r : Fin n)

/-- The ambient space sheared by a multiple of the first position in one time. -/
def liftTime (c : ℝ) : Ambient n →L[ℝ] Ambient n :=
  ContinuousLinearMap.id ℝ _ + c • ((ContinuousLinearMap.inr ℝ (ℕ → ℝ) (Fin n → ℝ)).comp
    ((ContinuousLinearMap.single ℝ (fun _ : Fin n ↦ ℝ) r).comp
      ((ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.fst ℝ (ℕ → ℝ) (Fin n → ℝ)))))

/-- The shear keeps the positions. -/
@[simp]
theorem liftTime_fst (c : ℝ) (e : Ambient n) : (liftTime r c e).1 = e.1 := by
  simp [liftTime]

/-- The times after the shear. -/
theorem liftTime_snd (c : ℝ) (e : Ambient n) :
    (liftTime r c e).2 = e.2 + Pi.single r (c * e.1 0) := by
  simp [liftTime, ← Pi.single_smul']

/-- The sheared time. -/
@[simp]
theorem liftTime_snd_self (c : ℝ) (e : Ambient n) :
    (liftTime r c e).2 r = e.2 r + c * e.1 0 := by
  simp [liftTime_snd]

/-- The other times stay. -/
theorem liftTime_snd_of_ne (c : ℝ) (e : Ambient n) {i : Fin n} (h : i ≠ r) :
    (liftTime r c e).2 i = e.2 i := by
  simp [liftTime_snd, h]

/-- Shears add up. -/
theorem liftTime_liftTime (c d : ℝ) (e : Ambient n) :
    liftTime r c (liftTime r d e) = liftTime r (c + d) e := by
  refine Prod.ext (by simp) ?_
  rw [liftTime_snd, liftTime_snd, liftTime_snd, liftTime_fst, add_mul, Pi.single_add]
  abel

/-- The shear by zero is the identity. -/
@[simp]
theorem liftTime_zero (e : Ambient n) : liftTime r 0 e = e := by
  simp [liftTime]

/-- The opposite shear undoes a shear. -/
theorem liftTime_neg (c : ℝ) (e : Ambient n) : liftTime r (-c) (liftTime r c e) = e := by
  rw [liftTime_liftTime, neg_add_cancel, liftTime_zero]

/-- A shear undoes the opposite one. -/
theorem liftTime_neg' (c : ℝ) (e : Ambient n) : liftTime r c (liftTime r (-c) e) = e := by
  rw [liftTime_liftTime, add_neg_cancel, liftTime_zero]

/-- The shears are injective. -/
theorem injective_liftTime (c : ℝ) : Function.Injective (liftTime r c) :=
  Function.LeftInverse.injective (liftTime_neg r c)

/-- The shear is continuous in the factor and the vector. -/
theorem continuous_liftTime : Continuous fun q : ℝ × Ambient n ↦ liftTime r q.1 q.2 := by
  have e : (fun q : ℝ × Ambient n ↦ liftTime r q.1 q.2) = fun q ↦
      (q.2.1, q.2.2 + (Pi.single r (q.1 * q.2.1 0) : Fin n → ℝ)) :=
    funext fun q ↦ Prod.ext (liftTime_fst r _ _) (liftTime_snd r _ _)
  rw [e]
  exact (by fun_prop : Continuous fun q : ℝ × Ambient n ↦ q.2.1).prodMk
    ((by fun_prop : Continuous fun q : ℝ × Ambient n ↦ q.2.2).add
      ((continuous_single (A := fun _ : Fin n ↦ ℝ) r).comp (by fun_prop)))

variable {l : ℕ}

/-- The shear of points, the factor moving with the parameter. -/
def liftPoint (c : C(TopologicalSimplex l, ℝ)) (p : Point n l) : Point n l :=
  (liftTime r (c p.2) p.1, p.2)

/-- The shear of points is continuous. -/
theorem continuous_liftPoint (c : C(TopologicalSimplex l, ℝ)) : Continuous (liftPoint r c) :=
  ((continuous_liftTime r).comp ((c.continuous.comp continuous_snd).prodMk continuous_fst)).prodMk
    continuous_snd

/-- The opposite shear of points undoes a shear. -/
theorem liftPoint_neg (c : C(TopologicalSimplex l, ℝ)) (p : Point n l) :
    liftPoint r (-c) (liftPoint r c p) = p :=
  Prod.ext (liftTime_neg r _ _) rfl

/-- A shear of points undoes the opposite one. -/
theorem liftPoint_neg' (c : C(TopologicalSimplex l, ℝ)) (p : Point n l) :
    liftPoint r c (liftPoint r (-c) p) = p :=
  Prod.ext (liftTime_neg' r _ _) rfl

/-- The sheared points of a set are those which the opposite shear takes into it. -/
theorem image_liftPoint (c : C(TopologicalSimplex l, ℝ)) (M : Set (Point n l)) :
    liftPoint r c '' M = liftPoint r (-c) ⁻¹' M :=
  congrFun (Set.image_eq_preimage_of_inverse (liftPoint_neg r c) (liftPoint_neg' r c)) M

/-- Vertical tangent spaces of sheared sets are sheared. -/
theorem verticalTangent_liftPoint (c : C(TopologicalSimplex l, ℝ)) (M : Set (Point n l))
    (p : Point n l) :
    verticalTangent (liftPoint r (-c) ⁻¹' M) p =
      (verticalTangent M (liftPoint r (-c) p)).map
        (liftTime r (c p.2) : Ambient n →ₗ[ℝ] Ambient n) := by
  have hfib : fibre (liftPoint r (-c) ⁻¹' M) p.2 = liftTime r (c p.2) '' fibre M p.2 := by
    rw [Set.image_eq_preimage_of_inverse (liftTime_neg r _) (liftTime_neg' r _)]
    rfl
  rw [verticalTangent, verticalTangent, Submodule.map_span, hfib,
    show p.1 = liftTime r (c p.2) (liftPoint r (-c) p).1 from (liftTime_neg' r _ _).symm,
    tangentConeAt_image (liftTime r (c p.2)) (liftTime r (-c p.2)) (liftTime_neg r _)]
  rfl

/-- Cutting to an open set keeps the vertical tangent spaces at its points. -/
theorem verticalTangent_inter_of_mem (M : Set (Point n l)) {U : Set (Point n l)} (hU : IsOpen U)
    {p : Point n l} (hp : p ∈ U) : verticalTangent (M ∩ U) p = verticalTangent M p :=
  verticalTangent_eq_of_eventually (M' := M ∩ U) (c := fun s ↦ s)
    ((hU.eventually_mem hp).mono fun _ hq ↦ and_iff_left hq)

/-- The shear on finitely many coordinates, of which the first is one. -/
def liftChart {N : ℕ} (hN : 0 < N) (c : ℝ) :
    (Fin N → ℝ) × (Fin n → ℝ) →L[ℝ] (Fin N → ℝ) × (Fin n → ℝ) :=
  ContinuousLinearMap.id ℝ _ + c • ((ContinuousLinearMap.inr ℝ (Fin N → ℝ) (Fin n → ℝ)).comp
    ((ContinuousLinearMap.single ℝ (fun _ : Fin n ↦ ℝ) r).comp
      ((ContinuousLinearMap.proj ⟨0, hN⟩).comp
        (ContinuousLinearMap.fst ℝ (Fin N → ℝ) (Fin n → ℝ)))))

/-- The shear on coordinates by its two components. -/
theorem liftChart_apply {N : ℕ} (hN : 0 < N) (c : ℝ) (q : (Fin N → ℝ) × (Fin n → ℝ)) :
    liftChart r hN c q = (q.1, q.2 + Pi.single r (c * q.1 ⟨0, hN⟩)) := by
  refine Prod.ext ?_ ?_ <;> simp [liftChart, ← Pi.single_smul']

/-- The shear of the coordinates, over the parameters. -/
def liftCharts {N : ℕ} (hN : 0 < N) (c : C(TopologicalSimplex l, ℝ)) :
    ((Fin N → ℝ) × (Fin n → ℝ)) × TopologicalSimplex l ≃ₜ
      ((Fin N → ℝ) × (Fin n → ℝ)) × TopologicalSimplex l where
  toFun q := (liftChart r hN (c q.2) q.1, q.2)
  invFun q := (liftChart r hN (-c q.2) q.1, q.2)
  left_inv q := by simp [liftChart_apply, Pi.single_neg]
  right_inv q := by simp [liftChart_apply, Pi.single_neg]
  continuous_toFun := by
    simp only [liftChart_apply]
    exact ((continuous_fst.comp continuous_fst).prodMk ((continuous_snd.comp continuous_fst).add
      ((continuous_single (A := fun _ : Fin n ↦ ℝ) r).comp
        ((c.continuous.comp continuous_snd).mul (by fun_prop))))).prodMk continuous_snd
  continuous_invFun := by
    simp only [liftChart_apply]
    exact ((continuous_fst.comp continuous_fst).prodMk ((continuous_snd.comp continuous_fst).add
      ((continuous_single (A := fun _ : Fin n ↦ ℝ) r).comp
        ((c.continuous.comp continuous_snd).neg.mul (by fun_prop))))).prodMk continuous_snd

/-- The shear of the coordinates is smooth along the fibres. -/
theorem isSmoothAlongFibres_liftChart {N : ℕ} (hN : 0 < N) {P : Type} [TopologicalSpace P]
    {φ : P → ℝ} (hφ : Continuous φ) (U : Set (((Fin N → ℝ) × (Fin n → ℝ)) × P)) :
    IsSmoothAlongFibres (fun q ↦ liftChart r hN (φ q.2) q.1) U := by
  refine IsSmoothAlongFibres.of_contDiff_param
    (g := fun z : ((Fin N → ℝ) × (Fin n → ℝ)) × ℝ ↦ liftChart r hN z.2 z.1) ?_ hφ U
  simp only [liftChart_apply]
  exact (contDiff_fst.comp contDiff_fst).prodMk ((contDiff_snd.comp contDiff_fst).add
    ((ContinuousLinearMap.single ℝ (fun _ : Fin n ↦ ℝ) r).contDiff.comp
      (contDiff_snd.mul ((contDiff_apply ℝ ℝ _).comp (contDiff_fst.comp contDiff_fst)))))

/-- A family may be sheared into a grid: the time is zero, times over the box lie over the old
box with zero for that time, and where the sheared times lie over the box the sheared tangent
spaces surject onto the last times over the intervals. -/
structure IsLiftable (σ : BordismFamily n m k a.len) (J : IntervalGrid k' a.len)
    (c : C(TopologicalSimplex a.len, ℝ)) : Prop where
  /-- The time is zero. -/
  time_eq_zero : ∀ p ∈ σ.total, p.1.2 r = 0
  /-- With zero for the time the box lies in the old one. -/
  update_mem_box : ∀ q ∈ J.box, (Function.update q.1 r 0, q.2) ∈ σ.intervals.box
  /-- The sheared tangent spaces surject onto the last times over the intervals. -/
  submersive : ∀ p ∈ σ.total, timeParam (liftPoint r c p) ∈ J.box → ∀ i j,
    (liftPoint r c p).1.2 i ∈ Icc ((J i).lo j p.2) ((J i).hi j p.2) →
      SurjectsOntoTimesFrom ((verticalTangent σ.total p).map
        (liftTime r (c p.2) : Ambient n →ₗ[ℝ] Ambient n)) i

variable {r}

/-- Past the sheared time surjectivity is not changed by the shear. -/
theorem surjectsOntoTimesFrom_map_liftTime {V : Submodule ℝ (Ambient n)} {i : Fin n} (h : r < i)
    (hV : SurjectsOntoTimesFrom V i) (c : ℝ) :
    SurjectsOntoTimesFrom (V.map (liftTime r c : Ambient n →ₗ[ℝ] Ambient n)) i := fun w ↦ by
  obtain ⟨e, he, hew⟩ := hV w
  exact ⟨_, Submodule.mem_map_of_mem he, fun j hj ↦
    (liftTime_snd_of_ne r c e (h.trans_le hj).ne').trans (hew j hj)⟩

variable {σ : BordismFamily n m k a.len} {J : IntervalGrid k' a.len}
  {c : C(TopologicalSimplex a.len, ℝ)}

/-- A sheared part, cut to the box, is a family of bordisms over the grid. -/
theorem IsLiftable.isBordismFamily (h : IsLiftable r σ J c) (β : Fin m) :
    IsBordismFamily J (liftPoint r (-c) ⁻¹' σ.part β ∩ timeParam ⁻¹' J.box) where
  mem_box _ hp := hp.2
  exists_chart := by
    obtain ⟨N₀, hN₀⟩ := (σ.isBordismFamily β).exists_chart_le
    obtain ⟨hsupp, hsub⟩ := hN₀ (max N₀ 1) (le_max_left _ _)
    have hN : 0 < max N₀ 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
    refine ⟨max N₀ 1, fun p hp j hj ↦ ?_, IsFibrewiseSubmanifold.of_local fun q hq ↦
      ⟨inclPoint (max N₀ 1) ⁻¹' (liftPoint r (-c) ⁻¹' σ.part β),
        inclPoint (max N₀ 1) ⁻¹' (timeParam ⁻¹' J.box), ?_, hq.1,
        (J.isOpen_box.preimage continuous_timeParam).preimage (continuous_inclPoint _), hq.2,
        fun x hx ↦ and_iff_left hx⟩⟩
    · rw [← hsupp _ hp.1 j hj]
      simp [liftPoint]
    · have hcomm : ∀ q, liftPoint r c (inclPoint (max N₀ 1) q) =
          inclPoint (max N₀ 1) (liftCharts r hN c q) := fun q ↦ by
        refine Prod.ext (Prod.ext (funext fun j ↦ ?_) ?_) rfl
        · change (liftTime r _ _).1 j = _
          rw [liftTime_fst]
          simp [inclPoint, liftCharts, liftChart_apply]
        · change (liftTime r _ _).2 = _
          rw [liftTime_snd]
          simp [inclPoint, liftCharts, liftChart_apply]
      convert hsub.image_openPartialHomeomorph (liftCharts r hN c).toOpenPartialHomeomorph
        (subset_univ _) (fun _ _ ↦ rfl) (isSmoothAlongFibres_liftChart r hN c.continuous _)
        (isSmoothAlongFibres_liftChart r hN c.continuous.neg _) using 1
      rw [← image_liftPoint]
      ext q
      constructor
      · rintro ⟨p, hp, he⟩
        refine ⟨(liftCharts r hN c).symm q, ?_, (liftCharts r hN c).apply_symm_apply q⟩
        change inclPoint _ _ ∈ σ.part β
        convert hp using 1
        rw [← liftPoint_neg r c p, he, ← liftPoint_neg r c (inclPoint _ _), hcomm,
          Homeomorph.apply_symm_apply]
      · rintro ⟨q', hq', rfl⟩
        exact ⟨_, hq', hcomm q'⟩
  isClosed p hp hbox := by
    have hmem := (continuous_liftPoint r (-c)).closure_preimage_subset (σ.part β)
      (closure_mono inter_subset_left hp)
    refine ⟨(σ.isBordismFamily β).isClosed _ hmem ?_, hbox⟩
    have hzero : (liftPoint r (-c) p).1.2 r = 0 :=
      closure_minimal (fun x hx ↦ h.time_eq_zero x (σ.mem_total_of_mem_part hx))
        (isClosed_eq ((continuous_apply r).comp (continuous_snd.comp continuous_fst))
          continuous_const) hmem
    convert h.update_mem_box _ hbox using 1
    refine Prod.ext (funext fun i ↦ ?_) rfl
    rcases eq_or_ne i r with rfl | hi
    · simpa [timeParam] using hzero
    · simp [timeParam, liftPoint, liftTime_snd_of_ne _ _ _ hi, hi]
  proper K hK hKJ := by
    have hu : Continuous fun q : (Fin n → ℝ) × TopologicalSimplex a.len ↦
        (Function.update q.1 r 0, q.2) :=
      (continuous_fst.update r continuous_const).prodMk continuous_snd
    have hC := (σ.isBordismFamily β).proper _ (hK.image hu)
      (image_subset_iff.2 fun q hq ↦ h.update_mem_box q (hKJ hq))
    convert (hC.image (continuous_liftPoint r c)).inter_right
      (hK.isClosed.preimage continuous_timeParam) using 1
    rw [image_liftPoint]
    refine Set.ext fun p ↦ ⟨fun hp ↦ ⟨⟨hp.1.1, timeParam p, hp.2, ?_⟩, hp.2⟩,
      fun hp ↦ ⟨⟨hp.1.1, hKJ hp.2⟩, hp.2⟩⟩
    refine Prod.ext (funext fun i ↦ ?_) rfl
    rcases eq_or_ne i r with rfl | hi
    · simpa [timeParam] using (h.time_eq_zero _ (σ.mem_total_of_mem_part hp.1.1)).symm
    · simp [timeParam, liftPoint, liftTime_snd_of_ne _ _ _ hi, hi]
  bounded := (σ.isBordismFamily β).bounded.subset <| by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨_, hp.1, liftTime_fst r _ _⟩
  submersive p hp i j hij := by
    have hb := σ.mem_total_of_mem_part hp.1
    rw [verticalTangent_inter_of_mem _ (J.isOpen_box.preimage continuous_timeParam) hp.2,
      verticalTangent_liftPoint, show verticalTangent (σ.part β) (liftPoint r (-c) p) =
      verticalTangent σ.total (liftPoint r (-c) p) by
        simpa using (σ.isOpenPullback_part β).verticalTangent_eq hp.1]
    refine h.submersive _ hb ?_ i j ?_ <;> rw [liftPoint_neg']
    exacts [hp.2, hij]

/-- A family may be sheared over its own grid when the new times stay below a bound within
which the intervals of the sheared time are not met, and the earlier times meet none. -/
theorem IsLiftable.self {B : ℝ} (hB : 0 < B)
    {c : C(TopologicalSimplex a.len, ℝ)} (h0 : ∀ p ∈ σ.total, p.1.2 r = 0)
    (hc : ∀ p ∈ σ.total, |c p.2 * p.1.1 0| < B)
    (hgap : ∀ (s : TopologicalSimplex a.len) (t : ℝ), |t| < B →
      t ∈ Ioo ((σ.intervals r).lo 0 s) ((σ.intervals r).hi (Fin.last _) s) ∧
        ∀ v, t ∉ Icc ((σ.intervals r).lo v s) ((σ.intervals r).hi v s))
    (hfirst : ∀ i < r, ∀ p ∈ σ.total, ∀ v,
      p.1.2 i ∉ Icc ((σ.intervals i).lo v p.2) ((σ.intervals i).hi v p.2)) :
    IsLiftable r σ σ.intervals c where
  time_eq_zero := h0
  update_mem_box q hq i := by
    rcases eq_or_ne i r with rfl | hi
    · simpa using (hgap q.2 0 (by simpa using hB)).1
    · simpa [hi] using hq i
  submersive p hp _ i v hv := by
    change (liftTime r (c p.2) p.1).2 i ∈ _ at hv
    rcases lt_trichotomy i r with hi | rfl | hi
    · rw [liftTime_snd_of_ne _ _ _ hi.ne] at hv
      exact absurd hv (hfirst i hi p hp v)
    · rw [liftTime_snd_self, h0 p hp, zero_add] at hv
      exact absurd hv ((hgap p.2 _ (hc p hp)).2 v)
    · rw [liftTime_snd_of_ne _ _ _ hi.ne'] at hv
      obtain ⟨β, hβ⟩ := mem_iUnion.1 hp
      refine surjectsOntoTimesFrom_map_liftTime hi ?_ _
      rw [show verticalTangent σ.total p = verticalTangent (σ.part β) p by
        simpa using ((σ.isOpenPullback_part β).verticalTangent_eq hβ).symm]
      exact (σ.isBordismFamily β).submersive p hβ i v hv

/-- **A sheared family of bordisms.** -/
def liftFamily (h : IsLiftable r σ J c) : BordismFamily n m k' a.len where
  intervals := J
  part β := liftPoint r (-c) ⁻¹' σ.part β ∩ timeParam ⁻¹' J.box
  isBordismFamily := h.isBordismFamily
  disjoint _ _ hne := ((σ.disjoint hne).preimage _).mono inter_subset_left inter_subset_left

/-- The points of a sheared family. -/
theorem mem_total_liftFamily (h : IsLiftable r σ J c) {p : Point n a.len} :
    p ∈ (liftFamily h).total ↔ liftPoint r (-c) p ∈ σ.total ∧ timeParam p ∈ J.box := by
  simp [BordismFamily.total, liftFamily]

/-- Tangent spaces of a sheared family are sheared. -/
theorem verticalTangent_total_liftFamily (h : IsLiftable r σ J c) {p : Point n a.len}
    (hp : p ∈ (liftFamily h).total) :
    verticalTangent (liftFamily h).total p = (verticalTangent σ.total (liftPoint r (-c) p)).map
      (liftTime r (c p.2) : Ambient n →ₗ[ℝ] Ambient n) := by
  rw [show (liftFamily h).total = liftPoint r (-c) ⁻¹' σ.total ∩ timeParam ⁻¹' J.box from
      Set.ext fun _ ↦ mem_total_liftFamily h,
    verticalTangent_inter_of_mem _ (J.isOpen_box.preimage continuous_timeParam)
      ((mem_total_liftFamily h).1 hp).2, verticalTangent_liftPoint]

variable {D : FieldType n}

/-- **A sheared family with a field**, the values moved by the shear. -/
def liftStructured (σ : StructuredFamily (fieldStructure D) m k a)
    (h : IsLiftable r σ.family J c) : StructuredFamily (fieldStructure D) m k' a :=
  ⟨liftFamily h, ({
    value := fun p ↦ D.map (liftTime r (c p.1.2) : Ambient n →ₗ[ℝ] Ambient n)
      (value σ ⟨liftPoint r (-c) p.1, ((mem_total_liftFamily h).1 p.2).1⟩)
    continuous_value := D.continuous_map
      ((continuous_liftTime r).comp ((c.continuous.comp (continuous_snd.comp
        (continuous_subtype_val.comp continuous_fst))).prodMk continuous_snd))
      ((σ.str : TangentField D σ.family.total).continuous_value.comp
        (((continuous_liftPoint r (-c)).comp continuous_subtype_val).subtype_mk _))
    isAdmissible := fun p ↦ by
      rw [verticalTangent_total_liftFamily h p.2]
      exact D.isAdmissible_map ((σ.str : TangentField D σ.family.total).isAdmissible
        ⟨_, ((mem_total_liftFamily h).1 p.2).1⟩) (injective_liftTime r _).injOn } :
      TangentField D (liftFamily h).total)⟩

variable {b : SimplexCategory} {m' : ℕ} {k₁ k₁' : Fin n → ℕ}

/-- **Reindexing a sheared family** is shearing the reindexed one. -/
theorem liftStructured_reindex (σ : StructuredFamily (fieldStructure D) m k a)
    (h : IsLiftable r σ.family J c) (φ : Fin m → Option (Fin m'))
    (g' : ∀ i, Fin (k₁' i + 1) →o Fin (k' i + 1)) (g : ∀ i, Fin (k₁ i + 1) →o Fin (k i + 1))
    (f : b ⟶ a)
    (h' : IsLiftable r (σ.reindex φ g f).family (J.reindex g' f)
      (c.comp (TopologicalSimplex.map f))) :
    (liftStructured σ h).reindex φ g' f = liftStructured (σ.reindex φ g f) h' := by
  refine StructuredFamily.eq_of_value_eq
    (BordismFamily.ext rfl (funext fun β ↦ Set.ext fun p ↦ ?_)) fun p hp hp' ↦ ?_
  · change (timeParam p ∈ (J.reindex g' f).box ∧ ∃ γ, φ γ = some β ∧
        liftPoint r (-c) (p.1, TopologicalSimplex.map f p.2) ∈ σ.family.part γ ∧
          timeParam (p.1, TopologicalSimplex.map f p.2) ∈ J.box) ↔
      ((timeParam (liftPoint r (-c.comp (TopologicalSimplex.map f)) p) ∈
          (σ.family.intervals.reindex g f).box ∧ ∃ γ, φ γ = some β ∧
        liftPoint r (-c) (p.1, TopologicalSimplex.map f p.2) ∈ σ.family.part γ) ∧
          timeParam p ∈ (J.reindex g' f).box)
    refine ⟨fun ⟨hb, γ, hγ, hp, _⟩ ↦ ⟨⟨?_, γ, hγ, hp⟩, hb⟩, fun ⟨⟨_, γ, hγ, hp⟩, hb⟩ ↦
      ⟨hb, γ, hγ, hp, J.mapsTo_box_reindex g' f (x := timeParam p) hb⟩⟩
    have e : timeParam (liftPoint r (-c.comp (TopologicalSimplex.map f)) p) =
        (Function.update p.1.2 r 0, p.2) := by
      refine Prod.ext (funext fun i ↦ ?_) rfl
      rcases eq_or_ne i r with rfl | hi
      · simp only [Function.update_self]
        exact h.time_eq_zero _ (σ.family.mem_total_of_mem_part hp)
      · simp only [Function.update_of_ne hi]
        exact liftTime_snd_of_ne _ _ _ hi
    rw [e]
    exact h'.update_mem_box (timeParam p) hb
  · exact congrArg (D.map _) ((σ.str : TangentField D σ.family.total).value_congr rfl _ _)

/-- Equal data give equal sheared families. -/
theorem liftStructured_congr {σ' : StructuredFamily (fieldStructure D) m k a}
    {J' : IntervalGrid k' a.len} {c' : C(TopologicalSimplex a.len, ℝ)}
    {σ : StructuredFamily (fieldStructure D) m k a} (hσ : σ = σ') (hJ : J = J') (hc : c = c')
    (h : IsLiftable r σ.family J c) (h' : IsLiftable r σ'.family J' c') :
    liftStructured σ h = liftStructured σ' h' := by
  subst hσ hJ hc
  rfl

variable {E : FieldType n}

/-- A change of values commuting with the shears commutes with shearing a family. -/
theorem mapValue_liftStructured (v : C(D.Value, E.Value))
    (hv : ∀ t x, v (D.map (liftTime r t : Ambient n →ₗ[ℝ] Ambient n) x) =
      E.map (liftTime r t : Ambient n →ₗ[ℝ] Ambient n) (v x))
    (σ : StructuredFamily (fieldStructure D) m k a) (h : IsLiftable r σ.family J c)
    (hσ : ∀ p : σ.family.total,
      E.IsAdmissible (verticalTangent σ.family.total p.1) (v (value σ p)))
    (hσ' : ∀ p : (liftStructured σ h).family.total, E.IsAdmissible
      (verticalTangent (liftStructured σ h).family.total p.1) (v (value (liftStructured σ h) p))) :
    CobordismLow.Opens.mapValue v (liftStructured σ h) hσ' =
      liftStructured (CobordismLow.Opens.mapValue v σ hσ) h :=
  StructuredFamily.eq_of_value_eq rfl fun _ _ _ ↦ hv _ _

end CobordismGeneral.Values
