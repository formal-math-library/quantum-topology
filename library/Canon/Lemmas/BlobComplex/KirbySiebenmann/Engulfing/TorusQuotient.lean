/-
The compact manifold covered by a manifold over a torus.
-/
import Canon.Lemmas.BlobComplex.KirbySiebenmann.Basic
import Canon.Lemmas.BlobComplex.KirbySiebenmann.TorusWrapping
import Canon.Lemmas.Covering.BandRetract
import Canon.StatementNotions.PLManifold

/-!
# The compact quotient of a manifold over a torus

The part of a torus manifold `W` over a large cube covers a compact piecewise-linear manifold.

## Main definitions

* `KirbySiebenmann.boxPart R W`: the part of `W` over a cube.
* `KirbySiebenmann.translations V`, `KirbySiebenmann.toQuotient V`: the translations of the torus,
  and the quotient map.

## Main results

* `KirbySiebenmann.IsTorusManifold.isCocompact_boxPart`,
  `KirbySiebenmann.IsTorusManifold.isLocallyCube_boxPart`: the part over a cube is a manifold,
  compact modulo the translations.
* `KirbySiebenmann.IsFlatOutside.simplyConnectedSpace_boxPart`: it is simply connected if `W` is.
* `KirbySiebenmann.IsTorusManifold.exists_quotient`: the compact manifold.
-/

open Function Set Topology PLBlob PLTopology

noncomputable section

namespace KirbySiebenmann

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {R : ℝ} {W : Set ((Fin 5 → ℝ) × V)}

/-- The part of `W` over the cube of side `2 * R`. -/
def boxPart (R : ℝ) (W : Set ((Fin 5 → ℝ) × V)) : Set ((Fin 5 → ℝ) × V) :=
  {p | p ∈ W ∧ |p.1 0| ≤ R ∧ |p.1 1| ≤ R ∧ |p.1 4| ≤ R}

/-- Near a point the part over a cube is a box, and the point is on its boundary if it lies over the
boundary of the cube. -/
theorem IsTorusManifold.exists_sameGerm_Icc (hW : IsTorusManifold W) (hR : 1 < R)
    {p : (Fin 5 → ℝ) × V} (hp : p ∈ boxPart R W) :
    ∃ a b y : Fin 5 → ℝ, (∀ i, a i < b i) ∧ y ∈ Icc a b ∧ SameGerm (boxPart R W) p (Icc a b) y ∧
      ((∃ i, y i = a i ∨ y i = b i) ↔ IsFar R p.1) := by
  have hc (i : Fin 5) : Continuous fun z : (Fin 5 → ℝ) × V => z.1 i :=
    (continuous_apply i).comp continuous_fst
  by_cases hfar : IsFar R p.1
  · let a : Fin 5 → ℝ := ![-R, -R, p.1 2 - 1, p.1 3 - 1, -R]
    let b : Fin 5 → ℝ := ![R, R, p.1 2 + 1, p.1 3 + 1, R]
    have hmem (x : Fin 5 → ℝ) : x ∈ Icc a b ↔ (|x 2 - p.1 2| ≤ 1 ∧ |x 3 - p.1 3| ≤ 1) ∧
        |x 0| ≤ R ∧ |x 1| ≤ R ∧ |x 4| ≤ R := by
      simp only [mem_Icc, Pi.le_def, Fin.forall_fin_succ, abs_le, a, b]
      simp
      grind
    have hnear : ∀ᶠ x in 𝓝 p.1, (|x 2 - p.1 2| ≤ 1 ∧ |x 3 - p.1 3| ≤ 1) ∧ IsFar 1 x := by
      have h (i : Fin 5) : ∀ᶠ x in 𝓝 p.1, |x i - p.1 i| ≤ 1 := by
        filter_upwards [Metric.closedBall_mem_nhds p.1 one_pos] with x hx
        exact (norm_le_pi_norm (x - p.1) i).trans (mem_closedBall_iff_norm.1 hx)
      have h' (i : Fin 5) (hi : R ≤ |p.1 i|) : ∀ᶠ x in 𝓝 p.1, 1 ≤ |x i| :=
        (((continuous_apply i).abs.tendsto p.1).eventually_const_lt (hR.trans_le hi)).mono
          fun _ => le_of_lt
      refine ((h 2).and (h 3)).and ?_
      rcases hfar with h0 | h0 | h0
      · exact (h' 0 h0).mono fun _ => .inl
      · exact (h' 1 h0).mono fun _ h => .inr (.inl h)
      · exact (h' 4 h0).mono fun _ h => .inr (.inr h)
    refine ⟨a, b, p.1, ?_, (hmem _).2 ⟨by simp, hp.2⟩, ⟨Prod.fst, fun x => (x, 0), .of_affine hp rfl
      ⟨univ, Filter.univ_mem, isPLOn_continuousAffineMap
        (ContinuousLinearMap.fst ℝ (Fin 5 → ℝ) V).toContinuousAffineMap _⟩
      ⟨univ, Filter.univ_mem, isPLOn_continuousAffineMap
        (ContinuousLinearMap.inl ℝ (Fin 5 → ℝ) V).toContinuousAffineMap _⟩ ?_ ?_⟩, ?_⟩
    · simp only [Fin.forall_fin_succ, a, b]
      simp
      grind
    · filter_upwards [continuous_fst.continuousAt hnear] with z hz hzW
      exact ⟨(hmem _).2 ⟨hz.1, hzW.2⟩, Prod.ext rfl ((hW.mem_iff _ _ hz.2).1 hzW.1).symm⟩
    · filter_upwards [hnear] with x hx hxI
      exact ⟨⟨(hW.mem_iff _ _ hx.2).2 rfl, ((hmem x).1 hxI).2⟩, rfl⟩
    · simp only [Fin.exists_fin_succ, a, b]
      simp
      have h (t : ℝ) (ht : |t| ≤ R) : t = -R ∨ t = R ↔ R ≤ |t| := by grind
      rw [h _ hp.2.1, h _ hp.2.2.1, h _ hp.2.2.2]
      have h' (t : ℝ) : t ≠ t - 1 := by linarith
      simp only [IsFar, h', false_or]
  · have h1 : ∀ᶠ z in 𝓝 p, z ∈ W ↔ z ∈ boxPart R W := by
      simp only [IsFar, not_or, not_le] at hfar
      filter_upwards [(hc 0).abs.continuousAt.eventually_lt_const hfar.1,
        (hc 1).abs.continuousAt.eventually_lt_const hfar.2.1,
        (hc 4).abs.continuousAt.eventually_lt_const hfar.2.2] with z h0 h1 h4
      exact ⟨fun h => ⟨h, h0.le, h1.le, h4.le⟩, fun h => h.1⟩
    have h2 : SameGerm (univ : Set (Fin 5 → ℝ)) (0 : Fin 5 → ℝ) (Icc (-1) 1) (0 : Fin 5 → ℝ) := by
      refine sameGerm_of_eventually (mem_univ _) ?_
      filter_upwards [Metric.closedBall_mem_nhds (0 : Fin 5 → ℝ) one_pos] with x hx
      have h i := abs_le.1 ((norm_le_pi_norm x i).trans (mem_closedBall_zero_iff.1 hx))
      exact iff_of_true ⟨fun i => (h i).1, fun i => (h i).2⟩ (mem_univ _)
    refine ⟨-1, 1, 0, fun _ => by norm_num, by constructor <;> intro <;> simp,
      (sameGerm_of_eventually hp h1).trans ((hW.sameGerm p hp.1).trans h2), ?_⟩
    simp [hfar]

theorem IsTorusManifold.isLocallyCube_boxPart (hW : IsTorusManifold W) (hR : 1 < R) :
    ∀ p ∈ boxPart R W, IsLocallyCube 5 (boxPart R W) p := fun _ hp =>
  let ⟨_, _, _, hab, _, h, _⟩ := hW.exists_sameGerm_Icc hR hp
  isLocallyCube_of_sameGerm h ⟨_, subset_rfl, self_mem_nhdsWithin, ⟨boxToCube hab⟩⟩

/-- The boundary of the part over a cube lies over the boundary of the cube. -/
theorem IsTorusManifold.mem_boundarySet_boxPart_iff (hW : IsTorusManifold W) (hR : 1 < R)
    {p : (Fin 5 → ℝ) × V} (hp : p ∈ boxPart R W) :
    p ∈ boundarySet 5 (boxPart R W) ↔ IsFar R p.1 :=
  let ⟨_, _, _, hab, hy, h, hfar⟩ := hW.exists_sameGerm_Icc hR hp
  (mem_boundarySet_iff_of_sameGerm h).trans ((mem_boundarySet_Icc_iff hab hy).trans hfar)

/-- The translations of the torus. -/
abbrev translations (V : Type*) [NormedAddCommGroup V] : AddSubgroup ((Fin 5 → ℝ) × V) :=
  (torusLattice ({2, 3} : Set (Fin 5))).prod ⊥

omit [NormedSpace ℝ V] in
theorem mem_translations_iff {v : (Fin 5 → ℝ) × V} : v ∈ translations V ↔
    ∃ m n : ℤ, v = (Pi.single 2 (m : ℝ), 0) + (Pi.single 3 (n : ℝ), 0) := by
  constructor
  · rintro ⟨⟨u, hu, h1⟩, h2⟩
    refine ⟨u 2, u 3, Prod.ext (funext fun i => ?_) (by simpa using h2)⟩
    rw [← h1]
    fin_cases i <;> simp [hu]
  · rintro ⟨m, n, rfl⟩
    refine ⟨⟨Pi.single 2 m + Pi.single 3 n, fun i hi => ?_, funext fun i => ?_⟩, by simp⟩
    · simp only [mem_insert_iff, mem_singleton_iff, not_or] at hi
      simp [hi]
    · fin_cases i <;> simp

omit [NormedSpace ℝ V] in
theorem IsFlatOutside.add_mem_of_mem_translations (hW : IsFlatOutside W) {v p : (Fin 5 → ℝ) × V}
    (hv : v ∈ translations V) (hp : p ∈ W) : v + p ∈ W := by
  obtain ⟨m, n, rfl⟩ := mem_translations_iff.1 hv
  have h := hW.add_mem _ (hW.add_mem p hp 2 m (.inl rfl)) 3 n (.inr rfl)
  rwa [add_comm, ← add_assoc]

theorem IsTorusManifold.isCocompact_boxPart [FiniteDimensional ℝ V] (hW : IsTorusManifold W) :
    IsCocompact (translations V) (boxPart R W) where
  add_mem v hv p hp := by
    refine ⟨hW.add_mem_of_mem_translations hv hp.1, ?_⟩
    obtain ⟨m, n, rfl⟩ := mem_translations_iff.1 hv
    simpa using hp.2
  exists_isCompact := by
    have := FiniteDimensional.proper_real V
    obtain ⟨C, hC⟩ := hW.exists_norm_le
    have hc (i : Fin 5) : Continuous fun z : (Fin 5 → ℝ) × V => z.1 i :=
      (continuous_apply i).comp continuous_fst
    refine ⟨boxPart R W ∩ {p | p.1 2 ∈ Icc (0 : ℝ) 1 ∧ p.1 3 ∈ Icc (0 : ℝ) 1}, inter_subset_left,
      Metric.isCompact_of_isClosed_isBounded ?_ ?_, fun p hp =>
        ⟨_, mem_translations_iff.2 ⟨-⌊p.1 2⌋, -⌊p.1 3⌋, rfl⟩, ⟨?_, ?_⟩, ?_⟩⟩
    · exact (hW.isClosed.inter ((isClosed_le (hc 0).abs continuous_const).inter
        ((isClosed_le (hc 1).abs continuous_const).inter
          (isClosed_le (hc 4).abs continuous_const)))).inter
        ((isClosed_Icc.preimage (hc 2)).inter (isClosed_Icc.preimage (hc 3)))
    · refine Metric.isBounded_closedBall (x := 0) (r := max (max R 1) C) |>.subset fun p hp => ?_
      have h2 := hp.2.1
      have h3 := hp.2.2
      have h (i : Fin 5) : |p.1 i| ≤ max R 1 := by
        fin_cases i
        · exact hp.1.2.1.trans (le_max_left _ _)
        · exact hp.1.2.2.1.trans (le_max_left _ _)
        · exact (abs_le.2 ⟨by linarith [h2.1], h2.2⟩).trans (le_max_right _ _)
        · exact (abs_le.2 ⟨by linarith [h3.1], h3.2⟩).trans (le_max_right _ _)
        · exact hp.1.2.2.2.trans (le_max_left _ _)
      rw [mem_closedBall_zero_iff]
      exact max_le_max ((pi_norm_le_iff_of_nonneg (zero_le_one.trans (le_max_right _ _))).2 h)
        (hC p hp.1.1)
    · exact hW.add_mem_of_mem_translations (mem_translations_iff.2 ⟨_, _, rfl⟩) hp.1
    · simpa using hp.2
    · simpa using ⟨⟨Int.floor_le (p.1 2), (Int.lt_floor_add_one (p.1 2)).le⟩,
        Int.floor_le (p.1 3), (Int.lt_floor_add_one (p.1 3)).le⟩

omit [NormedSpace ℝ V] in
/-- The part over a cube is a retract of the manifold. -/
theorem IsFlatOutside.simplyConnectedSpace_boxPart [SimplyConnectedSpace W] (hW : IsFlatOutside W)
    (hR : 1 ≤ R) : SimplyConnectedSpace (boxPart R W) := by
  let m (t : ℝ) : ℝ := max (-R) (min R t)
  have hm (t : ℝ) : |m t| ≤ R := abs_le.2
    ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hm₁ (t : ℝ) (ht : |t| ≤ R) : m t = t := by
    rw [abs_le] at ht
    simp [m, ht]
  have hm₂ (t : ℝ) (ht : R ≤ |t|) : 1 ≤ |m t| := by grind
  have hmc : Continuous m := continuous_const.max (continuous_const.min continuous_id)
  let c (p : (Fin 5 → ℝ) × V) : (Fin 5 → ℝ) × V :=
    (![m (p.1 0), m (p.1 1), p.1 2, p.1 3, m (p.1 4)], p.2)
  have hc : Continuous c := by
    refine (continuous_pi fun i => ?_).prodMk continuous_snd
    fin_cases i <;> simp <;> fun_prop
  have hc₁ (p) (h0 : |p.1 0| ≤ R) (h1 : |p.1 1| ≤ R) (h4 : |p.1 4| ≤ R) : c p = p := by
    refine Prod.ext (funext fun i => ?_) rfl
    fin_cases i <;> simp [c, hm₁, h0, h1, h4]
  have hcW (p : W) : c p ∈ W := by
    by_cases h : IsFar R p.1.1
    · have hp : p.1.2 = 0 := (hW.mem_iff _ _ (h.imp hR.trans (.imp hR.trans hR.trans))).1 p.2
      exact (hW.mem_iff _ _ (h.imp (hm₂ _) (.imp (hm₂ _) (hm₂ _)))).2 hp
    · simp only [IsFar, not_or, not_le] at h
      exact (hc₁ p h.1.le h.2.1.le h.2.2.le).symm ▸ p.2
  have h : {p : W | p.1 ∈ boxPart R W}.IsRetractOf univ :=
    ⟨subset_univ _, fun p => ⟨c p, hcW p⟩,
      ((hc.comp continuous_subtype_val).subtype_mk _).continuousOn,
      fun p _ => ⟨hcW p, hm _, hm _, hm _⟩,
      fun p hp => Subtype.ext (hc₁ p hp.2.1 hp.2.2.1 hp.2.2.2)⟩
  have h' := (IsEmbedding.subtypeVal.isSimplyConnected_image).2 h.isSimplyConnected
  have h'' : Subtype.val '' {p : W | p.1 ∈ boxPart R W} = boxPart R W :=
    Subtype.coe_image_of_subset fun p hp => hp.1
  exact (h'' ▸ h').simplyConnectedSpace

/-- The quotient map by the translations of the torus. -/
abbrev toQuotient (V : Type*) : (Fin 5 → ℝ) × V → ((Fin 5 → ℝ) × (Fin 5 → ℝ)) × V :=
  Prod.map (wrap {2, 3}) id

/-- **The compact quotient** of the part of a torus manifold over a cube.  Its boundary comes from
the boundary of the cube. -/
theorem IsTorusManifold.exists_quotient [FiniteDimensional ℝ V] (hW : IsTorusManifold W)
    (hR : 1 < R) : ∃ (X : Manifold 5) (e : PLHomeo (toQuotient V '' boxPart R W) X.carrier),
      ∀ p : boxPart R W, e (imageFactorization (toQuotient V) _ p) ∈ X.rim ↔ IsFar R p.1.1 := by
  have hw : IsWrapping (toQuotient V) (translations V) := (isWrapping_wrap _).prodMap_id V
  have hc := hW.isLocallyCube_boxPart hR
  refine ⟨.ofSet _ (hw.isCompact_image hW.isCocompact_boxPart)
    (hw.isLocallyCube_image hW.isCocompact_boxPart hc), Manifold.ofSetHomeo _ _ _, fun p => ?_⟩
  refine (Manifold.mem_range_incl_iff.trans (mem_boundarySet_iff _).symm).trans ?_
  refine (mem_boundarySet_iff_of_germ subset_rfl subset_rfl
    (Manifold.ofSetHomeo _ _ _).toHomeomorph (imageFactorization (toQuotient V) _ p)
    self_mem_nhdsWithin self_mem_nhdsWithin).symm.trans ?_
  exact (hw.mem_boundarySet_iff hW.isCocompact_boxPart p.2 (hc p p.2)).trans
    (hW.mem_boundarySet_boxPart_iff hR p.2)

end KirbySiebenmann

end
