import Canon.CobordismSingularities.Proofs.Excision.ConfigMoved
import Canon.CobordismSingularities.Structured.Proofs.Collar.ClassConfig

/-!
# Moves of the times of class configurations

Moving a value by the derivative of a move is linear in its frame, so it commutes with rotations
and moves classes, continuously.  A class configuration moved by a move by a feature is a class
configuration: over each point of `P` its folded points are those of a moved configuration.

## Main definitions

* `CobordismSingularities.Collar.classFormula F`: the formula for moved classes.
* `CobordismSingularities.Collar.moveClass σ h`: a moved family of classes.

## Main results

* `CobordismSingularities.Collar.pullField_moveClass`, `moveClass_eq_self`: pullbacks, no change.
* `CobordismSingularities.Collar.IsClassConfig.moveClass`: moved class configurations are class
  configurations.
-/

open CategoryTheory Set Filter Canon Canon.Bordism
open CobordismLow.Opens (value)
open CobordismLow.DimensionOne (pullField)
open CobordismLow.Generic (Move)
open CobordismSingularities.Excision
open CobordismSingularities.Generic (IsFeatureMove)
open scoped Topology ContDiff

noncomputable section

namespace CobordismSingularities.Collar

variable {n k l m N : ℕ} {X : SingularityShape n (k + 1)} {P : Type} [TopologicalSpace P]
  [MulAction (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) P]
  {K : Fin n → ℕ} {a b : SimplexCategory}

/-- Moving a value commutes with rotating it. -/
theorem movedValue_pointRotate (F : Move n N (TopologicalSimplex l)) (p : Point n l)
    (g : Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) (v : ConfigValue X) :
    movedValue F p (pointRotate g v) = pointRotate g (movedValue F p v) := by
  refine Prod.ext rfl (funext fun d ↦ ?_)
  show movedMap F ((foldConfig n (k + 1 - codim v) p.1.1, p.1.2), p.2)
      (∑ i, (blockMatrix (Nat.sub_le n (k + 1)) g : Matrix (Fin n) (Fin n) ℝ) d i • v.2 i) = _
  rw [map_sum]
  simp only [map_smul]
  rfl

/-- A class moved at a point. -/
def classMovedValue (F : Move n N (TopologicalSimplex l)) (p : Point n l) :
    (classType X P).Value → (classType X P).Value :=
  Quotient.lift (fun x ↦ classMk (movedValue F p x.1) x.2) fun x y ⟨g, h₁, h₂⟩ ↦ by
    rw [← h₁, ← h₂, movedValue_pointRotate, classMk_pointRotate]

variable [ContinuousConstSMul (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) P]

/-- The moved class depends continuously on the point and the class. -/
theorem continuous_classMovedValue (F : Move n N (TopologicalSimplex l)) :
    Continuous fun z : Point n l × (classType X P).Value ↦ classMovedValue F z.1 z.2 := by
  rw [(IsOpenQuotientMap.id.prodMap
    (isOpenQuotientMap_classMk (X := X) (P := P))).isQuotientMap.continuous_iff]
  exact continuous_classMk.comp (((continuous_movedValue F).comp
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
      (continuous_snd.comp continuous_snd))

/-- The formula for moved classes. -/
def classFormula (F : Move n N (TopologicalSimplex l)) :
    C(Point n l × (classType X P).Value, (classType X P).Value) :=
  ⟨fun z ↦ classMovedValue F z.1 z.2, continuous_classMovedValue F⟩

/-- A family of classes moved by a move of the times. -/
def moveClass (σ : StructuredFamily (fieldStructure (classType X P)) m K a)
    {F : Move n N (TopologicalSimplex a.len)} (h : F.Fits σ.1) :
    StructuredFamily (fieldStructure (classType X P)) m K a :=
  moveValues (fun _ _ ↦ trivial) σ h (classFormula F)

/-- The class at a moved point. -/
theorem value_moveClass_apply {σ : StructuredFamily (fieldStructure (classType X P)) m K a}
    {F : Move n N (TopologicalSimplex a.len)} (h : F.Fits σ.1) (p : Point n a.len)
    (hpσ : p ∈ σ.family.total) (hp : F.apply p ∈ (moveClass σ h).family.total) :
    value (moveClass σ h) ⟨F.apply p, hp⟩ = classMovedValue F p (value σ ⟨p, hpσ⟩) := by
  have hold : h.oldPoint ⟨F.apply p, hp⟩ = ⟨p, hpσ⟩ :=
    Subtype.ext (F.homeo.symm_apply_apply p)
  show classMovedValue F (h.oldPoint ⟨F.apply p, hp⟩).1 (value σ (h.oldPoint ⟨F.apply p, hp⟩)) = _
  rw [hold]

/-- Moved classes commute with pullbacks. -/
theorem pullField_moveClass (σ : StructuredFamily (fieldStructure (classType X P)) m K b)
    {F : Move n N (TopologicalSimplex b.len)} (h : F.Fits σ.1)
    (u : C(TopologicalSimplex a.len, TopologicalSimplex b.len)) :
    pullField u (moveClass σ h) = moveClass (pullField u σ) (h.pull u) :=
  pullField_moveValues _ σ h _ u _ fun _ v ↦
    Quotient.inductionOn v fun _ ↦ rfl

/-- Without change no class moves. -/
theorem moveClass_eq_self (σ : StructuredFamily (fieldStructure (classType X P)) m K a)
    {F : Move n N (TopologicalSimplex a.len)} (h : F.Fits σ.1) (hF : ∀ q, F.change q = 0) :
    moveClass σ h = σ :=
  moveValues_eq_self _ σ h _ hF fun p v ↦ Quotient.inductionOn v fun x ↦
    congrArg (fun w ↦ classMk w x.2) (movedValue_eq_self hF p x.1)

variable {σ : StructuredFamily (fieldStructure (classType X P)) m K a} {β : Fin m}

omit [ContinuousConstSMul (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) P] in
/-- Every point of a part has its folded point, with the same class. -/
theorem IsClassConfigPart.exists_foldConfig (hkn : k + 1 ≤ n) (hσ : IsClassConfigPart σ β)
    {p : Point n a.len} (hp : p ∈ σ.family.part β) {v : ConfigValue X} {u : P}
    (hv : value σ ⟨p, σ.family.mem_total_of_mem_part hp⟩ = classMk v u) :
    ∃ hq : ((foldConfig n (k + 1 - codim v) p.1.1, p.1.2), p.2) ∈ σ.family.part β,
      value σ ⟨_, σ.family.mem_total_of_mem_part hq⟩ = classMk v u := by
  have hy : IsStandIn n (codim v) p.1.1 := by
    have h := hσ.standIn ⟨p, σ.family.mem_total_of_mem_part hp⟩ hp
    rwa [hv] at h
  obtain ⟨hq, hqv⟩ := hσ.invariant ⟨p, σ.family.mem_total_of_mem_part hp⟩ hp v u hv _
    (isStandIn_foldConfig ((Fin.is_le _).trans hkn) _ hy) (by
      show fold _ (coordPart n (foldConfig n _ p.1.1)) = fold _ (coordPart n p.1.1)
      rw [coordPart_foldConfig, fold_fold le_rfl])
  exact ⟨hq, hqv.trans hv⟩

omit [ContinuousConstSMul (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) P] in
/-- The slice over a point of `P` consists of the coordinates of the folded points of a part
with a representative over it. -/
theorem IsClassConfigPart.mem_classSlice_iff (hkn : k + 1 ≤ n) (hσ : IsClassConfigPart σ β)
    (u : P) (z : Point n a.len × ConfigValue X) :
    z ∈ classSlice σ β u ↔ ∃ p v, (∃ hp : p ∈ σ.family.part β,
        value σ ⟨p, σ.family.mem_total_of_mem_part hp⟩ = classMk v u) ∧
      foldConfig n (k + 1 - codim v) p.1.1 = p.1.1 ∧
      z = (((coordPart n p.1.1, p.1.2), p.2), v) := by
  obtain ⟨x, v⟩ := z
  constructor
  · rintro ⟨p, hp, hv, he⟩
    obtain ⟨hq, hqv⟩ := hσ.exists_foldConfig hkn hp hv
    refine ⟨_, v, ⟨hq, hqv⟩, foldConfig_foldConfig _ _, Prod.ext (he.trans ?_) rfl⟩
    exact Prod.ext (Prod.ext (coordPart_foldConfig _ _).symm rfl) rfl
  · rintro ⟨p, v', ⟨hp, hv⟩, hfix, he⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact ⟨p, hp, hv, Prod.ext (Prod.ext
      ((congrArg (coordPart n) hfix).symm.trans (coordPart_foldConfig _ _)) rfl) rfl⟩

variable {F : Move n N (TopologicalSimplex a.len)} {E : Type} {Φ : (Fin N → ℝ) → E}

/-- The slices of a moved part are the folded points moved. -/
theorem IsClassConfigPart.mem_classSlice_moveClass_iff (hkn : k + 1 ≤ n)
    (hσ : IsClassConfigPart σ β) (hΦ : IsConfigFeature n (k + 1) Φ) (hF : IsFeatureMove Φ σ.1 F)
    (h : F.Fits σ.1) (u : P) (z : Point n a.len × ConfigValue X) :
    z ∈ classSlice (Collar.moveClass σ h) β u ↔ ∃ p v, (∃ hp : p ∈ σ.family.part β,
        value σ ⟨p, σ.family.mem_total_of_mem_part hp⟩ = classMk v u) ∧
      foldConfig n (k + 1 - codim v) p.1.1 = p.1.1 ∧
      z = (((coordPart n p.1.1, p.1.2 + timeChange F p), p.2), movedValue F p v) := by
  obtain ⟨R, hbound, hR⟩ := exists_bound hF h.chart
  have hval : ∀ (p : Point n a.len) (hp : p ∈ σ.family.part β) (v : ConfigValue X) (u : P),
      value σ ⟨p, σ.family.mem_total_of_mem_part hp⟩ = classMk v u →
        value (Collar.moveClass σ h)
          ⟨F.apply p, (Collar.moveClass σ h).family.mem_total_of_mem_part (mem_image_of_mem _ hp)⟩ =
          classMk (movedValue F p v) u := fun p hp v u hv ↦ by
    rw [value_moveClass_apply h p (σ.family.mem_total_of_mem_part hp), hv]
    rfl
  obtain ⟨x, w⟩ := z
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, hw, he⟩
    -- a representative of the old class over `u` which moves to `w`
    obtain ⟨v₀, u₀, hv₀⟩ := exists_classMk_eq (value σ ⟨p, σ.family.mem_total_of_mem_part hp⟩)
    obtain ⟨g, hg, hgu⟩ := classMk_eq_classMk_iff.1 ((hval p hp v₀ u₀ hv₀.symm).symm.trans hw)
    have hv : value σ ⟨p, σ.family.mem_total_of_mem_part hp⟩ = classMk (pointRotate g v₀) u := by
      rw [← hv₀, ← classMk_pointRotate g v₀ u₀, hgu]
    obtain rfl : movedValue F p (pointRotate g v₀) = w :=
      (movedValue_pointRotate F p g v₀).trans hg
    generalize pointRotate g v₀ = v at hv he ⊢
    obtain ⟨hq, hqv⟩ := hσ.exists_foldConfig hkn hp hv
    refine ⟨_, v, ⟨hq, hqv⟩, foldConfig_foldConfig _ _, Prod.ext (he.trans ?_) ?_⟩
    · refine Prod.ext (Prod.ext ?_ ?_) rfl
      · show fold (k + 1 - codim v) (coordPart n (F.apply p).1.1) = _
        rw [apply_eq hF]
        exact (coordPart_foldConfig _ _).symm
      · show (F.apply p).1.2 = p.1.2 + _
        rw [apply_eq hF]
        refine congrArg (p.1.2 + ·) ?_
        exact timeChange_eq_of_fold hR hΦ (hbound _ _ _ (σ.family.mem_total_of_mem_part hp))
          (hbound _ _ _ (σ.family.mem_total_of_mem_part hq)) (Nat.sub_le _ (codim v))
          (by rw [coordPart_foldConfig, fold_fold le_rfl])
    · exact Prod.ext rfl (funext fun d ↦ congrArg
        (fun y ↦ movedVector F ((y, p.1.2), p.2) (v.2 d)) (foldConfig_foldConfig _ _).symm)
  · rintro ⟨p, v, ⟨hp, hv⟩, hfix, he⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    refine ⟨F.apply p, mem_image_of_mem _ hp, hval p hp v u hv, ?_⟩
    show (((coordPart n p.1.1, p.1.2 + timeChange F p), p.2) : Point n a.len) =
      ((fold (k + 1 - codim v) (coordPart n (F.apply p).1.1), (F.apply p).1.2), (F.apply p).2)
    rw [apply_eq hF]
    exact Prod.ext (Prod.ext
      ((congrArg (coordPart n) hfix).symm.trans (coordPart_foldConfig _ _)) rfl) rfl

omit [ContinuousConstSMul (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) P] in
/-- Over a compact set of times and parameters in the box the collars of a codimension have one
width. -/
theorem IsClassConfigPart.exists_collarWidth (hσ : IsClassConfigPart σ β) (i : Fin (k + 1))
    {T : Set ((Fin n → ℝ) × TopologicalSimplex a.len)} (hT : IsCompact T)
    (hbox : T ⊆ σ.family.intervals.box) :
    ∃ c, 0 < c ∧ ∀ z : Point n a.len × (ConfigValue X × P), timeParam z.1 ∈ T →
      codim z.2.1 ≤ i → z.1.1.1 (radialCoord (k + 1) i) < c →
        (z ∈ liftStrata σ β ↔ (z.1, z.2.1) ∈ coneSet i (classSlice σ β z.2.2)) := by
  refine hT.induction_on (p := fun s ↦ ∃ c, 0 < c ∧ ∀ z : Point n a.len × (ConfigValue X × P),
      timeParam z.1 ∈ s → codim z.2.1 ≤ i → z.1.1.1 (radialCoord (k + 1) i) < c →
        (z ∈ liftStrata σ β ↔ (z.1, z.2.1) ∈ coneSet i (classSlice σ β z.2.2)))
    ⟨1, one_pos, fun _ h ↦ absurd h (notMem_empty _)⟩
    (fun s t hst ⟨c, hc, h⟩ ↦ ⟨c, hc, fun z hz ↦ h z (hst hz)⟩)
    (fun s t ⟨c, hc, h⟩ ⟨c', hc', h'⟩ ↦ ⟨min c c', lt_min hc hc', fun z hz hi hr ↦
      hz.elim (fun hs ↦ h z hs hi (hr.trans_le (min_le_left _ _)))
        fun ht ↦ h' z ht hi (hr.trans_le (min_le_right _ _))⟩)
    fun q hq ↦ ?_
  obtain ⟨O, hO, hqO, c, hc, h⟩ := hσ.collar i q (hbox hq)
  exact ⟨O, mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hqO), c, hc, h⟩

/-- **Moves by features keep class configurations.** -/
theorem IsClassConfigPart.moveClass (hkn : k + 1 ≤ n) (hσ : IsClassConfigPart σ β)
    (hΦ : IsConfigFeature n (k + 1) Φ) (hF : IsFeatureMove Φ σ.1 F) (h : F.Fits σ.1) :
    IsClassConfigPart (Collar.moveClass σ h) β := by
  have happ : ∀ p : Point n a.len, (F.apply p).1.1 = p.1.1 := fun p ↦ by rw [apply_eq hF]
  have hrep : ∀ (p : Point n a.len) (hp : p ∈ σ.family.part β) (w : ConfigValue X) (u : P),
      classMovedValue F p (value σ ⟨p, σ.family.mem_total_of_mem_part hp⟩) = classMk w u →
        ∃ v, value σ ⟨p, σ.family.mem_total_of_mem_part hp⟩ = classMk v u ∧
          movedValue F p v = w := fun p hp w u hw ↦ by
    obtain ⟨v₀, u₀, hv₀⟩ := exists_classMk_eq (value σ ⟨p, σ.family.mem_total_of_mem_part hp⟩)
    rw [← hv₀] at hw ⊢
    obtain ⟨g, hg, hgu⟩ := classMk_eq_classMk_iff.1 hw
    exact ⟨pointRotate g v₀, by rw [← hgu, classMk_pointRotate],
      (movedValue_pointRotate F p g v₀).trans hg⟩
  refine ⟨?_, ?_, ?_, ?_, fun i q₀ hq₀ ↦ ?_⟩
  rotate_right
  · obtain ⟨R, hbound, hR⟩ := exists_bound hF h.chart
    obtain ⟨Kt, hKt, hKbox, hsupp⟩ := hF.support
    obtain ⟨T, hT, hqT, hTbox⟩ := exists_compact_subset σ.family.intervals.isOpen_box hq₀
    obtain ⟨c₁, hc₁, hwidth⟩ :=
      hσ.exists_collarWidth i (hT.union hKt) (union_subset hTbox hKbox)
    obtain ⟨c₂, hc₂, hcol⟩ := hΦ.eq_of_collar i
    refine ⟨interior T, isOpen_interior, hqT, min c₁ c₂, lt_min hc₁ hc₂,
      fun ⟨x, v, u⟩ hzO hzi hzr ↦ ?_⟩
    exact mem_moved_iff_mem_coneSet (z := (x, v)) i hR hcol hsupp
      (Old := fun p w ↦ ∃ hp : p ∈ σ.family.part β,
        value σ ⟨p, σ.family.mem_total_of_mem_part hp⟩ = classMk w u)
      (fun p _ ⟨hp, _⟩ ↦ hbound _ _ _ (σ.family.mem_total_of_mem_part hp))
      (fun p w ⟨hp, hw⟩ hj ↦ hσ.support ⟨p, _⟩ hp _
        (by rw [hw, classCodim_classMk, hj]; exact radialCoord_notMem i))
      (hσ.mem_classSlice_iff hkn u) (hσ.mem_classSlice_moveClass_iff hkn hΦ hF h u)
      (fun z hz hzi hzr ↦ hwidth (z.1, z.2, u) hz hzi hzr) hzO hzi
      (hzr.trans_le (min_le_left _ _)) (hzr.trans_le (min_le_right _ _))
  all_goals rintro ⟨_, hmem⟩ ⟨p, hp, rfl⟩
  all_goals
    have hval := value_moveClass_apply h p (σ.family.mem_total_of_mem_part hp) hmem
  · rw [hval]
    obtain ⟨v, u, hv⟩ := exists_classMk_eq (value σ ⟨p, σ.family.mem_total_of_mem_part hp⟩)
    have hs := hσ.standIn ⟨p, σ.family.mem_total_of_mem_part hp⟩ hp
    rw [← hv] at hs ⊢
    show IsStandIn n (codim v) (F.apply p).1.1
    rw [happ]
    exact hs
  · intro w u hw y hy hfold
    obtain ⟨v, hv, rfl⟩ := hrep p hp w u (hval.symm.trans hw)
    have hfold' : foldedCoord y v = foldedCoord p.1.1 v :=
      hfold.trans (congrArg (fun x ↦ foldedCoord x v) (happ p))
    obtain ⟨hq, hqv⟩ := hσ.invariant ⟨p, σ.family.mem_total_of_mem_part hp⟩ hp v u hv y hy hfold'
    obtain ⟨hq₁, -⟩ := hσ.exists_foldConfig hkn hq (hqv.trans hv)
    obtain ⟨hp₁, -⟩ := hσ.exists_foldConfig hkn hp hv
    obtain ⟨happly, hmoved⟩ := apply_and_movedValue_eq_of_fold hΦ hF h v
      (σ.family.mem_total_of_mem_part hq) (σ.family.mem_total_of_mem_part hp)
      (σ.family.mem_total_of_mem_part hq₁) (σ.family.mem_total_of_mem_part hp₁) hfold'
    have hq' : ((y, (F.apply p).1.2), (F.apply p).2) ∈ h.moveFamily.part β :=
      happly ▸ mem_image_of_mem _ hq
    refine ⟨hq', ?_⟩
    refine (congrArg (value (Collar.moveClass σ h)) (Subtype.ext happly.symm)).trans
      ((value_moveClass_apply h _ (σ.family.mem_total_of_mem_part hq)
        ((Collar.moveClass σ h).family.mem_total_of_mem_part (mem_image_of_mem _ hq))).trans ?_)
    rw [hw, hqv.trans hv]
    exact congrArg (fun x ↦ classMk x u) hmoved
  · rw [hval]
    obtain ⟨v, u, hv⟩ := exists_classMk_eq (value σ ⟨p, σ.family.mem_total_of_mem_part hp⟩)
    have hs := hσ.support ⟨p, σ.family.mem_total_of_mem_part hp⟩ hp
    rw [← hv] at hs ⊢
    intro q hq
    show coordPart n (F.apply p).1.1 q = 0
    rw [happ]
    exact hs q hq
  · intro w u hw hpos
    obtain ⟨v, hv, rfl⟩ := hrep p hp w u (hval.symm.trans hw)
    have hpos' := fun q hq ↦
      (hpos q hq).trans_eq (congrArg (fun x ↦ coordPart n x q) (happ p))
    obtain ⟨hli, hd⟩ := hσ.frame ⟨p, σ.family.mem_total_of_mem_part hp⟩ hp v u hv hpos'
    exact frame_movedValue hF h (σ.family.mem_total_of_mem_part hp) v hpos' hli hd

/-- A class configuration moved by a feature move is a class configuration. -/
theorem IsClassConfig.moveClass (hkn : k + 1 ≤ n) (hσ : IsClassConfig σ)
    (hΦ : IsConfigFeature n (k + 1) Φ) (hF : IsFeatureMove Φ σ.1 F) (h : F.Fits σ.1) :
    IsClassConfig (Collar.moveClass σ h) := fun β ↦ (hσ β).moveClass hkn hΦ hF h

end CobordismSingularities.Collar
