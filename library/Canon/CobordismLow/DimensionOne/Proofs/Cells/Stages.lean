import Canon.CobordismLow.DimensionOne.Proofs.Cells.Classes
import Canon.CobordismLow.DimensionOne.Proofs.Cells.Extends

/-!
# The induction over the stages

The stages are well ordered and each stage without a predecessor is the limit of an increasing
sequence: along the first slab, along the number of slabs and along the weight.  So if every
stage above that of the cap extends, the families of straight components and caps extend to all
families.

## Main results

* `CobordismLow.DimensionOne.Cells.extendsOn_stages`: extension from the base to all families.
-/

open CategoryTheory Simplicial HigherCat

namespace CobordismLow.DimensionOne.Cells

open Local

open Lists

/-- Every stage is given by its three entries. -/
theorem exists_eq_mkStage (σ : Stage) : ∃ a b c, σ = mkStage a b c :=
  ⟨(ofLex σ).1, (ofLex (ofLex σ).2).1, (ofLex (ofLex σ).2).2, rfl⟩

/-- A family in the union of an increasing sequence of stage sets lies in one of them. -/
theorem exists_mem_stageClass {D : ℕ → LowerSet Stage} (hD : Monotone D) {m k : ℕ}
    {F : Family m k} (h : ∀ i, ∀ l ∈ F.lists i, ∃ n, stage l ∈ D n) :
    ∃ n, (stageClass (D n)).Mem F := by
  classical
  choose f hf using h
  refine ⟨Finset.univ.sup fun i ↦ (F.lists i).attach.sup fun l ↦ f i l.1 l.2, fun i l hl ↦
    hD ?_ (hf i l hl)⟩
  exact (Finset.le_sup (f := fun l : {l // l ∈ F.lists i} ↦ f i l.1 l.2)
      (Finset.mem_attach _ ⟨l, hl⟩)).trans
    (Finset.le_sup (f := fun i ↦ (F.lists i).attach.sup fun l ↦ f i l.1 l.2) (Finset.mem_univ i))

/-- The union of the subdiagrams of an increasing sequence of stage sets. -/
theorem iUnion_sub_stageClass {D : ℕ → LowerSet Stage} {E : LowerSet Stage} (hD : Monotone D)
    (hE : ∀ σ, σ ∈ E ↔ ∃ n, σ ∈ D n) :
    Sub.iUnion (fun n ↦ (stageClass (D n)).sub) = (stageClass E).sub := by
  refine Sub.ext fun z ↦ ⟨fun ⟨n, hz⟩ i l hl ↦ (hE _).2 ⟨n, hz i l hl⟩, fun hz ↦ ?_⟩
  exact exists_mem_stageClass hD fun i l hl ↦ (hE _).1 (hz i l hl)

variable {G : Diagram} {base : Sub listsDiagram}
  {P : (Canon.mapSpace base.toDiagram G) _⦋0⦌ → Prop}

variable (P) in
/-- Extension from one set of stages to another. -/
def StagesExtend (D E : LowerSet Stage) : Prop :=
  ∀ (h₀ : base ≤ (stageClass D).sub) (h : (stageClass D).sub ≤ (stageClass E).sub),
    ExtendsOn P h₀ h

/-- Extensions between sets of stages compose. -/
theorem StagesExtend.trans {D D' E : LowerSet Stage} (hDD' : D ≤ D') (hD'E : D' ≤ E)
    (h₁ : StagesExtend P D D') (h₂ : StagesExtend P D' E) : StagesExtend P D E :=
  fun h₀ _ ↦ (h₁ h₀ (FamilyClass.sub_mono (stageClass_mono hDD'))).trans
    (h₂ (h₀.trans (FamilyClass.sub_mono (stageClass_mono hDD')))
      (FamilyClass.sub_mono (stageClass_mono hD'E)))

/-- Extensions pass to the union of an increasing sequence. -/
theorem StagesExtend.iUnion {D : ℕ → LowerSet Stage} {E : LowerSet Stage} (hD : Monotone D)
    (hE : ∀ σ, σ ∈ E ↔ ∃ n, σ ∈ D n) (h : ∀ n, StagesExtend P (D n) (D (n + 1))) :
    StagesExtend P (D 0) E := by
  intro h₀ hle
  have hs : ∀ {m n}, m ≤ n → (stageClass (D m)).sub ≤ (stageClass (D n)).sub :=
    fun hmn ↦ FamilyClass.sub_mono (stageClass_mono (hD hmn))
  have key := ExtendsOn.iUnion (P := P) (fun n ↦ (stageClass (D n)).sub)
    (fun n ↦ hs n.le_succ) (fun n ↦ h₀.trans (hs n.zero_le))
    fun n ↦ h n (h₀.trans (hs n.zero_le)) (hs n.le_succ)
  revert hle
  rw [← iUnion_sub_stageClass hD hE]
  exact fun _ ↦ key

variable (step : ∀ σ, mkStage 1 1 1 < σ → StagesExtend P (LowerSet.Iio σ) (LowerSet.Iic σ))

include step

/-- The stages with given weight and number of slabs, from a given first slab on. -/
theorem stagesExtend_row {n k a₀ : ℕ} (h : mkStage 1 1 1 < mkStage n k a₀) :
    StagesExtend P (LowerSet.Iio (mkStage n k a₀)) (LowerSet.Iio (mkStage n (k + 1) 0)) := by
  refine StagesExtend.iUnion (D := fun a ↦ LowerSet.Iio (mkStage n k (a₀ + a)))
    (fun a a' ha x hx ↦ ?_) (fun x ↦ ?_) fun a ↦ ?_
  · obtain ⟨p, q, r, rfl⟩ := exists_eq_mkStage x
    simp only [LowerSet.coe_Iio, Set.mem_Iio, mkStage_lt_iff] at hx ⊢
    omega
  · obtain ⟨p, q, r, rfl⟩ := exists_eq_mkStage x
    simp only [LowerSet.mem_Iio_iff, mkStage_lt_iff]
    exact ⟨fun hx ↦ ⟨r + 1, by omega⟩, fun ⟨_, hx⟩ ↦ by omega⟩
  · have e : LowerSet.Iio (mkStage n k (a₀ + (a + 1))) =
        LowerSet.Iic (mkStage n k (a₀ + a)) := LowerSet.ext (Set.ext fun x ↦ by
      obtain ⟨p, q, r, rfl⟩ := exists_eq_mkStage x
      simp only [LowerSet.coe_Iio, LowerSet.coe_Iic, Set.mem_Iio, Set.mem_Iic, ← not_lt,
        mkStage_lt_iff]
      omega)
    rw [e]
    exact step _ (by rw [mkStage_lt_iff] at h ⊢; omega)

/-- The stages with given weight, from a given number of slabs on. -/
theorem stagesExtend_weight {n k₀ : ℕ} (h : mkStage 1 1 1 < mkStage n k₀ 0) :
    StagesExtend P (LowerSet.Iio (mkStage n k₀ 0)) (LowerSet.Iio (mkStage (n + 1) 0 0)) := by
  refine StagesExtend.iUnion (D := fun k ↦ LowerSet.Iio (mkStage n (k₀ + k) 0))
    (fun k k' hk x hx ↦ ?_) (fun x ↦ ?_) fun k ↦ stagesExtend_row step ?_
  · obtain ⟨p, q, r, rfl⟩ := exists_eq_mkStage x
    simp only [LowerSet.coe_Iio, Set.mem_Iio, mkStage_lt_iff] at hx ⊢
    omega
  · obtain ⟨p, q, r, rfl⟩ := exists_eq_mkStage x
    simp only [LowerSet.mem_Iio_iff, mkStage_lt_iff]
    exact ⟨fun hx ↦ ⟨q + 1, by omega⟩, fun ⟨_, hx⟩ ↦ by omega⟩
  · rw [mkStage_lt_iff] at h ⊢
    omega

omit step in
/-- The stages up to that of the cap are those below the next first slab. -/
theorem Iic_cap_eq : LowerSet.Iic (mkStage 1 1 1) = LowerSet.Iio (mkStage 1 1 2) :=
  LowerSet.ext (Set.ext fun x ↦ by
    obtain ⟨p, q, r, rfl⟩ := exists_eq_mkStage x
    simp only [LowerSet.coe_Iio, LowerSet.coe_Iic, Set.mem_Iio, Set.mem_Iic, ← not_lt,
      mkStage_lt_iff]
    omega)

/-- If every stage above that of the cap extends, the straight components and caps extend to all
families. -/
theorem extendsOn_stages (h₀ : base ≤ (stageUpTo (mkStage 1 1 1)).sub)
    (h : (stageUpTo (mkStage 1 1 1)).sub ≤ Sub.full listsDiagram) : ExtendsOn P h₀ h := by
  have hfull : (stageClass ⊤).sub = Sub.full listsDiagram :=
    Sub.ext fun z ↦ ⟨fun _ ↦ trivial, fun _ _ _ _ ↦ trivial⟩
  have hfirst : StagesExtend P (LowerSet.Iio (mkStage 1 1 2)) (LowerSet.Iio (mkStage 2 0 0)) := by
    refine StagesExtend.trans ?_ ?_ (stagesExtend_row step ?_) (stagesExtend_weight step ?_)
    all_goals first
      | (rw [mkStage_lt_iff]; omega)
      | (intro x hx
         obtain ⟨p, q, r, rfl⟩ := exists_eq_mkStage x
         simp only [LowerSet.coe_Iio, Set.mem_Iio, mkStage_lt_iff] at hx ⊢
         omega)
  have hrest : StagesExtend P (LowerSet.Iio (mkStage 2 0 0)) ⊤ := by
    refine StagesExtend.iUnion (D := fun n ↦ LowerSet.Iio (mkStage (n + 2) 0 0))
      (fun n n' hn x hx ↦ ?_) (fun x ↦ ⟨fun _ ↦ ?_, fun _ ↦ trivial⟩) fun n ↦
      stagesExtend_weight step ?_
    · obtain ⟨p, q, r, rfl⟩ := exists_eq_mkStage x
      simp only [LowerSet.coe_Iio, Set.mem_Iio, mkStage_lt_iff] at hx ⊢
      omega
    · obtain ⟨p, q, r, rfl⟩ := exists_eq_mkStage x
      exact ⟨p, by rw [LowerSet.mem_Iio_iff, mkStage_lt_iff]; omega⟩
    · rw [mkStage_lt_iff]
      omega
  have hle : LowerSet.Iio (mkStage 1 1 2) ≤ LowerSet.Iio (mkStage 2 0 0) := fun x hx ↦ by
    obtain ⟨p, q, r, rfl⟩ := exists_eq_mkStage x
    simp only [LowerSet.coe_Iio, Set.mem_Iio, mkStage_lt_iff] at hx ⊢
    omega
  have key := hfirst.trans hle le_top hrest
  revert h₀ h
  rw [← hfull, stageUpTo, Iic_cap_eq]
  exact fun h₀ h ↦ key h₀ h

end CobordismLow.DimensionOne.Cells
