import Canon.CobordismLow.Structured.Proofs.Tower.Margin

/-!
# Bordisms all of whose points satisfy a condition

A condition on the points of families which only sees the member near the point, with its values,
and which is open on each family cuts out a subdiagram: the families all of whose points satisfy
it.  It contains with a family all its pieces, is decided near each parameter and has margins.
As the slabs of a valid chain cover a family, it contains every member of a tower of stages whose
first member it contains.

## Main definitions

* `CobordismLow.Tower.IsPointProperty P`, `CobordismLow.Tower.pointSub hP`.

## Main results

* `CobordismLow.Tower.exists_piece_of_mem_nextStage`: the slabs cover.
* `CobordismLow.Tower.stageTower_le_pointSub`.
* `CobordismLow.Tower.isHereditary_pointSub`, `isLocalInParameter_pointSub`.
* `CobordismLow.Tower.hasWindowMargin_pointSub`, `hasMargin_pointSub`.
-/

open CategoryTheory Simplicial Opposite Set Filter Canon Canon.Bordism HigherCat
open scoped Topology

noncomputable section

namespace CobordismLow.Tower

open Opens (fieldBord value)

variable {n : ℕ} (D : FieldType n)

/-- A condition on the points of families. -/
abbrev PointProperty : Type :=
  ∀ ⦃m : ℕ⦄ ⦃k : Fin n → ℕ⦄ ⦃a : SimplexCategory⦄ (σ : StructuredFamily (fieldStructure D) m k a),
    σ.family.total → Prop

variable {D}

/-- Two families look alike at two points with the same coordinates: near them the members at
their parameters are the same, with the same values. -/
structure IsAlikeAt {m m' : ℕ} {k k' : Fin n → ℕ} {a b : SimplexCategory}
    (σ : StructuredFamily (fieldStructure D) m k a) (p : σ.family.total)
    (τ : StructuredFamily (fieldStructure D) m' k' b) (q : τ.family.total) : Prop where
  /-- The two points lie at the same place. -/
  fst_eq : q.1.1 = p.1.1
  /-- Near that place the two fibres have the same points. -/
  mem_iff : ∀ᶠ z in 𝓝 q.1.1, ((z, q.1.2) : Point n b.len) ∈ τ.family.total ↔
    ((z, p.1.2) : Point n a.len) ∈ σ.family.total
  /-- The two fibres carry the same values. -/
  value_eq : ∀ z (hz : ((z, q.1.2) : Point n b.len) ∈ τ.family.total)
    (hz' : ((z, p.1.2) : Point n a.len) ∈ σ.family.total),
      value τ ⟨(z, q.1.2), hz⟩ = value σ ⟨(z, p.1.2), hz'⟩

/-- A point of a piece looks like the point of the family under it. -/
theorem isAlikeAt_of_isPiece {i m m' : ℕ} {k k' : Fin n → ℕ} {a b : SimplexCategory}
    {σ : StructuredFamily (fieldStructure D) m k a}
    {τ : StructuredFamily (fieldStructure D) m' k' b}
    {c : C(TopologicalSimplex b.len, TopologicalSimplex a.len)} (h : Stage.IsPiece i σ τ c)
    (q : τ.family.total) : IsAlikeAt σ ⟨(q.1.1, c q.1.2), h.mem_total q.1 q.2⟩ τ q where
  fst_eq := rfl
  mem_iff := by
    have hc : Continuous fun z : Ambient n ↦ ((z, q.1.2) : Point n b.len) :=
      continuous_id.prodMk continuous_const
    exact ((hc.tendsto q.1.1).eventually (h.eventually q.1 q.2)).mono fun z hz ↦
      ⟨fun hzτ ↦ h.mem_total _ hzτ, hz⟩
  value_eq _ hz _ := h.value_eq _ hz

/-- A point of a window looks like the point of the family under it. -/
theorem IsWindowAt.isAlikeAt {j m m' : ℕ} {k k' : Fin n → ℕ} {a : SimplexCategory}
    {σ : StructuredFamily (fieldStructure D) m k a} {x : TopologicalSimplex a.len} {c : Scale 0}
    {ρ : StructuredFamily (fieldStructure D) m' k' (SimplexCategory.mk 0)}
    (h : IsWindowAt σ x c j ρ) (q : ρ.family.total) :
    IsAlikeAt σ ⟨(q.1.1, x), ((h.mem_iff q.1).1 q.2).2⟩ ρ q where
  fst_eq := rfl
  mem_iff := by
    have hc : Continuous fun z : Ambient n ↦ ((z, q.1.2) : Point n 0) :=
      continuous_id.prodMk continuous_const
    exact ((hc.tendsto q.1.1).eventually
      ((ρ.family.intervals.isOpen_box.preimage continuous_timeParam).eventually_mem
        ((h.mem_iff q.1).1 q.2).1)).mono fun z hz ↦ (h.mem_iff _).trans (and_iff_right hz)
  value_eq _ hz _ := h.value_eq _ hz

/-- A condition which only sees the member near the point, with its values, and which is open on
each family. -/
structure IsPointProperty (P : PointProperty D) : Prop where
  /-- Points that look alike satisfy the condition together. -/
  congr : ∀ {m m' : ℕ} {k k' : Fin n → ℕ} {a b : SimplexCategory}
    {σ : StructuredFamily (fieldStructure D) m k a}
    {τ : StructuredFamily (fieldStructure D) m' k' b} {p : σ.family.total} {q : τ.family.total},
    IsAlikeAt σ p τ q → (P τ q ↔ P σ p)
  /-- The points satisfying the condition form an open set. -/
  isOpen : ∀ {m : ℕ} {k : Fin n → ℕ} {a : SimplexCategory}
    (σ : StructuredFamily (fieldStructure D) m k a), _root_.IsOpen {p | P σ p}

variable {P : PointProperty D}

/-- All points of a piece of a family all of whose points satisfy the condition do. -/
theorem IsPointProperty.forall_piece (hP : IsPointProperty P) {i m m' : ℕ} {k k' : Fin n → ℕ}
    {a b : SimplexCategory} {σ : StructuredFamily (fieldStructure D) m k a}
    {τ : StructuredFamily (fieldStructure D) m' k' b}
    {c : C(TopologicalSimplex b.len, TopologicalSimplex a.len)} (hτ : Stage.IsPiece i σ τ c)
    (h : ∀ p, P σ p) (q : τ.family.total) : P τ q :=
  (hP.congr (isAlikeAt_of_isPiece hτ q)).2 (h _)

/-- The families all of whose points satisfy the condition. -/
def pointSub (hP : IsPointProperty P) : Local.Sub (fieldBord D) :=
  Local.Sub.ofMem
    (fun {_ _} σ ↦ ∀ p, P (σ : StructuredFamily (fieldStructure D) _ _ _) p)
    (fun f σ h ↦ hP.forall_piece (Stage.isPiece_simplicial 0 f σ) h)
    fun f _ σ h ↦ hP.forall_piece (Stage.isPiece_map 0 f σ) h

variable (hP : IsPointProperty P)

/-- The families of a point condition contain with a family all its pieces. -/
theorem isHereditary_pointSub (i : ℕ) : Stage.IsHereditary (pointSub hP) i :=
  fun _ _ _ _ _ _ _ hτ h ↦ hP.forall_piece hτ h

/-- A condition on all points is decided near each parameter. -/
theorem isLocalInParameter_pointSub : IsLocalInParameter (pointSub hP) := by
  intro d l x h p
  obtain ⟨O, -, hs, hu⟩ := h p.1.2
  let xs : StructuredFamily (fieldStructure D) _ _ (SimplexCategory.mk l) := x
  let u : C(TopologicalSimplex 0, TopologicalSimplex l) := ContinuousMap.const _ p.1.2
  let τ := DimensionOne.pullField (a := SimplexCategory.mk 0) u xs
  have hq : ((p.1.1, (stdSimplex.vertex 0 : TopologicalSimplex 0)) : Point n 0) ∈
      τ.family.total := by
    obtain ⟨β, hβ⟩ := mem_iUnion.1 p.2
    exact mem_iUnion.2 ⟨β, hβ⟩
  exact (hP.congr (isAlikeAt_of_isPiece (Stage.isPiece_pullField 0 xs u) ⟨_, hq⟩)).1
    (hu u (by rintro _ ⟨y, rfl⟩; exact hs) ⟨_, hq⟩)

/-- Such families have the margin property for windows. -/
theorem hasWindowMargin_pointSub : HasWindowMargin (pointSub hP) := by
  intro m k a σ r x c hc d ρ hw hρ lo hi hlohi
  let pt : TopologicalSimplex 0 := stdSimplex.vertex 0
  have hr : r.1 x < 1 := (hc pt).trans_le (c.2 pt).2
  let c₀ : ℝ := (r.1 x + 1) / 2
  have hrc : r.1 x < c₀ := by simp only [c₀]; linarith
  let Q : Point n a.len → Prop := fun z ↦ ∀ hz : z ∈ σ.family.total, P σ ⟨z, hz⟩
  have hev : ∀ᶠ s in 𝓝 x, ∀ z ∈ closedWindow σ r c₀ 0 lo hi, z.2 = s → Q z := by
    refine eventually_forall_fibre continuous_snd (isCompact_closedWindow σ r
      (by linarith [(r.2 x).1]) (by simp only [c₀]; linarith) 0 lo hi) fun z hz hzx ↦ ?_
    subst hzx
    have hzρ := hw.mem_total_of_mem_closedWindow hc (fun i _ ↦ hlohi i) hz rfl pt
    have hmem : (⟨z, hz.1⟩ : σ.family.total) ∈ {p | P σ p} :=
      (hP.congr (hw.isAlikeAt ⟨_, hzρ⟩)).1 (hρ ⟨_, hzρ⟩)
    obtain ⟨V, hV, hVP⟩ := isOpen_induced_iff.1 (hP.isOpen σ)
    rw [← hVP] at hmem
    filter_upwards [hV.mem_nhds hmem] with y hy _ hyσ
    exact (Set.ext_iff.1 hVP ⟨y, hyσ⟩).1 hy
  refine ⟨{s | ∀ z ∈ closedWindow σ r c₀ 0 lo hi, z.2 = s → Q z} ∩ {s | r.1 s < c₀},
    inter_mem hev ((isOpen_lt r.1.continuous continuous_const).mem_nhds hrc),
    fun {d' L'} τ u hu hτ hspan q ↦ ?_⟩
  have hτσ : Stage.IsPiece 0 σ (τ : StructuredFamily (fieldStructure D) _ _ _) u :=
    (isPiece_trim r σ).trans hτ
  refine (hP.congr (isAlikeAt_of_isPiece hτσ q)).2 ?_
  exact (hu ⟨_, rfl⟩).1 _
    (mem_closedWindow_of_isPiece hτ (fun i _ ↦ hspan i) q.2 (hu ⟨_, rfl⟩).2.le) rfl _

/-- A number in the span of a row of nonempty intervals is above the start of one of them and
below the end of it or of the next. -/
theorem exists_neighbours {N : ℕ} (lo hi : Fin (N + 1) → ℝ) (hlt : ∀ e, lo e < hi e) {t : ℝ}
    (h₀ : lo 0 < t) (h₁ : t < hi (Fin.last N)) :
    ∃ e e' : Fin (N + 1), e ≤ e' ∧ (e' : ℕ) ≤ (e : ℕ) + 1 ∧ lo e < t ∧ t < hi e' := by
  let A := Finset.univ.filter fun e ↦ lo e < t
  have hA : A.Nonempty := ⟨0, Finset.mem_filter.2 ⟨Finset.mem_univ _, h₀⟩⟩
  let e := A.max' hA
  have he : lo e < t := (Finset.mem_filter.1 (A.max'_mem hA)).2
  by_cases hh : t < hi e
  · exact ⟨e, e, le_rfl, Nat.le_succ _, he, hh⟩
  have hne : e ≠ Fin.last _ := fun e' ↦ hh (e' ▸ h₁)
  obtain ⟨e₀, he₀⟩ := Fin.exists_castSucc_eq.2 hne
  have hlo : t ≤ lo e₀.succ := by
    by_contra hgt
    have := A.le_max' _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, not_le.1 hgt⟩)
    exact absurd (this.trans_eq he₀.symm) (not_le.2 (Fin.castSucc_lt_succ (i := e₀)))
  refine ⟨e, e₀.succ, ?_, ?_, he, hlo.trans_lt (hlt _)⟩
  · rw [← he₀]
    exact (Fin.castSucc_lt_succ (i := e₀)).le
  · rw [← he₀]
    simp

/-- Each point of a member of the next stage lies in a piece in the subdiagram: the slabs of a
valid chain cover. -/
theorem exists_piece_of_mem_nextStage {Y : Local.Sub (fieldBord D)} {i : Fin n}
    {d : Local.Index n} {L : SimplexCategoryᵒᵖ} {σ : ((fieldBord D).obj d).obj L}
    (h : (Stage.nextStage Y i).Mem σ)
    (p : (StructuredFamily.family (σ : StructuredFamily (fieldStructure D) _ _ _)).total) :
    ∃ (d' : Local.Index n) (τ : ((fieldBord D).obj d').obj (op (SimplexCategory.mk 0)))
      (c : C(TopologicalSimplex 0, TopologicalSimplex L.unop.len))
      (q : (StructuredFamily.family (τ : StructuredFamily (fieldStructure D) _ _ _)).total),
      Y.Mem τ ∧ Stage.IsPiece i (σ : StructuredFamily (fieldStructure D) _ _ _)
        (τ : StructuredFamily (fieldStructure D) _ _ _) c ∧
        q.1.1 = p.1.1 ∧ c q.1.2 = p.1.2 := by
  classical
  obtain ⟨S, O, -, hs, hO⟩ := h p.1.2
  let c : C(TopologicalSimplex 0, TopologicalSimplex L.unop.len) := ContinuousMap.const _ p.1.2
  let σ₀ : ((fieldBord D).obj d).obj (op (SimplexCategory.mk 0)) :=
    (Stage.fieldPullbacks D).pull (b := L.unop.len) c σ
  have hS : (Stage.validMarking Y i).Holds σ₀ S :=
    hO c (by rintro _ ⟨y, rfl⟩; exact hs)
  let pt : TopologicalSimplex 0 := stdSimplex.vertex 0
  let ρ : StructuredFamily (fieldStructure D) _ _ (SimplexCategory.mk 0) := Stage.insertFam hS
  have hρσ : Stage.IsPiece i (σ : StructuredFamily (fieldStructure D) _ _ _) ρ c := by
    have h₁ := Stage.isPiece_pullField (b := SimplexCategory.mk 0) (i : ℕ)
      (σ : StructuredFamily (fieldStructure D) _ _ _) c
    exact h₁.trans (Stage.isPiece_insertFam hS)
  have hp : ((p.1.1, pt) : Point n 0) ∈ ρ.family.total := by
    obtain ⟨β, hβ⟩ := mem_iUnion.1 p.2
    exact mem_iUnion.2 ⟨β, hβ⟩
  -- two neighbouring intervals around the time of the point
  let J := ρ.family.intervals i
  let t : ℝ := p.1.1.2 i
  have hbox : J.lo 0 pt < t ∧ t < J.hi (Fin.last _) pt :=
    ρ.family.isBordismFamily_total.mem_box _ hp i
  obtain ⟨e, e', hee, hnext, he, he'⟩ :
      ∃ e e' : Fin (Cuts.insertLevel (StructuredFamily.family
        (σ₀ : StructuredFamily (fieldStructure D) _ _ _)) (Cuts.single i S) i + 1),
            e ≤ e' ∧ (e' : ℕ) ≤ (e : ℕ) + 1 ∧
      J.lo e pt < t ∧ t < J.hi e' pt :=
    exists_neighbours (fun e ↦ J.lo e pt) (fun e ↦ J.hi e pt)
      (fun e ↦ J.lo_lt_hi e pt) hbox.1 hbox.2
  let A := Cuts.insertLevel (StructuredFamily.family
    (σ₀ : StructuredFamily (fieldStructure D) _ _ _)) (Cuts.single i S)
  obtain ⟨g, hg₀, hg₁, hgid⟩ := Stage.exists_clampLevels (k := A) i hee
  let f : SimplexCategory.mk 0 ⟶ SimplexCategory.mk 0 := 𝟙 _
  let τ := StructuredFamily.reindex ρ some g f
  have hid : ∀ s, TopologicalSimplex.map f s = s := fun s ↦ by
    simp [f, TopologicalSimplex.map_id]
  have hends : ∀ j s, (τ.family.intervals j).lo 0 s = (ρ.family.intervals j).lo (g j 0) s ∧
      (τ.family.intervals j).hi (Fin.last _) s =
        (ρ.family.intervals j).hi (g j (Fin.last _)) s := fun j s ↦ by
    change (ρ.family.intervals j).lo (g j 0) (TopologicalSimplex.map f s) = _ ∧
      (ρ.family.intervals j).hi (g j (Fin.last _)) (TopologicalSimplex.map f s) = _
    rw [hid]
    exact ⟨rfl, rfl⟩
  have hτρ : Stage.IsPiece i ρ τ (ContinuousMap.id _) := by
    have := Stage.isPiece_reindex (i : ℕ) ρ some g f
    rwa [show TopologicalSimplex.map f = ContinuousMap.id _ from ContinuousMap.ext hid] at this
  have hq : ((p.1.1, pt) : Point n 0) ∈ τ.family.total := by
    obtain ⟨β, hβ⟩ := mem_iUnion.1 hp
    refine mem_iUnion.2 ⟨β, fun j ↦ ?_, β, rfl, ?_⟩
    · change (τ.family.intervals j).lo 0 pt < p.1.1.2 j ∧
        p.1.1.2 j < (τ.family.intervals j).hi (Fin.last _) pt
      rw [(hends j pt).1, (hends j pt).2]
      rcases eq_or_ne j i with rfl | hj
      · rw [hg₀, hg₁]
        exact ⟨he, he'⟩
      · rw [hgid j hj]
        exact ρ.family.isBordismFamily_total.mem_box _ hp j
    · rw [hid]
      exact hβ
  refine ⟨(d.1, op fun j ↦ SimplexCategory.mk (A j)), τ, c, ⟨_, hq⟩, ?_, ?_, rfl, rfl⟩
  · refine (Stage.slabMarking_insertFam hS).2 e e' hee hnext
      (d' := (d.1, op fun j ↦ SimplexCategory.mk (A j))) (L' := op (SimplexCategory.mk 0)) τ
      (ContinuousMap.id _) hτρ fun s ↦ ?_
    rw [(hends i s).1, (hends i s).2, hg₀, hg₁]
    simp [ρ]
  · simpa using hρσ.trans hτρ

/-- **Slabs decide.** The families of a point condition contain every member of a tower of stages
whose first member they contain. -/
theorem stageTower_le_pointSub {Y : Local.Sub (fieldBord D)} (hY : Y ≤ pointSub hP) :
    ∀ j, Stage.stageTower Y j ≤ pointSub hP := by
  intro j
  induction j with
  | zero => exact hY
  | succ j ih =>
    rcases lt_or_ge j n with hj | hj
    · rw [Stage.stageTower_succ hj]
      intro d L σ hσ p
      obtain ⟨d', τ, c, q, hτ, hpiece, h₁, h₂⟩ := exists_piece_of_mem_nextStage hσ p
      have hq := (hP.congr (isAlikeAt_of_isPiece hpiece q)).1
        (ih _ hτ q)
      rwa [show (⟨(q.1.1, c q.1.2), hpiece.mem_total q.1 q.2⟩ :
        ↥(StructuredFamily.family (σ : StructuredFamily (fieldStructure D) _ _ _)).total) = p from
          Subtype.ext (Prod.ext h₁ h₂)] at hq
    · rw [show Stage.stageTower Y (j + 1) = Stage.stageTower Y j from dif_neg (not_lt.2 hj)]
      exact ih

/-- The families of a point condition have the margin property. -/
theorem hasMargin_pointSub : HasMargin (pointSub hP) := by
  intro d l x r s c hc hx hrs
  have hle := stageTower_le_pointSub hP (Y := pointSub hP) (fun _ _ _ h ↦ h) n
  have hge := Stage.le_stageTower (isHereditary_pointSub hP 0) n le_rfl
  obtain ⟨O, hO, hs, h⟩ := hasMargin_stageTower_of_windowMargin (hasWindowMargin_pointSub hP)
    x r s c hc (hge _ hx) hrs
  exact ⟨O, hO, hs, fun u hu ↦ hle _ (h u hu)⟩

end CobordismLow.Tower
