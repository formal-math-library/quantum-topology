import Canon.CobordismLow.Structured.Proofs.Cuts.Valid
import Canon.CobordismLow.Structured.Proofs.One.Circles.Setting
import Canon.CobordismLow.Structured.Proofs.Stage.Stage

/-!
# Pieces of bordisms with fields

A family is a piece of another one from the direction `i` on, over a map of parameters, when it is
an open part of it with the same values, its box lies in the box, and in the directions before `i`
its intervals are intervals of the other.  A subdiagram which contains with a family all its
pieces is hereditary.  Such a subdiagram gives a condition on spans in the direction `i`: all
pieces inside the span lie in it.  Hereditary subdiagrams are monotone in spans.

## Main definitions

* `CobordismLow.Stage.IsPiece i σ τ c`, `CobordismLow.Stage.IsHereditary Y i`.
* `CobordismLow.Stage.slabCondition Y i σ`: the condition on spans of a family.
* `CobordismLow.Stage.fieldPullbacks D`: pullbacks along continuous maps of parameters.

## Main results

* `CobordismLow.Stage.isSpanMonotone_slabCondition`, `IsHereditary.isSpanMonotone`.
* `CobordismLow.Stage.exists_clampLevels`: maps of levels onto an interval of one direction.
-/

open CategoryTheory Simplicial Opposite Set Canon.Bordism HigherCat
open CobordismLow.Opens (fieldBord value fieldBord_map_apply)

noncomputable section

namespace CobordismLow.Stage

variable {n m m' m'' : ℕ} {k k' k'' : Fin n → ℕ} {a b e : SimplexCategory} {D : FieldType n}

/-- A piece from the direction `i` on: an open part over a map of parameters, with the same
values and a smaller box, whose intervals in the directions before `i` are intervals of the
family. -/
structure IsPiece (i : ℕ) (σ : StructuredFamily (fieldStructure D) m k a)
    (τ : StructuredFamily (fieldStructure D) m' k' b)
    (c : C(Canon.TopologicalSimplex b.len, Canon.TopologicalSimplex a.len)) : Prop where
  mem_total : ∀ p ∈ τ.family.total, (p.1, c p.2) ∈ σ.family.total
  eventually : ∀ p ∈ τ.family.total,
    ∀ᶠ q in nhds p, (q.1, c q.2) ∈ σ.family.total → q ∈ τ.family.total
  value_eq : ∀ p hp, value τ ⟨p, hp⟩ = value σ ⟨(p.1, c p.2), mem_total p hp⟩
  pullback : ∀ j : Fin n, (j : ℕ) < i →
    ∃ θ, Cuts.IsPullback (σ.family.intervals j) (τ.family.intervals j) c θ
  span : ∀ j s, (σ.family.intervals j).lo 0 (c s) ≤ (τ.family.intervals j).lo 0 s ∧
    (τ.family.intervals j).hi (Fin.last _) s ≤ (σ.family.intervals j).hi (Fin.last _) (c s)

namespace IsPiece

variable {i i' : ℕ} {σ : StructuredFamily (fieldStructure D) m k a}
  {τ : StructuredFamily (fieldStructure D) m' k' b}
  {ρ : StructuredFamily (fieldStructure D) m'' k'' e}
  {c : C(Canon.TopologicalSimplex b.len, Canon.TopologicalSimplex a.len)}
  {c' : C(Canon.TopologicalSimplex e.len, Canon.TopologicalSimplex b.len)}

/-- The tangent spaces of a piece are those of the family. -/
theorem verticalTangent_eq (h : IsPiece i σ τ c) {p : Point n b.len} (hp : p ∈ τ.family.total) :
    verticalTangent τ.family.total p = verticalTangent σ.family.total (p.1, c p.2) :=
  verticalTangent_eq_of_eventually
    ((h.eventually p hp).mono fun q hq ↦ ⟨h.mem_total q, hq⟩)

/-- Every family is a piece of itself. -/
protected theorem refl (i : ℕ) (σ : StructuredFamily (fieldStructure D) m k a) :
    IsPiece i σ σ (ContinuousMap.id _) where
  mem_total _ hp := hp
  eventually _ _ := Filter.Eventually.of_forall fun _ h ↦ h
  value_eq _ _ := rfl
  pullback _ _ := ⟨OrderHom.id, Cuts.isPullback_id _⟩
  span _ _ := ⟨le_rfl, le_rfl⟩

/-- A piece of a piece is a piece. -/
theorem trans (h : IsPiece i σ τ c) (h' : IsPiece i τ ρ c') : IsPiece i σ ρ (c.comp c') where
  mem_total p hp := h.mem_total _ (h'.mem_total p hp)
  eventually p hp := by
    have hc : Continuous fun q : Point n e.len ↦ ((q.1, c' q.2) : Point n b.len) :=
      continuous_fst.prodMk (c'.continuous.comp continuous_snd)
    filter_upwards [h'.eventually p hp,
      hc.continuousAt.eventually (h.eventually _ (h'.mem_total p hp))] with q h₁ h₂ hq
    exact h₁ (h₂ hq)
  value_eq p hp := (h'.value_eq p hp).trans (h.value_eq _ _)
  pullback j hj := by
    obtain ⟨θ, hθ⟩ := h.pullback j hj
    obtain ⟨θ', hθ'⟩ := h'.pullback j hj
    exact ⟨θ.comp θ', hθ.comp hθ'⟩
  span j s := ⟨(h.span j (c' s)).1.trans (h'.span j s).1, (h'.span j s).2.trans (h.span j (c' s)).2⟩

/-- A piece from a direction on is one from each earlier direction on. -/
theorem mono (h : IsPiece i σ τ c) (hi : i' ≤ i) : IsPiece i' σ τ c :=
  { h with pullback := fun j hj ↦ h.pullback j (hj.trans_le hi) }

/-- Of two pieces of one family the one inside the other is a piece of it. -/
theorem of_le {τ' : StructuredFamily (fieldStructure D) m'' k'' b} (h : IsPiece i σ τ c)
    (h' : IsPiece i σ τ' c) (hle : τ'.family.total ⊆ τ.family.total)
    (hpull : ∀ j : Fin n, (j : ℕ) < i →
      ∃ θ, Cuts.IsPullback (τ.family.intervals j) (τ'.family.intervals j) id θ)
    (hspan : ∀ j s, (τ.family.intervals j).lo 0 s ≤ (τ'.family.intervals j).lo 0 s ∧
      (τ'.family.intervals j).hi (Fin.last _) s ≤ (τ.family.intervals j).hi (Fin.last _) s) :
    IsPiece i τ τ' (ContinuousMap.id _) where
  mem_total _ hp := hle hp
  eventually p hp := (h'.eventually p hp).mono fun _ hq hqτ ↦ hq (h.mem_total _ hqτ)
  value_eq p hp := (h'.value_eq p hp).trans (h.value_eq p (hle hp)).symm
  pullback := hpull
  span := hspan

end IsPiece

/-- Reindexing labels, intervals and parameters gives a piece from every direction on. -/
theorem isPiece_reindex (i : ℕ) (σ : StructuredFamily (fieldStructure D) m k a)
    (φ : Fin m → Option (Fin m')) (g : ∀ j, Fin (k' j + 1) →o Fin (k j + 1)) (f : b ⟶ a) :
    IsPiece i σ (σ.reindex φ g f) (Canon.TopologicalSimplex.map f) where
  mem_total p hp := by
    obtain ⟨β', -, β, -, hβ⟩ := mem_iUnion.1 hp
    exact σ.family.mem_total_of_mem_part hβ
  eventually p hp := by
    obtain ⟨β', hbox, β, hφ, hβ⟩ := mem_iUnion.1 hp
    filter_upwards [((σ.family.intervals.reindex g f).isOpen_box.preimage
        continuous_timeParam).eventually_mem hbox,
      IsBordismFamily.eventually_eq_or_notMem σ.family.isBordismFamily σ.family.disjoint f hβ
        (σ.family.intervals.mapsTo_box_reindex g f (x := timeParam p) hbox)]
      with q hqbox hall hq
    obtain ⟨γ, hγ⟩ := mem_iUnion.1 hq
    obtain rfl := (hall γ).resolve_right fun h ↦ h hγ
    exact mem_iUnion.2 ⟨β', hqbox, γ, hφ, hγ⟩
  value_eq _ _ := rfl
  pullback j _ := ⟨g j, Cuts.isPullback_reindex _ _ f⟩
  span j s := ⟨(σ.family.intervals j).monotone_lo _ (Fin.zero_le _),
    (σ.family.intervals j).monotone_hi _ (Fin.le_last _)⟩

/-- Two levels in a direction are the outer ones of some maps of levels keeping all other
directions. -/
theorem exists_clampLevels (i : Fin n) {e e' : Fin (k i + 1)} (h : e ≤ e') :
    ∃ g : ∀ j, Fin (k j + 1) →o Fin (k j + 1),
      g i 0 = e ∧ g i (Fin.last _) = e' ∧ ∀ j, j ≠ i → g j = OrderHom.id := by
  refine ⟨Function.update (fun _ ↦ OrderHom.id) i ⟨fun y ↦ min (max y e) e',
    fun _ _ h ↦ min_le_min_right _ (max_le_max_right _ h)⟩, ?_, ?_,
    fun j hj ↦ Function.update_of_ne hj _ _⟩
  · rw [Function.update_self]
    show min (max 0 e) e' = e
    rw [max_eq_right (Fin.zero_le e), min_eq_left h]
  · rw [Function.update_self]
    show min (max (Fin.last _) e) e' = e'
    rw [max_eq_left (Fin.le_last e), min_eq_right (Fin.le_last e')]

/-- The pullback along a continuous map of parameters is a piece from every direction on. -/
theorem isPiece_pullField (i : ℕ) (σ : StructuredFamily (fieldStructure D) m k a)
    (u : C(Canon.TopologicalSimplex b.len, Canon.TopologicalSimplex a.len)) :
    IsPiece i σ (DimensionOne.pullField u σ) u where
  mem_total p hp := (DimensionOne.pullPoint u σ.1 ⟨p, hp⟩).2
  eventually p hp := Filter.Eventually.of_forall fun q hq ↦ by
    obtain ⟨β, hβ⟩ := mem_iUnion.1 hq
    exact mem_iUnion.2 ⟨β, hβ⟩
  value_eq _ _ := rfl
  pullback j _ := ⟨OrderHom.id, fun _ _ ↦ ⟨rfl, rfl⟩⟩
  span _ _ := ⟨le_rfl, le_rfl⟩

/-- Pullbacks along maps of parameters commute with maps of labels and intervals. -/
theorem pullField_reindex (σ : StructuredFamily (fieldStructure D) m k a)
    (φ : Fin m → Option (Fin m')) (g : ∀ j, Fin (k' j + 1) →o Fin (k j + 1))
    (u : C(Canon.TopologicalSimplex b.len, Canon.TopologicalSimplex a.len)) :
    DimensionOne.pullField u (σ.reindex φ g (𝟙 a)) =
      (DimensionOne.pullField u σ).reindex φ g (𝟙 b) := by
  have hu : ∀ s, Canon.TopologicalSimplex.map (𝟙 a) (u s) =
      u (Canon.TopologicalSimplex.map (𝟙 b) s) := fun s ↦ by
    simp [Canon.TopologicalSimplex.map_id]
  refine StructuredFamily.eq_of_value_eq (BordismFamily.ext ?_ (funext fun β ↦ Set.ext fun p ↦ ?_))
    fun p hp hp' ↦ ?_
  · funext j
    refine IntervalFamily.ext (funext fun x ↦ funext fun s ↦ ?_) (funext fun x ↦ funext fun s ↦ ?_)
    · exact congrArg ((σ.family.intervals j).lo (g j x)) (hu s)
    · exact congrArg ((σ.family.intervals j).hi (g j x)) (hu s)
  · change ((p.1.2, u p.2) ∈ (σ.family.intervals.reindex g (𝟙 a)).box ∧ ∃ γ, φ γ = some β ∧
        (p.1, Canon.TopologicalSimplex.map (𝟙 a) (u p.2)) ∈ σ.family.part γ) ↔
      ((p.1.2, p.2) ∈ ((DimensionOne.pullField u σ).family.intervals.reindex g (𝟙 b)).box ∧
        ∃ γ, φ γ = some β ∧
        (p.1, u (Canon.TopologicalSimplex.map (𝟙 b) p.2)) ∈ σ.family.part γ)
    rw [hu]
    refine and_congr_left' (forall_congr' fun j ↦ ?_)
    change p.1.2 j ∈ Ioo ((σ.family.intervals j).lo (g j 0) (Canon.TopologicalSimplex.map (𝟙 a)
        (u p.2))) ((σ.family.intervals j).hi (g j (Fin.last _))
          (Canon.TopologicalSimplex.map (𝟙 a) (u p.2))) ↔ _
    rw [hu]
    rfl
  · exact congrArg (TangentField.value σ.2) (Subtype.ext (Prod.ext rfl (hu p.2)))

variable (D) in
/-- Pullbacks of the bordisms with fields along continuous maps of parameters. -/
def fieldPullbacks : Local.Pullbacks (fieldBord D) where
  pull {_ a b} u σ := DimensionOne.pullField (a := ⦋a⦌) (b := ⦋b⦌) u σ
  pull_map α σ := DimensionOne.pullField_map α σ
  pull_pull _ _ _ := rfl
  map_pull {_ _} f {a b} u σ := (fieldBord_map_apply f _).trans
    ((pullField_reindex (a := ⦋b⦌) (b := ⦋a⦌) σ _ _ u).symm.trans
      (congrArg (DimensionOne.pullField (a := ⦋a⦌) (b := ⦋b⦌) u) (fieldBord_map_apply f σ).symm))

/-- Pieces pull back along continuous maps of parameters. -/
theorem IsPiece.pullField {i : ℕ} {σ : StructuredFamily (fieldStructure D) m k a}
    {τ : StructuredFamily (fieldStructure D) m' k' b}
    {c : C(Canon.TopologicalSimplex b.len, Canon.TopologicalSimplex a.len)} (h : IsPiece i σ τ c)
    (u : C(Canon.TopologicalSimplex e.len, Canon.TopologicalSimplex b.len)) :
    IsPiece i (DimensionOne.pullField (c.comp u) σ) (DimensionOne.pullField u τ)
      (ContinuousMap.id _) := by
  refine (isPiece_pullField i σ (c.comp u)).of_le (h.trans (isPiece_pullField i τ u)) ?_ ?_ ?_
  · intro p hp
    obtain ⟨β, hβ⟩ := mem_iUnion.1 (h.mem_total _ ((DimensionOne.pullPoint u _ ⟨p, hp⟩).2))
    exact mem_iUnion.2 ⟨β, hβ⟩
  · intro j hj
    obtain ⟨θ, hθ⟩ := h.pullback j hj
    exact ⟨θ, fun x s ↦ hθ x (u s)⟩
  · exact fun j s ↦ h.span j (u s)

variable (Y : Local.Sub (fieldBord D)) (i : ℕ) (i₀ : Fin n)

/-- A subdiagram which contains with a family all its pieces from the direction `i` on. -/
def IsHereditary : Prop :=
  ∀ ⦃d d' : Local.Index n⦄ ⦃L L' : SimplexCategoryᵒᵖ⦄ (σ : ((fieldBord D).obj d).obj L)
    (τ : ((fieldBord D).obj d').obj L')
    (c : C(Canon.TopologicalSimplex L'.unop.len, Canon.TopologicalSimplex L.unop.len)),
    IsPiece i (σ : StructuredFamily (fieldStructure D) _ _ _)
      (τ : StructuredFamily (fieldStructure D) _ _ _) c → Y.Mem σ → Y.Mem τ

/-- The condition on spans in the direction `i`: every piece of the family inside the span is in
the subdiagram. -/
def slabCondition (σ : StructuredFamily (fieldStructure D) m k a) : Cuts.SpanCondition a.len :=
  fun lo hi ↦ ∀ {d' : Local.Index n} {L' : SimplexCategoryᵒᵖ}
    (τ : ((fieldBord D).obj d').obj L')
    (c : C(Canon.TopologicalSimplex L'.unop.len, Canon.TopologicalSimplex a.len)),
    IsPiece i₀ σ (τ : StructuredFamily (fieldStructure D) _ _ _) c →
      (∀ s, lo (c s) ≤
          ((StructuredFamily.family (τ : StructuredFamily (fieldStructure D) _ _ _)).intervals
            i₀).lo 0 s ∧
        ((StructuredFamily.family (τ : StructuredFamily (fieldStructure D) _ _ _)).intervals
            i₀).hi (Fin.last _) s ≤ hi (c s)) →
        Y.Mem τ

variable {Y i} {i₀}

/-- The condition on spans passes to smaller spans. -/
theorem isSpanMonotone_slabCondition (σ : StructuredFamily (fieldStructure D) m k a) :
    Cuts.IsSpanMonotone (slabCondition Y i₀ σ) :=
  fun _ _ _ _ hlo _ hhi h _ _ τ c hτ hspan ↦
    h τ c hτ fun s ↦ ⟨(hlo _).trans (hspan s).1, (hspan s).2.trans (hhi _)⟩

/-- The condition on spans of a piece follows from that of the family. -/
theorem IsPiece.slabCondition {σ : StructuredFamily (fieldStructure D) m k a}
    {τ : StructuredFamily (fieldStructure D) m' k' b}
    {c : C(Canon.TopologicalSimplex b.len, Canon.TopologicalSimplex a.len)}
    (h : IsPiece i₀ σ τ c) ⦃lo hi : Canon.TopologicalSimplex a.len → ℝ⦄
    (hP : Stage.slabCondition Y i₀ σ lo hi) :
    Stage.slabCondition Y i₀ τ (lo ∘ c) (hi ∘ c) :=
  fun ρ c' hρ hspan ↦ hP ρ (c.comp c') (h.trans hρ) hspan

/-- All spans of a member of a hereditary subdiagram satisfy the condition. -/
theorem IsHereditary.slabCondition (hY : IsHereditary Y i₀) {d : Local.Index n}
    {L : SimplexCategoryᵒᵖ} {σ : ((fieldBord D).obj d).obj L} (h : Y.Mem σ)
    (lo hi : Canon.TopologicalSimplex L.unop.len → ℝ) :
    Stage.slabCondition Y i₀ (σ : StructuredFamily (fieldStructure D) _ _ _) lo hi :=
  fun τ c hτ _ ↦ hY σ τ c hτ h

/-- The maps of the diagram give pieces from every direction on. -/
theorem isPiece_map (i : ℕ) {d d' : Local.Index n} (f : d ⟶ d') {L : SimplexCategoryᵒᵖ}
    (σ : ((fieldBord D).obj d).obj L) :
    IsPiece i (σ : StructuredFamily (fieldStructure D) _ _ _)
      (((fieldBord D).map f).app L σ : StructuredFamily (fieldStructure D) _ _ _)
      (ContinuousMap.id _) := by
  rw [fieldBord_map_apply]
  have e : ContinuousMap.id _ = Canon.TopologicalSimplex.map (𝟙 L.unop) :=
    ContinuousMap.ext fun s ↦ by simp [Canon.TopologicalSimplex.map_id]
  rw [e]
  exact isPiece_reindex i _ _ _ _

/-- The faces and degeneracies of the diagram give pieces from every direction on. -/
theorem isPiece_simplicial (i : ℕ) {d : Local.Index n} {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L')
    (σ : ((fieldBord D).obj d).obj L) :
    IsPiece i (σ : StructuredFamily (fieldStructure D) _ _ _)
      (((fieldBord D).obj d).map f σ : StructuredFamily (fieldStructure D) _ _ _)
      (Canon.TopologicalSimplex.map f.unop) :=
  isPiece_reindex i _ _ _ _

/-- A map of labels and vertices whose face is smaller has the smaller image, in hereditary
subdiagrams. -/
theorem IsHereditary.isSpanMonotone (hY : IsHereditary Y i₀) : Local.IsSpanMonotone Y i₀ := by
  classical
  intro r k d d' L σ f g hlab hlo hhi hface hg
  have hsub : ∀ j, j ≠ i₀ → ∀ x, ∃ y,
      Local.vertexMap g j y = Local.vertexMap f j x := fun j hj x ↦ by
    obtain ⟨y, -, hy⟩ := Finset.mem_image.1
      (hface j hj (Finset.mem_image_of_mem _ (Finset.mem_univ x)))
    exact ⟨y, hy⟩
  have hends : ∀ j, Local.vertexMap g j 0 ≤ Local.vertexMap f j 0 ∧
      Local.vertexMap f j (Fin.last _) ≤ Local.vertexMap g j (Fin.last _) := fun j ↦ by
    rcases eq_or_ne j i₀ with rfl | hj
    · exact ⟨hlo, hhi⟩
    · obtain ⟨y, hy⟩ := hsub j hj 0
      obtain ⟨z, hz⟩ := hsub j hj (Fin.last _)
      exact ⟨hy ▸ (Local.vertexMap g j).monotone (Fin.zero_le y),
        hz ▸ (Local.vertexMap g j).monotone (Fin.le_last z)⟩
  refine hY _ _ (ContinuousMap.id _)
    ((isPiece_map i₀ g σ).of_le (isPiece_map i₀ f σ) ?_ ?_ ?_) hg
  · rw [fieldBord_map_apply, fieldBord_map_apply]
    intro p hp
    obtain ⟨β', hbox, β, hβ', hβ⟩ := mem_iUnion.1 hp
    have hne : (g.1.hom.toFun β.succ : Fin _) ≠ 0 := by
      refine Local.mem_labels.1 (hlab (Local.mem_labels.2 fun h0 ↦ ?_))
      have : finSuccEquiv _ (f.1.hom.toFun β.succ) = some β' := hβ'
      change (f.1.hom.toFun β.succ : Fin _) = 0 at h0
      rw [h0, finSuccEquiv_zero] at this
      exact Option.some_ne_none _ this.symm
    obtain ⟨γ, hγ⟩ := Fin.exists_succ_eq.2 hne
    refine mem_iUnion.2 ⟨γ, fun j ↦ ?_, β, ?_, hβ⟩
    · exact ⟨lt_of_le_of_lt ((((StructuredFamily.family
          (σ : StructuredFamily (fieldStructure D) _ _ _)).intervals j).monotone_lo _) (hends j).1)
          (hbox j).1,
        (hbox j).2.trans_le ((((StructuredFamily.family
          (σ : StructuredFamily (fieldStructure D) _ _ _)).intervals j).monotone_hi _) (hends j).2)⟩
    · change finSuccEquiv _ (g.1.hom.toFun β.succ) = some γ
      rw [← hγ, finSuccEquiv_succ]
  · intro j hj
    choose y hy using hsub j (ne_of_lt (Fin.lt_def.2 hj))
    let S := fun x ↦ Finset.univ.filter fun y ↦ Local.vertexMap g j y = Local.vertexMap f j x
    have hS : ∀ x, (S x).Nonempty := fun x ↦ ⟨y x, Finset.mem_filter.2 ⟨Finset.mem_univ _, hy x⟩⟩
    have hθ : ∀ x, Local.vertexMap g j ((S x).min' (hS x)) = Local.vertexMap f j x := fun x ↦
      (Finset.mem_filter.1 ((S x).min'_mem (hS x))).2
    refine ⟨⟨fun x ↦ (S x).min' (hS x), fun x x' hx ↦ ?_⟩, fun x s ↦ ?_⟩
    · rcases ((Local.vertexMap f j).monotone hx).eq_or_lt with e | e
      · exact le_of_eq (by simp [S, e])
      · by_contra hlt
        exact absurd ((Local.vertexMap g j).monotone (le_of_not_ge hlt)) (by
          rw [hθ, hθ]
          exact not_le.2 e)
    · rw [fieldBord_map_apply, fieldBord_map_apply]
      refine ⟨?_, ?_⟩
      · exact congrArg (fun v ↦ ((StructuredFamily.family
          (σ : StructuredFamily (fieldStructure D) _ _ _)).intervals j).lo v _) (hθ x).symm
      · exact congrArg (fun v ↦ ((StructuredFamily.family
          (σ : StructuredFamily (fieldStructure D) _ _ _)).intervals j).hi v _) (hθ x).symm
  · intro j s
    rw [fieldBord_map_apply, fieldBord_map_apply]
    exact ⟨((StructuredFamily.family
        (σ : StructuredFamily (fieldStructure D) _ _ _)).intervals j).monotone_lo _ (hends j).1,
      ((StructuredFamily.family
        (σ : StructuredFamily (fieldStructure D) _ _ _)).intervals j).monotone_hi _ (hends j).2⟩

end CobordismLow.Stage
