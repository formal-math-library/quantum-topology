import Canon.CobordismLow.Structured.Proofs.Stage.Piece
import Canon.CobordismLow.Structured.Proofs.Tower.Tame

/-!
# Families which stay in a subdiagram under trimming

Let `Y` be a subdiagram of bordisms with fields which trimming by scales below one keeps, and `Z`
a smaller one which all trimmings keep and whose inclusion in `Y` is local.  A family is robust
of order `j` for `Y` when all its trimmings by scales at most `2⁻ʲ` lie in `Y`, on all
pullbacks.  Halving the intervals is homotopic to the identity on `Z` and on each robust
subdiagram, so it is local on `Y`, and `Z` includes locally in the union of the robust ones.

## Main definitions

* `CobordismLow.Tower.IsTrimClosed V`, `CobordismLow.Tower.robust Y j`, `robustUnion Y`.
* `CobordismLow.Tower.IsLocalInParameter Y`, `CobordismLow.Tower.HasMargin Y`.

## Main results

* `CobordismLow.Tower.isLocal_le_robustUnion`.
* `CobordismLow.Tower.mem_robustUnion_iff`: with margins, robust of some order means that at
  each parameter some trimming lies in `Y`.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat MonoidalCategory
open CartesianMonoidalCategory (fst snd)

noncomputable section

namespace CobordismLow.Local

variable {N : ℕ} {X Y : Diagram N}

/-- Two maps in opposite directions are local when both composites are. -/
theorem IsLocal.of_comp_comp {α : X ⟶ Y} {β : Y ⟶ X} (h₁ : IsLocal (α ≫ β))
    (h₂ : IsLocal (β ≫ α)) : IsLocal α := fun C hC W _ ↦ by
  have b₁ := h₁ C hC W
  have b₂ := h₂ C hC W
  rw [coherentNat.precomp_comp, HomotopyClass.precomp_comp] at b₁ b₂
  exact ⟨b₁.1.of_comp, b₂.2.of_comp⟩

end CobordismLow.Local

namespace CobordismLow.Tower

open Opens (fieldBord fieldBord_map_apply)

variable {n m : ℕ} {k : Fin n → ℕ} {a b : SimplexCategory} {D : FieldType n}

/-- The scale one half. -/
def halfScale (l : ℕ) : Scale l := Scale.const l (1 / 2) ⟨by norm_num, by norm_num⟩

/-- Trimming commutes with the maps of the diagram. -/
theorem trim_map {d d' : Local.Index n} (g : d ⟶ d') {L : SimplexCategoryᵒᵖ}
    (r : Scale L.unop.len) (x : ((fieldBord D).obj d).obj L) :
    Tower.trim r (((fieldBord D).map g).app L x) =
      ((fieldBord D).map g).app L (Tower.trim r x) := by
  refine (congrArg (fun y ↦ Tower.trim (a := L.unop) r y) (fieldBord_map_apply g x)).trans
    (Eq.trans ?_ (fieldBord_map_apply g (Tower.trim r x)).symm)
  refine Eq.trans (congrArg (fun r' ↦ Tower.trim r' _) (Subtype.ext ?_))
    (trim_reindex r x _ _ (𝟙 L.unop)).symm
  ext s
  simp [Scale.comp, TopologicalSimplex.map_id]

/-- Trimming commutes with pullbacks along continuous maps of parameters. -/
theorem pullField_trim (u : C(TopologicalSimplex a.len, TopologicalSimplex b.len))
    (r : Scale b.len) (σ : StructuredFamily (fieldStructure D) m k b) :
    DimensionOne.pullField u (trim r σ) = trim (r.comp u) (DimensionOne.pullField u σ) :=
  StructuredFamily.eq_of_value_eq (BordismFamily.ext rfl (funext fun _ ↦ Set.ext fun _ ↦ Iff.rfl))
    fun _ _ _ ↦ rfl

/-- A trimmed family is a piece. -/
theorem isPiece_trim (r : Scale a.len) (σ : StructuredFamily (fieldStructure D) m k a) :
    Stage.IsPiece 0 σ (trim r σ) (ContinuousMap.id _) where
  mem_total p hp := by
    obtain ⟨β, hβ⟩ := mem_iUnion.1 hp
    exact mem_iUnion.2 ⟨β, (mem_trim_part_iff.1 hβ).2⟩
  eventually p hp := by
    obtain ⟨β, hβ⟩ := mem_iUnion.1 hp
    filter_upwards [((trimGrid r σ.family.intervals).isOpen_box.preimage
      continuous_timeParam).eventually_mem (mem_trim_part_iff.1 hβ).1] with q hq hσ
    obtain ⟨γ, hγ⟩ := mem_iUnion.1 hσ
    exact mem_iUnion.2 ⟨γ, mem_trim_part_iff.2 ⟨hq, hγ⟩⟩
  value_eq _ _ := rfl
  pullback j hj := absurd hj (Nat.not_lt_zero _)
  span j s := by
    have h := (σ.family.intervals j).lo_lt_hi 0 s
    have h' := (σ.family.intervals j).lo_lt_hi (Fin.last _) s
    change (σ.family.intervals j).lo 0 s ≤ (1 + r.1 s) / 2 * (σ.family.intervals j).lo 0 s +
        (1 - r.1 s) / 2 * (σ.family.intervals j).hi 0 s ∧
      (1 - r.1 s) / 2 * (σ.family.intervals j).lo (Fin.last _) s +
        (1 + r.1 s) / 2 * (σ.family.intervals j).hi (Fin.last _) s ≤
          (σ.family.intervals j).hi (Fin.last _) s
    constructor <;> nlinarith [(r.2 s).2]

/-- A subdiagram kept by all trimmings. -/
def IsTrimClosed (V : Local.Sub (fieldBord D)) : Prop :=
  ∀ {d : Local.Index n} {L : SimplexCategoryᵒᵖ} (r : Scale L.unop.len)
    {x : ((fieldBord D).obj d).obj L}, V.Mem x → V.Mem (Tower.trim r x)

/-- A subdiagram which contains with a family all its pieces is kept by trimmings. -/
theorem isTrimClosed_of_isHereditary {V : Local.Sub (fieldBord D)}
    (hV : Stage.IsHereditary V 0) : IsTrimClosed V :=
  fun r _ h ↦ hV _ _ _ (isPiece_trim r _) h

/-- A subdiagram which contains with a family all its pieces is kept by pullbacks. -/
theorem mem_pull_of_isHereditary {V : Local.Sub (fieldBord D)} {i : ℕ}
    (hV : Stage.IsHereditary V i) {d : Local.Index n} {l l' : ℕ}
    (u : C(TopologicalSimplex l', TopologicalSimplex l)) {x : ((fieldBord D).obj d) _⦋l⦌}
    (h : V.Mem x) : V.Mem ((Stage.fieldPullbacks D).pull u x) :=
  hV x ((Stage.fieldPullbacks D).pull u x) u (Stage.isPiece_pullField _ _ _) h

variable {Y Z V W : Local.Sub (fieldBord D)}

/-- Halving the intervals, as a map between subdiagrams. -/
def halve (V W : Local.Sub (fieldBord D))
    (h : ∀ {d : Local.Index n} {L : SimplexCategoryᵒᵖ} {x : ((fieldBord D).obj d).obj L},
      V.Mem x → W.Mem (Tower.trim (halfScale L.unop.len) x)) :
    V.toDiagram ⟶ W.toDiagram where
  app d :=
    { app := fun L ↦ ↾fun x ↦ ⟨Tower.trim (halfScale L.unop.len) x.1, h x.2⟩
      naturality := fun L L' f ↦ ConcreteCategory.hom_ext _ _ fun x ↦
        Subtype.ext (trim_reindex (halfScale L.unop.len) x.1 some (fun _ ↦ OrderHom.id)
          f.unop).symm }
  naturality d d' g := by
    ext L x
    exact Subtype.ext (trim_map g (halfScale L.unop.len) x.1)

/-- Halving is homotopic to the identity on a subdiagram kept by trimmings. -/
theorem isWeakEquivalence_halve (hV : IsTrimClosed V) (d : Local.Index n) :
    HigherCat.IsWeakEquivalence ((halve V V fun h ↦ hV _ h).app d) := by
  let S := V.set d
  let H : (S : SSet.{0}) ⊗ Δ[1] ⟶ (S : SSet.{0}) :=
    Subfunctor.lift (S.ι ▷ _ ≫ trimHomotopy d) (by
      rintro L - ⟨z, rfl⟩
      exact hV _ z.1.2)
  have hH : H ≫ S.ι = S.ι ▷ _ ≫ trimHomotopy d := Subfunctor.lift_ι _ _
  refine (isWeakEquivalence_id _).of_homotopyClass_eq (HomotopyClass.mk_eq_of_homotopy
    (f := 𝟙 (S : SSet.{0})) (g := (halve V V fun h ↦ hV _ h).app d)
    { h := H
      h₀ := ?_
      h₁ := ?_
      rel := ?_ })
  · rw [← cancel_mono S.ι, Category.assoc, hH, SSet.ι₀_comp_assoc, ι₀_trimHomotopy]
    simp
  · rw [← cancel_mono S.ι, Category.assoc, hH, SSet.ι₁_comp_assoc]
    ext L x
    change Tower.trim (edgeScale ((SSet.ι₁ : (fieldBord D).obj d ⟶ _).app L x.1).2) x.1 =
      Tower.trim (halfScale L.unop.len) x.1
    refine congrArg (fun r ↦ Tower.trim r x.1) (Subtype.ext ?_)
    ext s
    change 1 - (edgeParam ((SSet.ι₁ : (fieldBord D).obj d ⟶ _).app L x.1).2 s : ℝ) / 2 = 1 / 2
    rw [edgeParam_ι₁]
    norm_num
  · ext _ ⟨⟨_, hx⟩, _⟩
    simp at hx

/-- Halving is local on a subdiagram kept by trimmings. -/
theorem isLocal_halve (hV : IsTrimClosed V) : Local.IsLocal (halve V V fun h ↦ hV _ h) :=
  Local.isLocal_of_levelwise (isWeakEquivalence_halve hV)

/-- The families all of whose pullbacks stay in `Y` under trimmings by scales at most `2⁻ʲ`. -/
def robust (Y : Local.Sub (fieldBord D)) (j : ℕ) : Local.Sub (fieldBord D) :=
  Local.Sub.ofMem
    (fun {_ L} x ↦ ∀ {l : ℕ} (u : C(TopologicalSimplex l, TopologicalSimplex L.unop.len))
      (r : Scale l), (∀ s, r.1 s ≤ (1 / 2) ^ j) →
        Y.Mem (Tower.trim (a := ⦋l⦌) r
          ((Stage.fieldPullbacks D).pull (b := L.unop.len) u x)))
    (fun {d L L'} f x h {l} u r hr ↦ by
      rw [show ((fieldBord D).obj d).map f x = (Stage.fieldPullbacks D).pull
          (TopologicalSimplex.map (a := L'.unop) (b := L.unop) f.unop) x from
            ((Stage.fieldPullbacks D).pull_map (a := L'.unop.len) (b := L.unop.len) f.unop x).symm,
        (Stage.fieldPullbacks D).pull_pull]
      exact h _ r hr)
    fun {d d'} g L x h {l} u r hr ↦ by
      rw [← (Stage.fieldPullbacks D).map_pull (b := L.unop.len) g u x,
        trim_map (L := op ⦋l⦌) g r]
      exact Y.mem_app g (h u r hr)

/-- Robustness passes to higher orders. -/
theorem robust_le_succ (Y : Local.Sub (fieldBord D)) (j : ℕ) : robust Y j ≤ robust Y (j + 1) :=
  fun _ _ _ h {_} u r hr ↦ h u r fun s ↦ (hr s).trans
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) j.le_succ)

/-- A robust family of order zero is in `Y`. -/
theorem robust_zero_le (Y : Local.Sub (fieldBord D)) : robust Y 0 ≤ Y := fun d L x h ↦ by
  have := h (ContinuousMap.id _) (Scale.one L.unop.len) fun s ↦ by simp [Scale.one]
  exact (congrArg Y.Mem ((trim_one _).trans
    (rfl : (Stage.fieldPullbacks D).pull (b := L.unop.len) (ContinuousMap.id _) x = x))).mp this

/-- Trimmings keep the robust families. -/
theorem isTrimClosed_robust (Y : Local.Sub (fieldBord D)) (j : ℕ) : IsTrimClosed (robust Y j) :=
  fun {d L} r x h {l} u r' hr' ↦ by
    have e : (Stage.fieldPullbacks D).pull (b := L.unop.len) u (Tower.trim r x) =
        Tower.trim (a := ⦋l⦌) (r.comp u) ((Stage.fieldPullbacks D).pull (b := L.unop.len) u x) :=
      pullField_trim (a := ⦋l⦌) (b := L.unop) u r x
    rw [e]
    refine (congrArg Y.Mem (trim_trim (r.comp u) r' _)).mpr (h u _ fun s ↦ le_trans ?_ (hr' s))
    exact mul_le_of_le_one_left (r'.2 s).1.le (r.2 (u s)).2

/-- Halving lowers the order. -/
theorem mem_robust_halve {j : ℕ} {d : Local.Index n} {L : SimplexCategoryᵒᵖ}
    {x : ((fieldBord D).obj d).obj L} (h : (robust Y (j + 1)).Mem x) :
    (robust Y j).Mem (Tower.trim (halfScale L.unop.len) x) := fun {l} u r hr ↦ by
  have e : (Stage.fieldPullbacks D).pull (b := L.unop.len) u
      (Tower.trim (halfScale L.unop.len) x) =
      Tower.trim (a := ⦋l⦌) ((halfScale L.unop.len).comp u)
        ((Stage.fieldPullbacks D).pull (b := L.unop.len) u x) :=
    pullField_trim (a := ⦋l⦌) (b := L.unop) u _ x
  rw [e]
  refine (congrArg Y.Mem (trim_trim _ r _)).mpr (h u _ fun s ↦ ?_)
  change 1 / 2 * r.1 s ≤ _
  rw [pow_succ']
  exact mul_le_mul_of_nonneg_left (hr s) (by norm_num)

/-- The union of the robust families of all orders. -/
def robustUnion (Y : Local.Sub (fieldBord D)) : Local.Sub (fieldBord D) :=
  Local.Sub.iUnion (robust Y)

/-- The robust families of order zero include locally in all robust ones. -/
theorem isLocal_robust_zero_le (Y : Local.Sub (fieldBord D)) :
    Local.IsLocal (Local.Sub.homOfLE
      (show robust Y 0 ≤ robustUnion Y from fun _ _ _ h ↦ ⟨0, h⟩)) :=
  Local.Sub.isLocal_of_chain _ (robust_le_succ Y) fun j ↦
    (isLocal_halve (isTrimClosed_robust Y j)).of_comp_comp
      (α := Local.Sub.homOfLE (robust_le_succ Y j))
      (β := halve (robust Y (j + 1)) (robust Y j) fun h ↦ mem_robust_halve h)
      (isLocal_halve (isTrimClosed_robust Y (j + 1)))

variable (hle : Z ≤ Y) (hZ : IsTrimClosed Z)
  (hZpull : ∀ {d : Local.Index n} {l l' : ℕ}
    (u : C(TopologicalSimplex l', TopologicalSimplex l)) {x : ((fieldBord D).obj d) _⦋l⦌},
      Z.Mem x → Z.Mem ((Stage.fieldPullbacks D).pull u x))
  (hpull : ∀ {d : Local.Index n} {l l' : ℕ}
    (u : C(TopologicalSimplex l', TopologicalSimplex l)) {x : ((fieldBord D).obj d) _⦋l⦌},
      Y.Mem x → Y.Mem ((Stage.fieldPullbacks D).pull u x))
  (htrim : ∀ {d : Local.Index n} {L : SimplexCategoryᵒᵖ} (r : Scale L.unop.len),
    ∀ {x : ((fieldBord D).obj d).obj L}, (∀ s, r.1 s < 1) → Y.Mem x → Y.Mem (Tower.trim r x))

include hle hZ hZpull in
/-- A subdiagram of `Y` kept by trimmings and pullbacks is robust. -/
theorem le_robust_zero : Z ≤ robust Y 0 :=
  fun _ L _ h {_} u r _ ↦ hle _ (hZ r (hZpull (l := L.unop.len) u h))

include hle hZ hZpull in
/-- A subdiagram of `Y` kept by trimmings and pullbacks lies in the robust union. -/
theorem le_robustUnion : Z ≤ robustUnion Y :=
  fun _ _ _ h ↦ ⟨0, le_robust_zero hle hZ hZpull _ h⟩

include hpull htrim in
/-- A halved member of `Y` is robust. -/
theorem mem_robust_halve_zero {d : Local.Index n} {L : SimplexCategoryᵒᵖ}
    {x : ((fieldBord D).obj d).obj L} (h : Y.Mem x) :
    (robust Y 0).Mem (Tower.trim (halfScale L.unop.len) x) := fun {l} u r _ ↦ by
  have e : (Stage.fieldPullbacks D).pull (b := L.unop.len) u
      (Tower.trim (halfScale L.unop.len) x) =
      Tower.trim (a := ⦋l⦌) ((halfScale L.unop.len).comp u)
        ((Stage.fieldPullbacks D).pull (b := L.unop.len) u x) :=
    pullField_trim (a := ⦋l⦌) (b := L.unop) u _ x
  rw [e]
  refine (congrArg Y.Mem (trim_trim _ r _)).mpr (htrim _ (fun s ↦ ?_) (hpull (l := L.unop.len) u h))
  change 1 / 2 * r.1 s < 1
  linarith [(r.2 s).2]

include hpull htrim in
/-- **Robust families.** When trimmings below one keep `Y`, and all trimmings keep a local
subdiagram of it, this subdiagram includes locally in the union of the robust ones. -/
theorem isLocal_le_robustUnion (hloc : Local.IsLocal (Local.Sub.homOfLE hle)) :
    Local.IsLocal (Local.Sub.homOfLE (le_robustUnion hle hZ hZpull)) := by
  let i := Local.Sub.homOfLE (robust_zero_le Y)
  let τ : Y.toDiagram ⟶ (robust Y 0).toDiagram :=
    halve Y (robust Y 0) fun h ↦ mem_robust_halve_zero hpull htrim h
  have hY : Local.IsLocal (τ ≫ i) :=
    Local.IsLocal.of_square
      (a := halve Z Z fun h ↦ hZ _ h) (v := Local.Sub.homOfLE hle) (u := Local.Sub.homOfLE hle)
      rfl hloc hloc (isLocal_halve hZ)
  have hi : Local.IsLocal i :=
    (show Local.IsLocal (i ≫ τ) from isLocal_halve (isTrimClosed_robust Y 0)).of_comp_comp hY
  have hzero : Local.IsLocal (Local.Sub.homOfLE (le_robust_zero hle hZ hZpull)) :=
    hi.of_comp_right (by rw [Local.Sub.homOfLE_comp]; exact hloc)
  have := hzero.comp (isLocal_robust_zero_le Y)
  rwa [Local.Sub.homOfLE_comp] at this

variable (Y) in
/-- Membership in `Y` is decided near each parameter. -/
def IsLocalInParameter : Prop :=
  ∀ {d : Local.Index n} {l : ℕ} (x : ((fieldBord D).obj d) _⦋l⦌),
    (∀ s : TopologicalSimplex l, ∃ O, IsOpen O ∧ s ∈ O ∧ ∀ {l' : ℕ}
      (u : C(TopologicalSimplex l', TopologicalSimplex l)), range u ⊆ O →
        Y.Mem ((Stage.fieldPullbacks D).pull u x)) → Y.Mem x

variable (Y) in
/-- The margin property: if the family at one parameter, trimmed by `c`, lies in `Y`, then near
this parameter trimmings by scales which are below `c` there lie in `Y`. -/
def HasMargin : Prop :=
  ∀ {d : Local.Index n} {l : ℕ} (x : ((fieldBord D).obj d) _⦋l⦌) (r : Scale l)
    (s : TopologicalSimplex l) (c : ℝ) (hc : c ∈ Ioc (0 : ℝ) 1),
    Y.Mem (Tower.trim (a := ⦋0⦌) (Scale.const 0 c hc)
      ((Stage.fieldPullbacks D).pull (ContinuousMap.const (TopologicalSimplex 0) s) x)) →
    r.1 s < c → ∃ O, IsOpen O ∧ s ∈ O ∧ ∀ {l' : ℕ}
      (u : C(TopologicalSimplex l', TopologicalSimplex l)), range u ⊆ O →
        Y.Mem ((Stage.fieldPullbacks D).pull u (Tower.trim (a := ⦋l⦌) r x))

include hpull in
/-- With margins trimmings below one keep `Y`. -/
theorem mem_trim_of_hasMargin (hloc : IsLocalInParameter Y) (hmargin : HasMargin Y)
    {d : Local.Index n} {L : SimplexCategoryᵒᵖ} (r : Scale L.unop.len)
    {x : ((fieldBord D).obj d).obj L} (hr : ∀ s, r.1 s < 1) (h : Y.Mem x) : Y.Mem
        (Tower.trim r x) :=
  hloc (l := L.unop.len) _ fun s ↦ hmargin (l := L.unop.len) x r s 1 ⟨one_pos, le_rfl⟩
    ((congrArg Y.Mem (trim_one _)).mpr (hpull (l := L.unop.len) _ h)) (hr s)

/-- With margins a family is robust of some order exactly when at each parameter some trimming
of it lies in `Y`. -/
theorem mem_robustUnion_iff (hloc : IsLocalInParameter Y) (hmargin : HasMargin Y)
    {d : Local.Index n} {l : ℕ} {x : ((fieldBord D).obj d) _⦋l⦌} :
    (robustUnion Y).Mem x ↔ ∀ s : TopologicalSimplex l, ∃ (c : ℝ) (hc : c ∈ Ioc (0 : ℝ) 1),
      Y.Mem (Tower.trim (a := ⦋0⦌) (Scale.const 0 c hc)
        ((Stage.fieldPullbacks D).pull (ContinuousMap.const (TopologicalSimplex 0) s) x)) := by
  refine ⟨fun ⟨j, hj⟩ s ↦ ⟨(1 / 2) ^ j, ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩,
    hj _ _ fun _ ↦ le_rfl⟩, fun h ↦ ?_⟩
  choose c hc hmem using h
  -- near each parameter one trimming works
  have near : ∀ s, ∃ O, IsOpen O ∧ s ∈ O ∧ ∀ t ∈ O,
      Y.Mem (Tower.trim (a := ⦋0⦌)
        (Scale.const 0 (c s / 2) ⟨half_pos (hc s).1, by linarith [(hc s).2, (hc s).1]⟩)
        ((Stage.fieldPullbacks D).pull (ContinuousMap.const (TopologicalSimplex 0) t) x)) := by
    intro s
    obtain ⟨O, hO, hs, hu⟩ := hmargin x
      (Scale.const l (c s / 2) ⟨half_pos (hc s).1, by linarith [(hc s).2, (hc s).1]⟩) s (c s)
      (hc s) (hmem s) (half_lt_self (hc s).1)
    refine ⟨O, hO, hs, fun t ht ↦ ?_⟩
    refine (congrArg Y.Mem ?_).mp (hu (ContinuousMap.const (TopologicalSimplex 0) t) ?_)
    · exact pullField_trim (a := ⦋0⦌) (b := ⦋l⦌) _ _ x
    · rintro _ ⟨_, rfl⟩
      exact ht
  choose O hO hs hmem' using near
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover O hO fun s _ ↦ mem_iUnion.2 ⟨s, hs s⟩
  choose j hj using fun s ↦ exists_pow_lt_of_lt_one (half_pos (hc s).1)
    (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨F.sup j, fun {l'} u r hr ↦ hloc _ fun t ↦ ?_⟩
  obtain ⟨i, hiF, hi⟩ := mem_iUnion₂.1 (hF (mem_univ (u t)))
  refine hmargin _ r t (c i / 2) ⟨half_pos (hc i).1, by linarith [(hc i).2, (hc i).1]⟩ ?_
    ((hr t).trans_lt (lt_of_le_of_lt
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Finset.le_sup hiF)) (hj i)))
  rw [(Stage.fieldPullbacks D).pull_pull]
  exact hmem' i (u t) hi

end CobordismLow.Tower
